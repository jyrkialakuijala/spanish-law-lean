import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days
import SpanishLaw.Core.OpenTexture

/-!
# Composition with the creditors

The agreement (*convenio*) that ends an insolvency without liquidation: what it may contain, which share of the debts must accept it, whom it binds and for how long, guarantors, and breach.
Small businesses have their own procedure (`Business/SmallBusinessInsolvency`), restructuring before insolvency its own plan (`Business/Restructuring`).

COVERS RDLEG:2020:1 315, 317-319, 337-340, 352-356, 358-359, 376-378, 382-385, 388, 392-393, 396-399, 402-404
LEFT OUT RDLEG:2020:1 317, 317-bis, 318, 319, 337, 358, 377, 378, 393, 396, 397, 399, 402-404: structural changes, change of the deadline by the lists of the administrator, choice among alternatives, counting of secured creditors, appeal
LEFT OUT RDLEG:2020:1 316, 320-336, 341-351, 357, 360-375, 379-381, 386, 387, 389-391, 394, 395, 399-bis, 399-ter, 400, 401, 405: plan of payments, admission, several proposals, revocation of an adhesion, procedure of the approval, reports, changes of the capital
LEFT OUT RDLEG:2020:1 354, 355: written form and what the adhesion must state
-/

namespace SpanishLaw.Business.Composition

open SpanishLaw.Core

/-! ## Contents -/

structure Proposal where
  /-- Reduction (*quita*) of the ordinary claims in basis points. -/
  cut : Nat
  /-- Waiting time (*espera*) of the ordinary claims in months. -/
  wait : Nat
  /-- What is already due is paid at once, the rest when it falls due. -/
  dueClaimsAtOnce : Bool
  /-- Anything beyond cut and wait, such as conversion of claims into shares. -/
  furtherContent : Bool
  /-- Pays the creditors by liquidating the estate. -/
  liquidation : Bool
  /-- Changes the amount or class that the law gives a claim. -/
  changesAmountOrClass : Bool
  /-- The effect depends on a condition. -/
  conditional : Bool
  /-- The condition is only that a composition takes effect in a connected insolvency. -/
  onlyOnConnectedCase : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 317] «La propuesta de convenio deberá contener proposiciones de quita, de espera o de quita y espera. La espera no podrá ser superior a diez años.»
[RDLEG:2020:1 art. 318] «La alteración de la cuantía de los créditos establecida por esta ley, sin perjuicio de los efectos de la quita o quitas que pudiera contener.» «La alteración de la clasificación de los créditos establecida por esta ley.» «La liquidación de la masa activa para la satisfacción de los créditos.»
[RDLEG:2020:1 art. 319] «La propuesta que someta la eficacia del convenio a cualquier clase de condición se tendrá por no presentada.» «en caso de concursos conexos, la propuesta que presente uno de los concursados podrá condicionarse a que en otro u otros adquiera eficacia un convenio con un contenido determinado» -/
def Proposal.lawful (p : Proposal) : Bool :=
  decide ((0 < p.cut ∨ 0 < p.wait) ∧ p.wait ≤ 120) && !p.liquidation && !p.changesAmountOrClass && (!p.conditional || p.onlyOnConnectedCase)

inductive Claim where
  | trade
  | tax | wages
  /-- Contributions for common and professional contingencies: the part of the employer, and that of the worker. -/
  | socialSecurityContribution
  deriving DecidableEq, Repr

inductive Change where
  | cutOrWait
  /-- Another debtor who frees the first. -/
  | newDebtor
  | loseGuarantee | conversionIntoSharesOrLoan
  deriving DecidableEq, Repr

/-- May a proposal do this to the claim? How the claim is bound afterwards is another question.
[RDLEG:2020:1 art. 318] «La propuesta de convenio no podrá suponer para los créditos de derecho público ni para los créditos laborales el cambio de la ley aplicable; el cambio de deudor, sin perjuicio de que un tercero asuma sin liberación de ese deudor la obligación de pago; la modificación o extinción de las garantías que tuvieren; o la conversión de los créditos en acciones o participaciones sociales» «La propuesta de convenio no podrá suponer quita ni espera respecto de los créditos correspondientes a los porcentajes de las cuotas de la seguridad social a abonar por el empresario por contingencias comunes y por contingencias profesionales, así como respecto de los créditos correspondientes a los porcentajes de la cuota del trabajador» -/
def mayPropose : Claim → Change → Bool
  | .trade, _ => true
  | .tax, .cutOrWait | .wages, .cutOrWait => true
  | _, _ => false

/-- Nothing at all may be done to contributions, while taxes can still be cut or put off. -/
theorem contributions_untouched (c : Change) : mayPropose .socialSecurityContribution c = false ∧ mayPropose .tax .cutOrWait = true := by
  cases c <;> decide

/-! ## Time -/

/-- Last day for the debtor, after the report of the administrator was filed. He can also propose already in his own application.
[RDLEG:2020:1 art. 337] «siempre que no hayan transcurrido quince días a contar desde la presentación del informe de la administración concursal» -/
def proposeBy (p : Place) (reportFiled : Date) : Date := courtDaysExpiry p false reportFiled 15

/-- Who can propose. Creditors have the same time as the debtor (from the declaration on) and must hold together more than a fifth of all the debts.
[RDLEG:2020:1 art. 315] «El deudor y los acreedores cuyos créditos superen una quinta parte de la masa pasiva podrán presentar propuesta de convenio» «En ningún caso podrá presentarse propuesta de convenio si el concursado hubiera solicitado la liquidación de la masa activa.»
[RDLEG:2020:1 art. 338] «el acreedor o acreedores personados cuyos créditos, individual o conjuntamente, superen una quinta parte del total pasivo podrán presentar propuesta de convenio.» -/
def mayMakeProposal (byDebtor debtorAskedForLiquidation : Bool) (proposers allDebts : NatCents) : Bool :=
  !debtorAskedForLiquidation && (byDebtor || decide (allDebts < 5 * proposers))

/-- [RDLEG:2020:1 art. 340] «sin que se hubiera presentado propuesta de convenio, el juez, de oficio, acordará mediante auto la apertura de la fase de liquidación»
[RDLEG:2020:1 art. 339] «Si la propuesta o propuestas presentadas no se hubieran admitido a trámite, el juez acordará de oficio, mediante auto, la apertura de la liquidación» -/
def liquidationForLackOfProposal (anyProposal anyAdmitted : Bool) : Bool := !(anyProposal && anyAdmitted)

/-- Ordinary last day to adhere or oppose. It moves if the provisional list of creditors comes later, and the court can add two months for cause.
[RDLEG:2020:1 art. 358] «durante los dos meses siguientes a contar desde la fecha de la admisión a trámite de cada una de ellas» -/
def adhereBy (p : Place) (admitted : Date) : Date := courtExpiry p false admitted (.months 2)

/-! ## Majorities -/

/-- The ordinary debts (*pasivo ordinario*), with the privileged claims of those who signed or adhered counted in, and how they stand. -/
structure Votes where
  total : NatCents
  adhered : NatCents
  opposed : NatCents

/-- [RDLEG:2020:1 art. 352] «Los titulares de créditos subordinados no tendrán derecho de adhesión a la propuesta de convenio, así como tampoco las personas especialmente relacionadas con el concursado que hubiesen adquirido un crédito ordinario o privilegiado por actos entre vivos después de la declaración de concurso.» -/
def mayAdhere (subordinated relatedBuyerAfterDeclaration : Bool) : Bool := !subordinated && !relatedBuyerAfterDeclaration

/-- For which claims a creditor has adhered. `unconditional`: without any change or condition.
[RDLEG:2020:1 art. 354] «La adhesión a la propuesta de convenio será pura y simple, sin introducir modificación ni condicionamiento alguno. En otro caso, se tendrá al acreedor por no adherido.»
[RDLEG:2020:1 art. 356] «la adhesión se presumirá realizada exclusivamente respecto de los ordinarios, y solo afectará a los créditos privilegiados si así se hubiera manifestado expresamente en el acto de adhesión.» -/
def adhesionCounts (unconditional privilegedClaim alsoHoldsOrdinary saidSoExpressly : Bool) : Bool :=
  unconditional && (!(privilegedClaim && alsoHoldsOrdinary) || saidSoExpressly)

/-- Whether all the lenders of a syndicate count as adhered. `agreedMajority`: a lower majority of their pact, in basis points.
[RDLEG:2020:1 art. 353] «cuando la suma de las adhesiones represente, al menos, el setenta y cinco por ciento de los créditos sindicados, salvo que en el régimen o el pacto de sindicación se hubiera establecido una mayoría inferior.» -/
def syndicateAdheres (adhered all : NatCents) (agreedMajority : Option BasisPoints) : Bool :=
  decide (min 7500 (agreedMajority.getD 7500) * all ≤ 10000 * adhered)

/-- A pact that asks for 90 % does not raise the 75 % of the law. -/
theorem pact_cannot_raise : syndicateAdheres 75 100 (some 9000) = true ∧ syndicateAdheres 74 100 none = false ∧ syndicateAdheres 60 100 (some 6000) = true := by decide

inductive Threshold where
  | moreForThanAgainst | aboveHalf | sixtyFive
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 376] «Cuando la propuesta de convenio consista en el pago íntegro de los créditos ordinarios en plazo no superior a tres años o en el pago inmediato de los créditos ordinarios vencidos con quita inferior al veinte por ciento y el resto a su respectivo vencimiento» «quitas iguales o inferiores a la mitad del importe del crédito, o esperas, ya sean de principal, de intereses o de cualquier otra cantidad adeudada, con un plazo no superior a cinco años» «cualquier otro contenido, será necesario el sesenta y cinco por ciento del pasivo ordinario»

Where cut and wait come together, both limits must be kept. -/
def Proposal.threshold (p : Proposal) : Threshold :=
  if p.furtherContent then .sixtyFive
  else if (p.cut = 0 ∧ p.wait ≤ 36) ∨ (p.dueClaimsAtOnce = true ∧ p.cut < 2000 ∧ p.wait = 0) then .moreForThanAgainst
  else if p.cut ≤ 5000 ∧ p.wait ≤ 60 then .aboveHalf
  else .sixtyFive

/-- [RDLEG:2020:1 art. 376] «será necesario que el pasivo que representen los acreedores adheridos a la propuesta sea superior al pasivo de los acreedores que hubieran manifestado su oposición a la misma» «sea superior al cincuenta por ciento del pasivo ordinario» -/
def Threshold.met (t : Threshold) (v : Votes) : Bool :=
  match t with
  | .moreForThanAgainst => decide (v.opposed < v.adhered)
  | .aboveHalf => decide (v.total < 2 * v.adhered)
  | .sixtyFive => decide (65 * v.total ≤ 100 * v.adhered)

/-- With special treatment of some, the same share of those not favoured must adhere as well.
[RDLEG:2020:1 art. 378] «será preciso, además de la obtención de la mayoría que corresponda, la adhesión, en la misma proporción, del pasivo no afectado por el trato singular» -/
def accepted (p : Proposal) (all : Votes) (notFavoured : Option Votes) : Bool :=
  p.threshold.met all && match notFavoured with
    | none => true
    | some v => p.threshold.met v

private def plain (cut wait : Nat) : Proposal := ⟨cut, wait, false, false, false, false, false, false⟩

/-- Half off within five years asks for more than half; a euro in the hundred thousand more, or a month more, asks for 65 %. -/
theorem thresholds_at_the_edge :
    (plain 0 36).threshold = .moreForThanAgainst ∧ (plain 0 37).threshold = .aboveHalf ∧ (plain 5000 60).threshold = .aboveHalf ∧
    (plain 5001 60).threshold = .sixtyFive ∧ (plain 5000 61).threshold = .sixtyFive ∧ (plain 0 121).lawful = false := by decide

/-- For full payment within three years there is no quorum: one small creditor who adheres carries it if nobody opposes. -/
theorem no_quorum (total : NatCents) (a : NatCents) (h : 0 < a) : accepted (plain 0 36) ⟨total, a, 0⟩ none = true := by
  have t : (plain 0 36).threshold = .moreForThanAgainst := by decide
  simp only [accepted, t, Threshold.met, Bool.and_true, decide_eq_true_eq]
  exact h

/-- A proposal that reaches 65 % also has more than half. -/
theorem sixty_five_includes_half (v : Votes) (h : 0 < v.total) (k : Threshold.sixtyFive.met v = true) : Threshold.aboveHalf.met v = true := by
  rcases v with ⟨t, a, o⟩
  simp only [Threshold.met, NatCents, decide_eq_true_eq] at *
  omega

/-! ## Approval by the judge -/

/-- Grounds for refusing an accepted composition. -/
inductive Ground where
  /-- The rules on its contents were broken. -/
  | contents
  /-- Defects in the form or contents of adhesions, adhesions by persons who did not hold the claims, or got by manoeuvres against equal treatment. -/
  | adhesions (decisive : Bool)
  | wrongCount
  /-- A proposal of creditors that the debtor did not accept. -/
  | debtorDidNotAccept
  /-- The opponent would get more, by value, in a liquidation within two years. -/
  | betterInLiquidation (byComposition inLiquidation : NatCents)
  /-- It objectively cannot be fulfilled. -/
  | cannotBeFulfilled
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 383] «La oposición solo podrá fundarse en los siguientes motivos» «cuando esas adhesiones hubieran sido decisivas para la aceptación de una propuesta de convenio.» «en la falta de aceptación de esa propuesta por el deudor.» «En caso de que quien formule oposición podría obtener en la liquidación de la masa activa una cuota de satisfacción en cualquiera de los créditos de que fuera titular superior a la que obtendría con el cumplimiento del convenio.»
[RDLEG:2020:1 art. 359] «En defecto de aceptación, el convenio al que la propuesta o propuestas de los acreedores se refieran no podrá ser aprobado por el juez.»
[RDLEG:2020:1 art. 392] «El juez rechazará de oficio el convenio aceptado por los acreedores si apreciare la existencia de motivo de oposición, aunque esta no hubiera sido presentada» The judge can correct slips but no contents: [RDLEG:2020:1 art. 388] «El juez no podrá modificar el contenido del convenio sometido a su aprobación» -/
def Ground.bars : Ground → Bool
  | .adhesions decisive => decisive
  | .betterInLiquidation c l => decide (c < l)
  | _ => true

/-- Whether a person can bring the ground. `share`: his part of the ordinary claims in basis points, alone or with others.
[RDLEG:2020:1 art. 382] «corresponde a quienes no se hubieran adherido a la propuesta, así como a la administración concursal.»
[RDLEG:2020:1 art. 384] «al menos, del cinco por ciento de los créditos ordinarios y la administración concursal podrán oponerse, además, a la aprobación judicial del convenio cuando el cumplimiento de este sea objetivamente inviable.» -/
def mayOppose (g : Ground) (administrator adhered : Bool) (share : BasisPoints) : Bool :=
  administrator || (!adhered && (g != .cannotBeFulfilled || decide (500 ≤ share)))

/-- Who adhered cannot complain later that a liquidation would have given him more. -/
theorem adhered_is_silent (g : Ground) (s : BasisPoints) : mayOppose g false true s = false := by simp [mayOppose]

/-- [RDLEG:2020:1 art. 385] «en el plazo de diez días, contados desde el siguiente a la fecha de proclamación del resultado» -/
def opposeBy (p : Place) (resultProclaimed : Date) : Date := courtDaysExpiry p false resultProclaimed 10

/-! ## Whom it binds -/

inductive Creditor where
  | ordinary | subordinated
  /-- `classShare`: share of the privileged claims of the same class that accepted, in basis points; for a special privilege by the value of the securities. -/
  | privileged (adhered : Bool) (classShare : Nat)
  deriving DecidableEq, Repr

/-- Is the class of privileged creditors bound against its will? A conversion into participating loans within five years needs only the lower share, except for public and labour claims.
[RDLEG:2020:1 art. 397] «El sesenta por ciento del importe de los créditos privilegiados de la misma de la clase, cuando el convenio consista en el pago íntegro de los créditos en plazo no superior a tres años» «quitas iguales o inferiores a la mitad del importe del crédito; esperas, ya sean de principal, de intereses o de cualquier otra cantidad adeudada, con un plazo no superior a cinco años» «El setenta y cinco por ciento del importe de los créditos privilegiados de la misma clase, en los convenios que tuvieran otro contenido.» -/
def classShareNeeded (p : Proposal) (onlyParticipatingLoans publicOrLabour : Bool) : Nat :=
  if p.cut ≤ 5000 ∧ p.wait ≤ 60 ∧ (p.furtherContent = false ∨ (onlyParticipatingLoans = true ∧ publicOrLabour = false)) then 6000 else 7500

/-- [RDLEG:2020:1 art. 396] «El contenido del convenio vinculará al deudor y a los acreedores ordinarios y subordinados, respecto de los créditos de cualquiera de estas clases que fuesen anteriores a la declaración de concurso, aunque no se hubieran adherido a la propuesta de convenio o aunque, por cualquier causa, no hubiesen sido reconocidos.»
[RDLEG:2020:1 art. 397] «Los acreedores privilegiados quedarán vinculados al convenio aprobado por el juez si hubieren sido autores de la propuesta o si se hubieran adherido a ella» -/
def Creditor.bound (c : Creditor) (claimBeforeDeclaration : Bool) (needed : Nat) : Bool :=
  claimBeforeDeclaration && match c with
    | .ordinary | .subordinated => true
    | .privileged adhered share => adhered || decide (needed ≤ share)

/-- Who is not on the list of the administrator is cut like the others; a mortgagee who kept silent is not, unless his class agreed. -/
theorem silent_mortgagee_free :
    Creditor.ordinary.bound true 6000 = true ∧ (Creditor.privileged false 5999).bound true 6000 = false ∧
    (Creditor.privileged false 6000).bound true 6000 = true := by decide

/-- Months from the beginning of performance until a subordinated creditor has waited in full, when the ordinary ones wait `years` years: each year becomes a quarter that runs after they are paid, ten years in all at most.
[RDLEG:2020:1 art. 396] «cada uno de los plazos anuales de espera establecidos para los créditos ordinarios se computarán como plazos trimestrales de espera para los créditos subordinados desde el íntegro cumplimiento del convenio respecto de los primeros sin que la totalidad de la espera desde el comienzo del cumplimiento del convenio pueda ser superior a diez años para todos los acreedores» -/
def subordinatedWait (years : Nat) : Nat := min (15 * years) 120

/-- Up to eight years the subordinated wait a quarter longer than the ordinary; at ten they are paid on the same day. -/
theorem subordinated_catch_up (y : Nat) (h : y ≤ 8) :
    subordinatedWait y = 12 * y + 3 * y ∧ subordinatedWait 9 = 120 ∧ subordinatedWait 10 = 12 * 10 := by
  refine ⟨?_, by decide, by decide⟩
  unfold subordinatedWait; omega

/-- [RDLEG:2020:1 art. 398] «quedarán extinguidos en la parte a que alcance la quita» -/
def remaining (claim : NatCents) (cut : Nat) : NatCents := claim - claim * cut / 10000

/-- What the creditor can still ask from a guarantor or a joint debtor; `none`: their own agreements decide, and failing them the rules on the obligation.
[RDLEG:2020:1 art. 399] «El convenio no producirá efectos respecto de los derechos de los acreedores frente a los obligados solidarios con el concursado ni frente a los fiadores o avalistas, salvo que esos acreedores hubiesen sido autores de la propuesta, se hubieran adherido a ella» «se regirá por los pactos que sobre el particular hubieran establecido y, en su defecto, por las normas legales aplicables a la obligación que hubieren contraído» -/
def fromGuarantor (claim : NatCents) (creditorProposedOrAdhered : Bool) : Option NatCents :=
  if creditorProposedOrAdhered then none else some claim

/-- Half is gone against the debtor, nothing against the director who stood surety. -/
theorem surety_pays_all :
    remaining (euros 80000) 5000 = euros 40000 ∧ fromGuarantor (euros 80000) false = some (euros 80000) := by decide

/-- First day of the effects. The judge can put them off until the judgment is final.
[RDLEG:2020:1 art. 393] «El convenio adquirirá eficacia desde la fecha de la sentencia que lo apruebe.» «retrasar esa eficacia a la fecha en que la sentencia de aprobación alcance firmeza» -/
def effectiveFrom (judgment : Date) (delayedUntilFinal : Option Date) : Date := delayedUntilFinal.getD judgment

/-! ## Breach -/

/-- [RDLEG:2020:1 art. 402] «Cualquier acreedor que estime incumplido el convenio en lo que le afecte podrá solicitar del juez la declaración de incumplimiento.» «cuya declaración podrá ser solicitada del juez por cualquier acreedor»

The second is for a breach of the limits set to the debtor's power over the estate. -/
def maySueForBreach (affected breaksLimitsOnDisposal : Bool) : Bool := affected || breaksLimitsOnDisposal

/-- Last day for the action; `none`: as long as performance has not been declared and published there is no end.
[RDLEG:2020:1 art. 403] «podrá ejercitarse desde que se produzca el incumplimiento y caducará a los dos meses contados desde la última publicación del auto de cumplimiento» -/
def sueUntil (performancePublished : Option Date) : Option Date := performancePublished.map (civilExpiry · (.months 2))

/-- What is left to claim once the breach is finally declared: cut and wait fall away, payments made stay valid.
[RDLEG:2020:1 art. 404] «las quitas, las esperas y cualesquiera otras modificaciones de los créditos que hubieran sido pactadas en el convenio quedarán sin efectos» «producirán plenos efectos los pagos realizados, las garantías de financiación constituidas y cualesquiera acuerdos societarios adoptados para dar cumplimiento a aquel»
[RDLEG:2020:1 art. 403] «el juez lo declarará resuelto y abrirá la fase de liquidación de la masa activa» -/
def claimAfterBreach (claim paid : NatCents) : NatCents := claim - paid

/-- A creditor of 80,000 euros under a cut of one half got 30,000 before the breach: 10,000 were still to come, now it is 50,000. -/
theorem breach_revives_the_cut :
    remaining (euros 80000) 5000 - euros 30000 = euros 10000 ∧ claimAfterBreach (euros 80000) (euros 30000) = euros 50000 := by decide

end SpanishLaw.Business.Composition
