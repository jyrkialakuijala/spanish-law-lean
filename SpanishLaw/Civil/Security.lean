import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Suretyship, pledge, antichresis, and the ban on the forfeiture pact

When a surety is bound, for how much and in what order; when he is free; what a creditor may do with a thing pledged to him.
The mortgage of land is in `Civil/Mortgage.lean`, consumer mortgage loans in `Civil/MortgageCredit.lean`, that of movables in `Civil/MovableSecurity.lean`.

COVERS CC 1822-1886
COVERS CCOM 439-442
LEFT OUT CC 1828: the court of the place of performance to which the surety submits; court rules on competence are not read here
LEFT OUT CC 1855: that the security given instead of a legal surety be enough is for the court
LEFT OUT CC 1857: free disposal of the goods and authority to charge them are one input
LEFT OUT CC 1862: criminal liability of who offers as free a thing that he knows to be charged
LEFT OUT CC 1867, 1869, 1870: care, expenses, defence and use of the thing while the pledge lasts; only the deposit on abuse is modelled
LEFT OUT CC 1874-1880: the mortgage; the same rules in the Ley Hipotecaria are in Civil/Mortgage.lean, only artt. 1875 and 1876 are touched here
LEFT OUT RDL:2012:6 3-bis: the measures of the code of good practice for the debtor himself are in Civil/MortgageCredit.lean
LEFT OUT RDL:2005:5 2, 4, 7, 8, 11: financial collateral; read only for whom, what and in which form it reaches, and for the appropriation clause

Regional civil law can have rules of its own on these securities: the module states the Civil Code.
-/

namespace SpanishLaw.Civil.Security

open SpanishLaw.Core

/-- `omega` on sums of money. -/
local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents] at *); omega))

/-! ## Suretyship: when it stands -/

/-- The obligation that is guaranteed. -/
inductive Principal where
  | valid
  /-- Its nullity can be claimed by a defence that is purely personal to the debtor, such as minority. -/
  | personalDefect
  /-- A loan made to a child of the family (*hijo de familia*). -/
  | loanToChild
  | void
  deriving DecidableEq, Repr

/-- [CC art. 1824] «La fianza no puede existir sin una obligación válida. Puede, no obstante, recaer sobre una obligación cuya nulidad pueda ser
    reclamada a virtud de una excepción puramente personal del obligado, como la de la menor edad. Exceptúase de la disposición del
    párrafo anterior el caso de préstamo hecho al hijo de familia.» -/
def Principal.canBeGuaranteed : Principal → Bool
  | .valid | .personalDefect => true
  | .loanToChild | .void => false

/-- A suretyship as agreed. `commercial`: its object is to secure a commercial contract. -/
structure Promise where
  express : Bool
  written : Bool
  commercial : Bool
  principal : Principal
  deriving DecidableEq, Repr

/-- Whether the surety is bound at all.
    [CC art. 1827] «La fianza no se presume: debe ser expresa y no puede extenderse a más de lo contenido en ella.»
    [CCOM art. 439] «Será reputado mercantil todo afianzamiento que tuviere por objeto asegurar el cumplimiento de un contrato mercantil, aun
    cuando el fiador no sea comerciante.»
    [CCOM art. 440] «El afianzamiento mercantil deberá constar por escrito, sin lo cual no tendrá valor ni efecto.» -/
def Promise.stands (p : Promise) : Bool :=
  p.express && p.principal.canBeGuaranteed && (!p.commercial || p.written)

/-- The same spoken words bind the surety of a private debt and not the one of a commercial contract, whoever he is. -/
theorem oral_promise (p : Principal) (h : p.canBeGuaranteed = true) :
    (Promise.mk true false false p).stands = true ∧ (Promise.mk true false true p).stands = false := by
  simp [Promise.stands, h]

/-- Fee of a commercial surety. [CCOM art. 441] «El afianzamiento mercantil será gratuito, salvo pacto en contrario.» A civil one: [CC art. 1823]
    «La fianza puede ser convencional, legal o judicial, gratuita o a título oneroso. Puede también constituirse, no sólo a favor del deudor
    principal, sino al del otro fiador, consintiéndolo, ignorándolo y aun contradiciéndolo éste.» -/
def feeDue (agreed : Option NatCents) : NatCents := agreed.getD 0

/-- Whether a paid commercial surety of a contract without term is still bound on `today`.
    [CCOM art. 442] «En los contratos por tiempo indefinido, pactada una retribución al fiador, subsistirá la fianza hasta que, por la terminación
    completa del contrato principal que se afiance, se cancelen definitivamente las obligaciones que nazcan de él, sea cual fuere su duración,
    a no ser que por pacto expreso se hubiere fijado plazo a la fianza.» -/
def paidSuretyStillBound (obligationsCancelled : Bool) (ownTerm : Option Date) (today : Date) : Bool :=
  !obligationsCancelled && match ownTerm with
    | none => true
    | some t => decide (today ≤ t)

/-- Whom a debtor who must give a surety has to present, and when he has to give another one.
    [CC art. 1828] «El obligado a dar fiador debe presentar persona que tenga capacidad para obligarse y bienes suficientes para responder de la
    obligación que garantiza.»
    [CC art. 1854] «El fiador que haya de darse por disposición de la ley o de providencia judicial, debe tener las cualidades prescritas en el
    artículo 1.828.» In that case [CC art. 1855] «se le admitirá en su lugar una prenda o hipoteca que se estime bastante para cubrir su
    obligación.» -/
def acceptableSurety (capable enoughGoods : Bool) : Bool := capable && enoughGoods

/-- [CC art. 1829] «Si el fiador viniere al estado de insolvencia, puede el acreedor pedir otro que reúna las cualidades exigidas en el artículo
    anterior. Exceptúase el caso de haber exigido y pactado el acreedor que se le diera por fiador una persona determinada.» -/
def replacementDue (suretyInsolvent creditorChosePerson : Bool) : Bool := suretyInsolvent && !creditorChosePerson

/-! ## How much -/

/-- What is claimed from the debtor, split by what a surety answers for. -/
structure Debt where
  principal : NatCents
  accessories : NatCents
  /-- Costs of the lawsuit before the surety was asked to pay, and after. -/
  costsBefore : NatCents
  costsAfter : NatCents
  deriving DecidableEq, Repr

/-- What the surety answers for. `limit`: the greatest amount in his promise, `none` for a simple or indefinite one.
    [CC art. 1827] «Si fuere simple o indefinida, comprenderá no sólo la obligación principal, sino todos sus accesorios, incluso los gastos del
    juicio, entendiéndose, respecto de éstos, que no responderá sino de los que se hayan devengado después que haya sido requerido el fiador para
    el pago.»
    [CC art. 1826] «El fiador puede obligarse a menos, pero no a más que el deudor principal, tanto en la cantidad como en lo oneroso de las
    condiciones. Si se hubiera obligado a más, se reducirá su obligación a los límites de la del deudor.»
    Reading adopted: an amount stated in the promise is its whole content, so it limits accessories and costs too. -/
def Debt.onSurety (d : Debt) (limit : Option NatCents) : NatCents :=
  let whole := d.principal + d.accessories + d.costsAfter
  match limit with
  | none => whole
  | some l => min l whole

def Debt.onDebtor (d : Debt) : NatCents := d.principal + d.accessories + d.costsBefore + d.costsAfter

/-- Whatever he promised, the surety owes no more than the debtor; too high a promise is cut down, not void. -/
theorem surety_owes_no_more (d : Debt) (l : Option NatCents) : d.onSurety l ≤ d.onDebtor := by
  cases l <;> simp only [Debt.onSurety, Debt.onDebtor] <;> cents

/-- The costs that arose before the surety was asked to pay are never his. -/
theorem early_costs_are_not_his (p a b₁ b₂ c : NatCents) (l : Option NatCents) :
    (Debt.mk p a b₁ c).onSurety l = (Debt.mk p a b₂ c).onSurety l := rfl

/-- A term of the suretyship that is heavier when the number is higher (an interest rate, a penalty). -/
def burdenOnSurety (onDebtor promised : Nat) : Nat := min onDebtor promised

/-- Guarantee of a future debt: possible, but no claim before the debt is liquid.
    [CC art. 1825] «Puede también prestarse fianza en garantía de deudas futuras, cuyo importe no sea aún conocido; pero no se podrá reclamar
    contra el fiador hasta que la deuda sea líquida.» No greatest amount is asked for. -/
def claimableAgainstSurety (due liquid : Bool) : Bool := due && liquid

/-! ## In what order: excussion and division -/

/-- Facts on which the benefit of excussion depends. -/
structure Position where
  waivedExpressly : Bool
  /-- He bound himself jointly and severally (*solidariamente*) with the debtor. -/
  jointWithDebtor : Bool
  debtorInInsolvencyProceedings : Bool
  /-- The debtor cannot be sued within Spain. -/
  debtorBeyondCourts : Bool
  /-- The surety was given by order of a court. -/
  judicial : Bool
  /-- He guarantees a loan secured by mortgage and is himself at the threshold of exclusion (art. 3 of Real Decreto-ley 6/2012; see
      `Civil/MortgageCredit.lean`). -/
  inExclusion : Bool
  deriving DecidableEq, Repr

/-- Whether the creditor must first exhaust the goods of the debtor.
    [CC art. 1830] «El fiador no puede ser compelido a pagar al acreedor sin hacerse antes excusión de todos los bienes del deudor.»
    [CC art. 1831] «La excusión no tiene lugar: 1.º Cuando el fiador haya renunciado expresamente a ella. 2.º Cuando se haya obligado
    solidariamente con el deudor. 3.º En el caso de quiebra o concurso del deudor. 4.º Cuando éste no pueda ser demandado judicialmente dentro
    del Reino.»
    [CC art. 1856] «El fiador judicial no puede pedir la excusión de bienes del deudor principal. El subfiador, en el mismo caso, no puede pedir
    ni la del deudor ni la del fiador.»
    [CC art. 1822] «Si el fiador se obligare solidariamente con el deudor principal, se observará lo dispuesto en la sección 4.ª, capítulo III,
    título I, de este libro.» A special law stands above these exceptions: [RDL:2012:6 art. 3-bis] «Los fiadores, avalistas e hipotecantes no
    deudores que se encuentren en el umbral de exclusión podrán exigir que la entidad agote el patrimonio del deudor principal» «antes de
    reclamarles la deuda garantizada, aun cuando en el contrato hubieran renunciado expresamente al beneficio de excusión.»
    Reading adopted: it holds also where the benefit is lost for another cause than the waiver that it names, and whether or not the principal
    debtor is at the threshold too (art. 2 of that act speaks of loans whose debtor is). -/
def Position.excussion (p : Position) : Bool :=
  p.inExclusion ||
    !(p.waivedExpressly || p.jointWithDebtor || p.debtorInInsolvencyProceedings || p.debtorBeyondCourts || p.judicial)

/-- What the surety did when the creditor asked him to pay. -/
structure Plea where
  /-- He raised the benefit as soon as he was asked to pay. -/
  atOnce : Bool
  /-- He pointed out goods of the debtor that can be realised in Spain. -/
  goodsInSpain : Bool
  /-- Their value covers the debt. -/
  enough : Bool
  /-- The creditor has already exhausted all that the principal debtor has. -/
  exhausted : Bool
  deriving DecidableEq, Repr

/-- Whether the surety can refuse to pay for now.
    [CC art. 1832] «Para que el fiador pueda aprovecharse del beneficio de la excusión, debe oponerlo al acreedor luego que éste le requiera para
    el pago, y señalarle bienes del deudor realizables dentro del territorio español, que sean suficientes para cubrir el importe de la deuda.»
    To be sued together with the debtor does not take the benefit away: [CC art. 1834] «quedará siempre a salvo el beneficio de excusión, aunque
    se dé sentencia contra los dos.» The special rule for sureties in exclusion names none of these conditions, but it too is only a
    postponement: once the goods of the debtor are exhausted the surety pays. -/
def mayRefuse (p : Position) (x : Plea) : Bool :=
  !x.exhausted && (p.inExclusion || (p.excussion && x.atOnce && x.goodsInSpain && x.enough))

/-- The benefit puts off the payment and never ends the debt of the surety. -/
theorem excussion_only_postpones (p : Position) (x : Plea) (h : x.exhausted = true) : mayRefuse p x = false := by
  simp [mayRefuse, h]

/-- A clause of joint and several liability or a waiver is enough to lose the benefit, whatever goods the debtor has. -/
theorem joint_surety_pays_first (p : Position) (x : Plea) (n : p.inExclusion = false)
    (h : p.jointWithDebtor = true ∨ p.waivedExpressly = true) : mayRefuse p x = false := by
  rcases h with h | h <;> simp [mayRefuse, Position.excussion, h, n]

/-- The waiver that every printed form contains is worth nothing against a surety in exclusion. -/
theorem waiver_fails_in_exclusion (p : Position) (x : Plea) (h : p.inExclusion = true) (g : x.exhausted = false) : mayRefuse p x = true := by
  simp [mayRefuse, h, g]

/-- What a careless creditor bears himself after a complete plea.
    [CC art. 1833] «el acreedor negligente en la excusión de los bienes señalados es responsable, hasta donde ellos alcancen, de la insolvencia
    del deudor que por aquel descuido resulte.» -/
def lossOnCreditor (goodsShown lossByNeglect : NatCents) : NatCents := min goodsShown lossByNeglect

/-- The surety of a surety. [CC art. 1836] «El fiador de un fiador goza del beneficio de excusión, tanto respecto del fiador como del deudor
    principal.» He pays only when both benefits are gone. -/
def subSuretyMayRefuse (towardsDebtor towardsSurety : Position) (x y : Plea) : Bool :=
  mayRefuse towardsDebtor x || mayRefuse towardsSurety y

/-- Part of a sum by weight, rounded down to the cent. -/
def part (sum weight total : Nat) : Nat := sum * weight / total

private theorem parts_scaled (sum total : Nat) (ws : List Nat) :
    (ws.map (part sum · total)).sum * total ≤ sum * ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

/-- The parts never add up to more than the sum. -/
theorem parts_le_sum (sum : Nat) (ws : List Nat) (h : 0 < ws.sum) : (ws.map (part sum · ws.sum)).sum ≤ sum :=
  Nat.le_of_mul_le_mul_right (parts_scaled sum ws.sum ws) h

/-- What the creditor can ask of one of several sureties of the same debt. `weight` of `total`: the part that falls on him. `loses`: one of the
    causes that take away excussion is present in the position of this surety.
    [CC art. 1837] «Siendo varios los fiadores de un mismo deudor y por una misma deuda, la obligación a responder de ella se divide entre todos.
    El acreedor no puede reclamar a cada fiador sino la parte que le corresponda satisfacer, a menos que se haya estipulado expresamente la
    solidaridad. El beneficio de división contra los cofiadores cesa en los mismos casos y por las mismas causas que el de excusión contra el
    deudor principal.» Reading adopted: a surety in exclusion, who keeps excussion, keeps division with it; art. 3-bis of Real Decreto-ley 6/2012
    speaks of excussion only. -/
def claimOnCosurety (sum weight total : Nat) (jointAmongSureties : Bool) (p : Position) : Nat :=
  if jointAmongSureties || !p.excussion then sum else part sum weight total

/-- Insolvency of the debtor costs a co-surety both benefits at once: he can be asked for the whole although he promised nothing jointly. -/
theorem insolvency_ends_division (sum w t : Nat) (p : Position) (n : p.inExclusion = false)
    (h : p.debtorInInsolvencyProceedings = true) : claimOnCosurety sum w t false p = sum := by
  simp [claimOnCosurety, Position.excussion, h, n]

/-! ## Recourse of the surety -/

/-- A payment by the surety. Interest, expenses and damages are inputs: the interest is the legal one from the day on which the debtor learned of the
    payment, the expenses those after the debtor learned that the surety had been asked to pay. -/
structure Payment where
  debt : NatCents
  paid : NatCents
  /-- He settled with the creditor. -/
  settled : Bool
  interestSinceNotice : NatCents
  expensesSinceNotice : NatCents
  damages : NatCents
  deriving DecidableEq, Repr

/-- What the debtor owes to the surety who paid.
    [CC art. 1838] «El fiador que paga por el deudor debe ser indemnizado por éste. La indemnización comprende: 1.º La cantidad total de la
    deuda. 2.º Los intereses legales de ella desde que se haya hecho saber el pago al deudor, aunque no los produjese para el acreedor. 3.º Los
    gastos ocasionados al fiador después de poner éste en conocimiento del deudor que ha sido requerido para el pago. 4.º Los daños y perjuicios,
    cuando procedan.» «La disposición de este artículo tiene lugar aunque la fianza se haya dado ignorándolo el deudor.»
    [CC art. 1839] «El fiador se subroga por el pago en todos los derechos que el acreedor tenía contra el deudor. Si ha transigido con el
    acreedor, no puede pedir al deudor más de lo que realmente haya pagado.»
    Reading adopted: after a settlement the cap falls on the sum of the debt, and interest, expenses and damages come on top. -/
def Payment.indemnity (p : Payment) : NatCents :=
  (if p.settled then min p.debt p.paid else p.debt) + p.interestSinceNotice + p.expensesSinceNotice + p.damages

/-- The surety who gets a discount in a settlement cannot keep it. -/
theorem no_gain_by_settlement (p : Payment) (h : p.settled = true) :
    p.indemnity ≤ p.paid + p.interestSinceNotice + p.expensesSinceNotice + p.damages := by
  simp only [Payment.indemnity, h, ite_true]; cents

/-- Whether the recourse is open on `today`. `told`: the surety told the debtor of the payment.
    [CC art. 1841] «Si la deuda era a plazo y el fiador la pagó antes de su vencimiento, no podrá exigir reembolso del deudor hasta que el plazo
    venza.»
    [CC art. 1842] «Si el fiador ha pagado sin ponerlo en noticia del deudor, y éste, ignorando el pago, lo repite por su parte, no queda al
    primero recurso alguno contra el segundo, pero sí contra el acreedor.»
    [CC art. 1840] «Si el fiador paga sin ponerlo en noticia del deudor, podrá éste hacer valer contra él todas las excepciones que hubiera
    podido oponer al acreedor al tiempo de hacerse el pago.» `defenceAgainstCreditor`: the debtor had one that would have defeated the claim. -/
def recourseOpen (told debtorPaidAgainUnaware defenceAgainstCreditor : Bool) (dueOn : Option Date) (today : Date) : Bool :=
  (told || !(debtorPaidAgainUnaware || defenceAgainstCreditor)) && match dueOn with
    | none => true
    | some d => decide (d ≤ today)

/-- A surety who told the debtor loses nothing by the later conduct of the debtor or by his defences. -/
theorem notice_protects (a b : Bool) (t : Date) : recourseOpen true a b none t = true := by cases a <;> cases b <;> rfl

/-- Why a surety who has not yet paid can already turn against the debtor. -/
inductive ReliefGround where
  | suedForPayment
  | debtorInsolvent
  /-- The debtor promised to free him by a day. -/
  | releasePromised (by_ : Date)
  | debtDue (on : Date)
  /-- The debt has no fixed term. `longerByNature`: it cannot end before more than ten years. -/
  | noTerm (since : Date) (longerByNature : Bool)
  deriving DecidableEq, Repr

/-- [CC art. 1843] «El fiador, aun antes de haber pagado, puede proceder contra el deudor principal: 1.º Cuando se ve demandado judicialmente
    para el pago. 2.º En caso de quiebra, concurso o insolvencia. 3.º Cuando el deudor se ha obligado a relevarle de la fianza en un plazo
    determinado, y este plazo ha vencido. 4.º Cuando la deuda ha llegado a hacerse exigible, por haber cumplido el plazo en que debe
    satisfacerse. 5.º Al cabo de diez años, cuando la obligación principal no tiene término fijo para su vencimiento, a menos que sea de tal
    naturaleza que no pueda extinguirse sino en un plazo mayor de los diez años.» What he gets is «relevación de la fianza o una garantía que lo
    ponga a cubierto» and not the money. -/
def ReliefGround.open_ (today : Date) : ReliefGround → Bool
  | .suedForPayment | .debtorInsolvent => true
  | .releasePromised d => decide (d < today)
  | .debtDue d => decide (d ≤ today)
  | .noTerm since longer => !longer && decide (civilExpiry since (.years 10) ≤ today)

/-- Suretyship of 1 March 2017 for a credit without term: relief from 1 March 2027. -/
theorem relief_after_ten_years :
    (ReliefGround.noTerm ⟨2017, 3, 1⟩ false).open_ ⟨2027, 2, 28⟩ = false ∧
    (ReliefGround.noTerm ⟨2017, 3, 1⟩ false).open_ ⟨2027, 3, 1⟩ = true ∧
    (ReliefGround.noTerm ⟨2017, 3, 1⟩ true).open_ ⟨2030, 3, 1⟩ = false := by decide

/-- What a surety who paid can ask of each other surety under art. 1844. `solvent`: weights of the sureties who can pay, himself included. Not
    modelled: sureties who bound themselves jointly and severally among themselves, and the recourse of joint debtors in art. 1145.
    [CC art. 1844] «Cuando son dos o más los fiadores de un mismo deudor y por una misma deuda, el que de ellos haya pagado podrá reclamar de
    cada uno de los otros la parte que proporcionalmente le corresponda satisfacer. Si alguno de ellos resultare insolvente, la parte de éste
    recaerá sobre todos en la misma proporción. Para que pueda tener lugar la disposición de este artículo, es preciso que se haya hecho el pago
    en virtud de demanda judicial, o hallándose el deudor principal en estado de concurso o quiebra.»
    [CC art. 1845] «podrán los cofiadores oponer al que pagó las mismas excepciones que habrían correspondido al deudor principal contra el
    acreedor y que no fueren puramente personales del mismo deudor.»
    [CC art. 1846] «El subfiador, en caso de insolvencia del fiador por quien se obligó, queda responsable a los cofiadores en los mismos
    términos que lo estaba el fiador.» -/
def contribution (paid weight : Nat) (solvent : List Nat) (judicialDemand debtorInProceedings : Bool) : Nat :=
  if judicialDemand || debtorInProceedings then part paid weight solvent.sum else 0

/-- Three equal sureties, 9,000 euros paid on a judicial demand: 3,000 each; if one is insolvent, 4,500. Paid without a demand: nothing. -/
theorem contribution_example :
    contribution (euros 9000) 1 [1, 1, 1] true false = euros 3000 ∧
    contribution (euros 9000) 1 [1, 1] true false = euros 4500 ∧
    contribution (euros 9000) 1 [1, 1, 1] false false = 0 := by decide

/-- FINDING: a surety who pays a debt that is due as soon as he is asked, without waiting to be sued and while the debtor is not in insolvency
    proceedings, has no claim against the other sureties under art. 1844, although he saved them the costs of the lawsuit. (Art. 1839 still gives
    him the rights of the creditor against the debtor; joint debtors have a recourse of their own in art. 1145.) -/
theorem prompt_payment_loses_contribution (paid w : Nat) (ws : List Nat) : contribution paid w ws false false = 0 := rfl

/-! ## End of the suretyship -/

/-- Something that happens between creditor, debtor and sureties. -/
inductive Event where
  | principalExtinguished
  /-- The creditor gave the debtor more time. -/
  | extension (suretyConsented : Bool)
  /-- By an act of the creditor the surety can no longer step into his rights, mortgages and privileges. -/
  | subrogationLostByCreditor
  /-- The creditor took land or other things in payment; `evicted`: he lost them later to a better title. -/
  | propertyTakenInPayment (voluntarily evicted : Bool)
  /-- The debtor inherits from the surety or the reverse; seen from the surety of the surety. -/
  | mergerSeenBySubSurety
  /-- The debtor settled with the creditor; the surety did not want it. -/
  | settlementByDebtorAgainstHisWill
  deriving DecidableEq, Repr

/-- Whether it frees the surety.
    [CC art. 1847] «La obligación del fiador se extingue al mismo tiempo que la del deudor, y por las mismas causas que las demás obligaciones.»
    [CC art. 1851] «La prórroga concedida al deudor por el acreedor sin el consentimiento del fiador extingue la fianza.»
    [CC art. 1852] «Los fiadores, aunque sean solidarios, quedan libres de su obligación siempre que por algún hecho del acreedor no puedan
    quedar subrogados en los derechos, hipotecas y privilegios del mismo.»
    [CC art. 1849] «Si el acreedor acepta voluntariamente un inmueble, u otros cualesquiera efectos en pago de la deuda, aunque después los
    pierda por evicción, queda libre el fiador.»
    [CC art. 1848] «La confusión que se verifica en la persona del deudor y en la del fiador cuando uno de ellos hereda al otro, no extingue la
    obligación del subfiador.»
    [CC art. 1835] «La transacción hecha por el fiador con el acreedor no surte efecto para con el deudor principal. La hecha por éste tampoco
    surte efecto para con el fiador, contra su voluntad.» So a settlement does not bind him; that it frees him the article does not say. -/
def Event.frees : Event → Bool
  | .principalExtinguished => true
  | .extension consented => !consented
  | .subrogationLostByCreditor => true
  | .propertyTakenInPayment v _ => v
  | .mergerSeenBySubSurety => false
  | .settlementByDebtorAgainstHisWill => false

/-- More time for the debtor, which seems a favour to all, ends the suretyship: the creditor needs the consent of the surety for it. -/
theorem extension_frees_iff (c : Bool) : (Event.extension c).frees = true ↔ c = false := by cases c <;> decide

/-- What the others still owe after the creditor let one of the sureties go without their consent.
    [CC art. 1850] «La liberación hecha por el acreedor a uno de los fiadores sin el consentimiento de los otros aprovecha a todos hasta donde
    alcance la parte del fiador a quien se ha otorgado.» With consent the article gives no answer. -/
def afterRelease (sum shareReleased : NatCents) (othersConsented : Bool) : Option NatCents :=
  if othersConsented then none else some (sum - shareReleased)

/-- Defences of the debtor in the hands of the surety. [CC art. 1853] «El fiador puede oponer al acreedor todas las excepciones que competan al deudor
    principal y sean inherentes a la deuda; mas no las que sean puramente personales del deudor.» -/
def suretyMayRaise (inherentToDebt purelyPersonal : Bool) : Bool := inherentToDebt && !purelyPersonal

/-! ## Pledge -/

/-- What a contract of pledge needs. -/
structure Pledge where
  securesObligation : Bool
  ownedByGrantor : Bool
  /-- The grantor can dispose of his goods or is authorised by law. He may be a third person who is not the debtor. -/
  mayDispose : Bool
  /-- The creditor, or a third person agreed on, holds the thing. -/
  possessionGiven : Bool
  inCommerce : Bool
  canBePossessed : Bool
  companionAnimal : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1857] «Son requisitos esenciales de los contratos de prenda e hipoteca: 1.º Que se constituya para asegurar el cumplimiento de una
    obligación principal. 2.º Que la cosa pignorada o hipotecada pertenezca en propiedad al que la empeña o hipoteca. 3.º Que las personas que
    constituyan la prenda o hipoteca tengan la libre disposición de sus bienes o, en caso de no tenerla, se hallen legalmente autorizadas al
    efecto. Las terceras personas extrañas a la obligación principal pueden asegurar ésta pignorando o hipotecando sus propios bienes.»
    [CC art. 1863] «se necesita, para constituir el contrato de prenda, que se ponga en posesión de ésta al acreedor, o a un tercero de común
    acuerdo.»
    [CC art. 1864] «Pueden darse en prenda todas las cosas muebles que están en el comercio, con tal que sean susceptibles de posesión. En ningún
    caso podrán ser objeto de prenda los animales de compañía.» Any debt can be secured: [CC art. 1861] «toda clase de obligaciones, ya sean
    puras, ya estén sujetas a condición suspensiva o resolutoria.» -/
def Pledge.valid (p : Pledge) : Bool :=
  p.securesObligation && p.ownedByGrantor && p.mayDispose && p.possessionGiven && p.inCommerce && p.canBePossessed && !p.companionAnimal

/-- Whether it also works against third persons. [CC art. 1865] «No surtirá efecto la prenda contra tercero si no consta por instrumento público
    la certeza de la fecha.» -/
def Pledge.againstThirdPersons (p : Pledge) (dateCertainByPublicInstrument : Bool) : Bool := p.valid && dateCertainByPublicInstrument

/-- A pledge left in the hands of the debtor is no pledge under the Code, however solemn the deed. -/
theorem no_pledge_without_possession (p : Pledge) (deed : Bool) (h : p.possessionGiven = false) : p.againstThirdPersons deed = false := by
  simp [Pledge.againstThirdPersons, Pledge.valid, h]

/-- What a mere promise to pledge or mortgage gives. [CC art. 1862] «La promesa de constituir prenda o hipoteca sólo produce acción personal entre los
    contratantes» -/
inductive Effect where
  | realRight
  | personalAction
  deriving DecidableEq, Repr

def effectOf (merePromise : Bool) : Effect := if merePromise then .personalAction else .realRight

/-- Whether the creditor can keep the thing because of a second debt. `contracted`: the day on which the same debtor took on the second debt with
    the same creditor, `dueOn`: when it can be claimed, `firstPaidOn`: when the first was paid.
    [CC art. 1866] «Si mientras el acreedor retiene la prenda, el deudor contrajese con él otra deuda exigible antes de haberse pagado la
    primera, podrá aquél prorrogar la retención hasta que se les satisfagan ambos créditos, aunque no se hubiese estipulado la sujeción de la
    prenda a la seguridad de la segunda deuda.» -/
def retainsForSecondDebt (pledgedOn contracted dueOn firstPaidOn : Date) : Bool :=
  decide (pledgedOn ≤ contracted) && decide (contracted ≤ firstPaidOn) && decide (dueOn < firstPaidOn)

/-- Whether the debtor can ask for the thing. [CC art. 1871] «No puede el deudor pedir la restitución de la prenda contra la voluntad del
    acreedor mientras no pague la deuda y sus intereses, con las expensas en su caso.»
    [CC art. 1860] «La prenda y la hipoteca son indivisibles, aunque la deuda se divida entre los causahabientes del deudor o del acreedor.» «Se
    exceptúa de estas disposiciones el caso en que, siendo varias las cosas dadas en hipoteca o en prenda, cada una de ellas garantice solamente
    una porción determinada del crédito.» `ownPart`: the part of the debt that this thing alone secures, if there is one. -/
def mayAskBack (owedInAll paidInAll : NatCents) (ownPart : Option (NatCents × NatCents)) : Bool :=
  match ownPart with
  | none => decide (owedInAll ≤ paidInAll)
  | some (part, paidOnPart) => decide (part ≤ paidOnPart)

/-- An heir of the debtor who pays his half gets no half of the security back. -/
theorem indivisible (owed paid : NatCents) (h : paid < owed) : mayAskBack owed paid none = false := by
  simp [mayAskBack]; cents

/-- Misuse. [CC art. 1870] «El acreedor no podrá usar la cosa dada en prenda sin autorización del dueño, y si lo hiciere o abusare de ella en
    otro concepto, puede el segundo pedir que se la constituya en depósito.» -/
def depositDue (used authorised abusedOtherwise : Bool) : Bool := (used && !authorised) || abusedOtherwise

/-- Income of the thing, first on interest, then on capital: the interest and the capital that remain. The same order holds for the fruits of
    land in antichresis.
    [CC art. 1868] «Si la prenda produce intereses, compensará el acreedor los que perciba con los que se le deben; y, si no se le deben, o en
    cuanto excedan de los legítimamente debidos, los imputará al capital.»
    [CC art. 1881] «Por la anticresis el acreedor adquiere el derecho de percibir los frutos de un inmueble de su deudor, con la obligación de
    aplicarlos al pago de los intereses, si se debieren, y después al del capital de su crédito.» -/
def impute (income interest capital : NatCents) : NatCents × NatCents :=
  (interest - income, capital - (income - interest))

/-- No cent is lost: what the income pays off is what the two debts lose. -/
theorem impute_conserves (i n c : NatCents) (h : i ≤ n + c) : (impute i n c).1 + (impute i n c).2 + i = n + c := by
  simp only [impute]; cents

/-- No capital is paid off while interest is owed. -/
theorem interest_first (i n c : NatCents) (h : i ≤ n) : (impute i n c).2 = c := by
  simp only [impute]; cents

/-! ## The creditor cannot make himself the owner -/

/-- Whom the special rules reach: a natural person is outside them unless a party is a market or settlement body.
    [RDL:2005:5 art. 4] «Este capítulo no será aplicable a los acuerdos de garantías financieras cuando alguna de las partes contractuales sea
    una persona física, excepto cuando tales acuerdos de garantías financieras se celebren por alguna de las entidades a que se refiere el
    apartado 1.d)» «una de las partes sea una persona jurídica no incluida en ninguna de las categorías relacionadas en el apartado 1, siempre
    que la otra parte pertenezca a alguna de dichas categorías.» `listed`: the party is of a category of paragraph 1. -/
def financialCollateralReaches (naturalPersonIsParty partyIsMarketBody oneListed bothLegalOrListed : Bool) : Bool :=
  oneListed && (if naturalPersonIsParty then partyIsMarketBody else bothLegalOrListed)

/-- What the special rules may be applied to. [RDL:2005:5 art. 7] «El objeto de la garantía financiera que se aporte debe consistir
    exclusivamente en: a) Efectivo, entendiendo por tal el dinero abonado en cuenta en cualquier divisa. b) Valores negociables y otros
    instrumentos financieros» «c) Derechos de crédito» «No obstante, no podrán ser objeto de garantía financiera los derechos de crédito en los
    que el deudor sea un consumidor, una pequeña empresa o una microempresa, tal y como se definen en la normativa vigente, salvo en el caso de
    que el beneficiario o el prestador de la garantía sea alguna de las entidades enumeradas en la letra b) del apartado 1 del artículo 4 de este
    Real Decreto-ley.» -/
inductive Collateral where
  | cash
  | securities
  | credit (againstConsumerOrSmallFirm partyIsCentralBank : Bool)
  | otherThing
  deriving DecidableEq, Repr

def Collateral.eligible : Collateral → Bool
  | .cash | .securities => true
  | .credit weak bank => !weak || bank
  | .otherThing => false

/-- A pledge that claims to be financial collateral under Real Decreto-ley 5/2005. -/
structure FinancialPledge where
  /-- Art. 4 is met: see `financialCollateralReaches`. -/
  partiesReached : Bool
  object : Collateral
  /-- The agreement is in writing or an equivalent form, and so is the record that the object was handed over. -/
  written : Bool
  /-- The object is in the hands or under the control of the creditor. -/
  provided : Bool
  appropriationAgreed : Bool
  /-- The agreement says how the securities or credits are valued. -/
  valuationAgreed : Bool
  deriving DecidableEq, Repr

/-- Whether the special rules govern this pledge at all; if not, it is an ordinary pledge.
    [RDL:2005:5 art. 3] «Este capítulo será aplicable exclusivamente, siempre que reúnan los requisitos en él exigidos, a:»
    [RDL:2005:5 art. 8] «Los acuerdos de garantía financiera regulados en este Capítulo deberán constar por escrito o de forma jurídicamente
    equivalente, sin que pueda exigirse ninguna otra formalidad para su constitución, validez, eficacia frente a terceros, ejecutabilidad o
    admisibilidad como prueba.» «La constitución del derecho de garantía requerirá, además del acuerdo a que se refiere el apartado anterior, la
    aportación del activo objeto de la garantía y constancia de ello por escrito o forma jurídicamente equivalente.» So neither the public
    instrument of art. 1865 nor a notary is needed here. -/
def FinancialPledge.isFinancialCollateral (f : FinancialPledge) : Bool :=
  f.partiesReached && f.object.eligible && f.written && f.provided

/-- Where a clause stands that gives the thing to the creditor if the debt is not paid. -/
inductive Setting where
  /-- With or without handing over the thing (*prenda sin desplazamiento*): the article speaks of pledge, and the act of 1954 has no rule of its own. -/
  | pledge
  | mortgage
  | antichresis
  | financial (f : FinancialPledge)
  deriving DecidableEq, Repr

/-- Whether the forfeiture clause stands.
    [CC art. 1859] «El acreedor no puede apropiarse las cosas dadas en prenda o hipoteca, ni disponer de ellas.» What follows from a clause
    against it says
    [CC art. 6] «Los actos contrarios a las normas imperativas y a las prohibitivas son nulos de pleno derecho, salvo que en ellas se establezca
    un efecto distinto para el caso de contravención.»
    [CC art. 1884] «El acreedor no adquiere la propiedad del inmueble por falta de pago de la deuda dentro del plazo convenido. Todo pacto en
    contrario será nulo.»
    [RDL:2005:5 art. 11] «La apropiación será posible cuando: a) Se haya previsto entre las partes en el acuerdo de garantía financiera, y b) Las
    partes hayan previsto en el acuerdo de garantía las modalidades de valoración de los valores negociables u otros instrumentos financieros y
    los derechos de crédito.» Money on account is not appropriated but set off: «Si se trata de efectivo, mediante compensación de su importe o
    utilizándolo para ejecutar las obligaciones financieras principales.» That needs no clause on its value.
    Reading adopted: art. 1859 is a prohibition in the sense of art. 6, so the clause is void although the article does not say so itself.
    Not modelled: [RDL:2005:5 art. 2] «Las disposiciones del presente Capítulo se entenderán sin perjuicio de la normativa aplicable sobre crédito
    al consumo y la normativa sobre recuperación y resolución de entidades de crédito y empresas de servicios de inversión.» Collateral with
    transfer of ownership (art. 6.2 of that act) makes the creditor owner from the start, so the question does not arise. -/
def forfeitureClauseStands : Setting → Bool
  | .pledge | .mortgage | .antichresis => false
  | .financial f => f.isFinancialCollateral && f.appropriationAgreed && (f.object == .cash || f.valuationAgreed)

/-- Outside financial collateral no wording saves the clause. -/
theorem forfeiture_only_in_financial_collateral (s : Setting) (h : forfeitureClauseStands s = true) :
    ∃ f, s = .financial f ∧ f.isFinancialCollateral = true ∧ f.appropriationAgreed = true := by
  cases s with
  | financial f =>
      simp only [forfeitureClauseStands, Bool.and_eq_true] at h
      exact ⟨f, rfl, h.1.1, h.1.2⟩
  | _ => simp [forfeitureClauseStands] at h

/-- Calling the contract financial collateral does not help where a natural person is the debtor of a bank, or where a car is pledged. -/
theorem name_does_not_save_the_clause :
    forfeitureClauseStands (.financial ⟨financialCollateralReaches true false true false, .securities, true, true, true, true⟩) = false ∧
    forfeitureClauseStands (.financial ⟨financialCollateralReaches false false true true, .otherThing, true, true, true, true⟩) = false ∧
    forfeitureClauseStands (.financial ⟨financialCollateralReaches false false true true, .securities, true, true, true, true⟩) = true := by
  decide

/-! ## Sale of the pledge before a notary -/

/-- Where the sale stands. Each auction is public, before a notary, and the debtor and the owner are summoned. -/
inductive Sale where
  | firstAuctionFailed
  | secondAuctionFailed
  /-- After the second failed auction the creditor made himself the owner. -/
  | taken
  | sold (price : NatCents)
  deriving DecidableEq, Repr

inductive NextStep where
  | secondAuctionOnly
  /-- The creditor can make himself the owner and must then give a receipt for the whole claim. -/
  | mayTakeThing
  | payFromPrice
  | nothingMore
  deriving DecidableEq, Repr

/-- [CC art. 1872] «El acreedor a quien oportunamente no hubiese sido satisfecho su crédito, podrá proceder ante Notario a la enajenación de la
    prenda. Esta enajenación habrá de hacerse precisamente en subasta pública y con citación del deudor y del dueño de la prenda en su caso. Si
    en la primera subasta no hubiese sido enajenada la prenda, podrá celebrarse una segunda con iguales formalidades; y, si tampoco diere
    resultado, podrá el acreedor hacerse dueño de la prenda. En este caso estará obligado a dar carta de pago de la totalidad de su crédito.»
    Not modelled: securities traded on a market, sold as the Code of Commerce provides; pawnshops: [CC art. 1873] «se observarán las leyes y
    reglamentos especiales que les conciernan y, subsidiariamente, las disposiciones de este título.» That the thing can be sold is of the
    essence:
    [CC art. 1858] «vencida la obligación principal, puedan ser enajenadas las cosas en que consiste la prenda o hipoteca para pagar al
    acreedor.» -/
def Sale.next : Sale → NextStep
  | .firstAuctionFailed => .secondAuctionOnly
  | .secondAuctionFailed => .mayTakeThing
  | .taken => .nothingMore
  | .sold _ => .payFromPrice

/-- What is still owed after the sale, or after the creditor took the thing. -/
def owedAfter (claim : NatCents) : Sale → NatCents
  | .firstAuctionFailed | .secondAuctionFailed => claim
  | .taken => 0
  | .sold price => claim - price

/-- FINDING: a creditor who takes the thing after two failed auctions discharges the whole claim whatever it is worth: a ring of 100 euros ends a debt of 10,000,
    while the same ring sold for 100 euros at the auction leaves 9,900 owed. Art. 1872 speaks neither of a rest of the debt nor of a surplus for
    the owner. -/
theorem taking_is_worth_the_whole_claim (claim price : NatCents) (h : price < claim) :
    owedAfter claim .taken = 0 ∧ 0 < owedAfter claim (.sold price) := by
  simp only [owedAfter, true_and]; cents

/-! ## Antichresis -/

/-- What the creditor can keep of the fruits for taxes, charges and necessary repairs. `debtorBearsTaxes`: a pact to the contrary.
    [CC art. 1882] «El acreedor, salvo pacto en contrario, está obligado a pagar las contribuciones y cargas que pesen sobre la finca. Lo está
    asimismo a hacer los gastos necesarios para su conservación y reparación. Se deducirán de los frutos las cantidades que emplee en uno y otro
    objeto.»
    Reading adopted: the pact is about taxes and charges, not about the repairs of the second sentence. -/
def netFruits (fruits taxes repairs : NatCents) (debtorBearsTaxes : Bool) : NatCents :=
  fruits - ((if debtorBearsTaxes then 0 else taxes) + repairs)

/-- [CC art. 1883] «El deudor no puede readquirir el goce del inmueble sin haber pagado antes enteramente lo que debe a su acreedor. Pero éste,
    para librarse de las obligaciones que le impone el artículo anterior, puede siempre obligar al deudor a que entre de nuevo en el goce de la
    finca, salvo pacto en contrario.» -/
def landGoesBack (owed : NatCents) (creditorWantsToReturn pactAgainstReturn : Bool) : Bool :=
  owed == 0 || (creditorWantsToReturn && !pactAgainstReturn)

/-- Interest set off against fruits as such, whatever either is worth. [CC art. 1885] «Los contratantes pueden estipular que se compensen los
    intereses de la deuda con los frutos de la finca dada en anticresis.»
    [CC art. 1886] «Son aplicables a este contrato el último párrafo del artículo 1.857, el párrafo 2.º del artículo 1.866 y los artículos 1.860
    y 1.861.» -/
def interestAndFruits (setOffAgreed : Bool) (fruits interest capital : NatCents) : NatCents × NatCents :=
  if setOffAgreed then (0, capital) else impute fruits interest capital

/-- With the set-off the fruits never reach the capital, however rich the harvest. -/
theorem set_off_leaves_capital (f i c : NatCents) : (interestAndFruits true f i c).2 = c := rfl

/-- What the creditor can do when the debt is not paid: [CC art. 1884] «el acreedor en este caso podrá pedir, en la forma que previene la Ley de
    Enjuiciamiento Civil, el pago de la deuda o la venta del inmueble.» A mortgage needs more than the deed: [CC art. 1875] «es indispensable,
    para que la hipoteca quede válidamente constituida, que el documento en que se constituya sea inscrito en el Registro de la Propiedad.» -/
inductive Remedy where
  | payment
  | saleOfLand
  | keepLand
  deriving DecidableEq, Repr

def Remedy.openInAntichresis : Remedy → Bool
  | .payment | .saleOfLand => true
  | .keepLand => false

/-- The clause and the remedy agree: where the clause is void, keeping the land is no remedy. -/
theorem no_way_to_keep : Remedy.openInAntichresis .keepLand = forfeitureClauseStands .antichresis := rfl

end SpanishLaw.Civil.Security
