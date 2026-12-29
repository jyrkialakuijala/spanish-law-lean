import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Insolvency

/-!
# Restructuring before insolvency: notice of negotiations, plans, classes, majorities, homologation

Book two of the Insolvency Act. Very small businesses are under book three (`Business/SmallBusinessInsolvency`); the protection of new financing against avoidance is in
`Business/Avoidance`, its rank in `Business/CreditorsRanking`.

COVERS RDLEG:2020:1 583-585, 588, 595-613, 616-618, 620-621, 623-624, 629-631, 634-640, 647, 649, 651-652, 654-656, 661, 664, 671, 672-673, 682-684
COVERS RDLEG:2020:1 616-bis, 624-bis
LEFT OUT RDLEG:2020:1 599: see `Business/FinancialGuarantees`
LEFT OUT RDLEG:2020:1 604, 607: resumption after three months, papers for the extension
LEFT OUT RDLEG:2020:1 608: who can have the extension lifted
LEFT OUT RDLEG:2020:1 610: handling of the applications of creditors after the month of grace
LEFT OUT RDLEG:2020:1 617: claims in another currency, credit lines, contingent claims
LEFT OUT RDLEG:2020:1 630: how the votes are counted when the pact finds no majority
LEFT OUT RDLEG:2020:1 620, 621: disputes on terminated contracts, managers' severance
LEFT OUT RDLEG:2020:1 623: which claims are financial
LEFT OUT RDLEG:2020:1 631: convening a meeting after the application, challenge, no pre-emption right
LEFT OUT RDLEG:2020:1 635: procedure
LEFT OUT RDLEG:2020:1 672: papers and cost of the expert
LEFT OUT RDLEG:2020:1 684: official form
-/

namespace SpanishLaw.Business.Restructuring

open SpanishLaw.Core
open SpanishLaw.Business.Insolvency (State)

/-! ## Who and when -/

inductive Debtor where
  /-- A person or company that carries on a business or profession. -/
  | business
  /-- A business that book three calls a very small one. -/
  | microenterprise
  /-- A natural person without business or profession. -/
  | privatePerson
  /-- Insurers, banks, investment firms, collective investment, central counterparties, depositories and other institutions under the rules of bank resolution. -/
  | financialInstitution
  | publicEntity
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 583] «Cualquier persona natural o jurídica que lleve a cabo una actividad empresarial o profesional podrá efectuar la comunicación de apertura de negociaciones con los acreedores o solicitar directamente la
    homologación de un plan de reestructuración de conformidad con lo previsto en este libro.» «No quedan comprendidos en el presupuesto subjetivo del apartado 1 los deudores que constituyan: a) Empresas de seguros o de reaseguros» «Entidades
    de crédito» «Los deudores incluidos en el ámbito de aplicación del libro tercero se sujetarán exclusivamente a las disposiciones de ese libro.» «Lo dispuesto en el libro segundo se entenderá sin perjuicio de los requisitos de garantía para la
    protección de los fondos recibidos de los usuarios de servicios de pago» From 25 January 2027 the last sentence moves to art. 616, which then keeps the money of payment users out of every plan. -/
def Debtor.mayRestructure : Debtor → Bool
  | .business => true
  | _ => false

/-- Whether a notice of negotiations can be given. [RDLEG:2020:1 art. 584] «procederán cuando el deudor se encuentre en probabilidad de insolvencia, insolvencia inminente o insolvencia actual.»
    [RDLEG:2020:1 art. 585] «El deudor que se encuentre en estado de insolvencia actual podrá efectuar la comunicación a que se refiere el apartado anterior en tanto no se haya admitido a trámite solicitud de declaración de concurso
    necesario.»
    [RDLEG:2020:1 art. 609] «no podrá presentarse otra por el mismo deudor en el plazo de un año, a contar desde la presentación.»
    [RDLEG:2020:1 art. 588] «sin necesidad de que el deudor acredite el estado en que se encuentre que hubiera alegado»
    [RDLEG:2020:1 art. 683] A small company that did not say in the notice that it is one: «quedará esta sin efecto», and the year of waiting runs all the same. -/
def mayGiveNotice (d : Debtor) (s : State) (creditorApplicationAdmitted : Bool) (lastNotice : Option Date) (today : Date) : Bool :=
  d.mayRestructure && s != .solvent && !(s == .current && creditorApplicationAdmitted) &&
    match lastNotice with
    | none => true
    | some l => decide ((Span.years 1).lastDay l < today)

/-! ## The three months -/

/-- A notice and its extension. -/
structure Notice where
  given : Date
  /-- Last day of the extension that the judge granted. -/
  extendedTo : Option Date

/-- Last day of the first period. [RDLEG:2020:1 art. 600] «Hasta que transcurran tres meses a contar desde la presentación de la comunicación» -/
def Notice.firstEnd (n : Notice) : Date := civilExpiry n.given (.months 3)

/-- Whether an extension may be granted up to `until_`. `affected` and `consenting` leave out the claims that would be subordinated in an insolvency; `expertInFavour` is true if no expert
    was appointed. [RDLEG:2020:1 art. 607] «Antes de que finalice el periodo de tres meses a contar desde la comunicación de apertura de negociaciones con los acreedores, el deudor o los acreedores que representen más
    del cincuenta por ciento del pasivo que, en el momento de la solicitud de la prórroga, pueda resultar afectado por el plan de reestructuración, deducido el importe de los créditos que, en caso de concurso tendrían la consideración de subordinados, podrán
    solicitar del juez la concesión de prórroga de los efectos de esa comunicación por un periodo de hasta otros tres meses sucesivos a la ya concedida.» The debtor too needs the consent of that majority: «deberá ir acompañada de acta de conformidad firmada por
    los acreedores que representen el porcentaje a que se refiere el apartado anterior, o de una declaración responsable firmada por el mismo por la que manifieste que ha obtenido la conformidad»
    «La solicitud de prórroga deberá ir acompañada de informe favorable del experto en reestructuración, si hubiera sido nombrado.» Until the judge decides the first effects go on:
    «los efectos iniciales de la comunicación continuarán en vigor»
    [RDLEG:2020:1 art. 683] Of small companies: «solo podrán prorrogarse por una sola vez. El deudor será el único legitimado para solicitar la prórroga» -/
def Notice.mayExtend (n : Notice) (asked until_ : Date) (consenting affected : NatCents) (expertInFavour smallCompany askedByDebtor : Bool) : Bool :=
  decide (asked ≤ n.firstEnd) && decide (until_ ≤ civilExpiry n.firstEnd (.months 3)) && decide (affected < 2 * consenting) &&
    expertInFavour && (askedByDebtor || !smallCompany) && (!smallCompany || n.extendedTo.isNone)

def Notice.effectsEnd (n : Notice) : Date := n.extendedTo.getD n.firstEnd

/-- Last day for the debtor in current insolvency to ask for the *concurso* if there is no plan; `none`: no duty.
    [RDLEG:2020:1 art. 611] «Transcurridos tres meses desde la comunicación, el deudor que no haya alcanzado un plan de reestructuración deberá solicitar la declaración de concurso dentro del mes siguiente, salvo que no se encontrara en estado de insolvencia
    actual.» «En caso de prórroga de los efectos de la comunicación, lo dispuesto en el apartado anterior se aplicará a partir de la fecha en que finalice esa prórroga.» -/
def mustFileAfterNotice (n : Notice) (planReached : Bool) (s : State) : Option Date :=
  if !planReached && s == .current then some (civilExpiry n.effectsEnd (.months 1)) else none

/-- Creditors must wait as long and for the month after it. [RDLEG:2020:1 art. 610] «no se admitirán a trámite mientras no transcurra el plazo de tres meses a contar desde la fecha de esa comunicación.» «solo se proveerán transcurrido un mes sin que el deudor hubiera
    solicitado la declaración de concurso» -/
def creditorApplicationHandledFrom (n : Notice) : Date := (civilExpiry n.effectsEnd (.months 1)).addDays 1

/-- A notice gives more time than the two months of art. 5 to a debtor who gives it on the day on which he learns of his insolvency. -/
theorem notice_gives_time (d : Date) (h : Real d) :
    civilExpiry d (.months 2) ≤ civilExpiry (Notice.mk d none).effectsEnd (.months 1) := by
  have a := addMonths_mono d h (show 2 ≤ 3 by omega)
  have r := real_addMonths d h 3
  have b := addMonths_mono (d.addMonths 3) r (show 0 ≤ 1 by omega)
  have z := addMonths_ge (d.addMonths 3) r 1
  show (d.addMonths 2).toEpochDays ≤ ((d.addMonths 3).addMonths 1).toEpochDays
  have a' : (d.addMonths 2).toEpochDays ≤ (d.addMonths 3).toEpochDays := a
  omega

/-- Notice on 15 January 2026 without extension: until 15 April, then file by 15 May. -/
theorem notice_example :
    let n : Notice := ⟨⟨2026, 1, 15⟩, none⟩
    n.effectsEnd = ⟨2026, 4, 15⟩ ∧ mustFileAfterNotice n false .current = some ⟨2026, 5, 15⟩ ∧ mustFileAfterNotice n false .imminent = none := by decide

/-- While the effects last there is no duty to dissolve a company for its losses.
    [RDLEG:2020:1 art. 613] «mientras estén en vigor los efectos de la comunicación, quedará en suspenso el deber legal de acordar la disolución por existir pérdidas que dejen reducido el patrimonio neto a una cantidad inferior a la mitad del capital social.» -/
def lossDutySuspended (n : Notice) (capitalCompany : Bool) (today : Date) : Bool :=
  capitalCompany && decide (n.given ≤ today) && decide (today ≤ n.effectsEnd)

/-- Whether the debtor's own application for *concurso* can be suspended for the plan of others.
    [RDLEG:2020:1 art. 612] «la solicitud de concurso presentada por el deudor podrá ser suspendida por el juez a instancia del experto en la reestructuración, si hubiera sido nombrado, o de los acreedores que, en el momento de la solicitud, representen más del cincuenta por
    ciento del pasivo que pudiera quedar afectado por el plan de reestructuración.» «no será aplicable al deudor persona natural ni a las sociedades cuyos socios o algunos de ellos sean legalmente responsables de las deudas sociales.»
    [RDLEG:2020:1 art. 637] The same without a notice: «no será aplicable cuando el deudor sea una persona natural o una sociedad cuyos socios o algunos de ellos sean legalmente responsables de las deudas sociales.»
    [RDLEG:2020:1 art. 683] «Efectuada la comunicación, la tramitación de solicitud de declaración de concurso presentada por el deudor no se podrá suspender a instancia de los acreedores, ni del experto en la reestructuración.» -/
def ownApplicationSuspended (limitedLiabilityCompany smallCompany byExpertOrMajority promisingPlan : Bool) : Bool :=
  limitedLiabilityCompany && !smallCompany && byExpertOrMajority && promisingPlan

/-! ## Contracts and enforcement meanwhile -/

inductive Trigger where
  /-- The notice, its admission, a request to suspend enforcement, or anything like or directly connected with them. -/
  | notice
  /-- The application for homologation, its admission, the homologation, or anything like them. -/
  | homologation
  /-- A change of control that the plan brings about. -/
  | changeOfControl
  /-- A breach by the debtor before the notice. -/
  | earlierBreach
  /-- A breach after the notice or another cause. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the clause or right to suspend, modify, end or call in the contract works for the other party while the effects last. `necessary`: the contract is needed for the business to go on.
    [RDLEG:2020:1 art. 597] «se tendrán por no puestas las cláusulas contractuales que prevean la suspensión, modificación, resolución o terminación anticipada del contrato por el mero motivo de: 1.º La presentación de la comunicación o su admisión a trámite.»
    [RDLEG:2020:1 art. 595] «Serán ineficaces las cláusulas contractuales que prevean la modificación de los términos o condiciones del crédito, incluido su vencimiento anticipado, por esa sola causa, por la solicitud de suspensión general o singular de acciones y
    procedimientos ejecutivos o por otra circunstancia análoga o directamente relacionada con ellas.»
    [RDLEG:2020:1 art. 618] «se tendrán por no puestas las cláusulas contractuales que establezcan la facultad de la otra parte de suspender o de modificar las obligaciones o los efectos del contrato» «Los contratos necesarios para la continuidad de la actividad empresarial o
    profesional del deudor no podrán suspenderse, modificarse, resolverse o terminarse anticipadamente por el mero hecho de que el plan de reestructuración conlleve un cambio de control del deudor.»
    [RDLEG:2020:1 art. 598] «Si se tratase de contratos necesarios para la continuidad de la actividad empresarial o profesional del deudor, las facultades de suspender el cumplimiento de las obligaciones de la contraparte o de modificar, resolver o terminar anticipadamente el
    contrato por incumplimientos anteriores a la comunicación no podrán ejercitarse mientras se mantengan los efectos de la comunicación» So this last bar is only for a time. The other bars are not for netting agreements, which have a rule of their own,
    also for the supply of goods, services and energy that the business needs: `FinancialGuarantees.closeOutValid`. -/
def rightWorks (t : Trigger) (necessary : Bool) : Bool :=
  match t with
  | .notice | .homologation => false
  | .changeOfControl | .earlierBreach => !necessary
  | .other => true

/-- Whether a clause is struck out for good, and not only blocked for a time. -/
def clauseVoid (t : Trigger) : Bool := t == .notice || t == .homologation

theorem void_clause_never_works (t : Trigger) (n : Bool) (h : clauseVoid t = true) : rightWorks t n = false := by
  cases t <;> simp_all [clauseVoid, rightWorks]

inductive Enforcer where
  | ordinary
  /-- With a security *in rem*. -/
  | secured
  | publicCreditor
  /-- With a claim that a plan cannot touch. -/
  | untouchable
  deriving DecidableEq, Repr

inductive Enforcement where
  | free
  /-- Cannot start. -/
  | barred
  /-- Can start and is then stopped. -/
  | startsThenStops
  /-- Can be stopped only at the sale. -/
  | stopsAtSale
  deriving DecidableEq, Repr

/-- Enforcement in the first three months. `judgeExtended`: the judge extended the bar to this asset and creditor.
    [RDLEG:2020:1 art. 600] «los acreedores no podrán iniciar ejecuciones judiciales o extrajudiciales sobre bienes o derechos necesarios para la continuidad de la actividad empresarial o profesional del deudor.»
    [RDLEG:2020:1 art. 601] Those already running are suspended «hasta que transcurran tres meses a contar desde la comunicación efectuada por el deudor al juzgado competente, salvo que el deudor acredite haber solicitado la prórroga.»
    [RDLEG:2020:1 art. 602] For assets that the business does not need: «A solicitud del deudor, presentada en cualquier momento, el juez podrá extender la prohibición de iniciación de ejecuciones, judiciales o extrajudiciales, o la suspensión de las ya iniciadas sobre todos o algunos
    de los demás bienes o derechos» «cuando resulte necesario para asegurar el buen fin de las negociaciones.»
    [RDLEG:2020:1 art. 603] «los titulares de derechos reales de garantía, incluso por deuda ajena cuando el deudor de esta sea una sociedad del mismo grupo que la sociedad que haya hecho la comunicación, podrán iniciar ejecuciones judiciales o extrajudiciales sobre los bienes o
    derechos gravados.» «una vez iniciado el procedimiento de ejecución, se suspenderá por el juez que esté conociendo del mismo hasta que transcurran tres meses a contar desde la comunicación.» «No obstante la comunicación»
    [RDLEG:2020:1 art. 605] «Lo dispuesto en esta sección no será de aplicación a los procedimientos de ejecución de los acreedores públicos» «se podrá suspender exclusivamente en la fase de realización o enajenación»
    [RDLEG:2020:1 art. 606] «en ningún caso serán de aplicación a las reclamaciones de créditos que legalmente no puedan quedar afectados por el plan de reestructuración.» -/
def enforcement (e : Enforcer) (assetNecessary judgeExtended : Bool) : Enforcement :=
  if !assetNecessary then
    if judgeExtended && (e == .ordinary || e == .secured) then .barred else .free
  else match e with
    | .ordinary => .barred
    | .secured => .startsThenStops
    | .publicCreditor => .stopsAtSale
    | .untouchable => .free

/-- A guarantor stays liable, unless he belongs to the group and his fall would bring down both.
    [RDLEG:2020:1 art. 596] «La comunicación, por sí sola, no impedirá que el acreedor que disponga de garantía personal o real de un tercero para la satisfacción de su crédito pueda hacerla efectiva si el crédito garantizado hubiese vencido.» «Como excepción a lo establecido en el
    apartado 1, la comunicación suspenderá la ejecución de las garantías personales o reales prestadas por cualquier otra sociedad del grupo no incluida en la comunicación cuando así lo haya solicitado la sociedad deudora acreditando que la ejecución de la garantía pueda
    causar la insolvencia del garante y de la propia deudora.»
    [RDLEG:2020:1 art. 652] «Los acreedores afectados que no hubieran votado a favor del plan de reestructuración mantendrán sus derechos frente a terceros que hayan constituido garantía personal o real para la satisfacción de su crédito.» «Como excepción a lo establecido en el apartado
    anterior, los efectos del plan de reestructuración de una sociedad de un grupo se pueden extender también» -/
def guaranteeEnforceable (debtDue groupGuarantorWouldFail : Bool) : Bool := debtDue && !groupGuarantorWouldFail

/-! ## Which claims a plan can touch -/

inductive Claim where
  /-- Family maintenance. -/
  | maintenance
  /-- Liability outside contracts. -/
  | tort
  | labour
  /-- Senior managers. -/
  | seniorManager
  /-- Taxes and contributions: whether the debtor is up to date, and whether the claim is younger than two years at the notice. -/
  | publicLaw (upToDate youngerThanTwoYears : Bool)
  /-- From derivatives that stay in force, arising later. -/
  | futureDerivative
  | other
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 616] «Cualquier crédito, incluidos los créditos contingentes y sometidos a condición, puede ser afectado por el plan de reestructuración, salvo los créditos de alimentos derivados de una relación familiar, de parentesco o de matrimonio, los créditos derivados de
    responsabilidad civil extracontractual y los créditos derivados de relaciones laborales distintas de las del personal de alta dirección. Los créditos futuros que nazcan de contratos de derivados que se mantengan en vigor no quedarán afectados» «que se encuentra al corriente en el
    cumplimiento de las obligaciones tributarias y frente a la Seguridad Social» «Que los créditos tengan una antigüedad inferior a dos años» From 25 January 2027 a new paragraph 4 also keeps out money received by payment and e-money institutions and by administrators of credits. -/
def Claim.canBeAffected : Claim → Bool
  | .maintenance | .tort | .labour | .futureDerivative => false
  | .publicLaw upToDate young => upToDate && young
  | .seniorManager | .other => true

inductive Change where
  | laterDate | reduction | newDebtor | conversion | lossOfSecurity | otherLaw
  deriving DecidableEq, Repr

/-- What the plan can do to a public claim. [RDLEG:2020:1 art. 616-bis] «En ningún caso, el plan de reestructuración podrá suponer para los créditos de Derecho público la reducción de su importe; el cambio de la ley aplicable; el cambio de deudor, sin perjuicio de que un tercero asuma sin
    liberación de ese deudor la obligación de pago; la modificación o extinción de las garantías que tuvieren; o la conversión del crédito» -/
def publicClaimAllows (c : Change) : Bool := c == .laterDate

/-- Last day for the payment of an affected public claim. [RDLEG:2020:1 art. 616-bis] «Doce meses a contar desde la fecha del auto de homologación del plan de reestructuración, con carácter general.» «Seis meses a contar desde la fecha del auto de homologación del plan de reestructuración,
    en el caso de que sobre dichos créditos se hubiese concedido un aplazamiento o fraccionamiento previamente.» «En cualquier caso, todos los créditos de Derecho público deberán estar íntegramente satisfechos en un plazo máximo de dieciocho meses desde la fecha de comunicación de la
    apertura de negociaciones.» Without a notice the last limit has no start. -/
def publicClaimPaidBy (homologated : Date) (deferredBefore : Bool) (notice : Option Date) : Date :=
  let own := civilExpiry homologated (.months (if deferredBefore then 6 else 12))
  match notice with
  | none => own
  | some n => if civilExpiry n (.months 18) < own then civilExpiry n (.months 18) else own

/-- After a notice with a long procedure the eighteen months cut the twelve short. -/
theorem eighteen_months_cut : publicClaimPaidBy ⟨2026, 11, 2⟩ false (some ⟨2026, 1, 15⟩) = ⟨2027, 7, 15⟩ ∧
    publicClaimPaidBy ⟨2026, 11, 2⟩ false none = ⟨2027, 11, 2⟩ := by decide

/-! ## Classes and majorities -/

structure ClassVote where
  total : NatCents
  inFavour : NatCents
  /-- Claims with a security *in rem*, as far as its value covers them; the rest votes in the class of its rank. -/
  secured : Bool
  /-- With special or general privilege in an insolvency. -/
  privileged : Bool
  /-- By a valuation of the company as a going concern it would receive some payment. -/
  inTheMoney : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 629] «El plan de reestructuración se considerará aprobado por una clase de créditos afectados si hubiera votado a favor más de los dos tercios del importe del pasivo correspondiente a esa clase.» «En el caso de que la clase estuviera formada por créditos con garantía
    real, el plan de reestructuración se considerará aprobado si hubieran votado a favor tres cuartos del importe del pasivo correspondiente a esta clase.» Claims, not heads, are counted, and all of the class, not only those that vote.
    [RDLEG:2020:1 art. 617] «cada crédito se computará por el principal más los recargos e intereses vencidos hasta la fecha de formalización del plan en instrumento público.» «cuando el valor de la garantía sea inferior al de la obligación garantizada, el crédito por el exceso será tratado como no garantizado» -/
def ClassVote.approves (c : ClassVote) : Prop :=
  if c.secured then 3 * c.total ≤ 4 * c.inFavour else 2 * c.total < 3 * c.inFavour

instance (c : ClassVote) : Decidable c.approves := by unfold ClassVote.approves; infer_instance

/-- What carries a secured class carries any class of the same size. -/
theorem secured_majority_is_higher (c : ClassVote) (h : 0 < c.total) (k : ClassVote.approves { c with secured := true }) :
    ClassVote.approves { c with secured := false } := by
  simp only [ClassVote.approves, ite_true, Bool.false_eq_true, ite_false, NatCents] at *
  omega

/-- Exactly two thirds do not suffice, exactly three quarters do. -/
theorem edge_of_majorities : ¬ (ClassVote.mk 300 200 false false false).approves ∧ (ClassVote.mk 400 300 true true true).approves := by decide

/-- How a mortgage claim is divided for the vote: the secured and the unsecured part. -/
def votingParts (claim valueOfSecurity : NatCents) : NatCents × NatCents := (min claim valueOfSecurity, claim - valueOfSecurity)

theorem voting_parts_sum (c v : NatCents) : (votingParts c v).1 + (votingParts c v).2 = c := by
  simp only [votingParts, NatCents] at *; omega

/-- Whether all the claims of a syndicated loan count as votes in favour. `pactMajority`: a majority of the pact in basis points, if it has one for this.
    [RDLEG:2020:1 art. 630] «se aplicarán las mayorías establecidas en el artículo anterior, salvo que el propio pacto de sindicación prevea una mayoría inferior para aprobar esos efectos.» «si vota a favor la mayoría necesaria, se entenderá que aceptan el plan de reestructuración la
    totalidad de los créditos sindicados.» So a higher majority of the pact does not count. Reading adopted: the majority of the pact is reached when its share is reached. -/
def syndicateAccepts (c : ClassVote) (pactMajority : Option BasisPoints) : Bool :=
  decide c.approves || match pactMajority with
    | none => false
    | some m => decide (0 < c.total) && decide (m * c.total ≤ 10000 * c.inFavour)

/-- With 60 % in favour a pact that asks for 60 % binds all, one that asks for 90 % does not, but 70 % carry the latter by the law. -/
theorem syndicate_examples :
    syndicateAccepts ⟨100, 60, false, false, true⟩ (some 6000) = true ∧ syndicateAccepts ⟨100, 60, false, false, true⟩ (some 9000) = false ∧
    syndicateAccepts ⟨100, 70, false, false, true⟩ (some 9000) = true := by decide

/-- Whether a class may be formed this way. [RDLEG:2020:1 art. 623] «Se considera que existe interés común entre los créditos de igual rango determinado por el orden de pago en el concurso de acreedores.» «los créditos de un mismo rango concursal podrán separarse en distintas clases cuando haya
    razones suficientes que lo justifiquen.» «Cuando los acreedores sean pequeñas o medianas empresas y el plan de reestructuración suponga para ellas un sacrificio superior al cincuenta por ciento del importe de su crédito, deberán constituir una clase de acreedores separada.»
    [RDLEG:2020:1 art. 624] «Los créditos con garantía real sobre bienes del deudor constituirán una clase única, salvo que la heterogeneidad de los bienes o derechos gravados justifique su separación en dos o más clases.»
    [RDLEG:2020:1 art. 624-bis] «Los créditos de derecho público constituirán una clase separada entre las clases de su mismo rango concursal.» -/
def mustHaveOwnClass (publicClaim smallOrMediumCreditor : Bool) (claim sacrifice : NatCents) : Bool :=
  publicClaim || (smallOrMediumCreditor && decide (claim < 2 * sacrifice))

/-- Consent of the classes, enough for homologation. [RDLEG:2020:1 art. 638] «Que haya sido aprobado por todas las clases de créditos de conformidad con las previsiones de este título, por el deudor o, en su caso, por los socios.»
    [RDLEG:2020:1 art. 639] «Una mayoría simple de las clases, siempre que al menos una de ellas sea una clase de créditos que en el concurso habrían sido calificados como créditos con privilegio especial o general; o, en su defecto, por» «Al menos una clase que, de acuerdo con la
    clasificación de créditos prevista por esta ley, pueda razonablemente presumirse que hubiese recibido algún pago tras una valoración de la deudora como empresa en funcionamiento.» In the last case with a report of the expert on that value.
    Reading adopted: the simple majority is more than half of all classes. -/
def classesSuffice (cs : List ClassVote) (expertReport : Bool) : Bool :=
  let yes := cs.filter fun c => decide c.approves
  !cs.isEmpty && (decide (yes.length = cs.length) ||
    (decide (cs.length < 2 * yes.length) && yes.any (·.privileged)) ||
    (expertReport && yes.any (·.inTheMoney)))

/-- One class of many can carry a plan against all the others, if it is in the money. -/
theorem one_class_can_carry :
    classesSuffice [⟨100, 90, true, true, true⟩, ⟨900, 0, false, false, true⟩, ⟨900, 0, false, false, false⟩] true = true := by decide

/-- The same plan for a company of art. 682 needs another ground. [RDLEG:2020:1 art. 684] «Aunque no haya sido aprobado por todas las clases de acreedores, el plan de reestructuración podrá ser homologado si la clase o clases de acreedores que no lo hayan aprobado reciben un trato más favorable que
    cualquier otra clase de rango inferior.» Reading adopted: this ground takes the place of those of art. 639. -/
def classesSufficeSmall (cs : List ClassVote) (dissentingTreatedBetterThanLower : Bool) : Bool :=
  cs.all (fun c => decide c.approves) || dissentingTreatedBetterThanLower

/-- FINDING: for small companies art. 684.4 does not ask that any class at all approve the plan. If each dissenting class is treated better than those ranked below it, a plan that every class rejected meets the words of the paragraph; and for a class
    with none below it the condition is empty. For larger companies at least one class must consent. This rests on reading the paragraph by itself. -/
theorem small_plan_without_any_consent :
    classesSufficeSmall [⟨100, 0, true, true, true⟩, ⟨900, 0, false, false, true⟩] true = true ∧
    classesSuffice [⟨100, 0, true, true, true⟩, ⟨900, 0, false, false, true⟩] true = false := by decide

/-- Small companies: [RDLEG:2020:1 art. 682] «Que el número medio de trabajadores empleados durante el ejercicio anterior no sea superior a cuarenta y nueve personas.» «Que el volumen de negocios anual o balance general anual no supere los diez millones de euros.» «No serán aplicables las especialidades
    previstas en este título cuando la sociedad pertenezca a un grupo obligado a consolidar.» «Tampoco serán aplicables cuando el deudor tenga la condición de microempresa» -/
def isSmall (workers : Nat) (turnover balance : NatCents) (consolidatedGroup micro : Bool) : Bool :=
  decide (workers ≤ 49) && (decide (turnover ≤ euros 10000000) || decide (balance ≤ euros 10000000)) && !consolidatedGroup && !micro

inductive Owner where
  /-- The debtor is a natural person. -/
  | naturalPerson
  /-- Some members answer for the debts of the company by law. -/
  | companyWithLiableMembers
  | limitedLiabilityCompany
  deriving DecidableEq, Repr

/-- Whether the plan can be homologated without the consent of debtor or members. `needsMeeting`: it contains measures that the members would have to decide.
    [RDLEG:2020:1 art. 640] «Si el deudor fuera persona natural, la homologación del plan de reestructuración requerirá que haya sido aprobado por este.» «requerirá que haya sido aprobado por los socios legalmente responsables de las deudas sociales. En caso de que estos socios no existieran, y el plan
    contuviera medidas que requieran acuerdo de la junta de socios, el plan de reestructuración se podrá homologar aunque no haya sido aprobado por los socios si la sociedad se encuentra en situación de insolvencia actual o inminente.»
    [RDLEG:2020:1 art. 684] «La homologación del plan de reestructuración solo podrá solicitarse si el deudor y, en su caso, los socios de la sociedad deudora lo hubieran aprobado.» -/
def withoutOwners (o : Owner) (s : State) (small needsMeeting : Bool) : Bool :=
  !small && o == .limitedLiabilityCompany && (!needsMeeting || s == .imminent || s == .current)

/-- The members of a company in mere probability of insolvency cannot be passed over, nor those of a small company ever. -/
theorem owners_protected (o : Owner) (s : State) (m : Bool) :
    withoutOwners o .probable false true = false ∧ withoutOwners o s true m = false := by
  cases o <;> simp [withoutOwners]

/-- Notice of the meeting of members in days. [RDLEG:2020:1 art. 631] «deberá existir un plazo de diez días, salvo que se trate de sociedades con acciones admitidas a negociación en un mercado regulado, en cuyo caso el plazo será de veintiún días.» «El acuerdo se adoptará con el quórum y por la mayoría
    legal ordinarios, cualquiera que sea su contenido, sin que resulten aplicables los quórums o las mayorías estatutarias reforzadas» -/
def meetingNoticeDays (listed : Bool) : Nat := if listed then 21 else 10

/-! ## Homologation -/

/-- When a court is needed. [RDLEG:2020:1 art. 635] «Cuando se pretenda extender sus efectos a acreedores o clases de acreedores que no hubieran votado a favor del plan o a los socios del deudor persona jurídica» «Cuando se pretenda la resolución de contratos en interés de la reestructuración» «Cuando se
    pretenda proteger la financiación interina y la nueva financiación» -/
def courtNeeded (bindsDissenters endsContracts protectsFinancing : Bool) : Bool := bindsDissenters || endsContracts || protectsFinancing

structure Plan where
  debtor : Debtor
  state : State
  creditorApplicationAdmitted : Bool
  classesConsent : Bool
  ownersConsent : Bool
  mayPassOverOwners : Bool
  /-- Public instrument with the certificate of the expert or an auditor on the majorities, and the contents of art. 633. -/
  inForm : Bool
  equalWithinClasses : Bool
  noticeToAllAffected : Bool
  viability : Finding
  /-- Day of the application for the last plan that was homologated for the debtor. -/
  lastApplication : Option Date

/-- Whether the judge homologates. [RDLEG:2020:1 art. 638] «Que el deudor se encuentre en probabilidad de insolvencia, insolvencia inminente o actual y el plan ofrezca una perspectiva razonable de evitar el concurso y asegurar la viabilidad de la empresa en el corto y medio plazo.» «Que los créditos dentro de la
    misma clase sean tratados de forma paritaria.» «Que haya sido comunicado a todos los acreedores afectados»
    [RDLEG:2020:1 art. 636] «Cuando el deudor se encuentre en estado de insolvencia actual, se podrá solicitar la homologación del plan siempre que no hubiera sido admitida a trámite solicitud de concurso necesario.»
    [RDLEG:2020:1 art. 634] «deberá ser formalizado en instrumento público por quienes lo hayan suscrito, en el que se incluirá la certificación del experto en la reestructuración, si estuviera nombrado, y en otro caso de auditor»
    [RDLEG:2020:1 art. 647] «Salvo que de la documentación presentada se deduzca manifiestamente que no se cumplen los requisitos exigidos en la sección 1.ª de este capítulo, el juez homologará el plan de reestructuración.» So an open question of viability does not stop him.
    [RDLEG:2020:1 art. 664] «no podrá solicitarse otra solicitud de homologación respecto del mismo deudor hasta que transcurra un año a contar desde la fecha de solicitud de la homologación del plan anterior.» -/
def Plan.homologated (p : Plan) (asked : Date) : Bool :=
  p.debtor.mayRestructure && p.state != .solvent && !(p.state == .current && p.creditorApplicationAdmitted) && p.classesConsent &&
    (p.ownersConsent || p.mayPassOverOwners) && p.inForm && p.equalWithinClasses && p.noticeToAllAffected && p.viability != .denied &&
    match p.lastApplication with
    | none => true
    | some l => decide ((Span.years 1).lastDay l < asked)

/-- [RDLEG:2020:1 art. 649] «los efectos del plan de reestructuración se extienden inmediatamente a todos los créditos afectados, al propio deudor y, si fuera sociedad, a sus socios, aunque el auto no sea firme.» -/
def binds (homologated affected votedInFavour : Bool) : Bool := affected && (homologated || votedInFavour)

/-- Right of the outvoted secured creditor to have the asset sold. [RDLEG:2020:1 art. 651] «Los acreedores titulares de derechos de garantía real que hayan votado en contra del plan y pertenezcan a una clase en la que el voto favorable hubiera sido inferior al voto disidente, tendrán derecho a instar la
    realización de los bienes o derechos gravados en el plazo de un mes a contar desde la publicación del auto de homologación en el Registro público concursal.» The plan can replace it by cash within 120 days. -/
def mayStillEnforce (votedAgainst : Bool) (inFavour against : NatCents) (published today : Date) : Bool :=
  votedAgainst && decide (inFavour < against) && decide (today ≤ civilExpiry published (.months 1))

/-! ## Challenge -/

/-- Best interest of creditors: [RDLEG:2020:1 art. 654] «se comparará el valor de lo que reciban conforme al plan de reestructuración con el valor de lo que pueda razonablemente presumirse que hubiesen recibido en caso de liquidación concursal. Para calcular este último valor, se considerará que el pago de la cuota de
    liquidación tiene lugar a los dos años de la formalización del plan.» `inLiquidation` is that discounted value. -/
def passesBestInterest (underPlan inLiquidation : NatCents) : Bool := decide (inLiquidation ≤ underPlan)

/-- What else a creditor who did not vote for the plan can bring against it, also when every class approved. -/
inductive Complaint where
  /-- Notice to the creditors, contents or form. -/
  | form
  | classesOrApproval
  | noInsolvencyInSight
  | noViability
  | unequalInClass
  /-- `boughtCheaper`: he bought the claim at a discount above the loss that the plan brings him. -/
  | needlessReduction (boughtCheaper : Bool)
  | bestInterest
  /-- The debtor was not up to date with taxes and social security. -/
  | publicDebts
  deriving DecidableEq, Repr

/-- Whether a complaint, if its facts are shown, brings the homologation down for him; `contraryProven`: he rebuts the presumption against buyers of claims.
    [RDLEG:2020:1 art. 654] «Que no se hayan cumplido los requisitos de comunicación, contenido y de forma» «Que sus créditos no hayan sido tratados de forma paritaria con otros créditos de su clase.» «Que la reducción del valor de sus créditos sea manifiestamente mayor al que resulta necesario
    para garantizar la viabilidad de la empresa. En caso de cesión de créditos, se presumirá que no concurre esta circunstancia cuando el acreedor impugnante haya adquirido el crédito con un descuento superior a la reducción del valor que este padece.» «Que el deudor haya incumplido la
    obligación de encontrarse al corriente en el cumplimiento de sus obligaciones tributarias y frente a la Seguridad Social.» -/
def Complaint.heard (c : Complaint) (contraryProven : Bool) : Bool :=
  match c with
  | .needlessReduction boughtCheaper => !boughtCheaper || contraryProven
  | _ => true

/-- What a class receives, against its claims. -/
structure Treatment where
  claims : NatCents
  value : NatCents

/-- Further grounds of a creditor who did not vote for the plan, in a class that did not approve it. [RDLEG:2020:1 art. 655] «Que una clase de créditos vaya a mantener o recibir, de conformidad con el plan, derechos, acciones o participaciones, con un valor superior al importe de sus créditos.» «Que la clase a la que pertenezca el acreedor o
    los acreedores impugnantes vaya a recibir un trato menos favorable que cualquier otra clase del mismo rango.» «vaya a mantener o recibir derechos, acciones o participaciones con un valor inferior al importe de sus créditos si una clase de rango inferior o los socios van a recibir cualquier pago o conservar cualquier derecho,
    acción o participación en el deudor en virtud del plan de reestructuración.» «Por excepción a lo establecido en el ordinal 4.º del apartado anterior, se podrá confirmar la homologación del plan de reestructuración, aunque no se cumpla esa condición, cuando sea imprescindible para asegurar la viabilidad de la empresa y los
    créditos de los acreedores afectados no se vean perjudicados injustificadamente.» -/
def crossClassGround (own : Treatment) (others : List Treatment) (worseThanSameRank lowerRankOrMembersKeepSomething indispensable : Bool) : Bool :=
  others.any (fun o => decide (o.claims < o.value)) || worseThanSameRank ||
    (decide (own.value < own.claims) && lowerRankOrMembersKeepSomething && !indispensable)

/-- A class that is paid in full can complain of nothing that lower classes or members keep. -/
theorem full_payment_ends_priority_complaint (own : Treatment) (k i : Bool) (h : own.claims ≤ own.value) :
    crossClassGround own [] false k i = false := by
  have : ¬ own.value < own.claims := Nat.not_lt.2 h
  simp [crossClassGround, this]

/-- Last day for the challenge: fifteen working days of the court after the publication. [RDLEG:2020:1 art. 654] «Dentro de los quince días siguientes a la publicación del auto de homologación en el Registro público concursal, los titulares de créditos afectados que no hayan votado a favor»
    [RDLEG:2020:1 art. 656] «solo aquellos que hayan votado en contra tendrán legitimación para impugnarlo.» (members) -/
def challengeBy (p : Place) (published : Date) : Date := courtDaysExpiry p false published 15

inductive Ground where
  /-- The majorities were missing or the classes wrongly formed. -/
  | majoritiesOrClasses
  | other
  deriving DecidableEq, Repr

/-- Whether a successful challenge brings the plan down for everybody. [RDLEG:2020:1 art. 661] «declarará la no extensión de los efectos del plan únicamente frente a quien hubiera instado la impugnación, subsistiendo los efectos de la homologación frente a los demás acreedores y socios.» «cuando la estimación de la
    impugnación se haya basado en la falta de concurrencia de las mayorías necesarias o en la formación defectuosa de las clases, la sentencia declarará la ineficacia del plan.» -/
def planFallsForAll (g : Ground) : Bool := g == .majoritiesOrClasses

inductive Ending where
  | notPossible
  /-- Only as to the claims of public law. -/
  | publicClaimsOnly
  | asThePlanProvides
  deriving DecidableEq, Repr

/-- Whether the plan can be ended for breach. For a public creditor new current taxes or contributions left unpaid are a breach too. [RDLEG:2020:1 art. 671] «no se podrá pedir la resolución del plan de reestructuración por incumplimiento, ni la desaparición de los efectos extintivos o novatorios de los créditos afectados, salvo que el propio plan previese otra cosa. No obstante, los acreedores de derecho público afectados
    por el plan de reestructuración podrán, en todo caso, instar la resolución de dicho plan en cuanto a los créditos de derecho público, en caso de incumplimiento.» «como por la generación de deuda por cuota corriente tributaria y de seguridad social durante la vigencia del mismo.» -/
def mayEndForBreach (planProvidesForIt publicCreditor : Bool) : Ending :=
  if planProvidesForIt then .asThePlanProvides else if publicCreditor then .publicClaimsOnly else .notPossible

/-- Share of the claims (basis points) needed to have an expert appointed. [RDLEG:2020:1 art. 672] «Cuando lo soliciten acreedores que representen más del cincuenta por ciento del pasivo que, en el momento de la solicitud, pudiera quedar afectado» «Cuando el deudor o cualquier legitimado solicite la homologación judicial de un plan de
    reestructuración cuyos efectos se extiendan a una clase de acreedores o a los socios que no hubieran votado a favor del plan.»
    [RDLEG:2020:1 art. 673] «los acreedores que representen, al menos, el treinta y cinco por ciento del pasivo» can only ask, and the judge decides. -/
def expertByCreditors (asking affected : NatCents) (judgeAgrees : Bool) : Bool :=
  decide (affected < 2 * asking) || (decide (35 * affected ≤ 100 * asking) && judgeAgrees)

/-- The other cases in which an expert must be appointed. [RDLEG:2020:1 art. 672] «Cuando lo solicite el deudor.» «el juez considerase, y así lo razonara, que el nombramiento es necesario para salvaguardar el interés de los posibles afectados por la suspensión.» -/
def expertCompulsory (askedByDebtor bindsDissentingClassOrMembers neededAgainstSuspension : Bool) : Bool :=
  askedByDebtor || bindsDissentingClassOrMembers || neededAgainstSuspension

end SpanishLaw.Business.Restructuring
