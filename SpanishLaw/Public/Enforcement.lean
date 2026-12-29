import SpanishLaw.Public.PaymentOrder

/-!
# Enforcement

What can be enforced, from when and until when, against whom, for how much, and how the debtor can defend himself; what the creditor gets instead when something other than money is
owed. Attachment is in `Attachment`, the sale in `JudicialSale`, mortgages in `Foreclosure`, evictions in `Eviction`, enforcement pending an appeal in `CivilAppeals`.

COVERS L:2000:1 517-522, 538-583, 699-703, 705-720, da-12
LEFT OUT L:2000:1 517: bearer bonds, book-entry securities, order of the criminal court on traffic damage
LEFT OUT L:2000:1 519, 521: extension of judgments for consumers; judgments that only declare
LEFT OUT L:2000:1 522, 540, 543-547, 550, 553-555: effect on registers, succession, groups and entities, competence, papers, service, joinder
LEFT OUT L:2000:1 539: tasks of the *procurador*
LEFT OUT L:2000:1 538: that successors and spouses have articles of their own
LEFT OUT L:2000:1 549: enforcement in evictions is in `Eviction`
LEFT OUT L:2000:1 551, 552, 559-564: orders and appeals; incidental procedure of the opposition
LEFT OUT L:2000:1 556: opposition to the order on traffic damage
LEFT OUT L:2000:1 575: cap of five per cent on the costs that a debtor who loses his habitual home bears; it is in `Civil.MortgageDebtors`
LEFT OUT L:2000:1 558: expert on the balance of an account
LEFT OUT L:2000:1 565-570: other causes of a stay
LEFT OUT L:2000:1 571-574, 577, 578: balance of accounts, variable interest, foreign currency, new instalments
LEFT OUT L:2000:1 579: rest of a mortgage debt after the loss of the home; it is in `Civil.MortgageDebtors`
LEFT OUT L:2000:1 581: papers that replace the demand; only the notarial act is modelled
LEFT OUT L:2000:1 582: place of the demand
LEFT OUT L:2000:1 583: payment at the first demand
LEFT OUT L:2000:1 699, 705: time that the court sets for the act
LEFT OUT L:2000:1 708: form required by civil law; filling of gaps in points that are not essential
LEFT OUT L:2000:1 700, 707, 712-720: security for things other than money; publication; assessment of damage and accounts
LEFT OUT L:2000:1 701-703: seizure of the thing
-/

namespace SpanishLaw.Public.Enforcement

open SpanishLaw.Core
open SpanishLaw.Public.CivilProcedure

/-- `omega` on sums of money. -/
local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents] at *); omega))

/-! ## Titles -/

/-- What a creditor may hold in his hand. -/
inductive Title where
  | finalJudgment
  | arbitralAward
  /-- Agreement in a mediation or another adequate means of settlement; `deed`: raised to a public deed. -/
  | settlement (deed : Bool)
  | settlementApprovedByCourt
  /-- Copy of a public deed asked for with this character. -/
  | publicDeed (issuedAsTitle : Bool)
  /-- *Póliza* with the certificate of the notary. -/
  | notarialPolicy (withCertificate : Bool)
  /-- Order for payment that the debtor left unanswered. -/
  | unansweredPaymentOrder
  | privateContract
  | invoice
  | declaratoryJudgment
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 517] «Solo tendrán aparejada ejecución los siguientes títulos» «La sentencia de condena firme.» «Los laudos o resoluciones arbitrales y los acuerdos de mediación, debiendo estos últimos haber
    sido elevados a escritura pública» «así como los acuerdos alcanzados por las partes en cualquier otro de los medios adecuados de solución de controversias que igualmente hubieren sido elevados a
    escritura pública» «Las resoluciones judiciales que aprueben u homologuen transacciones judiciales» «La copia de la escritura pública matriz que el interesado solicite que se expida con tal
    carácter.» «El testimonio expedido por el notario del original de la póliza» «acompañada de la certificación a que se refiere el artículo 572.2 de esta ley»
    [L:2000:1 art. 521] «No se despachará ejecución de las sentencias meramente declarativas ni de las constitutivas.» -/
def Title.enforceable : Title → Bool
  | .finalJudgment | .arbitralAward | .settlementApprovedByCourt | .unansweredPaymentOrder => true
  | .settlement deed => deed
  | .publicDeed issued => issued
  | .notarialPolicy certificate => certificate
  | _ => false

/-- A title made without a court or arbitrator: it needs a sum, a demand and an examination of unfair terms. -/
def Title.outOfCourt : Title → Bool
  | .publicDeed _ | .notarialPolicy _ => true
  | _ => false

/-- A contract signed before witnesses, or an invoice, must first go through a court; that way can be short. -/
theorem private_paper_no_title (a : NatCents) :
    Title.privateContract.enforceable = false ∧ Title.invoice.enforceable = false ∧
    PaymentOrder.next a false .silent = .enforcement := ⟨rfl, rfl, rfl⟩

/-- Least sum for a title out of court; several titles can be added up.
    [L:2000:1 art. 520] «sólo podrá despacharse ejecución por cantidad determinada que exceda de 300 euros» «podrá obtenerse mediante la adición de varios títulos ejecutivos» -/
def sumSuffices (t : Title) (sums : List NatCents) : Bool := !t.outOfCourt || decide (euros 300 < sums.sum)

theorem small_deeds_add_up :
    sumSuffices (.publicDeed true) [euros 200] = false ∧ sumSuffices (.publicDeed true) [euros 200, euros 150] = true ∧
    sumSuffices .finalJudgment [euros 200] = true := by decide

/-! ## From when, until when -/

/-- Whether the creditor must wait before the enforcement can be ordered. Titles out of court need no wait, nor does an order for payment left unanswered (art. 816.1).
    [L:2000:1 art. 548] «No se despachará ejecución de resoluciones procesales o arbitrales o de acuerdos de mediación, dentro de los veinte días posteriores a aquel en que la resolución de
    condena sea firme, o la resolución de aprobación del convenio o de firma del acuerdo haya sido notificada al ejecutado.»
    [L:2000:1 art. 549] «El plazo de espera legal al que se refiere el artículo anterior no será de aplicación en la ejecución de resoluciones de condena de desahucio por falta de pago de rentas o
    cantidades debidas, o por expiración legal o contractual del plazo» -/
def waits (t : Title) (evictionForRentOrTerm : Bool) : Bool :=
  !t.outOfCourt && !evictionForRentOrTerm && decide (t ≠ .unansweredPaymentOrder)

/-- Last day of the wait; the enforcement can be ordered from the next day on. -/
def waitEnds (p : Place) (t : Title) (eviction : Bool) (firm : Date) : Date :=
  if waits t eviction then courtDaysExpiry p false firm 20 else firm

/-- Last day for the claim: five years for what comes from a court, an arbitrator or a settlement. For deeds the act sets no such limit; the debt itself may be barred by limitation. Reading: the
    order for payment left unanswered, which the article does not name, is enforced like a judgment and lapses like one. `none` also for what is no title.
    [L:2000:1 art. 816] «proseguirá ésta conforme a lo dispuesto para la de sentencias judiciales»
    [L:2000:1 art. 518] «caducará si no se interpone la correspondiente demanda ejecutiva dentro de los cinco años siguientes a la firmeza de la sentencia o resolución»
    [L:2000:1 art. da-12] «Todas las referencias que en la presente ley se realizan a la mediación han de entenderse referidas también a cualquier otro de los medios adecuados de solución de
    controversias» -/
def lastDay (t : Title) (firm : Date) : Option Date :=
  if t.outOfCourt || !t.enforceable then none else some (civilExpiry firm (.years 5))

theorem five_years_example :
    lastDay .finalJudgment ⟨2021, 12, 30⟩ = some ⟨2026, 12, 30⟩ ∧ lastDay (.publicDeed true) ⟨2021, 12, 30⟩ = none ∧
    lastDay .invoice ⟨2021, 12, 30⟩ = none := by decide

/-! ## Against whom -/

/-- Person against whom enforcement is asked.
    [L:2000:1 art. 538] «Quien aparezca como deudor en el mismo título.» «Quien, sin figurar como deudor en el título ejecutivo, responda personalmente de la deuda por disposición legal o en virtud de
    afianzamiento acreditado mediante documento público.» «Quien, sin figurar como deudor en el título ejecutivo, resulte ser propietario de los bienes especialmente afectos al pago de la deuda»
    [L:2000:1 art. 542] «no servirán de título ejecutivo frente a los deudores solidarios que no hubiesen sido parte en el proceso»
    [L:2000:1 art. 544] «Lo dispuesto en el párrafo anterior no será de aplicación a las comunidades de propietarios de inmuebles en régimen de propiedad horizontal.»
    [L:2000:1 art. 541] «No se despachará ejecución frente a la comunidad de gananciales.» -/
inductive Person where
  | debtorInTitle
  | liableByLaw
  | surety (inPublicDocument : Bool)
  | ownerOfChargedThing
  /-- Jointly liable, but the judgment was given against another. -/
  | solidaryNotSued
  | communityOfSpouses
  | memberOfCondominium
  deriving DecidableEq, Repr

def Person.reached : Person → Bool
  | .debtorInTitle | .liableByLaw | .ownerOfChargedThing => true
  | .surety deed => deed
  | _ => false

/-- Whether common goods of the spouses can be taken for a debt of one of them. The other spouse is told and may oppose or ask for the community to be divided.
    [L:2000:1 art. 541] «podrá dirigirse únicamente contra el cónyuge deudor, pero el embargo de bienes gananciales habrá de notificarse al otro cónyuge» «corresponderá al acreedor probar la
    responsabilidad de los bienes gananciales» «se persiguiesen bienes comunes a falta o por insuficiencia de los privativos» -/
def commonGoodsTaken (debtOfCommunityProved ownGoodsInsufficient spouseNotified divisionAsked : Bool) : Bool :=
  spouseNotified && (debtOfCommunityProved || (ownGoodsInsufficient && !divisionAsked))

/-- Whether lawyer and *procurador* are needed. [L:2000:1 art. 539] «salvo que se trate de la ejecución de resoluciones dictadas en procesos en que no sea preceptiva la intervención de dichos profesionales»
    «siempre que la cantidad por la que se despache ejecución sea superior a 2.000 euros» -/
def lawyerNeeded (t : Title) (sum : NatCents) (neededInTrial : Bool) : Bool := match t with
  | .unansweredPaymentOrder | .arbitralAward | .settlement _ => decide (euros 2000 < sum)
  | .finalJudgment | .settlementApprovedByCourt => neededInTrial
  | _ => true

/-! ## For how much -/

/-- Most that can be added at first for interest to come and costs. `exceptional`: the creditor shows that they will be more.
    [L:2000:1 art. 575] «no podrá superar el 30 por 100 de la que se reclame en la demanda ejecutiva, sin perjuicio de la posterior liquidación» «si el ejecutante justifica que» «podrá exceder del límite
    indicado» «Sin perjuicio de la pluspetición que pueda alegar el ejecutado» -/
def provisionalSum (claimed estimate : NatCents) (exceptional : Bool) : NatCents :=
  if exceptional then estimate else min estimate (applyBpsFloor claimed 3000)

/-- Interest from the judgment on, in basis points; `legal` is the legal rate of the year.
    [L:2000:1 art. 576] «Desde que fuere dictada en primera instancia, toda sentencia o resolución que condene al pago de una cantidad de dinero líquida determinará, en favor del acreedor, el devengo de un
    interés anual igual al del interés legal del dinero incrementado en dos puntos o el que corresponda por pacto de las partes o por disposición especial de la ley.» «salvo las especialidades
    legalmente previstas para las Haciendas Públicas» -/
def judgmentRate (legal : BasisPoints) (agreedOrSpecial : Option BasisPoints) : BasisPoints := agreedOrSpecial.getD (legal + 200)

/-- An agreed rate takes the place of the legal one even if it is lower. -/
theorem agreed_rate_goes_first (l a : BasisPoints) : judgmentRate l (some a) = a := rfl

/-- Whether the debtor is first asked to pay. [L:2000:1 art. 580] «no será necesario requerir de pago al ejecutado para proceder al embargo de sus bienes» [L:2000:1 art. 581] «acta notarial que acredite haberse
    requerido de pago al ejecutado con al menos diez días de antelación» -/
def demandFirst (t : Title) (notarialDemandDaysBefore : Option Nat) : Bool :=
  t.outOfCourt && !(match notarialDemandDaysBefore with
    | some d => decide (10 ≤ d)
    | none => false)

/-- Costs of the enforcement fall on the debtor without a decision, also if he pays when asked. Only who pays at the demand can excuse himself.
    [L:2000:1 art. 539] «serán a cargo del ejecutado sin necesidad de expresa imposición» [L:2000:1 art. 583] «serán de su cargo todas las costas causadas, salvo que justifique que, por causa que no le sea imputable, no pudo
    efectuar el pago antes de que el acreedor promoviera la ejecución» -/
def costsOnDebtor (paidAtDemand couldNotPayBefore : Bool) : Bool := !(paidAtDemand && couldNotPayBefore)

/-- The excuse is lost with the demand unpaid. -/
theorem excuse_needs_payment : costsOnDebtor false true = true ∧ costsOnDebtor true true = false := by decide

/-! ## Defences -/

/-- What a debtor may bring forward within ten days.
    [L:2000:1 art. 556] «dentro de los diez días siguientes a la notificación del auto en que se despache ejecución, podrá oponerse a ella por escrito alegando el pago o cumplimiento de lo ordenado en la sentencia,
    laudo o acuerdo, que habrá de justificar documentalmente» «También se podrá oponer la caducidad de la acción ejecutiva, y los pactos y transacciones que se hubiesen convenido para evitar la ejecución,
    siempre que dichos pactos y transacciones consten en documento público.» «La oposición que se formule en los casos del apartado anterior no suspenderá el curso de la ejecución.»
    [L:2000:1 art. 557] «Pago, que pueda acreditar documentalmente.» «Compensación de crédito líquido que resulte de documento que tenga fuerza ejecutiva.» «Prescripción y caducidad.» «Quita, espera o pacto o promesa de
    no pedir, que conste documentalmente.» «Transacción, siempre que conste en documento público.» «Que el título contenga cláusulas abusivas.» «suspenderá el curso de la ejecución» -/
inductive Defence where
  | paid (inWriting : Bool)
  | actionLapsed
  /-- Agreement not to enforce or to wait, or a settlement. -/
  | pact (document publicDocument : Bool)
  | settlementOfDispute (publicDocument : Bool)
  | setOff (enforceableDocument : Bool)
  | tooMuch
  | unfairTerms
  | wrongDecision
  deriving DecidableEq, Repr

def Defence.heard (t : Title) : Defence → Bool
  | .paid w => w
  | .actionLapsed => true
  | .pact doc pub => if t.outOfCourt then doc else pub
  | .settlementOfDispute pub => pub
  | .setOff e => t.outOfCourt && e
  | .tooMuch | .unfairTerms => t.outOfCourt
  | .wrongDecision => false

/-- Whether the enforcement stops while the court decides on the defence. Too much asked for stops it only if the debtor hands over what he admits.
    [L:2000:1 art. 558] «no suspenderá el curso de la ejecución, a no ser que el ejecutado ponga a disposición del Tribunal, para su inmediata entrega» -/
def Defence.stays (t : Title) (admittedSumPaid : Bool) (d : Defence) : Bool :=
  d.heard t && t.outOfCourt && (decide (d ≠ .tooMuch) || admittedSumPaid)

def oppositionUntil (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified 10

/-- Against a judgment no defence stops the enforcement, and an error in it is no defence. -/
theorem judgment_goes_on (d : Defence) (b : Bool) : d.stays .finalJudgment b = false ∧ Defence.wrongDecision.heard .finalJudgment = false := by
  constructor
  · simp [Defence.stays, Title.outOfCourt]
  · rfl

/-- FINDING: a claim that the debtor has against the creditor is a defence against a deed but not against a judgment, even when it stands in a judgment of its own; he must enforce it apart. -/
theorem set_off_only_against_deeds :
    (Defence.setOff true).heard (.publicDeed true) = true ∧ (Defence.setOff true).heard .finalJudgment = false := by decide

/-- A term found unfair: the enforcement ends if it rests on the term, and goes on without it otherwise.
    [L:2000:1 art. 552] «El tribunal examinará de oficio si alguna de las cláusulas incluidas en un título ejecutivo de los citados en el artículo 557.1 puede ser calificada como abusiva.» «dará audiencia por quince días
    a las partes» «Una vez firme el auto que resuelva la controversia, el pronunciamiento sobre la abusividad tendrá eficacia de cosa juzgada.»
    [L:2000:1 art. 561] «decretando bien la improcedencia de la ejecución, bien despachando la misma sin aplicación de aquéllas consideradas abusivas» -/
def afterUnfairTerm (claimed fromTerm : NatCents) (enforcementRestsOnTerm : Bool) : NatCents := if enforcementRestsOnTerm then 0 else claimed - fromTerm

/-- Numbers of art. 561.1; art. 552 sends to a third one, which is no longer there. -/
def optionsOf561 : List Nat := [1, 2]

/-- FINDING: a wrong reference. For what follows from an unfair term art. 552 sends twice to rule 3 of art. 561.1, but that paragraph now has two rules, and the matter stands in paragraph 2.
    [L:2000:1 art. 552] «conforme a lo previsto en el artículo 561.1.3.ª»
    [L:2000:1 art. 561] «Cuando se apreciase el carácter abusivo de una o varias cláusulas, el auto que se dicte determinará las consecuencias de tal carácter» -/
theorem third_rule_is_missing : 3 ∉ optionsOf561 := by decide

/-- Stay by agreement or for a new negotiation. [L:2000:1 art. 565] «Sólo se suspenderá la ejecución en los casos en que la Ley lo ordene de modo expreso, o así lo acuerden todas las partes personadas en la ejecución.»
    An insolvency stays the enforcement for the insolvent debtor only; for mortgaged and pledged goods the insolvency act decides, which is not modelled here.
    [L:2000:1 art. 568] «El inicio de la ejecución y la continuación del procedimiento ya iniciado que se dirija exclusivamente contra bienes hipotecados y pignorados estarán sujetos a cuanto
    establece la Ley Concursal.» «la ejecución no se suspenderá respecto de los demás» «No se dictará auto autorizando y despachando la ejecución cuando conste al Tribunal que el demandado se halla en situación de concurso» -/
def stopped (byLaw agreedByAll insolvencyDeclared : Bool) : Bool := byLaw || agreedByAll || insolvencyDeclared

/-! ## Judgments for something other than money -/

inductive Performance where
  | specificThing (found : Bool)
  | genericThing
  /-- Work that another can do; `titleHasClause`: the title itself says what follows. -/
  | ordinaryAct (titleHasClause : Bool)
  /-- Only the debtor can do it. -/
  | personalAct (titleHasClause : Bool)
  | declarationOfWill (essentialsFixed : Bool)
  | abstention (canBeUndoneOrRepeated : Bool)
  deriving DecidableEq, Repr

inductive Remedy where
  | seizure
  | purchaseAtDebtorsCost
  | thirdPersonAtDebtorsCostOrDamages
  /-- Monthly fines up to a year, or the value with a single fine, as the creditor chooses. -/
  | finesOrValue
  | courtDeclares
  | undoAndDamagesWithFines
  | damages
  | asTitleSays
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 701] «pondrá al ejecutante en posesión de la cosa debida» «se sustituya por una justa compensación pecuniaria»
    [L:2000:1 art. 702] «que se le faculte para que las adquiera, a costa del ejecutado»
    [L:2000:1 art. 706] «el ejecutante podrá pedir que se le faculte para encargarlo a un tercero, a costa del ejecutado, o reclamar el resarcimiento de daños y perjuicios. Cuando el título contenga una disposición
    expresa para el caso de incumplimiento del deudor, se estará a lo dispuesto en aquél»
    [L:2000:1 art. 709] «No serán de aplicación las disposiciones de los anteriores apartados de este artículo cuando el título ejecutivo contenga una disposición expresa para el caso de incumplimiento del deudor.»
    [L:2000:1 art. 708] «resolverá tener por emitida la declaración de voluntad, si estuviesen predeterminados los elementos esenciales del negocio» «procederá la ejecución por los daños y perjuicios causados al ejecutante»
    [L:2000:1 art. 710] «para que deshaga lo mal hecho si fuere posible, indemnice los daños y perjuicios causados y, en su caso, se abstenga de reiterar el quebrantamiento» -/
def remedy : Performance → Remedy
  | .specificThing found => if found then .seizure else .damages
  | .genericThing => .purchaseAtDebtorsCost
  | .ordinaryAct clause => if clause then .asTitleSays else .thirdPersonAtDebtorsCostOrDamages
  | .personalAct clause => if clause then .asTitleSays else .finesOrValue
  | .declarationOfWill fixed => if fixed then .courtDeclares else .damages
  | .abstention possible => if possible then .undoAndDamagesWithFines else .damages

/-- A seller who refuses the deed cannot block the sale if price and thing are fixed; the court speaks in his place. If they are not, only damages are left. -/
theorem court_signs_for_the_seller :
    remedy (.declarationOfWill true) = .courtDeclares ∧ remedy (.declarationOfWill false) = .damages := ⟨rfl, rfl⟩

/-- Highest fines, on the price or value of what was to be done.
    [L:2000:1 art. 711] «Las multas mensuales podrán ascender a un 20 por ciento del precio o valor y la multa única al 50 por ciento de dicho precio o valor.»
    [L:2000:1 art. 709] «se reiterarán trimestralmente por el Letrado de la Administración de Justicia responsable de la ejecución los requerimientos hasta que se cumpla un año desde el primero» -/
def monthlyFineCap (value : NatCents) : NatCents := applyBpsFloor value 2000
def singleFineCap (value : NatCents) : NatCents := applyBpsFloor value 5000

/-- Fines of a whole year can pass twice the value of the act, while the creditor who asks for the money at once sees a single fine of half of it. -/
theorem fines_of_a_year (v : NatCents) (h : 100 ≤ v) : 2 * v < 12 * monthlyFineCap v := by
  simp only [monthlyFineCap, applyBpsFloor, NatCents] at *
  omega

/-- Daily fine on a trader who goes on with a practice that he was ordered to stop in the interest of consumers, in cents. It goes to the Treasury.
    [L:2000:1 art. 711] «impondrá, sin embargo, una multa que oscilará entre seiscientos y sesenta mil euros, por día de retraso» «deberá ser ingresada en el Tesoro Público» -/
def dailyFineAllowed (fine : NatCents) : Bool := decide (euros 600 ≤ fine) && decide (fine ≤ euros 60000)

end SpanishLaw.Public.Enforcement
