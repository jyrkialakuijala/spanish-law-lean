import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Insolvency proceedings: when, who files and by when, effects on contracts, set-off, interest and enforcement, end

*Concurso de acreedores* of the first book of the Insolvency Act. The ranking of claims is in `Business/CreditorsRanking`, avoidance in
`Business/Avoidance`, the notice of negotiations in `Business/Restructuring`, very small businesses in `Business/SmallBusinessInsolvency`.

COVERS RDLEG:2020:1 1-3, 5, 14, 19-20, 24, 27, 29, 37-bis, 37-ter, 37-quater, 37-quinquies, 106-107, 109-110, 140, 142-168, 222-224, 465, 484-485, 504-505
LEFT OUT RDLEG:2020:1 37-quinquies: the supplementary order and the two months of the administrator for actions, which depend on his report
LEFT OUT RDLEG:2020:1 144: destination of the money obtained and the action on better rank
LEFT OUT RDLEG:2020:1 147: shares of a company that only holds one asset and its financing
LEFT OUT RDLEG:2020:1 224-bis, 224-ter, 224-quater, 224-quinquies, 224-sexies, 224-septies: application with an offer for a business unit, expert who collects offers
LEFT OUT RDLEG:2020:1 465: withdrawal of all creditors but one
LEFT OUT RDLEG:2020:1 140: international treaties; arbitration in fraud
-/

namespace SpanishLaw.Business.Insolvency

open SpanishLaw.Core

/-! ## Who can be insolvent, and in which procedure -/

inductive Procedure where
  /-- *Concurso de acreedores* of book one. -/
  | general
  /-- *Procedimiento especial para microempresas* of book three. -/
  | special
  deriving DecidableEq, Repr

/-- The procedure for a debtor; `none`: he cannot be declared insolvent. [RDLEG:2020:1 art. 1] «La declaración de concurso procederá respecto de cualquier
    deudor, sea persona natural o jurídica.» «Los deudores incluidos en el ámbito de aplicación del libro tercero se sujetarán exclusivamente a
    las disposiciones de ese libro.» «Las entidades que integran la organización territorial del Estado, los organismos públicos y demás entes de
    derecho público no podrán ser declarados en concurso.» Who falls under book three: `SmallBusinessInsolvency.isMicroenterprise`. -/
def procedureFor (publicEntity bookThree : Bool) : Option Procedure :=
  if publicEntity then none else some (if bookThree then .special else .general)

/-- How bad the finances are. [RDLEG:2020:1 art. 2] «Se encuentra en estado de insolvencia actual el deudor que no puede cumplir regularmente sus
    obligaciones exigibles. Se encuentra en estado de insolvencia inminente el deudor que prevea que dentro de los tres meses siguientes no podrá
    cumplir regular y puntualmente sus obligaciones.»
    [RDLEG:2020:1 art. 584] «Se considera que existe probabilidad de insolvencia cuando sea objetivamente previsible que, de no alcanzarse un plan de
    reestructuración, el deudor no podrá cumplir regularmente sus obligaciones que venzan en los próximos dos años.» -/
inductive State where
  | solvent | probable | imminent | current
  deriving DecidableEq, Repr

/-- Whether the debtor may ask for the *concurso*. [RDLEG:2020:1 art. 2] «La declaración de concurso procederá en caso de insolvencia del deudor.»
    «La insolvencia podrá ser actual o inminente.» Mere probability opens only the restructuring of book two. -/
def debtorMayFile (s : State) : Bool := s == .imminent || s == .current

/-- The facts on which a creditor may base his application. -/
inductive Fact where
  /-- An earlier final decision of a court or authority that he is insolvent. -/
  | priorDeclaration
  /-- An execution that found not enough free assets. -/
  | fruitlessExecution
  /-- Attachments that affect the estate in general. -/
  | generalAttachments
  /-- General cessation of current payments. -/
  | generalDefault
  /-- Taxes, social security contributions or wages of three months unpaid in general. -/
  | threeMonthsOfTaxesOrWages
  /-- The debtor made off with his assets or sells them in haste or ruinously. -/
  | flightOfAssets
  deriving DecidableEq, Repr

/-- Whether the judge declares the insolvency at once, without hearing the debtor.
    [RDLEG:2020:1 art. 2] «La solicitud de declaración de concurso presentada por cualquier acreedor deberá fundarse en alguno de los siguientes hechos
    externos reveladores del estado de insolvencia»
    [RDLEG:2020:1 art. 14] «en la existencia de embargos por ejecuciones pendientes que afecten de una manera general al patrimonio del deudor, el juez
    declarará el concurso de acreedores el primer día hábil siguiente.» «Si la solicitud presentada por el acreedor se fundara en alguno de los
    hechos externos reveladores del estado de insolvencia enumerados en esta ley distinto de los anteriores o si la solicitud procediera de cualquier
    otro legitimado, el juez el primer día hábil siguiente dictará auto admitiéndola a trámite, ordenando el emplazamiento del deudor, con traslado
    de la solicitud, para que comparezca en el plazo de cinco días» -/
def Fact.declaredAtOnce : Fact → Bool
  | .priorDeclaration | .fruitlessExecution | .generalAttachments => true
  | _ => false

/-- A claim in the hands of who applies. -/
structure ApplicantClaim where
  due : Date
  /-- Day on which he acquired it from another by a single transfer between living persons; `none`: it is his from the start, or came by
      inheritance or with a whole estate. -/
  bought : Option Date

/-- Whether the creditor may apply on the day `filed`. [RDLEG:2020:1 art. 3] «están legitimados el deudor y cualquiera de sus acreedores» «no está legitimado
    el acreedor que, dentro de los seis meses anteriores a la presentación de la solicitud, hubiera adquirido el crédito por actos ínter vivos y a
    título singular, después de su vencimiento.» The members who answer for the debts of the company may apply too. -/
def creditorMayFile (c : ApplicantClaim) (filed : Date) : Bool :=
  match c.bought with
  | none => true
  | some b => !(decide (c.due < b) && decide (filed ≤ (Span.months 6).lastDay b))

/-- Buying a claim that is not yet due never bars the application. -/
theorem claim_bought_before_due (c : ApplicantClaim) (b filed : Date) (h : c.bought = some b) (k : b ≤ c.due) :
    creditorMayFile c filed = true := by
  have : ¬ c.due < b := by
    intro lt; exact absurd (Date.lt_of_lt_of_le lt k) (Int.lt_irrefl _)
  simp [creditorMayFile, h, this]

/-- Last day on which the debtor must have applied. [RDLEG:2020:1 art. 5] «El deudor deberá solicitar la declaración de concurso dentro de los dos meses
    siguientes a la fecha en que hubiera conocido o debido conocer el estado de insolvencia actual.» «Salvo prueba en contrario, se presumirá que el
    deudor ha conocido que se encuentra en estado de insolvencia cuando hubiera acaecido alguno de los hechos que pueden servir de fundamento a una
    solicitud de cualquier otro legitimado.» There is no duty while the insolvency is only imminent. A notice of negotiations moves the day: see
    `Restructuring.mustFileAfterNotice`. Not modelled: filing until 15 hours of the next working day (art. 135 of the law of civil procedure). -/
def mustFileBy (s : State) (knewOrShouldHaveKnown : Date) : Option Date :=
  if s = .current then some (civilExpiry knewOrShouldHaveKnown (.months 2)) else none

/-- Day from which knowledge counts: that of a revealing fact is presumed, and the debtor may prove another. -/
def knowledge (proven : Option Date) (revealingFact : Date) : Date := proven.getD revealingFact

theorem no_duty_unless_current (s : State) (d : Date) (h : s ≠ .current) : mustFileBy s d = none := by simp [mustFileBy, h]

/-- The duty is narrower than the right: whoever must file may file. -/
theorem duty_implies_right (s : State) (d : Date) (h : mustFileBy s d ≠ none) : debtorMayFile s = true := by
  cases s <;> simp_all [mustFileBy, debtorMayFile]

/-- Voluntary or necessary. `others`: the applications of others that were admitted, with the day on which each was filed.
    [RDLEG:2020:1 art. 29] «El concurso de acreedores tendrá la consideración de voluntario cuando la primera de las solicitudes presentadas hubiera sido
    la del propio deudor. En los demás casos, el concurso se considerará necesario.» «tendrá la consideración de necesario cuando, en los tres meses
    anteriores a la fecha de la solicitud del deudor, se hubiera presentado y admitido a trámite otra por cualquier legitimado, aunque este hubiera
    desistido, no hubiera comparecido en la vista o no se hubiese ratificado en la solicitud.» `firstIsDebtors` speaks of the applications pending. -/
def isVoluntary (firstIsDebtors : Bool) (debtorFiled : Date) (othersAdmitted : List Date) : Bool :=
  firstIsDebtors && !othersAdmitted.any fun d => decide (d ≤ debtorFiled) && decide (debtorFiled ≤ (Span.months 3).lastDay d)

/-- A creditor who withdrew his application two months ago still makes the insolvency necessary; one of four months ago does not. -/
theorem withdrawn_application_counts :
    isVoluntary true ⟨2026, 6, 10⟩ [⟨2026, 4, 1⟩] = false ∧ isVoluntary true ⟨2026, 6, 10⟩ [⟨2026, 2, 1⟩] = true := by decide

/-- Who bears the costs of the creditor's application. -/
inductive Costs where
  | estate | applicant | nobodyCondemned
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 24] «En caso de declaración de concurso a solicitud de acreedor o de los demás legitimados distintos del deudor, las costas tendrán la
    consideración de créditos contra la masa. En caso de desestimación de la solicitud, el auto condenará al solicitante al pago de las costas, salvo
    que el juez aprecie, y así lo razone, que el caso presentaba serias dudas de hecho o derecho. La condena al pago de las costas al acreedor que
    hubiera solicitado la declaración de concurso no procederá si el crédito de que fuera titular hubiera vencido seis meses antes de la presentación
    de la solicitud, salvo caso de temeridad o mala fe.» -/
def costs (declared seriousDoubts claimSixMonthsOverdue recklessOrBadFaith : Bool) : Costs :=
  if declared then .estate
  else if seriousDoubts then .nobodyCondemned
  else if claimSixMonthsOverdue && !recklessOrBadFaith then .nobodyCondemned
  else .applicant

/-- Defences of the debtor. [RDLEG:2020:1 art. 20] «Si el deudor alegase que no se encuentra en estado de insolvencia, le incumbirá la prueba de su
    solvencia.»
    [RDLEG:2020:1 art. 19] «si el deudor emplazado se allanase a la pretensión del solicitante, el juez dictará auto declarando el concurso de
    acreedores.» «una vez emplazado, no hubiera formulado oposición dentro de plazo.» -/
def declaredAfterHearing (opposedInTime applicantEntitled factProven solvencyProven : Bool) : Bool :=
  !opposedInTime || (applicantEntitled && factProven && !solvencyProven)

/-- Doubt about the solvency goes against the debtor. -/
theorem doubt_against_debtor : declaredAfterHearing true true true false = true := rfl

/-- After a final refusal the debtor may claim his damage from the applicant.
    [RDLEG:2020:1 art. 27] «En caso de desestimación de la solicitud de concurso, una vez firme el auto, el deudor podrá presentar escrito ante el juez que
    hubiera conocido de la misma solicitando liquidación de los daños y perjuicios que considere que le han sido causados por esa solicitud» -/
def damagesAgainstApplicant (refused final : Bool) : Bool := refused && final

/-! ## Insolvency without assets -/

/-- [RDLEG:2020:1 art. 37-bis] «El concursado carezca de bienes y derechos que sean legalmente embargables.» «El coste de realización de los bienes y derechos
    del concursado fuera manifiestamente desproporcionado respecto al previsible valor venal.» «Los bienes y derechos del concursado libres de cargas
    fueran de valor inferior al previsible coste del procedimiento.» «Los gravámenes y las cargas existentes sobre los bienes y derechos del concursado
    lo sean por importe superior al valor de mercado de esos bienes y derechos.»
    Reading adopted: one is enough, as art. 37 ter says: [RDLEG:2020:1 art. 37-ter] «en cualquiera de las situaciones a que se refiere el artículo
    anterior» -/
structure Assets where
  attachable : Bool
  realisationDisproportionate : Finding
  freeValue : NatCents
  expectedCost : NatCents
  charges : NatCents
  marketValue : NatCents

def Assets.none_ (a : Assets) : Option Bool :=
  if !a.attachable || decide (a.freeValue < a.expectedCost) || decide (a.marketValue < a.charges) then some true
  else a.realisationDisproportionate.decide true false

/-- FINDING: art. 37 bis lists its four cases to be met together, but they exclude each other in part: who has nothing that
    can be attached has no charges above its value. Art. 37 ter speaks of being in any of them. Here each of the last two cases is met alone. The finding
    rests on the plural of the first sentence. [RDLEG:2020:1 art. 37-bis] «Se considera que existe concurso sin masa cuando concurran los supuestos
    siguientes por este orden» -/
theorem cases_not_cumulative :
    (Assets.mk true .denied 100 200 0 1000).none_ = some true ∧ (Assets.mk true .denied 300 200 2000 1000).none_ = some true ∧
    (Assets.mk false .denied 0 0 0 0).none_ = some true := by decide

/-- Whether creditors can have an administrator appointed to look for acts to avoid, liability of directors and signs of culpability.
    [RDLEG:2020:1 art. 37-ter] «al acreedor o a los acreedores que representen, al menos, el cinco por ciento del pasivo a fin de que, en el plazo de quince
    días a contar del siguiente a la publicación del edicto, puedan solicitar el nombramiento de un administrador concursal» «En el caso de que, dentro
    de plazo, ningún legitimado hubiera formulado esa solicitud, el deudor que fuera persona natural podrá presentar solicitud de exoneración del pasivo
    insatisfecho.» The creditors pay him: [RDLEG:2020:1 art. 37-quater] «cuya satisfacción corresponderá al acreedor o acreedores que lo hubieran
    solicitado» The fifteen days are working days of the court. -/
def mayAskForAdministrator (p : Place) (published asked : Date) (claims debts : NatCents) : Bool :=
  decide (debts ≤ 20 * claims) && decide (asked ≤ courtDaysExpiry p false published 15)

/-! ## The powers of the debtor -/

inductive Powers where
  /-- *Intervención*: he acts with the consent of the administrator. -/
  | supervised
  /-- *Suspensión*: the administrator acts in his place. -/
  | suspended
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 106] «En caso de concurso voluntario, el concursado conservará las facultades de administración y disposición sobre la masa activa, pero el
    ejercicio de estas facultades estará sometido a la intervención de la administración concursal» «En caso de concurso necesario, el concursado tendrá
    suspendido el ejercicio de las facultades de administración y disposición sobre la masa activa.» «No obstante lo dispuesto en los apartados
    anteriores, el juez podrá acordar la suspensión en caso de concurso voluntario o la mera intervención cuando se trate de concurso necesario.» -/
def powers (voluntary : Bool) (reasonedOrder : Option Powers) : Powers :=
  reasonedOrder.getD (if voluntary then .supervised else .suspended)

/-- An act of the debtor on his estate that went beyond his powers. -/
structure UnauthorisedAct where
  /-- The estate, or debts connected with it; to make a will he stays free. -/
  concernsEstate : Bool
  confirmedByAdministrator : Bool
  /-- Day on which a creditor or the other party called on the administrator to decide. -/
  summoned : Option Date
  /-- Day on which the debtor had fulfilled the composition or the liquidation was finished. -/
  ended : Option Date

/-- Whether the act can still be annulled on `today`, and only by the administrator. It is not void.
    [RDLEG:2020:1 art. 107] «El concursado conservará la facultad de testar.»
    [RDLEG:2020:1 art. 109] «solo podrán ser anulados a instancia de la administración concursal, salvo que esta los hubiese convalidado o confirmado.» «De
    haberse formulado el requerimiento, la acción caducará al cumplirse un mes desde la fecha de este. En otro caso, caducará con el cumplimiento del
    convenio por el deudor o, en el supuesto de liquidación, con la finalización de esta.» -/
def UnauthorisedAct.annullable (a : UnauthorisedAct) (byAdministrator : Bool) (today : Date) : Bool :=
  a.concernsEstate && byAdministrator && !a.confirmedByAdministrator &&
    match a.summoned with
    | some d => decide (today ≤ civilExpiry d (.months 1))
    | none => match a.ended with | some e => decide (today ≤ e) | none => true

/-- The other party cannot attack the act; he can only force the administrator to decide within a month. -/
theorem other_party_cannot_annul (a : UnauthorisedAct) (t : Date) : a.annullable false t = false := by
  simp [UnauthorisedAct.annullable]

/-- Whether a payment to the insolvent debtor frees who paid. [RDLEG:2020:1 art. 110] «El pago realizado al concursado solo liberará a quien lo hiciere si, al tiempo
    de efectuar la prestación, desconocía la declaración de concurso. Se presume el conocimiento desde la publicación de la declaración de concurso en
    el “Boletín Oficial del Estado”.» The presumption admits proof to the contrary; `ignoranceProven` says whether it was brought. -/
def paymentFrees (declared published paid : Date) (knew ignoranceProven : Bool) : Bool :=
  if paid < declared then true
  else if published ≤ paid then ignoranceProven && !knew
  else !knew

/-! ## Contracts -/

/-- What a clause ties the end, suspension or change of the contract to. -/
inductive Trigger where
  /-- The declaration of insolvency of either party. -/
  | declaration
  /-- The opening of the liquidation phase. -/
  | openingOfLiquidation
  /-- The filing of an application, bad ratios or another sign of distress before a declaration. -/
  | earlierDistress
  /-- A breach, or any cause that has nothing to do with the insolvency. -/
  | other
  deriving DecidableEq, Repr

/-- Whether art. 156 strikes the clause out. [RDLEG:2020:1 art. 156] «La declaración de concurso no es causa de resolución anticipada del contrato. Se tendrán por no
    puestas las cláusulas que establezcan la facultad de la otra parte de suspender o de modificar las obligaciones o los efectos del contrato, así como la
    facultad de resolución o la de extinción del contrato por la declaración de concurso de cualquiera de ellas o por la apertura de la fase de
    liquidación de la masa activa.»
    [RDLEG:2020:1 art. 159] «La declaración de concurso no afectará a la aplicación de las leyes que dispongan o expresamente permitan pactar la extinción del
    contrato en los casos de situaciones concursales o de liquidación administrativa de alguna de las partes.» Such a law is `lawAllows`; for netting
    agreements see `Business/FinancialGuarantees`. For clauses tied to the notice of negotiations: `Restructuring.clauseVoid`. -/
def clauseVoid (t : Trigger) (lawAllows : Bool) : Bool := (t == .declaration || t == .openingOfLiquidation) && !lawAllows

/-- FINDING: a clause that ends the contract upon the mere filing of an application is not named in art. 156, which strikes out only the triggers
    “declaration” and “opening of the liquidation”. For the notice of negotiations art. 597 adds an open formula. [RDLEG:2020:1 art. 597] «Cualquier otra
    circunstancia análoga o directamente relacionada con las anteriores.» Whether a court would extend art. 156 the text does not say. -/
theorem filing_clause_not_named : clauseVoid .earlierDistress false = false ∧ clauseVoid .declaration false = true := by decide

/-- State of performance of a bilateral contract when the insolvency is declared. -/
inductive Performance where
  /-- One party has performed in full. -/
  | oneSide
  /-- Both still owe something. -/
  | bothPending
  deriving DecidableEq, Repr

inductive ClaimClass where
  /-- *Crédito concursal*: ranked and paid with the others. -/
  | insolvencyClaim
  /-- *Crédito contra la masa*: paid when due, before the others. -/
  | againstEstate
  deriving DecidableEq, Repr

/-- Class of what the debtor owes under a contract. [RDLEG:2020:1 art. 157] «el crédito o la deuda que corresponda al concursado se incluirá, según proceda, en la masa
    activa o en la pasiva del concurso.»
    [RDLEG:2020:1 art. 158] «La declaración de concurso, por sí sola, no afectará a la vigencia de los contratos con obligaciones recíprocas pendientes de
    cumplimiento tanto a cargo del concursado como de la otra parte. Ambas partes deberán ejecutar las prestaciones comprometidas, siendo con cargo a la
    masa aquellas a que esté obligado el concursado.» -/
def Performance.debtClass : Performance → ClaimClass
  | .oneSide => .insolvencyClaim
  | .bothPending => .againstEstate

/-- Whether a contract may be terminated for breach once the insolvency is declared.
    [RDLEG:2020:1 art. 160] «la facultad de resolución del contrato por incumplimiento anterior a la declaración de concurso solo podrá ejercitarse si el contrato
    fuera de tracto sucesivo.»
    [RDLEG:2020:1 art. 161] «podrá ejercitarse por incumplimiento posterior de cualquiera de las partes.»
    [RDLEG:2020:1 art. 162] «La acción de resolución del contrato por incumplimiento se ejercitará ante el juez del concurso» -/
def mayTerminate (breachBeforeDeclaration continuousPerformance : Bool) : Bool := !breachBeforeDeclaration || continuousPerformance

/-- Class of the claim of the faithful party after termination for breach by the insolvent one.
    [RDLEG:2020:1 art. 163] «Si el incumplimiento del concursado hubiera sido anterior a la declaración del concurso, el crédito que corresponda al acreedor que
    hubiera cumplido sus obligaciones y el correspondiente a la indemnización de los daños y perjuicios causados por ese incumplimiento tendrán la
    consideración de crédito concursal, cualquiera que sea la fecha de la resolución.» «Si el incumplimiento del concursado fuera posterior a la declaración
    de concurso» «tendrán la consideración de crédito contra la masa.» -/
def claimAfterTermination (breachBeforeDeclaration : Bool) : ClaimClass :=
  if breachBeforeDeclaration then .insolvencyClaim else .againstEstate

/-- Class of the damages when the court ends a contract in the interest of the insolvency.
    [RDLEG:2020:1 art. 165] «Aunque no exista causa de resolución, el concursado, en caso de intervención, y, la administración concursal, en caso de suspensión,
    podrán solicitar la resolución de cualquier contrato con obligaciones recíprocas si lo estimaran necesario o conveniente para el interés del concurso.»
    «El crédito que, en su caso, corresponda a la contraparte en concepto de indemnización de daños y perjuicios tendrá la consideración de crédito concursal.» -/
def damagesOnTerminationForEstate : ClaimClass := .insolvencyClaim

/-- FINDING: a party that lost its contract without any fault of the debtor's stands worse than one whose contract was breached after the declaration. The
    damages for a termination in the interest of the insolvency are paid in the ranking, those for a later breach before all ranked claims. It pays the estate
    to ask the court for termination rather than to break the contract. -/
theorem termination_cheaper_than_breach : damagesOnTerminationForEstate ≠ claimAfterTermination false := by decide

/-- Whether the court may keep a breached contract in force against the wish of the faithful party.
    [RDLEG:2020:1 art. 164] «podrán oponerse a la resolución solicitando en interés del concurso que se mantenga en vigor el contrato incumplido. Si el
    incumplimiento fuera posterior a la declaración de concurso, al formular oposición deberá ofrecerse al demandante el pago con cargo a la masa, dentro
    de los tres meses siguientes a la fecha de la sentencia, de las cantidades adeudadas por las prestaciones realizadas.» «si el pago de las cantidades
    adeudadas no se realizase dentro de plazo, el mantenimiento del contrato quedará sin efecto.» -/
def mayBeKept (interestOfEstate : Finding) (breachBeforeDeclaration paymentOffered : Bool) : Option Bool :=
  if breachBeforeDeclaration || paymentOffered then interestOfEstate.decide true false else some false

def paymentToKeepBy (judgment : Date) : Date := civilExpiry judgment (.months 3)

/-- What can be brought back to life by the administrator. -/
inductive Revival where
  /-- A loan or credit called in for unpaid instalments. -/
  | credit
  /-- A purchase of goods or land on deferred payment that was terminated. -/
  | deferredPrice
  deriving DecidableEq, Repr

/-- Whether the administrator can restore the contract. `ended` is the day of the acceleration or termination, `notified` that of his notice, `claimsUntil` the last day
    for the notice of claims. [RDLEG:2020:1 art. 166] «cuyo vencimiento anticipado por impago de cuotas de amortización o de intereses devengados se haya producido
    dentro de los tres meses precedentes a la declaración de concurso.» «antes de que finalice el plazo para presentar la comunicación de créditos, con
    previa o simultánea satisfacción o consignación de las cantidades debidas al momento de la rehabilitación y con asunción de los pagos futuros con
    cargo a la masa.» «La rehabilitación no procederá cuando el acreedor se oponga por haber iniciado antes de la declaración de concurso el ejercicio de las
    acciones en reclamación del pago»
    [RDLEG:2020:1 art. 167] «cuya resolución se haya producido dentro de los tres meses precedentes a la declaración de concurso.» «El transmitente podrá
    oponerse a la rehabilitación cuando, con anterioridad a la declaración de concurso, hubiese iniciado el ejercicio de las acciones de resolución del contrato
    o de restitución del bien transmitido, o cuando, con la misma antelación, hubiese recuperado la posesión material del bien por cauces legítimos y
    devuelto o consignado en lo procedente la contraprestación recibida o hubiese realizado actos dispositivos sobre el mismo en favor de tercero»
    `actedBefore`: the other party did one of these before the declaration, and opposes. For both kinds the conditions are the same. -/
def mayRevive (_ : Revival) (declared ended notified claimsUntil : Date) (arrearsPaidAndFutureAssumed actedBefore : Bool) : Bool :=
  decide (ended ≤ declared) && decide (declared ≤ (Span.months 3).lastDay ended) && decide (notified ≤ claimsUntil) &&
    arrearsPaidAndFutureAssumed && !actedBefore

/-- A lease of a building goes further: until the very eviction, and also if an eviction was stopped before.
    [RDLEG:2020:1 art. 168] «hasta el momento mismo de practicarse el efectivo lanzamiento.» «con previo o simultáneo pago con cargo a la masa de todas las rentas
    y conceptos pendientes, así como con el compromiso de satisfacer las posibles costas procesales causadas hasta ese momento.» «El ejercicio de los derechos a que
    se refiere este artículo podrá realizarse aunque el arrendatario ya hubiera enervado el desahucio en ocasión anterior.» -/
def mayReviveLease (evicted allRentPaid costsPromised : Bool) : Bool := !evicted && allRentPaid && costsPromised

/-- Arbitration and mediation clauses survive, unless the judge suspends them before a proceeding starts.
    [RDLEG:2020:1 art. 140] «La declaración de concurso, por sí sola, no afectará a la vigencia de los pactos de mediación ni a los convenios arbitrales suscritos
    por el deudor.» «podrá acordar, antes de que comience el procedimiento de mediación o de que se inicie el procedimiento arbitral, la suspensión de los
    efectos de esos pactos o de esos convenios, si entendiera que pudieran suponer un perjuicio para la tramitación del concurso.» -/
def arbitrationClauseWorks (proceedingBegun suspendedByJudge : Bool) : Bool := proceedingBegun || !suspendedByJudge

/-! ## Claims: interest, set-off, retention, limitation -/

/-- What secures or marks the claim. -/
inductive ClaimKind where
  | wage
  /-- With a security *in rem*. -/
  | secured
  | other
  deriving DecidableEq, Repr

/-- Interest that a claim still earns after the declaration, given what each rate would yield. `room` is what the value of the security leaves above the principal.
    [RDLEG:2020:1 art. 152] «Desde la declaración de concurso quedará suspendido el devengo de los intereses, legales o convencionales.» «Se exceptúan de lo establecido
    en el apartado anterior los créditos salariales, que devengarán intereses conforme al interés legal del dinero y los créditos con garantía real, que
    devengarán los intereses remuneratorios pactados hasta donde alcance el valor de la garantía.» Default interest stops for all. -/
def interestAfter (k : ClaimKind) (atLegalRate agreedRemuneratory room : NatCents) : NatCents :=
  match k with
  | .wage => atLegalRate
  | .secured => min agreedRemuneratory room
  | .other => 0

theorem no_interest_beyond_security (l a : NatCents) : interestAfter .secured l a 0 = 0 := by simp [interestAfter]

/-- Whether a creditor can set off what he owes the insolvent party.
    [RDLEG:2020:1 art. 153] «La compensación cuyos requisitos hubieran existido antes de la declaración de concurso producirá plenos efectos aunque sea alegada después
    de esa declaración» «Declarado el concurso, no procederá la compensación de los créditos y deudas del concursado a excepción de aquellos que procedan
    de la misma relación jurídica. Queda a salvo lo establecido en las normas de derecho internacional privado.» A contractual netting agreement has its
    own rules: `Business/FinancialGuarantees`. -/
def setOff (requirementsMetBefore sameLegalRelation : Bool) : Bool := requirementsMetBefore || sameLegalRelation

/-- [RDLEG:2020:1 art. 154] «Declarado el concurso, quedará suspendido el ejercicio del derecho de retención sobre bienes y derechos integrados en la masa activa.» «Esta
    suspensión no afectará a las retenciones impuestas por la legislación administrativa, tributaria, laboral y de seguridad social.» -/
def retentionWorks (declared imposedByPublicLaw : Bool) : Bool := !declared || imposedByPublicLaw

inductive Against where
  | insolventDebtor
  /-- Members, directors, liquidators, top managers, auditors of the insolvent company. -/
  | officers
  | coDebtorOrGuarantor
  deriving DecidableEq, Repr

/-- Whether the limitation is interrupted while the insolvency lasts. It then runs anew from the end.
    [RDLEG:2020:1 art. 155] «Desde la declaración hasta la conclusión del concurso quedará interrumpida la prescripción de las acciones contra el deudor por los
    créditos anteriores a la declaración.» «La interrupción de la prescripción no producirá efectos frente a los deudores solidarios, así como tampoco
    frente a los fiadores y avalistas.» «el cómputo del plazo para la prescripción se iniciará nuevamente a la fecha de la conclusión del concurso.» -/
def limitationInterrupted (a : Against) (claimOlderThanDeclaration : Bool) : Bool :=
  match a with
  | .insolventDebtor => claimOlderThanDeclaration
  | .officers => true
  | .coDebtorOrGuarantor => false

def limitationEnds (ended : Date) (term : Span) : Date := civilExpiry ended term

/-- FINDING: the claim against the guarantor can lapse while that against the insolvent debtor is preserved, contrary to the general rule on surety, by which
    the interruption against the debtor works against the surety. [CC art. 1975] «La interrupción de la prescripción contra el deudor principal por
    reclamación judicial de la deuda, surte efecto también contra su fiador» -/
theorem guarantor_not_covered : limitationInterrupted .insolventDebtor true = true ∧ limitationInterrupted .coDebtorOrGuarantor true = false := by decide

/-! ## Enforcement -/

inductive Creditor where
  | ordinary
  /-- Execution for wages with the asset attached before the declaration. -/
  | wagesAttachedBefore
  /-- Administrative execution with the attachment order before the declaration. -/
  | publicAttachedBefore
  deriving DecidableEq, Repr

/-- Whether a separate execution may start or go on without a security *in rem*.
    [RDLEG:2020:1 art. 142] «no podrán iniciarse ejecuciones singulares, judiciales o extrajudiciales, ni tampoco apremios administrativos, incluidos los tributarios,
    contra los bienes o derechos de la masa activa.»
    [RDLEG:2020:1 art. 143] «quedarán en suspenso desde la fecha de declaración de concurso, sin perjuicio del tratamiento concursal que corresponda dar a los
    respectivos créditos. Serán nulas cuantas actuaciones se hubieran realizado desde ese momento.»
    [RDLEG:2020:1 art. 144] «Las ejecuciones laborales en las que el embargo de ese bien o derecho fuese anterior a la fecha de declaración del concurso.» «Los
    procedimientos administrativos de ejecución en los que la diligencia de embargo fuera anterior a la fecha de declaración del concurso.» Both only for an
    asset that the judge has declared «no es necesario para la continuidad de la actividad profesional o empresarial del deudor». -/
def mayContinue (c : Creditor) (declaredUnnecessary : Bool) : Bool := c != .ordinary && declaredUnnecessary

/-- The situation of an asset with a mortgage, pledge or other security *in rem*. -/
structure SecuredAsset where
  declared : Date
  /-- The judge declared that the activity can go on without it. -/
  unnecessary : Bool
  /-- Day from which a composition is effective that does not hinder separate enforcement. -/
  compositionEffective : Option Date
  liquidationOpened : Option Date
  sold : Bool
  /-- The insolvent party only holds the asset; the debt is another's. -/
  thirdHolder : Bool

/-- Whether the secured creditor may start on `today`. [RDLEG:2020:1 art. 146] «el testimonio de la resolución del juez del concurso que declare que no son necesarios para esa
    continuidad.»
    [RDLEG:2020:1 art. 148] «Desde la fecha de eficacia de un convenio que no impida el ejercicio del derecho de ejecución separada sobre esos bienes o derechos.»
    «Desde que hubiera transcurrido un año a contar de la fecha de declaración de concurso sin que hubiera tenido lugar la apertura de la liquidación.»
    [RDLEG:2020:1 art. 149] «La apertura de la fase de liquidación producirá la pérdida del derecho a iniciar la ejecución o la realización forzosa de la garantía sobre
    bienes y derechos de la masa activa por aquellos acreedores que no hubieran ejercitado estas acciones antes de la declaración de concurso o no las hubieran
    iniciado transcurrido un año desde la declaración de concurso. Los titulares de garantías reales recuperarán el derecho de ejecución o realización forzosa cuando
    transcurra un año desde la apertura de la liquidación sin que se haya enajenado el bien o derecho afecto.»
    [RDLEG:2020:1 art. 150] The same holds for «las acciones resolutorias de compraventas de bienes inmuebles por falta de pago del precio aplazado» and for the
    recovery of goods sold with a registered reservation of title or leased.
    [RDLEG:2020:1 art. 151] «La declaración de concurso no afectará a la ejecución de la garantía real cuando el concursado tenga la condición de tercer poseedor del bien o
    derecho objeto de esta.» Not for financial collateral: see `Business/FinancialGuarantees`. -/
def SecuredAsset.mayStart (a : SecuredAsset) (today : Date) : Bool :=
  !a.sold && (a.thirdHolder ||
  match a.liquidationOpened with
  | some l => if today < l then before else decide ((Span.years 1).lastDay l < today)
  | none => before)
where
  before : Bool := a.unnecessary ||
    (match a.compositionEffective with | some e => decide (e ≤ today) | none => false) ||
    decide ((Span.years 1).lastDay a.declared < today)

/-- Whether an enforcement that was already running at the declaration goes on. [RDLEG:2020:1 art. 145] «las actuaciones de ejecución o realización forzosa ya iniciadas a esa
    fecha sobre cualesquiera bienes o derechos de la masa activa quedaran suspendidas, aunque ya estuviesen publicados los anuncios de subasta.»
    [RDLEG:2020:1 art. 149] «Las ejecuciones que hubieran quedado suspendidas como consecuencia de la declaración de concurso se acumularán al concurso de acreedores como
    pieza separada. Desde que se produzca la acumulación, la suspensión quedará sin efecto.» Otherwise it resumes when a new one could start.
    Reading adopted: it is joined on the day on which the liquidation opens. -/
def SecuredAsset.runningGoesOn (a : SecuredAsset) (today : Date) : Bool :=
  match a.liquidationOpened with
  | some l => decide (l ≤ today) || a.mayStart today
  | none => a.mayStart today

/-- Who had begun before the declaration keeps in the liquidation what the others lose. -/
theorem early_creditor_keeps_right (a : SecuredAsset) (l t : Date) (o : a.thirdHolder = false) (h : a.liquidationOpened = some l) (k : l ≤ t)
    (y : ¬ (Span.years 1).lastDay l < t) : a.runningGoesOn t = true ∧ a.mayStart t = false := by
  have n : ¬ t < l := by
    intro lt; exact absurd (Date.lt_of_lt_of_le lt k) (Int.lt_irrefl _)
  simp [SecuredAsset.runningGoesOn, SecuredAsset.mayStart, o, h, k, n, y]

/-- Who secured the debt of another with his own asset gains no time by his insolvency. -/
theorem third_holder_not_protected (a : SecuredAsset) (t : Date) (h : a.thirdHolder = true) (s : a.sold = false) : a.mayStart t = true := by
  simp [SecuredAsset.mayStart, h, s]

/-- A necessary asset: closed for a year, open for a while, closed again by the liquidation for another year. -/
theorem two_waiting_years :
    let a : SecuredAsset := ⟨⟨2025, 3, 1⟩, false, none, none, false, false⟩
    let l := { a with liquidationOpened := some ⟨2026, 5, 1⟩ }
    a.mayStart ⟨2026, 3, 1⟩ = false ∧ a.mayStart ⟨2026, 3, 2⟩ = true ∧ l.mayStart ⟨2026, 5, 1⟩ = false ∧ l.mayStart ⟨2027, 5, 2⟩ = true := by
  decide

/-! ## Sale of a business unit -/

/-- What the buyer of a business unit takes over. -/
inductive Item where
  | contract | publicContract | licence | employment
  deriving DecidableEq, Repr

/-- `none`: decided by the law of public contracts. [RDLEG:2020:1 art. 222] «el adquirente quedará subrogado en los contratos afectos a la continuidad de la actividad
    profesional o empresarial que se desarrolle en la unidad o unidades productivas objeto de transmisión, sin necesidad de consentimiento de la otra parte.» «la
    cesión de contratos administrativos se producirá de conformidad con lo establecido en la legislación sobre contratos del sector público.» «Cuando el
    adquirente continuase la actividad en las mismas instalaciones, también quedará subrogado en las licencias o autorizaciones administrativas»
    [RDLEG:2020:1 art. 223] «respecto de aquellas licencias, autorizaciones o contratos no laborales en los que el adquirente, al formular la oferta, haya manifestado
    expresamente su intención de no subrogarse.» -/
def passesToBuyer (i : Item) (excludedInOffer samePremises : Bool) : Option Bool :=
  match i with
  | .contract => some (!excludedInOffer)
  | .publicContract => none
  | .licence => some (samePremises && !excludedInOffer)
  | .employment => some true

/-- Whether the buyer must pay an old debt of the insolvent party. [RDLEG:2020:1 art. 224] «no llevará aparejada obligación de pago de los créditos no satisfechos por el
    concursado antes de la transmisión, ya sean concursales o contra la masa, salvo en los siguientes supuestos: 1.º Cuando el adquirente hubiera asumido expresamente esta
    obligación. 2.º Cuando así lo establezca una disposición legal. 3.º Cuando se produzca sucesión de empresa respecto de los créditos laborales y de seguridad
    social correspondientes a los trabajadores de esa unidad productiva en cuyos contratos quede subrogado el adquirente.» «No será de aplicación lo
    dispuesto en el apartado anterior cuando los adquirentes de las unidades productivas sean personas especialmente relacionadas con el concursado.»
    For such a buyer the article takes the exemption away and does not say what he owes: `none`. The judge may also free the buyer from «la parte de la cuantía de los salarios o
    indemnizaciones pendientes de pago anteriores a la enajenación que sea asumida por el Fondo de Garantía Salarial»; `labourOfWorkersTaken` is about the rest. -/
def buyerPaysOldDebt (relatedBuyer assumed lawSays labourOfWorkersTaken : Bool) : Option Bool :=
  if assumed || lawSays || labourOfWorkersTaken then some true else if relatedBuyer then none else some false

/-! ## The end -/

inductive EndCause where
  | revoked | singleCreditor | creditorsWithdrew | compositionFulfilled | allPaid | liquidated | assetsInsufficient | mergerOrSplit
  deriving DecidableEq, Repr

/-- Whether a natural person still owes what was not paid. [RDLEG:2020:1 art. 465] «Cuando se hayan liquidado los bienes y derechos de la masa activa y aplicado lo
    obtenido en la liquidación a la satisfacción de los créditos.» «se compruebe la insuficiencia de la masa activa para satisfacer los créditos contra la masa, y
    concurran las demás condiciones establecidas en esta ley.»
    [RDLEG:2020:1 art. 484] «En caso de conclusión del concurso por liquidación o insuficiencia de masa activa, el deudor persona natural quedará responsable del pago
    de los créditos insatisfechos, salvo que obtenga el beneficio de la exoneración del pasivo insatisfecho.» For the relief: `Business/DebtRelief`. -/
def stillOwes (c : EndCause) (relieved : Bool) : Option Bool :=
  if c = .liquidated ∨ c = .assetsInsufficient then some (!relieved) else none

/-- Whether a creditor of a natural person can enforce after the end. The list of creditors replaces a judgment; who is not on it needs a title of his own. [RDLEG:2020:1 art. 484] «Los acreedores podrán iniciar ejecuciones singulares, en tanto no se acuerde la reapertura del concurso o
    no se declare nuevo concurso. Para tales ejecuciones, la inclusión de su crédito en la lista definitiva de acreedores se equipara a una sentencia firme de
    condena.» -/
def mayEnforceAfterEnd (relieved reopened newInsolvency onFinalList ownTitle : Bool) : Bool :=
  !relieved && !reopened && !newInsolvency && (onFinalList || ownTitle)

/-- Day after which the registrar cancels the entry of a company. [RDLEG:2020:1 art. 485] «el juez ordenará el cierre provisional de la hoja abierta a esa persona jurídica
    en el registro público en el que figure inscrita.» «Transcurrido un año a contar desde que se hubiera ordenado por el juez el cierre de la hoja registral sin que se
    haya producido la reapertura del concurso, el registrador procederá a la cancelación de la inscripción de la persona jurídica» -/
def cancellationAfter (closure : Date) : Date := civilExpiry closure (.years 1)

/-- Whether the old insolvency can be reopened: for a company, at the request of a creditor. [RDLEG:2020:1 art. 504] «solo podrá tener lugar dentro de los cinco años siguientes a la conclusión por liquidación o insuficiencia
    de la masa activa.» «después de los cinco años siguientes a la conclusión de otro por liquidación o insuficiencia de la masa activa tendrá la consideración de
    nuevo concurso.»
    [RDLEG:2020:1 art. 505] «solo podrá tener lugar cuando, después de la conclusión, aparezcan nuevos bienes.» «En el año siguiente a la fecha de la conclusión del
    concurso por liquidación o por insuficiencia de la masa activa, cualquiera de los acreedores insatisfechos podrá solicitar la reapertura del concurso. En la
    solicitud de reapertura deberán expresarse las concretas acciones de reintegración que deban ejercitarse o, en su caso, exponerse aquellos hechos relevantes que
    pudieran conducir a la calificación de concurso como culpable, salvo que, en el concurso concluido, ya se hubiera calificado el concurso como culpable.» -/
def mayReopen (naturalPerson : Bool) (concluded asked : Date) (newAssets : Bool) : Bool :=
  if naturalPerson then decide (asked ≤ civilExpiry concluded (.years 5)) else newAssets && decide (asked ≤ civilExpiry concluded (.years 1))

/-- A company whose assets come to light after a year cannot be reopened at the request of its creditors, and the registrar cancels it from the same day on; for
    a natural person the time is five years, and art. 504 does not ask for new assets. -/
theorem company_out_of_reach_after_a_year :
    mayReopen false ⟨2025, 4, 10⟩ ⟨2026, 4, 11⟩ true = false ∧ cancellationAfter ⟨2025, 4, 10⟩ < ⟨2026, 4, 11⟩ ∧
    mayReopen true ⟨2025, 4, 10⟩ ⟨2030, 4, 10⟩ false = true := by decide

end SpanishLaw.Business.Insolvency
