import SpanishLaw.Business.Companies

/-!
# Contributions, payment of the shares, ancillary duties

What may be contributed to a capital company, the report of an expert, liability for contributions in kind, unpaid parts of shares, default,
purchases soon after the formation, and *prestaciones accesorias*.

COVERS RDLEG:2010:1 58-89
LEFT OUT RDLEG:2010:1 61, 63: currency and description of contributions
LEFT OUT RDLEG:2010:1 64, 65, 66: warranties of who contributes a thing, a claim or a business, by reference to the law of sale
-/

namespace SpanishLaw.Business.Contributions

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## What may be contributed -/

inductive Asset where
  | money
  /-- Goods or rights that can be valued in money. -/
  | goodsOrRights
  | workOrServices
  /-- Something with no economic value that can be assessed. -/
  | notValuable
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 58] «sólo podrán ser objeto de aportación los bienes o derechos patrimoniales susceptibles de valoración económica» «En ningún
    caso podrán ser objeto de aportación el trabajo o los servicios.» -/
def Asset.allowed : Asset → Bool
  | .money | .goodsOrRights => true
  | .workOrServices | .notValuable => false

/-- Whether shares can be created for what is contributed. [RDLEG:2010:1 art. 59] «Será nula la creación de participaciones sociales y la emisión de
    acciones que no respondan a una efectiva aportación patrimonial a la sociedad.» «No podrán crearse participaciones o emitirse acciones por una
    cifra inferior a la de su valor nominal.» -/
def issueValid (a : Asset) (effective : Bool) (issuePrice nominal : NatCents) : Bool :=
  a.allowed && effective && decide (nominal ≤ issuePrice)

/-- Whether the company becomes owner. [RDLEG:2010:1 art. 60] «Toda aportación se entiende realizada a título de propiedad, salvo que expresamente se
    estipule de otro modo.» -/
def contributedInOwnership (expresslyOtherwise : Bool) : Bool := !expresslyOtherwise

/-! ## Proof of payment -/

inductive Occasion where
  | formation
  | capitalIncrease
  /-- [RDLEG:2010:1 art. 62] «en el caso de las sociedades anónimas, de aquellas escrituras en las que consten los sucesivos desembolsos» -/
  | laterPayment
  deriving DecidableEq, Repr

/-- Whether the notary may go on without proof that the money was paid. [RDLEG:2010:1 art. 62] «No obstante lo anterior, no será necesario acreditar la
    realidad de las aportaciones dinerarias en la constitución de sociedades de responsabilidad limitada si los fundadores manifiestan en la escritura
    que responderán solidariamente frente a la sociedad y frente a los acreedores sociales de la realidad de las mismas.» -/
def proofDispensable (k : Kind) (o : Occasion) (foundersDeclareLiability : Bool) : Bool :=
  decide (k = .limited) && decide (o = .formation) && foundersDeclareLiability

/-- [RDLEG:2010:1 art. 62] «La vigencia de la certificación será de dos meses a contar de su fecha.» -/
def certificateValid (issued deed : Date) : Bool := decide (issued ≤ deed) && decide (deed ≤ civilExpiry issued (.months 2))

def cashProven (k : Kind) (o : Occasion) (foundersDeclareLiability handedToNotary : Bool) (certificate : Option Date) (deed : Date) : Bool :=
  proofDispensable k o foundersDeclareLiability || handedToNotary ||
    match certificate with | none => false | some c => certificateValid c deed

/-- The declaration of the founders helps neither in an S.A. nor when the capital is increased later. -/
theorem declaration_only_at_formation (k : Kind) (o : Occasion) (d : Bool) (day : Date) :
    cashProven k o d false none day = true → k = .limited ∧ o = .formation ∧ d = true := by
  cases k <;> cases o <;> cases d <;> simp [cashProven, proofDispensable]

/-! ## Expert report on contributions in kind -/

/-- Why no expert named by the registrar is needed. [RDLEG:2010:1 art. 69] «El informe del experto no será necesario en los siguientes casos» -/
inductive ReportException where
  /-- [RDLEG:2010:1 art. 69] «Cuando la aportación no dineraria consista en valores mobiliarios que coticen en un mercado secundario oficial o en otro
      mercado regulado o en instrumentos del mercado monetario.» -/
  | listedSecurities
  /-- [RDLEG:2010:1 art. 69] «cuyo valor razonable se hubiera determinado, dentro de los seis meses anteriores a la fecha de la realización efectiva de la
      aportación, por experto independiente con competencia profesional no designado por las partes» -/
  | recentValuation (valued : Date)
  /-- [RDLEG:2010:1 art. 69] «se haya elaborado un informe por experto independiente sobre el proyecto de fusión o escisión» -/
  | mergerOrSplit
  /-- [RDLEG:2010:1 art. 69] «con la finalidad de entregar las nuevas acciones a los accionistas de la sociedad que sea objeto de una oferta pública de
      adquisición de acciones» -/
  | takeoverBid
  deriving DecidableEq, Repr

/-- Whether an exception holds on the day of the contribution. [RDLEG:2010:1 art. 69] «Si ese precio se hubiera visto afectado por circunstancias
    excepcionales que hubieran podido modificar significativamente el valor de los bienes en la fecha efectiva de la aportación, los administradores de
    la sociedad deberán solicitar el nombramiento de experto independiente» «Si concurrieran nuevas circunstancias que pudieran modificar
    significativamente el valor razonable de los bienes a la fecha de la aportación, los administradores de la sociedad deberán solicitar el
    nombramiento de experto independiente» `valueDisturbed` says that there are such circumstances. -/
def ReportException.holds (e : ReportException) (contribution : Date) (valueDisturbed : Bool) : Bool :=
  match e with
  | .listedSecurities => !valueDisturbed
  | .recentValuation v => !valueDisturbed && decide (v ≤ contribution) && decide (contribution ≤ civilExpiry v (.months 6))
  | .mergerOrSplit | .takeoverBid => true

/-- [RDLEG:2010:1 art. 67] «En la constitución o en los aumentos de capital de las sociedades anónimas, las aportaciones no dinerarias, cualquiera que sea su
    naturaleza, habrán de ser objeto de un informe elaborado por uno o varios expertos independientes con competencia profesional, designados por el
    registrador mercantil del domicilio social» -/
def expertReportNeeded (k : Kind) (e : Option ReportException) (contribution : Date) (valueDisturbed : Bool) : Bool :=
  k.stockRules && match e with | none => true | some x => !x.holds contribution valueDisturbed

/-- Whether shareholders may ask the registrar for an expert themselves, when the directors rely on a recent valuation that new circumstances have overtaken.
    [RDLEG:2010:1 art. 69] «si los administradores no hubieran solicitado el nombramiento de experto debiendo hacerlo, el accionista o los accionistas que representen, al menos, el cinco por
    ciento del capital social, el día en que se adopte el acuerdo de aumento del capital, podrán solicitar» «hasta el día de la realización efectiva de la aportación, siempre que en el momento
    de presentarla continúen representando al menos el cinco por ciento del capital social» -/
def minorityMayAskForExpert (directorsFailedToAsk : Bool) (heldAtResolution heldAtRequest capital : NatCents) (request contribution : Date) : Bool :=
  directorsFailedToAsk && decide (capital ≤ 20 * heldAtResolution) && decide (capital ≤ 20 * heldAtRequest) && decide (request ≤ contribution)

/-- [RDLEG:2010:1 art. 67] «El valor que se dé a la aportación en la escritura social no podrá ser superior a la valoración realizada por los expertos.» -/
def valueInDeedAllowed (inDeed byExpert : NatCents) : Bool := decide (inDeed ≤ byExpert)

/-- What accompanies a contribution in kind to an S.A. [RDLEG:2010:1 art. 70] «Cuando las aportaciones no dinerarias se efectuaran sin informe de expertos
    independientes designados por el Registro Mercantil, los administradores elaborarán un informe» -/
inductive Report where
  | expert
  | directors
  | none
  deriving DecidableEq, Repr

def reportDue (k : Kind) (e : Option ReportException) (contribution : Date) (valueDisturbed : Bool) : Report :=
  if !k.stockRules then .none else if expertReportNeeded k e contribution valueDisturbed then .expert else .directors

/-- In an S.A. a contribution in kind never goes without a report. -/
theorem stock_always_reports (k : Kind) (e : Option ReportException) (d : Date) (v : Bool) (h : k.stockRules = true) :
    reportDue k e d v ≠ .none := by
  unfold reportDue; rw [h]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split <;> decide

/-- [RDLEG:2010:1 art. 71] «deberá depositarse en el Registro Mercantil en el plazo máximo de un mes a partir de la fecha efectiva de la aportación» -/
def reportDepositDeadline (contribution : Date) : Date := civilExpiry contribution (.months 1)

/-- [RDLEG:2010:1 art. 68] «La acción para exigir esta responsabilidad prescribirá a los cuatro años de la fecha del informe.» -/
def expertLiabilityUntil (report : Date) : Date := civilExpiry report (.years 4)

/-! ## Liability for contributions in kind -/

/-- Persons with a part in a contribution in kind. -/
inductive Role where
  | founder
  | memberAtIncrease (oppositionInMinutes : Bool)
  | acquirerOfTheShare
  | director
  | laterMember
  deriving DecidableEq, Repr

/-- Whether the person is liable for the reality and the value of the contribution in an S.L.
    [RDLEG:2010:1 art. 73] «Los fundadores, las personas que ostentaran la condición de socio en el momento de acordarse el aumento de capital y quienes
    adquieran alguna participación desembolsada mediante aportaciones no dinerarias, responderán solidariamente frente a la sociedad y frente a los
    acreedores sociales de la realidad de dichas aportaciones y del valor que se les haya atribuido en la escritura.» «quedarán exentos de esta
    responsabilidad los socios que hubiesen constar en acta su oposición al acuerdo o a la valoración atribuida a la aportación» «también responderán
    solidariamente los administradores por la diferencia entre la valoración que hubiesen realizado y el valor real de las aportaciones»
    [RDLEG:2010:1 art. 76] «Los socios cuyas aportaciones no dinerarias sean sometidas a valoración pericial conforme a lo previsto para las sociedades
    anónimas quedan excluidos de la responsabilidad solidaria a que se refieren los artículos anteriores.»
    Reading adopted: a valuation by an expert frees all members of the liability for that contribution, but not the directors, who are not members. -/
def liableForKind (o : Occasion) (r : Role) (valuedByExpert : Bool) : Bool :=
  match r with
  | .founder => decide (o = .formation) && !valuedByExpert
  | .memberAtIncrease opposed => decide (o = .capitalIncrease) && !opposed && !valuedByExpert
  | .acquirerOfTheShare => !valuedByExpert
  | .director => decide (o = .capitalIncrease)
  | .laterMember => false

/-- Whether the person is liable in an S.A., where the report of the expert frees nobody. [RDLEG:2010:1 art. 77] «Los fundadores responderán
    solidariamente frente a la sociedad, los accionistas y los terceros de la realidad de las aportaciones sociales y de la valoración de las no
    dinerarias.» -/
def founderLiableInStockCompany (r : Role) : Bool := decide (r = .founder)

/-- [RDLEG:2010:1 art. 75] «prescribirá a los cinco años a contar del momento en que se hubiera realizado la aportación» -/
def kindLiabilityUntil (contribution : Date) : Date := civilExpiry contribution (.years 5)

/-- Who may sue in an S.L. [RDLEG:2010:1 art. 74] «La acción de responsabilidad deberá ser ejercitada por los administradores o por los liquidadores de la
    sociedad.» «por cualquier socio que hubiera votado en contra del acuerdo siempre que represente, al menos, el cinco por ciento de la cifra del capital
    social y por cualquier acreedor en caso de insolvencia de la sociedad» -/
inductive Claimant where
  | directorsOrLiquidators
  | member (votedAgainst : Bool) (share capital : Nat)
  | creditor (companyInsolvent : Bool)
  deriving DecidableEq, Repr

def Claimant.maySue : Claimant → Bool
  | .directorsOrLiquidators => true
  | .member against share capital => against && decide (5 * capital ≤ 100 * share)
  | .creditor insolvent => insolvent

/-- FINDING: the only members who may sue are those who voted against the resolution, so in a formation, where nothing is voted, the overvaluation of a
    contribution can be claimed by no member at all: only by the directors, usually the founders themselves, or by creditors of an insolvent company. -/
theorem no_member_sues_after_formation (share capital : Nat) : (Claimant.member false share capital).maySue = false := rfl

/-! ## Payment of the nominal value -/

/-- A share or participation: nominal value and what is paid on it. -/
structure Share where
  nominal : NatCents
  paid : NatCents
  deriving DecidableEq, Repr

/-- What must be paid when the deed is signed. [RDLEG:2010:1 art. 78] «íntegramente desembolsado el valor nominal de cada una de ellas en el momento de
    otorgar la escritura de constitución de la sociedad o de ejecución del aumento del capital social»
    [RDLEG:2010:1 art. 79] «desembolsado, al menos, en una cuarta parte el valor nominal de cada una de ellas en el momento de otorgar la escritura de
    constitución de la sociedad o de ejecución del aumento del capital social» -/
def Share.paidEnough (k : Kind) (s : Share) : Bool := if k.stockRules then decide (s.nominal ≤ 4 * s.paid) else decide (s.nominal ≤ s.paid)

def allPaidEnough (k : Kind) (shares : List Share) : Bool := shares.all (Share.paidEnough k)

/-- The quarter is counted share by share: 60 000 euros paid in half do not suffice if one share is unpaid. -/
theorem quarter_of_each_share :
    allPaidEnough .stock [⟨euros 30000, euros 7500⟩, ⟨euros 30000, euros 7500⟩] = true ∧
    allPaidEnough .stock [⟨euros 30000, euros 30000⟩, ⟨euros 30000, 0⟩] = false ∧
    allPaidEnough .limited [⟨euros 30000, euros 29999⟩] = false := by decide

/-- What suffices for an S.L. suffices for an S.A. -/
theorem limited_is_stricter (s : Share) (h : s.paidEnough .limited = true) : s.paidEnough .stock = true := by
  simp only [Share.paidEnough, Kind.stockRules, NatCents, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at *; omega

/-- Last day on which an unpaid part may be due in kind. [RDLEG:2010:1 art. 80] «El plazo de desembolso con cargo a aportaciones no dinerarias no podrá
    exceder de cinco años desde la constitución de la sociedad o del acuerdo de aumento del capital social.» For money the statutes set the term, and
    the law sets no limit. -/
def latestPaymentInKind (formationOrIncrease : Date) : Date := civilExpiry formationOrIncrease (.years 5)

/-- [RDLEG:2010:1 art. 81] «Entre la fecha del envío de la comunicación o la del anuncio y la fecha del pago deberá mediar, al menos, el plazo de un
    mes.» -/
def callForPaymentInTime (sent due : Date) : Bool := decide (civilExpiry sent (.months 1) ≤ due)

/-- A shareholder whose share is not paid. [RDLEG:2010:1 art. 82] «Se encuentra en mora el accionista una vez vencido el plazo fijado por los estatutos
    sociales para el pago de la porción de capital no desembolsada o el acordado o decidido por los administradores de la sociedad» -/
def inDefault (s : Share) (due today : Date) : Bool := decide (s.paid < s.nominal) && decide (due < today)

/-- [RDLEG:2010:1 art. 83] «El accionista que se hallare en mora en el pago de los desembolsos pendientes no podrá ejercitar el derecho de voto. El importe
    de sus acciones será deducido del capital social para el cómputo del quórum.» «Tampoco tendrá derecho el socio moroso a percibir dividendos ni a la
    suscripción preferente de nuevas acciones ni de obligaciones convertibles.» -/
structure Rights where
  vote : Bool
  dividend : Bool
  preemption : Bool
  deriving DecidableEq, Repr

def rightsOf (s : Share) (due today : Date) : Rights :=
  let ok := !inDefault s due today
  ⟨ok, ok, ok⟩

/-- Capital on which the quorum is counted. -/
def quorumBase (capital ofDefaulters : NatCents) : NatCents := capital - ofDefaulters

/-- What a shareholder can still claim after paying late with interest. [RDLEG:2010:1 art. 83] «podrá el accionista reclamar el pago de los dividendos no
    prescritos, pero no podrá reclamar la suscripción preferente, si el plazo para su ejercicio ya hubiere transcurrido» -/
def afterLatePayment (dividendTimeBarred preemptionTermOver : Bool) : Rights := ⟨true, !dividendTimeBarred, !preemptionTermOver⟩

/-- What the company may do against a shareholder in default. [RDLEG:2010:1 art. 84] «reclamar el cumplimiento de la obligación de desembolso, con abono del
    interés legal y de los daños y perjuicios causados por la morosidad o enajenar las acciones por cuenta y riesgo del socio moroso» «Si la venta no
    pudiese efectuarse, la acción será amortizada, con la consiguiente reducción del capital, quedando en beneficio de la sociedad las cantidades ya
    desembolsadas.» -/
inductive Remedy where
  | claimWithInterest
  | saleOfShares
  | cancellation
  deriving DecidableEq, Repr

def remedyAllowed (r : Remedy) (default saleImpossible : Bool) : Bool :=
  default && match r with | .claimWithInterest | .saleOfShares => true | .cancellation => saleImpossible

/-- Whether a former holder of a share not fully paid still answers. [RDLEG:2010:1 art. 85] «El adquirente de acción no liberada responde solidariamente con
    todos los transmitentes que le precedan» «La responsabilidad de los transmitentes durará tres años, contados desde la fecha de la respectiva
    transmisión. Cualquier pacto contrario a la responsabilidad solidaria así determinada será nulo.» -/
def transferorLiable (transferred today : Date) : Bool := decide (today ≤ civilExpiry transferred (.years 3))
def clauseAgainstTransferorLiabilityValid : Bool := false

/-- A chain of transfers: each earlier holder is released three years after his own transfer, so an older transferor is never bound longer. -/
theorem older_transferor_released_first (a b today : Date) (ha : Real a) (hb : Real b) (h : a ≤ b)
    (l : transferorLiable a today = true) : transferorLiable b today = true := by
  simp only [transferorLiable, decide_eq_true_eq] at *
  exact Date.le_trans l (addMonths_mono_start a b ha hb h (12 * 3))

/-! ## Purchases soon after the formation of an S.A. -/

/-- Whether the general meeting must approve a purchase. [RDLEG:2010:1 art. 72] «Las adquisiciones de bienes a título oneroso realizadas por una sociedad
    anónima desde el otorgamiento de la escritura de constitución o de transformación en este tipo social y hasta dos años de su inscripción en el Registro
    Mercantil habrán de ser aprobadas por la junta general de accionistas si el importe de aquéllas fuese, al menos, de la décima parte del capital social.»
    «No será de aplicación lo dispuesto en los apartados anteriores a las adquisiciones comprendidas en las operaciones ordinarias de la sociedad ni a las que
    se verifiquen en mercado secundario oficial o en subasta pública.» -/
def purchaseNeedsMeeting (k : Kind) (capital price : NatCents) (deed : Date) (registered : Option Date) (purchase : Date)
    (ordinaryBusiness marketOrAuction : Bool) : Bool :=
  k.stockRules && decide (capital ≤ 10 * price) && decide (deed ≤ purchase) &&
    (match registered with | none => true | some r => decide (purchase ≤ civilExpiry r (.years 2))) &&
    !ordinaryBusiness && !marketOrAuction

/-- A machine for 6 000 euros with a capital of 60 000, bought two years after registration, and one cent less or one day later. -/
theorem purchase_example :
    purchaseNeedsMeeting .stock (euros 60000) (euros 6000) ⟨2024, 1, 10⟩ (some ⟨2024, 2, 1⟩) ⟨2026, 2, 1⟩ false false = true ∧
    purchaseNeedsMeeting .stock (euros 60000) (euros 6000 - 1) ⟨2024, 1, 10⟩ (some ⟨2024, 2, 1⟩) ⟨2026, 2, 1⟩ false false = false ∧
    purchaseNeedsMeeting .stock (euros 60000) (euros 6000) ⟨2024, 1, 10⟩ (some ⟨2024, 2, 1⟩) ⟨2026, 2, 2⟩ false false = false ∧
    purchaseNeedsMeeting .limited (euros 60000) (euros 6000) ⟨2024, 1, 10⟩ (some ⟨2024, 2, 1⟩) ⟨2026, 2, 1⟩ false false = false := by decide

/-- FINDING: the threshold looks at each purchase by itself. Two purchases of just under a tenth, together almost a fifth of the capital, need no
    meeting; the article has no rule on adding up. -/
theorem split_purchase_escapes (d r p : Date) :
    purchaseNeedsMeeting .stock (euros 60000) (euros 5999) d (some r) p false false = false ∧
    euros 60000 ≤ 10 * (euros 5999 + euros 5999) := by
  constructor
  · have : ¬ euros 60000 ≤ 10 * euros 5999 := by decide
    simp [purchaseNeedsMeeting, Kind.stockRules, this]
  · decide

/-! ## Ancillary duties -/

/-- A duty of members beside their contributions, as the statutes describe it. -/
structure AncillaryDuty where
  /-- [RDLEG:2010:1 art. 86] «expresando su contenido concreto y determinado y si se han de realizar gratuitamente o mediante retribución» -/
  inStatutes : Bool
  contentDefinite : Bool
  saysWhetherPaid : Bool
  /-- [RDLEG:2010:1 art. 86] «En ningún caso las prestaciones accesorias podrán integrar el capital social.» -/
  countedAsCapital : Bool
  /-- Pay and value of the service. [RDLEG:2010:1 art. 87] «los estatutos determinarán la compensación que hayan de recibir los socios que las realicen»
      «La cuantía de la retribución no podrá exceder en ningún caso del valor que corresponda a la prestación.» -/
  pay : Option NatCents
  value : NatCents

def AncillaryDuty.valid (d : AncillaryDuty) : Bool :=
  d.inStatutes && d.contentDefinite && d.saysWhetherPaid && !d.countedAsCapital &&
    match d.pay with | none => true | some p => decide (p ≤ d.value)

/-- Work, which cannot be a contribution, can be an ancillary duty, as long as it is not counted as capital. -/
theorem work_as_ancillary_duty (d : AncillaryDuty) (h : d.valid = true) :
    Asset.workOrServices.allowed = false ∧ d.countedAsCapital = false := by
  simp only [AncillaryDuty.valid, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨rfl, h.1.2⟩

/-- Who decides on the transfer of a share with such a duty. [RDLEG:2010:1 art. 88] «Será necesaria la autorización de la sociedad para la transmisión
    voluntaria por actos inter vivos de cualquier participación o acción perteneciente a un socio personalmente obligado a realizar prestaciones accesorias
    y para la transmisión de aquellas concretas participaciones sociales o acciones que lleven vinculada la referida obligación.» «Salvo disposición
    contraria de los estatutos, en las sociedades de responsabilidad limitada la autorización será competencia de la junta general; y, en las sociedades
    anónimas, de los administradores.» -/
inductive Organ where
  | generalMeeting
  | directors
  deriving DecidableEq, Repr

def transferAuthorisedBy (k : Kind) (inStatutes : Option Organ) : Organ :=
  inStatutes.getD (if k.stockRules then .directors else .generalMeeting)

/-- State of a request for authorisation on `today`. [RDLEG:2010:1 art. 88] «En cualquier caso, transcurrido el plazo de dos meses desde que se hubiera
    presentado la solicitud de autorización sin que la sociedad haya contestado a la misma, se considerará que la autorización ha sido
    concedida.» An answer given later does not undo it. -/
def authorised (requested : Date) (answer : Option (Date × Bool)) (today : Date) : Bool :=
  let limit := civilExpiry requested (.months 2)
  match answer with
  | some (d, granted) => if d ≤ limit then granted && decide (d ≤ today) else decide (limit < today)
  | none => decide (limit < today)

theorem silence_grants :
    authorised ⟨2026, 3, 10⟩ none ⟨2026, 5, 10⟩ = false ∧ authorised ⟨2026, 3, 10⟩ none ⟨2026, 5, 11⟩ = true ∧
    authorised ⟨2026, 3, 10⟩ (some (⟨2026, 5, 9⟩, false)) ⟨2026, 6, 1⟩ = false ∧
    authorised ⟨2026, 3, 10⟩ (some (⟨2026, 5, 12⟩, false)) ⟨2026, 6, 1⟩ = true := by decide

/-- [RDLEG:2010:1 art. 89] «La creación, la modificación y la extinción anticipada de la obligación de realizar prestaciones accesorias deberá acordarse con
    los requisitos previstos para la modificación de los estatutos y requerirá, además, el consentimiento individual de los obligados.» -/
def changeOfDutyValid (adoptedAsAmendment eachDebtorConsents : Bool) : Bool := adoptedAsAmendment && eachDebtorConsents

/-- Whether a member who does not perform can lose the membership. [RDLEG:2010:1 art. 89] «Salvo disposición contraria de los estatutos, la condición de socio
    no se perderá por la falta de realización de las prestaciones accesorias por causas involuntarias.»
    [RDLEG:2010:1 art. 350] «La sociedad de responsabilidad limitada podrá excluir al socio que incumpla voluntariamente la obligación de realizar prestaciones accesorias» In an S.A. no
    article takes the membership without a clause of the statutes, also when the failure is voluntary (art. 351). -/
def mayLoseMembership (k : Kind) (involuntary statutesProvide : Bool) : Bool := statutesProvide || (!involuntary && !k.stockRules)

/-- Without a clause only the member of an S.L. who fails on purpose can be put out. -/
theorem membership_without_clause (k : Kind) (involuntary : Bool) :
    mayLoseMembership k involuntary false = true ↔ k = .limited ∧ involuntary = false := by cases k <;> cases involuntary <;> decide

end SpanishLaw.Business.Contributions
