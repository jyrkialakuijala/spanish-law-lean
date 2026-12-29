import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.CivilPartnership

/-!
# General and limited partnerships of the Code of Commerce

COVERS CCOM 116-174, 218-238
LEFT OUT CCOM 116, 117, 118, 122, 124: general provisions, mutual companies
LEFT OUT CCOM 125, 145, 151-168, 169, 172: contents of the deed, repealed articles, funds of foreigners, valuation of contributions
LEFT OUT CCOM 131, 132: managers named in the contract
LEFT OUT CCOM 142, 144, 149: expenses of partners and damage done by them
LEFT OUT CCOM 230, 231, 232, 233, 234, 236: work of the liquidators
-/

namespace SpanishLaw.Business.CommercialPartnerships

open SpanishLaw.Core

/-- *Sociedad colectiva* and *sociedad comanditaria simple*. That by shares follows the companies act (`Business/Companies`). -/
inductive Form where
  | general
  | limited
  deriving DecidableEq, Repr

inductive Partner where
  /-- *Socio colectivo*. -/
  | general
  /-- *Socio comanditario*, who puts in or promises this sum. -/
  | limited (promised paid : NatCents) (nameInFirm : Bool)
  deriving DecidableEq, Repr

/-! ## Formation -/

/-- What was done before business began. [CCOM art. 119] «Toda compañía de comercio, antes de dar principio a sus operaciones, deberá hacer constar su constitución, pactos y condiciones, en escritura pública que se presentará para su inscripción en el Registro Mercantil» «Los socios no podrán hacer pactos reservados, sino que todos deberán constar en la escritura social.»
    [CCOM art. 120] «serán solidariamente responsables para con las personas extrañas a la compañía con quienes hubieren contratado en nombre de la misma» -/
def managersAnswerForDefect (deedAndRegister : Bool) : Bool := !deedAndRegister

/-- Whether partners may have an agreement outside the deed. In a company with capital they may, and it does not bind the company (`ShareholderAgreements.bindsCompany`); here it is forbidden. -/
def reservedAgreementAllowed : Bool := false

/-- What governs a question. [CCOM art. 121] «Las compañías mercantiles se regirán por las cláusulas y condiciones de sus contratos y, en cuanto en ellas no esté determinado y prescrito, por las disposiciones de este Código.» -/
def rule {α : Type} (contract : Option α) (code : α) : α := contract.getD code

/-- Name of the firm. [CCOM art. 126] «bajo el nombre de todos sus socios, de algunos de ellos o de uno solo, debiéndose añadir, en estos dos últimos casos, al nombre o nombres que se expresen, las palabras “y Compañía”» Outsiders who let their name stand there «quedarán sujetos a responsabilidad solidaria, sin perjuicio de la penal, si a ella hubiere lugar».
    «no podrá incluirse nunca el nombre de persona que no pertenezca de presente a la compañía»
    [CCOM art. 146] «y en todos, las de “Sociedad en comandita”»
    [CCOM art. 147] «en la que nunca podrán incluirse los nombres de los socios comanditarios» -/
def nameInOrder (f : Form) (outsiderOrLimitedPartnerNamed allGeneralPartnersNamed says_y_Compania says_en_comandita : Bool) : Bool :=
  !outsiderOrLimitedPartnerNamed && (allGeneralPartnersNamed || says_y_Compania) && (decide (f = .general) || says_en_comandita)

/-! ## Liability -/

/-- What a creditor of the firm can ask of one partner. `none`: without limit. [CCOM art. 127] «Todos los socios que formen la compañía colectiva, sean o no gestores de la misma, estarán obligados personal y solidariamente, con todos sus bienes, a las resultas de las operaciones que se hagan a nombre y por cuenta de la compañía, bajo la firma de ésta y por persona autorizada para usarla.»
    [CCOM art. 148] «La responsabilidad de los socios comanditarios por las obligaciones y pérdidas de la compañía, quedará limitada a los fondos que pusieren o se obligaren a poner en la comandita, excepto en el caso previsto en el artículo 147.»
    [CCOM art. 147] «Si algún comanditario incluyese su nombre o consintiese su inclusión en la razón social, quedará sujeto, respecto a las personas extrañas a la compañía, a las mismas responsabilidades que los gestores» Reading adopted: he still owes what he promised and has not paid. -/
def Partner.limit : Partner → Option NatCents
  | .general => none
  | .limited promised paid named => if named then none else some (promised - paid)

/-- Whether the goods of a general partner can be seized now. [CCOM art. 237] «no podrán ser ejecutados para el pago de las obligaciones contraídas por ella, sino después de haber hecho excusión del haber social» -/
def mayTurnToPartner (goodsOfFirmExhausted : Bool) : Bool := goodsOfFirmExhausted

def Partner.owes (p : Partner) (uncovered : NatCents) : NatCents := match p.limit with | none => uncovered | some l => min l uncovered

/-- Each general partner owes the whole of what the firm cannot pay; in a civil partnership only his part. -/
theorem commerce_is_harder (u : Nat) (part : BasisPoints) (h : part ≤ 10000) : CivilPartnership.partnerOwesCreditor u part ≤ Partner.general.owes u := by
  show u * part / 10000 ≤ u
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000 u]; exact Nat.mul_le_mul_left u h)

theorem name_costs_the_limit (u : NatCents) :
    Partner.owes (.limited (euros 5000) (euros 5000) false) u = 0 ∧ Partner.owes (.limited (euros 5000) (euros 5000) true) u = u := by
  constructor
  · exact Nat.zero_min u
  · rfl

/-- Act of a partner for the firm. [CCOM art. 128] «Los socios no autorizados debidamente para usar de la firma social no obligarán con sus actos y contratos a la compañía, aunque los ejecuten a nombre de ésta y bajo su firma.»
    [CCOM art. 129] «Si la administración de las compañías colectivas no se hubiere limitado por un acto especial a alguno de los socios, todos tendrán la facultad de concurrir a la dirección y manejo de los negocios comunes»
    [CCOM art. 148] «Los socios comanditarios no podrán hacer acto alguno de administración de los intereses de la compañía, ni aun en calidad de apoderados de los socios gestores.» -/
def mayManage (p : Partner) (managersNamed isOneOfThem : Bool) : Bool :=
  match p with
  | .general => !managersNamed || isOneOfThem
  | .limited .. => false

/-- FINDING: the limited partner who lets his name stand in the firm becomes liable without limit, but for one who manages against the prohibition the code has no such consequence: it names only the case of the name, and the ground of exclusion of art. 218. -/
theorem meddling_keeps_the_limit (promised paid : NatCents) : mayManage (.limited promised paid false) true true = false ∧ Partner.limit (.limited promised paid false) = some (promised - paid) := ⟨rfl, rfl⟩

/-- New obligation against the declared will of another managing partner: valid outside, paid for inside. [CCOM art. 130] «pero si, no obstante, llegare a contraerse, no se anulará por esta razón y surtirá sus efectos, sin perjuicio de que el socio o socios que la contrajeren respondan a la masa social del quebranto que ocasionaren» -/
structure Effect where
  bindsFirm : Bool
  authorPaysLoss : Bool
  deriving DecidableEq, Repr

def newObligation (anotherManagerObjected : Bool) : Effect := ⟨true, anotherManagerObjected⟩

/-- In a civil partnership the objection in time stops the act, here it does not. -/
theorem objection_weaker_here : CivilPartnership.objectionStops .nothingAgreed true false = true ∧ (newObligation true).bindsFirm = true := ⟨rfl, rfl⟩

/-! ## Between partners -/

/-- Business of a partner on his own account. [CCOM art. 136] «no podrán sus individuos hacer operaciones por cuenta propia sin que preceda consentimiento de la sociedad, la cual no podrá negarlo sin acreditar que de ello le resulta un perjuicio efectivo y manifiesto»
    [CCOM art. 137] «los socios podrán hacer lícitamente por su cuenta toda operación mercantil que les acomode, con tal que no pertenezca a la especie de negocios a que se dedique la compañía de que fueren socios, a no existir pacto especial en contrario»
    [CCOM art. 138] «El socio industrial no podrá ocuparse en negociaciones de especie alguna, salvo si la compañía se lo permitiere expresamente»
    [CCOM art. 134] «no se comunicarán a la compañía ni la constituirán en responsabilidad alguna» if lawful.
    [CCOM art. 135] «perderán en beneficio de la compañía la parte de ganancias que, en la operación u operaciones hechas de este modo, les pueda corresponder» «sin perjuicio del reintegro de los fondos de que hubieren hecho uso» where money or name of the firm was used. `consent`: given, or refused without that proof. Reading adopted: the special agreement of art. 137 can both open the trade of the firm and close other trades. -/
def ownBusinessAllowed (givesOnlyWork trades_fixed sameTrade consent specialAgreementAllows specialAgreementForbids : Bool) : Bool :=
  if givesOnlyWork then consent
  else if trades_fixed then !specialAgreementForbids && (!sameTrade || specialAgreementAllows)
  else consent

/-- Partner in the division of the result: interest in the firm, or only work. -/
structure Interest where
  interest : Nat
  onlyWork : Bool
  deriving DecidableEq, Repr

def leastInterest (ps : List Interest) : Option Nat := ((ps.filter (fun p => !p.onlyWork)).map Interest.interest).min?

/-- [CCOM art. 140] «se dividirán éstas a prorrata de la porción de interés que cada cual tuviere en la compañía, figurando en la distribución los socios industriales, si los hubiere, en la clase del socio capitalista de menor participación» -/
def profitShare (ps : List Interest) (p : Interest) (profit : Nat) : Option Nat :=
  (leastInterest ps).map (fun l =>
    let w := fun (q : Interest) => if q.onlyWork then l else q.interest
    profit * w p / (ps.map w).sum)

/-- [CCOM art. 141] «Las pérdidas se imputarán en la misma proporción entre los socios capitalistas, sin comprender a los industriales, a menos que por pacto expreso se hubieren éstos constituido partícipes en ellas.» Without such an agreement. -/
def lossShare (ps : List Interest) (p : Interest) (loss : Nat) : Nat :=
  if p.onlyWork then 0 else loss * p.interest / ((ps.filter (fun q => !q.onlyWork)).map Interest.interest).sum

/-- FINDING: one who gives only his work bears losses without any agreement in a civil partnership, and none in a commercial one, where he would need an express agreement to bear them; in the civil one he needs an agreement to be free. The profits are alike. -/
theorem work_and_losses :
    let civil := [CivilPartnership.Partner.mk 30000 false, ⟨10000, false⟩, ⟨0, true⟩]
    let firm := [Interest.mk 30000 false, ⟨10000, false⟩, ⟨0, true⟩]
    CivilPartnership.share civil ⟨0, true⟩ 50000 = some 10000 ∧ profitShare firm ⟨0, true⟩ 50000 = some 10000 ∧ lossShare firm ⟨0, true⟩ 50000 = 0 := by decide

/-- [CCOM art. 143] «Ningún socio podrá transmitir a otra persona el interés que tenga en la compañía, ni sustituirla en su lugar para que desempeñe los oficios que a él le tocaren en la administración social, sin que preceda el consentimiento de los socios.» For limited partners too.
    [CCOM art. 139] «ningún socio podrá separar o distraer del acervo común más cantidad que la designada a cada uno para sus gastos particulares» -/
def transferAllowed (consentOfPartners : Bool) : Bool := consentOfPartners

/-- When a partner may look into the books. [CCOM art. 133] «todos los socios, administren o no, tendrán derecho a examinar el estado de la administración y de la contabilidad»
    [CCOM art. 150] «Los socios comanditarios no podrán examinar el estado y situación de la administración social sino en las épocas y bajo las penas que se hallen prescritas en el contrato de constitución o sus adicionales.» «durante un plazo que no podrá bajar de quince días»
    [CCOM art. 173] «salvo lo prescrito en los artículos 150 y 158»; art. 158 is repealed. -/
def mayExamine (p : Partner) (timeInContract : Option Bool) (yearEndPeriod : Bool) : Bool :=
  match p with
  | .general => true
  | .limited .. => timeInContract.getD yearEndPeriod

/-- Partner who does not pay in. [CCOM art. 170] «la compañía podrá optar entre proceder ejecutivamente contra sus bienes para hacer efectiva la porción del capital que hubiere dejado de entregar o rescindir el contrato en cuanto al socio remiso»
    [CCOM art. 171] «transcurrido el término prefijado en el contrato de sociedad, o en el caso de no haberse prefijado, desde que se establezca la caja, abonará a la masa común el interés legal» -/
def interestOnUnpaidSince (term cashOpened : Option Date) : Option Date := term.orElse (fun _ => cashOpened)

/-- [CCOM art. 174] «Los acreedores de un socio no tendrán, respecto a la compañía, ni aun en el caso de quiebra del mismo, otro derecho que el de embargar y percibir lo que por beneficios o liquidación pudiera corresponder al socio deudor.» «Lo dispuesto al final del párrafo anterior no será aplicable a las compañías constituidas por acciones» in part. So the seizure does not end the firm, as it can in a civil partnership (CC art. 1700). -/
def privateCreditorEndsFirm : Bool := false

theorem seizure_differs : privateCreditorEndsFirm = false ∧ CivilPartnership.ends .shareSeizedByCreditor false = some true := ⟨rfl, rfl⟩

/-! ## Exclusion and dissolution -/

/-- Grounds to rescind the contract as to one partner. [CCOM art. 218] «1.º Por usar un socio de los capitales comunes y de la firma social para negocios por cuenta propia. 2.º Por injerirse en funciones administrativas de la compañía el socio a quien no compete desempeñarlas» «3.º Por cometer fraude algún socio administrador» «4.º Por dejar de poner en la caja común el capital que cada uno estipuló en el contrato de sociedad después de haber sido requerido» «5.º Por
    ejecutar un socio por su cuenta operaciones de comercio que no le sean lícitas» «6.º Por ausentarse un socio que estuviere obligado a prestar oficios personales» «7.º Por faltar de cualquier otro modo» -/
inductive Breach where
  | ownBusinessWithFirm
  | meddling
  | fraudInManagement
  | capitalUnpaid (demanded : Bool)
  | forbiddenOwnBusiness
  | absence (calledBack justCauseShown : Bool)
  | otherBreachOfContract
  | badRelations
  deriving DecidableEq, Repr

def Breach.allowsExclusion : Breach → Bool
  | .capitalUnpaid demanded => demanded
  | .absence called cause => called && !cause
  | .badRelations => false
  | _ => true

/-- Until when the excluded partner answers to third persons. [CCOM art. 220] «Mientras en el Registro Mercantil no se haga el asiento de la rescisión parcial del contrato de sociedad, subsistirá la responsabilidad del socio excluido, así como la de la compañía, por todos los actos y obligaciones que se practiquen, en nombre y por cuenta de ésta, con terceras personas.»
    [CCOM art. 219] «quedando autorizada la sociedad a retener, sin darle participación en las ganancias ni indemnización alguna, los fondos que tuviere en la masa social, hasta que estén terminadas y liquidadas todas las operaciones pendientes» -/
def excludedLiableFor (act : Date) (registered : Option Date) : Bool := match registered with | none => true | some r => decide (act < r)

inductive Event where
  | termOver
  | enterpriseConcluded
  | capitalWhollyLost
  | insolvencyLiquidation
  | deathOfGeneral (agreedToGoOn : Bool)
  | deathOfLimited
  | managerIncapable
  | insolvencyLiquidationOfGeneral
  /-- A partner of a firm without term asks for it. -/
  | request (openEnded badFaith : Bool)
  deriving DecidableEq, Repr

/-- [CCOM art. 221] «1.ª El cumplimiento del término prefijado en el contrato de sociedad o la conclusión de la empresa que constituya su objeto. 2.ª La pérdida entera del capital. 3.ª La apertura de la fase de liquidación de la compañía declarada en concurso.»
    [CCOM art. 222] «1.ª La muerte de uno de los socios colectivos, si no contiene la escritura social pacto expreso de continuar en la sociedad los herederos del socio difunto o de subsistir ésta entre los socios sobrevivientes. 2.ª La demencia u otra causa que produzca la inhabilitación de un socio gestor para administrar sus bienes. 3.ª La apertura de la fase de liquidación en el concurso de cualquiera de los socios colectivos.»
    [CCOM art. 224] «En las compañías colectivas o comanditarias por tiempo indefinido, si alguno de los socios exigiere su disolución, los demás no podrán oponerse sino por causa de mala fe en el que lo proponga.» -/
def Event.dissolves : Event → Bool
  | .deathOfGeneral goOn => !goOn
  | .deathOfLimited => false
  | .request openEnded badFaith => openEnded && !badFaith
  | _ => true

/-- The death of a general partner ends the firm unless the deed says otherwise, that of a limited partner does not. -/
theorem death_counts_only_for_general : Event.dissolves (.deathOfGeneral false) = true ∧ Event.dissolves .deathOfLimited = false := ⟨rfl, rfl⟩

/-- Going on after the term. [CCOM art. 223] «no se entenderán prorrogadas por la voluntad tácita o presunta de los socios después que se hubiere cumplido el término por el cual fueron constituidas, y, si los socios quieren continuar en compañía, celebrarán un nuevo contrato, sujeto a todas las formalidades prescritas para su establecimiento» -/
def goesOnSilently (_partnersGoOn : Bool) : Bool := false

/-- From when a third person must accept the dissolution. [CCOM art. 226] «no surtirá efecto en perjuicio de tercero hasta que se anote en el Registro Mercantil» for any cause but the end of the term.
    [CCOM art. 225] «no podrá impedir que se concluyan del modo más conveniente a los intereses comunes las negociaciones pendientes» who left or asked for the dissolution. -/
def opposableFrom (e : Event) (day : Date) (registered : Option Date) : Option Date := if e = .termOver then some day else registered

/-- Liquidators and division; if a partner objects, the meeting decides. [CCOM art. 227] «se observarán las reglas establecidas en la escritura de compañía y, en su defecto, las que se expresan en los artículos siguientes. No obstante, cuando la sociedad se disuelva por la causa 3.ª prevista en los artículos 221 y 222, la liquidación se realizará conforme a lo establecido en el capítulo II del título V de la Ley Concursal.»
    [CCOM art. 228] «cesará la representación de los socios administradores para hacer nuevos contratos y obligaciones»
    [CCOM art. 229] «no habiendo contradicción por parte de alguno de los socios, continuarán encargados de la liquidación los que hubiesen tenido la administración del caudal social» -/
def managersLiquidate (deedSaysOtherwise insolvencyLiquidation anyPartnerObjects : Bool) : Bool := !deedSaysOtherwise && !insolvencyLiquidation && !anyPartnerObjects

/-- [CCOM art. 235] «Ningún socio podrá exigir la entrega del haber que le corresponda en la división de la masa social, mientras no se hallen extinguidas todas las deudas y obligaciones de la compañía, o no se haya depositado su importe» -/
def mayAskForHisPart (debtsPaid amountDeposited : Bool) : Bool := debtsPaid || amountDeposited

end SpanishLaw.Business.CommercialPartnerships
