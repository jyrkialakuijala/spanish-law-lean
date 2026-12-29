import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Sources

/-!
# Mutual societies that work with social security, and publication of sanctions for safety breaches

What a *mutua colaboradora con la Seguridad Social* may and may not do for the firms that belong to it, how a firm joins and leaves, its discharge proposals, its surplus and the liability of the firms; and Real Decreto 597/2007 on making very serious
sanctions public. The benefits themselves are in `SicknessAndBirthBenefits`, the fines in `LabourSanctions`.

COVERS RDLEG:2015:8 80-101
COVERS RD:2018:860 1-7
COVERS RD:2007:597 1-4
LEFT OUT RDLEG:2015:8 84, 92, 93, 94, 97, 98: money of the mutual society, its assets, contracts and the control of the ministry
LEFT OUT RDLEG:2015:8 80: that it is a private body inside the public sector
LEFT OUT RDLEG:2015:8 82: treatment and tests, agreements with health services, care in places that are not its own, control visits; a patient who does not come has his benefit stopped under articles 174 and 175
LEFT OUT RDLEG:2015:8 83: choice of the self-employed and of seamen; secrecy of the data
LEFT OUT RDLEG:2015:8 85, 86, 88, 89, 90: organs, manager and staff
LEFT OUT RDLEG:2015:8 87, 91: presence of the workers' representative, expenses, who answers for damage
LEFT OUT RDLEG:2015:8 95: reserves for common sickness and for stopped activity, from 5 to 20 per cent; how losses are covered from one reserve or another; stopped activity, where the society is only the paying office
LEFT OUT RDLEG:2015:8 96: surplus of common sickness and of stopped activity; greatest amount of the complementary reserve
LEFT OUT RDLEG:2015:8 99: other ways to complain under the general procedure
LEFT OUT RDLEG:2015:8 100: measures of the ministry; payment from the society's own old assets
LEFT OUT RDLEG:2015:8 101: how the society is wound up
LEFT OUT RD:2018:860 2, 6: list of programmes, wishes of the regions
LEFT OUT RD:2018:860 4: priorities of the year
LEFT OUT RD:2018:860 5: publication of the plans on the web page
LEFT OUT RD:2018:860 7: checks and data
LEFT OUT RD:2007:597 da-unica: use of the data by the inspectorate
LEFT OUT RD:1995:1993 1-12, 14-60, 63-100: other rules of the regulation of 1995
LEFT OUT RD:1995:1993 13: conditions that a prevention company had to meet
LEFT OUT RD:1995:1993 61, 62: sick notes, unpaid contributions, contents of the document, proposal of association and start of a new firm
LEFT OUT RDLEG:2000:5 40: amounts of the fines; see `LabourSanctions`
-/

namespace SpanishLaw.Labour.Mutuals

open SpanishLaw.Core

/-! ## What it may do -/

inductive Activity where
  | occupationalRisksCareAndBenefits
  | commonSicknessBenefit
  | pregnancyAndNursingRisk
  | stoppedActivityOfSelfEmployed
  | careOfSeriouslyIllChild
  /-- Advice, studies, programmes against accidents. -/
  | preventionAsSocialSecurity
  /-- Medical care for common illness, as such. -/
  | commonHealthCare
  /-- To be the outside prevention service that Ley 31/1995 demands of the firm. -/
  | outsidePreventionService
  | shareInPreventionCompany
  | winningMembers
  /-- Discounts, gifts, services free of charge for the member firm. -/
  | advantagesForMembers
  /-- To do for the firm what the firm owes as an employer, such as the risk assessment or the training. -/
  | dutiesOfTheEmployer
  | tradeForProfit
  deriving DecidableEq, Repr

/-- [RDLEG:2015:8 art. 80] «a) La gestión de las prestaciones económicas y de la asistencia sanitaria, incluida la rehabilitación, comprendidas en la protección de las contingencias de accidentes de trabajo y enfermedades profesionales» «así como de las
    actividades de prevención de las mismas contingencias que dispensa la acción protectora» «b) La gestión de la prestación económica por incapacidad temporal derivada de contingencias comunes. c) La gestión de las prestaciones por riesgo durante el embarazo y
    riesgo durante la lactancia natural. d) La gestión de las prestaciones económicas por cese en la actividad de los trabajadores por cuenta propia» «e) La gestión de la prestación por cuidado de menores afectados por cáncer u otra enfermedad grave.» «no podrá
    servir de fundamento a operaciones de lucro mercantil ni comprenderá actividades de captación de empresas asociadas o de trabajadores adheridos. Tampoco podrá dar lugar a la concesión de beneficios de ninguna clase a favor de los empresarios asociados, ni a la
    sustitución de estos en las obligaciones que les correspondan por su condición de empresarios.»
    [RDLEG:2015:8 art. 82] «En ningún caso las pruebas y tratamientos supondrán la asunción de la prestación de asistencia sanitaria derivada de contingencias comunes»
    [L:1995:31 art. 32] «no podrán desarrollar las funciones correspondientes a los servicios de prevención ajenos, ni participar con cargo a su patrimonio histórico en el capital social de una sociedad mercantil en cuyo objeto figure la actividad de prevención»
    [RD:2018:860 art. 5] «En ningún caso las actividades preventivas a realizar por las mutuas podrán suponer la sustitución de las empresas en el cumplimiento de las obligaciones establecidas en la Ley 31/1995» -/
def Activity.allowed : Activity → Bool
  | .occupationalRisksCareAndBenefits | .commonSicknessBenefit | .pregnancyAndNursingRisk | .stoppedActivityOfSelfEmployed | .careOfSeriouslyIllChild | .preventionAsSocialSecurity => true
  | _ => false

/-- What the society does to prevent accidents gives nobody a right to it, and frees no firm of its own duties.
    [RDLEG:2015:8 art. 82] «que no generan derechos subjetivos»
    [RD:2018:860 art. 1] «prestaciones asistenciales de la Seguridad Social que no generan derechos subjetivos en sus destinatarios»
    [RD:2018:860 art. 3] «no quedan, en ningún caso, eximidos del cumplimiento de sus obligaciones en materia de prevención de riesgos laborales» -/
structure PreventionProgramme where
  received : Bool
  ownDutyFulfilled : Bool
  deriving DecidableEq, Repr
def PreventionProgramme.canBeClaimed (_ : PreventionProgramme) : Bool := false
def PreventionProgramme.firmInBreach (p : PreventionProgramme) : Bool := !p.ownDutyFulfilled

theorem advice_is_no_excuse (r : Bool) : (PreventionProgramme.mk r false).firmInBreach = true := rfl

/-- What the two texts say of shares in a company that offers prevention services, bought from the society's old assets.
    [RD:1995:1993 art. 13] «las mutuas podrán participar, con cargo a su patrimonio histórico, en las sociedades mercantiles de prevención constituidas a este único fin» -/
inductive Text where
  | act | regulation
  deriving DecidableEq, Repr
def Text.sharesAllowed : Text → Bool
  | .act => false | .regulation => true
def Text.rank : Text → Rank
  | .act => .statute | .regulation => .royalDecree

/-- FINDING: the regulation of 1995 still allows, invoking article 32 of Ley 31/1995, what that article has forbidden since 2015. The act prevails. -/
theorem shares_collision : Text.sharesAllowed .act ≠ Text.sharesAllowed .regulation ∧ Activity.allowed .shareInPreventionCompany = Text.sharesAllowed .act ∧
    Text.rank .act ≠ Text.rank .regulation := by decide

/-- Money that it may spend on prevention in a year: from 0.3 to 1 per cent of the contributions for occupational risks collected in the last settled year. The exact percentage is fixed every year by the ministry; these are the outer limits.
    [RD:2018:860 art. 4] «entre el 0,3 y el 1 por ciento de sus ingresos por las cuotas efectivamente cobradas relativas a las contingencias profesionales» -/
def preventionBudgetAllowed (collected spent : NatCents) : Bool := decide (applyBpsFloor collected 30 ≤ spent) && decide (spent ≤ applyBpsFloor collected 100)

/-! ## Founding -/

/-- [RDLEG:2015:8 art. 81] «Que concurran un mínimo de cincuenta empresarios, quienes a su vez cuenten con un mínimo de treinta mil trabajadores y un volumen de cotización por contingencias profesionales no inferior a veinte millones de euros.» «Que limiten su
    actividad al ejercicio de las funciones establecidas en el artículo 80.» «Que presten fianza» «Que exista autorización del Ministerio de Empleo y Seguridad Social, previa aprobación de los estatutos de la mutua, e inscripción en el registro» -/
structure Founding where
  employers : Nat
  workers : Nat
  occupationalContributions : NatCents
  onlyActivitiesOfArticle80 : Bool
  security : Bool
  authorizedAndRegistered : Bool
  deriving DecidableEq, Repr
def Founding.valid (f : Founding) : Bool :=
  decide (50 ≤ f.employers) && decide (30000 ≤ f.workers) && decide (euros 20000000 ≤ f.occupationalContributions) && f.onlyActivitiesOfArticle80 && f.security && f.authorizedAndRegistered

/-! ## Joining and leaving -/

/-- Why a society wants to refuse a firm, or to end the agreement. None is good.
    [RDLEG:2015:8 art. 83] «deberán aceptar toda proposición de asociación y de adhesión que se les formule, sin que la falta de pago de las cotizaciones sociales les excuse del cumplimiento de la obligación ni constituya causa de resolución del convenio»
    [RD:1995:1993 art. 61] «no pudiendo la Mutua proceder a la resolución o suspensión del convenio de asociación» -/
inductive Pretext where
  | manyAccidents | unpaidContributions | tooSmall
  deriving DecidableEq, Repr
def Pretext.allowsRefusal : Pretext → Bool := fun _ => false

/-- A place of work of the firm. -/
structure Workplace where
  province : Nat
  society : Nat
  deriving DecidableEq, Repr

/-- All places of work in one province must be with one society; another province may be with another.
    [RDLEG:2015:8 art. 83] «proteger en la misma entidad a todos los trabajadores correspondientes a los centros de trabajo situados en la misma provincia»
    [RD:1995:1993 art. 61] «habrán de proteger en ella a la totalidad de sus trabajadores correspondientes a los centros de trabajo situados en la misma provincia» -/
def oneSocietyInEachProvince (ws : List Workplace) : Bool := ws.all fun a => ws.all fun b => a.province != b.province || a.society == b.society

theorem provinces_apart : oneSocietyInEachProvince [⟨28, 1⟩, ⟨28, 1⟩, ⟨8, 2⟩] = true ∧ oneSocietyInEachProvince [⟨28, 1⟩, ⟨28, 2⟩] = false := by decide

/-- End of the term that runs on `day`. The agreement lasts a year, ends on the last day of a month, and goes on by itself for a year each time. `firstEnd`: the end written in the first agreement; `years`: how often it went on.
    [RD:1995:1993 art. 62] «tendrá un plazo de vigencia de un año, debiendo coincidir en todo caso su vencimiento con el último día del mes, y se entenderá prorrogado tácitamente por períodos anuales, salvo denuncia en contrario del empresario, debidamente notificada,
    con un mes de antelación, como mínimo, a la fecha del vencimiento»
    [RDLEG:2015:8 art. 83] «tendrá un periodo de vigencia de un año, que podrá prorrogarse por periodos de igual duración» -/
def endOfTerm (firstEnd : Date) (years : Nat) : Date := { firstEnd.addYears years with day := daysInMonth (firstEnd.year + years) firstEnd.month }

/-- The firm leaves at the end of the term when its notice was served at least a month before. -/
def leavesAt (noticeServed termEnd : Date) : Date := if noticeServed.addMonths 1 ≤ termEnd then termEnd else endOfTerm termEnd 1

/-- A term that ends with February ends on the 29th in a leap year: the end is always the last day of the month. -/
theorem february_term : endOfTerm ⟨2027, 2, 28⟩ 1 = ⟨2028, 2, 29⟩ ∧ endOfTerm ⟨2028, 2, 29⟩ 1 = ⟨2029, 2, 28⟩ := by decide

/-- One day late binds for another year. -/
theorem late_notice_costs_a_year :
    leavesAt ⟨2026, 11, 30⟩ ⟨2026, 12, 31⟩ = ⟨2026, 12, 31⟩ ∧ leavesAt ⟨2026, 12, 1⟩ ⟨2026, 12, 31⟩ = ⟨2027, 12, 31⟩ := by decide

/-- Last day for the certificate of the end. Reading adopted: working days, as in administrative procedure; the text says only days. [RD:1995:1993 art. 62] «deberá entregar al empresario, en el plazo de diez días desde la notificación de la denuncia, certificación acreditativa del cese» -/
def certificateBy (p : Place) (noticeServed : Date) : Date := adminDaysExpiry p noticeServed 10

/-- The firm must hand in what the works council or the delegates say about its choice, if there are any. It need not agree with them.
    [RD:1995:1993 art. 61] «deberán entregar a la Mutua informe emitido al respecto por el comité de empresa o delegado de personal, salvo que no existieran dichos órganos de representación» -/
def reportOfRepresentativesEnclosed (haveRepresentatives reportEnclosed : Bool) : Bool := !haveRepresentatives || reportEnclosed

/-! ## Sick leave for common illness -/

/-- The society cannot discharge the patient itself; it proposes, the public health service decides.
    [RDLEG:2015:8 art. 82] «podrán formular propuestas motivadas de alta médica a través de los médicos dependientes de las mismas, dirigidas a la Inspección Médica de los Servicios Públicos de Salud» -/
inductive Answer where
  | accepted | refusedWithReport | none
  deriving DecidableEq, Repr
inductive Next where
  | rightEnds | leaveGoesOn | mayAskNationalInstitute
  deriving DecidableEq, Repr
/-- [RDLEG:2015:8 art. 82] «La estimación de la propuesta de alta dará lugar a que la mutua notifique la extinción del derecho» «Cuando, excepcionalmente, la Inspección Médica del servicio público de salud no conteste a la propuesta de alta formulada por la mutua en la forma y
    plazo establecidos, esta última podrá solicitar la emisión del parte de alta al Instituto Nacional de la Seguridad Social» -/
def Answer.next : Answer → Next
  | .accepted => .rightEnds | .refusedWithReport => .leaveGoesOn | .none => .mayAskNationalInstitute

/-- Silence of the health service never ends the leave. -/
theorem silence_is_no_discharge : Answer.next .none ≠ .rightEnds := by decide

/-- Last day for the answer of the health service, and for that of the national institute after it is asked.
    [RDLEG:2015:8 art. 82] «en un plazo máximo de cinco días hábiles desde el siguiente a la recepción de la propuesta de alta» «El plazo para resolver la solicitud será de cinco días hábiles desde el siguiente a su recepción.» -/
def answerBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 5

/-- The proposal goes at the same time to the patient. [RDLEG:2015:8 art. 82] «Las mutuas comunicarán simultáneamente al trabajador afectado y al Instituto Nacional de la Seguridad Social, para su conocimiento, que se ha enviado la mencionada propuesta de alta.»
    The first payments are provisional for two months, and may be corrected in that time only: [RDLEG:2015:8 art. 82] «Durante el plazo de dos meses siguientes a la liquidación y pago del subsidio, los pagos que se realicen tendrán carácter provisional» -/
def paymentFinal (paid today : Date) : Bool := decide (civilExpiry paid (.months 2) < today)

/-- Who first says whether an accident is one of work. [RDLEG:2015:8 art. 82] «corresponderá a las mutuas la determinación inicial del carácter profesional de la contingencia, sin perjuicio de su posible revisión o calificación por la entidad gestora competente»
    `managingBody`: what the managing body decided on review. -/
def occupational (society : Bool) (managingBody : Option Bool) : Bool := managingBody.getD society

/-- Before which courts one claims a benefit from the society. [RDLEG:2015:8 art. 99] «se sustanciarán ante el orden jurisdiccional social» And a decision works only once served: [RDLEG:2015:8 art. 82] «serán motivados y se formalizarán por escrito, estando supeditada su
    eficacia a la notificación al interesado» -/
def decisionWorks (inWriting reasoned served : Bool) : Bool := inWriting && reasoned && served

/-! ## People in its organs -/

/-- Whether someone may deal with the society for himself, by his tie to a member of its organs or to its management.
    [RDLEG:2015:8 art. 91] «no podrán comprar ni vender para sí mismos cualquier activo patrimonial de la entidad ni celebrar contratos de ejecución de obras, de realización de servicios o de entrega de suministros, excepto las empresas de servicios financieros o de suministros
    esenciales, que requerirán para contratar autorización previa» «relación conyugal o de parentesco, en línea directa o colateral, por consanguinidad, adopción o afinidad, hasta el cuarto grado, ni las personas jurídicas en las que cualquiera de las mencionadas personas, cargos o
    parientes sean titulares, directa o indirectamente, de un porcentaje igual o superior al 10 por ciento del capital social, ejerzan en las mismas funciones que impliquen poder de decisión o formen parte de sus órganos» -/
inductive Dealer where
  | member | spouse
  | relative (degree : Nat)
  /-- Company in which one of these holds this share, in basis points, or decides or sits in an organ. -/
  | company (share : BasisPoints) (decides : Bool)
  | stranger
  deriving DecidableEq, Repr
def Dealer.barred : Dealer → Bool
  | .member | .spouse => true
  | .relative d => decide (d ≤ 4)
  | .company s d => decide (1000 ≤ s) || d
  | .stranger => false
/-- `essential`: financial services or essential supplies. -/
def mayContract (d : Dealer) (essential authorized : Bool) : Bool := !d.barred || (essential && authorized)
/-- Assets of the society can never be bought or sold by them. Reading adopted: the exception for financial and essential supplies speaks of contracts, not of these sales. -/
def mayBuyOrSellAssets (d : Dealer) : Bool := !d.barred

theorem authorization_opens_no_sale (n : Nat) (h : n ≤ 4) : mayContract (.relative n) true true = true ∧ mayBuyOrSellAssets (.relative n) = false := by
  simp [mayContract, mayBuyOrSellAssets, Dealer.barred, h]

/-- Members of the board: from ten to twenty firms. [RDLEG:2015:8 art. 87] «entre diez y veinte empresarios asociados» Nobody sits in the organs of two societies: [RDLEG:2015:8 art. 91] «las personas que formen parte de cualquiera de estos órganos en otra mutua» -/
def boardSizeValid (firms : Nat) : Bool := decide (10 ≤ firms) && decide (firms ≤ 20)

/-! ## Surplus and liability -/

/-- Least and greatest reserve for occupational risks, from the yearly mean of the contributions of three years.
    [RDLEG:2015:8 art. 95] «tendrá una cuantía mínima equivalente al 20 por ciento de la media anual de las cuotas ingresadas en el último trienio» «podrá elevarse hasta el 30 por ciento» -/
def leastReserve (meanContributions : NatCents) : NatCents := applyBpsFloor meanContributions 2000
def greatestReserve (meanContributions : NatCents) : NatCents := applyBpsFloor meanContributions 3000

/-- Use of the surplus of occupational risks after the reserve is filled.
    [RDLEG:2015:8 art. 96] «El 5 por ciento del excedente» «se ingresará con anterioridad al 31 de julio de cada ejercicio en la cuenta especial del Fondo de Contingencias Profesionales» «se aplicará a la dotación de la Reserva Complementaria» «El 10 por ciento del excedente» «se aplicará a la
    dotación de la Reserva de Asistencia Social» «El 80 por ciento del excedente» «en el Fondo de Reserva de la Seguridad Social» -/
inductive Use where
  | occupationalFund | complementaryReserve | socialAidReserve | reserveFundOfSocialSecurity
  deriving DecidableEq, Repr
def Use.share : Use → BasisPoints
  | .occupationalFund => 500 | .complementaryReserve => 500 | .socialAidReserve => 1000 | .reserveFundOfSocialSecurity => 8000

/-- The four shares are the whole surplus: nothing goes to the member firms. -/
theorem nothing_for_members : ([Use.occupationalFund, .complementaryReserve, .socialAidReserve, .reserveFundOfSocialSecurity].map Use.share).sum = 10000 := by decide

/-- The member firms can be called on to fill the reserve when it is below 80 per cent of its least amount and the ministry thinks it needful. They answer also, with no such threshold, for the other debts of the article:
    [RDLEG:2015:8 art. 100] «b) Los gastos indebidos por no corresponder a prestaciones, servicios u otros conceptos comprendidos en la colaboración» «c) Los excesos en los gastos de administración y por sanciones económicas impuestas» «f) Las obligaciones contraídas por la mutua cuando
    la misma no las cumpla en la forma establecida legalmente»
    [RDLEG:2015:8 art. 100] «cuando la misma no alcance el 80 por ciento de su cuantía mínima, después de aplicarse las reservas en la forma establecida en el artículo 95 y el Ministerio de Empleo y Seguridad Social lo entienda necesario» -/
def membersCalledForReserve (reserve meanContributions : NatCents) (ministryThinksNeedful : Bool) : Bool :=
  decide (100 * reserve < 80 * leastReserve meanContributions) && ministryThinksNeedful

/-- What one firm owes of a call of `total`: in proportion to its contributions, not the whole.
    [RDLEG:2015:8 art. 100] «será proporcional al importe de las cuotas de la Seguridad Social que les corresponda satisfacer por las contingencias protegidas por la mutua» -/
def callShare (total ownContributions allContributions : NatCents) : NatCents := divRound (total * ownContributions) allContributions .floor

theorem call_never_above_total (t o a : NatCents) (h : o ≤ a) (k : 0 < a) : callShare t o a ≤ t := by
  unfold callShare divRound
  have : t * o ≤ t * a := Nat.mul_le_mul_left t h
  have n : (a == 0) = false := beq_false_of_ne (Nat.ne_of_gt k)
  simp only [n]
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm a t]; exact this)

/-- Whether a firm that left can still be called on: for what arose while it belonged, until five years after the end of the financial year in which it left. Reading adopted: the financial year is the calendar year.
    [RDLEG:2015:8 art. 100] «se extenderá hasta el pago de las obligaciones contraídas durante el periodo de tiempo en el que haya permanecido asociado el empresario o sean consecuencia de operaciones realizadas durante el mismo. En caso de cese en la asociación, la responsabilidad
    prescribirá a los cinco años del cierre del ejercicio en que finalizó aquella.» -/
def liableAfterLeaving (left today : Date) (arisenWhileMember : Bool) : Bool := arisenWhileMember && decide (today ≤ civilExpiry ⟨left.year, 12, 31⟩ (.years 5))

/-- Who leaves on 31 January stays liable eleven months longer than who left a month before. -/
theorem january_leaver :
    liableAfterLeaving ⟨2025, 12, 31⟩ ⟨2031, 1, 1⟩ true = false ∧ liableAfterLeaving ⟨2026, 1, 31⟩ ⟨2031, 1, 1⟩ true = true ∧ liableAfterLeaving ⟨2026, 1, 31⟩ ⟨2032, 1, 1⟩ true = false := by decide

/-! ## Sanctions made public -/

inductive Severity where
  | light | serious | verySerious
  deriving DecidableEq, Repr

/-- A sanction for a breach of the rules on safety at work. -/
structure Sanction where
  severity : Severity
  finalSince : Option Date
  /-- The inspector's record and the decision both say that it will be published. -/
  publicationAnnounced : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2000:5 art. 40] «Las sanciones impuestas por infracciones muy graves, una vez firmes, se harán públicas en la forma que se determine reglamentariamente.»
    [RD:2007:597 art. 1] «la forma en que deben hacerse públicas las sanciones administrativas impuestas por infracciones muy graves en materia de prevención de riesgos laborales»
    [RD:2007:597 art. 2] «deberá hacerse constar que dicha sanción será hecha pública en la forma prevista en este artículo» «Una vez que las sanciones adquieran firmeza»
    `none`: the record or the decision forgot to announce it; the act wants every such sanction published, and the decree does not say what the omission does. -/
def Sanction.published (s : Sanction) : Option Bool :=
  if s.severity ≠ .verySerious ∨ s.finalSince = none then some false else if s.publicationAnnounced then some true else none

theorem not_while_appeal_runs (v : Severity) (b : Bool) : (Sanction.mk v none b).published = some false := by simp [Sanction.published]

/-- Last day for the publication in the official gazette of the State or of the region.
    [RD:2007:597 art. 2] «La publicación de la sanción se realizará en un plazo no superior a tres meses a contar desde la fecha de adquisición de firmeza del acto.» The text does not say what follows if it is late. -/
def publishBy (p : Place) (final : Date) : Date := adminExpiry p final (.months 3)

/-- What the notice holds. [RD:2007:597 art. 3] «Nombre o razón social de la empresa sancionada. Sector de actividad a que se dedica. Número de Documento Nacional de Identidad de las personas físicas o Código de Identificación Fiscal de las personas jurídicas. Domicilio social. Infracción
    cometida. Sanción económica impuesta, incluyendo la cuantía de la misma» «Fecha de extensión del acta de infracción. Fecha en la que la sanción adquiere firmeza.» «no alcanzará a los recargos de prestaciones económicas del sistema de la Seguridad Social» -/
inductive Datum where
  | nameOfFirm | sector | taxNumber | seat | infringement | fineAndOtherSanctions | dateOfRecord | dateFinal | surchargeOnBenefits
  deriving DecidableEq, Repr
def Datum.published : Datum → Bool
  | .surchargeOnBenefits => false
  | _ => true

/-- Last day on which the public register shows it. [RD:2007:597 art. 4] «se cancelarán a los cinco años a contar desde el día siguiente a aquel en que se hubieran publicado» -/
def shownUntil (published : Date) : Date := civilExpiry published (.years 5)

theorem register_example : shownUntil ⟨2026, 3, 10⟩ = ⟨2031, 3, 10⟩ := by decide

end SpanishLaw.Labour.Mutuals
