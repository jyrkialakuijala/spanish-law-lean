import SpanishLaw.Core.Money
import SpanishLaw.Core.Days

/-!
# Customer service and complaints

Which businesses fall under Ley 10/2025 on customer service (*servicios de atención a la clientela*), how fast they must answer calls and complaints, what they may not
do meanwhile, and the general rule of the consumer code for all others.

COVERS RDLEG:2007:1 21
COVERS L:2025:10 2, 4, 8, 10-14, 17-18, dt-unica
COVERS L:2017:7 18, 40
COVERS L:2010:43 10
LEFT OUT RD:2026:88 55: other duties of the service of electricity companies
LEFT OUT RD:2000:1955 103: times for connections and other works
LEFT OUT L:2017:7 18, 40: grounds other than time on which the body refuses a complaint; information given in advance
LEFT OUT L:2010:43 10: way to the authority and the arbitration boards
LEFT OUT RDLEG:2007:1 21: the right to go to a body for alternative dispute resolution, by reference to another act
LEFT OUT L:2025:10 2: which articles do not hold for the financial sector is modelled only for the audit
LEFT OUT RDLEG:2007:1 59: rules of a sector that come from Union law or protect more; contracts paid with personal data
LEFT OUT L:2025:10 2: the General State Administration, offers against payment; regional law, which can add to the act
LEFT OUT L:2025:10 4, 8, 10: accessibility, languages, supervisor on request
LEFT OUT L:2025:10 11, 12: when a mere query needs a key and a receipt
LEFT OUT L:2025:10 12, 13: receipts and recordings of calls, language and channel of the answer, mass failures of water, energy and telecommunications
LEFT OUT L:2025:10 17: contents of the answer on an interruption
LEFT OUT L:2025:10 14: business hours of the service
LEFT OUT L:2022:11 65: other duties of the service of telephone and internet companies; languages
-/

namespace SpanishLaw.Business.CustomerService

open SpanishLaw.Core

/-! ## Who falls under the act -/

/-- Services of basic general interest. -/
inductive BasicService where
  | waterGasElectricity | airRailOrCoachTransport
  /-- Passengers by sea or on inland waterways. -/
  | transportByWater
  | post | electronicCommunications | financial
  deriving DecidableEq, Repr

structure Company where
  /-- The basic service it performs, if any. -/
  basic : Option BasicService
  /-- It sells goods or services mainly to consumers. -/
  mainlyConsumers : Bool
  /-- Persons employed, turnover and balance sheet of the year before, alone or in its group. -/
  staff : Nat
  turnover : NatCents
  balance : NatCents
  deriving DecidableEq, Repr

/-- [L:2025:10 art. 2] «hayan ocupado al menos a 250 personas trabajadoras, su volumen de negocios anual haya excedido de 50 millones de euros, o su balance de negocios anual haya excedido de 43
    millones de euros»: one of the three is enough. -/
def Company.large (c : Company) : Bool := decide (250 ≤ c.staff ∨ euros 50000000 < c.turnover ∨ euros 43000000 < c.balance)

/-- [L:2025:10 art. 2] «Esta ley será de aplicación a todas las empresas, establecidas en España o en cualquier otro Estado, que lleven a cabo la ejecución efectiva de los siguientes servicios de
    carácter básico de interés general, ofrecidos o prestados en territorio español» «servicios diferentes a los recogidos en el apartado anterior en territorio español destinados principalmente a
    personas consumidoras y usuarias»
    Not modelled: non-profit entities and cooperatives with fewer than 250 workers, for which the act waits for a regulation. -/
def Company.covered (c : Company) : Bool := c.basic.isSome || (c.mainlyConsumers && c.large)

/-- A supplier of electricity with three employees is covered, a shop with 249 is not unless its turnover or balance is large. -/
theorem size_matters_only_outside_basic_services (s : BasicService) (m : Bool) (n : Nat) (t b : NatCents) :
    Company.covered ⟨some s, m, n, t, b⟩ = true ∧ Company.covered ⟨none, true, 249, 0, 0⟩ = false := by
  constructor
  · rfl
  · decide

/-- Until when existing services had to be adapted. [L:2025:10 art. dt-unica] «deberán adaptar sus servicios de atención a la clientela a las disposiciones de la misma en el plazo de doce meses desde
    su entrada en vigor». The act is in force from 28 December 2025. -/
def adaptationEnds : Date := civilExpiry ⟨2025, 12, 28⟩ (.months 12)

theorem adaptation_over : adaptationEnds = ⟨2026, 12, 28⟩ := by decide

/-! ## Time to answer -/

inductive Matter where
  /-- A complaint about the goods, the service or the offer (*queja o reclamación*). -/
  | complaint
  /-- A query that needs further steps, or a request on the contract (*consulta*, *incidencia*). -/
  | queryOrRequest
  /-- A bill or a charge that was not owed. -/
  | billing
  /-- An interruption of a basic service that runs over time. -/
  | interruption
  deriving DecidableEq, Repr

/-- When the answer is due. -/
inductive Due where
  | workingDays (n : Nat)
  /-- Days that the text does not call working days. -/
  | days (n : Nat)
  | hours (n : Nat)
  | months (n : Nat)
  deriving DecidableEq, Repr

/-- Whether an answer in this time surely comes within fifteen calendar days. Working days have no fixed length: up to five are taken to fit (reading adopted), more are not. -/
def Due.withinFifteenDays : Due → Bool
  | .days n => decide (n ≤ 15)
  | .workingDays n => decide (n ≤ 5)
  | .hours n => decide (n ≤ 360)
  | .months _ => false

/-- The longest time that Ley 10/2025 sets by itself, if no rule of the sector sets another.
    [L:2025:10 art. 17] «en el plazo máximo de quince días hábiles desde su presentación, salvo que la normativa sectorial establezca un plazo distinto» «No obstante lo anterior, en el supuesto de contratos de tracto
    sucesivo vinculados a los servicios de carácter básico de interés general» «deberán ser respondidas en el plazo máximo de dos horas» «relacionadas con facturación o cobros indebidos deberán ser respondidas en el
    plazo máximo de cinco días» -/
def ownLimit : Matter → Due
  | .complaint | .queryOrRequest => .workingDays 15
  | .billing => .days 5
  | .interruption => .hours 2

/-- The limit that governs; `none` for a query to a business outside that act, on which the texts are silent. A matter on a bill or an interruption is taken here to be put as a complaint. `sectorLimit`: the limit that the rules of the sector set, if any (financial services: `ComplaintsHandling.lean`).
    [RDLEG:2007:1 art. 21] «Los empresarios deberán dar respuesta a las reclamaciones recibidas en el plazo más breve posible y, en todo caso, en el plazo máximo de quince días desde la presentación de la reclamación.»
    This binds every business, and Ley 10/2025 gives way to it: [L:2025:10 art. 2] «Lo establecido en esta ley se aplicará con carácter supletorio respecto de lo dispuesto en otras leyes generales para la defensa de las personas
    consumidoras y usuarias o en la normativa sectorial»
    Reading adopted: so a complaint must be answered in fifteen calendar days by large companies too; the shorter limits for bills and interruptions stand beside it.
    A rule of the sector goes before Ley 10/2025 («considerando siempre de aplicación preferente la normativa sectorial»). Against the fifteen days of the code it must respect the level of protection of the code, save where it
    comes from Union law ([RDLEG:2007:1 art. 59] «deberá respetar el nivel de protección dispensado en esta ley»); whether a given one does is not decided here: `none` for a complaint, also on a bill, under a rule that gives more than the fifteen days.
    A shorter one holds: «la regulación sectorial podrá elevar el nivel de protección conferido por esta ley». -/
def answerDue (coveredByAct : Bool) (sectorLimit : Option Due) (m : Matter) : Option Due :=
  match m, sectorLimit, coveredByAct with
  | .complaint, some d, _ | .billing, some d, _ => if d.withinFifteenDays then some d else none
  | .complaint, none, _ => some (.days 15)
  | _, some d, _ => some d
  | m, none, true => some (ownLimit m)
  | .queryOrRequest, none, false => none
  | _, none, false => some (.days 15)

/-- Last day, for limits in days. Working days are counted here as Saturdays, Sundays and holidays left out: the act does not say it, reading adopted from the general use of the word.
    `none` for the limit of two hours. -/
def lastDay (p : Place) (received : Date) : Due → Option Date
  | .workingDays n => some (adminDaysExpiry p received n)
  | .days n => some (civilExpiry received (.days n))
  | .hours _ => none
  | .months n => some (civilExpiry received (.months n))

/-- FINDING: two limits for one complaint. The same act that brought fifteen working days left fifteen days in art. 21 of the consumer code and yields to that code; its own limit for complaints of consumers
    is empty. This rests on the reading above; the same act rewrote art. 21 and wrote fifteen days there, not working days. A complaint of 1 December 2026: the code ends on the 16th, the act on the 23rd. -/
theorem two_limits_for_one_complaint :
    (answerDue true none .complaint).bind (lastDay .plain ⟨2026, 12, 1⟩) = some ⟨2026, 12, 16⟩ ∧ lastDay .plain ⟨2026, 12, 1⟩ (ownLimit .complaint) = some ⟨2026, 12, 23⟩ := by decide

/-! ### The fifteen days in each text, with its scope and its time -/

/-- First day of the wording of art. 21 that says fifteen days, and of Ley 10/2025. -/
def reformFrom : Date := ⟨2025, 12, 28⟩

/-- Last day for any business to answer a complaint of a consumer under the code alone. The days are calendar days: the code does not call them working days, and for civil terms [CC art. 5] «En el cómputo civil de los plazos no se excluyen los días inhábiles.»
    Before 28 December 2025 it was a month: [RDLEG:2007:1@2025-12-27 art. 21] «Los empresarios deberán dar respuesta a las reclamaciones recibidas en el plazo más breve posible y, en todo caso, en el plazo máximo de un mes desde la presentación de la reclamación.»
    Reading adopted: the day of the complaint decides which wording holds; the texts have no transitional rule for complaints already made. -/
def codeAnswerBy (filed : Date) : Date := if filed < reformFrom then civilExpiry filed (.months 1) else civilExpiry filed (.days 15)

/-- Whether the limits that Ley 10/2025 sets by itself (`ownLimit`) can already be asked of a company that existed when it came: the twelve months to adapt its service have passed. The article speaks of the provisions of that act; that it also puts off the new art. 21 of the code, which binds companies outside the act too, it does not say.
    [L:2025:10 art. dt-unica] «Las empresas incluidas en el ámbito de aplicación de la presente ley deberán adaptar sus servicios de atención a la clientela a las disposiciones de la misma en el plazo de doce meses desde su entrada en vigor.» -/
def ownLimitsDue (day : Date) : Prop := adaptationEnds < day
instance (d : Date) : Decidable (ownLimitsDue d) := inferInstanceAs (Decidable (_ < _))

/-- A complaint of 27 December 2025 could wait a month, one of the day after fifteen days; the limits of Ley 10/2025 itself are due from 29 December 2026. -/
theorem answer_by_date : codeAnswerBy ⟨2025, 12, 27⟩ = ⟨2026, 1, 27⟩ ∧ codeAnswerBy ⟨2025, 12, 28⟩ = ⟨2026, 1, 12⟩ ∧ ¬ ownLimitsDue ⟨2026, 12, 28⟩ ∧ ownLimitsDue ⟨2026, 12, 29⟩ := by decide

/-- Rules of a sector on the time to answer a complaint. -/
inductive SectorComplaint where
  | electricity
  /-- On metering, bills or wrongful cuts of electricity: small supplies, below 15 kW. -/
  | electricityMeterBillCut (below15kW : Bool)
  | post
  /-- Other than payment services, which have fifteen working days (`ComplaintsHandling.lean`). -/
  | financial
  /-- No rule of its own on the time was found in the charter of users. -/
  | electronicCommunications
  deriving DecidableEq, Repr

/-- The limit of the sector, to be given to `answerDue` as `sectorLimit`.
    [RD:2026:88 art. 55] «las empresas comercializadoras, prestadoras de servicios de agregación y los distribuidores contestarán las quejas o reclamaciones en el plazo máximo de quince días hábiles, sin perjuicio del plazo establecido en el artículo 103.2 apartado D) del Real Decreto 1955/2000, de 1 de diciembre»
    [RD:2000:1955 art. 103] «Atención de las reclamaciones que los consumidores hubieran presentado en relación a la medida de consumo, facturas emitidas, cortes indebidos, en un plazo máximo de cinco días hábiles para los usuarios de menos de 15 kW contratados y de quince días hábiles para el resto.»
    [L:2010:43 art. 10] «las reclamaciones deberán ser resueltas conforme a derecho y notificadas a los interesados en el plazo máximo de un mes desde la fecha de su presentación»
    [L:2002:44 art. 29-septies] «El expediente deberá finalizar en el plazo máximo de un mes» -/
def SectorComplaint.limit : SectorComplaint → Option Due
  | .electricity => some (.workingDays 15)
  | .electricityMeterBillCut small => some (.workingDays (if small then 5 else 15))
  | .post | .financial => some (.months 1)
  | .electronicCommunications => none

/-- The five working days for a small supply hold; the month of the post and the fifteen working days of electricity are open against the code. -/
theorem shorter_sector_limit_holds :
    answerDue true (SectorComplaint.electricityMeterBillCut true).limit .billing = some (.workingDays 5) ∧ answerDue true (SectorComplaint.electricityMeterBillCut false).limit .billing = none
    ∧ answerDue true SectorComplaint.post.limit .complaint = none := by decide

/-- FINDING: the decree on electricity of 2026 gives fifteen working days and in the same article asks the service to keep art. 21 of the consumer code, which gives fifteen days; a decree cannot take from the code, whose level of protection the rules of a sector must respect. A company that answers on the last day of the decree is late by the code. Post offices, by an act of 2010, have a month.
    [RD:2026:88 art. 55] «Los servicios de atención al consumidor deberán cumplir los requisitos establecidos en el artículo 21 del texto refundido de la Ley General para la Defensa de los Consumidores y Usuarios»
    [RDLEG:2007:1 art. 59] «La regulación sectorial de los contratos con los consumidores y usuarios deberá respetar el nivel de protección dispensado en esta ley, sin perjuicio de que prevalezcan y sean de aplicación preferente las disposiciones sectoriales respecto de aquellos aspectos expresamente previstos en las disposiciones del derecho de la Unión Europea de las que traigan causa.» -/
theorem sector_limits_beyond_the_code :
    codeAnswerBy ⟨2026, 12, 1⟩ = ⟨2026, 12, 16⟩ ∧ (SectorComplaint.electricity.limit).bind (lastDay .plain ⟨2026, 12, 1⟩) = some ⟨2026, 12, 23⟩
    ∧ (SectorComplaint.post.limit).bind (lastDay .plain ⟨2026, 12, 1⟩) = some ⟨2027, 1, 1⟩
    ∧ ((SectorComplaint.electricityMeterBillCut true).limit).bind (lastDay .plain ⟨2026, 12, 1⟩) = some ⟨2026, 12, 9⟩ := by decide

/-- From which day an out-of-court body must take the complaint although the business has not answered, and the last day to bring it there.
    [L:2017:7 art. 18] «la reclamación habrá de ser admitida si hubiera transcurrido más de un mes desde que el consumidor presentó la reclamación al empresario y este no ha comunicado su resolución» «Si el consumidor presentara ante la entidad de resolución alternativa la reclamación transcurrido más de un año desde la interposición de la misma ante el empresario reclamado o su servicio de atención al cliente.» -/
def bodyMustAdmitFrom (filed : Date) : Date := (civilExpiry filed (.months 1)).addDays 1
def bodyMayRefuseAfter (filed : Date) : Date := civilExpiry filed (.years 1)

/-- A business that has not answered must still name the bodies within a month. [L:2017:7 art. 40] «en el momento de la contestación de la reclamación o en el plazo máximo de un mes desde su interposición si el empresario no hubiera contestado la misma de forma expresa» -/
def bodiesNamedBy (filed : Date) : Date := civilExpiry filed (.months 1)

/-- FINDING: the reform of 2025 cut the time of the business to fifteen days and left the month in the act on out-of-court bodies: between the two the business is late, and the admission is not yet certain. The body can refuse only him who has not turned to the business first:
    [L:2017:7 art. 18] «Si el consumidor no se hubiera puesto previamente en contacto con el empresario para tratar de resolver el asunto o no acreditara haber intentado la comunicación con este.» Whether a complaint left without answer for fifteen days is contact enough the act does not say; after the month it must be. -/
theorem two_weeks_without_a_body : codeAnswerBy ⟨2026, 12, 1⟩ = ⟨2026, 12, 16⟩ ∧ bodyMustAdmitFrom ⟨2026, 12, 1⟩ = ⟨2027, 1, 2⟩ := by decide

/-- Time to complete an incomplete complaint: not less than ten working days, and only then the limit starts.
    [L:2025:10 art. 13] «la empresa concederá un plazo no inferior a diez días hábiles a la clientela para su subsanación. Será a partir de la subsanación cuando se inicie el plazo de resolución» -/
def completionPeriodOk (workingDays : Nat) : Bool := decide (10 ≤ workingDays)

/-! ## Telephone and persons -/

/-- Quality of the calls over a period: calls, calls answered in less than three minutes. -/
structure Calls where
  received : Nat
  answeredInTime : Nat
  deriving DecidableEq, Repr

/-- [L:2025:10 art. 10] «garantizando que el 95 % de las llamadas recibidas sean atendidas, de media, en un plazo inferior a tres minutos»
    The same measure holds for the request to speak to a person: [L:2025:10 art. 8] «garantizando que el 95 % de las solicitudes de atención personalizadas sean atendidas, de media, en un plazo inferior a tres minutos» -/
def Calls.ok (c : Calls) : Bool := decide (95 * c.received ≤ 100 * c.answeredInTime)

/-- A way of dealing with callers. -/
structure Line where
  /-- Only machines answer. -/
  machineOnly : Bool
  humanOnRequest : Bool
  /-- It ends the call because the caller waited too long. -/
  cutsLongWaits : Bool
  /-- Price of a call for the customer and price of a standard call to a fixed or mobile number. -/
  cost : NatCents
  standardCost : NatCents
  /-- It passes callers of a free number on to one that costs. -/
  divertsToPaid : Bool
  deriving DecidableEq, Repr

/-- [L:2025:10 art. 8] «Se prohíbe el empleo de contestadores automáticos u otros medios análogos como medio exclusivo de atención a la clientela.» «Las empresas no podrán cortar una comunicación con el cliente
    por razón de tiempo de espera elevado.» [L:2025:10 art. 10] «no suponga para la persona consumidora y usuaria un coste superior al coste de una llamada a una línea telefónica fija geográfica o móvil
    estándar» «Se prohíbe la derivación de un teléfono gratuito a números que impliquen un coste para la clientela»
    [RDLEG:2007:1 art. 21] «el uso de tal línea no podrá suponer para el consumidor y usuario un coste superior al coste de una llamada a una línea telefónica fija geográfica o móvil estándar» «deberán garantizar una atención personal directa»: these last two bind every business that serves its customers by telephone, the others only those under Ley 10/2025. -/
def Line.lawful (l : Line) : Bool := !l.machineOnly && l.humanOnRequest && !l.cutsLongWaits && decide (l.cost ≤ l.standardCost) && !l.divertsToPaid

theorem chatbot_alone_unlawful (l : Line) (h : l.machineOnly = true) : l.lawful = false := by simp [Line.lawful, h]

/-- Businesses that need a free number besides. [RDLEG:2007:1 art. 21] «las empresas prestadoras de los mismos deberán disponer, en cualquier caso, de un teléfono de atención al consumidor gratuito» They are those of
    «suministro y distribución de agua y energía, financieros y de seguros, postales, transporte aéreo de pasajeros, transporte de viajeros por ferrocarril, transporte de viajeros en autobús o autocar, los
    sanitarios, así como aquellos que legalmente se determinen». Electronic communications and transport by water are not in this list, though they are in that of Ley 10/2025; insurance and
    health care are only in this one. -/
inductive Provider where
  | basic (s : BasicService) | insurance | healthCare | other
  deriving DecidableEq, Repr

def freeNumberNeeded : Provider → Bool
  | .basic .electronicCommunications | .basic .transportByWater | .other => false
  | _ => true

/-- Every business: customer service is no channel for selling. [RDLEG:2007:1 art. 21] «prohibiéndose expresamente la utilización de este servicio para la utilización y difusión de actividades de comunicación comercial de todo tipo» -/
def advertisingInServiceAllowed : Bool := false

/-- Ways to complain that every business must offer. [RDLEG:2007:1 art. 21] «deberá incluir, al menos, el medio por el que se inició la relación contractual, así como la vía postal, telefónica y un medio de comunicación electrónica» -/
def channelsOk (wayTheContractBegan post telephone electronic : Bool) : Bool := wayTheContractBegan && post && telephone && electronic

/-- Hours in which interruptions can be reported. [L:2025:10 art. 14] «el servicio de atención a la clientela estará disponible 24 horas al día, todos los días del año, para la comunicación de incidencias relativas a
    la continuidad del servicio» Small sellers of electricity, gas and telephone services are free of it: [L:2025:10 art. dt-unica] «no resultarán de aplicación en tanto en cuanto no alcance la empresa prestadora del servicio o grupo de
    empresas al que pertenezca una cuota del mercado nacional del 5 % y no pertenezca a la categoría de empresas que se definen en el apartado 2 del artículo 2»
    Reading adopted: a seller below five per cent is free only if it is not a large company either. -/
def roundTheClock (basicAndContinuous sellerOfEnergyOrTelephone fivePercentOfMarket large : Bool) : Bool :=
  basicAndContinuous && (!sellerOfEnergyOrTelephone || fivePercentOfMarket || large)

/-! ## While the complaint is open -/

/-- Whether a continuing service may be suspended as far as the complaint goes. Telephone and internet: `phoneMaySuspend`. `related`: the complaint concerns the reason of the suspension; `answered`: an express answer with reasons has been given; `bodyStillDealing`: the customer took the complaint on to an out-of-court body, which has not answered yet.
    [L:2025:10 art. 4] «no podrá suspenderse la prestación del servicio por parte del empresario con posterioridad a la presentación de la reclamación si la reclamación está directamente relacionada con el motivo de la
    pretendida suspensión, salvo que el mantenimiento del servicio pudiera afectar a la seguridad de las personas o de las cosas y en tanto no tenga lugar la comunicación a la persona consumidora de la resolución
    expresa y motivada de aquella, salvo en los casos en los que así lo determine la normativa sectorial que resulte de aplicación» «se extenderá en el caso de que la queja, reclamación o incidencia sea elevada por la clientela a otros sistemas de resolución extrajudicial de
    conflictos» -/
def maySuspend (complaintMade related answered bodyStillDealing safetyRisk sectorRuleAllows : Bool) : Bool :=
  !(complaintMade && related && (!answered || bodyStillDealing)) || safetyRisk || sectorRuleAllows

/-- Whether a debt may be collected while an out-of-court body deals with the complaint. `related`: the debt is the one complained of; `answered`: the body has told the consumer its decision with reasons (reading adopted: the decision meant is that of the body). [L:2025:10 art. 13] «dará lugar a la suspensión de las acciones de gestión de cobro o suspensión del servicio, en el caso de servicios de
    tracto sucesivo, relacionadas con ella» «salvo en aquellos casos en los que así lo determine la normativa sectorial aplicable» It does not hold for the financial sector: [L:2025:10 art. 2] «no serán de aplicación al
    sector financiero el apartado 8 del artículo 13, ni los artículos 18, 19, 21, 22 y 23» -/
def mayCollect (beforeOutOfCourtBody related answered financialSector sectorRuleAllows : Bool) : Bool :=
  !beforeOutOfCourtBody || !related || answered || financialSector || sectorRuleAllows

/-- An open complaint about the bill stops the cut-off for that bill, not one for another reason. -/
theorem complaint_stops_cutoff : maySuspend true true false false false false = false ∧ maySuspend true true true true false false = false ∧ maySuspend true false false false false false = true := by decide

/-- Telephone and internet: the rule of the sector takes the protection away, for collecting and for cutting off. Temporary suspension: arrears of more than one month from the bill, after a warning.
    [L:2022:11 art. 65] «no impedirá o suspenderá las acciones de gestión de cobro relacionadas con ella que ejercite el operador» «no impedirá que, en caso de retraso en el pago total o parcial por el usuario durante un período superior a un mes desde la presentación a éste del documento de cargo correspondiente a la facturación del servicio de comunicaciones electrónicas, el operador pueda acordar, previo aviso al usuario, su suspensión temporal» -/
def phoneMaySuspend (billed today : Date) (warned : Bool) : Bool := warned && decide (civilExpiry billed (.months 1) < today)

/-- For good: more than three months of arrears, or two temporary suspensions, and a warning. [L:2022:11 art. 65] «en caso de retraso en el pago total o parcial del servicio por un período superior a tres meses o la suspensión temporal, en dos ocasiones, del contrato por mora en el pago de los servicios correspondientes, el operador pueda acordar, previo aviso al usuario, la interrupción definitiva del servicio y la correspondiente resolución del contrato»
    Reading adopted: the three months run from the bill, as the one month does. -/
def phoneMayEnd (billed today : Date) (suspensionsForArrears : Nat) (warned : Bool) : Bool :=
  warned && (decide (civilExpiry billed (.months 3) < today) || decide (2 ≤ suspensionsForArrears))

/-- FINDING: Ley 10/2025 bars the cut-off while a complaint about the bill is open, and by one of its own final provisions says the opposite for telephone and internet, a sector in its list. A bill of 1 September 2026, disputed at once: the line can be cut from 2 October, the water not. -/
theorem disputed_phone_bill :
    phoneMaySuspend ⟨2026, 9, 1⟩ ⟨2026, 10, 2⟩ true = true ∧ phoneMaySuspend ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ true = false ∧ maySuspend true true false false false false = false
    ∧ mayCollect true true false false (sectorRuleAllows := true) = true ∧ mayCollect true true false false false = false := by decide

/-- An answer to a complaint. -/
structure Answer where
  addressesAllPoints : Bool
  specificReasonsIfRefused : Bool
  /-- When refused: names the bodies to which the customer can turn. -/
  namesOutOfCourtBodies : Bool
  refused : Bool
  deriving DecidableEq, Repr

/-- [L:2025:10 art. 13] «la resolución deberá dar contestación a todas las cuestiones expuestas por la clientela e incorporar una motivación precisa y completa respecto de ellas en el caso de no acceder a las pretensiones de la
    clientela, sin que quepan contestaciones genéricas» «deberá informar en la resolución sobre los sistemas de resolución extrajudicial de conflictos» -/
def Answer.ok (a : Answer) : Bool := a.addressesAllPoints && (!a.refused || (a.specificReasonsIfRefused && a.namesOutOfCourtBodies))

/-- Whether the file may be closed. [L:2025:10 art. 13] «En ningún caso se podrá cerrar la tramitación de una consulta, queja, reclamación o incidencia por el transcurso del plazo fijado para su resolución que no sea imputable a
    la clientela.» -/
def mayClose (answered customerFailedToComplete : Bool) : Bool := answered || customerFailedToComplete

/-- [L:2025:10 art. 11] «Las empresas deberán proporcionar a la clientela una clave identificativa de cualquier consulta, queja, reclamación o incidencia» [L:2025:10 art. 12] «un justificante de la consulta, queja, reclamación o
    incidencia presentada que permita la constancia del contenido, la fecha y la hora de su recepción por el destinatario» «cuando el cliente así lo solicite expresamente» For complaints every business owes both without a request:
    [RDLEG:2007:1 art. 21] «mediante la entrega de una clave identificativa y un justificante por escrito, en papel o en cualquier otro soporte duradero»
    Reading adopted: the request of art. 12 matters only for queries and incidents, because the act gives way to the code on complaints. Outside the act nothing is asked for a query. -/
def acknowledgementOk (coveredByAct complaint keyGiven receiptGiven askedForReceipt : Bool) : Bool :=
  if complaint then keyGiven && receiptGiven else !coveredByAct || (keyGiven && (receiptGiven || !askedForReceipt))

/-- [L:2025:10 art. 18] «En ningún caso podrán realizarse encuestas de satisfacción del servicio con anterioridad a la resolución de la consulta, queja, reclamación o incidencia.» -/
def surveyAllowed (resolved : Bool) : Bool := resolved

end SpanishLaw.Business.CustomerService
