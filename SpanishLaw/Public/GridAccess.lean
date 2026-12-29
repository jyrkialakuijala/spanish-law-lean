import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Access and connection to the electricity grid

Permits of access and connection for generators, storage and consumers: Real Decreto 1183/2020, article 33 of the act on the electricity sector (Ley 24/2013), the milestones of Real Decreto-ley 23/2020 and the new regime for demand of Real Decreto-ley 7/2026 (in force since 22 March 2026, changed by Real Decreto-ley 18/2026). Self-consumption itself is in `Public/Energy.lean`. Power is in kilowatts, tension in volts.
What the circulars of the *Comisión Nacional de los Mercados y la Competencia* say (contents, criteria of capacity) is not modelled: capacity and grounds of refusal are inputs.

COVERS RD:2020:1183 3-10, 12-17, 21, 23, 25-27, 29, da-2
COVERS L:2013:24 33
COVERS RDL:2020:23 1
COVERS RDL:2023:8 28, dt-4
COVERS RDL:2026:7 11-13, 25, dt-1, dt-4
LEFT OUT RD:2020:1183 13-bis: without effect since July 2025
LEFT OUT RD:2020:1183 1, 2, 11, 18-20, 20-bis, 20-ter, 20-quater, 20-quinquies, 22, 24, 28, 30: report of the grid above, tenders for capacity, contracts
LEFT OUT RD:2020:1183 da-1, da-3, da-4, da-5, da-6, da-7, da-8, da-9, dt-1, dt-2, dt-3, dt-4, dt-5, dt-6, dt-7, dt-8: special and passing cases
LEFT OUT RD:2020:1183 3, 5, 6: storage of the system operator, electronic forms, technical criteria of storage
LEFT OUT RD:2020:1183 12: technical and money content of the offer
LEFT OUT RD:2020:1183 15, 16: information between operators
LEFT OUT RD:2020:1183 27: metering, premium schemes
LEFT OUT L:2013:24 33: restrictions of a permit already given
LEFT OUT RDL:2020:23 1: permits of before June 2020 given up, six months to ask for the connection permit
LEFT OUT RDL:2026:7 11, 13: accounts of the system, new plans and demand tenders
LEFT OUT RDL:2026:7 25: lists sent by the regions
LEFT OUT RDL:2026:7 dt-2, dt-3, dt-5, dt-6: town planning, giving up of permits in 2026, return of old guarantees
-/

namespace SpanishLaw.Public.GridAccess

open SpanishLaw.Core

/-! ## Who needs the permits -/

inductive Plant where
  /-- Self-consumption that never feeds the grid. -/
  | selfWithoutSurplus
  /-- Self-consumption with surplus. -/
  | selfWithSurplus (onServicedUrbanLand : Bool)
  | generator
  /-- Storage that can feed the grid counts as generation. -/
  | storage
  deriving DecidableEq, Repr

/-- [RD:2020:1183 art. 4] «deberán obtener previamente permisos de acceso y de conexión a la red» «se entenderá sin perjuicio de las exenciones que puedan ser aplicables»
    [RD:2020:1183 art. 17] «Las instalaciones de generación de los consumidores acogidos a la modalidad de autoconsumo sin excedentes.» «las instalaciones de producción de potencia igual o inferior a 15 kW, que se ubiquen en suelo urbanizado que cuente con las dotaciones y servicios requeridos por la legislación urbanística»
    [RD:2020:1183 art. 6] «se considerarán como solicitudes para el acceso de instalaciones de generación de electricidad»
    [RD:2020:1183 art. 3] «los promotores y titulares de instalaciones de generación de electricidad» -/
def Plant.needsPermits (p : Plant) (kw : Nat) : Bool :=
  match p with
  | .selfWithoutSurplus => false
  | .selfWithSurplus urban => !(urban && decide (kw ≤ 15))
  | .generator | .storage => true

/-- Guarantee before the application: 40 euros for each kilowatt installed. Free: who needs no permit, and self-consumption with surplus up to 100 kW, unless it belongs to a group above 1 MW.
    [RD:2020:1183 art. 23] «una garantía económica por una cuantía equivalente a 40 €/kW instalado» «Las asociadas a una modalidad de autoconsumo con excedentes de potencia instalada no superior a 100 kW, salvo que formen parte de una agrupación cuya potencia sea superior a 1 MW» «Con excepción de los casos en los que» small plants name no node
    [RD:2020:1183 art. 27] «tendrán una reducción del 50%» for a module added to a plant that has its permit. -/
def guarantee (p : Plant) (kw : Nat) (inGroupAbove1MW hybridAddition : Bool) : NatCents :=
  let exempt := !p.needsPermits kw || (match p with | .selfWithSurplus _ => decide (kw ≤ 100) && !inGroupAbove1MW | _ => false)
  if exempt then 0 else if hybridAddition then euros (20 * kw) else euros (40 * kw)

theorem guarantee_examples :
    guarantee (.selfWithSurplus true) 100 false false = 0 ∧ guarantee (.selfWithSurplus true) 101 false false = euros 4040 ∧
    guarantee .generator 50000 false false = euros 2000000 ∧ guarantee (.selfWithSurplus true) 90 true false = euros 3600 := by decide

/-- FINDING: the freedom from the guarantee stops all at once: one kilowatt more, from 100 to 101, costs a deposit of 4040 euros, because the 40 euros count from the first kilowatt. -/
theorem guarantee_cliff (u : Bool) : guarantee (.selfWithSurplus u) 100 false false = 0 ∧ guarantee (.selfWithSurplus u) 101 false false = 404000 := by
  cases u <;> decide

/-- The authority must confirm the guarantee within three months; silence is a negative answer, and without confirmation the grid refuses to admit the application. [RD:2020:1183 art. 23] «El plazo para que el órgano competente se pronuncie sobre la adecuada constitución de la garantía será de tres meses» «el pronunciamiento de dicho órgano se entenderá realizado en el sentido negativo» -/
def guaranteeConfirmed (answer : Option Bool) : Bool := answer.getD false

/-! ## The application -/

/-- Grounds not to admit; there are no others.
    [RD:2020:1183 art. 8] «sólo podrá ser inadmitida por el gestor de la red por las siguientes causas» «No haber acreditado la presentación» «Que el otorgamiento del acceso en dicho nudo estuviese regulado en un procedimiento específico» «No haber aportado o subsanado la información requerida» «Que se presente en nudos en los que la capacidad de acceso existente otorgable sea nula» «No podrán ser inadmitidas por esta causa las solicitudes que tengan por objeto la hibridación» -/
inductive NonAdmission where | noGuarantee | nodeInSpecialProcedure | informationMissing | noCapacity deriving DecidableEq, Repr

/-- Silence of the grid for twenty working days admits the application, except on the first two grounds. After the applicant has answered a request for papers, a new silence of twenty days admits it, and there the text makes no exception (`afterAnswer`). [RD:2020:1183 art. 10] «El gestor de la red dispondrá de un plazo máximo de veinte días» «se entenderá que la solicitud ha sido admitida a trámite, salvo que la causa de inadmisión sea la referida en los párrafos a) y b) del apartado primero del artículo 8» «El gestor de la red podrá realizar un máximo de dos requerimientos de subsanación a una misma solicitud.» «La no contestación en ese plazo o en los términos o con el alcance recogidos en el requerimiento supondrá la inadmisión de la solicitud.» «Una vez el titular de la instalación haya respondido a los requerimientos de subsanación» «En caso de que esta notificación no tenga lugar en el plazo indicado, se entenderá que la solicitud ha sido admitida a trámite.» -/
def NonAdmission.curedBySilence (g : NonAdmission) (afterAnswer : Bool) : Bool :=
  afterAnswer || (match g with
    | .noGuarantee | .nodeInSpecialProcedure => false
    | .informationMissing | .noCapacity => true)

/-- The missing guarantee is not healed by the first silence, by the letter of the text it is by the second. -/
theorem second_silence_heals_all : NonAdmission.noGuarantee.curedBySilence false = false ∧ NonAdmission.noGuarantee.curedBySilence true = true := by decide

/-- Guarantee that comes back when the application is not admitted: all, but 80 % if the node had no capacity according to the web page of the grid, unless capacity was shown at eight in the morning of the day of the deposit.
    [RD:2020:1183 art. 8] «procederá únicamente la devolución del 80% del total de la garantía presentada, resultando, por tanto, la incautación de la parte restante» «a las 8 de la mañana constase la existencia de capacidad otorgable en dicho nudo no reservada a los concursos previstos en el artículo 18»
    [RD:2020:1183 art. 9] «por causas no imputables directa ni indirectamente al solicitante conllevará la recuperación de las garantías económicas aportadas en el plazo máximo de tres meses» -/
def guaranteeReturned (ground : NonAdmission) (deposit : NatCents) (capacityShownThatMorning : Bool) : NatCents :=
  if ground = .noCapacity && !capacityShownThatMorning then deposit * 80 / 100 else deposit

theorem blind_application_costs_a_fifth : guaranteeReturned .noCapacity (euros 2000000) false = euros 1600000 := by decide

/-- An application as it stands in the queue: moment of admission (minutes), and moment when the deposit slip was sent to the authority, for ties between generators. -/
structure Queued where
  admitted : Nat
  depositSent : Nat
  deriving DecidableEq, Repr

/-- First in time. If papers were missing, the date is that of the complete application.
    [RD:2020:1183 art. 7] «será la prelación temporal, salvo en los casos previstos en el artículo 18 y en el artículo 27» «será la fecha y hora en la que se haya presentado correctamente toda la documentación e información requerida» «la prelación temporal se establecerá con base en la antigüedad de haber remitido a la administración competente para autorizar la instalación copia del resguardo acreditativo» -/
def Queued.before (a b : Queued) : Bool := decide (a.admitted < b.admitted) || (a.admitted = b.admitted && decide (a.depositSent < b.depositSent))

theorem queue_asymmetric (a b : Queued) (h : a.before b = true) : b.before a = false := by
  simp [Queued.before] at *; omega

/-- An incomplete early application loses its place to a complete later one. -/
theorem incomplete_loses_place (sent completed other d e : Nat) (_ : sent < other) (h : other < completed) : (Queued.mk other d).before (Queued.mk completed e) = true := by
  simp [Queued.before, h]

/-- Working days to answer with the offer, by the tension of the point of connection; halved under the short procedure.
    [RD:2020:1183 art. 13] «Cuando se solicite un suministro de hasta 15 kW en el que no sea preciso realizar instalaciones de nueva extensión de red: cinco días.» «En el resto de casos: quince días.» «a una tensión igual o superior a 1 kV e inferior a 36 kV: treinta días» «a una tensión igual o superior a 36 kV: cuarenta días» «con la red de transporte: sesenta días» «los plazos máximos establecidos en este artículo se incrementarán en el plazo establecido para la remisión del informe de aceptabilidad»
    [RD:2020:1183 art. 12] «el gestor de la red notificará al solicitante su propuesta» «Excepto en los plazos, que se regirán por el artículo 13» «Salvo petición expresa del solicitante» -/
def offerDays (transportGrid : Bool) (volts : Nat) (smallSupplyWithoutNewLines : Bool) : Nat :=
  if transportGrid then 60 else if 36000 ≤ volts then 40 else if 1000 ≤ volts then 30 else if smallSupplyWithoutNewLines then 5 else 15

/-- Short procedure: producers up to 15 kW, consumers at low tension up to 15 kW (after enlargement, if there is one), who are not free of the permits altogether. Its terms hold also for modules added to a plant that has its permit (article 27). Reading adopted: low tension reaches up to and including 1000 volts; the decree does not define it. [RD:2020:1183 art. 16] «Los productores de energía eléctrica con una potencia instalada no superior a 15 kW» «los plazos se reducirán a la mitad» «sin que sea necesario, por tanto, que el interesado lo incluya en su solicitud» -/
def shortProcedure (kw volts : Nat) (producer : Bool) : Bool := decide (kw ≤ 15) && (producer || decide (volts ≤ 1000))

/-- FINDING: half of five or fifteen days is no whole number of days, and the decree does not say how to round. No rounded term is therefore computed here. -/
theorem half_terms_not_whole : 2 * (offerDays false 400 true / 2) ≠ offerDays false 400 true ∧ 2 * (offerDays false 400 false / 2) ≠ offerDays false 400 false := by decide

/-- The applicant has thirty working days to accept; fifteen under the short procedure, which halves all terms; silence is a refusal of the offer, and the guarantee is returned. He may ask once for a revision within the same time; at 36 kV or less he must also sign the agreement to pay. After the acceptance the permits come within twenty days.
    [RD:2020:1183 art. 14] «en el plazo máximo de treinta días» «se considerará como una no aceptación del punto propuesto o de la solución propuesta» «procediéndose a la devolución de la garantía económica depositada» «la propuesta no se considerará aceptada hasta que el solicitante firme previamente un acuerdo de pago»
    [RD:2020:1183 art. 15] «en un plazo máximo de veinte días desde que le sea notificada al gestor de la red la aceptación» -/
def accepted (answered : Option Bool) (volts : Nat) (paymentAgreementSigned : Bool) : Bool := answered.getD false && (decide (36000 < volts) || paymentAgreementSigned)
def acceptBy (p : Place) (offered : Date) (short : Bool) : Date := adminDaysExpiry p offered (if short then 15 else 30)

/-- Terms in days are working days; months and years end on the same day of the month, moved to the next working day. The calendar is that of the seat of whoever must keep the term. [RD:2020:1183 art. da-2] «se entiende que éstos son hábiles, excluyéndose del cómputo los sábados, los domingos y los declarados festivos» «habrá de tenerse en cuenta el calendario de días hábiles de la comunidad autónoma y municipio donde resida o tenga su sede social el solicitante» «No obstante, en todo aquello que no esté expresamente previsto en este artículo» -/
def calendarOf (applicant grid : Place) (applicantMustAct : Bool) : Place := if applicantMustAct then applicant else grid

/-- Refusal: of access only for lack of capacity; of connection only for the listed technical grounds. A dispute goes to the authority within a month of knowing the fact.
    [L:2013:24 art. 33] «En todo caso, el permiso de acceso solo podrá ser denegado por la falta de capacidad de acceso.» «el permiso de conexión solo podrá ser denegado por imposibilidad técnica, por cuestiones de seguridad de las personas, por no existir la instalación de red donde se solicita el punto de conexión» «en el plazo máximo de un mes contado desde el conocimiento por parte del solicitante del hecho que motiva su solicitud de resolución de conflicto» -/
inductive RefusalGround where | noCapacity | technicallyImpossible | personalSafety | noSuchGrid | noRoom | commercialReason deriving DecidableEq, Repr
def RefusalGround.refusesAccess : RefusalGround → Bool | .noCapacity => true | _ => false
def RefusalGround.refusesConnection : RefusalGround → Bool | .technicallyImpossible | .personalSafety | .noSuchGrid | .noRoom => true | _ => false
def disputeBy (p : Place) (known : Date) : Date := adminExpiry p known (.months 1)

theorem no_commercial_refusal : RefusalGround.commercialReason.refusesAccess = false ∧ RefusalGround.commercialReason.refusesConnection = false := by decide

/-- Who decides the dispute: on access always the national commission; on connection the region, if the plant is authorised there, after a report of the commission. [RD:2020:1183 art. 29] «resolverá, a petición de cualquiera de las partes afectadas, los posibles conflictos que pudieran plantearse en relación con el permiso de acceso» «se resolverán por el órgano competente de la comunidad autónoma correspondiente, previo informe de la Comisión Nacional de los Mercados y la Competencia» -/
inductive DisputeBody where | nationalCommission | region deriving DecidableEq, Repr
def disputeBody (onAccess authorisedByRegion : Bool) : DisputeBody := if onAccess || !authorisedByRegion then .nationalCommission else .region

/-! ## Lapse of the permits of a generator -/

/-- Milestones, in months from the permit (for permits given before 25 June 2020 from that day).
    [RDL:2020:23 art. 1] «Solicitud presentada y admitida de la autorización administrativa previa: 6 meses.» «Obtención de la declaración de impacto ambiental favorable: 31 meses.» «Obtención de la autorización administrativa previa: 34 meses.» «Obtención de la autorización administrativa de construcción: 37 meses.» «Obtención de la autorización administrativa de explotación definitiva: 5 años.» «Todos los plazos señalados en los apartados a) y b) serán computados desde el 25 de junio de 2020.» «deberán cumplir los hitos administrativos previstos en el apartado b), computándose los plazos desde la fecha de obtención de los permisos de acceso» «Solicitud presentada y admitida de la autorización administrativa previa: 3 meses.» «Obtención de la declaración de impacto ambiental favorable: 27 meses.» «Obtención de la autorización administrativa previa: 30 meses.» «Obtención de la autorización administrativa de construcción: 33 meses.» -/
inductive Milestone where | priorAuthorisationAsked | impactStatement | priorAuthorisation | building | operation deriving DecidableEq, Repr

inductive PermitGeneration where
  /-- 28 December 2013 to 31 December 2017. -/
  | early
  /-- 1 January 2018 to 28 December 2023: 49 months for the authorisation to build. -/
  | middle
  /-- From 29 December 2023. -/
  | late
  deriving DecidableEq, Repr

/-- Which of the three regimes by the day of the permit; `none` before 28 December 2013. [RDL:2020:23 art. 1] «entre el 28 de diciembre de 2013 y el 31 de diciembre de 2017, ambos inclusive»
    [RDL:2023:8 art. 28] «con posterioridad al 31 de diciembre de 2017 y con anterioridad a la entrada en vigor del presente real decreto-ley» -/
def generationOf (permit : Date) : Option PermitGeneration :=
  if permit < ⟨2013, 12, 28⟩ then none else if permit ≤ ⟨2017, 12, 31⟩ then some .early else if permit < ⟨2023, 12, 29⟩ then some .middle else some .late

/-- [RDL:2023:8 art. 28] «fijando el plazo máximo para la obtención de la autorización administrativa de construcción en 49 meses» -/
def Milestone.months : Milestone → PermitGeneration → Nat
  | .priorAuthorisationAsked, .early => 3
  | .impactStatement, .early => 27
  | .priorAuthorisation, .early => 30
  | .building, .early => 33
  | .priorAuthorisationAsked, _ => 6
  | .impactStatement, _ => 31
  | .priorAuthorisation, _ => 34
  | .building, .middle => 49
  | .building, .late => 37
  | .operation, _ => 60

/-- Day by which the milestone must be reached, without extension and without the pause that a court or appeal body brings by suspending the authorisations.
    [RDL:2020:23 art. 1] «el cómputo de los plazos establecidos en este artículo quedará suspendido desde la adopción de la suspensión hasta su levantamiento» After the suspension is lifted the promoter has three months to say so, or the permits lapse: «La no comunicación en dicho plazo supondrá la caducidad automática de los permisos de acceso y conexión.» -/
def Milestone.due (m : Milestone) (permit : Date) : Option Date :=
  (generationOf permit).map fun g => civilExpiry (if permit < ⟨2020, 6, 25⟩ then ⟨2020, 6, 25⟩ else permit) (.months (m.months g))

theorem milestones_of_new_permit :
    Milestone.building.due ⟨2024, 1, 15⟩ = some ⟨2027, 2, 15⟩ ∧ Milestone.building.due ⟨2023, 1, 15⟩ = some ⟨2027, 2, 15⟩ ∧ Milestone.operation.due ⟨2019, 3, 1⟩ = some ⟨2025, 6, 25⟩ := by decide

/-- FINDING: the longer time to build goes only with permits of before 29 December 2023. A permit of that day must reach the authorisation to build a year before one granted the day before. -/
theorem one_day_costs_a_year : Milestone.building.due ⟨2023, 12, 28⟩ = some ⟨2028, 1, 28⟩ ∧ Milestone.building.due ⟨2023, 12, 29⟩ = some ⟨2027, 1, 29⟩ := by decide

/-- Extension of 2023: whoever held a permit of the middle group could ask, within three months of 29 December 2023 or of a later authorisation to build, for more time to reach the operation, up to eight years in all. Where the grid itself has no final authorisation for its position, a provisional one for tests counts as the milestone.
    [RDL:2023:8 art. 28] «sin que en ningún caso el plazo total para disponer de la autorización administrativa de explotación supere los 8 años» «se considerará cumplido el hito por parte de los promotores de dichas instalaciones de generación con la acreditación ante el gestor de la red a la que se conecta, en tiempo y forma, de haber obtenido autorización de explotación provisional para pruebas» -/
def eightYearLimit (permit : Date) : Option Date :=
  if generationOf permit = some .middle then some (civilExpiry (if permit < ⟨2020, 6, 25⟩ then ⟨2020, 6, 25⟩ else permit) (.years 8)) else none

/-- For the youngest permits the limit of 2023 lies after the end of 2030 set by the extension of 2026, for the oldest before it. -/
theorem two_extensions : eightYearLimit ⟨2019, 3, 1⟩ = some ⟨2028, 6, 25⟩ ∧ eightYearLimit ⟨2023, 12, 1⟩ = some ⟨2031, 12, 1⟩ ∧ eightYearLimit ⟨2024, 1, 15⟩ = none := by decide

/-- Missing one milestone: the permits lapse by themselves and the guarantee is forfeited, unless the cause is a favourable impact statement that failed without fault of the promoter.
    [RDL:2020:23 art. 1] «supondrá la caducidad automática de los permisos de acceso y, en su caso, de acceso y conexión concedidos y la ejecución inmediata» «No obstante, si por causas no imputables al promotor, no se produjese una declaración de impacto ambiental favorable, no se procederá a la ejecución de dichas garantías.»
    [RD:2020:1183 art. 23] «supondrán la ejecución inmediata» «No obstante, el órgano competente para la autorización de la instalación podrá exceptuar la ejecución de la garantía depositada si la caducidad de los permisos de acceso y de conexión viene motivada porque un informe o resolución de una administración pública impidiese dicha construcción» -/
inductive GuaranteeFate where
  | forfeited | returned
  /-- The authority may spare it, if the promoter asks for it. -/
  | discretionary
  deriving DecidableEq, Repr
def fateAfterLapse (noImpactStatementWithoutFault barredByPublicBody : Bool) : GuaranteeFate :=
  if noImpactStatementWithoutFault then .returned else if barredByPublicBody then .discretionary else .forfeited

/-- Last extension of the operating milestone, on request within three months of March 2026 or of the authorisation to build if later; decided in four months, silence refuses; only for permits of after 27 December 2013 and before 22 March 2026.
    [RDL:2026:7 art. 25] «una vez que dispongan de la pertinente autorización administrativa de construcción, podrán solicitar la extensión del plazo» «sin que en ningún caso la fecha máxima para disponer de la autorización administrativa de explotación definitiva supere la fecha de 31 de diciembre de 2030» «La solicitud deberá realizarse en un plazo no superior a tres meses» «La no resolución tendrá efectos desestimatorios» -/
def mayAskExtension (permit : Date) (buildingAuthorised : Option Date) (asked : Date) (p : Place) : Bool :=
  decide (⟨2013, 12, 27⟩ < permit) && decide (permit < ⟨2026, 3, 22⟩) &&
  buildingAuthorised.any fun b => decide (b ≤ asked) && decide (⟨2026, 3, 22⟩ ≤ asked) && decide (asked ≤ adminExpiry p (if b ≤ ⟨2026, 3, 22⟩ then ⟨2026, 3, 22⟩ else b) (.months 3))
/-- Latest day of operation that an extension may fix, by each of the two sentences of the article. [RDL:2026:7 art. 25] «la cual deberá otorgarse en todo caso antes del 31 de diciembre de 2030» -/
def withinFirstSentence (d : Date) : Bool := decide (d ≤ ⟨2030, 12, 31⟩)
def withinLastSentence (d : Date) : Bool := decide (d < ⟨2030, 12, 31⟩)

/-- FINDING: the same article lets the operating authorisation come up to and including 31 December 2030 in its first paragraph, and "before" that day in the paragraph on the decision. -/
theorem last_day_of_2030 : withinFirstSentence ⟨2030, 12, 31⟩ = true ∧ withinLastSentence ⟨2030, 12, 31⟩ = false := by decide

/-- Built plants lose their permits when they stop feeding the grid for more than three years through their own cause, other than a temporary closure. Pumped storage may ask for up to twelve years to begin, offshore wind for nine.
    [RD:2020:1183 art. 26] «Si transcurridos cinco años desde su obtención» «hasta los doce o nueve años, respectivamente» «por causas imputables al titular de la instalación distintas del cierre temporal, cese el vertido de energía a la red por un periodo superior a tres años» «salvo que este se haya obtenido con anterioridad a la entrada en vigor del Real Decreto-ley 23/2020» -/
def lapsesIdle (lastFed today : Date) (ownCause temporaryClosure : Bool) : Bool := ownCause && !temporaryClosure && decide (civilExpiry lastFed (.years 3) < today)

/-- New renewable modules or storage may join a plant with its permit without queueing, if the first technique keeps at least 40 % of the access capacity. [RD:2020:1183 art. 27] «no aplicará a la misma el criterio de prelación temporal» «En ningún caso, la potencia instalada de la tecnología que tiene otorgados los permisos de acceso y de conexión podrá ser inferior al 40% de la capacidad de acceso otorgada» «No obstante, en caso que se produjese el incumplimiento de los hitos» the permits return to what they were -/
def mayHybridise (firstTechniqueKw accessKw : Nat) (renewableOrStorage permitInForce : Bool) : Bool := renewableOrStorage && permitInForce && decide (40 * accessKw ≤ 100 * firstTechniqueKw)

/-! ## Demand -/

/-- What a consumer with a permit must have done, in months from the permit.
    [RD:2020:1183 art. 26] «En el plazo de doce meses desde la concesión del permiso de acceso, cuando el promotor no haya aportado el pago del 10 % del valor de la inversión» «En el plazo de 3 años desde la concesión del permiso de acceso, cuando el promotor no haya firmado con el titular de la red el contrato de Encargo de Proyecto» «En el plazo de 4 años desde la concesión del permiso de acceso, cuando el promotor no haya firmado el contrato técnico de acceso» «no hubieran formalizado en el plazo de cinco años un contrato de acceso por una potencia contratada en alguno de los periodos de al menos un 50 % de la capacidad de acceso concedida»
    [RD:2020:1183 art. 25] «en un plazo no superior a doce meses desde la obtención de los permisos» «a excepción de los costes no recuperables incurridos hasta ese momento por el titular de la red» -/
inductive DemandStep where | tenPercentPaid | projectContract | technicalContract | supplyContract deriving DecidableEq, Repr
def DemandStep.months : DemandStep → Nat
  | .tenPercentPaid => 12
  | .projectContract => 36
  | .technicalContract => 48
  | .supplyContract => 60

/-- Not every step binds every consumer: the payment and the project contract only above 36 kV, where the applicant must pay for works that the owner of the grid carries out; the technical contract from 36 kV; the supply contract from 1 kV.
    [RD:2020:1183 art. 25] «cuyo punto de conexión sea en tensiones superiores a 36 kV, deberán presentar al titular un pago de un 10% del valor de la inversión»
    [RD:2020:1183 art. 21] «Estarán exentos de formalizar el correspondiente contrato técnico de acceso con la empresa distribuidora, los consumos conectados a tensiones inferiores a 36 kV»
    [RD:2020:1183 art. 26] «cuyo punto de conexión esté en una tensión igual o superior a 1 kV» -/
def DemandStep.binds (s : DemandStep) (volts : Nat) (paysForWorksOfGrid : Bool) : Bool :=
  match s with
  | .tenPercentPaid | .projectContract => decide (36000 < volts) && paysForWorksOfGrid
  | .technicalContract => decide (36000 ≤ volts)
  | .supplyContract => decide (1000 ≤ volts)

theorem small_consumer_needs_only_supply_contract :
    DemandStep.tenPercentPaid.binds 20000 true = false ∧ DemandStep.technicalContract.binds 20000 true = false ∧ DemandStep.supplyContract.binds 20000 true = true := by decide

/-- Day of lapse, for a step that binds. For permits of before 22 March 2026 without supply contract the three first steps run anew; for permits of before 28 December 2023 the five years of the supply contract run from that day, on which the provision entered into force.
    [RDL:2023:8 art. dt-4] «con la particularidad de que el plazo de 5 años señalado se computará desde el día de entrada en vigor del presente real decreto-ley»
    [RDL:2026:7 art. dt-4] «En el plazo de doce meses, desde el 7 de noviembre de 2025 o desde la concesión del permiso de acceso, lo que haya sucedido más tarde» «En el plazo de 3 años desde la entrada en vigor de este real decreto-ley» «En el plazo de 4 años desde la entrada en vigor de este real decreto-ley» -/
def DemandStep.due (s : DemandStep) (permit : Date) : Date :=
  let start : Date :=
    if permit < ⟨2026, 3, 22⟩ then
      match s with
      | .tenPercentPaid => if permit ≤ ⟨2025, 11, 7⟩ then ⟨2025, 11, 7⟩ else permit
      | .projectContract | .technicalContract => ⟨2026, 3, 22⟩
      | .supplyContract => if permit < ⟨2023, 12, 28⟩ then ⟨2023, 12, 28⟩ else permit
    else permit
  civilExpiry start (.months s.months)

theorem old_demand_permits : DemandStep.tenPercentPaid.due ⟨2023, 5, 1⟩ = ⟨2026, 11, 7⟩ ∧ DemandStep.projectContract.due ⟨2023, 5, 1⟩ = ⟨2029, 3, 22⟩ ∧ DemandStep.supplyContract.due ⟨2023, 5, 1⟩ = ⟨2028, 12, 28⟩ := by decide

/-- FINDING: for old permits the last step falls due before the steps that lead to it. The term of five years for the supply contract still runs from the permit, or from December 2023, while the terms for the two contracts that must come first run from March 2026: for a permit of May 2023 the supply contract is due in December 2028, the project contract in March 2029 and the technical contract in March 2030. -/
theorem steps_out_of_order : DemandStep.supplyContract.due ⟨2023, 5, 1⟩ < DemandStep.projectContract.due ⟨2023, 5, 1⟩ := by decide

/-- Capacity kept once a supply contract for `contracted` was made in time: under half, none; above, only what was contracted.
    [RD:2020:1183 art. 26] «se producirá la caducidad automática del permiso de acceso por la parte de la capacidad otorgada para la que no se haya formalizado un contrato de acceso» «Sin perjuicio de lo anterior» «Este contrato deberá mantenerse por al menos un plazo de tres años»
    [L:2013:24 art. 33] «solo se producirá respecto de la parte de la capacidad otorgada para la que no se haya formalizado un contrato de acceso o por aquella por la que no se haya mantenido la duración mínima requerida» -/
def capacityKeptDecree (granted contracted : Nat) : Nat := if 2 * contracted < granted then 0 else min contracted granted
/-- By the act the lapse touches only the part not contracted. -/
def capacityKeptAct (granted contracted : Nat) : Nat := min contracted granted

/-- FINDING: the decree makes the whole permit lapse if less than half of the capacity was contracted; the act says that such a lapse touches only the part without contract. With 10000 kW granted and 4999 contracted the decree leaves nothing, the act 4999. (The act also lets the government fix the least power to be contracted; the two sentences are not reconciled.) -/
theorem act_and_decree_on_half : capacityKeptDecree 10000 4999 = 0 ∧ capacityKeptAct 10000 4999 = 4999 ∧ capacityKeptDecree 10000 5000 = 5000 := by decide

theorem decree_never_kinder (g c : Nat) : capacityKeptDecree g c ≤ capacityKeptAct g c := by
  unfold capacityKeptDecree capacityKeptAct; split <;> omega

/-- When a demand plant is no longer the same, so that its permit lapses: centre moved over 10 km, activity code changed in its division or group, or capacity cut by more than half.
    [RD:2020:1183 art. 26] «Si su centro geométrico se desplaza una distancia superior a 10 km.» «Si se produce un cambio del código CNAE asociado a la instalación, siempre que dicho cambio afecte a la División o Grupo» «una reducción superior al 50 % de la capacidad de acceso originalmente solicitada y concedida»
    [RDL:2026:7 art. 12] «obligando a mantener la misma actividad durante un periodo de tres años, produciéndose la caducidad automática del permiso de acceso y conexión en caso contrario» «dispondrán de un plazo de seis meses a contar desde la entrada en vigor de este real decreto-ley para actualizar dichos permisos» «La no actualización de los permisos supondrá la caducidad automática de los mismos.» -/
def samePlant (movedMetres : Nat) (activityGroupChanged : Bool) (oldKw newKw : Nat) : Bool := decide (movedMetres ≤ 10000) && !activityGroupChanged && decide (oldKw ≤ 2 * newKw)

/-- Last day to have the activity code written into a demand permit given before 22 March 2026 (from 1 kV); without it the permit has lapsed. -/
def activityCodeBy : Date := civilExpiry ⟨2026, 3, 22⟩ (.months 6)
theorem activity_code_day : activityCodeBy = ⟨2026, 9, 22⟩ := by decide

/-- After the end of a supply contract the permit lives on five years at high tension, three at low. [RD:2020:1183 art. 26] «mantendrán su vigencia durante un periodo de cinco años desde la rescisión del contrato en instalaciones cuyo punto de conexión sea en alta tensión y tres años para instalaciones conectadas en baja tensión» -/
def permitAfterContract (ended : Date) (highTension : Bool) : Date := civilExpiry ended (.years (if highTension then 5 else 3))

/-! ### The charge for reserved capacity -/

inductive Tariff where | t61 | t62 | t63 | t64 deriving DecidableEq, Repr

/-- Factor *k* in hundredths, until a resolution fixes others: nothing for the first three months, then a base that grows every half year from the permit (for older permits from 22 March 2026). `oldStateRoad`: requests for State roads promoted by the transport ministry that had their permit in June 2026 are free six months longer.
    [RDL:2026:7 art. dt-1] «6.1 TD | 0,4» «6.2 TD | 0,6» «6.3 TD | 1,0» «6.4 TD | 1,5» «se incrementarán en 0,2, 0,3, 0,5, y 0,75 para los segmentos tarifarios 6.1TD, 6.2TD, 6.3TD y 6.4TD, respetivamente» «durante el periodo de tres meses a contar desde la obtención de los permisos de acceso y conexión, aplicará un periodo de exención del pago de la prestación» «contarán con una ampliación adicional del periodo de exención del pago de la prestación de seis meses»
    [RDL:2026:7 art. 11] «En todo caso, este factor» «será mayor cuanto mayor sea el nivel de tensión al que se conecte la instalación de consumo y cuanto más tiempo haya transcurrido» -/
def Tariff.k (t : Tariff) (oldStateRoad : Bool) (months : Nat) : Nat :=
  if months < (if oldStateRoad then 9 else 3) then 0 else
  match t with
  | .t61 => 40 + 20 * (months / 6)
  | .t62 => 60 + 30 * (months / 6)
  | .t63 => 100 + 50 * (months / 6)
  | .t64 => 150 + 75 * (months / 6)

theorem k_grows (t : Tariff) (r : Bool) (a b : Nat) (h : a ≤ b) : t.k r a ≤ t.k r b := by
  have hd : a / 6 ≤ b / 6 := Nat.div_le_div_right h
  unfold Tariff.k; cases t <;> cases r <;> simp <;> split <;> split <;> omega

/-- Charge of a year at constant *k*: price of a kilowatt in the top period for a year (cents) by *k* by capacity. Owed from 1 kV, from the permit until the supply contract; not for town development or industrial estates whose lines go to the grid.
    [RDL:2026:7 art. 11] «cuyo punto de conexión sea de tensión igual o superior a 1 kV» «multiplicando el valor fijado en el apartado anterior por la capacidad otorgada en el permiso de acceso y conexión de demanda» «Como excepción a lo previsto en este artículo, no tendrán que asumir el pago» -/
def yearlyCharge (centsPerKwYear kHundredths kw volts : Nat) (townDevelopment : Bool) : NatCents :=
  if townDevelopment || volts < 1000 then 0 else centsPerKwYear * kHundredths * kw / 100

/-- What comes back as a discount on the later tolls: all of the first year, 80 % of the later years, in the proportion of the contracted power to the capacity. Nothing if the permits lapse. It is taken off bill by bill, never more than the toll of the bill, and what was paid for capacity given up before the contract does not come back.
    [RDL:2026:7 art. 11] «una minoración equivalente al 100 por cien de todos los pagos realizados durante dicho año» «un valor equivalente al ochenta por ciento de los pagos totales realizados durante dichos años» «deberá ajustarse por la ratio entre la potencia contratada en el periodo horario P1 y la capacidad de acceso reflejada en el permiso de acceso» «supondrá que los sujetos titulares pierdan el derecho a cualquier minoración o devolución de la prestación por reserva de capacidad» -/
def discountOnTolls (firstYear later : NatCents) (contractedKw capacityKw : Nat) (lapsed : Bool) : NatCents :=
  if lapsed || capacityKw = 0 then 0 else (firstYear + later * 80 / 100) * min contractedKw capacityKw / capacityKw

theorem worked_discount : discountOnTolls (euros 10000) (euros 20000) 500 1000 false = euros 13000 ∧ discountOnTolls (euros 10000) (euros 20000) 1000 1000 true = 0 := by decide

/-- Lapse for unpaid charge: unpaid sums, counted from the beginning, above a tenth of what falls due in the quarter. [RDL:2026:7 art. 11] «cuando el incumplimiento del pago sea, en un trimestre natural, superior al 10 por ciento de la cuantía que se deba abonar en dicho trimestre» «se tendrán en cuenta las cuantías acumuladas de impago desde el inicio de las obligaciones de pago» -/
def lapsesForCharge (unpaidSinceBeginning dueThisQuarter : NatCents) : Bool := decide (dueThisQuarter < 10 * unpaidSinceBeginning)

theorem small_debt_kept_open_ends_the_permit : lapsesForCharge (euros 100) (euros 1000) = false ∧ lapsesForCharge (euros 101) (euros 1000) = true := by decide

/-- Demand of high priority goes before the queue: housing and essential services, then strategic industry, then plants in use, with a contract in force and the same group of activity, that grow up to three times; from 1 kV. The order among the three kinds is written for the distribution of new capacity of the transport grid; elsewhere the text only puts all three before the rest. While such a request is open, no new one is admitted.
    [RDL:2026:7 art. 13] «Solicitudes de acceso y conexión de promociones inmobiliarias para uso residencial o servicios esenciales» «el gestor de la red correspondiente deberá suspender cualquier solicitud de acceso y conexión que se estuviese tramitando en el mismo nudo de la red» «Como excepción a lo anterior, la tramitación de las solicitudes de acceso y conexión ya admitidas podrá continuar únicamente cuando se pueda conocer con anterioridad que dichas solicitudes son compatibles» «hasta 3 veces el valor de la potencia media contratada en los últimos 2 años en el periodo horario P6» «sin perjuicio de lo previsto en el Real Decreto 1183/2020» «se priorizarán las solicitudes del apartado 2.a) sobre las instalaciones de los apartados 2.b) y 2.c), y las del apartado 2.b) sobre las del apartado 2.c)» -/
inductive DemandKind where | housingOrEssential | strategicIndustry | growingPlant (meanContractedKw askedKw : Nat) (sameActivityGroup : Bool) | ordinary deriving DecidableEq, Repr
def DemandKind.rank (k : DemandKind) (volts : Nat) : Nat :=
  if volts < 1000 then 3 else match k with
  | .housingOrEssential => 0
  | .strategicIndustry => 1
  | .growingPlant mean asked same => if same && asked ≤ 3 * mean then 2 else 3
  | .ordinary => 3
def suspendsOthers (k : DemandKind) (volts : Nat) (compatible : Bool) : Bool := decide (k.rank volts < 3) && !compatible

/-- First in time is no longer enough: housing asked for today stops an older request of ordinary industry at the same node. -/
theorem housing_overtakes : suspendsOthers .housingOrEssential 20000 false = true ∧ suspendsOthers .ordinary 20000 false = false := by decide

end SpanishLaw.Public.GridAccess
