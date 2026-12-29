import SpanishLaw.Core.Terms

/-!
# Working time in special activities

Longer or shorter hours than those of `WorkingTime`, by Real Decreto 1561/1995: caretakers, guards, farm work, shops and hotels, transport, shifts,
isolated work, split days, field work under strain, mines, cold rooms, night workers. Lengths are in minutes.

COVERS RD:1995:1561 1-10, 10-bis, 19-25, 28, 31-33
LEFT OUT RDLEG:2015:2 34: the general rules, in `WorkingTime`; cited here for the register alone
LEFT OUT RD:1995:1561 10: which waiting times of a driver are presence and which are work, beyond the rule on loading
LEFT OUT RD:1995:1561 23: reduced exposure decided by the labour authority
LEFT OUT RD:1995:1561 11-18-bis: driving times, urban transport, railways, flight staff, work at sea
LEFT OUT RD:1995:1561 5: ordinary distribution of farm hours, left to agreements and local custom
LEFT OUT RD:1995:1561 25: extreme conditions, for the mining authority to decide
-/

namespace SpanishLaw.Labour.SpecialHours

open SpanishLaw.Core

/-- Whether these rules reach the employee. [RD:1995:1561 art. 1] «con exclusión de las de carácter especial contempladas en su artículo 2 en las que
    se estará a lo dispuesto en su normativa específica» «Las disposiciones de los capítulos I, II y IV de este Real Decreto sólo serán de aplicación
    a los trabajadores mayores de dieciocho años de edad.» `shorter`: a rule of chapter III (arts. 23 to 31), which cuts the hours and holds for
    minors too. -/
def applies (specialRelation : Bool) (age : Nat) (shorter : Bool) : Bool := !specialRelation && (shorter || decide (18 ≤ age))

/-! ## Longer hours and shorter rests -/

inductive Activity where
  | caretaker
  /-- With a small area to watch, no constant vigilance and a place to rest. -/
  | guard
  | farm
  /-- By collective agreement or agreement with the representatives. -/
  | shopOrHotel
  /-- By collective agreement or agreement with the representatives. -/
  | seasonalHotel
  | transport
  | shiftsOnChange
  /-- By collective agreement or agreement with the representatives; exceptional needs of the service apart. -/
  | isolated
  /-- By collective agreement or agreement with the representatives, with five hours of rest in a row during the day. -/
  | splitDay
  deriving DecidableEq, Repr

/-- Least rest between two days, in minutes. The difference to twelve hours is made up later.
    [RD:1995:1561 art. 3] «un mínimo de diez horas consecutivas de descanso entre jornadas»
    [RD:1995:1561 art. 4] «las disposiciones especiales en materia de descansos durante la jornada laboral, entre jornadas y semanal previstas en el
    artículo anterior» [RD:1995:1561 art. 5] «un mínimo de diez horas consecutivas de descanso entre jornadas»
    [RD:1995:1561 art. 7] «la reducción a diez horas del descanso entre jornadas»
    [RD:1995:1561 art. 9] «Salvo disposiciones específicas aplicables de conformidad con lo dispuesto en las subsecciones correspondientes de esta
    sección, se deberá respetar en todo caso un descanso mínimo entre jornadas de diez horas» [RD:1995:1561 art. 19] «hasta un mínimo de siete horas,
    compensándose la diferencia hasta las doce horas establecidas con carácter general en los días inmediatamente siguientes»
    [RD:1995:1561 art. 21] «Salvo situaciones excepcionales relacionadas con la necesidad de garantizar el servicio o la producción, se deberá
    respetar en todo caso un descanso entre jornadas de diez horas.» [RD:1995:1561 art. 22] «un descanso mínimo entre jornadas de hasta nueve horas,
    siempre que el trabajador pueda disfrutar durante la jornada, en concepto de descanso alternativo compensatorio, de un período de descanso
    ininterrumpido de duración no inferior a cinco horas» [RD:1995:1561 art. 6] For shops and hotels only «la acumulación del medio día del descanso
    semanal» is eased. -/
def Activity.leastRest : Activity → Nat
  | .shopOrHotel => 720
  | .splitDay => 540
  | .shiftsOnChange => 420
  | _ => 600

/-- Time within which the lost rest and the half day of the week can be made up; `none`: the days next after.
    [RD:1995:1561 art. 3] «por períodos de hasta cuatro semanas» [RD:1995:1561 art. 5] «por períodos de hasta cuatro semanas»
    [RD:1995:1561 art. 6] «por períodos de hasta cuatro semanas» [RD:1995:1561 art. 9] «en períodos de hasta cuatro semanas»
    [RD:1995:1561 art. 21] «por períodos que no excedan de ocho semanas» [RD:1995:1561 art. 7] «en períodos más amplios, que en ningún caso podrán
    exceder de cuatro meses» For shift workers the half day of the week has four weeks as well (art. 19.1); here only the lost night is meant. -/
def Activity.timeToMakeUp : Activity → Option Span
  | .shiftsOnChange => none
  | .splitDay => some (.days 0)  -- made up by the five hours in the same day
  | .isolated => some (.days 56)
  | .seasonalHotel => some (.months 4)
  | _ => some (.days 28)

/-- Rest still owed after one short night; `none`: the night was too short to be allowed (isolated work in exceptional situations apart). -/
def Activity.owed (a : Activity) (rest : Nat) : Option Nat := if a.leastRest ≤ rest then some (720 - rest) else none

/-- No activity allows less than seven hours between two days, and none asks for more than twelve. -/
theorem leastRest_bounds (a : Activity) : 420 ≤ a.leastRest ∧ a.leastRest ≤ 720 := by cases a <;> decide

/-- Money instead of the rest owed. [RD:1995:1561 art. 2] «El disfrute de los descansos compensatorios previstos en este Real Decreto no podrá ser
    sustituido por compensación económica, salvo en caso de finalización de la relación laboral por causas distintas a las derivadas de la duración
    del contrato o en el previsto en el párrafo c) del artículo 18.» «No obstante lo dispuesto en el párrafo anterior, en los convenios colectivos se
    podrá autorizar» that they are added to the holidays. The case of art. 18 is work at sea. -/
def moneyInstead (ended endByLapseOfTerm : Bool) : Bool := ended && !endByLapseOfTerm

/-- Longest effective day and longest addition for a week, if the season makes it necessary or the work is with livestock or guarding the country;
    otherwise the ordinary week and day hold. [RD:1995:1561 art. 5] «cuando las circunstancias estacionales determinen la necesidad de intensificar el
    trabajo o concentrarlo en determinadas fechas o períodos, así como en los trabajos de ganadería y guardería rural» Guards: [RD:1995:1561 art. 4]
    «durante un período de tiempo diario de duración no superior a doce horas» Farm work: [RD:1995:1561 art. 5] «podrá ampliarse la jornada hasta un
    máximo de veinte horas semanales, sin que la jornada diaria pueda exceder de doce horas de trabajo efectivo» The twenty hours come on top of the
    week. They are paid or made good as overtime. The article does not say whether they count towards the eighty hours of a year. -/
def farmWeekOk (seasonalNeedOrLivestock : Bool) (weekMinutes longestDay ordinaryWeek ordinaryDay : Nat) : Bool :=
  if seasonalNeedOrLivestock then decide (weekMinutes ≤ ordinaryWeek + 1200) && decide (longestDay ≤ 720)
  else decide (weekMinutes ≤ ordinaryWeek) && decide (longestDay ≤ ordinaryDay)

/-- Fifty-five hours with days of eleven: allowed in the harvest, not without a need of the season. -/
theorem harvest_only : farmWeekOk true 3300 660 2400 540 = true ∧ farmWeekOk false 3300 660 2400 540 = false := by decide

/-! ## Transport -/

/-- A week of an employee in transport, on the average of a month; on the road an agreement of the sector for all Spain may take two months
    (art. 10.5). -/
structure TransportWeek where
  work : Nat
  /-- At the disposal of the employer without working. -/
  presence : Nat
  deriving DecidableEq, Repr

/-- Whether presence keeps its limit and the day its length. [RD:1995:1561 art. 8] «Los trabajadores no podrán realizar una jornada diaria total
    superior a doce horas, incluidas, en su caso, las horas extraordinarias.» «Los tiempos de presencia no podrán exceder en ningún caso de veinte
    horas semanales de promedio en un período de referencia de un mes» «Las horas de presencia no computarán a efectos de la duración máxima de la
    jornada ordinaria de trabajo, ni para el límite máximo de las horas extraordinarias. Salvo que se acuerde su compensación con períodos
    equivalentes de descanso retribuido, se abonarán con un salario de cuantía no inferior al correspondiente a las horas ordinarias.» Reading
    adopted: the twelve hours hold work and presence together. -/
def TransportWeek.ok (w : TransportWeek) (longestDay : Nat) : Bool := decide (w.presence ≤ 1200) && decide (longestDay ≤ 720)

/-- Work and presence in one wait to load or unload. [RD:1995:1561 art. 10] «Las dos primeras horas de cada período de espera de carga o de descarga.
    La tercera hora y siguientes se considerarán tiempo de trabajo efectivo, salvo que se conozca de antemano su duración previsible en las
    condiciones pactadas en los convenios colectivos de ámbito estatal o, en su defecto, de ámbito inferior.» -/
def loading (waited : Nat) (knownBeforehand : Bool) : TransportWeek :=
  if knownBeforehand then ⟨0, waited⟩ else ⟨waited - 120, min waited 120⟩

/-- Nothing of the wait is lost. -/
theorem loading_total (w : Nat) (k : Bool) : (loading w k).work + (loading w k).presence = w := by
  unfold loading; split <;> simp <;> omega

/-- Mobile staff on the road whose hours are spread unevenly. [RD:1995:1561 art. 10-bis] «la duración del tiempo de trabajo efectivo de los
    trabajadores móviles no podrá superar las cuarenta y ocho horas semanales de promedio en cómputo cuatrimestral ni exceder en ningún caso de las
    sesenta horas semanales» For whoever works at night without being a night worker: «su jornada de trabajo diaria no podrá exceder de diez horas
    por cada período de veinticuatro» Only where an agreement has spread the hours unevenly over the year; an agreement
    of the sector for all Spain may take six months instead of four. -/
def mobileOk (averageWeek longestWeek : Nat) : Bool := decide (averageWeek ≤ 2880) && decide (longestWeek ≤ 3600)

/-- Break of mobile staff after six hours in a row, by the work of the whole day. [RD:1995:1561 art. 10-bis] «Sin perjuicio de lo dispuesto en el
    artículo 11, los trabajadores móviles interrumpirán con un período de descanso la jornada continuada que exceda de seis horas consecutivas. La
    pausa será de duración no inferior a treinta minutos. Cuando el tiempo total de trabajo sea superior a nueve horas diarias, la pausa será, como
    mínimo, de cuarenta y cinco minutos. Las fracciones en que, en su caso, se dividan estos períodos no podrán tener una duración inferior a quince
    minutos, salvo en aquellas rutas de transporte regular de viajeros cuyo recorrido no exceda de cincuenta kilómetros.» -/
def mobileBreak (inARow dayTotal : Nat) : Nat := if 360 < inARow then (if 540 < dayTotal then 45 else 30) else 0

/-- Until when the register of mobile staff is kept. [RD:1995:1561 art. 10-bis] «Este registro se conservará, al menos, durante tres años después de
    que finalice el período considerado.» «Sin perjuicio del respeto a la duración máxima de la jornada ordinaria de trabajo» «Sin perjuicio de lo
    que se establezca en la negociación colectiva» -/
def mobileRegisterUntil (periodEnd : Date) : Date := civilExpiry periodEnd (.years 3)

/-- FINDING: two periods for one register. The Statute has every firm keep the register of hours for four years; the older decree asks three for
    mobile staff on the road. As it says at least, the longer one can be kept, and a firm that destroys the sheets after three years relies on the
    decree against the act. [RDLEG:2015:2 art. 34] «La empresa conservará los registros a que se refiere este precepto durante cuatro años»
    Whether the decree is one of the special rules on registers that art. 34.7 lets the Government make, older than that power as it is, the texts do
    not say. -/
theorem register_periods : mobileRegisterUntil ⟨2026, 12, 31⟩ = ⟨2029, 12, 31⟩ ∧ civilExpiry ⟨2026, 12, 31⟩ (.years 4) = ⟨2030, 12, 31⟩ := by decide

/-! ## Shorter hours -/

/-- Work whose hours are cut, with the limits of a day and of a week. -/
inductive Hard where
  /-- [RD:1995:1561 art. 24] «extraordinario esfuerzo físico o en las que concurran circunstancias de especial penosidad derivadas de condiciones
      anormales de temperatura o humedad» -/
  | fieldStrain
  /-- [RD:1995:1561 art. 24] «teniendo el trabajador los pies en agua o fango y en las de cava abierta» -/
  | fieldWaterOrDigging
  | mine
  /-- [RD:1995:1561 art. 25] «circunstancias de especial penosidad, derivadas de condiciones anormales de temperatura o humedad o como consecuencia
      del esfuerzo suplementario derivado de la posición inhabitual del cuerpo al trabajar» -/
  | mineStrain
  /-- Soaked from the start of the day. -/
  | mineWet
  /-- Soaked after the first two hours. -/
  | mineWetLater
  deriving DecidableEq, Repr

/-- Greatest day. [RD:1995:1561 art. 24] «la jornada ordinaria no podrá exceder de seis horas y veinte minutos diarios y treinta y ocho horas
    semanales de trabajo efectivo» «no podrá exceder de seis horas diarias y treinta y seis semanales de trabajo efectivo» «sin perjuicio de lo
    dispuesto en el apartado 2 del artículo 23» [RD:1995:1561 art. 25] «La jornada de trabajo subterránea se verá reducida a seis horas diarias»
    «ésta será de cinco horas como máximo. Si la situación comenzase con posterioridad a las dos horas del inicio de la jornada, la duración de ésta
    no excederá de seis horas» For mines in general only the week is set. -/
def Hard.day : Hard → Option Nat
  | .fieldStrain => some 380
  | .fieldWaterOrDigging | .mineStrain | .mineWetLater => some 360
  | .mineWet => some 300
  | .mine => none

/-- Greatest week. [RD:1995:1561 art. 25] «En los trabajos de interior en minas, la duración de la jornada será de treinta y cinco horas de trabajo
    efectivo semanal, sin perjuicio de que en la negociación colectiva puedan establecerse módulos para la determinación de la jornada distintos del
    semanal.» -/
def Hard.week : Hard → Nat
  | .fieldStrain => 2280
  | .fieldWaterOrDigging => 2160
  | _ => 2100

/-- In the fields the week is just six full days: the daily limit alone keeps it. -/
theorem six_days_fill_the_week :
    (Hard.fieldStrain.day.map (6 * ·)) = some Hard.fieldStrain.week ∧
    (Hard.fieldWaterOrDigging.day.map (6 * ·)) = some Hard.fieldWaterOrDigging.week := by decide

/-- All these weeks are shorter than forty hours. -/
theorem hard_weeks_shorter (h : Hard) : h.week < 2400 := by cases h <;> decide

/-- When overtime is allowed in a mine. [RD:1995:1561 art. 28] «sólo podrá darse por alguno de los siguientes supuestos: reparación o prevención de
    siniestros u otros daños extraordinarios y urgentes, riesgo grave de pérdida o deterioro importante de materias primas, o por circunstancias de
    carácter estructural derivadas de la naturaleza de la actividad en los términos que en convenio colectivo se definan» -/
def mineOvertime (urgentDamage lossOfRawMaterial structuralByAgreement : Bool) : Bool := urgentDamage || lossOfRawMaterial || structuralByAgreement

/-- A rule on cold rooms: longest stay in a day (`none`: the normal day), rest, and the uninterrupted work after which the rest is due. -/
structure ColdRule where
  stay : Option Nat
  rest : Nat
  every : Nat
  deriving DecidableEq, Repr

/-- The rules that the words reach for a room at `cold` degrees below zero. [RD:1995:1561 art. 31] «La normal, en cámaras de cero hasta cinco grados
    bajo cero, debiendo concederse un descanso de recuperación de diez minutos cada tres horas de trabajo ininterrumpido en el interior de las
    cámaras.» «En las cámaras de más de cinco hasta dieciocho grados bajo cero, la permanencia máxima en el interior de las mismas será de seis
    horas, debiendo concederse un descanso de recuperación de quince minutos por cada hora de trabajo ininterrumpido en el interior de las cámaras.»
    «En las cámaras de dieciocho grados bajo cero o más, con una oscilación de más o menos tres, la permanencia máxima en el interior de las mismas
    será de seis horas, debiendo concederse un descanso de recuperación de quince minutos por cada cuarenta y cinco minutos de trabajo ininterrumpido
    en el interior de las cámaras.» -/
def coldRules (cold : Nat) : List ColdRule :=
  (if cold ≤ 5 then [⟨none, 10, 180⟩] else []) ++ (if 5 < cold ∧ cold ≤ 18 then [⟨some 360, 15, 60⟩] else []) ++
    (if 18 ≤ cold then [⟨some 360, 15, 45⟩] else [])

/-- FINDING: a room at exactly eighteen degrees below zero falls under two letters of the same article, one
    with a rest each hour and one with a rest each forty-five minutes. Every other temperature has one rule. (The three degrees of oscillation that
    the last letter allows widen the overlap; they are left out here.) -/
theorem eighteen_below : (coldRules 18).length = 2 ∧ ∀ c, c ≠ 18 → (coldRules c).length = 1 := by
  refine ⟨by decide, fun c h => ?_⟩
  unfold coldRules
  by_cases a : c ≤ 5
  · simp [a, show ¬ 5 < c by omega, show ¬ 18 ≤ c by omega]
  · by_cases b : c ≤ 18
    · simp [a, b, show 5 < c by omega, show ¬ 18 ≤ c by omega]
    · simp [a, b, show 18 ≤ c by omega]

/-! ## Night workers -/

/-- Grounds on which a night worker may pass the average of eight hours in fifteen days. [RD:1995:1561 art. 32] -/
inductive NightException where
  /-- Longer hours of this decree. -/
  | longerHours
  | urgentDamage
  | reliefDidNotCome
  deriving DecidableEq, Repr

/-- The period over which the average of eight hours a day is still kept. [RD:1995:1561 art. 32] «en un período de referencia de cuatro meses en los
    supuestos previstos en el párrafo a) del apartado anterior, o de cuatro semanas en los restantes supuestos» «hasta un máximo de seis meses» by
    collective agreement for the first. «sin perjuicio del respeto de ésta»: the overtime is still made good. -/
def NightException.period (e : NightException) (agreementMonths : Option Nat) : Span :=
  match e with
  | .longerHours => .months (min 6 (agreementMonths.getD 4))
  | _ => .days 28

/-- Whether a night of more than eight hours is possible where the work has special risks or strain. [RD:1995:1561 art. 33] «será de ocho horas en el
    curso de un periodo de veinticuatro horas durante el cual realicen un trabajo nocturno, salvo que deba ser inferior, según lo previsto en el
    capítulo III» «sólo podrá superarse en los supuestos previstos en el artículo 32.1.b) y c)» There the eight hours are a limit of each day and no
    average. -/
def moreThanEightAtRisk (e : Option NightException) : Bool := e = some .urgentDamage || e = some .reliefDidNotCome

/-- Those who open or close the work of others. [RD:1995:1561 art. 20] «podrá ampliarse por el tiempo estrictamente necesario para ello, en la forma
    y mediante la compensación que se establezca por acuerdo o pacto, y con respeto en todo caso de los períodos de descanso entre jornadas y
    semanal» «no se tendrá en cuenta a efectos de la duración máxima de la jornada ordinaria laboral, ni para el cómputo del número máximo de horas
    extraordinarias» So the time counts neither for the week nor for the eighty hours, but only «siempre que el servicio no pueda realizarse
    turnándose con otros trabajadores dentro de las horas de la jornada ordinaria» and with a pact on what is given for it; otherwise it counts as any
    other work. -/
def openingTimeCounted (othersCouldTakeTurns agreedCompensation : Bool) (minutes : Nat) : Nat :=
  if !othersCouldTakeTurns && agreedCompensation then 0 else minutes

/-- A shift worker who ends at 22 and changes to the shift of 6 has eight hours of rest and is owed four; with a shift that begins at 4 the change is
    not allowed. A driver who waits five hours to load, not told before, has three hours of work and two of presence. -/
theorem special_example :
    Activity.shiftsOnChange.owed 480 = some 240 ∧ Activity.shiftsOnChange.owed 360 = none ∧ Activity.transport.owed 480 = none ∧
    loading 300 false = ⟨180, 120⟩ := by decide

end SpanishLaw.Labour.SpecialHours
