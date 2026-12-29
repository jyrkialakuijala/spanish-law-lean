import SpanishLaw.Core.Time
import SpanishLaw.Core.Money

/-!
# Pensions for permanent incapacity and for survivors

General Act on Social Security (Real Decreto Legislativo 8/2015) and the rates of Decreto 3158/1966. Survivors in the wording of 21 October 2026.

COVERS RDLEG:2015:8 193-198, 200-203, 217, 219-225, 227, 229
LEFT OUT RDLEG:2015:8 193: incapacity without sick leave before it; reductions older than the insurance
LEFT OUT RDLEG:2015:8 194: the wording for the day when the list of illnesses is made; the transitional one applies
LEFT OUT RDLEG:2015:8 195: persons registered without duty to contribute; contributions to several schemes
LEFT OUT RDLEG:2015:8 166: other situations treated like registration, and the liability of the employer who failed to register
LEFT OUT RDLEG:2015:8 196: minimum pension of the budget act, substitution by a lump sum, increase for poor chances of work
LEFT OUT RDLEG:2015:8 197: revaluation of the bases, gaps, and periods under eight years
LEFT OUT RDLEG:2015:8 198: total incapacity and the increase for poor chances of work; work past the age of retirement; review of the degree
LEFT OUT RDLEG:2015:8 199, 201-203: occupational diseases and the list of lump sums for lesser injuries
LEFT OUT RDLEG:2015:8 210: all but the share for the first fifteen years; see `Retirement`
LEFT OUT RDLEG:2015:8 200: error of diagnosis and repayments to insurers
LEFT OUT RDLEG:2015:8 217: persons who disappeared
LEFT OUT RDLEG:2015:8 219: persons registered without duty to contribute
LEFT OUT RDLEG:2015:8 220: annulled marriages
LEFT OUT RDLEG:2015:8 221: means of proof; other causes that end the pension
LEFT OUT RDLEG:2015:8 227: lump sum after a death at work, whose amount a regulation fixes
LEFT OUT RDLEG:2015:8 223: two widow's pensions
LEFT OUT RDLEG:2015:8 224, 225: adoption of orphans of violence, students of 25, orphans with a pension of their own
LEFT OUT RDLEG:2015:8 218, 226, 228: burial money, other relatives, and the base for survivors
LEFT OUT RDLEG:2015:8 229: order among relatives
LEFT OUT D:1966:3158 31: how income is counted for the rate of 70 per cent
LEFT OUT D:1966:3158 12: recovery benefits, which no longer exist, and the options of the worker
LEFT OUT D:1966:3158 36: orphans of both parents
-/

namespace SpanishLaw.Labour.DisabilityAndSurvivorPensions

open SpanishLaw.Core

/-! ## Permanent incapacity (*incapacidad permanente*) -/

/-- Degrees, least first.
    [RDLEG:2015:8 art. dt-26] «Se entenderá por incapacidad permanente parcial para la profesión habitual la que, sin alcanzar el grado de total, ocasione al trabajador una
    disminución no inferior al 33 por ciento en su rendimiento normal para dicha profesión, sin impedirle la realización de las tareas fundamentales de la misma.» «la que
    inhabilite al trabajador para la realización de todas o de las fundamentales tareas de dicha profesión, siempre que pueda dedicarse a otra distinta» «la que inhabilite por
    completo al trabajador para toda profesión u oficio» «necesite la asistencia de otra persona para los actos más esenciales de la vida, tales como vestirse, desplazarse,
    comer o análogos» -/
inductive Degree where
  | partialUsual | totalUsual | absolute | severe
  deriving DecidableEq, Repr

/-- Degree from what the medical finding says. Each input is an assessment. -/
def degree (lossOfOutputPercent : Nat) (mainTasksImpossible everyJobImpossible needsHelpToLive : Bool) : Option Degree :=
  if needsHelpToLive && (mainTasksImpossible || everyJobImpossible || decide (33 ≤ lossOfOutputPercent)) then some .severe
  else if everyJobImpossible then some .absolute
  else if mainTasksImpossible then some .totalUsual
  else if 33 ≤ lossOfOutputPercent then some .partialUsual
  else none

inductive Cause where
  | workAccident | occupationalDisease | commonIllness | otherAccident
  deriving DecidableEq, Repr

/-- Days of contributions for the pension of a registered worker ill from common illness, at an age in days. Days of 365 to the year; a fraction counts up.
    [RDLEG:2015:8 art. 195] «a) Si el sujeto causante tiene menos de treinta y un años de edad, la tercera parte del tiempo transcurrido entre la fecha en que cumplió los
    dieciséis años y la del hecho causante de la pensión. b) Si el causante tiene cumplidos treinta y un años de edad, la cuarta parte del tiempo transcurrido entre la fecha en
    que cumplió los veinte años y la del hecho causante de la pensión, con un mínimo, en todo caso, de cinco años. En este supuesto, al menos la quinta parte del período de
    cotización exigible deberá estar comprendida dentro de los diez años inmediatamente anteriores al hecho causante.» -/
def neededDays (years daysSince16 daysSince20 : Nat) : Nat :=
  if years < 31 then (daysSince16 + 2) / 3 else max (5 * 365) ((daysSince20 + 3) / 4)

/-- The insured person when the incapacity arises. `registered`: or treated as such; for accidents at work and occupational diseases every employee is, by law:
    [RDLEG:2015:8 art. 166] «se considerarán, de pleno derecho, en situación de alta a efectos de accidentes de trabajo, enfermedades profesionales y desempleo, aunque su
    empresario hubiera incumplido sus obligaciones» `contributedInTenYears`: before the event; for the partial degree, before the end of the sick leave. -/
structure Insured where
  registered : Bool
  years : Nat
  daysSince16 : Nat
  daysSince20 : Nat
  contributed : Nat                     -- days, in all
  contributedInTenYears : Nat           -- days within the ten years before
  couldRetire : Bool                    -- has the ordinary age and all requirements of the retirement pension
  deriving DecidableEq, Repr

/-- Right to a benefit in this degree.
    [RDLEG:2015:8 art. 195] «salvo que aquella sea debida a accidente, sea o no laboral, o a enfermedad profesional, en cuyo caso no será exigido ningún período previo de
    cotización. No se reconocerá el derecho a las prestaciones de incapacidad permanente derivada de contingencias comunes cuando el beneficiario, en la fecha del hecho
    causante, tenga la edad prevista en el artículo 205.1.a) y reúna los requisitos para acceder a la pensión de jubilación» «En el caso de incapacidad permanente parcial, el
    período mínimo de cotización exigible será de mil ochocientos días, que han de estar comprendidos en los diez años inmediatamente anteriores» «las pensiones de incapacidad
    permanente en los grados de incapacidad permanente absoluta o gran incapacidad derivadas de contingencias comunes podrán causarse aunque los interesados no se encuentren en
    el momento del hecho causante en alta o situación asimilada a la de alta. En tales supuestos, el período mínimo de cotización exigible será, en todo caso, de quince años,
    distribuidos en la forma prevista en el último inciso del apartado 3.b).» -/
def entitled (c : Cause) (d : Degree) (i : Insured) : Bool :=
  let occupational := decide (c = .workAccident ∨ c = .occupationalDisease)
  if !occupational && i.couldRetire then false
  else if i.registered then
    match c, d with
    | .commonIllness, .partialUsual => decide (1800 ≤ i.contributedInTenYears)
    | .commonIllness, _ =>
      let n := neededDays i.years i.daysSince16 i.daysSince20
      decide (n ≤ i.contributed) && (decide (i.years < 31) || decide (n ≤ 5 * i.contributedInTenYears))
    | _, _ => true
  else
    !occupational && decide (d = .absolute ∨ d = .severe) && decide (15 * 365 ≤ i.contributed) && decide (3 * 365 ≤ i.contributedInTenYears)

/-- An accident at work of a registered worker always gives the right, even past the age of retirement. -/
theorem work_accident_always (d : Degree) (i : Insured) (h : i.registered = true) : entitled .workAccident d i = true := by
  cases d <;> simp [entitled, h]

/-- Who can retire has no pension for a common accident or illness, however grave; the need of another's help, which adds at least 45 per cent, then goes unpaid. -/
theorem retirement_age_closes_common_causes (d : Degree) (i : Insured) (h : i.couldRetire = true) :
    entitled .commonIllness d i = false ∧ entitled .otherAccident d i = false := by
  simp [entitled, h]

/-- Leaving registration costs the total degree altogether. -/
theorem unregistered_total_never (c : Cause) (i : Insured) (h : i.registered = false) : entitled c .totalUsual i = false := by
  cases c <;> cases k : i.couldRetire <;> simp [entitled, h, k]

/-- Pension as a share of the base.
    [D:1966:3158 art. 12] «la cuantía de ésta será equivalente al cincuenta y cinco por ciento de su base de cotización» «tendrá derecho a una pensión vitalicia equivalente al
    ciento por ciento de su salarlo real»
    [RDLEG:2015:8 art. 196] «La prestación económica correspondiente a la incapacidad permanente parcial, consistirá en una cantidad a tanto alzado.» «consistirá en una pensión
    vitalicia» -/
inductive Benefit where
  | lumpSum (monthsOfBase : Nat)
  | pension (share : BasisPoints)
  | pensionAndHelper (share : BasisPoints)
  deriving DecidableEq, Repr

/-- The lump sum of eighteen months stands in a rule of 1966 on recovery and is adopted here as the figure of the partial degree, because no later text of the base has one.
    [D:1966:3158 art. 12] «una cantidad equivalente a dieciocho mensualidades de su base de cotización, si se tratase de incapacidad permanente parcial para su profesión
    habitual» -/
def benefit : Degree → Benefit
  | .partialUsual => .lumpSum 18
  | .totalUsual => .pension 5500
  | .absolute => .pension 10000
  | .severe => .pensionAndHelper 10000

/-- Supplement for the helper.
    [RDLEG:2015:8 art. 196] «resultado de sumar el 45 por ciento de la base mínima de cotización vigente en el momento del hecho causante y el 30 por ciento de la última base
    de cotización del trabajador correspondiente a la contingencia de la que derive la situación de incapacidad permanente. En ningún caso el complemento señalado podrá tener un
    importe inferior al 45 por ciento de la pensión percibida, sin el complemento, por el trabajador.» -/
def helperSupplement (minimumBase lastBase pension : NatCents) : NatCents :=
  max (applyBpsFloor minimumBase 4500 + applyBpsFloor lastBase 3000) (applyBpsFloor pension 4500)

theorem helper_supplement_floor (a b p : NatCents) : applyBpsFloor p 4500 ≤ helperSupplement a b p := Nat.le_max_right _ _

/-- Base for common illness from the sum of the 96 bases, already revalued, and the share of the retirement scale with the years still missing to the ordinary age.
    [RDLEG:2015:8 art. 197] «Se hallará el cociente que resulte de dividir por 112 las bases de cotización del interesado durante los 96 meses anteriores al mes previo al del
    hecho causante.» «considerándose a tal efecto como cotizados los años que le resten al interesado, en la fecha del hecho causante, para cumplir la edad ordinaria de
    jubilación vigente en cada momento. En el caso de no alcanzarse quince años de cotización, el porcentaje aplicable será del 50 por ciento.» -/
def commonIllnessBase (sumOf96 : NatCents) (retirementShare : Option BasisPoints) : NatCents := applyBpsFloor (sumOf96 / 112) (retirementShare.getD 5000)

/-- Pension of a worker of 67 or more who gets it for a common cause because he lacks what retirement asks: whatever the degree, the share that belongs to the least contributions
    for retirement, fifteen years, that is 50 per cent. `quotient`: the 96 bases divided by 112, without the share for years; for an accident, its own base.
    [RDLEG:2015:8 art. 196] «con sesenta y siete o más años acceda a la pensión de incapacidad permanente derivada de contingencias comunes, por no reunir los requisitos para el
    reconocimiento del derecho a pensión de jubilación» «el porcentaje que corresponda al período mínimo de cotización que esté establecido, en cada momento, para el acceso a la
    pensión de jubilación»
    [RDLEG:2015:8 art. 210] «Por los primeros quince años cotizados, el 50 por ciento.» -/
def pensionFrom67 (quotient : NatCents) : NatCents := applyBpsFloor quotient 5000

/-- Work beside the pension.
    [RDLEG:2015:8 art. 198] «será compatible con el salario que pueda percibir el trabajador en la misma empresa o en otra distinta, siempre y cuando las funciones no coincidan
    con aquellas que dieron lugar a la incapacidad permanente total» «En el supuesto de que el pensionista realice un trabajo o actividad que de lugar a la inclusión en un régimen
    de la seguridad social, la entidad gestora suspenderá el pago de la pensión.» «el complemento de gran incapacidad destinado a que la persona beneficiaria pueda remunerar a la
    persona que le atienda no se suspenderá» -/
inductive WhileWorking where
  | paid | suspended | suspendedButHelperPaid
  deriving DecidableEq, Repr

def whileWorking (d : Degree) (sameFunctions insuredWork : Bool) : WhileWorking :=
  match d with
  | .partialUsual => .paid
  | .totalUsual => if sameFunctions then .suspended else .paid
  | .absolute => if insuredWork then .suspended else .paid
  | .severe => if insuredWork then .suspendedButHelperPaid else .paid

/-- [RDLEG:2015:8 art. 200] «hará constar necesariamente el plazo a partir del cual se podrá instar la revisión por agravación o mejoría» «si el pensionista de incapacidad
    permanente estuviera ejerciendo cualquier trabajo, por cuenta ajena o propia, el Instituto Nacional de la Seguridad Social podrá, de oficio o a instancia del propio
    interesado, promover la revisión, con independencia de que haya o no transcurrido el plazo» «en tanto que el beneficiario no haya cumplido la edad mínima establecida en el
    artículo 205.1.a)» -/
def reviewPossible (reachedOrdinaryAge termPassed worksNow : Bool) : Bool := !reachedOrdinaryAge && (termPassed || worksNow)

/-! ## Survivors -/

/-- The deceased. -/
structure Deceased where
  registered : Bool                     -- or treated as such; by law for accidents at work and occupational diseases
  pensioner : Bool                      -- held a pension of retirement or permanent incapacity
  accidentOrOccupational : Bool
  daysInFiveYears : Nat
  daysInAll : Nat
  deriving DecidableEq, Repr

/-- Contributions asked of the deceased.
    [RDLEG:2015:8 art. 219] «hubiera completado un período de cotización de quinientos días, dentro de los cinco años inmediatamente anteriores a la fecha del hecho causante de la
    pensión» «si la causa de la muerte fuera un accidente, sea o no de trabajo, o una enfermedad profesional, no se exigirá ningún período previo de cotización» «siempre que el
    mismo hubiera completado un período mínimo de cotización de quince años»
    [RDLEG:2015:8 art. 217] «Los titulares de pensiones contributivas de jubilación e incapacidad permanente.» -/
def Deceased.enough (d : Deceased) : Bool :=
  d.pensioner || (d.registered && (d.accidentOrOccupational || decide (500 ≤ d.daysInFiveYears))) || decide (15 * 365 ≤ d.daysInAll)

/-- The bond of the survivor with the deceased. Durations are whole months, so an excess of days over two years is not seen; a child in common of that couple. -/
inductive Bond where
  /-- months of marriage; months of living together before it as an unmarried couple -/
  | spouse (married livedTogetherBefore : Nat) (commonChild : Bool)
  /-- unmarried couple: months together without a break until the death, and months since registration or deed -/
  | couple (together formalFor : Nat) (commonChild free : Bool)
  /-- separated or divorced: creditor of a compensatory pension, or woman victim of violence; no new marriage or couple -/
  | former (compensatory victimOfViolence newBond : Bool)
  /-- unmarried couple that broke up: it had met the conditions of a couple; the compensatory pension was fixed by a court or by a public deed -/
  | formerCouple (hadMetConditions compensatoryByCourtOrDeed victimOfViolence newBond : Bool)
  deriving DecidableEq, Repr

inductive Widow where
  | life | twoYears | no
  deriving DecidableEq, Repr

/-- Pension of the survivor. `illnessBefore`: death from a common illness that came before the marriage.
    [RDLEG:2015:8 art. 219] «En los supuestos excepcionales en que el fallecimiento del causante derivara de enfermedad común, no sobrevenida tras el vínculo conyugal, se
    requerirá, además, que el matrimonio se hubiera celebrado con un año de antelación como mínimo a la fecha del fallecimiento o, alternativamente, la existencia de hijos
    comunes. No se exigirá dicha duración del vínculo matrimonial cuando en la fecha de celebración del mismo se acreditara un período de convivencia con el causante, en los
    términos establecidos en el artículo 221.2, que, sumado al de duración del matrimonio, hubiera superado los dos años.»
    [RDLEG:2015:8 art. 221] «una convivencia estable y notoria con carácter inmediato al fallecimiento del causante y con una duración ininterrumpida no inferior a cinco años»
    «con una antelación mínima de dos años con respecto a la fecha del fallecimiento del causante» «En el caso de que existan hijos en común únicamente será exigible el requisito
    de una convivencia estable y notoria durante un periodo de al menos dos años ininterrumpidos» «no hallándose impedidos para contraer matrimonio, no tengan vínculo matrimonial
    con otra persona ni constituida pareja de hecho»
    [RDLEG:2015:8 art. 220] «siempre que no hubiera contraído nuevas nupcias o hubiera constituido una pareja de hecho» «sean acreedoras de la pensión compensatoria a que se
    refiere el artículo 97 del Código Civil y esta quedara extinguida a la muerte del causante» «tendrán derecho a la pensión de viudedad las mujeres que, aun no siendo acreedoras
    de pensión compensatoria, pudieran acreditar que eran víctimas de violencia de género»
    [RDLEG:2015:8 art. 221] «Cuando la pareja de hecho constituida en los términos del apartado anterior se extinga por voluntad de uno o ambos convivientes» «no haya constituido una
    nueva pareja de hecho en los términos indicados en el apartado 2 ni contraído matrimonio» «se requerirá que la persona supérstite sea acreedora de una pensión compensatoria»
    «determinada judicialmente o mediante convenio o pacto regulador entre los miembros de la pareja otorgado en documento público»
    [RDLEG:2015:8 art. 222] «pero concurran el resto de requisitos enumerados en el artículo 219, tendrá derecho a una prestación temporal en cuantía igual a la de la pensión de
    viudedad que le hubiera correspondido y con una duración de dos años» -/
def widow (d : Deceased) (b : Bond) (illnessBefore : Bool) : Widow :=
  if !d.enough then .no
  else match b with
  | .spouse married before child =>
    if !illnessBefore || decide (12 ≤ married) || child || (decide (0 < before) && decide (24 < married + before)) then .life else .twoYears
  | .couple together formal child free =>
    if !free then .no
    else if child then (if 24 ≤ together then .life else .no)
    else if together < 60 then .no
    else if 24 ≤ formal then .life
    else if 0 < formal then .twoYears else .no
  | .former compensatory victim newBond => if !newBond && (compensatory || victim) then .life else .no
  | .formerCouple met compensatory victim newBond => if met && !newBond && (compensatory || victim) then .life else .no

/-- Death by accident a day after the wedding gives a pension for life; the same death after four years of registered life together without a child gives nothing, not
    even the two years. -/
theorem wedding_against_couple (d : Deceased) (h : d.enough = true) :
    widow d (.spouse 0 0 false) false = .life ∧ widow d (.couple 48 48 false true) false = .no := by
  simp [widow, h]

/-- With a child in common the couple needs neither registration nor deed. -/
theorem child_replaces_registration (d : Deceased) (h : d.enough = true) (t f g : Nat) (ht : 24 ≤ t) (i : Bool) :
    widow d (.couple t f true true) i = widow d (.couple t g true true) i ∧ widow d (.couple t 0 true true) i = .life := by
  simp [widow, h, ht]

theorem new_marriage_ends_it (d : Deceased) (a b i : Bool) : widow d (.former a b true) i = .no := by
  cases h : d.enough <;> simp [widow, h]

/-- The right ends when the survivor marries or forms a couple.
    [RDLEG:2015:8 art. 223] «La pensión de viudedad será compatible con cualesquiera rentas de trabajo.» «se extinguirá, en todo caso, cuando el beneficiario contraiga matrimonio o
    constituya una pareja de hecho en los términos regulados en el artículo 221, sin perjuicio de las excepciones establecidas reglamentariamente» -/
def widowPensionEnds (marriesOrFormsCouple exceptionOfRegulation : Bool) : Bool := marriesOrFormsCouple && !exceptionOfRegulation

/-- Share of the base for the survivor; the higher rate asks for low income, the pension as main income, and family to keep.
    [D:1966:3158 art. 31] «El porcentaje a aplicar a la correspondiente base reguladora para la determinación de la cuantía de la pensión de viudedad será del 52 por ciento.»
    «Cuando la pensión de viudedad constituya la principal o única fuente de ingresos del pensionista, aquéllos no superen la cuantía a que se refiere el párrafo siguiente y el
    pensionista tenga cargas familiares, el porcentaje señalado en el apartado 1 será del 70 por 100.» -/
def widowBps (mainIncome lowIncome familyToKeep : Bool) : BasisPoints := if mainIncome && lowIncome && familyToKeep then 7000 else 5200

/-- A divorced person, or the former partner of a couple, gets no more than the compensatory pension that died with the deceased, unless she was a victim of violence without one.
    [RDLEG:2015:8 art. 220] «En el supuesto de que la cuantía de la pensión de viudedad fuera superior a la pensión compensatoria, aquella se disminuirá hasta alcanzar la cuantía de
    esta última.» -/
def formerSpousePension (pension : NatCents) (compensatory : Option NatCents) : NatCents :=
  match compensatory with
  | none => pension
  | some c => min pension c

/-- FINDING: for a victim of violence a small compensatory pension is worse than none. The act gives her the right even without one,
    but the cap is written for whoever has one, and nothing lifts it for her. -/
theorem small_compensatory_pension_hurts : formerSpousePension (euros 900) (some (euros 100)) < formerSpousePension (euros 900) none := by decide

/-- Two or more after a divorce: shares by the time lived with the deceased (days), with two fifths at least for the last partner, married or not.
    [RDLEG:2015:8 art. 220] «esta será reconocida en cuantía proporcional al tiempo vivido por cada uno de ellos con el causante, garantizándose, en todo caso, el 40 por ciento a
    favor del cónyuge superviviente» -/
def survivingSpouseBps (ownDays formerDays : Nat) : BasisPoints := max 4000 (ownDays * 10000 / (ownDays + formerDays))

theorem spouse_at_least_two_fifths (a b : Nat) : 4000 ≤ survivingSpouseBps a b := Nat.le_max_left _ _

/-- Orphan's right.
    [RDLEG:2015:8 art. 224] «sean menores de veintiún años o estén incapacitados para el trabajo y que el causante se encontrase en alta o situación asimilada a la de alta, o fuera
    pensionista» «siempre que en la fecha del fallecimiento del causante fuera menor de veinticinco años, el hijo del causante que no efectúe un trabajo lucrativo por cuenta ajena
    o propia, o cuando realizándolo, los ingresos que obtenga resulten inferiores, en cómputo anual, a la cuantía vigente para el salario mínimo interprofesional»
    [RDLEG:2015:8 art. 219] «siempre que el mismo hubiera completado un período mínimo de cotización de quince años» No contributions are asked if the deceased was registered. -/
def orphanDue (parent : Deceased) (age : Nat) (unableToWork : Bool) (yearlyWorkIncome yearlyMinimumWage : NatCents) : Bool :=
  (parent.registered || parent.pensioner || decide (15 * 365 ≤ parent.daysInAll)) &&
  (decide (age < 21) || unableToWork || (decide (age < 25) && decide (yearlyWorkIncome < yearlyMinimumWage)))

/-- What the orphans of a woman killed by violence against women receive together in a month, as a pension or, if she left no right to one, as a benefit (`pensions = 0`): at least twice the
    minimum wage. `none`: several orphans whose pensions together pass that sum, which by the letter their joint amount may not do; whether the pensions are then cut the text leaves open.
    [RDLEG:2015:8 art. 224] «El importe de esta prestación será el equivalente al doble del salario mínimo interprofesional mensual vigente en cada momento.» «el importe mínimo mensual de la
    pensión de orfandad será el equivalente al doble del salario mínimo interprofesional mensual vigente en cada momento. En el supuesto de que hubiera más de una persona beneficiaria de
    esta pensión, el importe conjunto de las mismas no podrá superar el importe de dicha cuantía.» -/
def orphansOfViolenceTogether (orphans : Nat) (pensions monthlyMinimumWage : NatCents) : Option NatCents :=
  if orphans = 0 then some 0
  else if pensions ≤ 2 * monthlyMinimumWage then some (2 * monthlyMinimumWage)
  else if orphans = 1 then some pensions else none

/-- With a minimum wage of 1,200 euros: three children share 2,400 as one alone would have. -/
example : orphansOfViolenceTogether 1 0 (euros 1200) = some (euros 2400) ∧ orphansOfViolenceTogether 3 (euros 900) (euros 1200) = some (euros 2400) ∧
    orphansOfViolenceTogether 3 (euros 2700) (euros 1200) = none := by decide

/-- A registered worker with few contributions who dies of illness leaves a pension to the child and none to the spouse. -/
theorem child_but_not_spouse : orphanDue ⟨true, false, false, 400, 400⟩ 5 false 0 1 = true ∧ widow ⟨true, false, false, 400, 400⟩ (.spouse 60 0 true) false = .no := by decide

/-- Shares of all together. One orphan has twenty per cent.
    [D:1966:3158 art. 36] «será para cada huérfano la equivalente al veinte por ciento de la base reguladora del causante»
    [RDLEG:2015:8 art. 229] «La suma de las cuantías de las pensiones por muerte y supervivencia no podrá exceder del importe de la base reguladora que corresponda» «el límite
    establecido podrá ser rebasado en caso de concurrencia de varias pensiones de orfandad con una pensión de viudedad cuando el porcentaje a aplicar a la correspondiente base
    reguladora para el cálculo de esta última sea superior al 52 por ciento, si bien, en ningún caso, la suma de las pensiones de orfandad podrá superar el 48 por ciento de la base
    reguladora que corresponda» -/
def orphansTogetherBps (orphans : Nat) (widowShare : Option BasisPoints) : BasisPoints :=
  match widowShare with
  | none => min 10000 (orphans * 2000)
  | some _ => min 4800 (orphans * 2000)

/-- From the third orphan on nothing is added beside a widow's pension: each share falls. -/
theorem third_orphan_is_cut (w : BasisPoints) (n : Nat) (h : 3 ≤ n) : orphansTogetherBps n (some w) = 4800 := by
  simp only [orphansTogetherBps, BasisPoints]; omega

theorem family_never_above_118 (n : Nat) (a b c : Bool) : orphansTogetherBps n (some (widowBps a b c)) + widowBps a b c ≤ 11800 := by
  have : widowBps a b c ≤ 7000 := by cases a <;> cases b <;> cases c <;> decide
  simp only [orphansTogetherBps, BasisPoints] at *; omega

/-- Death counts as occupational without proof if the deceased had an absolute or severe incapacity from work; after an accident it can be proved for five years.
    [RDLEG:2015:8 art. 217] «Se reputarán de derecho muertos a consecuencia de accidente de trabajo o de enfermedad profesional quienes tengan reconocida por tales contingencias una
    incapacidad permanente absoluta o la condición de gran inválido.» «dicha prueba solo se admitirá si el fallecimiento hubiera ocurrido dentro de los cinco años siguientes a la
    fecha del accidente» -/
def deathFromWorkAccident (recognized : Option Degree) (proved : Bool) (accident death : Date) : Bool :=
  decide (recognized = some .absolute ∨ recognized = some .severe) || (proved && decide (death ≤ accident.addYears 5))

/-- [RDLEG:2015:8 art. 217] «En caso de enfermedad profesional se admitirá tal prueba cualquiera que sea el tiempo transcurrido.» -/
def deathFromOccupationalDisease (recognized : Option Degree) (proved : Bool) : Bool :=
  decide (recognized = some .absolute ∨ recognized = some .severe) || proved

/-! ## Worked cases -/

/-- A registered worker of 40 ill from common illness needs five years (20 years since 20, one quarter), a fifth of them in the last ten. -/
example : neededDays 40 8760 7300 = 1825 := by decide
example : entitled .commonIllness .totalUsual ⟨true, 40, 8760, 7300, 1825, 365, false⟩ = true ∧ entitled .commonIllness .totalUsual ⟨true, 40, 8760, 7300, 1825, 364, false⟩ = false := by decide
example : entitled .commonIllness .absolute ⟨false, 50, 12410, 10950, 5475, 1095, false⟩ = true := by decide
example : helperSupplement (euros 1300) (euros 2000) (euros 1800) = euros 1185 := by decide
example : widow ⟨true, false, false, 600, 900⟩ (.spouse 5 0 false) true = .twoYears ∧ widow ⟨true, false, false, 600, 900⟩ (.spouse 5 20 false) true = .life := by decide
example : widow ⟨true, false, false, 600, 900⟩ (.formerCouple true false true false) false = .life ∧
    widow ⟨true, false, false, 600, 900⟩ (.formerCouple true false false false) false = .no := by decide
example : deathFromWorkAccident none true ⟨2020, 3, 1⟩ ⟨2025, 3, 2⟩ = false := by decide

end SpanishLaw.Labour.DisabilityAndSurvivorPensions
