import SpanishLaw.Core.Time
import SpanishLaw.Core.Money

/-!
# Retirement pension: age, amount, early, active and partial retirement

General Act on Social Security (Real Decreto Legislativo 8/2015), with the transitional tables by year. Ages and contributions are in whole months.

COVERS RDLEG:2015:8 204-205, 207-210, 212-215
LEFT OUT RDLEG:2015:8 205: retirement from outside registration with contributions to several schemes
LEFT OUT RDLEG:2015:8 206, 206-bis: dangerous work and disability; royal decrees fix the ages, never below 52
LEFT OUT RDLEG:2015:8 209: revaluation of the bases by the price index, gaps in contributions, wage rises of the last two years
LEFT OUT RDLEG:2015:8 210: the lump sum formula, which the consolidated text prints as an image; the highest pension of the budget act
LEFT OUT RDLEG:2015:8 212: effect of late requests
LEFT OUT RDLEG:2015:8 213: public offices, emeritus professors
LEFT OUT RDLEG:2015:8 214: revaluation and minimum supplements during active retirement; public sector
LEFT OUT RDLEG:2015:8 215: contributions during partial retirement; hours put together in blocks
LEFT OUT RDLEG:2015:8 dt-4: insured persons of before 1967 and partial retirement in manufacturing
LEFT OUT RDLEG:2015:8 dt-34: gradual coefficients for voluntary pensions above the ceiling (`voluntaryPension` is `none` there)
LEFT OUT RDLEG:2015:8 dt-41: how the gender gap is measured
LEFT OUT RDLEG:2015:2 da-10, dt-9: how the share of women in the branch is measured
LEFT OUT RD:2023:371 2, 3: details of the mixed form of the delay supplement
-/

namespace SpanishLaw.Labour.Retirement

open SpanishLaw.Core

/-! ## Ordinary age -/

/-- What a year asks: months of contributions for retirement at 65, and the age in months of all others.
    [RDLEG:2015:8 art. 205] «Haber cumplido sesenta y siete años de edad, o sesenta y cinco años cuando se acrediten treinta y ocho años y seis meses de cotización» «se
    tomarán años y meses completos, sin que se equiparen a ellos las fracciones de los mismos»
    [RDLEG:2015:8 art. dt-7] «2024 | 38 o más años. | 65 años. // Menos de 38 años. | 66 años y 6 meses. // 2025 | 38 años y 3 meses o más. | 65 años. // Menos de 38 años y 3
    meses. | 66 años y 8 meses. // 2026 | 38 años y 3 meses o más. | 65 años. // Menos de 38 años y 3 meses. | 66 años y 10 meses. // A partir del año 2027 | 38 años y 6
    meses o más. | 65 años. // Menos de 38 años y 6 meses. | 67 años.»
    `none` before 2013. -/
def ageRule (year : Nat) : Option (Nat × Nat) :=
  if year < 2013 then none
  else if 2027 ≤ year then some (38 * 12 + 6, 67 * 12)
  else [(423, 781), (426, 782), (429, 783), (432, 784), (435, 785), (438, 786), (441, 788), (444, 790), (447, 792), (450, 794), (453, 796), (456, 798),
        (459, 800), (459, 802)][year - 2013]?

/-- Ordinary age in months for a pension that begins in `year`. -/
def ordinaryAge (year contributed : Nat) : Option Nat :=
  (ageRule year).map (fun (need, late) => if need ≤ contributed then 65 * 12 else late)

theorem ordinary_age_2026_and_2027 :
    ordinaryAge 2026 458 = some (66 * 12 + 10) ∧ ordinaryAge 2026 459 = some 780 ∧ ordinaryAge 2027 459 = some 804 ∧ ordinaryAge 2027 462 = some 780 := by decide

/-- One month of contributions moves the age by up to two years. -/
theorem one_month_two_years : ordinaryAge 2027 461 = some (780 + 24) ∧ ordinaryAge 2027 462 = some 780 := by decide

/-- More contributions never raise the age. -/
theorem age_antitone (year a b x y : Nat) (h : a ≤ b) (ha : ordinaryAge year a = some x) (hb : ordinaryAge year b = some y)
    (late : ∀ n l, ageRule year = some (n, l) → 780 ≤ l) : y ≤ x := by
  unfold ordinaryAge at ha hb
  cases r : ageRule year with
  | none => rw [r] at ha; cases ha
  | some p =>
    have := late p.1 p.2 r
    rw [r] at ha hb
    simp only [Option.map_some, Option.some.injEq] at ha hb
    subst ha; subst hb
    split <;> split <;> omega

/-- By the letter of the table the age can run away from the worker. Who has 66 years and 8 months in December 2025 (short contributions) may retire then, and one
    month later, being older, may not. The table asks about the year in which the pension arises and keeps no acquired age. -/
theorem age_runs_away : ordinaryAge 2025 400 = some 800 ∧ ordinaryAge 2026 400 = some 802 ∧ (801 < 802) := by decide

/-- Contributions for any pension.
    [RDLEG:2015:8 art. 205] «Tener cubierto un período mínimo de cotización de quince años, de los cuales al menos dos deberán estar comprendidos dentro de los quince años
    inmediatamente anteriores al momento de causar el derecho.» -/
def minimumContributions (total inLast15Years : Nat) : Bool := decide (180 ≤ total) && decide (24 ≤ inLast15Years)

/-- Ordinary pension.
    [RDLEG:2015:8 art. 204] «cuando, alcanzada la edad establecida, cese o haya cesado en el trabajo por cuenta ajena» -/
def ordinaryPension (year age total inLast15Years : Nat) (ceasedWork : Bool) : Option Bool :=
  (ordinaryAge year total).map fun a => decide (a ≤ age) && minimumContributions total inLast15Years && ceasedWork

/-! ## Amount -/

/-- Months at the first rate, that rate, further months, their rate; rates in hundredths of a per cent.
    [RDLEG:2015:8 art. dt-9] «Durante los años 2013 a 2019. | Por cada mes adicional de cotización entre los meses 1 y 163, el 0,21 por ciento y por cada uno de los 83 meses
    siguientes, el 0,19 por ciento. // Durante los años 2020 a 2022. | Por cada mes adicional de cotización entre los meses 1 y 106, el 0,21 por ciento y por cada uno de los
    146 meses siguientes, el 0,19 por ciento. // Durante los años 2023 a 2026. | Por cada mes adicional de cotización entre los meses 1 y 49, el 0,21 por ciento y por cada
    uno de los 209 meses siguientes, el 0,19 por ciento. // A partir del año 2027. | Por cada mes adicional de cotización entre los meses 1 y 248, el 0,19 por ciento y por
    cada uno de los 16 meses siguientes, el 0,18 por ciento.» -/
def scale (year : Nat) : Nat × Nat × Nat × Nat :=
  if year ≤ 2019 then (163, 21, 83, 19) else if year ≤ 2022 then (106, 21, 146, 19) else if year ≤ 2026 then (49, 21, 209, 19) else (248, 19, 16, 18)

/-- Share of the base for months of contributions, from 2013 on. `none` below fifteen years.
    [RDLEG:2015:8 art. 210] «Por los primeros quince años cotizados, el 50 por ciento.» «sin que el porcentaje aplicable a la base reguladora supere el 100 por cien, salvo en
    el supuesto a que se refiere el apartado siguiente» -/
def pensionBps (year contributed : Nat) : Option BasisPoints :=
  if contributed < 180 then none
  else
    let (n, r, m, q) := scale year
    let extra := contributed - 180
    some (5000 + min extra n * r + min (extra - n) m * q)

/-- Every scale ends at exactly one hundred per cent. -/
theorem scales_reach_the_whole (y : Nat) (c : Nat) (h : 180 + (scale y).1 + (scale y).2.2.1 ≤ c) : pensionBps y c = some 10000 := by
  unfold pensionBps
  unfold scale at *
  by_cases a : y ≤ 2019 <;> by_cases b : y ≤ 2022 <;> by_cases d : y ≤ 2026 <;>
    simp only [a, b, d, ite_true, ite_false] at h ⊢ <;> rw [ite_eq_right (by omega)] <;> refine congrArg some ?_ <;> dsimp only [BasisPoints] <;> omega

theorem pension_never_above_base (y c : Nat) (p : BasisPoints) (h : pensionBps y c = some p) : 5000 ≤ p ∧ p ≤ 10000 := by
  unfold pensionBps at h
  unfold scale at h
  by_cases e : c < 180
  · rw [ite_eq_left e] at h; cases h
  · rw [ite_eq_right e] at h
    by_cases a : y ≤ 2019 <;> by_cases b : y ≤ 2022 <;> by_cases d : y ≤ 2026 <;>
      simp only [a, b, d, ite_true, ite_false, Option.some.injEq] at h <;> dsimp only [BasisPoints] at * <;> omega

/-- The whole pension needs 36 years and 6 months in 2026 and 37 years from 2027: less than the contributions that allow retirement at 65. -/
theorem whole_pension_before_65_rule : pensionBps 2026 438 = some 10000 ∧ pensionBps 2026 437 = some 9981 ∧ pensionBps 2027 444 = some 10000 ∧
    pensionBps 2027 443 = some 9982 ∧ (438 < 459) ∧ (444 < 462) := by decide

/-- With 15 to 36 years of contributions the change of scale on 1 January 2027 costs up to 0.98 points: the same record is worth less one day later. -/
theorem scale_changes_with_the_year : pensionBps 2026 229 = some 6029 ∧ pensionBps 2027 229 = some 5931 := by decide

theorem new_scale_never_better (c : Nat) (p q : BasisPoints) (h : pensionBps 2026 c = some p) (k : pensionBps 2027 c = some q) : q ≤ p := by
  unfold pensionBps at h k
  by_cases e : c < 180
  · rw [ite_eq_left e] at h; cases h
  · rw [ite_eq_right e] at h k
    simp only [scale, Option.some.injEq] at h k
    dsimp only [BasisPoints] at *
    simp at h k
    omega

/-- How the base is averaged: the divisor in hundredths, how many months are chosen as the best, and out of how many.
    [RDLEG:2015:8 art. dt-40] «Desde 1 de enero de 2026, la base reguladora de la pensión de jubilación será el resultado de dividir entre 352,33 la suma de las 302 bases de
    cotización de mayor importe comprendidas dentro del período de los 304 meses inmediatamente anteriores al mes previo al del hecho causante. Desde 1 de enero de 2027, la
    base reguladora de la pensión de jubilación será el resultado de dividir entre 354,67 la suma de las 304 bases de cotización de mayor importe comprendidas dentro del
    período de los 308 meses inmediatamente anteriores» «Desde de 1 de enero de 2037, la base reguladora de la pensión de jubilación se calculará aplicando, en su integridad,
    lo establecido en el artículo 209.1.»
    [RDLEG:2015:8 art. 209] «dividir entre 378, la suma de las bases de cotización del interesado durante 324 meses» «Se seleccionarán los 348 meses consecutivos» -/
structure BaseRule where
  divisorHundredths : Nat
  best : Nat
  outOf : Nat
  deriving DecidableEq, Repr

def baseRule (year : Nat) : Option BaseRule :=
  if year < 2026 then none
  else if 2037 ≤ year then some ⟨37800, 324, 348⟩
  else [⟨35233, 302, 304⟩, ⟨35467, 304, 308⟩, ⟨35700, 306, 312⟩, ⟨35933, 308, 316⟩, ⟨36167, 310, 320⟩, ⟨36400, 312, 324⟩, ⟨36633, 314, 328⟩, ⟨36867, 316, 332⟩,
        ⟨37100, 318, 336⟩, ⟨37333, 320, 340⟩, ⟨37567, 322, 344⟩][year - 2026]?

/-- The older calculation, which the institution applies instead whenever it gives more: how many of the last months count (none is dropped) and the divisor.
    `none`: only `baseRule` applies.
    [RDLEG:2015:8 art. dt-4] «cuando el hecho causante se produzca con posterioridad al 31 de diciembre de 2025 y antes de 31 de diciembre de 2040, la entidad gestora aplicará en
    su integridad lo previsto en el artículo 209.1 en su redacción vigente el día 1 de enero de 2023 cuando dicho cálculo resulte más favorable» «durante el año 2041» «las bases
    de cotización de los últimos 306 meses entre 357» «las bases de cotización de los últimos 312 meses entre 364» «las bases de cotización de los últimos 318 meses entre 371» «A
    partir de 2044, se aplicará lo previsto en el artículo 209.1 en la redacción vigente desde el 1 de enero de 2026.»
    [RDLEG:2015:8@2023-01-01 art. 209] «el cociente que resulte de dividir por trescientos cincuenta, las bases de cotización del interesado durante los trescientos meses
    inmediatamente anteriores al mes previo al del hecho causante» -/
def oldBaseRule (event : Date) : Option BaseRule :=
  if event ≤ ⟨2025, 12, 31⟩ then none
  else if event < ⟨2040, 12, 31⟩ then some ⟨35000, 300, 300⟩
  else if event.year = 2041 then some ⟨35700, 306, 306⟩
  else if event.year = 2042 then some ⟨36400, 312, 312⟩
  else if event.year = 2043 then some ⟨37100, 318, 318⟩
  else none

/-- FINDING: the choice between the two calculations runs from 2026 to 2043 with a hole of one day. The first period ends before 31 December 2040, the second begins with the year
    2041; a pension that arises on that last day of a year has only the new calculation. -/
theorem one_day_without_choice : oldBaseRule ⟨2040, 12, 30⟩ = some ⟨35000, 300, 300⟩ ∧ oldBaseRule ⟨2040, 12, 31⟩ = none ∧
    oldBaseRule ⟨2041, 1, 1⟩ = some ⟨35700, 306, 306⟩ := by decide

/-- In each year twelve months of bases are spread over fourteen payments, to within a hundredth. -/
theorem fourteen_payments : ∀ y ∈ List.range 15, ∀ r ∈ baseRule (2026 + y), r.divisorHundredths * 6 ≤ r.best * 700 + 3 ∧ r.best * 700 ≤ r.divisorHundredths * 6 + 3 := by
  decide

/-- Monthly base from the sum of the best bases, already brought up to date where the act says so. -/
def regulatingBase (r : BaseRule) (sumOfBest : NatCents) : NatCents := sumOfBest * 100 / r.divisorHundredths

/-- Base for an event of today: the better of the two calculations. `sumOldMonths`: the sum of the bases that `oldBaseRule` counts. -/
def baseOn (event : Date) (sumOfBest sumOldMonths : NatCents) : Option NatCents :=
  (baseRule event.year.toNat).map fun new => match oldBaseRule event with
    | none => regulatingBase new sumOfBest
    | some old => max (regulatingBase new sumOfBest) (regulatingBase old sumOldMonths)

/-- A level career of 2,000 euros a month in 2026: 302 bases over 352.33 against 300 over 350. A career whose oldest four months are poor gains by the older one. -/
example : baseOn ⟨2026, 6, 1⟩ (302 * euros 2000) (300 * euros 2000) = some 171430 ∧ baseOn ⟨2026, 6, 1⟩ (300 * euros 2000) (300 * euros 2000) = some 171428 := by decide

/-- Base put in for the `gapNumber`-th month without a duty to contribute. `gapRule`: a woman who was an employee or, with a child for whom he meets rules 1 or 2 of art. 60.1.b), a
    man, while the gender gap of the pensions is above 5 per cent. Bases of the last 24 months need no revaluation.
    [RDLEG:2015:8 art. 209] «Las bases correspondientes a los veinticuatro meses inmediatamente anteriores al mes previo al del hecho causante se computarán en su valor
    nominal.» «las primeras cuarenta y ocho mensualidades se integrarán con la base mínima de cotización del Régimen General que corresponda al mes respectivo y el resto de las
    mensualidades con el 50 por ciento de dicha base mínima»
    [RDLEG:2015:8 art. dt-41] «En tanto la brecha de género sea superior al 5 por ciento» «desde la cuadragésima novena mensualidad hasta la sexagésima, se integrarán con el 100 por
    ciento de la base mínima de cotización del Régimen General que corresponda al mes respectivo. Este porcentaje será del 80 por ciento de la misma base desde la mensualidad
    sexagésima primera a la octagésima cuarta.» -/
def gapFill (gapNumber : Nat) (minimumBase : NatCents) (gapRule : Bool) : NatCents :=
  if gapNumber ≤ 48 then minimumBase
  else if gapRule && decide (gapNumber ≤ 60) then minimumBase
  else if gapRule && decide (gapNumber ≤ 84) then minimumBase * 80 / 100
  else minimumBase / 2

example : [48, 49, 60, 61, 84, 85].map (gapFill · (euros 1000) true) = [euros 1000, euros 1000, euros 1000, euros 800, euros 800, euros 500] ∧
    gapFill 49 (euros 1000) false = euros 500 := by decide

/-! ## Later retirement -/

/-- Extra share for whole years of delay and further months. The fifteen years of contributions must have been there at the ordinary age.
    [RDLEG:2015:8 art. 210] «Un porcentaje adicional de un 4 por ciento por cada año completo cotizado entre la fecha en que cumplió dicha edad y la del hecho causante de la
    pensión, siempre que acredite el resto de los requisitos legales exigidos. A partir del segundo año completo de demora, para el cálculo del porcentaje se podrán computar
    periodos superiores a 6 meses e inferiores a un año, correspondiendo a dichos periodos un 2 por ciento adicional.»
    Reading adopted: the half year counts once two whole years are complete. -/
def delayBps (delayMonths : Nat) : BasisPoints :=
  let years := delayMonths / 12
  years * 400 + if 2 ≤ years ∧ 6 < delayMonths % 12 then 200 else 0

theorem delay_mono {a b : Nat} (h : a ≤ b) : delayBps a ≤ delayBps b := by
  unfold delayBps
  have := Nat.div_le_div_right (c := 12) h
  simp only [BasisPoints] at *
  split <;> split <;> omega

/-- The worker chooses once between more pension, a lump sum and a mixture; silence means more pension.
    [RDLEG:2015:8 art. 210] «De no ejercitarse esta facultad, se aplicará el complemento contemplado en la letra a).» «no se aplicará en los supuestos de jubilación parcial, ni en el de jubilación
    flexible al que se refiere el párrafo segundo del artículo 213.1, ni en los supuestos de acceso a la jubilación desde una situación asimilada al alta» -/
inductive DelayReward where
  | higherPension | lumpSum | mixed
  deriving DecidableEq, Repr
def delayReward (chosen : Option DelayReward) : DelayReward := chosen.getD .higherPension

/-! ## Early retirement -/

/-- Reductions in basis points for 1, 2, … months before the ordinary age; four columns by contributions. After a dismissal and the like, up to 48 months.
    The numbers were copied by program from the table of the act.
    [RDLEG:2015:8 art. 207] «48 | 30,00 | 28,00 | 26,00 | 24,00» «24 | 15,00 | 14,00 | 13,00 | 12,00» «1 | 0,63 | 0,58 | 0,54 | 0,50» -/
def involuntaryTable : List (List Nat) :=
  [[63, 58, 54, 50], [125, 117, 108, 100], [188, 175, 163, 150], [250, 233, 217, 200], [313, 292, 271, 250], [375, 350, 325, 300],
   [419, 400, 381, 362], [440, 420, 400, 380], [463, 442, 421, 400], [489, 467, 444, 422], [518, 494, 471, 447], [550, 525, 500, 475],
   [587, 560, 533, 507], [629, 600, 571, 543], [677, 646, 615, 585], [733, 700, 667, 633], [800, 764, 727, 691], [880, 840, 800, 760],
   [978, 933, 889, 840], [1100, 1050, 1000, 920], [1257, 1200, 1138, 1000], [1375, 1283, 1192, 1100], [1438, 1342, 1246, 1150],
   [1500, 1400, 1300, 1200], [1563, 1458, 1354, 1250], [1625, 1517, 1408, 1300], [1688, 1575, 1463, 1350], [1750, 1633, 1517, 1400],
   [1813, 1692, 1571, 1450], [1875, 1750, 1625, 1500], [1938, 1808, 1679, 1550], [2000, 1867, 1733, 1600], [2063, 1925, 1788, 1650],
   [2125, 1983, 1842, 1700], [2188, 2042, 1896, 1750], [2250, 2100, 1950, 1800], [2313, 2158, 2004, 1850], [2375, 2217, 2058, 1900],
   [2438, 2275, 2113, 1950], [2500, 2333, 2167, 2000], [2563, 2392, 2221, 2050], [2625, 2450, 2275, 2100], [2688, 2508, 2329, 2150],
   [2750, 2567, 2383, 2200], [2813, 2625, 2438, 2250], [2875, 2683, 2492, 2300], [2938, 2742, 2546, 2350], [3000, 2800, 2600, 2400]]

/-- The same for a worker who leaves of his own will, up to 24 months.
    [RDLEG:2015:8 art. 208] «24 | 21,00 | 19,00 | 17,00 | 13,00» «1 | 3,26 | 3,11 | 2,96 | 2,81» -/
def voluntaryTable : List (List Nat) :=
  [[326, 311, 296, 281], [338, 323, 308, 292], [352, 336, 320, 304], [367, 350, 333, 317], [383, 365, 348, 330], [400, 382, 364, 345],
   [419, 400, 381, 362], [440, 420, 400, 380], [463, 442, 421, 400], [489, 467, 444, 422], [518, 494, 471, 447], [550, 525, 500, 475],
   [587, 560, 533, 507], [629, 600, 571, 543], [677, 646, 615, 585], [733, 700, 667, 633], [800, 764, 727, 691], [880, 840, 800, 760],
   [978, 933, 889, 840], [1100, 1050, 1000, 920], [1257, 1200, 1143, 1000], [1467, 1400, 1333, 1100], [1760, 1650, 1500, 1200],
   [2100, 1900, 1700, 1300]]

/-- Column of the tables.
    [RDLEG:2015:8 art. 207] «menos de 38 años y 6 meses | Periodo cotizado: igual o superior a 38 años y 6 meses e inferior a 41 años y 6 meses | Periodo cotizado: igual o
    superior a 41 años y 6 meses e inferior a 44 años y 6 meses | Periodo cotizado: igual o superior a 44 años y 6 meses» -/
def column (contributed : Nat) : Nat := if contributed < 462 then 0 else if contributed < 498 then 1 else if contributed < 534 then 2 else 3

/-- Reduction for `early` months or parts of a month. `none`: too early.
    [RDLEG:2015:8 art. 207] «por cada mes o fracción de mes que, en el momento del hecho causante, le falte al trabajador para cumplir la edad legal de jubilación» -/
def reduction (voluntary : Bool) (early contributed : Nat) : Option BasisPoints :=
  if early = 0 then some 0
  else ((if voluntary then voluntaryTable else involuntaryTable)[early - 1]?).bind (·[column contributed]?)

theorem tables_have_all_months : involuntaryTable.length = 48 ∧ voluntaryTable.length = 24 := by decide

/-- Leaving by one's own will never costs less. -/
theorem voluntary_never_cheaper : ∀ m ∈ List.range 24, ∀ c ∈ [400, 470, 500, 540],
    (reduction false (m + 1) c).getD 0 ≤ (reduction true (m + 1) c).getD 0 := by decide

/-- Between 7 and 20 months before the age, the worker who was dismissed is reduced by exactly as much as the one who left freely. The milder table helps only in
    the last half year and from 21 months on. -/
theorem no_mercy_in_the_middle : ∀ m ∈ List.range 14, ∀ c ∈ [400, 470, 500, 540], reduction false (m + 7) c = reduction true (m + 7) c := by decide

/-- In the voluntary table the first month of anticipation costs 3.26 points, more than five months cost after a dismissal; the twenty-fourth alone costs 3.4. -/
theorem first_month_costs_most : reduction true 1 400 = some 326 ∧ reduction false 5 400 = some 313 ∧
    reduction true 24 400 = some 2100 ∧ reduction true 23 400 = some 1760 := by decide

theorem reduction_grows : ∀ v ∈ [true, false], ∀ m ∈ List.range (if v then 23 else 47), ∀ c ∈ [400, 470, 500, 540],
    (reduction v (m + 1) c).getD 0 < (reduction v (m + 2) c).getD 0 := by decide

/-- How the job ended, for early retirement without the worker's will.
    [RDLEG:2015:8 art. 207] «El despido colectivo por causas económicas, técnicas, organizativas o de producción» «El despido por causas objetivas» «La extinción del contrato por
    resolución judicial en los supuestos contemplados en el texto refundido de la Ley concursal» «La muerte, jubilación o incapacidad del empresario individual, sin perjuicio de
    lo dispuesto en el artículo 44 del texto refundido de la Ley del Estatuto de los Trabajadores, o la extinción de la personalidad jurídica del contratante.» «fuerza mayor
    constatada por la autoridad laboral» «por las causas previstas en los artículos 40.1, 41.3 y 50» «por ser víctima de la violencia de género o violencia sexual»
    A disciplinary dismissal, fair or not, and the end of a fixed term are not on the list. -/
inductive JobLoss where
  | collectiveDismissal | objectiveDismissal | insolvencyCourt | employerGone | forceMajeure | resignationForCause | victimOfViolence
  | disciplinaryDismissal | fixedTermExpired | plainResignation
  deriving DecidableEq, Repr

def JobLoss.listed : JobLoss → Bool
  | .disciplinaryDismissal | .fixedTermExpired | .plainResignation => false
  | _ => true

/-- [RDLEG:2015:8 art. 207] «En los supuestos contemplados en las causas 1.ª, 2.ª y 6.ª, […] será necesario que el trabajador acredite haber percibido la indemnización
    correspondiente derivada de la extinción del contrato de trabajo o haber interpuesto demanda judicial» -/
def JobLoss.needsProofOfIndemnity : JobLoss → Bool
  | .collectiveDismissal | .objectiveDismissal | .resignationForCause => true
  | _ => false

structure EarlyClaim where
  early : Nat                          -- months or parts of a month before the ordinary age, as if contributions had gone on
  contributed : Nat                    -- months, with at most one year of military or social service
  jobSeekerMonths : Nat                -- right before the request
  loss : JobLoss
  indemnityPaidOrClaimed : Bool
  pensionAboveMinimum : Bool           -- the reduced pension passes the minimum pension at 65
  deriving DecidableEq, Repr

/-- [RDLEG:2015:8 art. 207] «Tener cumplida una edad que sea inferior en cuatro años, como máximo, a la edad que en cada caso resulte de aplicación» «durante un plazo de, al
    menos, seis meses inmediatamente anteriores a la fecha de la solicitud de la jubilación» «Acreditar un período mínimo de cotización efectiva de 33 años» -/
def EarlyClaim.involuntary (c : EarlyClaim) : Bool :=
  decide (c.early ≤ 48) && decide (33 * 12 ≤ c.contributed) && decide (6 ≤ c.jobSeekerMonths) && c.loss.listed &&
  (!c.loss.needsProofOfIndemnity || c.indemnityPaidOrClaimed)

/-- [RDLEG:2015:8 art. 208] «Tener cumplida una edad que sea inferior en dos años, como máximo, a la edad que en cada caso resulte de aplicación» «Acreditar un período mínimo de
    cotización efectiva de treinta y cinco años» «el importe de la pensión a percibir ha de resultar superior a la cuantía de la pensión mínima que correspondería al interesado
    por su situación familiar al cumplimiento de los sesenta y cinco años de edad» -/
def EarlyClaim.voluntary (c : EarlyClaim) : Bool :=
  decide (c.early ≤ 24) && decide (35 * 12 ≤ c.contributed) && c.pensionAboveMinimum

/-- Who is dismissed for misconduct, though the court finds the dismissal unfair, is not among those who lost work against their will. -/
theorem unfair_disciplinary_dismissal_is_not_listed (c : EarlyClaim) (h : c.loss = .disciplinaryDismissal) : c.involuntary = false := by
  simp [EarlyClaim.involuntary, h, JobLoss.listed]

/-- Which table applies to a voluntary retirement from the unemployment subsidy.
    [RDLEG:2015:8 art. 208] «esté percibiendo el subsidio por desempleo del artículo 274, y lo haya hecho durante al menos tres meses, serán de aplicación los coeficientes
    reductores previstos para la jubilación anticipada por causas no imputables al trabajador, sin perjuicio del cumplimiento de los requisitos del apartado 1 de este precepto» -/
def voluntaryReduction (early contributed subsidyMonths : Nat) : Option BasisPoints :=
  if 24 < early then none else reduction (decide (subsidyMonths < 3)) early contributed

/-- Monthly pension after reduction. The involuntary one is capped at the ceiling less 0.5 per cent by quarter begun.
    [RDLEG:2015:8 art. 210] «aquellos se aplicarán sobre el importe de la pensión resultante de aplicar a la base reguladora el porcentaje que corresponda por meses de
    cotización» «no podrá ser superior a la cuantía que resulte de reducir el tope máximo de pensión en un 0,50 por ciento por cada trimestre o fracción de trimestre de
    anticipación» -/
def involuntaryPension (base ceiling : NatCents) (share cut : BasisPoints) (early : Nat) : NatCents :=
  let whole := applyBpsFloor base share
  min (whole - applyBpsFloor whole cut) (ceiling - applyBpsFloor ceiling (50 * ((early + 2) / 3)))

/-- Monthly pension after a voluntary early retirement. `none` above the ceiling: there the coefficients come by year from a transitional table that is left out.
    [RDLEG:2015:8 art. 210] «fuese superior al límite de la cuantía inicial de las pensiones, establecido en el artículo 57, los coeficientes reductores por edad se aplicarán sobre
    el indicado límite» -/
def voluntaryPension (base ceiling : NatCents) (share cut : BasisPoints) : Option NatCents :=
  let whole := applyBpsFloor base share
  if whole ≤ ceiling then some (whole - applyBpsFloor whole cut) else none

/-- Two years early with 37 years of contributions and a base of 2,000 euros, in 2027: 21 per cent less. -/
example : (pensionBps 2027 444).bind (fun share => (reduction true 24 444).bind (voluntaryPension (euros 2000) (euros 3200) share ·)) = some (euros 1580) := by decide

theorem involuntary_pension_capped (b c : NatCents) (s k : BasisPoints) (e : Nat) : involuntaryPension b c s k e ≤ c := by
  simp only [involuntaryPension, NatCents]; omega

/-! ## Pension and work -/

/-- Share of the pension paid beside work (*jubilación activa*), by whole years of delay and whole years already spent so. `employs`: self-employed with an employee of
    indefinite contract as the act asks.
    [RDLEG:2015:8 art. 214] «entre dicha fecha y la del hecho causante de la pensión de jubilación haya transcurrido al menos un año» «el porcentaje será del 45 por ciento de la
    pensión» «será del 55 por ciento de la pensión» «el porcentaje será del 65 por ciento de la pensión» «el porcentaje será del 80 por ciento de la pensión» «Si se demora cinco
    años o más el acceso a la pensión de jubilación, el porcentaje será del 100 por ciento de la pensión.» «se incrementará 5 puntos porcentuales por cada 12 meses
    ininterrumpidos que permanezca en la situación de jubilación activa, con el máximo del 100 por ciento de la pensión» «alcanzará el 75 por ciento, cuando la demora en el
    acceso a la pensión de jubilación haya sido entre uno y tres años, a partir del cuarto año será de aplicación lo previsto en el apartado anterior» -/
def activePercent (delayYears yearsActive : Nat) (employs : Bool) : Option Nat :=
  if delayYears = 0 then none
  else
    let start := if employs ∧ delayYears ≤ 3 then 75
      else if delayYears = 1 then 45 else if delayYears = 2 then 55 else if delayYears = 3 then 65 else if delayYears = 4 then 80 else 100
    some (min 100 (start + 5 * yearsActive))

/-- Employing somebody never lowers the share, and is worth thirty points after one year of delay. -/
theorem employing_helps (d y : Nat) (a b : Nat) (h : activePercent d y false = some a) (k : activePercent d y true = some b) : a ≤ b := by
  unfold activePercent at h k
  split at h
  · cases h
  · rename_i n
    rw [ite_eq_right n] at k
    simp only [Bool.false_eq_true, false_and, ite_false, true_and, Option.some.injEq] at h k
    subst h; subst k
    repeat' split
    all_goals omega

/-- Delay is worth more than activity. One who took the pension after one year of delay and stayed active for two years has 55 per cent; one who delayed for three
    years has 65 per cent, and the higher pension besides. -/
theorem delay_beats_activity : activePercent 1 2 false = some 55 ∧ activePercent 3 0 false = some 65 := by decide

/-- [RDLEG:2015:8 art. 213] «El disfrute de la pensión de jubilación será incompatible con el trabajo del pensionista, con las salvedades y en los términos que legal o
    reglamentariamente se determinen.» «compatible con la realización de trabajos por cuenta propia cuyos ingresos anuales totales no superen el salario mínimo
    interprofesional, en cómputo anual» -/
def smallSelfEmploymentAllowed (yearlyIncome yearlyMinimumWage : NatCents) : Bool := decide (yearlyIncome ≤ yearlyMinimumWage)

/-- Partial retirement (*jubilación parcial*). -/
structure Partial where
  early : Nat                          -- months before the ordinary age; 0 if it is reached
  contributed : Nat
  inLast15Years : Nat                  -- months of contributions within the last fifteen years
  disability33 : Bool
  seniorityMonths : Nat                -- in the firm, its predecessor or the group
  fullTime : Bool
  cutPercent : Nat                     -- of a comparable full-time day
  firstYear : Bool
  reliefContract : Bool                -- indefinite and full time, with a base of at least 65 per cent
  deriving DecidableEq, Repr

/-- [RDLEG:2015:8 art. 215] «una reducción de su jornada de trabajo comprendida entre un mínimo del 25 por ciento y un máximo del 75 por ciento, podrán acceder a la jubilación
    parcial sin necesidad de la celebración simultánea de un contrato de relevo» «una edad que sea inferior en tres años, como máximo» «un periodo de cotización de treinta y
    tres años» «se reducirá al de veinticinco años» «al menos, seis años inmediatamente anteriores a la fecha de la jubilación parcial» «En los supuestos de anticipación del
    acceso a la jubilación parcial en más de dos años respecto de la edad ordinaria de jubilación, la reducción de jornada de trabajo durante el primer año se fijará entre un 20
    y un 33 por ciento.» «Los contratos de relevo que se establezcan como consecuencia de una jubilación parcial tendrán carácter indefinido y a tiempo completo.» -/
def Partial.allowed (p : Partial) : Bool :=
  minimumContributions p.contributed p.inLast15Years &&
  if p.early = 0 then decide (25 ≤ p.cutPercent) && decide (p.cutPercent ≤ 75)
  else
    decide (p.early ≤ 36) && p.fullTime && p.reliefContract && decide ((if p.disability33 then 25 * 12 else 33 * 12) ≤ p.contributed) &&
    decide (72 ≤ p.seniorityMonths) &&
    (if 24 < p.early ∧ p.firstYear then decide (20 ≤ p.cutPercent) && decide (p.cutPercent ≤ 33) else decide (25 ≤ p.cutPercent) && decide (p.cutPercent ≤ 75))

/-- [RDLEG:2015:8 art. 215] «Estos contratos deberán mantenerse al menos durante los dos años posteriores a la extinción de la jubilación parcial.» «el empresario estará
    obligado a celebrar un nuevo contrato en los mismos términos del extinguido» «será responsable del reintegro de la pensión que haya percibido el pensionista a tiempo
    parcial» -/
def reliefContractUntil (partialRetirementEnds : Date) : Date := partialRetirementEnds.addYears 2

theorem early_partial_needs_relief (p : Partial) (h : p.early ≠ 0) (r : p.reliefContract = false) : p.allowed = false := by
  simp [Partial.allowed, h, r]

/-- [RDLEG:2015:8 art. 212] «El derecho al reconocimiento de la pensión de jubilación es imprescriptible» «a partir de los tres meses anteriores a la fecha en que se presente la
    correspondiente solicitud» -/
def claimLapses : Bool := false

/-! ## Clauses that end the contract by age -/

/-- A clause of a collective agreement that ends the contract by age.
    [RDLEG:2015:2 art. da-10] «los convenios colectivos podrán establecer cláusulas que posibiliten la extinción del contrato de trabajo por el cumplimiento por el trabajador de
    una edad igual o superior a 68 años» «deberá reunir los requisitos exigidos por la normativa de Seguridad Social para tener derecho al cien por ciento de la pensión
    ordinaria de jubilación en su modalidad contributiva» «la contratación indefinida y a tiempo completo de, al menos, un nuevo trabajador o trabajadora» «Excepcionalmente, […]
    el límite del apartado anterior podrá rebajarse hasta la edad ordinaria de jubilación fijada por la normativa de Seguridad Social cuando la tasa de ocupación de las mujeres
    trabajadoras por cuenta ajena afiliadas a la Seguridad Social en alguna de las actividades económicas correspondientes al ámbito funcional del convenio sea inferior al 20
    por ciento» «la contratación indefinida y a tiempo completo de, al menos, una mujer en la mencionada actividad» «La decisión extintiva de la relación laboral será con carácter previo
    comunicada por la empresa a los representantes legales de los trabajadores y a la propia persona trabajadora afectada.» -/
structure AgeClause where
  inCollectiveAgreement : Bool
  statesReliefOfGenerations : Bool     -- names it as an aim of employment policy
  clauseAge : Nat                      -- in months
  wholePension : Bool
  replacement : Bool                   -- a new worker, indefinite and full time; a woman under the exception
  womenBelow20Percent : Bool
  toldBeforehand : Bool                -- representatives and worker; asked by the text only under the exception
  deriving DecidableEq, Repr

def AgeClause.valid (c : AgeClause) (ordinary : Nat) : Bool :=
  c.inCollectiveAgreement && c.statesReliefOfGenerations && c.wholePension && c.replacement &&
  (decide (68 * 12 ≤ c.clauseAge) || (c.womenBelow20Percent && c.toldBeforehand && decide (ordinary ≤ c.clauseAge)))

/-- These conditions are for agreements signed from 2022 on. A clause of an older agreement may be used until three years after the end of the term first agreed; the conditions it
    must meet are those of the wordings before.
    [RDLEG:2015:2 art. dt-9] «sólo se aplicará a los convenios colectivos suscritos desde el 1 de enero de 2022» «las cláusulas de jubilación forzosa podrán ser aplicadas hasta tres
    años después de la finalización de la vigencia inicial pactada del convenio en cuestión» -/
def ageClauseUsable (c : AgeClause) (ordinary : Nat) (signed termEnds day : Date) (validUnderOldWording : Bool) : Bool :=
  if signed < ⟨2022, 1, 1⟩ then validUnderOldWording && decide (day ≤ termEnds.addYears 3) else c.valid ordinary

example : (AgeClause.mk true true 816 true true false false).valid 804 = true ∧ (AgeClause.mk true true 804 true true false true).valid 804 = false ∧
    (AgeClause.mk true true 804 true true true true).valid 804 = true := by decide

/-- An individual contract can never set an age of retirement. -/
theorem no_age_clause_in_a_contract (c : AgeClause) (o : Nat) (h : c.inCollectiveAgreement = false) : c.valid o = false := by simp [AgeClause.valid, h]

/-! ## Worked cases -/

example : ordinaryPension 2026 (66 * 12 + 10) 300 60 true = some true ∧ ordinaryPension 2026 (66 * 12 + 9) 300 60 true = some false := by decide
/-- Thirty years of contributions in 2026: 85.18 per cent. -/
example : pensionBps 2026 360 = some 8518 := by decide
example : reduction true 24 420 = some 2100 ∧ reduction true 25 420 = none ∧ reduction false 48 396 = some 3000 := by decide
example : delayBps 19 = 400 ∧ delayBps 31 = 1000 := by decide
/-- Dismissed for economic reasons 40 months early with 35 years of contributions, without the indemnity paid or claimed: refused. -/
example : (EarlyClaim.mk 40 420 8 .objectiveDismissal false true).involuntary = false ∧ (EarlyClaim.mk 40 420 8 .objectiveDismissal true true).involuntary = true := by decide
example : (Partial.mk 30 420 180 false 80 true 50 true true).allowed = false ∧ (Partial.mk 30 420 180 false 80 true 30 true true).allowed = true ∧
    (Partial.mk 0 200 12 false 80 true 50 false false).allowed = false := by decide

end SpanishLaw.Labour.Retirement
