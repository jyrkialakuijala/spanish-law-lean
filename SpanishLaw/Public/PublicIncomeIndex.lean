import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms

/-!
# Public income index (*indicador público de renta de efectos múltiples*, IPREM)

The measure of income for benefits and public services, where the minimum wage is not to be used. The last budget act that fixed it is that for 2023; no text among the consolidated ones fixes it for 2024, 2025 or
2026. The minimum wage of 2026 is in `Labour/Wages.minimum2026`.

COVERS RDL:2004:3 1, 2
COVERS L:2022:31 da-90
COVERS CE 134
COVERS L:2003:47 38
LEFT OUT RDL:2004:3 1: the list of matters that keep the minimum wage as their measure is only sampled
LEFT OUT RDL:2004:3 2: amounts of 2004; indices that regions and municipalities fix for themselves
LEFT OUT L:2003:47 38: how the old budget is adapted, and programmes that end with their year
-/

namespace SpanishLaw.Public.PublicIncomeIndex

open SpanishLaw.Core

structure Index where
  day : NatCents
  month : NatCents
  /-- Twelve payments. -/
  year : NatCents
  /-- Fourteen payments: for rules that once named the minimum wage of a year. -/
  yearWithExtras : NatCents
  deriving DecidableEq, Repr

/-- [L:2022:31 art. da-90] «tendrá las siguientes cuantías durante 2023: a) El IPREM diario, 20 euros. b) El IPREM mensual, 600 euros. c) El IPREM anual, 7.200 euros.» «la cuantía anual del IPREM será de 8.400 euros cuando las correspondientes normas se refieran al salario mínimo interprofesional en cómputo anual, salvo que expresamente excluyeran las pagas extraordinarias; en este caso, la cuantía será de 7.200 euros» -/
def index2023 : Index := ⟨euros 20, euros 600, euros 7200, euros 8400⟩

/-- Whether a budget act for the year has been passed; the consolidated acts have none after that for 2023. [RDL:2004:3 art. 2] «Anualmente, en la Ley de Presupuestos Generales del Estado, se determinará la cuantía del citado indicador» -/
def budgetPassed (year : Int) : Option Bool := if year = 2023 then some true else if 2024 ≤ year ∧ year ≤ 2026 then some false else none

/-- The index on a day. For 2024 to 2026 the amounts of 2023 go on with the budget: [CE art. 134] «Si la Ley de Presupuestos no se aprobara antes del primer día del ejercicio económico correspondiente, se considerarán automáticamente prorrogados los Presupuestos del ejercicio anterior hasta la aprobación de los nuevos.» [L:2003:47 art. 38] «se considerarán automáticamente prorrogados los presupuestos iniciales del ejercicio anterior hasta la aprobación y publicación de los nuevos»
    Reading adopted: the extension takes along this provision of the act, though it says *durante 2023*. `none`: years not entered here, not zero. -/
def indexOn (d : Date) : Option Index := match budgetPassed d.year with | some _ => some index2023 | none => none

/-- The index of 2026. -/
def index2026 : Index := index2023
theorem in_force_2026 : indexOn ⟨2026, 12, 29⟩ = some index2026 ∧ indexOn ⟨2026, 1, 1⟩ = some index2026 ∧ indexOn ⟨2027, 1, 1⟩ = none ∧ indexOn ⟨2022, 12, 31⟩ = none := by decide

/-- The index for 2024, 2025 and 2026 stands in no text of its own. The provision names the year 2023 and nothing else, and what is extended by the Constitution is the budget; that the index goes with it is a reading on which every threshold of legal aid, housing and benefits hangs. By the letter there is no index after 2023. -/
def indexByTheLetter (d : Date) : Option Index := if d.year = 2023 then some index2023 else none
/-- FINDING: by the letter there is no index for 2026, by the reading adopted that of 2023 goes on. -/
theorem letter_and_reading_differ : indexByTheLetter ⟨2026, 12, 29⟩ = none ∧ indexOn ⟨2026, 12, 29⟩ = some index2023 := by decide

/-- The four amounts agree with each other: a day is a thirtieth of a month, a year twelve months, or fourteen. -/
theorem amounts_agree : index2026.month = 30 * index2026.day ∧ index2026.year = 12 * index2026.month ∧ index2026.yearWithExtras = 14 * index2026.month := by decide

/-- How a rule names its measure. -/
inductive Reference where
  | iprem (perYear fourteenPayments : Bool)
  /-- A rule from before 1 July 2004 that still says minimum wage; `labour`: one of the matters that keep it (wages, preferences of wages, the guarantee fund, the least bases of contribution, access to unemployment benefit, ...); the amounts of the benefit go by the index. `extrasExcluded`: it expressly leaves out the extra payments. -/
  | oldMinimumWage (labour perYear extrasExcluded : Bool)
  deriving DecidableEq, Repr

/-- Amount that a rule of the state means; `none`: the real minimum wage. [RDL:2004:3 art. 2] «las referencias al salario mínimo interprofesional contenidas en normas vigentes del Estado, cualquiera que sea su rango, se entenderán referidas al IPREM, salvo las señaladas en el artículo 1» [RDL:2004:3 art. 1] «dicho salario se desvinculará de otros efectos o finalidades» «Las garantías, privilegios y preferencias del salario» -/
def Reference.amount (i : Index) : Reference → Option NatCents
  | .iprem false _ => some i.month
  | .iprem true true => some i.yearWithExtras
  | .iprem true false => some i.year
  | .oldMinimumWage true _ _ => none
  | .oldMinimumWage false false _ => some i.month
  | .oldMinimumWage false true excluded => some (if excluded then i.year else i.yearWithExtras)

/-- The same rule *twice the yearly minimum wage*, if older than July 2004 and not on labour, means 16,800 euros in 2026. -/
theorem old_reference_example : ((Reference.oldMinimumWage false true false).amount index2026).map (2 * ·) = some (euros 16800) ∧ (Reference.oldMinimumWage true true false).amount index2026 = none := by decide

/-- So many hundredths of the index, for thresholds such as two and a half times. -/
def times (amount hundredths : Nat) : NatCents := amount * hundredths / 100
theorem thresholds : times index2026.year 250 = euros 18000 ∧ times index2026.month 300 = euros 1800 := by decide

end SpanishLaw.Public.PublicIncomeIndex
