import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Personal income tax (IRPF): scales, personal and family minimum, joint return, who must file

The state half of the tax. The scale of the region is an input, for each region passes its own.
Amounts are cents and the tax is rounded down to the cent.

COVERS L:2006:35 56-60, 61-66, 82-84, 96
COVERS L:2021:19 36
COVERS RD:2007:439 61, 62
LEFT OUT L:2006:35 7: the other exempt incomes; exempt pay and severance are in `WorkIncome`, savings plans in `SavingsIncome`
LEFT OUT L:2006:35 56: the increases that a region gives to the minimum, which count for its own scale only
LEFT OUT L:2006:35 65: who is taxed while living abroad is in `NonResidentTax`
LEFT OUT L:2006:35 84: limits of pension reductions counted for each member; losses of earlier years
LEFT OUT L:2006:35 96: forms, duties of the heirs, and the bar on asking for a return from who need not file
LEFT OUT L:2021:19 36: the other duties of who has the minimum vital income
LEFT OUT RD:2007:439 61: forms and places of the return
LEFT OUT RD:2007:439 62: suspension against the refund of the spouse, and payment with works of art
-/

namespace SpanishLaw.Tax.PersonalIncomeTax

open SpanishLaw.Core

/-! ## Scales -/

/-- General scale of the state, in basis points.
    [L:2006:35 art. 63] «A la base liquidable general se le aplicarán los tipos que se indican en la siguiente escala»
    «0,00 | 0,00 | 12.450,00 | 9,50 // 12.450,00 | 1.182,75 | 7.750,00 | 12,00 // 20.200,00 | 2.112,75 | 15.000,00 | 15,00 // 35.200,00 | 4.362,75 |
    24.800,00 | 18,50 // 60.000,00 | 8.950,75 | 240.000,00 | 22,50 // 300.000,00 | 62.950,75 | En adelante | 24,50» -/
def generalScale : ProgressiveSchedule :=
  ⟨950, [⟨euros 12450, 118275, 1200⟩, ⟨euros 20200, 211275, 1500⟩, ⟨euros 35200, 436275, 1850⟩,
    ⟨euros 60000, 895075, 2250⟩, ⟨euros 300000, 6295075, 2450⟩]⟩

/-- Second scale for those taxed while they live abroad (diplomats and the like), who have no region. It stops at 22.5 per cent.
    [L:2006:35 art. 65] «las escalas aplicables serán la establecida en el apartado 1 del artículo 63 y la siguiente»
    «60.000,00 | 8.950,75 | En adelante | 22,50» -/
def abroadScale : ProgressiveSchedule :=
  ⟨950, [⟨euros 12450, 118275, 1200⟩, ⟨euros 20200, 211275, 1500⟩, ⟨euros 35200, 436275, 1850⟩, ⟨euros 60000, 895075, 2250⟩]⟩

/-- State half of the scale of savings income.
    [L:2006:35 art. 66] «0 | 0 | 6.000 | 9,5 // 6.000,00 | 570 | 44.000 | 10,5 // 50.000,00 | 5.190 | 150.000 | 11,5 // 200.000,00 | 22.440 |
    100.000 | 13,5 // 300.000,00 | 35.940 | En adelante | 15» -/
def savingsScale : ProgressiveSchedule :=
  ⟨950, [⟨euros 6000, 57000, 1050⟩, ⟨euros 50000, 519000, 1150⟩, ⟨euros 200000, 2244000, 1350⟩, ⟨euros 300000, 3594000, 1500⟩]⟩

/-- Whole scale of savings income for those taxed while they live abroad.
    [L:2006:35 art. 66] «0 | 0 | 6.000 | 19 // 6.000,00 | 1.140 | 44.000 | 21 // 50.000,00 | 10.380 | 150.000 | 23 // 200.000,00 | 44.880 | 100.000 |
    27 // 300.000,00 | 71.880 | En adelante | 30» -/
def savingsScaleAbroad : ProgressiveSchedule :=
  ⟨1900, [⟨euros 6000, 114000, 2100⟩, ⟨euros 50000, 1038000, 2300⟩, ⟨euros 200000, 4488000, 2700⟩, ⟨euros 300000, 7188000, 3000⟩]⟩

/-- The printed amounts of tax at each step are the exact sums of the steps below: no scale has a jump. -/
theorem generalScale_exact : generalScale.IsExact 2450 := by
  unfold ProgressiveSchedule.IsExact generalScale; simp [BracketsExact, euros]
theorem abroadScale_exact : abroadScale.IsExact 2250 := by
  unfold ProgressiveSchedule.IsExact abroadScale; simp [BracketsExact, euros]
theorem savingsScale_exact : savingsScale.IsExact 1500 := by
  unfold ProgressiveSchedule.IsExact savingsScale; simp [BracketsExact, euros]
theorem savingsScaleAbroad_exact : savingsScaleAbroad.IsExact 3000 := by
  unfold ProgressiveSchedule.IsExact savingsScaleAbroad; simp [BracketsExact, euros]

/-- More income always leaves more after the state scale. Every cliff in this field comes from a reduction, a deduction or a duty to file. -/
theorem scale_has_no_cliff {x y : Nat} (h : x ≤ y) : x - generalScale.eval x ≤ y - generalScale.eval y :=
  generalScale.no_tax_cliff 2450 generalScale_exact (by decide) h

/-! ## The minimum enters the scale from below -/

/-- Bases after all reductions. -/
structure Bases where
  general : NatCents
  savings : NatCents
  deriving DecidableEq, Repr

/-- Part of the minimum that lies in the general base, and the part that lies in the savings base.
    [L:2006:35 art. 56] «Cuando la base liquidable general sea inferior al importe del mínimo personal y familiar, éste formará parte de la base
    liquidable general por el importe de esta última y de la base liquidable del ahorro por el resto.» -/
def minimumInGeneral (b : Bases) (minimum : NatCents) : NatCents := min minimum b.general
def minimumInSavings (b : Bases) (minimum : NatCents) : NatCents := min (minimum - b.general) b.savings

/-- Tax of one half, state or region, on the two bases: the scale is applied to the whole base and then to the minimum, and the second amount
    is taken off. With the scale of the region and its minimum the function gives the regional half.
    [L:2006:35 art. 62] «La cuota íntegra estatal será la suma de las cantidades resultantes de aplicar los tipos de gravamen, a los que se refieren los
    artículos 63 y 66 de esta Ley, a las bases liquidables general y del ahorro, respectivamente.»
    [L:2006:35 art. 63] «La cuantía resultante se minorará en el importe derivado de aplicar a la parte de la base liquidable general correspondiente al
    mínimo personal y familiar, la escala prevista en el número 1.º anterior.» -/
def halfTax (general savings : ProgressiveSchedule) (b : Bases) (minimum : NatCents) : NatCents :=
  (general.eval b.general - general.eval (minimumInGeneral b minimum)) + (savings.eval b.savings - savings.eval (minimumInSavings b minimum))

def stateTax (b : Bases) (minimum : NatCents) : NatCents := halfTax generalScale savingsScale b minimum

/-- Gross tax of a resident: state half and regional half. The region's scale and minimum are inputs.
    [L:2006:35 art. 74] «A la base liquidable general se le aplicarán los tipos de la escala autonómica del Impuesto que» «hayan sido aprobadas por la Comunidad
    Autónoma» -/
def grossTax (regional regionalSavings : ProgressiveSchedule) (b : Bases) (stateMinimum regionalMinimum : NatCents) : NatCents :=
  stateTax b stateMinimum + halfTax regional regionalSavings b regionalMinimum

/-- Whoever has no more than the minimum pays nothing. -/
theorem no_tax_up_to_the_minimum (b : Bases) (m : NatCents) (h : b.general + b.savings ≤ m) : stateTax b m = 0 := by
  have h1 : minimumInGeneral b m = b.general := by unfold minimumInGeneral; simp only [NatCents] at *; omega
  have h2 : minimumInSavings b m = b.savings := by unfold minimumInSavings; simp only [NatCents] at *; omega
  simp [stateTax, halfTax, h1, h2]

/-- The minimum is worth the same to the rich and to the poor: for every general base above it the saving is the scale applied to the minimum
    itself, so it is taken from the lowest step and not from the highest. -/
theorem minimum_saves_a_fixed_sum (g s m : NatCents) (h : m ≤ g) :
    stateTax ⟨g, s⟩ m + generalScale.eval m = stateTax ⟨g, s⟩ 0 := by
  have mono := generalScale.eval_monotone 2450 generalScale_exact h
  have z1 := generalScale.eval_zero 2450 generalScale_exact
  have z2 := savingsScale.eval_zero 1500 savingsScale_exact
  have e : m - g = 0 := by simp only [NatCents] at *; omega
  simp only [stateTax, halfTax, minimumInGeneral, minimumInSavings, Nat.min_eq_left h, e, Nat.zero_sub, Nat.zero_min, z1, z2]
  simp only [NatCents] at *; omega

/-- A larger minimum never raises the tax. -/
theorem stateTax_antitone_minimum (b : Bases) {m n : NatCents} (h : m ≤ n) : stateTax b n ≤ stateTax b m := by
  have h1 : minimumInGeneral b m ≤ minimumInGeneral b n := by unfold minimumInGeneral; simp only [NatCents] at *; omega
  have h2 : minimumInSavings b m ≤ minimumInSavings b n := by unfold minimumInSavings; simp only [NatCents] at *; omega
  have k1 := generalScale.eval_monotone 2450 generalScale_exact h1
  have k2 := savingsScale.eval_monotone 1500 savingsScale_exact h2
  simp only [stateTax, halfTax]
  simp only [NatCents] at *; omega

/-- A general base of 30,000 euro and the bare minimum of 5,550: 3,582.75 less 527.25 euro for the state. -/
theorem thirty_thousand : stateTax ⟨euros 30000, 0⟩ (euros 5550) = 305550 := by decide

/-! ## Age -/

/-- Older than `n` years on `day`: the day of the `n`th birthday has passed. The law says “superior a” and “mayor de”, so who has the birthday on the day
    itself is not yet older. Reading adopted: the age is not rounded to full years. -/
def olderThan (n : Nat) (born day : Date) : Bool := decide (born.addYears n < day)

/-- Younger than `n` years on `day`: the `n`th birthday is still to come. -/
def youngerThan (n : Nat) (born day : Date) : Bool := decide (day < born.addYears n)

/-- On the birthday itself neither holds. -/
theorem birthday_is_between (n : Nat) (born : Date) :
    olderThan n born (born.addYears n) = false ∧ youngerThan n born (born.addYears n) = false := by
  have h : ¬ (born.addYears n < born.addYears n) := Int.lt_irrefl _
  simp [olderThan, youngerThan, h]

/-! ## Minimum of the taxpayer -/

/-- Degree of disability as proved, and whether the help of others or reduced mobility is proved too.
    [L:2006:35 art. 60] «se considerará acreditado un grado de discapacidad igual o superior al 65 por ciento, cuando se trate de personas cuya
    incapacidad sea declarada judicialmente, aunque no alcance dicho grado»
    «se considerará acreditado un grado de discapacidad igual o superior al 33 por ciento en el caso de los pensionistas de la Seguridad Social que tengan
    reconocida una pensión de incapacidad permanente total, absoluta o gran invalidez» -/
structure Disability where
  percent : Nat
  judicialIncapacity : Bool
  permanentIncapacityPension : Bool
  needsHelpOrReducedMobility : Bool
  deriving DecidableEq, Repr

def Disability.none : Disability := ⟨0, false, false, false⟩
def Disability.severe (d : Disability) : Bool := decide (65 ≤ d.percent) || d.judicialIncapacity
/-- [L:2006:35 art. 60] «un grado de discapacidad igual o superior al 33 por ciento» -/
def Disability.counts (d : Disability) : Bool := decide (33 ≤ d.percent) || d.permanentIncapacityPension || d.severe

/-- Minimum for disability, the same for the taxpayer and for each relative who counts.
    [L:2006:35 art. 60] «El mínimo por discapacidad del contribuyente será de 3.000 euros anuales cuando sea una persona con discapacidad y 9.000 euros anuales
    cuando sea una persona con discapacidad y acredite un grado de discapacidad igual o superior al 65 por ciento.»
    «se aumentará, en concepto de gastos de asistencia, en 3.000 euros anuales cuando acredite necesitar ayuda de terceras personas o movilidad
    reducida, o un grado de discapacidad igual o superior al 65 por ciento» -/
def disabilityMinimum (d : Disability) : NatCents :=
  if d.counts then
    (if d.severe then euros 9000 else euros 3000) + (if d.needsHelpOrReducedMobility || d.severe then euros 3000 else 0)
  else 0

/-- The nine thousand euro never come alone: 65 per cent brings the help supplement by itself, so the amount is always twelve thousand. -/
theorem severe_is_always_twelve_thousand (d : Disability) (h : d.severe = true) : disabilityMinimum d = euros 12000 := by
  have c : d.counts = true := by simp [Disability.counts, h]
  simp [disabilityMinimum, h, c, euros]

/-- One point of the degree, from 64 to 65, quadruples the minimum of a person who needs no help. -/
theorem one_point_of_degree :
    disabilityMinimum ⟨64, false, false, false⟩ = euros 3000 ∧ disabilityMinimum ⟨65, false, false, false⟩ = euros 12000 := by decide

/-- Part of the minimum that depends on the age.
    [L:2006:35 art. 57] «Cuando el contribuyente tenga una edad superior a 65 años, el mínimo se aumentará en 1.150 euros anuales. Si la edad es superior a 75
    años, el mínimo se aumentará adicionalmente en 1.400 euros anuales.» -/
def ageSupplement (born accrual : Date) : NatCents :=
  (if olderThan 65 born accrual then euros 1150 else 0) + (if olderThan 75 born accrual then euros 1400 else 0)

/-- [L:2006:35 art. 57] «El mínimo del contribuyente será, con carácter general, de 5.550 euros anuales.» -/
def baseMinimum : NatCents := euros 5550

/-- `accrual` is 31 December, or the day of death of the taxpayer.
    [L:2006:35 art. 12] «El Impuesto se devengará el 31 de diciembre de cada año, sin perjuicio de lo establecido en el artículo siguiente.»
    [L:2006:35 art. 13] «En tal supuesto el período impositivo terminará y se devengará el impuesto en la fecha del fallecimiento.»
    [L:2006:35 art. 61] «se realizará atendiendo a la situación existente en la fecha de devengo del Impuesto» -/
def taxpayerMinimum (born accrual : Date) (d : Disability) : NatCents := baseMinimum + ageSupplement born accrual + disabilityMinimum d

/-! ## Relatives -/

/-- A descendant or ascendant. -/
structure Relative where
  born : Date
  disability : Disability
  /-- Lives with the taxpayer. For a descendant economic dependence is enough, unless alimony with the separate scale is paid; for an ascendant it takes half of the
      period, and a disabled one cared for in an institution counts as living with the taxpayer. -/
  livesWith : Bool
  /-- Income of the year without exempt income. -/
  income : NatCents
  /-- Files an income tax return of the relative's own. -/
  filesReturn : Bool
  /-- Died in the period. -/
  died : Bool
  /-- Among how many taxpayers with the same right the amount is divided. -/
  sharedBy : Nat
  deriving DecidableEq, Repr

/-- Conditions of income common to descendants and ascendants.
    [L:2006:35 art. 58] «siempre que conviva con el contribuyente y no tenga rentas anuales, excluidas las exentas, superiores a 8.000 euros»
    «se asimilará a la convivencia con el contribuyente, la dependencia respecto de este último salvo cuando resulte de aplicación lo dispuesto en los artículos
    64 y 75 de esta Ley»
    [L:2006:35 art. 59] «que conviva con el contribuyente y no tenga rentas anuales, excluidas las exentas, superiores a 8.000 euros»
    [L:2006:35 art. 61] «No procederá la aplicación del mínimo por descendientes, ascendientes o discapacidad, cuando los ascendientes o descendientes que generen
    el derecho a los mismos presenten declaración por este Impuesto con rentas superiores a 1.800 euros.»
    «será necesario que éstos convivan con el contribuyente, al menos, la mitad del período impositivo o, en el caso de fallecimiento del ascendiente antes de la
    finalización de este, la mitad del período transcurrido» -/
def Relative.incomeAllows (r : Relative) : Bool :=
  r.livesWith && decide (r.income ≤ euros 8000) && !(r.filesReturn && decide (euros 1800 < r.income))

/-- [L:2006:35 art. 58] «por cada uno de ellos menor de veinticinco años o con discapacidad cualquiera que sea su edad» -/
def Relative.descendantCounts (r : Relative) (accrual : Date) : Bool :=
  (youngerThan 25 r.born accrual || r.disability.counts) && r.incomeAllows

/-- [L:2006:35 art. 59] «por cada uno de ellos mayor de 65 años o con discapacidad cualquiera que sea su edad» -/
def Relative.ascendantCounts (r : Relative) (accrual : Date) : Bool :=
  (olderThan 65 r.born accrual || r.disability.counts) && r.incomeAllows

/-- Amount for the descendant in place `i`, counted from 0.
    [L:2006:35 art. 58] «2.400 euros anuales por el primero. 2.700 euros anuales por el segundo. 4.000 euros anuales por el tercero. 4.500 euros anuales por el
    cuarto y siguientes.» -/
def descendantStep : Nat → NatCents
  | 0 => euros 2400
  | 1 => euros 2700
  | 2 => euros 4000
  | _ => euros 4500

/-- Whole amount for a descendant in place `i`, before it is divided. Not modelled: the supplement for adoption and foster care, which runs for three periods from
    the registration whatever the age.
    [L:2006:35 art. 58] «Cuando el descendiente sea menor de tres años, el mínimo a que se refiere el apartado 1 anterior se aumentará en 2.800 euros anuales.»
    [L:2006:35 art. 61] «No obstante lo dispuesto en el apartado anterior, en caso de fallecimiento de un descendiente o ascendiente que genere el derecho al mínimo por
    descendientes o ascendientes, la cuantía será de 2.400 euros anuales o 1.150 euros anuales por ese descendiente o ascendiente, respectivamente.» -/
def Relative.descendantAmount (r : Relative) (accrual : Date) (i : Nat) : NatCents :=
  (if r.died then euros 2400 else descendantStep i + (if youngerThan 3 r.born accrual then euros 2800 else 0)) + disabilityMinimum r.disability

/-- [L:2006:35 art. 59] «El mínimo por ascendientes será de 1.150 euros anuales» «Cuando el ascendiente sea mayor de 75 años, el mínimo a que se refiere el apartado 1
    anterior se aumentará en 1.400 euros anuales.» -/
def Relative.ascendantAmount (r : Relative) (accrual : Date) : NatCents :=
  (if r.died then euros 1150 else euros 1150 + (if olderThan 75 r.born accrual then euros 1400 else 0)) + disabilityMinimum r.disability

/-- [L:2006:35 art. 61] «Cuando dos o más contribuyentes tengan derecho a la aplicación del mínimo por descendientes, ascendientes o discapacidad, respecto de los
    mismos ascendientes o descendientes, su importe se prorrateará entre ellos por partes iguales.» -/
def share (amount : NatCents) (sharedBy : Nat) : NatCents := amount / max sharedBy 1

/-- Who may use the minimum when relatives of different degree claim it: `near` and `far` are the incomes of the claimants of the closer and of the next degree.
    `true`: those of the closer degree.
    [L:2006:35 art. 61] «No obstante, cuando los contribuyentes tengan distinto grado de parentesco con el ascendiente o descendiente, la aplicación del mínimo
    corresponderá a los de grado más cercano, salvo que éstos no tengan rentas anuales, excluidas las exentas, superiores a 8.000 euros, en cuyo caso corresponderá a
    los del siguiente grado.» -/
def closerDegreeTakes (near far : List NatCents) : Bool := near.any (fun i => decide (euros 8000 < i)) || far.isEmpty

private def descendantsFrom (accrual : Date) : Nat → List Relative → NatCents
  | _, [] => 0
  | i, r :: rest =>
      if r.descendantCounts accrual then share (r.descendantAmount accrual i) r.sharedBy + descendantsFrom accrual (i + 1) rest
      else descendantsFrom accrual i rest

/-- Minimum for the descendants, the list from the oldest to the youngest. Reading adopted: places are counted among those who give the right. -/
def descendantsMinimum (accrual : Date) (rs : List Relative) : NatCents := descendantsFrom accrual 0 rs

def ascendantsMinimum (accrual : Date) (rs : List Relative) : NatCents :=
  (rs.filter (·.ascendantCounts accrual)).foldr (fun r acc => share (r.ascendantAmount accrual) r.sharedBy + acc) 0

/-- A healthy child of the taxpayer's own in the household, without income. -/
def child (born : Date) (sharedBy : Nat) : Relative := ⟨born, .none, true, 0, false, false, sharedBy⟩

/-- Three children of 10, 6 and 2 years: 2,400, 2,700 and 4,000 plus 2,800; each of the two parents takes half. -/
theorem three_children :
    descendantsMinimum ⟨2026, 12, 31⟩ [child ⟨2016, 5, 1⟩ 1, child ⟨2020, 5, 1⟩ 1, child ⟨2024, 5, 1⟩ 1] = euros 11900 ∧
    descendantsMinimum ⟨2026, 12, 31⟩ [child ⟨2016, 5, 1⟩ 2, child ⟨2020, 5, 1⟩ 2, child ⟨2024, 5, 1⟩ 2] = euros 5950 := by decide

/-- FINDING: the return of a child can cost the parents more than it brings the child. With the same income, between 1,800 and 8,000 euro, the right to the minimum
    depends only on whether the child files a return. A student with 5,000 euro of wages who files only to get the withheld tax back takes the minimum from the parents;
    who files nothing leaves it to them. -/
theorem return_of_child_costs_minimum (r : Relative) (accrual : Date) (h1 : euros 1800 < r.income) :
    ({ r with filesReturn := true } : Relative).descendantCounts accrual = false := by
  simp [Relative.descendantCounts, Relative.incomeAllows, h1]

theorem no_return_keeps_minimum (r : Relative) (accrual : Date) (y : youngerThan 25 r.born accrual = true) (l : r.livesWith = true)
    (h : r.income ≤ euros 8000) : ({ r with filesReturn := false } : Relative).descendantCounts accrual = true := by
  simp [Relative.descendantCounts, Relative.incomeAllows, y, l, h]

/-- One cent above 8,000 euro takes away the whole minimum, however disabled the relative is. -/
theorem cliff_at_eight_thousand (r : Relative) (accrual : Date) (h : r.income = euros 8000 + 1) :
    r.descendantCounts accrual = false ∧ r.ascendantCounts accrual = false := by
  simp [Relative.descendantCounts, Relative.ascendantCounts, Relative.incomeAllows, h, euros]

/-- Personal and family minimum.
    [L:2006:35 art. 56] «El mínimo personal y familiar será el resultado de sumar el mínimo del contribuyente y los mínimos por descendientes, ascendientes y
    discapacidad» -/
def familyMinimum (born accrual : Date) (d : Disability) (descendants ascendants : List Relative) : NatCents :=
  taxpayerMinimum born accrual d + descendantsMinimum accrual descendants + ascendantsMinimum accrual ascendants

/-! ## Alimony to children -/

/-- State tax on the general base of a parent who pays alimony of art. 7 k) and has no right to the minimum for the child: the scale is applied to the alimony and to
    the rest apart, and the minimum is raised.
    [L:2006:35 art. 64] «sin derecho a la aplicación por estos últimos del mínimo por descendientes previsto en el artículo 58, cuando el importe de aquellas sea
    inferior a la base liquidable general, aplicarán la escala prevista en el número 1.º del apartado 1 del artículo 63 separadamente al importe de las anualidades por
    alimentos y al resto de la base liquidable general» «correspondiente al mínimo personal y familiar incrementado en 1.980 euros anuales, sin que pueda resultar
    negativa como consecuencia de tal minoración» -/
def alimonyTax (general alimony minimum : NatCents) (rightToChildMinimum : Bool) : NatCents :=
  if !rightToChildMinimum && decide (0 < alimony) && decide (alimony < general) then
    generalScale.eval alimony + generalScale.eval (general - alimony) - generalScale.eval (min (minimum + euros 1980) general)
  else generalScale.eval general - generalScale.eval (min minimum general)

/-- FINDING: the relief stops where the burden is greatest. It needs alimony below the general base: with a base of 30,000 euro who pays 29,999.99 euro is taxed on a
    minimum raised by 1,980 euro, and who pays one cent more, all that is left, has no relief at all and pays 188 euro more to the state. -/
theorem alimony_equal_to_the_base :
    alimonyTax (euros 30000) (euros 30000 - 1) (euros 5550) false = 286739 ∧
    alimonyTax (euros 30000) (euros 30000) (euros 5550) false = 305550 := by decide

/-- Half of a base of 40,000 euro paid as alimony: two incomes of 20,000 instead of one of 40,000. -/
theorem alimony_splits_the_scale :
    alimonyTax (euros 40000) (euros 20000) (euros 5550) false = 346215 ∧ alimonyTax (euros 40000) (euros 20000) (euros 5550) true = 472350 := by decide

/-- How alimony from the parents is based.
    [L:2006:35 art. 7] «Las anualidades por alimentos percibidas de los padres en virtud del convenio regulador a que se refiere el artículo 90 del Código Civil»
    «aprobado por la autoridad judicial o formalizado ante el letrado o letrada de la Administración de Justicia, o en escritura pública ante notario»
    «en virtud de decisión judicial en supuestos distintos a los establecidos en el párrafo anterior» -/
inductive AlimonyBasis where
  | agreementApprovedByCourt
  | agreementBeforeCourtClerk
  | agreementInNotarialDeed
  | judicialDecision
  /-- A private agreement or a voluntary payment. -/
  | privateAgreement
  deriving DecidableEq, Repr

/-- Whether alimony from the parents is exempt for the child, which is also the condition of the relief of art. 64 for who pays. -/
def alimonyExempt (b : AlimonyBasis) : Bool := b != .privateAgreement

/-! ## Compensation for personal damage -/

/-- How the compensation was fixed. -/
inductive DamageBasis where
  /-- Civil liability, amount set by law or by a court. -/
  | lawOrCourt
  /-- Paid by the insurer of who caused the damage, by an agreement reached in mediation or another means of settlement. -/
  | insurerSettlement (neutralThirdParty publicDeed : Bool)
  /-- The insured person's own accident policy. -/
  | accidentPolicy (premiumsReducedTax : Bool)
  /-- Any other private agreement on the amount. -/
  | privateSettlement
  deriving DecidableEq, Repr

/-- Exempt part of a compensation for damage to the person. `scaleAmount` is what the scale for traffic accidents gives for the damage.
    [L:2006:35 art. 7] «Las indemnizaciones como consecuencia de responsabilidad civil por daños personales, en la cuantía legal o judicialmente reconocida.»
    «siempre que en la obtención del acuerdo por ese medio haya intervenido un tercero neutral y el acuerdo se haya elevado a escritura pública, hasta la cuantía que
    resulte de aplicar, para el daño sufrido, el sistema para la valoración de los daños y perjuicios causados a las personas en accidentes de circulación»
    «salvo aquellos cuyas primas hubieran podido reducir la base imponible o ser consideradas gasto deducible» -/
def exemptDamages (paid scaleAmount : NatCents) : DamageBasis → NatCents
  | .lawOrCourt => paid
  | .insurerSettlement third deed => if third && deed then min paid scaleAmount else 0
  | .accidentPolicy reduced => if reduced then 0 else min paid scaleAmount
  | .privateSettlement => 0

/-- A settlement with the insurer that is not raised to a public deed exempts nothing by itself, even if a mediator took part: only a sum fixed by law or by a court would be exempt. -/
theorem deed_is_needed (p s : NatCents) (t : Bool) : exemptDamages p s (.insurerSettlement t false) = 0 := by simp [exemptDamages]

/-- What a settlement exempts never exceeds what a judgment for the same sum exempts. -/
theorem judgment_exempts_most (p s : NatCents) (b : DamageBasis) : exemptDamages p s b ≤ exemptDamages p s .lawOrCourt := by
  cases b <;> simp only [exemptDamages] <;> (try split) <;> simp only [NatCents] at * <;> omega

/-! ## Joint return -/

/-- The two kinds of family unit.
    [L:2006:35 art. 82] «La integrada por los cónyuges no separados legalmente y, si los hubiera: a) Los hijos menores, con excepción de los que, con el consentimiento
    de los padres, vivan independientes de éstos. b) Los hijos mayores de edad incapacitados judicialmente sujetos a patria potestad prorrogada o rehabilitada.»
    «En los casos de separación legal, o cuando no existiera vínculo matrimonial, la formada por el padre o la madre y todos los hijos que convivan con uno u otro» -/
inductive FamilyUnit where
  | spouses
  /-- One parent with the children. `otherParentInHousehold`: the taxpayer lives with the father or mother of one of the children of the unit. -/
  | singleParent (otherParentInHousehold : Bool)
  deriving DecidableEq, Repr

/-- The unit that two people form, if any. There is no unit of an unmarried couple.
    [L:2006:35 art. 82] «Nadie podrá formar parte de dos unidades familiares al mismo tiempo.» «atendiendo a la situación existente a 31 de diciembre de cada año» -/
def unitOf (married legallySeparated hasQualifyingChildren livesWithOtherParent : Bool) : Option FamilyUnit :=
  if married && !legallySeparated then some .spouses
  else if hasQualifyingChildren then some (.singleParent livesWithOtherParent) else none

/-- Reduction of the base in a joint return.
    [L:2006:35 art. 84] «En la primera de las modalidades de unidad familiar del artículo 82 de esta ley, la base imponible, con carácter previo a las reducciones»
    «se reducirá en 3.400 euros anuales» «se reducirá en 2.150 euros anuales»
    «No se aplicará esta reducción cuando el contribuyente conviva con el padre o la madre de alguno de los hijos que forman parte de su unidad familiar.» -/
def jointReduction : FamilyUnit → NatCents
  | .spouses => euros 3400
  | .singleParent true => 0
  | .singleParent false => euros 2150

/-- The reduction is taken from the general base first, the rest from the savings base.
    [L:2006:35 art. 84] «la reducción se aplicará, en primer lugar, a la base imponible general sin que pueda resultar negativa como consecuencia de tal minoración.
    El remanente, si lo hubiera, minorará la base imponible del ahorro, que tampoco podrá resultar negativa.» -/
def reduceBases (b : Bases) (r : NatCents) : Bases := ⟨b.general - r, b.savings - (r - b.general)⟩

/-- Taxpayer's minimum in a joint return: the base amount once, age and disability for each spouse, nothing of this for the children.
    [L:2006:35 art. 84] «se aplicará, con independencia del número de miembros integrados en la misma, el importe del mínimo previsto en el apartado 1 del artículo 57»
    «se tendrán en cuenta las circunstancias personales de cada uno de los cónyuges integrados en la unidad familiar. En ningún caso procederá la aplicación de los citados
    mínimos por los hijos, sin perjuicio de la cuantía que proceda por el mínimo por descendientes y discapacidad.»
    «Los importes y límites cuantitativos establecidos a efectos de la tributación individual se aplicarán en idéntica cuantía en la tributación conjunta, sin que proceda
    su elevación o multiplicación en función del número de miembros de la unidad familiar.» -/
def jointMinimum (accrual : Date) (parents : List (Date × Disability)) : NatCents :=
  baseMinimum + parents.foldr (fun p acc => ageSupplement p.1 accrual + disabilityMinimum p.2 + acc) 0

/-- State tax of the unit; all incomes are added up. `b` is the sum of the bases of the members.
    [L:2006:35 art. 84] «serán gravadas acumuladamente» -/
def jointStateTax (u : FamilyUnit) (b : Bases) (minimum : NatCents) : NatCents := stateTax (reduceBases b (jointReduction u)) minimum

/-- With one earner a joint return is never worse, whatever the general base and the minimum. -/
theorem joint_helps_one_earner (g m : NatCents) : jointStateTax .spouses ⟨g, 0⟩ m ≤ stateTax ⟨g, 0⟩ m := by
  have a : g - euros 3400 ≤ g := Nat.sub_le _ _
  have z2 := savingsScale.eval_zero 1500 savingsScale_exact
  simp only [jointStateTax, stateTax, halfTax, reduceBases, jointReduction, minimumInGeneral, minimumInSavings, Nat.zero_sub, Nat.min_zero, z2]
  by_cases h : m ≤ g - euros 3400
  · have k := generalScale.eval_monotone 2450 generalScale_exact a
    rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.le_trans h a)]
    simp only [NatCents] at *; omega
  · have e : min m (g - euros 3400) = g - euros 3400 := Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le h))
    rw [e]; simp only [NatCents] at *; omega

/-- With two equal earners of 30,000 euro it costs the state half alone 1,944.75 euro more than two separate returns: one minimum and 3,400 euro do not make up for the
    second minimum and the steps. -/
theorem joint_hurts_two_earners :
    jointStateTax .spouses ⟨euros 60000, 0⟩ (jointMinimum ⟨2026, 12, 31⟩ [(⟨1980, 1, 1⟩, .none), (⟨1980, 1, 1⟩, .none)]) = 779450 ∧
    2 * stateTax ⟨euros 30000, 0⟩ (taxpayerMinimum ⟨1980, 1, 1⟩ ⟨2026, 12, 31⟩ .none) = 611100 := by decide

/-- Whether the members are taxed jointly. `deadlinePassed`: the choice of this period was made and the time for returns has ended.
    [L:2006:35 art. 83] «siempre que todos sus miembros sean contribuyentes por este impuesto»
    «La opción por la tributación conjunta deberá abarcar a la totalidad de los miembros de la unidad familiar. Si uno de ellos presenta declaración individual, los restantes
    deberán utilizar el mismo régimen.» -/
def jointReturnValid (allTaxpayers allChooseJoint : Bool) : Bool := allTaxpayers && allChooseJoint

/-- [L:2006:35 art. 83] «La opción por la tributación conjunta no vinculará para períodos sucesivos.» «La opción ejercitada para un período impositivo no podrá ser modificada
    con posterioridad respecto del mismo una vez finalizado el plazo reglamentario de declaración.» -/
def choiceMayChange (samePeriod : Bool) (endOfFiling today : Date) : Bool := !samePeriod || decide (today ≤ endOfFiling)

/-- What the treasury may ask of one member of a unit with a joint return: all of it. Between themselves the members share it by the income of each.
    [L:2006:35 art. 84] «Todos los miembros de la unidad familiar quedarán conjunta y solidariamente sometidos al impuesto, sin perjuicio del derecho a prorratear entre sí la deuda tributaria, según la parte de renta sujeta que corresponda a cada uno de ellos.» -/
def owedByMember (jointReturn : Bool) (wholeDebt ownIncome jointIncome : NatCents) : NatCents × NatCents :=
  if jointReturn then (wholeDebt, wholeDebt * ownIncome / jointIncome) else (wholeDebt, wholeDebt)

/-- A husband without income answers for the whole tax of his wife if they filed together. -/
theorem no_income_full_debt (d w : NatCents) : owedByMember true d 0 w = (d, 0) := by simp [owedByMember]

/-- Last day to choose the joint return after a demand of the administration to who filed nothing.
    [L:2006:35 art. 83] «En caso de falta de declaración, los contribuyentes tributarán individualmente, salvo que manifiesten expresamente su opción en el plazo de 10 días a
    partir del requerimiento de la Administración tributaria.» Reading adopted: working days, by art. 30 of Ley 39/2015, for the article does not say calendar days. -/
def lateChoiceBy (p : Place) (demand : Date) : Date := adminDaysExpiry p demand 10

/-! ## Who must file -/

/-- Income of a year as far as it matters for the duty to file; all in the gross amounts of the law. -/
structure Year where
  /-- Gross income from work. -/
  work : NatCents
  /-- What the second and the other payers of work paid together, in order of amount; 0 with one payer. -/
  otherPayers : NatCents
  /-- Only public pensions and the like, with the withholding fixed by the special procedure. -/
  pensionsWithSpecialProcedure : Bool
  /-- Compensatory pension of the spouse, or alimony that is not exempt. -/
  taxedAlimony : Bool
  /-- A payer who is not obliged to withhold. -/
  payerDoesNotWithhold : Bool
  /-- Work income with a fixed rate of withholding, such as that of directors and lecturers. -/
  fixedRateIncome : Bool
  /-- Income from movable capital and gains, with withholding. -/
  withheldCapital : NatCents
  /-- Among them gains from funds where the withholding was not computed on the taxable amount. -/
  fundGainsNotOnTaxableAmount : Bool
  /-- Imputed income of immovables, Treasury bills, public aid for housing and other public aid. -/
  imputedAndAid : NatCents
  /-- Gross income of any other source: rent, business, gains without withholding. -/
  other : NatCents
  losses : NatCents
  /-- Registered as self-employed on any day of the year. -/
  selfEmployed : Bool
  /-- Uses the deduction for double taxation or a reduction for pension plans, protected estates and the like. -/
  usesReductions : Bool
  /-- In a household with the minimum vital income (*ingreso mínimo vital*), as holder or as another member. -/
  minimumVitalIncome : Bool
  deriving DecidableEq, Repr

/-- Limits of the third paragraph: 22,000 euro, or 15,876 in the listed cases.
    [L:2006:35 art. 96] «Rendimientos íntegros del trabajo, con el límite de 22.000 euros anuales.»
    «El límite a que se refiere la letra a) del apartado 2 anterior será de 15.876 euros para los contribuyentes que perciban rendimientos íntegros del trabajo en los siguientes
    supuestos: a) Cuando procedan de más de un pagador. No obstante, el límite será de 22.000 euros anuales en los siguientes supuestos: 1.º Si la suma de las cantidades
    percibidas del segundo y restantes pagadores, por orden de cuantía, no supera en su conjunto la cantidad de 1.500 euros anuales.»
    «Cuando se perciban pensiones compensatorias del cónyuge o anualidades por alimentos diferentes de las previstas en el artículo 7 de esta ley.»
    «Cuando el pagador de los rendimientos del trabajo no esté obligado a retener» «Cuando se perciban rendimientos íntegros del trabajo sujetos a tipo fijo de retención.» -/
def Year.lowLimitCase (y : Year) : Bool :=
  (decide (euros 1500 < y.otherPayers) && !y.pensionsWithSpecialProcedure) || y.taxedAlimony || y.payerDoesNotWithhold || y.fixedRateIncome

def Year.workLimit (y : Year) : NatCents := if y.lowLimitCase then euros 15876 else euros 22000

/-- The limit of the regulation for the same cases, which was not raised with that of the law.
    [RD:2007:439 art. 61] «2.º 15.000 euros anuales, cuando: a) Procedan de más de un pagador, siempre que la suma de las cantidades percibidas del segundo y restantes pagadores,
    por orden de cuantía, superen en su conjunto la cantidad de 1.500 euros anuales.» -/
def Year.workLimitOfRegulation (y : Year) : NatCents := if y.lowLimitCase then euros 15000 else euros 22000

/-- First way out: only the listed sources, each within its limit. Reading adopted: a loss is no source on the list, so who has one is not within it.
    [L:2006:35 art. 96] «No obstante, no tendrán que declarar los contribuyentes que obtengan rentas procedentes exclusivamente de las siguientes fuentes, en tributación individual o
    conjunta» «con el límite conjunto de 1.600 euros anuales. Lo dispuesto en esta letra no será de aplicación respecto de las ganancias patrimoniales procedentes de
    transmisiones o reembolsos de acciones o participaciones de instituciones de inversión colectiva»
    «Rentas inmobiliarias imputadas en virtud del artículo 85 de esta Ley» «con el límite conjunto de 1.000 euros anuales» -/
def Year.listedSourcesOnly (y : Year) (workLimit : NatCents) : Bool :=
  decide (y.work ≤ workLimit) && decide (y.withheldCapital ≤ euros 1600) && !y.fundGainsNotOnTaxableAmount && decide (y.imputedAndAid ≤ euros 1000)
    && y.other == 0 && y.losses == 0

/-- Second way out, for very small incomes of any source.
    [L:2006:35 art. 96] «En ningún caso tendrán que declarar los contribuyentes que obtengan exclusivamente rendimientos íntegros del trabajo, de capital o de actividades económicas,
    así como ganancias patrimoniales, con el límite conjunto de 1.000 euros anuales y pérdidas patrimoniales de cuantía inferior a 500 euros.» Imputed income is not on this list. -/
def Year.tiny (y : Year) (imputedIncome : Bool) : Bool :=
  decide (y.work + y.withheldCapital + y.imputedAndAid + y.other ≤ euros 1000) && decide (y.losses < euros 500) && !imputedIncome

/-- Whether a return must be filed. `imputedIncome`: some of `imputedAndAid` is imputed income of immovables.
    [L:2006:35 art. 96] «No obstante lo anterior, estarán en cualquier caso obligadas a declarar todas aquellas personas físicas que en cualquier momento del período impositivo
    hubieran estado de alta, como trabajadores por cuenta propia, en el Régimen Especial de Trabajadores por Cuenta Propia o Autónomos»
    «Estarán obligados a declarar en todo caso los contribuyentes que tengan derecho a deducción por doble imposición internacional o que realicen aportaciones»
    [RD:2007:439 art. 61] «estarán obligados a declarar en todo caso los contribuyentes que tengan derecho a deducción por doble imposición internacional» «cuando ejerciten tal
    derecho» «No tendrán que declarar, sin perjuicio de lo dispuesto en el apartado anterior» «No obstante lo anterior, estarán en cualquier caso obligadas a declarar»
    «Tampoco tendrán que declarar, sin perjuicio de lo dispuesto en los apartados anteriores»
    [L:2021:19 art. 36] «Presentar anualmente declaración correspondiente al Impuesto sobre la Renta de las Personas Físicas.» -/
def mustFileWith (workLimit : NatCents) (y : Year) (imputedIncome : Bool) : Bool :=
  y.selfEmployed || y.usesReductions || y.minimumVitalIncome || !(y.listedSourcesOnly workLimit || y.tiny imputedIncome)

def mustFile (y : Year) (imputedIncome : Bool) : Bool := mustFileWith y.workLimit y imputedIncome

/-- An employee with nothing else. -/
def employee (work otherPayers : NatCents) : Year := ⟨work, otherPayers, false, false, false, false, 0, false, 0, 0, 0, false, false, false⟩

/-- FINDING: law and regulation give two limits for two payers, 15,876 and 15,000 euro. For an employee with an income between them the regulation wants a return and the law does
    not; the law ranks higher, so the regulation cannot ask for it. -/
theorem two_limits_for_two_payers (w o : NatCents) (h1 : euros 15000 < w) (h2 : w ≤ euros 15876) (h3 : euros 1500 < o) :
    mustFile (employee w o) false = false ∧ mustFileWith (employee w o).workLimitOfRegulation (employee w o) false = true := by
  have a : ¬ w ≤ euros 15000 := by simp only [NatCents] at *; omega
  have b : ¬ w ≤ euros 1000 := by simp only [NatCents, euros] at *; omega
  constructor
  · simp [mustFile, mustFileWith, Year.workLimit, Year.lowLimitCase, Year.listedSourcesOnly, employee, h2, h3]
  · simp [mustFileWith, Year.workLimitOfRegulation, Year.lowLimitCase, Year.listedSourcesOnly, Year.tiny, employee, h3, a, b]

/-- The same 20,000 euro need no return from one payer or with 1,500 euro from the second; with one cent more from the second they do. -/
theorem second_payer_cliff :
    mustFile (employee (euros 20000) 0) false = false ∧ mustFile (employee (euros 20000) (euros 1500)) false = false ∧
    mustFile (employee (euros 20000) (euros 1500 + 1)) false = true := by decide

/-- A day of self-employment makes every income one to declare, even none at all. -/
theorem self_employed_always_file (y : Year) (i : Bool) (h : y.selfEmployed = true) : mustFile y i = true := by simp [mustFile, mustFileWith, h]

/-- Whoever lives in a household with the minimum vital income files too, though he has nothing. The duty stands in the law on that income, not in the tax law. -/
theorem minimum_vital_income_must_file (i : Bool) : mustFile { employee 0 0 with minimumVitalIncome := true } i = true ∧ mustFile (employee 0 0) false = false := by
  cases i <;> decide

/-- FINDING: a home that stands empty blocks the way out for the smallest incomes. The limit of 1,000 euro for all sources names work, capital, business and gains, not imputed
    income: who has 400 euro of rent need not file, and who has 400 euro of rent and 1 euro of imputed income must. The regulation repeats the list without it. -/
theorem imputed_income_blocks_the_small_limit :
    mustFile ⟨0, 0, false, false, false, false, 0, false, 0, euros 400, 0, false, false, false⟩ false = false ∧
    mustFile ⟨0, 0, false, false, false, false, 0, false, euros 1, euros 400, 0, false, false, false⟩ true = true := by decide

/-! ## Payment in two parts -/

/-- First and second part of the payment: 60 and 40 per cent without interest, if the return is filed in time, the first part is paid with it, and it is no supplementary return.
    [RD:2007:439 art. 62] «el ingreso del importe resultante de la autoliquidación se podrá fraccionar, sin interés o recargo alguno, en dos partes: la primera, del 60 por ciento de su
    importe, en el momento de presentar la declaración, y la segunda, del 40 por ciento restante»
    «Para disfrutar de este beneficio será necesario que la declaración se presente dentro del plazo establecido»
    «No podrá fraccionarse, según el procedimiento establecido en el párrafo anterior, el ingreso de las autoliquidaciones complementarias.» -/
def instalments (due : NatCents) (filedInTime firstPaid supplementary : Bool) : NatCents × NatCents :=
  if filedInTime && firstPaid && !supplementary then (applyBpsHalfUp due 6000, due - applyBpsHalfUp due 6000) else (due, 0)

theorem instalments_add_up (due : NatCents) (a b c : Bool) : (instalments due a b c).1 + (instalments due a b c).2 = due := by
  unfold instalments applyBpsHalfUp
  split <;> simp only [NatCents] at * <;> omega

end SpanishLaw.Tax.PersonalIncomeTax
