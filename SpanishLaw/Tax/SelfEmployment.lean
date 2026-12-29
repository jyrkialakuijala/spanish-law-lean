import SpanishLaw.Core.Days
import SpanishLaw.Core.Money

/-!
# Self-employment and withholding in the personal income tax

Net income of a business or profession, the reductions for small ones, quarterly payments, and who withholds how much from what is paid.

COVERS L:2006:35 27, 30-32, 99, 101
COVERS RD:2007:439 30, 75, 76, 78, 81, 95, 100, 108-111
LEFT OUT L:2006:35 27: income of a partner from his own professional company
LEFT OUT L:2006:35 30: contributions to mutual societies; pay to the spouse and minor children, deductible up to the market value with contract and social security
LEFT OUT L:2006:35 31: how net income by modules is computed; limits of the regulation
LEFT OUT L:2006:35 32: income of irregular years, on the model of `WorkIncome`; joint filers
LEFT OUT L:2006:35 99: payers of the financial sector, foreign payers, newcomers to Spain, presumed payment in kind
LEFT OUT L:2006:35 101: withholding on wages by the scale; Ceuta and Melilla, 60 per cent less; prizes and funds
LEFT OUT RD:2007:439 30: depreciation by table
LEFT OUT RD:2007:439 75: exemptions for financial assets
LEFT OUT RD:2007:439 76: payers of the financial sector
LEFT OUT RD:2007:439 81: the fixed rates of directors, courses and arrears, and the minimum rates of art. 86, hold from the first euro
LEFT OUT RD:2007:439 95: which activities are professional; tax collectors, insurance and lottery agents, always 7 per cent; the list of trades by modules with 1 per cent
LEFT OUT RD:2007:439 109: farmers and foresters
LEFT OUT RD:2007:439 110: payments by modules and farming; the small sums taken off for low income and for a loan on the home
LEFT OUT RD:2007:439 75, 76: securities, funds and insurers; prizes; non-resident payers
LEFT OUT RD:2007:439 108: contents and forms of the returns
-/

namespace SpanishLaw.Tax.SelfEmployment

open SpanishLaw.Core

/-! ## Net income -/

/-- Letting of immovables is a business only with a full-time employee.
    [L:2006:35 art. 27] «únicamente cuando para la ordenación de esta se utilice, al menos, una persona empleada con contrato laboral y a jornada completa» -/
def lettingIsBusiness (fullTimeEmployees : Nat) : Bool := decide (1 ≤ fullTimeEmployees)

/-- Deductible part of the electricity, water, heating, telephone and internet of a home where one also works, unless a different share is proved. Areas in the same unit.
    [L:2006:35 art. 30] «en el porcentaje resultante de aplicar el 30 por ciento a la proporción existente entre los metros cuadrados de la vivienda destinados a la actividad respecto a su superficie total, salvo que se pruebe un porcentaje
    superior o inferior» -/
def homeSupplies (bills workArea wholeArea : Nat) (provedShare : Option BasisPoints) : NatCents :=
  match provedShare with
  | some p => applyBpsFloor bills p
  | none => if wholeArea = 0 then 0 else bills * workArea * 30 / (wholeArea * 100)

/-- An office of 20 square metres in a flat of 100: 6 per cent of the bills. -/
theorem home_office : homeSupplies (euros 3000) 20 100 none = euros 180 := by decide

/-- Deductible part of the own meals of a day, with the limits for the untaxed allowances of employees.
    [L:2006:35 art. 30] «siempre que se produzcan en establecimientos de restauración y hostelería y se abonen utilizando cualquier medio electrónico de pago, con los límites cuantitativos establecidos reglamentariamente para las dietas y
    asignaciones para gastos normales de manutención de los trabajadores» -/
def ownMeals (paid dailyLimit : NatCents) (restaurant electronicPayment : Bool) : NatCents := if restaurant && electronicPayment then min paid dailyLimit else 0

/-- Health insurance of the taxpayer, the spouse and children under 25 at home, a sum for each with whether disabled.
    [L:2006:35 art. 30] «El límite máximo de deducción será de 500 euros por cada una de las personas señaladas anteriormente o de 1.500 euros por cada una de ellas con discapacidad.» -/
def healthInsurance (persons : List (NatCents × Bool)) : NatCents := persons.foldr (fun p acc => min p.1 (if p.2 then euros 1500 else euros 500) + acc) 0

/-- Whether the simplified direct method applies: turnover of the year before up to 600,000 euro, unless waived. A waiver or exclusion lasts three years.
    [L:2006:35 art. 30] «cuyo importe neto de cifra de negocios, para el conjunto de actividades desarrolladas por el contribuyente, no supere los 600.000 euros en el año inmediato anterior, salvo que renuncie a su aplicación» -/
def simplifiedDirect (turnoverYearBefore : NatCents) (waivedInLastThreeYears : Bool) : Bool := decide (turnoverYearBefore ≤ euros 600000) && !waivedInLastThreeYears

/-- Lump sum for provisions and costs hard to prove, in the simplified method. For 2026 a decree-law of 24 November 2026 raised the rate by five points and the cap to 3,000 euro.
    [RD:2007:439 art. 30] «el porcentaje del 5 por ciento sobre el rendimiento neto, excluido este concepto, sin que la cuantía resultante pueda superar 2.000 euros anuales. No obstante, no resultará de aplicación dicho porcentaje de deducción cuando el
    contribuyente opte por la aplicación de la reducción prevista en el artículo 26.1 de este Reglamento»
    [L:2006:35 art. da-67] «se incrementarán para dicho periodo impositivo en 5 puntos porcentuales, sin que la cuantía resultante de su aplicación pueda superar 3.000 euros anuales» -/
def lumpSum (year : Nat) (netBefore : NatCents) : NatCents :=
  if year = 2026 then min (euros 3000) (applyBpsFloor netBefore 1000) else min (euros 2000) (applyBpsFloor netBefore 500)

/-- Whether the method by modules (*estimación objetiva*) is open. From 2016 to 2027 the higher limits of a transitional rule apply; the turnover with businesses is the one with invoices to other businesses. For farming the limit is 250,000 euro and
    there is no second one.
    [L:2006:35 art. 31] «Para el conjunto de sus actividades económicas, excepto las agrícolas, ganaderas y forestales, 150.000 euros anuales.» «supere 75.000 euros anuales»
    «Para el conjunto de sus actividades agrícolas, ganaderas y forestales, 250.000 euros anuales.» «Que determinen el rendimiento neto de alguna actividad económica por el método de estimación directa.»
    [L:2006:35 art. dt-32] «Para los ejercicios 2016 a 2027, ambos inclusive» «quedan fijadas en 250.000 y 125.000 euros, respectivamente» «queda fijada en 250.000 euros» -/
def modulesOpen (year : Nat) (activityListed usesDirectMethod farming : Bool) (income incomeFromBusinesses purchases : NatCents) : Bool :=
  let high := decide (2016 ≤ year) && decide (year ≤ 2027)
  activityListed && !usesDirectMethod && decide (purchases ≤ if high then euros 250000 else euros 150000) &&
  (if farming then decide (income ≤ euros 250000)
   else decide (income ≤ if high then euros 250000 else euros 150000) && decide (incomeFromBusinesses ≤ if high then euros 125000 else euros 75000))

theorem modules_after_2027 :
    modulesOpen 2027 true false false (euros 200000) (euros 100000) (euros 50000) = true ∧
    modulesOpen 2028 true false false (euros 200000) (euros 100000) (euros 50000) = false := by decide

/-- A self-employed person in the light of the reduction for those who depend on one client. -/
structure Dependent where
  /-- All work goes to one client that is not linked, or the client is that of a dependent self-employed worker by law. -/
  oneClient : Bool
  /-- Deductible costs as a share of gross income, in basis points. -/
  costs : BasisPoints
  /-- Wages of the year; unemployment benefit and pensions up to 4,000 euro do no harm. -/
  otherWork : Bool
  /-- Share of the income with withholding, in basis points. -/
  withheld : BasisPoints
  formalDutiesMet : Bool
  throughEntity : Bool
  directMethod : Bool
  deriving DecidableEq, Repr

/-- [L:2006:35 art. 32] «deben efectuarse a una única persona, física o jurídica, no vinculada» «no puede exceder del 30 por ciento de sus rendimientos íntegros declarados» «Que no perciban rendimientos del trabajo en el período impositivo.»
    «siempre que su importe no sea superior a 4.000 euros anuales» «Que al menos el 70 por ciento de los ingresos del período impositivo estén sujetos a retención o ingreso a cuenta.»
    «Que no realice actividad económica alguna a través de entidades en régimen de atribución de rentas.» -/
def Dependent.qualifies (d : Dependent) : Bool :=
  d.oneClient && decide (d.costs ≤ 3000) && !d.otherWork && decide (7000 ≤ d.withheld) && d.formalDutiesMet && !d.throughEntity && d.directMethod

/-- Reduction for who qualifies: 2,000 euro, more for low income. It takes the place of the lump sum.
    [L:2006:35 art. 32] «podrán reducir el rendimiento neto de las actividades económicas en 2.000 euros» «iguales o inferiores a 14.047,5 euros: 6.498 euros anuales»
    «6.498 euros menos el resultado de multiplicar por 1,14 la diferencia entre el rendimiento de actividades económicas y 14.047,5 euros anuales» «el saldo resultante no podrá ser negativo» -/
def dependentReduction (net otherIncome disability : NatCents) : NatCents :=
  min net (euros 2000 + disability +
    (if net < 1974750 ∧ otherIncome ≤ euros 6500 then (if net ≤ 1404750 then euros 6498 else euros 6498 - 114 * (net - 1404750) / 100) else 0))

/-- Reduction for those who do not qualify and earn less than 12,000 euro in all; with the reduction for wages at most 3,700 euro.
    [L:2006:35 art. 32] «Cuando la suma de las citadas rentas sea igual o inferior a 8.000 euros anuales: 1.620 euros anuales.» «1.620 euros menos el resultado de multiplicar por 0,405 la diferencia entre las citadas rentas y 8.000 euros anuales»
    «conjuntamente con la reducción prevista en el artículo 20 de esta Ley no podrá exceder de 3.700 euros» -/
def smallIncomeReduction (net allIncome workReduction : NatCents) : NatCents :=
  if allIncome < euros 12000 then
    min net (min (euros 3700 - workReduction) (euros 1620 - 405 * (allIncome - euros 8000) / 1000))
  else 0

/-- Both fade without a cliff. -/
theorem reductions_fade :
    dependentReduction 1404750 0 0 = euros 8498 ∧ dependentReduction 1974750 0 0 = euros 2000 ∧ dependentReduction 1974749 0 0 = euros 2000 + 2 ∧
    smallIncomeReduction (euros 8000) (euros 8000) 0 = euros 1620 ∧ smallIncomeReduction (euros 11999) (euros 11999) 0 = 41 := by decide

/-- FINDING: the reduction for wages swallows this one. The two together may not exceed 3,700 euro, but the one for low wages alone is up to 7,302 euro; whoever has it above 3,700 has nothing for his small business. The law does not say
    whether the wage reduction is then cut as well; here it is left whole, which is the reading more in favour of the taxpayer. -/
theorem wage_and_small_business (net all w : NatCents) (h : euros 3700 ≤ w) : smallIncomeReduction net all w = 0 := by
  unfold smallIncomeReduction
  have : euros 3700 - w = 0 := Nat.sub_eq_zero_of_le h
  simp [this]

/-- Reduction for a new business in the first year with a positive net income and the next one.
    [L:2006:35 art. 32] «podrán reducir en un 20 por ciento el rendimiento neto positivo declarado» «en el primer período impositivo en que el mismo sea positivo y en el período impositivo siguiente»
    «sin tener en consideración aquellas actividades en cuyo ejercicio se hubiera cesado sin haber llegado a obtener rendimientos netos positivos desde su inicio»
    «cuando no se hubiera ejercido actividad económica alguna en el año anterior a la fecha de inicio de la misma» «no podrá superar el importe de 100.000 euros anuales»
    «en el que más del 50 por ciento de los ingresos del mismo procedan de una persona o entidad de la que el contribuyente hubiera obtenido rendimientos del trabajo en el año anterior a la fecha de inicio de la actividad»
    `net` is taken after the other reductions of the article. `activeYearBefore` leaves out a business that ended without ever a positive net income. -/
def newBusinessReduction (net : NatCents) (directMethod activeYearBefore : Bool) (yearsSinceFirstPositive : Nat) (shareFromFormerEmployer : BasisPoints) : NatCents :=
  if directMethod && !activeYearBefore && decide (yearsSinceFirstPositive ≤ 1) && decide (shareFromFormerEmployer ≤ 5000) then applyBpsFloor (min net (euros 100000)) 2000 else 0

/-- An employee who leaves and works for the old employer as self-employed for more than half of the income has no reduction that year. -/
theorem former_employer (n : NatCents) (y s : Nat) (h : 5000 < s) : newBusinessReduction n true false y s = 0 := by
  have : ¬ s ≤ 5000 := Nat.not_le.mpr h
  simp [newBusinessReduction, this]

/-! ## Withholding -/

/-- Who pays. -/
inductive Payer where
  | entity
  /-- Includes a community of owners. -/
  | communityOfOwners
  | personInBusiness
  /-- A natural person who pays outside any business. -/
  | privatePerson
  | embassy
  deriving DecidableEq, Repr

/-- Duty to withhold. A mere agent of the payment has none.
    [L:2006:35 art. 99] «Las entidades y las personas jurídicas, incluidas las entidades en atribución de rentas, que satisfagan o abonen rentas sujetas a este impuesto, estarán obligadas a practicar retención e ingreso a cuenta»
    «los contribuyentes por este impuesto que ejerzan actividades económicas respecto a las rentas que satisfagan o abonen en el ejercicio de dichas actividades»
    «En ningún caso estarán obligadas a practicar retención o ingreso a cuenta las misiones diplomáticas u oficinas consulares en España de Estados extranjeros.»
    [RD:2007:439 art. 76] «incluidas las comunidades de propietarios» «No se considerará que una persona o entidad satisface rentas cuando se limite a efectuar una simple mediación de pago.» -/
def mustWithhold : Payer → (inTheBusiness mereAgent : Bool) → Bool
  | .entity, _, a | .communityOfOwners, _, a => !a
  | .personInBusiness, b, a => b && !a
  | .privatePerson, _, _ | .embassy, _, _ => false

/-- What is paid. -/
inductive Payment where
  /-- To directors as such; the last turnover of the company, raised to a year. -/
  | director (turnover : NatCents)
  /-- Courses, talks, and works whose rights are given away, taxed as work. `lowIncomeAuthor`: a work, with less than 15,000 euro the year before and more than 75 per cent of all work and business income, as told to the payer. -/
  | courseOrWork (lowIncomeAuthor : Bool)
  /-- Wages owed from earlier years. -/
  | arrears
  /-- Interest and dividends. -/
  | movableCapital
  /-- Fee of a professional. `newcomer`: year of start or the two after it, without professional activity in the year before the start, and told to the payer. -/
  | professional (newcomer : Bool)
  | farming (pigsOrPoultry : Bool)
  | forestry
  /-- Trades by modules that the regulation lists. -/
  | listedModules
  /-- Rent of urban immovables. -/
  | urbanRent
  | imageRights
  | intellectualProperty (advanceForSeveralYears : Bool)
  /-- Industrial property, technical assistance, movables, businesses, mines. -/
  | otherRights
  deriving DecidableEq, Repr

/-- Rate of withholding, on the whole sum without VAT.
    [L:2006:35 art. 101] «será del 35 por ciento. No obstante, en los términos que reglamentariamente se establezcan, cuando los rendimientos procedan de entidades con un importe neto de la cifra de negocios inferior a 100.000 euros, el porcentaje de
    retención e ingreso a cuenta será del 19 por ciento» «siempre que se ceda el derecho a su explotación, será del 15 por ciento» «sea inferior a 15.000 euros y represente más del 75 por ciento de la suma de los rendimientos íntegros»
    «Tratándose de atrasos que corresponda imputar a ejercicios anteriores, el porcentaje de retención e ingreso a cuenta será del 15 por ciento, salvo que resulte de aplicación los porcentajes previstos en los apartados 2 y 3 de este artículo.»
    «salvo en el caso de las actividades ganaderas de engorde de porcino y avicultura, en que se aplicará el 1 por ciento» «dicho porcentaje será del 7 por ciento cuando se trate de anticipos a cuenta derivados de la cesión de la explotación de derechos de
    autor» «cualquiera que sea su calificación, será el 24 por ciento»
    [RD:2007:439 art. 95] «el tipo de retención será del 7 por ciento en el período impositivo de inicio de actividades y en los dos siguientes, siempre y cuando no hubieran ejercido actividad profesional alguna en el año anterior a la fecha de inicio de
    las actividades» -/
def Payment.rate : Payment → BasisPoints
  | .director t => if t < euros 100000 then 1900 else 3500
  | .courseOrWork low => if low then 700 else 1500
  | .arrears => 1500
  | .movableCapital => 1900
  | .professional new => if new then 700 else 1500
  | .farming pigs => if pigs then 100 else 200
  | .forestry => 200
  | .listedModules => 100
  | .urbanRent => 1900
  | .imageRights => 2400
  | .intellectualProperty advance => if advance then 700 else 1500
  | .otherRights => 1900

/-- Rents without withholding. [RD:2007:439 art. 75] «Cuando se trate de arrendamiento de vivienda por empresas para sus empleados.» «Cuando las rentas satisfechas por el arrendatario a un mismo arrendador no superen los 900 euros anuales.»
    «no hubiese resultado cuota cero»
    [RD:2007:439 art. 100] «sobre todos los conceptos que se satisfagan al arrendador, excluido el Impuesto sobre el Valor Añadido» -/
def rentWithheld (allItemsWithoutVAT yearly : NatCents) (homeForEmployees landlordCertificate : Bool) : NatCents :=
  if homeForEmployees || landlordCertificate || decide (yearly ≤ euros 900) then 0 else applyBpsFloor allItemsWithoutVAT Payment.urbanRent.rate

/-- A company that rents a shop for 1,000 euro with 100 euro of common costs and VAT pays the landlord 891 euro and the treasury 209. -/
theorem shop : rentWithheld (euros 1100) (euros 13200) false false = euros 209 := by decide

/-- A private tenant of a home never withholds. -/
theorem private_tenant (b a : Bool) : mustWithhold .privatePerson b a = false := rfl

/-- What the person paid may set against his tax. `atFaultAlone`: nothing or too little was withheld by the fault of the payer only.
    [L:2006:35 art. 99] «Cuando la retención no se hubiera practicado o lo hubiera sido por un importe inferior al debido, por causa imputable exclusivamente al retenedor u obligado a ingresar a cuenta, el perceptor deducirá de la cuota la cantidad que debió
    ser retenida. En el caso de retribuciones legalmente establecidas que hubieran sido satisfechas por el sector público, el perceptor sólo podrá deducir las cantidades efectivamente retenidas.» -/
def creditedWithholding (due withheld : NatCents) (atFaultAlone publicPayFixedByLaw : Bool) : NatCents :=
  if atFaultAlone && !publicPayFixedByLaw then max due withheld else withheld

/-- The employer who forgets to withhold owes the tax himself: the employee keeps the credit, and the duty to pay in does not end.
    [L:2006:35 art. 99] «asumirán la obligación de efectuar el ingreso en el Tesoro, sin que el incumplimiento de aquella obligación pueda excusarles de ésta» -/
theorem employee_keeps_credit (d : NatCents) : creditedWithholding d 0 true false = d ∧ creditedWithholding d 0 true true = 0 := by
  simp [creditedWithholding]

/-- The duty to withhold is born with the payment, not with the invoice: a fee or rent that is owed but not paid has no withholding yet.
    [RD:2007:439 art. 78] «Con carácter general, la obligación de retener nacerá en el momento en que se satisfagan o abonen las rentas correspondientes.» -/
def withholdingBorn (_owed : Date) (paid : Option Date) : Option Date := paid

/-- Last day on which the payer declares and pays in what he withheld, before a holiday moves it: 20 April, July, October and January for the quarter before; for large payers and big public budgets the 20th of each month for the month before. `period`: the quarter or the month of `year`.
    [RD:2007:439 art. 108] «en los primeros veinte días naturales de los meses de abril, julio, octubre y enero, declaración de las cantidades retenidas y de los ingresos a cuenta que correspondan por el trimestre natural inmediato anterior, e ingresar su importe en el Tesoro Público» «en los veinte primeros días naturales de cada mes, en
    relación con las cantidades retenidas y los ingresos a cuenta que correspondan por el mes inmediato anterior» -/
def withholderLastDay (year : Int) (monthly : Bool) (period : Nat) : Option Date :=
  let m := if monthly then period else 3 * period
  if m = 0 ∨ 12 < m then none else some (if m = 12 then ⟨year + 1, 1, 20⟩ else ⟨year, m + 1, 20⟩)

/-- For the fourth quarter the withholder has ten days less than the self-employed person who pays for himself. -/
theorem january_of_the_withholder : withholderLastDay 2026 false 4 = some ⟨2027, 1, 20⟩ ∧ withholderLastDay 2026 true 1 = some ⟨2026, 2, 20⟩ := by decide

/-- A return without money is due if rents, fees or wages under this duty were paid but nothing had to be withheld for their size; none if nothing of the kind was paid.
    [RD:2007:439 art. 108] «presentará declaración negativa cuando, a pesar de haber satisfecho rentas sometidas a retención o ingreso a cuenta, no hubiera procedido, por razón de su cuantía, la práctica de retención o ingreso a cuenta alguno» «No procederá presentación de declaración negativa cuando no se hubieran satisfecho, en el período de declaración, rentas sometidas a retención e
    ingreso a cuenta.» -/
def withholderMustFile (paidIncomeUnderTheDuty : Bool) : Bool := paidIncomeUnderTheDuty

/-- Last day of the yearly summary of the withholder for `year`: 20 January, or 31 January if made by computer. The certificate for each person paid must be ready before the time for the income tax return opens.
    [RD:2007:439 art. 108] «deberá presentar en los primeros veinte días naturales del mes de enero una declaración anual» «el comprendido entre el 1 de enero y el 31 de enero del año siguiente al del que corresponde dicha declaración»
    «deberá ponerse a disposición del contribuyente con anterioridad a la apertura del plazo de declaración por este Impuesto» -/
def yearlySummaryLastDay (year : Int) (byComputer : Bool) : Date := ⟨year + 1, 1, if byComputer then 31 else 20⟩

/-- Family situation for the yearly pay below which nothing is withheld. -/
inductive Family where
  /-- Alone with children, with the right to the reduction for one-parent families. -/
  | aloneWithChildren
  /-- Married, and the spouse has up to 1,500 euro a year. -/
  | spouseWithoutIncome
  | other
  deriving DecidableEq, Repr

/-- Yearly pay up to which no tax is withheld from wages; not for the fixed rates above, nor where a minimum rate holds.
    [RD:2007:439 art. 81] «1.ª Contribuyente soltero, viudo, divorciado o separado legalmente. | – | 17.644 | 18.694 // 2.ª Contribuyente cuyo cónyuge no obtenga rentas superiores a 1.500 euros anuales, excluidas las exentas. | 17.197 | 18.130 | 19.262 // 3.ª
    Otras situaciones. | 15.876 | 16.342 | 16.867» «se incrementarán en 600 euros en el caso de pensiones» «y en 1.200 euros para prestaciones o subsidios por desempleo» -/
def noWithholdingUpTo : Family → (children : Nat) → Option NatCents
  | .aloneWithChildren, 0 => none
  | .aloneWithChildren, 1 => some (euros 17644)
  | .aloneWithChildren, _ => some (euros 18694)
  | .spouseWithoutIncome, 0 => some (euros 17197)
  | .spouseWithoutIncome, 1 => some (euros 18130)
  | .spouseWithoutIncome, _ => some (euros 19262)
  | .other, 0 => some (euros 15876)
  | .other, 1 => some (euros 16342)
  | .other, _ => some (euros 16867)

/-- More children never lower the limit. -/
theorem children_raise_limit (f : Family) (n : Nat) (a b : NatCents) (ha : noWithholdingUpTo f n = some a) (hb : noWithholdingUpTo f (n + 1) = some b) : a ≤ b := by
  cases f <;> match n with
  | 0 => simp [noWithholdingUpTo, euros] at ha hb <;> simp only [NatCents] at * <;> omega
  | 1 => simp [noWithholdingUpTo, euros] at ha hb <;> simp only [NatCents] at * <;> omega
  | k + 2 => simp [noWithholdingUpTo, euros] at ha hb <;> simp only [NatCents] at * <;> omega

/-! ## Quarterly payments -/

/-- Whether a professional pays each quarter. [RD:2007:439 art. 109] «si, en el año natural anterior, al menos el 70 por ciento de los ingresos de la actividad fueron objeto de retención o ingreso a cuenta» -/
def paysQuarterly (shareWithheldYearBefore : BasisPoints) : Bool := decide (shareWithheldYearBefore < 7000)

/-- From 2027 a business in the direct method, but not farming, forestry or fishing, is also freed if its last return shows a turnover under 85,000 euro (raised to a year) and a refund at least as high as the quarterly payments for it.
    [RD:2007:439@2027-01-01 art. 109] «fuera inferior a 85.000 euros anuales» «fuera negativa e igual o superior, considerado en valor absoluto, a la cuantía de los pagos fraccionados realizados en dicho período en relación con tales actividades» -/
def freedByRefund (year : Nat) (lastTurnover refund quarterlyPaid : NatCents) : Bool :=
  decide (2027 ≤ year) && decide (lastTurnover < euros 85000) && decide (0 < refund) && decide (quarterlyPaid ≤ refund)

/-- Rate of the quarterly payments in the direct method, by the year of the payment. `lastTurnover`: turnover of the last period whose return was due before the first payment, raised to a year; `none`: no such business then. Farming has its own rate of 2 per cent, modules 4 or less.
    [L:2006:35@2026-12-31 art. 101] «El 20 por ciento, cuando se trate de actividades que determinen el rendimiento neto por el método de estimación directa, en cualquiera de sus modalidades.»
    [L:2006:35@2027-01-01 art. 101] «sea inferior a 250.000 euros anuales, el porcentaje de los pagos fraccionados del ejercicio será el 19 por ciento» «no se hubiese ejercido ninguna de las actividades referidas en el párrafo anterior, el porcentaje aplicable a dichas actividades será el 19 por ciento» -/
def quarterlyRate (year : Nat) (lastTurnover : Option NatCents) : BasisPoints :=
  if 2027 ≤ year ∧ lastTurnover.getD 0 < euros 250000 then 1900 else 2000

/-- Rate that the regulation prints, also in its wording from 1 January 2027.
    [RD:2007:439@2027-01-01 art. 110] «el 20 por ciento del rendimiento neto correspondiente al período de tiempo transcurrido desde el primer día del año hasta el último día del trimestre a que se refiere el pago fraccionado» -/
def quarterlyRateOfRegulation : BasisPoints := 2000

/-- FINDING: from 2027 the law asks a small business for 19 per cent each quarter and the regulation, changed on the same day, still says 20. The law ranks higher. -/
theorem quarterly_rates_disagree : quarterlyRate 2027 (some (euros 100000)) < quarterlyRateOfRegulation ∧ quarterlyRate 2026 (some (euros 100000)) = quarterlyRateOfRegulation := by decide

/-- Payment of a quarter: the rate on the net income since January, less what was paid in the quarters before and withheld since January. Not modelled: the choice, from 2027, of a payment by the average rate of the last return for who had a refund in it. -/
def quarterlyPayment (rate : BasisPoints) (netSinceJanuary paidBefore withheldSinceJanuary : NatCents) : NatCents := applyBpsFloor netSinceJanuary rate - paidBefore - withheldSinceJanuary

/-- Last day of the payment for quarter 1 to 4 of `year`, before a holiday moves it.
    [RD:2007:439 art. 111] «Los tres primeros trimestres, entre el día 1 y el 20 de los meses de abril, julio y octubre.» «Cuarto trimestre, entre el día 1 y el 30 del mes de enero.» -/
def quarterlyDeadline (year : Int) (quarter : Nat) : Option Date := match quarter with
  | 1 => some ⟨year, 4, 20⟩
  | 2 => some ⟨year, 7, 20⟩
  | 3 => some ⟨year, 10, 20⟩
  | 4 => some ⟨year + 1, 1, 30⟩
  | _ => none

end SpanishLaw.Tax.SelfEmployment
