import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Income from work in the personal income tax

Severance pay, work abroad, expense allowances, benefits in kind, irregular income, the reduction and the deduction for low wages.

COVERS L:2006:35 17-20, 42, 43
COVERS RD:2007:439 1, 6, 9-12, 43-46, 48
LEFT OUT L:2006:35 7: the exempt incomes that do not come from an employer, apart from those in `PersonalIncomeTax`
LEFT OUT L:2006:35 17: which receipts are income from work; pension plans and collective insurance; artists and agents who run a business
LEFT OUT L:2006:35 18: capital payments of social security after two years; employer contributions that reduce the base
LEFT OUT L:2006:35 43: loans, insurance, study costs, pension contributions and shares of start-ups: valued at interest, cost, amount or last capital increase
LEFT OUT RD:2007:439 9: civil servants posted abroad, jurors, dependent sales staff who bear their own costs
LEFT OUT RD:2007:439 11: to which income the higher costs are charged when there are several jobs
LEFT OUT RD:2007:439 12: capital payments of pensions
LEFT OUT RD:2007:439 48: a discount is one more input of `benefitAtListPrice`
-/

namespace SpanishLaw.Tax.WorkIncome

open SpanishLaw.Core

/-! ## Severance pay -/

/-- A payment for the end of an employment. -/
structure Severance where
  paid : NatCents
  /-- Sum that the Workers' Statute or its regulations, or the rules on the enforcement of judgments, make compulsory for this end; 0 where they give no right to one,
      as in an end by mutual agreement. The compulsory sum for an unfair dismissal counts if it was agreed before the conciliation service or set by a judgment.
      [L:2006:35 art. 7] «No tendrán la consideración de indemnizaciones establecidas en virtud de convenio, pacto o contrato, las acordadas en el acto de conciliación ante el Servicio
      administrativo» -/
  compulsory : NatCents
  /-- Collective dismissal, or art. 52 c) of the Statute, for economic, technical, organizational or production reasons or force majeure. -/
  economicGround : Bool
  /-- Sum that the Statute sets for an unfair dismissal of this worker. -/
  unfairDismissal : NatCents
  deriving DecidableEq, Repr

/-- Cap of the exemption. [L:2006:35 art. 7] «El importe de la indemnización exenta a que se refiere esta letra tendrá como límite la cantidad de 180.000 euros.» It does not
    hold for older dismissals. [L:2006:35 art. dt-22] «no resultará de aplicación a las indemnizaciones por despidos o ceses producidos con anterioridad a 1 de agosto de 2014» -/
def severanceCap : NatCents := euros 180000

/-- [L:2006:35 art. 7] «sin que pueda considerarse como tal la establecida en virtud de convenio, pacto o contrato»
    «quedará exenta la parte de indemnización percibida que no supere los límites establecidos con carácter obligatorio en el mencionado Estatuto para el despido
    improcedente» -/
def Severance.limit (s : Severance) : NatCents :=
  min severanceCap (if s.economicGround then max s.compulsory s.unfairDismissal else s.compulsory)

/-- Whether the worker has really left. Work for the same or a linked company within three years raises a presumption that he has not, which can be rebutted. No return: true.
    [RD:2007:439 art. 1] «quedará condicionado a la real efectiva desvinculación del trabajador con la empresa. Se presumirá, salvo prueba en contrario, que no se da dicha
    desvinculación cuando en los tres años siguientes al despido o cese el trabajador vuelva a prestar servicios a la misma empresa o a otra empresa vinculada» -/
def reallyLeft (left : Date) (worksAgainFrom : Option Date) (proofOfRealEnd : Bool) : Bool :=
  match worksAgainFrom with
  | none => true
  | some d => proofOfRealEnd || decide (left.addYears 3 < d)

/-- Exempt part of the severance pay. [L:2006:35 art. 7] «Las indemnizaciones por despido o cese del trabajador, en la cuantía establecida con carácter obligatorio en el texto
    refundido de la Ley del Estatuto de los Trabajadores» -/
def Severance.exempt (s : Severance) (left : Bool) : NatCents := if left then min s.paid s.limit else 0

/-- What a contract promises above the compulsory sum is always taxed. -/
theorem contractual_excess_is_taxed (s : Severance) (h : s.economicGround = false) (l : Bool) : s.exempt l ≤ s.compulsory := by
  unfold Severance.exempt Severance.limit
  cases l <;> simp [h]
  simp only [NatCents] at *; omega

/-- A golden handshake by mutual agreement has no exempt part. -/
theorem mutual_agreement_is_taxed (p : NatCents) (l : Bool) : (⟨p, 0, false, 0⟩ : Severance).exempt l = 0 := by
  cases l <;> simp [Severance.exempt, Severance.limit]

/-- Whoever is hired again by the group within three years loses the whole exemption unless the end of the first job is proved to have been real; after three years the
    presumption is gone. -/
theorem rehired :
    (⟨euros 50000, euros 50000, false, 0⟩ : Severance).exempt (reallyLeft ⟨2024, 3, 10⟩ (some ⟨2027, 3, 10⟩) false) = 0 ∧
    (⟨euros 50000, euros 50000, false, 0⟩ : Severance).exempt (reallyLeft ⟨2024, 3, 10⟩ (some ⟨2027, 3, 11⟩) false) = euros 50000 := by decide

/-! ## Irregular income -/

/-- Part of a severance pay on which the reduction of 30 per cent is computed; `total` sums what the end of the job brings from the company and its group, whatever the period.
    [L:2006:35 art. 18] «no podrá superar el importe de 300.000 euros anuales» «cuya cuantía esté comprendida entre 700.000,01 euros y 1.000.000 de euros» «la cuantía del rendimiento
    sobre la que se aplicará la reducción no podrá superar el importe que resulte de minorar 300.000 euros en la diferencia entre la cuantía del rendimiento y 700.000 euros. Cuando
    la cuantía de tales rendimientos fuera igual o superior a 1.000.000 de euros, la cuantía de los rendimientos sobre la que se aplicará la reducción del 30 por ciento será
    cero.» -/
def reducibleSeverance (total : NatCents) : NatCents := min total (euros 300000 - (total - euros 700000))

/-- Income that remains taxable after the reduction, for a severance pay taxed in one period. -/
def taxableSeverance (total : NatCents) : NatCents := total - applyBpsFloor (reducibleSeverance total) 3000

/-- The cap has no cliff: more severance always means more taxable income, yet above 700,000 euro each euro more adds 1.30 euro to it, until a million. -/
theorem severance_reduction_fades (k : Nat) (h : k ≤ 3000) :
    taxableSeverance (euros 700000 + euros (100 * k)) = euros 610000 + euros (130 * k) := by
  unfold taxableSeverance reducibleSeverance applyBpsFloor euros
  have : min (700000 * 100 + 100 * k * 100) (300000 * 100 - (700000 * 100 + 100 * k * 100 - 700000 * 100)) = 30000000 - 10000 * k := by omega
  have h2 : (30000000 - 10000 * k) * 3000 / 10000 = 9000000 - 3000 * k := by omega
  rw [this]; simp only [NatCents, h2] at *; omega

theorem million_has_no_reduction (t : NatCents) (h : euros 1000000 ≤ t) : taxableSeverance t = t := by
  have : reducibleSeverance t = 0 := by unfold reducibleSeverance euros at *; simp only [NatCents] at *; omega
  simp [taxableSeverance, this, applyBpsFloor]

/-- Whether income with a long period of generation has the reduction. `months` of generation, for a severance those of service; `periods` in which it is paid.
    `otherReducedInLastFive`: other income of more than two years had the reduction in the five periods before.
    [L:2006:35 art. 18] «que tengan un período de generación superior a dos años» «cuando, en ambos casos, sin perjuicio de lo dispuesto en el párrafo siguiente, se imputen en un único
    período impositivo. Tratándose de rendimientos derivados de la extinción de una relación laboral, común o especial, se considerará como período de generación el número de
    años de servicio del trabajador.» «Estos rendimientos no se tendrán en cuenta a efectos de lo establecido en el párrafo siguiente. No obstante, esta reducción no resultará de
    aplicación a los rendimientos que tengan un período de generación superior a dos años cuando, en el plazo de los cinco períodos impositivos anteriores a aquél en el que resulten
    exigibles, el contribuyente hubiera obtenido otros rendimientos con período de generación superior a dos años, a los que hubiera aplicado la reducción»
    [RD:2007:439 art. 12] «en caso de que el cociente resultante de dividir el número de años de generación, computados de fecha a fecha, entre el número de períodos impositivos de
    fraccionamiento, sea superior a dos» -/
def longTermReduction (severance : Bool) (months periods : Nat) (otherReducedInLastFive : Bool) : Bool :=
  if severance then decide (0 < periods) && decide (24 * periods < months) else decide (24 < months) && periods == 1 && !otherReducedInLastFive

/-- A bonus of three years paid in two instalments of two periods loses the reduction; a severance of seven years of service paid in three keeps it. -/
theorem instalments_and_the_reduction :
    longTermReduction false 36 2 false = false ∧ longTermReduction true 84 3 true = true ∧ longTermReduction true 72 3 false = false := by decide

/-- Receipts that the regulation, exhaustively, calls irregular whatever their period.
    [RD:2007:439 art. 12] «Se consideran rendimientos del trabajo obtenidos de forma notoriamente irregular en el tiempo, exclusivamente, los siguientes»
    «Las cantidades satisfechas por la empresa a los empleados con motivo del traslado a otro centro de trabajo que excedan de los importes previstos en el artículo 9 de este
    Reglamento.» «Las cantidades satisfechas en compensación o reparación de complementos salariales, pensiones o anualidades de duración indefinida o por la modificación de las
    condiciones de trabajo.» «Cantidades satisfechas por la empresa a los trabajadores por la resolución de mutuo acuerdo de la relación laboral.»
    «únicamente será de aplicación cuando se imputen en único período impositivo» -/
inductive Irregular where
  | transferAboveExemptAmounts | nonInvalidatingInjury | permanentIncapacityFromEmployer | deathBenefit | compensationForLostSupplement
  | endByMutualAgreement | prizeNotExempt
  deriving DecidableEq, Repr

/-! ## Net income -/

/-- What makes the lump sum for other costs larger. -/
structure WorkerFacts where
  /-- An unemployed person registered at the office took a job that made him move to another municipality, in this period or the one before. -/
  movedForJob : Bool
  /-- Disabled and an active worker. -/
  disabledActive : Bool
  /-- And needs help or has reduced mobility, or a degree of at least 65 per cent. -/
  severe : Bool
  deriving DecidableEq, Repr

/- By the note of the BOE the Supreme Court (16 November 2011) annulled words of paragraph 3 of art. 11 of the regulation; the wording of 2015 quoted below has no paragraph 3, so nothing quoted is annulled. -/
/-- [L:2006:35 art. 19] «En concepto de otros gastos distintos de los anteriores, 2.000 euros anuales.» «en el periodo impositivo en el que se produzca el cambio de residencia y en el
    siguiente, en 2.000 euros anuales adicionales» «se incrementará dicha cuantía en 3.500 euros anuales. Dicho incremento será de 7.750 euros anuales, para las personas con
    discapacidad que siendo trabajadores activos acrediten necesitar ayuda de terceras personas o movilidad reducida, o un grado de discapacidad igual o superior al 65 por ciento.»
    [RD:2007:439 art. 11] «los contribuyentes desempleados e inscritos en una oficina de empleo que acepten un puesto de trabajo situado en un municipio distinto al de su residencia
    habitual, siempre que el nuevo puesto de trabajo exija el cambio de dicha residencia» -/
def otherCosts (w : WorkerFacts) : NatCents :=
  euros 2000 + (if w.movedForJob then euros 2000 else 0) + (if w.disabledActive then (if w.severe then euros 7750 else euros 3500) else 0)

/-- Costs that are deducted before the lump sum.
    [L:2006:35 art. 19] «Las cotizaciones a la Seguridad Social o a mutualidades generales obligatorias de funcionarios.» «con el límite de 300 euros anuales»
    [RD:2007:439 art. 10] «serán deducibles las cuotas satisfechas a sindicatos» «con el límite de 500 euros anuales» -/
def ownCosts (socialSecurity union professionalBody litigationWithEmployer : NatCents) (membershipCompulsory : Bool) : NatCents :=
  socialSecurity + union + (if membershipCompulsory then min professionalBody (euros 500) else 0) + min litigationWithEmployer (euros 300)

/-- Reduction for low income from work; `net` is taken before the lump sum, `otherIncome` is all taxable income that is not from work.
    [L:2006:35 art. 20] «Los contribuyentes con rendimientos netos del trabajo inferiores a 19.747,5 euros siempre que no tengan rentas, excluidas las exentas, distintas de las del
    trabajo superiores a 6.500 euros»
    «Contribuyentes con rendimientos netos del trabajo iguales o inferiores a 14.852 euros: 7.302 euros anuales.»
    «7.302 euros menos el resultado de multiplicar por 1,75 la diferencia entre el rendimiento del trabajo y 14.852 euros anuales»
    «2.364,34 euros menos el resultado de multiplicar por 1,14 la diferencia entre el rendimiento del trabajo y 17.673,52 euros anuales» -/
def lowIncomeReduction (net otherIncome : NatCents) : NatCents :=
  if otherIncome ≤ euros 6500 ∧ net < 1974750 then
    if net ≤ euros 14852 then euros 7302
    else if net ≤ 1767352 then euros 7302 - 175 * (net - euros 14852) / 100
    else 236434 - 114 * (net - 1767352) / 100
  else 0

/-- What is left to tax: gross, less own costs, less the lump sum up to what is left, less the reduction, never below nothing.
    [L:2006:35 art. 19] «tendrán como límite el rendimiento íntegro del trabajo una vez minorado por el resto de gastos deducibles»
    [L:2006:35 art. 20] «el rendimiento neto del trabajo será el resultante de minorar el rendimiento íntegro en los gastos previstos en las letras a), b), c), d) y e) del artículo 19.2 de
    esta Ley» «el saldo resultante no podrá ser negativo» -/
def taxableWork (gross own other otherIncome : NatCents) : NatCents := gross - own - other - lowIncomeReduction (gross - own) otherIncome

/-- The reduction never falls faster than 1.75 euro a euro and joins at both steps: who earns more has more to tax, and nothing is lost at a step. -/
theorem reduction_is_continuous (o : NatCents) (h : o ≤ euros 6500) :
    lowIncomeReduction (euros 14852) o = euros 7302 ∧ lowIncomeReduction 1767352 o = 236434 ∧ lowIncomeReduction 1767353 o = 236433 ∧
    lowIncomeReduction 1974749 o = 2 ∧ lowIncomeReduction 1974750 o = 0 := by
  simp only [euros] at h
  simp [lowIncomeReduction, euros, h]

theorem reduction_antitone (o : NatCents) {x y : NatCents} (h : x ≤ y) : lowIncomeReduction y o ≤ lowIncomeReduction x o := by
  unfold lowIncomeReduction euros
  simp only [NatCents] at *
  repeat' split
  all_goals omega

/-- In the first descending step one hundred euro more of wage add 275 euro to the taxable income: with a rate of 19 per cent (both halves) more than half of the rise. -/
theorem hidden_rate (o : NatCents) (h : o ≤ euros 6500) :
    taxableWork (euros 16100) 0 (euros 2000) o = taxableWork (euros 16000) 0 (euros 2000) o + euros 275 := by
  simp only [euros] at h
  simp [taxableWork, lowIncomeReduction, euros, h]

/-- FINDING: a cliff at 6,500 euro of other income. One cent more of rent or interest takes away the whole reduction, up to 7,302 euro, at once; nothing fades it out, though the
    reduction does fade out with the wage. -/
theorem other_income_cliff :
    taxableWork (euros 14000) 0 (euros 2000) (euros 6500) = euros 4698 ∧ taxableWork (euros 14000) 0 (euros 2000) (euros 6500 + 1) = euros 12000 := by decide

/-- Deduction from the tax for low wages, for effective work in an employment or as a public servant. The amounts are those of 2026; from 1 January 2027 a new wording applies, given
    by `lowWageDeduction2027`. The cap by the share of the gross tax is `share`.
    [L:2006:35 art. da-61] «inferiores a 20.048,45 euros anuales, siempre que no tengan rentas, excluidas las exentas, distintas de las del trabajo antes referidas, superiores a 6.500
    euros» «cuando los rendimientos íntegros del trabajo a los que se refiere este apartado sean iguales o inferiores a 17.094 euros anuales: 590,89 euros anuales»
    «590,89 euros menos el resultado de multiplicar por 0,2 la diferencia entre los rendimientos íntegros del trabajo y 17.094 euros anuales»
    «El importe de la deducción no podrá exceder de la parte de la suma de las cuotas íntegras estatal y autonómica que proporcionalmente corresponda a los rendimientos netos del
    trabajo» -/
def fadingDeduction (full start end_ : NatCents) (gross otherIncome share : NatCents) : NatCents :=
  if otherIncome ≤ euros 6500 ∧ gross < end_ then min share (full - 20 * (gross - start) / 100) else 0

def lowWageDeduction2026 := fadingDeduction 59089 (euros 17094) 2004845

/-- The wording in force from 1 January 2027: 1,033.58 euro up to 18,004 euro of gross wage, fading out at 23,171.89 euro.
    [L:2006:35@2027-01-01 art. da-61] «inferiores a 23.171,89 euros anuales» «sean iguales o inferiores a 18.004 euros anuales: 1.033,58 euros anuales» «1.033,58 euros menos el resultado de multiplicar por 0,2 la diferencia entre los rendimientos íntegros del trabajo y 18.004 euros
    anuales» -/
def lowWageDeduction2027 := fadingDeduction 103358 (euros 18004) 2317189

/-- Both wordings fade to nothing at their upper limit, so they leave no cliff there; the cliff is again at the 6,500 euro of other income. -/
theorem deduction_ends_at_zero (s : NatCents) :
    lowWageDeduction2026 2004844 0 s ≤ 1 ∧ lowWageDeduction2027 2317188 0 s ≤ 1 ∧
    lowWageDeduction2026 (euros 17094) (euros 6500 + 1) s = 0 := by
  have a : min s 1 ≤ 1 := Nat.min_le_right _ _
  simp [lowWageDeduction2026, lowWageDeduction2027, fadingDeduction, euros]
  exact a

/-! ## Work abroad -/

/-- Conditions of the exemption for work done abroad.
    [L:2006:35 art. 7] «Que dichos trabajos se realicen para una empresa o entidad no residente en España o un establecimiento permanente radicado en el extranjero»
    «Que en el territorio en que se realicen los trabajos se aplique un impuesto de naturaleza idéntica o análoga a la de este impuesto y no se trate de un país o territorio considerado como
    paraíso fiscal. Se considerará cumplido este requisito cuando el país o territorio en el que se realicen los trabajos tenga suscrito con España un convenio para evitar la doble
    imposición internacional que contenga cláusula de intercambio de información.»
    [RD:2007:439 art. 6] «cuando la entidad destinataria de los trabajos esté vinculada con la entidad empleadora» «porque el citado servicio produzca o pueda producir una ventaja o utilidad a la
    entidad destinataria» -/
structure WorkAbroad where
  physicallyAbroad : Bool
  forNonResidentOrForeignBranch : Bool
  linkedToEmployer : Bool
  /-- The service brings or can bring an advantage to the linked recipient. -/
  advantageForRecipient : Finding
  similarTax : Bool
  taxHaven : Bool
  treatyWithExchangeOfInformation : Bool
  /-- The worker chose the rule on excess pay of employees posted abroad instead. -/
  choseExcessRegime : Bool
  deriving DecidableEq, Repr

/-- `none` while the advantage for a linked recipient is not assessed. -/
def WorkAbroad.qualifies (w : WorkAbroad) : Option Bool :=
  if !w.physicallyAbroad || !w.forNonResidentOrForeignBranch || w.choseExcessRegime ||
     !(w.treatyWithExchangeOfInformation || (w.similarTax && !w.taxHaven)) then some false
  else if w.linkedToEmployer then w.advantageForRecipient.decide true false else some true

/-- Exempt sum: the days abroad out of the days of the year, plus the pay specific to the posting, up to the cap.
    [L:2006:35 art. 7] «con el límite máximo de 60.100 euros anuales»
    [RD:2007:439 art. 6] «al margen de las retribuciones específicas correspondientes a los citados trabajos, se aplicará un criterio de reparto proporcional teniendo en cuenta el número total de
    días del año»
    «Esta exención será incompatible, para los contribuyentes destinados en el extranjero, con el régimen de excesos excluidos de tributación» -/
def exemptAbroad (yearlyPay specificPay : NatCents) (daysAbroad daysOfYear : Nat) : NatCents :=
  min (euros 60100) (yearlyPay * daysAbroad / daysOfYear + specificPay)

/-- 73 days abroad out of 365 of a salary of 80,000 euro: a fifth of it. Without pay that is specific to the work abroad nobody reaches the cap who earns less in the whole year. -/
theorem fifth_of_a_year : exemptAbroad (euros 80000) 0 73 365 = euros 16000 := by decide

/-! ## Travel and meal allowances -/

/-- Where the trip goes. -/
inductive Trip where
  | spain | abroad
  deriving DecidableEq, Repr

/-- Untaxed meal allowance for a day.
    [RD:2007:439 art. 9] «Por gastos de manutención, 53,34 euros diarios, si corresponden a desplazamiento dentro del territorio español, o 91,35 euros diarios, si corresponden a desplazamientos a
    territorio extranjero.» «las asignaciones para gastos de manutención que no excedan de 26,67 ó 48,08 euros diarios»
    «las cuantías que no excedan de 36,06 euros diarios, si corresponden a desplazamiento dentro del territorio español, o 66,11 euros diarios si corresponden a desplazamiento a territorio
    extranjero» -/
def mealAllowance (night flightCrew : Bool) : Trip → NatCents
  | .spain => if night then 5334 else if flightCrew then 3606 else 2667
  | .abroad => if night then 9135 else if flightCrew then 6611 else 4808

/-- Whether an allowance for meals and lodging can be untaxed at all. `months` is the length of the continuous stay in the same place; holidays and illness are not taken off.
    [RD:2007:439 art. 9] «devengadas por gastos en municipio distinto del lugar del trabajo habitual del perceptor y del que constituya su residencia. Salvo en los casos previstos en la letra b)
    siguiente, cuando se trate de desplazamiento y permanencia por un período continuado superior a nueve meses, no se exceptuarán de gravamen dichas asignaciones.»
    «el pagador deberá acreditar el día y lugar del desplazamiento, así como su razón o motivo» -/
def tripCounts (municipalityOfWork municipalityOfResidence : Bool) (start end_ : Date) (payerProvesTrip : Bool) : Bool :=
  !municipalityOfWork && !municipalityOfResidence && decide (end_ ≤ start.addMonths 9) && payerProvesTrip

/-- Taxed part of a daily meal allowance.
    [RD:2007:439 art. 9] «Las asignaciones para gastos de locomoción, manutención y estancia que excedan de los límites previstos en este artículo estarán sujetas a gravamen.» -/
def taxedMeals (paidPerDay : NatCents) (days : Nat) (night flightCrew counts : Bool) (t : Trip) : NatCents :=
  if counts then days * (paidPerDay - mealAllowance night flightCrew t) else days * paidPerDay

/-- FINDING: the day after nine months costs all the days before. The rule taxes the allowances of a stay that lasts longer than nine months, not those of the days after it: with
    50 euro a day for 270 nights nothing is taxed if the stay ends in time, and 13,500 euro if it goes on. -/
theorem nine_months_cliff :
    taxedMeals 5000 270 true false (tripCounts false false ⟨2026, 1, 1⟩ ⟨2026, 10, 1⟩ true) .spain = 0 ∧
    taxedMeals 5000 270 true false (tripCounts false false ⟨2026, 1, 1⟩ ⟨2026, 10, 2⟩ true) .spain = euros 13500 := by decide

/-- Untaxed payment for the use of the worker's own car, plus tolls and parking that are proved. The article says 19 cents and lets the minister revise it. `revisedRate`, in cents a kilometre,
    is the figure of a ministerial order in force on the day of the trip, and `none` without one. The note of the BOE says that Orden HFP/792/2023 revised it from 17 July 2023; the text of that order is not among the consolidated acts, so the figure is an input.
    [RD:2007:439 art. 9] «En otro caso, la cantidad que resulte de computar 0,19 euros por kilómetro recorrido, siempre que se justifique la realidad del desplazamiento, más los gastos de peaje y
    aparcamiento que se justifiquen.» «Las cuantías exceptuadas de gravamen en este artículo serán susceptibles de revisión por el Ministro de Economía y Hacienda» -/
def mileageRate (revisedRate : Option Nat) : Nat := revisedRate.getD 19

def untaxedMileage (revisedRate : Option Nat) (kilometres : Nat) (tollsAndParking : NatCents) (tripProved : Bool) : NatCents :=
  if tripProved then mileageRate revisedRate * kilometres + tollsAndParking else 0

/-- [RD:2007:439 art. 9] «A efectos de lo previsto en el artículo 17.1.d) de la Ley del Impuesto, quedarán exceptuadas de gravamen» «siempre que dicho traslado exija el cambio de residencia y correspondan,
    exclusivamente, a gastos de locomoción y manutención del contribuyente y de sus familiares durante el traslado y a gastos de traslado de su mobiliario y enseres» -/
def untaxedRemoval (requiresNewHome : Bool) (travelMealsAndFurniture : NatCents) : NatCents := if requiresNewHome then travelMealsAndFurniture else 0

/-! ## Benefits in kind -/

/-- Exempt part of a day's meal voucher or card.
    [RD:2007:439 art. 45] «La cuantía de las fórmulas indirectas no podrá superar 11 euros diarios. Si la cuantía diaria fuese superior, existirá retribución en especie por el exceso.»
    «Que la prestación del servicio tenga lugar durante días hábiles para el empleado o trabajador.»
    «no tenga lugar durante los días que el empleado o trabajador devengue dietas por manutención exceptuadas de gravamen»
    «Serán intransmisibles y la cuantía no consumida en un día no podrá acumularse a otro día.» «No podrá obtenerse, ni de la empresa ni de tercero, el reembolso de su importe.» -/
structure MealVoucher where
  perDay : NatCents
  workingDay : Bool
  /-- The day has an untaxed meal allowance. -/
  mealAllowanceSameDay : Bool
  /-- Numbered, in the worker's name, with the issuing company, and listed by it. -/
  nominative : Bool
  transferable : Bool
  carriesOver : Bool
  refundable : Bool
  /-- Usable only in restaurants and the like. -/
  onlyRestaurants : Bool
  deriving DecidableEq, Repr

def MealVoucher.exempt (v : MealVoucher) : NatCents :=
  if v.workingDay && !v.mealAllowanceSameDay && v.nominative && !v.transferable && !v.carriesOver && !v.refundable && v.onlyRestaurants then min v.perDay (euros 11) else 0

/-- Too high an amount costs the excess; a wrong form costs everything. -/
theorem form_matters_more_than_amount :
    (⟨euros 15, true, false, true, false, false, false, true⟩ : MealVoucher).exempt = euros 11 ∧
    (⟨euros 11, true, false, true, false, true, false, true⟩ : MealVoucher).exempt = 0 := by decide

/-- Exempt health insurance premiums: `persons` are the worker, spouse and descendants who are covered, each with the premium and whether disabled.
    [L:2006:35 art. 42] «Que las primas o cuotas satisfechas no excedan de 500 euros anuales por cada una de las personas señaladas en el párrafo anterior o de 1.500 euros para cada una de ellas con
    discapacidad. El exceso sobre dicha cuantía constituirá retribución en especie.»
    [RD:2007:439 art. 46] «Que la cobertura de enfermedad alcance al propio trabajador, pudiendo además alcanzar a su cónyuge y descendientes.» -/
def exemptHealthInsurance (workerCovered : Bool) (persons : List (NatCents × Bool)) : NatCents :=
  if workerCovered then persons.foldr (fun p acc => min p.1 (if p.2 then euros 1500 else euros 500) + acc) 0 else 0

/-- Exempt transport to work: paid to the public transport company, or by a card that only buys tickets.
    [L:2006:35 art. 42] «con el límite de 1.500 euros anuales para cada trabajador»
    [RD:2007:439 art. 46-bis] «La cantidad que se pueda abonar con las mismas no podrá exceder de 136,36 euros mensuales por trabajador, con el límite de 1.500 euros anuales.»
    «existirá retribución en especie por la totalidad de las cuantías puestas a disposición del trabajador. No obstante, en caso de incumplimiento de los límites señalados en el número 2.º del
    apartado 1 anterior, únicamente existirá retribución en especie por el exceso» -/
def exemptTransport (byCard cardValid : Bool) (months : List NatCents) : NatCents :=
  if byCard then (if cardValid then min (euros 1500) ((months.map (min 13636)).foldr (· + ·) 0) else 0)
  else min (euros 1500) (months.foldr (· + ·) 0)

/-- The monthly limit of a card allows eleven months of the yearly limit, not twelve; a worker with 130 euro a month reaches the yearly one. -/
theorem card_limits : exemptTransport true true (List.replicate 11 13636) = 149996 ∧ exemptTransport true true (List.replicate 12 13000) = euros 1500 := by decide

/-- A grant of shares to employees. -/
structure ShareGrant where
  value : NatCents
  startup : Bool
  /-- Same offer to all workers; a minimum length of service that is the same for all does no harm. -/
  sameOfferForAll : Bool
  /-- For a start-up: made within the general pay policy and for the participation of the workers. -/
  generalPayPolicy : Bool
  /-- Share of the worker with spouse and relatives up to the second degree, in basis points. -/
  familyShare : BasisPoints
  heldThreeYears : Bool
  deriving DecidableEq, Repr

/-- Exempt part of the shares given in a year.
    [L:2006:35 art. 42] «en la parte que no exceda, para el conjunto de las entregadas a cada trabajador, de 12.000 euros anuales, siempre que la oferta se realice en las mismas condiciones para todos los
    trabajadores de la empresa, grupo o subgrupos de empresa» «La exención prevista en el párrafo anterior será de 50.000 euros anuales en el caso de entrega de acciones o participaciones concedidas a los
    trabajadores de una empresa emergente»
    [RD:2007:439 art. 43] «no tengan una participación, directa o indirecta, en la sociedad en la que prestan sus servicios o en cualquier otra del grupo, superior al 5 por ciento»
    «Que los títulos se mantengan, al menos, durante tres años.» «No obstante, no se entenderá incumplido este requisito cuando para recibir las acciones o participaciones se exija a los trabajadores una
    antigüedad mínima, que deberá ser la misma para todos ellos» -/
def ShareGrant.exempt (g : ShareGrant) : NatCents :=
  if (if g.startup then g.generalPayPolicy else g.sameOfferForAll) && decide (g.familyShare ≤ 500) && g.heldThreeYears then
    min g.value (if g.startup then euros 50000 else euros 12000) else 0

/-- Shares only for the managers are taxed in full, except in a start-up. -/
theorem managers_only (v : NatCents) (f : BasisPoints) (h : Bool) :
    (⟨v, false, false, true, f, h⟩ : ShareGrant).exempt = 0 ∧ (⟨euros 50000, true, false, true, 100, true⟩ : ShareGrant).exempt = euros 50000 := by
  constructor
  · simp [ShareGrant.exempt]
  · decide

/-- Value of the free use of a home that belongs to the employer. `otherPay` is the rest of the pay. `recentValue`: the cadastral values of the municipality were revised by a general procedure and came into force in
    this period or the ten before.
    [L:2006:35 art. 43] «En el caso de utilización de una vivienda que sea propiedad del pagador, el 10 por ciento del valor catastral.» «el 5 por ciento del valor catastral»
    «La valoración resultante no podrá exceder del 10 por ciento de las restantes contraprestaciones del trabajo.» -/
def homeValue (cadastral : NatCents) (recentValue : Bool) (otherPay : NatCents) : NatCents :=
  min (applyBpsFloor cadastral (if recentValue then 500 else 1000)) (applyBpsFloor otherPay 1000)

/-- Value of the free use of a home that the employer rents: the cost, and never less than the value above.
    [L:2006:35 art. 43] «La utilización de una vivienda que no sea propiedad del pagador. La valoración resultante no podrá ser inferior a la que hubiera correspondido de haber aplicado lo dispuesto en la letra a)» -/
def rentedHomeValue (costToEmployer cadastral : NatCents) (recentValue : Bool) (otherPay : NatCents) : NatCents :=
  max costToEmployer (homeValue cadastral recentValue otherPay)

/-- FINDING: the same home is taxed otherwise by who owns it. In the employer's own home the benefit is at most a tenth of the rest of the pay; if the employer rents it, the whole rent is income. Here a wage of 30,000 euro
    and a home worth 12,000 euro a year with a cadastral value of 100,000 euro. -/
theorem owned_or_rented :
    homeValue (euros 100000) true (euros 30000) = euros 3000 ∧ rentedHomeValue (euros 12000) (euros 100000) true (euros 30000) = euros 12000 := by decide

/-- How clean the car is. -/
inductive Car where
  /-- Battery, extended range, or plug-in hybrid with at least 15 km of range and a value up to 40,000 euro. -/
  | electric
  /-- Euro 6, up to 120 g of carbon dioxide a kilometre, hybrid or gas, new value before tax up to 35,000 euro. -/
  | hybridOrGas
  /-- Euro 6, up to 120 g, new value before tax up to 25,000 euro. -/
  | lowEmission
  | other
  deriving DecidableEq, Repr

/-- [RD:2007:439 art. 48-bis] «se reducirá en un 15 por ciento» «sus emisiones oficiales de CO2 no sean superiores a 120 g/km» «Dicha reducción será del 20 por ciento cuando, adicionalmente, se trate de vehículos híbridos»
    «La reducción será del 30 por ciento cuando se trate de cualquiera de las siguientes categorías de vehículos» -/
def Car.reduction : Car → BasisPoints
  | .electric => 3000
  | .hybridOrGas => 2000
  | .lowEmission => 1500
  | .other => 0

/-- Taxed value of a company car for a year. `cost` is the cost with taxes, or the market value of a new one if the employer does not own it; `privateShare` is the part of the use that is private, in basis points, a
    question of fact that the article does not settle.
    [L:2006:35 art. 43] «En el supuesto de uso, el 20 por ciento anual del coste a que se refiere el párrafo anterior. En caso de que el vehículo no sea propiedad del pagador, dicho porcentaje se aplicará sobre el valor de
    mercado que correspondería al vehículo si fuese nuevo.»
    [L:2006:35 art. 42] «Constituyen rentas en especie la utilización, consumo u obtención, para fines particulares, de bienes, derechos o servicios» -/
def carValue (cost : NatCents) (privateShare : BasisPoints) (c : Car) : NatCents :=
  applyBpsFloor (applyBpsFloor (applyBpsFloor cost 2000) (10000 - c.reduction)) privateShare

theorem company_car : carValue (euros 40000) 10000 .electric = euros 5600 ∧ carValue (euros 40000) 5000 .other = euros 4000 := by decide

/-- A company that sells what it gives: the price to the public less the ordinary discounts.
    [L:2006:35 art. 43] «No obstante lo previsto en los párrafos anteriores, cuando el rendimiento de trabajo en especie sea satisfecho por empresas que tengan como actividad habitual la realización de las actividades que dan lugar al
    mismo, la valoración no podrá ser inferior al precio ofertado al público del bien, derecho o servicio de que se trate.» «no excedan del 15 por ciento ni de 1.000 euros anuales» -/
def benefitAtListPrice (list paidByWorker : NatCents) : NatCents :=
  let discount := min (applyBpsFloor list 1500) (euros 1000)
  list - discount - paidByWorker

/-- A staff price that is up to 15 per cent under the list price, and up to 1,000 euro a year, is no benefit. -/
theorem staff_discount :
    benefitAtListPrice (euros 6000) (euros 5100) = 0 ∧ benefitAtListPrice (euros 10000) (euros 8500) = euros 500 := by decide

/-- A sum of money with which the worker buys the thing himself is money, so no exemption for benefits in kind covers it.
    [L:2006:35 art. 42] «Cuando el pagador de las rentas entregue al contribuyente importes en metálico para que éste adquiera los bienes, derechos o servicios, la renta tendrá la consideración de dineraria.» -/
def exemptInKind (paidInCash : Bool) (exemptAmount : NatCents) : NatCents := if paidInCash then 0 else exemptAmount

/-- Training is no income if the job or its duties require it, even if others pay or give it.
    [RD:2007:439 art. 44] «cuando vengan exigidos por el desarrollo de sus actividades o las características de los puestos de trabajo» «siempre que el empleador autorice tal participación» -/
def trainingIsPay (requiredByJob arrangedOrAuthorizedByEmployer : Bool) : Bool := !(requiredByJob && arrangedOrAuthorizedByEmployer)

end SpanishLaw.Tax.WorkIncome
