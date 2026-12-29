import SpanishLaw.Labour.DomesticWork
import SpanishLaw.Labour.Unemployment

/-!
# Household employees: contributions, rebates, sickness, unemployment

The special system for household employees (*Sistema Especial para Empleados de Hogar*) inside the general scheme of social security, with the amounts of 2026. The contract, its pay, its end and safety at work are in `DomesticWork`;
the benefits themselves in `Unemployment`.

COVERS RDLEG:2015:8 250, 251, dt-16
COVERS RDL:2022:16 da-1, da-2, dt-1, dt-2, dt-3, df-7
COVERS BOE-A-2026-7296 15, 16, 35
LEFT OUT RDLEG:2015:8 250: staff of firms that clean and care in homes; they are in the ordinary system
LEFT OUT RDLEG:2015:8 dt-16: scales of the years before 2024, part-time coefficients and pensions for them
LEFT OUT RDL:2022:16 da-1: who pays for the rebates; other rebates for violence, disability and substitutes
LEFT OUT RDL:2022:16 da-2: bank data to be sent in January 2023
LEFT OUT RDL:2022:16 dt-2: rates of the last three months of 2022
LEFT OUT RDL:2022:16 df-7: entry into force of parts that only amend other acts
LEFT OUT RDL:2022:16 dt-1: the later dates of df-7 for parts of the act
LEFT OUT RD:1985:505 19: other cases of the fund; see `WageGuarantee`
LEFT OUT RDL:2023:1 da-3-bis: civil servants as employers, expired and renewed certificates of large family
LEFT OUT RDLEG:2015:8 127-bis: seamen; the shares of later years
LEFT OUT RDLEG:2015:8 251: liability of the employer for benefits after an accident at work, where article 167 does not hold
LEFT OUT RDLEG:2015:8 da-46: least and highest benefit
LEFT OUT RDLEG:2015:8 da-61: rates of other activities
LEFT OUT RD:1996:84 43: other groups
LEFT OUT BOE-A-2026-7296 2: least base in the ordinary system
LEFT OUT RDLEG:2015:8 267: cases of others; see `Unemployment`
LEFT OUT RDL:2023:1 8: exclusion from aid by a criminal court or for infringements, and how long a certificate of paid taxes is good
LEFT OUT RDL:2026:5 1-31, 33-46: only the household employees are taken from the act on the floods of February 2026
LEFT OUT RDL:2024:7 45: the same benefit after the floods of October 2024
-/

namespace SpanishLaw.Labour.HouseholdEmployees

open SpanishLaw.Core

/-! ## Base and rates -/

/-- Monthly base for one employment, from the pay of the month with its share of the extra payments. The act wanted the real pay as the base from 2024 on, but that rule is suspended and the scale goes on.
    [RDL:2023:8 art. dt-8] «Se suspende lo establecido en el apartado 1.a) 4.º de la disposición transitoria decimosexta del texto refundido de la Ley General de la Seguridad Social»
    [BOE-A-2026-7296 art. 15] «en función de la retribución percibida por las y los empleados de hogar por cada relación laboral. Tramo | Retribución mensual – Euros/mes | Base de cotización – Euros/mes // 1.º | | | Hasta | 329,00 | 306,00 // 2.º
    | Desde | 329,01 | Hasta | 510,00 | 436,00 // 3.º | Desde | 510,01 | Hasta | 693,00 | 602,00 // 4.º | Desde | 693,01 | Hasta | 877,00 | 785,00 // 5.º | Desde | 877,01 | Hasta | 1.061,00 | 970,00 // 6.º | Desde | 1.061,01 | Hasta |
    1.242,00 | 1.151,00 // 7.º | Desde | 1.242,01 | Hasta | 1.424,40 | 1.424,40 // 8.º | Desde | 1.424,41 | | | Retribución mensual» «el importe percibido mensualmente deberá ser incrementado, conforme a lo establecido en el artículo
    147.1 del texto refundido de la Ley General de la Seguridad Social, con la parte proporcional de las pagas extraordinarias que tenga derecho a percibir el empleado»
    [BOE-A-2026-7296 art. 2] «El tope máximo de la base de cotización al Régimen General de la Seguridad Social será, desde el 1 de enero de 2026, de 5.101,20 euros mensuales» -/
def base2026 (pay : NatCents) : NatCents :=
  if pay ≤ 32900 then 30600 else if pay ≤ 51000 then 43600 else if pay ≤ 69300 then 60200 else if pay ≤ 87700 then 78500
  else if pay ≤ 106100 then 97000 else if pay ≤ 124200 then 115100 else if pay ≤ 142440 then 142440 else min pay 510120

/-- Monthly pay with extra payments spread over twelve months. -/
def withExtras (monthly : NatCents) (extrasAYear : Nat) : NatCents := monthly + monthly * extrasAYear / 12

/-- The minimum wage for a full week, with its two extra payments, falls ten cents into the last bracket, where the base is the pay. -/
theorem minimum_wage_in_last_bracket : withExtras (euros 1221) 2 = 142450 ∧ base2026 142450 = 142450 := by decide

/-- How the work was agreed, as far as the social security treasury knows. -/
inductive Agreement where
  /-- Full time, or 160 hours a month or 40 a week. -/
  | fullTime
  /-- Paid by the month for fewer hours; also when the treasury was not told how the pay was agreed. -/
  | partTimeByMonth (weeklyHours : Nat)
  /-- Living out, with a pay by the hour that includes everything. -/
  | byTheHour (hoursAMonth : Nat)
  deriving DecidableEq, Repr

/-- Least base the treasury works with, whatever pay it was told. `month`: the monthly minimum wage with its share of the extra payments the employee is entitled to; `hour`: the minimum wage by the hour. Reading adopted: part of a full week of 40 hours.
    [BOE-A-2026-7296 art. 15] «no podrá ser inferior a la prevista en el tramo en el que se encuentre incluida la retribución equivalente al salario mínimo interprofesional mensual vigente, incrementado con la parte proporcional de las pagas extraordinarias que tenga
    derecho a percibir el empleado» «en proporción a la jornada pactada en el contrato» «la retribución que resulte de multiplicar el salario mínimo por hora vigente por el número de horas mensuales de trabajo» «se considerará, a los efectos establecidos en este
    apartado, que la retribución pactada es mensual, sin perjuicio de que los empleadores puedan probar» -/
def leastBase (month hour : NatCents) : Agreement → NatCents
  | .fullTime => base2026 month
  | .partTimeByMonth h => base2026 (month * h / 40)
  | .byTheHour h => base2026 (hour * h)

/-- A full-time employee declared at 900 euros a month is charged on 1,424.50 all the same; for half the week the least base is 785. -/
theorem least_base_example : base2026 (euros 900) = euros 970 ∧ leastBase 142450 0 .fullTime = 142450 ∧ leastBase 142450 0 (.partTimeByMonth 20) = euros 785 := by decide

theorem base_mono {a b : NatCents} (h : a ≤ b) (_k : b ≤ 510120) : base2026 a ≤ base2026 b := by
  unfold base2026; dsimp only [NatCents] at *; repeat' split
  all_goals omega

/-- FINDING: the scale is a staircase, and up to its seventh step it can ask for contributions on more than the pay. For 100 euros a month the base is 306, and one cent above 1,242.00 raises it by 273.40 euros. Two jobs of 300 euros each are
    charged on 612 euros, one of 600 on 602. -/
theorem staircase : base2026 (euros 100) = euros 306 ∧ base2026 124201 - base2026 124200 = 27340 ∧ 2 * base2026 (euros 300) = euros 612 ∧ base2026 (euros 600) = euros 602 := by decide

/-- One contribution, in basis points of the base. -/
structure Rate where
  employer : BasisPoints
  employee : BasisPoints
  deriving DecidableEq, Repr

inductive Risk where
  | common | occupational | unemployment | wageGuarantee | equityMechanism
  deriving DecidableEq, Repr

/-- [BOE-A-2026-7296 art. 15] «será el 28,30 por ciento, siendo el 23,60 por ciento a cargo del empleador y el 4,70 por ciento a cargo del empleado» «siendo la cuota resultante a cargo exclusivo del empleador»
    [BOE-A-2026-7296 art. 16] «del que el 0,75 por ciento será a cargo del empleador y el 0,15 por ciento, a cargo de la persona trabajadora»
    [BOE-A-2026-7296 art. 35] «Contratación de duración indefinida, será el 7,05 por ciento, del que el 5,50 por ciento será a cargo del empleador y el 1,55 por ciento, a cargo del empleado.» «Contratación de duración determinada, será el 8,30 por
    ciento, del que el 6,70 por ciento será a cargo del empleador y el 1, 60 por ciento, a cargo del empleado.» «el 0,20 por ciento, que será a cargo exclusivo del empleador»
    [RDLEG:2015:8 art. da-61] «97 | Actividades de los hogares como empleadores de personal doméstico. | 0,80 | 0,70 | 1,50» -/
def Risk.rate (fixedTerm : Bool) : Risk → Rate
  | .common => ⟨2360, 470⟩
  | .occupational => ⟨150, 0⟩
  | .unemployment => if fixedTerm then ⟨670, 160⟩ else ⟨550, 155⟩
  | .wageGuarantee => ⟨20, 0⟩
  | .equityMechanism => ⟨75, 15⟩

/-! ## Rebates -/

/-- What the employer is relieved of besides.
    [RDL:2022:16 art. da-1] «tendrán derecho a una reducción del 20 por ciento en la aportación empresarial a la cotización a la Seguridad Social por contingencias comunes» «tendrán derecho a una bonificación del 80 por ciento en las aportaciones
    empresariales a la cotización por desempleo y al Fondo de Garantía Salarial en ese Sistema Especial» -/
inductive Relief where
  /-- For everyone who registers the employee. -/
  | ordinary
  /-- Carer of a family with the title of *familia numerosa*, in place of the 20 per cent. -/
  | carerInLargeFamily
  deriving DecidableEq, Repr

/-- Per cent taken off the employer's share. The mechanism for equity between generations is never reduced: [RDLEG:2015:8 art. 127-bis] «no podrá ser objeto de bonificación, reducción, exención o deducción alguna».
    [RDL:2023:1 art. da-3-bis] «hasta tanto no se produzca el desarrollo reglamentario previsto en los apartados 2 y 3 de la disposición adicional primera del Real Decreto-ley 16/2022» «la contratación de personas cuidadoras en familias numerosas
    dará derecho a una bonificación del 45 por ciento de las cuotas a la Seguridad Social a cargo del empleador»
    [RDL:2022:16 art. dt-3] «Tales bonificaciones serán incompatibles con la reducción en la cotización establecida en el párrafo primero del apartado 1 de la disposición adicional primera de este real decreto-ley, así como con las bonificaciones
    establecidas en el apartado 2 de dicha disposición adicional.»
    Reading adopted: the contributions to social security of which the text speaks are those for common and occupational risks; the 80 per cent for unemployment and wage guarantee, which the text does not call incompatible, goes on beside. -/
def Relief.percentOff : Relief → Risk → Nat
  | .ordinary, .common => 20
  | .carerInLargeFamily, .common | .carerInLargeFamily, .occupational => 45
  | _, .unemployment | _, .wageGuarantee => 80
  | _, _ => 0

/-- Whether the 45 per cent for a carer is due.
    [RDL:2023:1 art. da-3-bis] «sólo será aplicable por la contratación de una única persona cuidadora por cada sujeto responsable del ingreso de cuotas que tenga reconocida oficialmente la condición de familia numerosa» «que consistan
    exclusivamente en el cuidado o atención de los miembros de dicha familia numerosa o de quienes convivan en el domicilio de la misma» «tenga reconocida la condición de familia numerosa en el momento de la contratación de la persona empleada de hogar»
    «la bonificación se extinguirá con efectos del día primero del mes siguiente al que deje de reunirse la condición de familia numerosa»
    [RDL:2023:1 art. 8] «Hallarse al corriente en el cumplimiento de sus obligaciones tributarias.» «Encontrarse al corriente en el cumplimiento de sus obligaciones con la Seguridad Social» -/
structure Carer where
  familyTitleAtHiring : Bool
  /-- Still a *familia numerosa*, or it ceased to be one in this same month. -/
  familyTitleThisMonth : Bool
  employerRegisteredWithSocialSecurity : Bool
  /-- Taxes when the employee was registered, contributions all the time. -/
  taxesAndContributionsPaid : Bool
  onlyCare : Bool
  firstSuchCarer : Bool
  deriving DecidableEq, Repr
def Carer.relief (c : Carer) : Relief :=
  if c.familyTitleAtHiring && c.familyTitleThisMonth && c.employerRegisteredWithSocialSecurity && c.taxesAndContributionsPaid && c.onlyCare && c.firstSuchCarer then .carerInLargeFamily else .ordinary

/-- A carer who also cleans for the family brings the ordinary relief only. -/
theorem cleaning_too_loses_it (a b c d e : Bool) : (Carer.mk a b c d false e).relief = .ordinary := by cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- A title obtained only after the hiring does not help. -/
theorem title_must_come_first (b c d e f : Bool) : (Carer.mk false b c d e f).relief = .ordinary := by simp [Carer.relief]

/-- The rebates of 45 or 30 per cent by the means of the household wait for a regulation; until there is one they cannot be claimed. `regulationInForce`: an input.
    [RDL:2022:16 art. da-1] «cuando cumplan los requisitos de patrimonio y/o renta de la unidad familiar o de convivencia de la persona empleadora en los términos y condiciones que se fijen reglamentariamente» «Estas bonificaciones solo serán
    aplicables respecto de una única persona empleada de hogar»
    [RDL:2022:16 art. df-7] «producirán efectos cuando entre en vigor el desarrollo reglamentario previsto en los citados preceptos» -/
def meansTestedRebateClaimable (regulationInForce meansLow firstEmployee : Bool) : Bool := regulationInForce && meansLow && firstEmployee

theorem no_regulation_no_rebate (a b : Bool) : meansTestedRebateClaimable false a b = false := rfl

/-- The employer's share for one risk, after relief. -/
def employerShare (base : NatCents) (fixedTerm : Bool) (relief : Relief) (r : Risk) : NatCents :=
  applyBpsFloor base (r.rate fixedTerm).employer * (100 - relief.percentOff r) / 100

def allRisks : List Risk := [.common, .occupational, .unemployment, .wageGuarantee, .equityMechanism]

def employerMonth (pay : NatCents) (fixedTerm : Bool) (relief : Relief) : NatCents := (allRisks.map (employerShare (base2026 pay) fixedTerm relief)).sum
def employeeMonth (pay : NatCents) (fixedTerm : Bool) : NatCents := (allRisks.map fun r => applyBpsFloor (base2026 pay) (r.rate fixedTerm).employee).sum

/-- For full-time work at the minimum wage of 2026 the employer owes 317.20 euros a month besides the pay, and 223.53 for the carer of a large family; 91.15 may be kept back from the pay. -/
theorem month_at_minimum_wage :
    employerMonth 142450 false .ordinary = 31720 ∧ employerMonth 142450 false .carerInLargeFamily = 22353 ∧ employeeMonth 142450 false = 9115 := by decide

/-- The relief for carers is always at least as good. -/
theorem carer_relief_is_better (b : NatCents) (f : Bool) (r : Risk) : employerShare b f .carerInLargeFamily r ≤ employerShare b f .ordinary r := by
  unfold employerShare
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  cases r <;> decide

/-! ## Who registers and pays -/

/-- Who must register the employee and pay. Until the end of 2022 an employee of less than 60 hours a month could take this over by agreement; since then the employer always does, whatever was agreed.
    [RDL:2022:16 art. da-2] «A partir del día 1 de enero de 2023, las personas empleadoras asumirán las obligaciones en materia de cotización con relación a las personas trabajadoras al servicio del hogar que presten sus servicios durante menos de
    60 horas mensuales por persona empleadora y que hubieran acordado con esta última, con anterioridad a la entrada en vigor de este real decreto-ley, la asunción de las obligaciones» -/
inductive Payer where
  | employer | employee
  deriving DecidableEq, Repr
def payer (hoursAMonth : Nat) (agreedThatEmployeePays : Bool) (day : Date) : Payer :=
  if day < ⟨2023, 1, 1⟩ ∧ hoursAMonth < 60 ∧ agreedThatEmployeePays then .employee else .employer

theorem employer_since_2023 (h : Nat) (a : Bool) (d : Date) (k : (⟨2023, 1, 1⟩ : Date) ≤ d) : payer h a d = .employer := by
  have n : ¬ d < (⟨2023, 1, 1⟩ : Date) := Int.not_lt.mpr k
  simp [payer, n]

/-- What the request for registration must state besides the ordinary data.
    [RD:1996:84 art. 43] «el código de la cuenta de la entidad financiera en la que ha de domiciliarse el pago de la cotización y los datos correspondientes al tipo de contrato de trabajo y al contenido mínimo del mismo, consistente en el número de
    horas de trabajo mensuales y semanales, en el importe del salario pactado, tanto por hora realizada como mensual, incluida la parte proporcional de las pagas extraordinarias, así como, en su caso, en el importe del salario mensual acordado en
    especie y en la existencia o no de pacto de horas de presencia y/o de horas de pernocta, junto con la retribución por hora pactada» -/
structure Registration where
  account : Bool
  kindOfContract : Bool
  hoursByMonthAndWeek : Bool
  payByHourAndMonth : Bool
  payInKindIfAny : Bool
  presenceAndNightHoursStated : Bool
  deriving DecidableEq, Repr
def Registration.complete (r : Registration) : Bool :=
  r.account && r.kindOfContract && r.hoursByMonthAndWeek && r.payByHourAndMonth && r.payInKindIfAny && r.presenceAndNightHoursStated

/-- Whether a short contract costs the additional contribution at its end. [RDLEG:2015:8 art. 151] «Los contratos de duración determinada inferior a 30 días tendrán una cotización adicional a cargo del empresario a la finalización del mismo.»
    «no se aplicará a los contratos a los que se refiere este artículo, cuando sean celebrados con trabajadores incluidos en el Sistema Especial para Trabajadores por Cuenta Ajena Agrarios, en el Sistema Especial para Empleados de Hogar» «ni a los contratos por sustitución» `otherExcluded`: farm workers of the special system, coal miners, artists and their staff, contracts for substitution. -/
def shortContractSurcharge (household otherExcluded : Bool) (days : Nat) : Bool := !household && !otherExcluded && decide (days < 30)

/-! ## Sickness -/

/-- Who pays the benefit on a day of leave for common illness or an accident outside work. For accidents at work and the special situations of article 169.1.a the general rules hold; see `SicknessAndBirthBenefits`. There the ordinary employer pays
    up to the fifteenth day, here up to the eighth.
    [RDLEG:2015:8 art. 251] «El subsidio por incapacidad temporal, en caso de enfermedad común o accidente no laboral, se abonará a partir del noveno día de la baja en el trabajo, estando a cargo del empleador el abono de la prestación al
    trabajador desde los días cuarto al octavo de la citada baja, ambos inclusive.» «se efectuará directamente por la entidad a la que corresponda su gestión, no procediendo el pago delegado del mismo» -/
inductive SickPay where
  | nobody | employer | entityDirectly
  deriving DecidableEq, Repr
def commonSickPay (day : Nat) : SickPay := if day < 4 then .nobody else if day ≤ 8 then .employer else .entityDirectly

/-- The employer bears five days of each leave at most. -/
theorem employer_pays_five_days : ((List.range 400).filter fun d => commonSickPay d = .employer).length = 5 := by decide

/-! ## Unemployment -/

/-- First day on which contributions for unemployment and wage guarantee were due. [RDL:2022:16 art. dt-2] «será obligatoria a partir del 1 de octubre de 2022» -/
def unemploymentCoverFrom : Date := ⟨2022, 10, 1⟩

/-- Days of this contract, by the calendar, that count for the benefit; earlier years of service count for nothing. -/
def countedDays (hired ended : Date) : Nat := (Date.daysBetween (Date.max hired unemploymentCoverFrom) ended + 1).toNat

/-- Days of benefit out of this contract alone. -/
def benefitDays (hired ended : Date) : Nat := Unemployment.benefitDays (countedDays hired ended)

/-- Twenty years in one house and dismissed in the summer of 2023: no contributory benefit. The same dismissal at the end of 2026 opens 480 days. -/
theorem long_service_short_cover : benefitDays ⟨2003, 1, 1⟩ ⟨2023, 7, 31⟩ = 0 ∧ benefitDays ⟨2003, 1, 1⟩ ⟨2026, 12, 29⟩ = 480 := by decide

/-- Whether the end of the contract makes the employee unemployed in law.
    [RDLEG:2015:8 art. 267] «3.º Por despido» «8.º Por extinción del contrato de trabajo de acuerdo con lo recogido en el artículo 11.2 del Real Decreto 1620/2011» «Cuando cesen voluntariamente en el trabajo, salvo lo previsto en el apartado 1.a) 5.º.»
    `none`: the decision came at a forbidden hour, and the decree does not say what follows. -/
def unemployedAfter (t : DomesticWork.Termination) : Option Bool :=
  match t.outcome with
  | .endsSpecially | .endsSpeciallyAndPaysRest | .treatedAsDismissal => some true
  | .forbiddenHour => none

/-- The employer's mistakes of form never cost the employee the benefit. -/
theorem form_does_not_matter (t : DomesticWork.Termination) : unemployedAfter t ≠ some false := by
  unfold unemployedAfter; split <;> simp

/-- The home cannot be served for a time, because of the floods of November 2025 to February 2026, in a town that was evacuated or is on the list: the contract is suspended or the hours cut, and the benefit is due without the least period of contributions.
    It works from 4 February 2026.
    [RDL:2026:5 art. 32] «procederá la suspensión total o parcial del contrato de trabajo o la reducción de la jornada» «Las personas trabajadoras tendrán derecho a acceder a la prestación contributiva por desempleo con las especialidades previstas en la
    disposición adicional cuadragésima sexta» «por medio de una declaración responsable firmada por la persona empleadora» «En caso de que resulte imposible emitir la declaración responsable por parte de la persona empleadora, será válida a estos efectos
    la de la persona trabajadora.»
    [RDL:2026:5 art. dt-4] «producirá efectos desde el día 4 de febrero de 2026»
    [RDLEG:2015:8 art. da-46] «aunque carezcan del período de ocupación cotizada mínimo necesario para ello» -/
structure FloodStop where
  townListedOrEvacuated : Bool
  causedByTheDamage : Bool
  temporary : Bool
  employerDeclares : Bool
  employerCannotDeclare : Bool
  employeeDeclares : Bool
  deriving DecidableEq, Repr
def FloodStop.benefitDue (f : FloodStop) (day : Date) : Bool :=
  f.townListedOrEvacuated && f.causedByTheDamage && f.temporary && decide ((⟨2026, 2, 4⟩ : Date) ≤ day) && (f.employerDeclares || (f.employerCannotDeclare && f.employeeDeclares))

/-- The employee's own statement is worth nothing while the employer could sign and does not. -/
theorem own_statement_only_in_need (a b c e : Bool) (d : Date) : (FloodStop.mk a b c false false e).benefitDue d = false := by simp [FloodStop.benefitDue]

/-- What the wage guarantee fund pays when the employer cannot pay the compensation of the special grounds. `minimumDaily`: the daily minimum wage with its share of the extra payments.
    [RD:1985:505 art. 19] «se calculará a razón de doce días de salario por año de servicio, prorrateándose por meses los períodos de tiempo inferiores a un año, con el límite máximo de seis mensualidades, sin que el salario diario, base del cálculo,
    pueda exceder del doble del salario mínimo interprofesional, incluyendo la parte proporcional de las pagas extraordinarias» Reading adopted: a month of pay is thirty days of that wage. -/
def guaranteeFund (dailyWage minimumDaily : NatCents) (monthsOfService : Nat) : NatCents :=
  let w := min dailyWage (2 * minimumDaily)
  min (12 * w * monthsOfService / 12) (180 * w)

/-- The limit of six months is reached after fifteen years of service. -/
theorem fund_limit_after_fifteen_years (w m : NatCents) (n : Nat) (h : 180 ≤ n) : guaranteeFund w m n = 180 * min w (2 * m) := by
  unfold guaranteeFund
  have k : 12 * min w (2 * m) * n / 12 = min w (2 * m) * n := by rw [Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ (by decide)
  have j : min w (2 * m) * 180 ≤ min w (2 * m) * n := Nat.mul_le_mul_left _ h
  simp only [k]; dsimp only [NatCents] at *; omega

/-- Whether the reform of September 2022 governs a contract. [RDL:2022:16 art. dt-1] «será de aplicación a los contratos vigentes a partir de la fecha de su entrada en vigor» -/
def reformGoverns (contractEnded : Option Date) : Bool := match contractEnded with
  | none => true
  | some d => decide ((⟨2022, 9, 9⟩ : Date) ≤ d)

end SpanishLaw.Labour.HouseholdEmployees
