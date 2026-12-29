import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms

/-!
# Wages: what counts, minimum wage, payment, extra payments, equal pay, preference over other creditors

COVERS RDLEG:2015:2 26-32
COVERS RD:2026:126 1-4, dt-unica, df-3
LEFT OUT RDLEG:2015:2 26: structure of the pay and which supplements stay for good (art. 26.3)
LEFT OUT RDLEG:2015:2 27: how the Government fixes the minimum wage; what cannot be attached is in `WageAttachment`
LEFT OUT RDLEG:2015:2 28: what work of equal value is; access to the register of pay
LEFT OUT RDLEG:2015:2 29: end of a period of seasonal work, as at the end of a contract (`Dismissal`)
LEFT OUT RD:2026:126 dt-unica: rules of regions and municipalities that refer to the minimum wage
LEFT OUT RD:2026:126 2: supplements that come on top of the minimum wage by agreement or contract

Wages left unpaid by an insolvent employer are in `WageGuarantee`. The minimum wage has to be looked up for each year: only that of 2026 is entered.
A decree for 2027 (Real Decreto 1013/2026) has been published, but its text is not among the consolidated ones from which this project quotes, so no
figure of it is given here and `minimumOn` answers `none` for 2027.
-/

namespace SpanishLaw.Labour.Wages

open SpanishLaw.Core

/-! ## Minimum wage -/

/-- The minimum wage of a year. -/
structure MinimumWage where
  day : NatCents
  month : NatCents
  /-- Least total for a year of full time. -/
  year : NatCents
  /-- Whole pay for a day of temporary staff who serve a firm for no more than 120 days. -/
  temporaryDay : NatCents
  /-- Whole pay for an hour of household work by the hour. -/
  householdHour : NatCents
  deriving DecidableEq, Repr

/-- For 2026. [RD:2026:126 art. 1] «queda fijado en 40,70 euros/día o 1 221 euros/mes, según el salario esté fijado por días o por meses»
    [RD:2026:126 art. 3] «sin que en ningún caso pueda considerarse una cuantía anual inferior a 17 094 euros»
    [RD:2026:126 art. 4] «sin que la cuantía del salario profesional pueda resultar inferior a 57,82 euros por jornada legal en la actividad» «será
    de 9,55 euros por hora efectivamente trabajada» «sin que el salario en especie pueda» lower them.
    [RD:2026:126 art. df-3] «surtirá efectos durante el período comprendido entre el 1 de enero y el 31 de diciembre de 2026» -/
def minimum2026 : MinimumWage := ⟨4070, euros 1221, euros 17094, 5782, 955⟩

/-- The minimum wage by the day on which the work is done; `none` outside the year entered here, not zero. -/
def minimumOn (d : Date) : Option MinimumWage := if d.year = 2026 then some minimum2026 else none

theorem only_2026_is_known : minimumOn ⟨2026, 12, 31⟩ = some minimum2026 ∧ minimumOn ⟨2027, 1, 1⟩ = none := by decide

/-- Whether a private contract that uses the minimum wage as a measure (a rent, a maintenance, a penalty) takes the amounts of 2026.
    [RD:2026:126 art. dt-unica] They do not apply «A cualesquiera contratos y pactos de naturaleza privada vigentes a la fecha de entrada en vigor de
    este real decreto que utilicen el salario mínimo interprofesional como referencia a cualquier efecto, salvo que las partes acuerden la aplicación
    de las nuevas cuantías del salario mínimo interprofesional.» The older amount then stays all through 2026. The decree is in force from 20 February
    2026. The wage itself is raised all the same: «sin perjuicio de que deban ser modificados los salarios establecidos en contratos o pactos de
    naturaleza privada inferiores». -/
def referenceTakes2026 (contractInForceFrom : Date) (partiesAgree : Bool) : Bool :=
  partiesAgree || decide (Date.mk 2026 2 20 < contractInForceFrom)

/-- Minimum for part time. [RD:2026:126 art. 1] «Este salario se entiende referido a la jornada legal de trabajo en cada actividad, sin incluir en el
    caso del salario diario la parte proporcional de los domingos y festivos. Si se realizase jornada inferior se percibirá a prorrata.» -/
def proRata (wage : NatCents) (hours fullHours : Nat) : NatCents := wage * hours / fullHours

/-- The year is fourteen months of pay: twelve and the two extra payments of art. 31. -/
theorem year_is_fourteen_months : minimum2026.year = 14 * minimum2026.month := by decide

/-- What brings a full-time employee up to the minimum wage for the year. [RD:2026:126 art. 3] «Estas percepciones son compensables con los ingresos
    que por todos los conceptos viniesen percibiendo las personas trabajadoras en cómputo anual y jornada completa» «sin más modificación que la que
    fuese necesaria para asegurar la percepción de las cantidades en cómputo anual» `cash`: all that is paid in money in the year. -/
def topUp (cash minimumYear : NatCents) : NatCents := minimumYear - cash

theorem topUp_reaches (c m : NatCents) : m ≤ c + topUp c m := by
  unfold topUp; exact Nat.sub_le_iff_le_add'.1 (Nat.le_refl _)

/-! ## What counts as pay, pay in kind -/

/-- Sums that an employee receives. -/
inductive Item where
  | basePay | supplement | restPaid | payInKind
  | expenses | socialSecurityBenefit
  /-- For a transfer, a suspension or a dismissal. -/
  | compensation
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 26] «Se considerará salario la totalidad de las percepciones económicas de los trabajadores, en dinero o en especie, por la
    prestación profesional de los servicios laborales por cuenta ajena, ya retribuyan el trabajo efectivo, cualquiera que sea la forma de
    remuneración, o los periodos de descanso computables como de trabajo.» «No tendrán la consideración de salario las cantidades percibidas por el
    trabajador en concepto de indemnizaciones o suplidos por los gastos realizados como consecuencia de su actividad laboral, las prestaciones e
    indemnizaciones de la Seguridad Social y las indemnizaciones correspondientes a traslados, suspensiones o despidos.» -/
def Item.isWage : Item → Bool
  | .basePay | .supplement | .restPaid | .payInKind => true
  | _ => false

/-- Whether pay in kind keeps both limits. `minimum`: the minimum wage for the hours and the time worked. [RDLEG:2015:2 art. 26] «En ningún caso,
    incluidas las relaciones laborales de carácter especial a que se refiere el artículo 2, el salario en especie podrá superar el treinta por ciento
    de las percepciones salariales del trabajador, ni dar lugar a la minoración de la cuantía íntegra en dinero del salario mínimo interprofesional.»
    -/
def inKindOk (cash kind minimum : NatCents) : Bool := decide (100 * kind ≤ 30 * (cash + kind)) && decide (minimum ≤ cash)

/-- Whoever earns the minimum wage alone receives it all in money. -/
theorem minimum_wage_all_in_cash (cash kind m : NatCents) (h : cash + kind = m) (k : inKindOk cash kind m = true) : kind = 0 := by
  unfold inKindOk at k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  have k2 : m ≤ cash := k.2
  have h' : (cash : Nat) + kind = m := h
  exact Nat.le_zero.1 (Nat.le_of_add_le_add_left (a := cash) (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.le_of_eq h') k2))

/-- Whether a pact by which the employer bears the employee's taxes or contributions holds. [RDLEG:2015:2 art. 26] «Todas las cargas fiscales y de
    Seguridad Social a cargo del trabajador serán satisfechas por el mismo, siendo nulo todo pacto en contrario.» -/
def taxPactValid : Bool := false

/-- Pay for a year after a rise of the law or of the agreement: a better pay already given absorbs it. [RDLEG:2015:2 art. 26] «Operará la
    compensación y absorción cuando los salarios realmente abonados, en su conjunto y cómputo anual, sean más favorables para los trabajadores que
    los fijados en el orden normativo o convencional de referencia.» -/
def afterRise (paid reference : NatCents) : NatCents := max paid reference

/-- A rise of 1 000 € in the agreement gives nothing to whoever already earned 1 500 € above it. -/
theorem absorbed : afterRise (euros 21500) (euros 21000) = euros 21500 ∧ afterRise (euros 20400) (euros 21000) = euros 21000 := by decide

/-! ## Payment -/

/-- Whether the period of payment is allowed. [RDLEG:2015:2 art. 29] «La liquidación y el pago del salario se harán puntual y documentalmente en la
    fecha y lugar convenidos o conforme a los usos y costumbres. El periodo de tiempo a que se refiere el abono de las retribuciones periódicas y
    regulares no podrá exceder de un mes.» -/
def periodOk (first last : Date) : Bool := decide (last < first.addMonths 1)

/-- Most that can be asked for in advance: pay for work already done. [RDLEG:2015:2 art. 29] «El trabajador y, con su autorización, sus
    representantes legales, tendrán derecho a percibir, sin que llegue el día señalado para el pago, anticipos a cuenta del trabajo ya realizado.» -/
def advance (monthlyPay : NatCents) (daysWorked daysInMonth : Nat) (alreadyAdvanced : NatCents) : NatCents :=
  monthlyPay * daysWorked / daysInMonth - alreadyAdvanced

/-- Whether a pay slip is in order. [RDLEG:2015:2 art. 29] «El recibo de salarios se ajustará al modelo que apruebe el Ministerio de Empleo y
    Seguridad Social, salvo que por convenio colectivo o, en su defecto, por acuerdo entre la empresa y los representantes de los trabajadores, se
    establezca otro modelo que contenga con la debida claridad y separación las diferentes percepciones del trabajador, así como las deducciones que
    legalmente procedan.» A form of the employer's own making is not enough. -/
def slipInOrder (officialForm formByAgreement itemsSeparate deductionsShown : Bool) : Bool :=
  officialForm || (formByAgreement && itemsSeparate && deductionsShown)

/-- Day on which commissions are paid if nothing else is agreed: the end of the year in which the deal was made and paid. [RDLEG:2015:2 art. 29] «El
    derecho al salario a comisión nacerá en el momento de realizarse y pagarse el negocio, la colocación o venta en que hubiera intervenido el
    trabajador, liquidándose y pagándose, salvo que se hubiese pactado otra cosa, al finalizar el año.» -/
def commissionPaidBy (dealDone paidByClient : Date) (agreed : Option Date) : Date :=
  agreed.getD ⟨(dealDone.max paidByClient).year, 12, 31⟩

/-- The interest as the words give it. [RDLEG:2015:2 art. 29] «El interés por mora en el pago del salario será el diez por ciento de lo adeudado.» -/
def lateInterest (due : NatCents) : NatCents := applyBpsFloor due 1000

/-- The same rate taken by the year, for a number of days late. -/
def lateInterestByTime (due : NatCents) (daysLate : Nat) : NatCents := due * 1000 * daysLate / 3650000

/-- FINDING: the interest for wages paid late is ten per cent of what is owed, and the article does not say for what time. By the words a day of
    delay costs as much as ten years; taken by the year, a debt of 1 500 € and thirty days late gives 12,32 € and not 150 €. Both readings are
    computed; the text decides neither. -/
theorem interest_without_time : lateInterest (euros 1500) = euros 150 ∧ lateInterestByTime (euros 1500) 30 = 1232 ∧
    lateInterestByTime (euros 1500) 365 = euros 150 := by decide

/-- Pay when the employer has no work to give. [RDLEG:2015:2 art. 30] «Si el trabajador no pudiera prestar sus servicios una vez vigente el contrato
    porque el empresario se retrasare en darle trabajo por impedimentos imputables al mismo y no al trabajador, este conservará el derecho a su
    salario, sin que pueda hacérsele compensar el que perdió con otro trabajo realizado en otro tiempo.» -/
def payWithoutWork (employersFault : Bool) (pay : NatCents) : NatCents := if employersFault then pay else 0

/-! ## Extra payments -/

/-- How the two extra payments are paid. [RDLEG:2015:2 art. 31] «El trabajador tiene derecho a dos gratificaciones extraordinarias al año, una de
    ellas con ocasión de las fiestas de Navidad y la otra en el mes que se fije por convenio colectivo o por acuerdo entre el empresario y los
    representantes legales de los trabajadores.» «No obstante, podrá acordarse en convenio colectivo que las gratificaciones extraordinarias se
    prorrateen en las doce mensualidades.» So a clause of the contract cannot spread them. -/
def mayProrate (byCollectiveAgreement _byContract : Bool) : Bool := byCollectiveAgreement

/-- One monthly payment with the extra ones spread over it. -/
def proratedMonth (monthly extraEach : NatCents) : NatCents := monthly + 2 * extraEach / 12

/-- Spread or not, a year at the minimum wage is the same, and the month then is 1 424,50 €. -/
theorem prorated_minimum : proratedMonth minimum2026.month minimum2026.month = 142450 ∧ 12 * 142450 = minimum2026.year := by decide

/-! ## Equal pay for women and men -/

/-- Average pay of the staff by sex. -/
structure Averages where
  women : NatCents
  men : NatCents
  deriving DecidableEq, Repr

def Averages.higher (a : Averages) : Nat := max a.women a.men
def Averages.lower (a : Averages) : Nat := min a.women a.men

/-- Whether the register of pay must hold a justification. [RDLEG:2015:2 art. 28] «Cuando en una empresa con al menos cincuenta personas
    trabajadoras, el promedio de las retribuciones de las personas de un sexo sea superior al promedio de las del otro en un veinticinco por ciento o
    más, tomando el conjunto de la masa salarial o la media de las percepciones satisfechas, el empresario deberá incluir en el Registro salarial una
    justificación de que dicha diferencia responde a motivos no relacionados con el sexo de las personas trabajadoras. En empresas de cien o más
    personas trabajadoras la citada justificación deberá incluirse en el Registro cuando la diferencia entre promedios de uno u otro sexo sea de, al
    menos, el cinco por ciento.» The register itself is due in every firm. Reading adopted: the difference is taken of the lower average. -/
def justificationDue (staff : Nat) (a : Averages) : Bool :=
  (decide (50 ≤ staff) && decide (125 * a.lower ≤ 100 * a.higher)) || (decide (100 ≤ staff) && decide (105 * a.lower ≤ 100 * a.higher))

/-- Which sex earns more does not matter; a larger firm never is freer. -/
theorem justification_neutral (n m : Nat) (w x : NatCents) (h : n ≤ m) (k : justificationDue n ⟨w, x⟩ = true) :
    justificationDue m ⟨x, w⟩ = true := by
  have lo : (Averages.mk x w).lower = (Averages.mk w x).lower := Nat.min_comm x w
  have hi : (Averages.mk x w).higher = (Averages.mk w x).higher := Nat.max_comm x w
  unfold justificationDue at k ⊢
  rw [lo, hi]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k ⊢
  rcases k with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨Nat.le_trans a h, b⟩
  · exact Or.inr ⟨Nat.le_trans a h, b⟩

/-- A gap of a fifth: 60 employees need not explain it, 100 must; in a firm of 49 no gap has to be. -/
theorem gap_example : justificationDue 60 ⟨200000, 240000⟩ = false ∧ justificationDue 100 ⟨200000, 240000⟩ = true ∧
    justificationDue 60 ⟨200000, 250000⟩ = true ∧ justificationDue 49 ⟨100000, 300000⟩ = false := by decide

/-- A clause that keeps the employee from telling his pay. [RDLEG:2015:2 art. 28] «Se entenderán nulas y sin efectos todas las cláusulas
    contractuales que impidan a las personas trabajadoras la divulgación de información sobre su retribución.» «sin perjuicio de las obligaciones de
    confidencialidad y de las demás garantías previstas en la normativa de protección de datos personales» binds the representatives, not the
    employee about his own pay. -/
def paySecrecyValid : Bool := false

/-! ## Preference over other creditors -/

/-- Wages of a debtor who is not in insolvency proceedings, by their rank. -/
structure Ranked where
  /-- Before every other claim, even one secured by pledge or mortgage. -/
  first : NatCents
  /-- Before every other claim but those with a right in rem that the law prefers. -/
  second : NatCents
  ordinary : NatCents
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 32] «Los créditos salariales por los últimos treinta días de trabajo y en cuantía que no supere el doble del salario mínimo
    interprofesional gozarán de preferencia sobre cualquier otro crédito, aunque este se encuentre garantizado por prenda o hipoteca.» «Los créditos
    por salarios no protegidos en los apartados anteriores tendrán la condición de singularmente privilegiados en la cuantía que resulte de
    multiplicar el triple del salario mínimo interprofesional por el número de días del salario pendientes de pago, gozando de preferencia sobre
    cualquier otro crédito, excepto los créditos con derecho real, en los supuestos en los que estos, con arreglo a la ley, sean preferentes.»
    `last30`: owed for the last thirty days; `rest`: owed for `restDays` other days. Readings adopted: for thirty days the double is taken of the
    monthly wage; what the first rank leaves over of the last thirty joins the second, whose measure counts every unpaid day, those thirty (taken as
    all unpaid, if anything is owed for them) included. Goods made by the
    employees and still with the employer answer for all of it. -/
def rank (last30 rest : NatCents) (restDays : Nat) (m : MinimumWage) : Ranked :=
  let first := min last30 (2 * m.month)
  let left := last30 - first + rest
  let second := min left (3 * m.day * (restDays + if last30 = 0 then 0 else 30))
  ⟨first, second, left - second⟩

/-- Part of a compensation for dismissal that has the second rank. [RDLEG:2015:2 art. 32] «La misma consideración tendrán las indemnizaciones por
    despido en la cuantía correspondiente al mínimo legal calculada sobre una base que no supere el triple del salario mínimo.» `legalMinimum`: the
    formula of the law for the dismissal, as a function of the pay of a year. What the contract or the firm gives beyond the law has no rank.
    Reading adopted: three times the minimum wage of a year, extra payments included, as the pay of a year is. -/
def dismissalPreferred (legalMinimum : NatCents → NatCents) (annualPay owed : NatCents) (m : MinimumWage) : NatCents :=
  min owed (legalMinimum (min annualPay (3 * m.year)))

/-- Whoever earns more than three times the minimum wage has the rank only for the sum of that pay. -/
theorem dismissal_rank_capped (f : NatCents → NatCents) (p o : NatCents) (m : MinimumWage) (h : 3 * m.year ≤ p) :
    dismissalPreferred f p o m ≤ f (3 * m.year) := by
  unfold dismissalPreferred
  rw [Nat.min_eq_right h]
  exact Nat.min_le_right _ _

/-- Nothing is lost or counted twice. -/
theorem rank_total (a b : NatCents) (n : Nat) (m : MinimumWage) :
    (rank a b n m).first + (rank a b n m).second + (rank a b n m).ordinary = a + b := by
  simp only [rank]
  have h1 : min a (2 * m.month) ≤ a := Nat.min_le_left _ _
  have h2 := Nat.min_le_left (a - min a (2 * m.month) + b) (3 * m.day * (n + if a = 0 then 0 else 30))
  have t1 : min a (2 * m.month) + (a - min a (2 * m.month)) = a := Nat.add_sub_cancel' h1
  rw [Nat.add_assoc, Nat.add_sub_cancel' h2, ← Nat.add_assoc, t1]

/-- Last day to use the preference. [RDLEG:2015:2 art. 32] «El plazo para ejercitar los derechos de preferencia del crédito salarial es de un año, a
    contar desde el momento en que debió percibirse el salario, transcurrido el cual prescribirán tales derechos.» -/
def preferenceUntil (due : Date) : Date := civilExpiry due (.years 1)

/-- Whether the ranks of this article hold: only outside insolvency proceedings, and for a year. -/
def preferenceHolds (inInsolvency : Bool) (due today : Date) : Bool := !inInsolvency && decide (today ≤ preferenceUntil due)

/-- In insolvency proceedings the Insolvency Act ranks the claims. [RDLEG:2015:2 art. 32] «En caso de concurso, serán de aplicación las
    disposiciones de la Ley 22/2003, de 9 de julio, Concursal» The old name leads to the act of 2020: [RDLEG:2020:1 art. da-2] «Las referencias
    normativas contenidas en otras disposiciones a la Ley 22/2003, de 9 de julio, Concursal, se entenderán realizadas a los preceptos
    correspondientes del texto refundido que se aprueba.» -/
theorem no_preference_in_insolvency (a b : Date) : preferenceHolds true a b = false := rfl

/-- In 2026: 4 000 € owed for the last month and 6 000 € for sixty days before. 2 442 € come before a mortgage and all the rest has the second rank.
    -/
theorem rank_example : rank (euros 4000) (euros 6000) 60 minimum2026 = ⟨euros 2442, euros 7558, 0⟩ := by
  simp [rank, euros, minimum2026]

end SpanishLaw.Labour.Wages
