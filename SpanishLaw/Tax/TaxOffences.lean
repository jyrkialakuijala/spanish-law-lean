import SpanishLaw.Tax.GeneralTax

/-!
# Offences against the Treasury, the Social Security and public aid

Thresholds and prison ranges of arts. 305 to 310 of the Criminal Code, regularisation, and what the administration does with a tax case that may be a
crime. Prison terms are in months, fines in multiples of the sum defrauded.

COVERS LO:1995:10 305, 305-bis, 306, 307, 307-bis, 307-ter, 308, 310, 310-bis
COVERS L:2003:58 250-255, 257, 258
LEFT OUT LO:1995:10 305: pars. 5 and 7, separate assessments and collection of the fine
LEFT OUT LO:1995:10 307: pars. 4 and 6, collection by the Social Security
LEFT OUT LO:1995:10 307-ter: pars. 4 to 6, recovery and collection
LEFT OUT LO:1995:10 131: crimes that never lapse; only the years for these offences are used
LEFT OUT LO:1995:10 308: pars. 7 and 8, recovery, and the milder penalty after payment, which is as in art. 305
LEFT OUT L:2003:58 250, 251: what becomes of the inspection while the court decides, beyond the definitions below
LEFT OUT L:2003:58 252: how to pay when the tax is assessed by the administration
LEFT OUT L:2003:58 253: contents of the proposal, two assessments of one tax
LEFT OUT L:2003:58 255: rules of collection that apply otherwise
LEFT OUT L:2003:58 257: refunds and time limits after the judgment
LEFT OUT L:2003:58 258: pars. 2 to 7
-/

namespace SpanishLaw.Tax.TaxOffences

open SpanishLaw.Core

/-- A range of prison in months; `orFine`: the court can choose a fine instead of prison. The fine goes from `fineLow` to `fineHigh` times the sum. -/
structure Penalty where
  prisonLow : Nat
  prisonHigh : Nat
  orFine : Bool
  fineLow : Nat
  fineHigh : Nat
  /-- Months without public aid and tax benefits. -/
  exclusionLow : Nat
  exclusionHigh : Nat
  deriving DecidableEq, Repr

inductive Victim where
  /-- State, regional, foral or local treasury, art. 305. -/
  | treasury
  /-- Taxes and duties of the European Union, art. 305.3. -/
  | unionTreasury
  /-- Budgets of the European Union outside arts. 305.3 and 308, art. 306. -/
  | unionBudget
  /-- Contributions to the Social Security, art. 307. -/
  | socialSecurity
  /-- Public aid obtained by false statements or used for something else, art. 308. -/
  | publicAid
  deriving DecidableEq, Repr

/-- Sum that has to be exceeded for the offence with prison of one to five years.
    [LO:1995:10 art. 305] «siempre que la cuantía de la cuota defraudada, el importe no ingresado de las retenciones o ingresos a cuenta o de las devoluciones o beneficios
    fiscales indebidamente obtenidos o disfrutados exceda de ciento veinte mil euros será castigado con la pena de prisión de uno a cinco años y multa del tanto al
    séxtuplo de la citada cuantía, salvo que hubiere regularizado su situación tributaria en los términos del apartado 4 del presente artículo» «cuando los
    hechos se cometan contra la Hacienda de la Unión Europea, siempre que la cuantía defraudada excediera de cien mil euros en el plazo de un año natural»
    [LO:1995:10 art. 306] «en cuantía superior a cincuenta mil euros»
    [LO:1995:10 art. 307] «siempre que la cuantía de las cuotas defraudadas o de las devoluciones o deducciones indebidas exceda de cincuenta mil euros será castigado con la pena de
    prisión de uno a cinco años y multa del tanto al séxtuplo de la citada cuantía salvo que hubiere regularizado su situación ante la Seguridad Social en los
    términos del apartado 3 del presente artículo»
    [LO:1995:10 art. 308] «en una cantidad o por un valor superior a cien mil euros falseando las condiciones requeridas para su concesión u ocultando las que la hubiesen impedido
    será castigado con la pena de prisión de uno a cinco años y multa del tanto al séxtuplo de su importe, salvo que lleve a cabo el reintegro a que se refiere
    el apartado 6» -/
def Victim.threshold : Victim → NatCents
  | .treasury => euros 120000
  | .unionTreasury | .publicAid => euros 100000
  | .unionBudget | .socialSecurity => euros 50000

/-- Sum above which a lesser offence exists.
    [LO:1995:10 art. 305] «Si la cuantía defraudada no superase los cien mil euros pero excediere de diez mil, se impondrá una pena de prisión de tres meses a un año o multa del
    tanto al triplo de la citada cuantía»
    [LO:1995:10 art. 306] «Si la cuantía defraudada o aplicada indebidamente no superase los cincuenta mil euros, pero excediere de cuatro mil, se impondrá una pena de prisión de
    tres meses a un año o multa del tanto al triplo de la citada cuantía»
    [LO:1995:10 art. 308] «Si la cuantía obtenida, defraudada o aplicada indebidamente no superase los cien mil euros pero excediere de diez mil, se impondrá una pena de prisión de
    tres meses a un año o multa del tanto al triplo de la citada cuantía» The lesser offence too falls away on repayment: «salvo que lleve a cabo el reintegro
    a que se refiere el apartado 6». -/
def Victim.lesserThreshold : Victim → Option NatCents
  | .unionTreasury | .publicAid => some (euros 10000)
  | .unionBudget => some (euros 4000)
  | .treasury | .socialSecurity => none

/-- Aggravating circumstances besides the sum.
    [LO:1995:10 art. 305-bis] «b) Que la defraudación se haya cometido en el seno de una organización o de un grupo criminal. c) Que la utilización de personas físicas o
    jurídicas o entes sin personalidad jurídica interpuestos, negocios o instrumentos fiduciarios o paraísos fiscales o territorios de nula tributación oculte o
    dificulte la determinación de la identidad del obligado tributario o del responsable del delito, la determinación de la cuantía defraudada o del patrimonio
    del obligado tributario o del responsable del delito.» -/
structure Circumstances where
  criminalOrganization : Bool
  concealingStructure : Bool
  deriving DecidableEq, Repr

/-- Sum above which the offence is aggravated.
    [LO:1995:10 art. 305-bis] «El delito contra la Hacienda Pública será castigado con la pena de prisión de dos a seis años y multa del doble al séxtuplo de la cuota defraudada
    cuando la defraudación se cometiere concurriendo alguna de las circunstancias siguientes: a) Que la cuantía de la cuota defraudada exceda de seiscientos mil
    euros.»
    [LO:1995:10 art. 307-bis] «será castigado con la pena de prisión de dos a seis años y multa del doble al séxtuplo de la cuantía» «a) Que la cuantía de las cuotas defraudadas o de
    las devoluciones o deducciones indebidas exceda de ciento veinte mil euros.» -/
def Victim.aggravatedAbove : Victim → Option NatCents
  | .treasury | .unionTreasury => some (euros 600000)
  | .socialSecurity => some (euros 120000)
  | .unionBudget | .publicAid => none

/-- The penalty of the statute, `none` where there is no offence. Fraud, that is intent, is supposed.
    [LO:1995:10 art. 305] «Además de las penas señaladas, se impondrá al responsable la pérdida de la posibilidad de obtener subvenciones o ayudas públicas y del derecho a gozar
    de los beneficios o incentivos fiscales o de la Seguridad Social durante el período de tres a seis años.» «durante el período de seis meses a dos años»
    [LO:1995:10 art. 305-bis] «durante el período de cuatro a ocho años» Reading adopted: the aggravated offence supposes a simple one, and
    applies to the treasury of the Union as well, since it speaks of «El delito contra la Hacienda Pública». -/
def penalty (v : Victim) (amount : NatCents) (c : Circumstances) : Option Penalty :=
  if v.threshold < amount then
    let aggravated := match v.aggravatedAbove with
      | none => false
      | some a => decide (a < amount) || c.criminalOrganization || c.concealingStructure
    if aggravated then some ⟨24, 72, false, 2, 6, 48, 96⟩ else some ⟨12, 60, false, 1, 6, 36, 72⟩
  else match v.lesserThreshold with
    | some l => if l < amount then some ⟨3, 12, true, 1, 3, 6, 24⟩ else none
    | none => none

private def plain : Circumstances := ⟨false, false⟩

/-- FINDING: the same sum weighs differently by its creditor. 60 000 euros of evaded VAT are no crime at all, 60 000 of customs duty a lesser one, 60 000 of
    social contributions carry up to five years. -/
theorem same_sum_three_answers :
    penalty .treasury (euros 60000) plain = none ∧
    (penalty .unionTreasury (euros 60000) plain).map Penalty.prisonHigh = some 12 ∧
    (penalty .socialSecurity (euros 60000) plain).map Penalty.prisonHigh = some 60 := by decide

/-- At exactly 120 000 euros there is no crime; one cent decides. -/
theorem one_cent :
    penalty .treasury (euros 120000) plain = none ∧ (penalty .treasury (euros 120000 + 1) plain).isSome = true ∧
    (penalty .treasury (euros 600000) plain).map Penalty.prisonLow = some 12 ∧
    (penalty .treasury (euros 600000 + 1) plain).map Penalty.prisonLow = some 24 := by decide

/-- A structure of straw men does not make a crime of a smaller sum. -/
theorem circumstances_need_the_sum (a : NatCents) (c : Circumstances) (h : a ≤ euros 120000) : penalty .treasury a c = none := by
  have : ¬ Victim.threshold .treasury < a := Nat.not_lt.mpr h
  simp [penalty, this, Victim.lesserThreshold]

/-! ## Which sums are added -/

inductive TaxRhythm where
  /-- Tax, withholding or return of a period of twelve months. -/
  | yearly
  /-- Of a shorter period, such as quarterly VAT: the calendar year counts. -/
  | shorter
  /-- One event, one tax. -/
  | single
  deriving DecidableEq, Repr

/-- Sums compared with the threshold. `sums`: what was defrauded in the periods of one calendar year, or the different heads of one event.
    [LO:1995:10 art. 305] «Si se trata de tributos, retenciones, ingresos a cuenta o devoluciones, periódicos o de declaración periódica, se estará a lo defraudado en cada período
    impositivo o de declaración, y si éstos son inferiores a doce meses, el importe de lo defraudado se referirá al año natural.» «b) En los demás supuestos, la
    cuantía se entenderá referida a cada uno de los distintos conceptos por los que un hecho imponible sea susceptible de liquidación.» In a criminal
    organisation, or for a sham business, the offence is ripe before the year ends: «No obstante lo anterior, en los casos en los que la defraudación se
    lleve a cabo en el seno de una organización o grupo criminal, o por personas o entidades que actúen bajo la apariencia de una actividad económica real sin
    desarrollarla de forma efectiva, el delito será perseguible desde el mismo momento en que se alcance la cantidad fijada en el apartado 1.» -/
def countedSums (r : TaxRhythm) (sums : List NatCents) : List NatCents :=
  match r with
  | .shorter => [sums.sum]
  | .yearly | .single => sums

def offences (r : TaxRhythm) (sums : List NatCents) (c : Circumstances) : Nat :=
  ((countedSums r sums).filter fun a => (penalty .treasury a c).isSome).length

/-- Four quarters of 35 000 euros are one crime; the same sums of four different yearly taxes are none. -/
theorem quarters_add_up :
    offences .shorter (List.replicate 4 (euros 35000)) plain = 1 ∧ offences .yearly (List.replicate 4 (euros 35000)) plain = 0 := by decide

/-- For the Social Security four calendar years count together: a moderate debt becomes a crime by mere time.
    [LO:1995:10 art. 307] «A los efectos de determinar la cuantía mencionada en el apartado anterior se estará al importe total defraudado durante cuatro años naturales.» -/
def socialSecuritySum (fourYears : List NatCents) : NatCents := (fourYears.take 4).sum

theorem small_debts_add_up :
    (penalty .socialSecurity (socialSecuritySum (List.replicate 4 (euros 13000))) plain).isSome = true ∧
    penalty .socialSecurity (euros 13000) plain = none := by decide

/-! ## Regularisation -/

/-- What can come first and make it too late. -/
structure Race where
  /-- The administration notifies the beginning of a check of this debt. -/
  checkNotified : Option Date
  /-- Complaint of the prosecutor, the State's attorney or another representative of the treasury. -/
  complaint : Option Date
  /-- Formal knowledge of proceedings begun by the prosecutor or the investigating judge. -/
  formalKnowledge : Option Date
  deriving DecidableEq, Repr

private def before (d : Date) : Option Date → Bool
  | none => true
  | some e => decide (d < e)

/-- Whether the offence falls away. The whole debt must be recognised and paid, with interest and surcharges, even if the administration could no longer
    assess it. [LO:1995:10 art. 305] «Se considerará regularizada la situación tributaria cuando se haya procedido por el obligado tributario al completo reconocimiento y pago de la
    deuda tributaria, antes de que por la Administración Tributaria se le haya notificado el inicio de actuaciones de comprobación o investigación tendentes a
    la determinación de las deudas tributarias objeto de la regularización o, en el caso de que tales actuaciones no se hubieran producido, antes de que el
    Ministerio Fiscal, el Abogado del Estado o el representante procesal de la Administración autonómica, foral o local de que se trate, interponga querella o
    denuncia contra aquél dirigida, o antes de que el Ministerio Fiscal o el Juez de Instrucción realicen actuaciones que le permitan tener conocimiento formal
    de la iniciación de diligencias.» «los efectos de la regularización prevista en el párrafo anterior resultarán aplicables cuando se satisfagan deudas
    tributarias una vez prescrito el derecho de la Administración a su determinación en vía administrativa»
    [L:2003:58 art. 252] «La Administración Tributaria no pasará el tanto de culpa a la jurisdicción competente ni remitirá el expediente al Ministerio Fiscal salvo que conste
    que el obligado tributario no ha regularizado su situación tributaria» «debiendo proceder el obligado tributario a la autoliquidación e ingreso simultáneo
    tanto de la cuota como de los intereses de demora y de los recargos legalmente devengados a la fecha del ingreso» -/
def regularized (paidOn : Date) (due paid : NatCents) (r : Race) : Bool :=
  decide (due ≤ paid) && before paidOn r.checkNotified && before paidOn r.complaint && before paidOn r.formalKnowledge

/-- Whether paying in time frees the offender at all. For the Social Security: [LO:1995:10 art. 307] «salvo que hubiere regularizado su situación ante la Seguridad Social en los términos del
    apartado 3 del presente artículo»; public aid must be repaid with interest: [LO:1995:10 art. 308] «se proceda a devolver las subvenciones o ayudas indebidamente percibidas o aplicadas,
    incrementadas en el interés de demora aplicable en materia de subvenciones desde el momento en que las percibió». Art. 306 has no such words. That art. 305.4 serves for the taxes of the
    Union too is a reading. -/
def Victim.paymentFrees : Victim → Bool
  | .treasury | .unionTreasury | .socialSecurity | .publicAid => true
  | .unionBudget => false

/-- Punishable after a payment on `paidOn`. -/
def stillPunishable (v : Victim) (amount : NatCents) (c : Circumstances) (paidOn : Date) (due paid : NatCents) (r : Race) : Bool :=
  (penalty v amount c).isSome && !(v.paymentFrees && regularized paidOn due paid r)

/-- FINDING: money wrongly kept from the budget of the Union cannot be put right by repaying it in time, however early; evaded taxes, contributions and subsidies can. -/
theorem no_way_back_for_the_union_budget :
    stillPunishable .unionBudget (euros 60000) plain ⟨2026, 2, 1⟩ (euros 70000) (euros 70000) ⟨none, none, none⟩ = true ∧
    stillPunishable .treasury (euros 700000) plain ⟨2026, 2, 1⟩ (euros 800000) (euros 800000) ⟨none, none, none⟩ = false := by decide

/-- It covers the false books behind the evasion too, but only for this debt.
    [LO:1995:10 art. 305] «impedirá que se le persiga por las posibles irregularidades contables u otras falsedades instrumentales que, exclusivamente en relación a la deuda
    tributaria objeto de regularización, el mismo pudiera haber cometido con carácter previo» -/
def falsityStillPunishable (debtRegularized onlyForThisDebt : Bool) : Bool := !(debtRegularized && onlyForThisDebt)

theorem part_payment_is_nothing (d : Date) (due paid : NatCents) (r : Race) (h : paid < due) : regularized d due paid r = false := by
  have : ¬ due ≤ paid := Nat.not_le.mpr h
  simp [regularized, this]

/-- The race is counted in days: paying the day before is in time, paying on the day of the notification is not taken as "before" it. The hours of that day, which the text would let
    decide, are not modelled. -/
theorem the_day_before :
    regularized ⟨2026, 5, 11⟩ 100 100 ⟨some ⟨2026, 5, 12⟩, none, none⟩ = true ∧
    regularized ⟨2026, 5, 12⟩ 100 100 ⟨some ⟨2026, 5, 12⟩, none, none⟩ = false := by decide

/-- Later the penalty can still be lowered by one or two degrees.
    [LO:1995:10 art. 305] «Los Jueces y Tribunales podrán imponer al obligado tributario o al autor del delito la pena inferior en uno o dos grados, siempre que, antes de que
    transcurran dos meses desde la citación judicial como imputado satisfaga la deuda tributaria y reconozca judicialmente los hechos.» -/
def milderPenaltyPossible (summoned paidAndAdmitted : Date) : Bool := decide (paidAndAdmitted ≤ civilExpiry summoned (.months 2))

/-- The last day of the two months still counts. -/
theorem last_day_for_milder : milderPenaltyPossible ⟨2026, 3, 2⟩ ⟨2026, 5, 2⟩ = true ∧ milderPenaltyPossible ⟨2026, 3, 2⟩ ⟨2026, 5, 3⟩ = false := by decide

/-! ## The crime outlives the tax -/

/-- Years after which the offence lapses.
    [LO:1995:10 art. 131] «A los diez, cuando la pena máxima señalada por la ley sea prisión o inhabilitación por más de cinco años y que no exceda de diez. A los cinco, los demás
    delitos, excepto los delitos leves y los delitos de injurias y calumnias, que prescriben al año.» The loss of aid is not counted as a disqualification
    (reading adopted). -/
def lapseYears (p : Penalty) : Nat := if 60 < p.prisonHigh then 10 else 5

/-- FINDING: the right to assess the tax ends after four years, the offence after five, or ten if aggravated. There are years in which nothing
    can be assessed any more and yet the evader can be sentenced; both statutes know it, since late payment still frees him. -/
theorem crime_outlives_tax (v : Victim) (a : NatCents) (c : Circumstances) (p : Penalty) (_ : penalty v a c = some p) :
    GeneralTax.LapsingRight.years .assess < lapseYears p := by
  have h : GeneralTax.LapsingRight.years .assess = 4 := rfl
  rw [h]; unfold lapseYears; split <;> omega

theorem aggravated_ten_years :
    (penalty .treasury (euros 700000) plain).map lapseYears = some 10 ∧ (penalty .treasury (euros 500000) plain).map lapseYears = some 5 := by decide

/-! ## Books, benefits, companies -/

/-- Offence of false or missing books, prison of five to seven months.
    [LO:1995:10 art. 310] «Será castigado con la pena de prisión de cinco a siete meses el que estando obligado por ley tributaria a llevar contabilidad mercantil, libros o registros
    fiscales: a) Incumpla absolutamente dicha obligación en régimen de estimación directa de bases tributarias. b) Lleve contabilidades distintas que, referidas a una
    misma actividad y ejercicio económico, oculten o simulen la verdadera situación de la empresa.» «requerirá que se hayan omitido las declaraciones tributarias o que
    las presentadas fueren reflejo de su falsa contabilidad y que la cuantía, en más o menos, de los cargos o abonos omitidos o falseados exceda, sin
    compensación aritmética entre ellos, de 240.000 euros por cada ejercicio económico» -/
def booksOffence (noBooksUnderDirectAssessment doubleBooks falseOrMissingEntries returnsMissingOrFalse : Bool) (entries : NatCents) : Bool :=
  noBooksUnderDirectAssessment || doubleBooks || (falseOrMissingEntries && returnsMissingOrFalse && decide (euros 240000 < entries))

/-- Social benefits obtained by deceit: no threshold. `noSpecialGravity` is a finding of the court. Prison in months, `none` where only a fine is due.
    [LO:1995:10 art. 307-ter] «será castigado con la pena de seis meses a tres años de prisión. Cuando los hechos, a la vista del importe defraudado, de los medios empleados y de las
    circunstancias personales del autor, no revistan especial gravedad, serán castigados con una pena de multa del tanto al séxtuplo.» «Cuando el valor de las
    prestaciones fuera superior a cincuenta mil euros o hubiera concurrido cualquiera de las circunstancias a que se refieren las letras b) o c) del apartado 1 del
    artículo 307 bis, se impondrá una pena de prisión de dos a seis años y multa del tanto al séxtuplo.» -/
def benefitFraudPrison (value : NatCents) (c : Circumstances) (noSpecialGravity : Bool) : Option (Nat × Nat) :=
  if euros 50000 < value ∨ c.criminalOrganization = true ∨ c.concealingStructure = true then some (24, 72)
  else if noSpecialGravity then none
  else some (6, 36)

/-- Paying the benefits back in time frees from this offence, and from the forgeries made only for it. `due`: the value received with yearly interest at the legal rate plus two
    points from the day it was received; the race is that of a tax debt, with an inspection of the benefits in the place of the tax check.
    [LO:1995:10 art. 307-ter] «Quedará exento de responsabilidad criminal en relación con las conductas descritas en los apartados anteriores el que reintegre una cantidad equivalente
    al valor de la prestación recibida incrementada en un interés anual equivalente al interés legal del dinero aumentado en dos puntos porcentuales, desde el momento en que
    las percibió, antes de que se le haya notificado la iniciación de actuaciones de inspección y control en relación con las mismas o, en el caso de que tales actuaciones
    no se hubieran producido, antes de que el Ministerio Fiscal, el Abogado del Estado, el Letrado de la Seguridad Social, o el representante de la Administración
    autonómica o local de que se trate, interponga querella o denuncia contra aquél dirigida o antes de que el Ministerio Fiscal o el Juez de Instrucción realicen
    actuaciones que le permitan tener conocimiento formal de la iniciación de diligencias.» -/
def benefitFraudExempt (repaidOn : Date) (due repaid : NatCents) (r : Race) : Bool := regularized repaidOn due repaid r

theorem repaid_before_the_inspection :
    benefitFraudExempt ⟨2026, 2, 10⟩ (euros 10500) (euros 10500) ⟨some ⟨2026, 2, 11⟩, none, none⟩ = true ∧
    benefitFraudExempt ⟨2026, 2, 10⟩ (euros 10500) (euros 10000) ⟨none, none, none⟩ = false := by decide

/-- Fine of a company for an offence of its people, in multiples of the sum.
    [LO:1995:10 art. 310-bis] «a) Multa del tanto al doble de la cantidad defraudada o indebidamente obtenida, si el delito cometido por la persona física tiene prevista una pena de
    prisión de más de dos años. b) Multa del doble al cuádruple de la cantidad defraudada o indebidamente obtenida, si el delito cometido por la persona física
    tiene prevista una pena de prisión de más de cinco años. c) Multa de seis meses a un año, en los supuestos recogidos en el artículo 310.» It always loses public aid
    and tax benefits: «durante el período de tres a seis años». Letter c), for false or missing books, is a fine by time and not in this function. -/
def companyFine (p : Penalty) : Option (Nat × Nat) :=
  if 60 < p.prisonHigh then some (2, 4) else if 24 < p.prisonHigh then some (1, 2) else none

/-- FINDING: for the lesser offences, up to 100 000 euros of customs duty or public aid, the list has no fine for the company at all, while the
    person who acted for it can be fined up to three times the sum: their prison does not exceed two years, and letter a) begins above that. -/
theorem no_company_fine_for_lesser_offences :
    (penalty .unionTreasury (euros 90000) plain).bind companyFine = none ∧
    (penalty .unionTreasury (euros 90000) plain).map Penalty.fineHigh = some 3 ∧
    (penalty .unionTreasury (euros 100001) plain).bind companyFine = some (1, 2) ∧
    (penalty .treasury (euros 700000) plain).bind companyFine = some (2, 4) := by decide

/-! ## What the administration does meanwhile -/

/-- Reasons for sending the case to the court without an assessment.
    [L:2003:58 art. 251] «a) Cuando la tramitación de la liquidación administrativa pueda ocasionar la prescripción del delito con arreglo a los plazos previstos en el artículo 131
    del Código Penal. b) Cuando de resultas de la investigación o comprobación, no pudiese determinarse con exactitud el importe de la liquidación o no
    hubiera sido posible atribuirla a un obligado tributario concreto. c) Cuando la liquidación administrativa pudiese perjudicar de cualquier forma la
    investigación o comprobación de la defraudación.»
    [L:2003:58 art. 250] «Salvo en los casos a que se refiere el artículo siguiente, procederá dictar liquidación de los elementos de la obligación tributaria objeto de
    comprobación, separando en liquidaciones diferentes aquellos que se encuentren vinculados con el posible delito contra la Hacienda Pública y aquellos que no se
    encuentren vinculados» -/
def assessesDespiteCrime (crimeMightLapse amountOrPersonUnclear wouldHarmInvestigation : Bool) : Bool :=
  !(crimeMightLapse || amountOrPersonUnclear || wouldHarmInvestigation)

/-- Part of an assessment made when a crime is suspected. -/
inductive Part where
  | linkedToCrime | other
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 254] «no procederá recurso o reclamación en vía administrativa, sin perjuicio del ajuste que proceda con arreglo a lo que se determine en el proceso penal» «Frente
    a la liquidación que resulte de la regularización de los elementos y cuantías que no se encuentren vinculados con el posible delito, cabrá interponer los
    recursos y reclamaciones previstos en el Título V de esta Ley.» -/
def Part.administrativeAppeal : Part → Bool
  | .linkedToCrime => false
  | .other => true

/-- Last day to pay the part linked to the crime: the period begins with the notice sent once the complaint is admitted.
    [L:2003:58 art. 255] «no paralizará las actuaciones administrativas dirigidas al cobro de la deuda tributaria liquidada, salvo que el Juez hubiere acordado la suspensión de
    las actuaciones de ejecución» «Una vez que conste admitida la denuncia o querella por delito contra la Hacienda Pública, la Administración Tributaria procederá a
    notificar al obligado tributario el inicio del período voluntario de pago requiriéndole para que realice el ingreso de la deuda tributaria liquidada en los
    plazos a que se refiere el artículo 62.2 de esta Ley.» There is no appeal but there is a duty to pay: only the judge can suspend it.
    Observations on the proposal are due in calendar days: [L:2003:58 art. 253] «en el plazo de 15 días naturales, contados a partir del siguiente al de notificación de la propuesta». -/
def payLinkedPartUntil (p : Place) (noticeAfterAdmission : Date) : Date := GeneralTax.voluntaryDeadline p noticeAfterAdmission
def observationsUntil (p : Place) (proposalNotified : Date) : Date := adminExpiry p proposalNotified (.days 15)

inductive Judgment where
  | convicted
  /-- No offence because no tax was owed. -/
  | acquittedNoTax
  /-- No offence for another reason, such as lack of intent. -/
  | acquittedOtherwise
  deriving DecidableEq, Repr

/-- After the judgment: is an administrative penalty for the same facts possible, and what becomes of the assessment?
    [L:2003:58 art. 250] «La sentencia condenatoria de la autoridad judicial impedirá la imposición de sanción administrativa por los mismos hechos. De no haberse apreciado la
    existencia de delito, la Administración Tributaria iniciará, cuando proceda, el procedimiento sancionador administrativo de acuerdo con los hechos que los
    tribunales hubieran considerado probados.»
    [L:2003:58 art. 257] «b) Si en el proceso penal no se apreciara finalmente la existencia de delito por inexistencia de la obligación tributaria, la liquidación administrativa
    será anulada» «procederá la retroacción de las actuaciones inspectoras al momento anterior en el que se dictó la propuesta de liquidación vinculada a delito» -/
def Judgment.penaltyPossible : Judgment → Bool
  | .acquittedOtherwise => true
  | .convicted | .acquittedNoTax => false

def Judgment.debt (j : Judgment) (foundByCourt : NatCents) (newAssessment : NatCents) : NatCents :=
  match j with
  | .convicted => foundByCourt
  | .acquittedNoTax => 0
  | .acquittedOtherwise => newAssessment

/-- Nobody is punished twice, and an acquittal for lack of intent does not end the matter. -/
theorem acquittal_can_leave_a_penalty (j : Judgment) : j.penaltyPossible = true ↔ j = .acquittedOtherwise := by cases j <;> decide

/-- Who helped in the crime answers jointly for the tax assessed, once accused or convicted.
    [L:2003:58 art. 258] «Serán responsables solidarios de la deuda tributaria liquidada conforme a lo preceptuado en el artículo 250.2 de esta Ley quienes hubieran sido
    causantes o hubiesen colaborado activamente en la realización de los actos que den lugar a dicha liquidación y se encuentren imputados en el proceso penal
    iniciado por el delito denunciado o hubieran sido condenados como consecuencia del citado proceso.» -/
def helperLiable (helped accusedOrConvicted acquittedLater : Bool) : Bool := helped && accusedOrConvicted && !acquittedLater

end SpanishLaw.Tax.TaxOffences
