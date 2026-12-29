import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Interest: legal rate, default, interest on interest, usury

When interest is owed on money, at which rate, whether it bears interest itself, and when a loan is void as usurious. Payments between businesses are in
`LatePayment`; interest in contracts with consumers has limits of its own beyond the one modelled here.

COVERS CC 1108, 1109, 1755, 1756
COVERS CCOM 314-317, 319
COVERS L:1984:24 1, 2
COVERS BOE-A-1908-5579 1-16
COVERS L:2011:16 20
LEFT OUT CC 1109: pawn banks and savings banks, which follow their own rules
LEFT OUT CCOM 316: loans in kind and in securities
LEFT OUT BOE-A-1908-5579 4: loans older than the Act
LEFT OUT BOE-A-1908-5579 7, 14, 16: central register, criminal liability for simulated statements, repeal
LEFT OUT LH 114: how many years of interest a hypothec secures, and how it is capitalised in an execution
LEFT OUT L:2019:5 25: the same exception for executions
LEFT OUT L:2019:5 dt-1: early repayment and acceleration of older loans
LEFT OUT L:2011:16 20: information to the consumer about a tacit overdraft
LEFT OUT L:2000:1 576: partial reversal of a judgment, and public treasuries
-/

namespace SpanishLaw.Civil.Interest

open SpanishLaw.Core

/-! ## The legal rate -/

/-- One rate and the first day of the act that sets it. -/
structure RateEntry where
  since : Date
  /-- Last day for which an act names this rate. For 2019 and 2020 no budget act was passed, so within the entry that runs to 2022 those two years rest on the extension too. -/
  namedUntil : Date
  bps : BasisPoints
  deriving DecidableEq, Repr

/-- The rates in the budget acts, latest first, one entry for each change of the rate.
    [L:1984:24 art. 1] «El interés legal del dinero se determinará en la Ley de Presupuestos Generales del Estado. El Gobierno, atendiendo a la evolución de los tipos de interés de la Deuda Pública, podrá revisar el tipo de interés fijado en el ejercicio por la Ley de Presupuestos Generales del Estado.»
    [L:2022:31 art. da-42] «este queda establecido en el 3,25 por ciento hasta el 31 de diciembre del año 2023»
    [L:2021:22 art. da-46] «éste queda establecido en el 3,00 por ciento hasta el 31 de diciembre del año 2022»
    [L:2020:11 art. da-49] «este queda establecido en el 3,00 por ciento hasta el 31 de diciembre del año 2021»
    [L:2018:6 art. da-57] «éste queda establecido en el 3,00 por ciento hasta el 31 de diciembre del año 2018»
    [L:2017:3 art. da-44] «éste queda establecido en el 3,00 por ciento durante la vigencia de esta Ley»
    [L:2015:48 art. da-34] «éste queda establecido en el 3,00 por ciento hasta el 31 de diciembre del año 2016»
    [L:2014:36 art. da-32] «éste queda establecido en el 3,50 por ciento hasta el 31 de diciembre del año 2015»
    [L:2013:22 art. da-32] «éste queda establecido en el 4 por ciento hasta el 31 de diciembre del año 2014»
    [L:2012:17 art. da-39] «éste queda establecido en el 4 por ciento hasta el 31 de diciembre del año 2013»
    [L:2012:2 art. da-13] «éste queda establecido en el 4 por ciento hasta el 31 de diciembre del año 2012»
    [L:2010:39 art. da-17] «éste queda establecido en el 4 por ciento hasta el 31 de diciembre del año 2011»
    [L:2009:26 art. da-18] «éste queda establecido en el 4 por ciento hasta el 31 de diciembre del año 2010»
    [L:2008:2 art. da-27] «éste queda establecido en el 4 por ciento hasta el 31 de diciembre del año 2009» (this wording from 1 April 2009) -/
def rateTable : List RateEntry :=
  [⟨⟨2023, 1, 1⟩, ⟨2023, 12, 31⟩, 325⟩, ⟨⟨2016, 1, 1⟩, ⟨2022, 12, 31⟩, 300⟩, ⟨⟨2015, 1, 1⟩, ⟨2015, 12, 31⟩, 350⟩, ⟨⟨2009, 4, 1⟩, ⟨2014, 12, 31⟩, 400⟩]

/-- Last day for which the texts used here answer: no budget act later than that for 2023 is among them. -/
def textsUntil : Date := ⟨2026, 12, 31⟩

/-- The legal rate of a day; `none` before 1 April 2009 and after the texts end. In a year without a budget act the last one goes on:
    [CE art. 134] «se considerarán automáticamente prorrogados los Presupuestos del ejercicio anterior hasta la aprobación de los nuevos». No later act or decree-law among the consolidated texts names a rate; the preambles of the decree-laws on pensions (RDL 9/2024, 3/2026, 46/2026) call the Act 31/2022 extended for 2025, 2026 and 2027. After 2026 the rate of 2023 stands for as long as no new budget act and no revision by the Government comes. -/
def legalRate (on : Date) : Option BasisPoints :=
  if textsUntil < on then none else (rateTable.find? (fun e => decide (e.since ≤ on))).map RateEntry.bps

theorem legal_rate_history :
    legalRate ⟨2026, 12, 29⟩ = some 325 ∧ legalRate ⟨2022, 12, 31⟩ = some 300 ∧ legalRate ⟨2015, 6, 1⟩ = some 350 ∧
    legalRate ⟨2014, 12, 31⟩ = some 400 ∧ legalRate ⟨2009, 3, 31⟩ = none := by decide

/-- FINDING: for the years 2024 to 2026 no act names a legal rate (nor did one for 2019 and 2020). The words of the last one end on 31 December 2023; that 3.25 % still applies follows only from the automatic extension of the budget in art. 134 of the Constitution, if it is read to carry the additional
    provisions of the budget act along with its figures. -/
theorem rate_lives_on_extension :
    legalRate ⟨2024, 1, 1⟩ = some 325 ∧ (rateTable.all fun e => decide (e.namedUntil < ⟨2024, 1, 1⟩)) = true := by decide

/-- Simple interest for a number of days, rounded to the nearest cent. The acts give yearly rates and do not say how the days of a year are counted: `yearDays` (360, 365 or 366) is an input. -/
def simpleInterest (principal : NatCents) (rate : BasisPoints) (days yearDays : Nat) : NatCents :=
  divRound (principal * rate * days) (10000 * yearDays) .halfUp

theorem interest_grows (p r d e y : Nat) (h : d ≤ e) : simpleInterest p r d y ≤ simpleInterest p r e y := by
  unfold simpleInterest divRound
  split
  · exact Nat.le_refl _
  · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

/-- 10 000 euros for a year at the legal rate of 2026. -/
theorem legal_interest_example : simpleInterest (euros 10000) 325 365 365 = euros 325 := by decide

/-! ## Whether interest is owed at all -/

inductive Agreement where
  | none_ | oral | written
  deriving DecidableEq, Repr

inductive Loan where
  | civil | commercial
  deriving DecidableEq, Repr

/-- Whether a loan bears interest before it is due.
    [CC art. 1755] «No se deberán intereses sino cuando expresamente se hubiesen pactado.»
    [CCOM art. 314] «Los préstamos no devengarán interés si no se hubiere pactado por escrito.» -/
def loanBearsInterest (l : Loan) (a : Agreement) : Bool :=
  match l, a with
  | _, .none_ => false
  | .civil, _ => true
  | .commercial, .written => true
  | .commercial, .oral => false

/-- Between merchants the spoken word on interest is worth less than between private persons. -/
theorem oral_interest : loanBearsInterest .civil .oral = true ∧ loanBearsInterest .commercial .oral = false := by decide

/-- Capital still owed after the borrower paid interest that was never agreed: the payment is lost to him and does not lower the capital.
    [CC art. 1756] «El prestatario que ha pagado intereses sin estar estipulados, no puede reclamarlos ni imputarlos al capital.» -/
def capitalAfterUnagreedInterest (capital _interestPaid : NatCents) : NatCents := capital

/-! ## Default interest -/

/-- Which rule sets the default interest. -/
inductive Regime where
  /-- Any debt of money without a special law, with the rate agreed for the case of default and the ordinary rate agreed, if there are any. `.commercial` is a commercial loan, the only debt of which art. 316 of the Code of Commerce speaks; for the price of a commercial sale see `CommercialSale.lateInterest`. -/
  | general (kind : Loan) (agreedForDefault agreedOrdinary : Option BasisPoints)
  /-- Loan taken by a natural person and secured on immovables for residential use, with its ordinary rate. Contracts signed before 16 June 2019 are not covered in general:
      [L:2019:5 art. dt-1] «Esta Ley no será de aplicación a los contratos de préstamo suscritos con anterioridad a su entrada en vigor.»
      «No obstante, las previsiones de esta Ley resultarán de aplicación a aquellos contratos celebrados con anterioridad si son objeto de novación o de subrogación con posterioridad a su entrada en vigor.» -/
  | residentialMortgage (remuneratory : BasisPoints) (agreed : Option BasisPoints)
  /-- Payment between businesses or with the administration, and consumer credit: other modules. -/
  | specialLaw
  deriving DecidableEq, Repr

/-- Rate for a debtor in default; `legal`: the legal rate. An agreed rate can still be void as unfair or usurious.
    [CC art. 1108] «Si la obligación consistiere en el pago de una cantidad de dinero, y el deudor incurriere en mora, la indemnización de daños y perjuicios, no habiendo pacto en contrario, consistirá en el pago de los intereses convenidos, y a falta de convenio, en el interés legal.»
    [L:1984:24 art. 2] «el interés que, salvo estipulación en contrario, deberá pagarse por el deudor constituido legítimamente en mora y en los demás casos en que aquél sea exigible con arreglo a las Leyes, será el determinado conforme a lo previsto en el artículo anterior»
    [CCOM art. 316] «deberán satisfacer desde el día siguiente al del vencimiento el interés pactado para este caso o, en su defecto, el legal»
    So the ordinary rate that was agreed goes on under the Civil Code, while the Code of Commerce asks for a rate agreed for this very case.
    [LH art. 114] «En el caso de préstamo o crédito concluido por una persona física que esté garantizado mediante hipoteca sobre bienes inmuebles para uso residencial, el interés de demora será el interés remuneratorio más tres puntos porcentuales a lo largo del período en el que aquel resulte exigible.»
    «Las reglas relativas al interés de demora contenidas en este párrafo no admitirán pacto en contrario.»
    [L:2019:5 art. 25] «Las reglas relativas al interés de demora contenidas en este artículo no admitirán pacto en contrario.» -/
def defaultRate (r : Regime) (legal : BasisPoints) : Option BasisPoints :=
  match r with
  | .general .civil d o => some (d.getD (o.getD legal))
  | .general .commercial d _ => some (d.getD legal)
  | .residentialMortgage rem _ => some (rem + 300)
  | .specialLaw => none

/-- FINDING: a merchant who lends at a high rate and forgets the clause on default loses by the default of his debtor: the rate falls to the legal one the day after the loan is due (art. 316 of the Code of Commerce), while a private lender keeps the agreed one (art. 1108 of the Civil Code). It rests on reading [CCOM art. 316] «el interés pactado para este caso» as the rate agreed for the delay, not the ordinary one. -/
theorem default_can_make_a_loan_cheaper (ordinary legal : Nat) (h : legal < ordinary) :
    ∃ m p, defaultRate (.general .commercial none (some ordinary)) legal = some m ∧ defaultRate (.general .civil none (some ordinary)) legal = some p ∧ m < ordinary ∧ p = ordinary :=
  ⟨legal, ordinary, rfl, rfl, h, rfl⟩

/-- For a home loan the clause on default interest is written in vain, high or low. -/
theorem home_loan_rate_is_fixed (r l : BasisPoints) (a b : Option BasisPoints) :
    defaultRate (.residentialMortgage r a) l = defaultRate (.residentialMortgage r b) l := rfl

/-- On what default interest is counted in a home loan: never on the whole loan while only instalments are overdue.
    [LH art. 114] «El interés de demora sólo podrá devengarse sobre el principal vencido y pendiente de pago y no podrá ser capitalizado en ningún caso» -/
def homeLoanBase (overduePrincipal _notYetDue : NatCents) : NatCents := overduePrincipal

/-- Yearly rate from the judgment of first instance, unless an agreement or a special law gives another.
    [L:2000:1 art. 576] «Desde que fuere dictada en primera instancia, toda sentencia o resolución que condene al pago de una cantidad de dinero líquida determinará, en favor del acreedor, el devengo de un interés anual igual al del interés legal del dinero incrementado en dos puntos o el que corresponda por pacto de
    las partes o por disposición especial de la ley.» -/
def rateAfterJudgment (legal : BasisPoints) (agreedOrSpecial : Option BasisPoints) : BasisPoints := agreedOrSpecial.getD (legal + 200)

/-- Losing in court makes a debt without agreed interest dearer by two points. -/
theorem judgment_makes_dearer (legal : Nat) :
    defaultRate (.general .civil none none) legal = some legal ∧ rateAfterJudgment legal none = legal + 200 := ⟨rfl, rfl⟩

theorem rates_2026 : (legalRate ⟨2026, 7, 1⟩).map (rateAfterJudgment · none) = some 525 := by decide

/-! ## Overdraft -/

/-- Whether the annual rate (TAE) charged to a consumer for a tacit overdraft (*descubierto tácito*) keeps the ceiling; `none` for a day without a known legal rate. A higher rate is forbidden whatever the contract says. The same rule as `ConsumerCredit.overdraftRateOk`.
    [L:2011:16 art. 20] «En ningún caso podrá aplicarse a los créditos que se concedan en forma de descubiertos a los que se refiere este artículo un tipo de interés que dé lugar a una tasa anual equivalente superior a 2,5 veces el interés legal del dinero.»
    The Act is repealed from 25 January 2027 by the decree on consumer credit of 2026, but its transitional provision 11 keeps this article until the regulation comes, and its art. 72 puts the same two and a half times on interest and opening charges together from 25 February 2027. -/
def overdraftRateAllowed (annualRate : BasisPoints) (on : Date) : Option Bool := (legalRate on).map fun l => decide (2 * annualRate ≤ 5 * l)

/-- In 2026 the ceiling is 8.125 %. -/
theorem overdraft_example : overdraftRateAllowed 812 ⟨2026, 7, 1⟩ = some true ∧ overdraftRateAllowed 813 ⟨2026, 7, 1⟩ = some false := by decide

/-! ## Interest on interest -/

/-- Whether overdue interest bears interest itself, at the legal rate.
    [CC art. 1109] «Los intereses vencidos devengan el interés legal desde que son judicialmente reclamados, aunque la obligación haya guardado silencio sobre este punto. En los negocios comerciales se estará a lo que dispone el Código de Comercio.»
    [CCOM art. 317] «Los intereses vencidos y no pagados no devengarán intereses. Los contratantes podrán, sin embargo, capitalizar los intereses líquidos y no satisfechos, que, como aumento de capital devengarán nuevos réditos.»
    [CCOM art. 319] «Interpuesta una demanda, no podrá hacerse la acumulación de interés al capital para exigir mayores réditos.»
    Reading adopted: under the Civil Code the parties may agree on it as well, since nothing forbids it (art. 1255). -/
def interestOnInterest (l : Loan) (claimedInCourt capitalisationAgreed homeLoanDefault : Bool) : Bool :=
  if homeLoanDefault then false
  else match l with
    | .civil => claimedInCourt || capitalisationAgreed
    | .commercial => capitalisationAgreed && !claimedInCourt

/-- The lawsuit makes interest fertile for a private lender and not for a merchant. -/
theorem lawsuit_and_compound_interest : interestOnInterest .civil true false false = true ∧ interestOnInterest .commercial true false false = false := by decide

/-! ## Usury -/

/-- What art. 1 of the Act of 1908 asks. -/
structure UsuryFacts where
  notablyAboveNormal : Finding
  manifestlyDisproportionate : Finding
  /-- Conditions that make the interest leonine. -/
  leonineConditions : Finding
  /-- Grounds to think that the borrower accepted because of distress, inexperience or limited mental faculties. -/
  weaknessExploited : Finding
  /-- The contract states more than was handed over. -/
  statesMoreThanLent : Bool
  /-- Credit under the cost caps of the consumer credit decree and within them: see `costCapShields`. -/
  withinCostCap : Bool
  deriving DecidableEq, Repr

/-- Two ways to read one sentence: whether the borrower's weakness is needed for both alternatives or only for the second. -/
inductive Reading where
  | weaknessOnlyForLeonine | weaknessForBoth
  deriving DecidableEq, Repr

def conj (a b : Option Bool) : Option Bool :=
  match a, b with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def disj (a b : Option Bool) : Option Bool :=
  match a, b with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def ofFinding (f : Finding) : Option Bool := f.decide true false

/-- Whether the loan is void; `none` while a finding that matters is open.
    [BOE-A-1908-5579 art. 1] «Será nulo todo contrato de préstamo en que se estipule un interés notablemente superior al normal del dinero y manifiestamente desproporcionado con las circunstancias del caso o en condiciones tales que resulte aquél leonino, habiendo motivos para estimar que ha sido
    aceptado por el prestatario a causa de su situación angustiosa, de su inexperiencia o de lo limitado de sus facultades mentales. Será igualmente nulo el contrato en que se suponga recibida mayor cantidad que la verdaderamente entregada, cualesquiera que sean su entidad y circunstancias.»
    [CCOM art. 315] «Podrá pactarse el interés del préstamo, sin tasa ni limitación de ninguna especie.»: the Act of 1908 is later and speaks of every loan. -/
def usurious (r : Reading) (u : UsuryFacts) : Option Bool :=
  if u.statesMoreThanLent then some true
  else if u.withinCostCap then some false
  else
    let high := conj (ofFinding u.notablyAboveNormal) (ofFinding u.manifestlyDisproportionate)
    let leonine := ofFinding u.leonineConditions
    let weak := ofFinding u.weaknessExploited
    match r with
    | .weaknessOnlyForLeonine => disj high (conj leonine weak)
    | .weaknessForBoth => conj (disj high leonine) weak

/-- FINDING: the text does not settle whether a rate far above the normal one is enough. With such a rate, taken by a borrower who was neither in distress nor inexperienced, the two readings of the one sentence give opposite results; and whatever is usurious under the narrow reading is so under
    the wide one. -/
theorem readings_part (l : Finding) :
    usurious .weaknessOnlyForLeonine ⟨.established, .established, l, .denied, false, false⟩ = some true ∧
    usurious .weaknessForBoth ⟨.established, .established, l, .denied, false, false⟩ = some false := by cases l <;> decide

theorem narrow_reading_implies_wide (u : UsuryFacts) (h : usurious .weaknessForBoth u = some true) : usurious .weaknessOnlyForLeonine u = some true := by
  obtain ⟨a, b, c, d, e, f⟩ := u
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> first | decide | (revert h; decide)

/-- Whether the cost cap for consumer credit shields the rate from the Act of 1908. The provision has stood since 25 November 2026, but by the final provisions of the decree it takes effect for high-cost credit three months after publication, on 25 February 2027, and for other
    credit with the regulation that develops the caps: `regulationSince`.
    [RDL:2026:44 art. da-12] «El tipo de interés estipulado en un contrato de crédito sujeto al ámbito de aplicación del libro primero de este real decreto-ley que cumpla con las limitaciones de coste de su capítulo III del título II y las normas que lo desarrollen, no constituirá, en todo caso, un interés
    notablemente superior al normal del dinero, ni manifiestamente desproporcionado con las circunstancias del caso o en condiciones tales que resulte aquél leonino» -/
def costCapShields (consumerCreditWithinCap highCostCredit : Bool) (regulationSince : Option Date) (on : Date) : Bool :=
  consumerCreditWithinCap &&
    (if highCostCredit then decide (⟨2027, 2, 25⟩ ≤ on)
     else match regulationSince with
      | some d => decide (d ≤ on)
      | none => false)

/-- Not even the cap saves a contract that states more than was lent. -/
theorem overstated_loan_is_always_void (r : Reading) (u : UsuryFacts) (h : u.statesMoreThanLent = true) : usurious r u = some true := by simp [usurious, h]

/-- What the Act covers. [BOE-A-1908-5579 art. 9] «Lo dispuesto por esta ley se aplicará a toda operación sustancialmente equivalente a un préstamo de dinero, cualesquiera que sea la forma que revista el contrato y la garantía que para su cumplimiento se haya ofrecido.»
    Pawn shops: [BOE-A-1908-5579 art. 15] «se regirán por las leyes o Reglamentos especiales dictados o que se dicten» -/
inductive Operation where
  | loan
  /-- Whether in substance it is equal to a loan of money: sale with repurchase, instalment credit, card credit. -/
  | other (equivalent : Finding)
  | pawnShop
  deriving DecidableEq, Repr

def usuryActCovers : Operation → Option Bool
  | .loan => some true
  | .other e => e.decide true false
  | .pawnShop => some false

/-- After the loan is declared void: what the borrower still owes, and what the lender gives back.
    [BOE-A-1908-5579 art. 3] «el prestatario estará obligado a entregar tan sólo la suma recibida; y si hubiera satisfecho parte de aquélla y los intereses vencidos, el prestamista devolverá al prestatario lo que, tomando en cuenta el total de lo percibido, exceda del capital prestado» -/
def usurySettlement (received paidInAll : NatCents) : NatCents × NatCents := (received - paidInAll, paidInAll - received)

/-- The lender ends with exactly the capital, never a cent of interest. -/
theorem lender_gets_the_capital_only (r p : Nat) : p + (usurySettlement r p).1 = r + (usurySettlement r p).2 := by
  simp only [usurySettlement]; dsimp only [NatCents] at *; omega

/-- 3 000 euros received, 4 100 paid over the years: 1 100 come back. -/
theorem usury_example : usurySettlement (euros 3000) (euros 4100) = (0, euros 1100) := by decide

/-- Other sanctions. [BOE-A-1908-5579 art. 1] «Será también nula la renuncia del fuero propio, dentro de la población, hecha por el deudor en esta clase de contratos.»
    [BOE-A-1908-5579 art. 5] «A todo prestamista a quien, conforme a los preceptos de esta ley, se anulen tres o más contratos de préstamos hechos con posterioridad a la promulgación de la misma, se le impondrá como corrección disciplinaria una multa de 500 a 5.000 pesetas»
    [BOE-A-1908-5579 art. 6] «Esta corrección será impuesta por el mismo Tribunal que declare la nulidad del contrato de préstamo.»
    [BOE-A-1908-5579 art. 11] «El que no pudiendo tratar con persona incapacitada legalmente para contraer obligaciones intente ligarlo al cumplimiento de una, mediante un compromiso de honor u otro procedimiento análogo, incurrirá en la pena que marca el art. 5.º» -/
def usurerFined (loansAnnulled : Nat) : Bool := decide (3 ≤ loansAnnulled)

/-- Loans to a minor: who must prove. [BOE-A-1908-5579 art. 10] «El prestamista que contrate con un menor se supondrá que sabía que lo era, a menos que pruebe haber tenido motivos racionales y suficientes para creer que era mayor de edad.» -/
def lenderDeemedToKnowMinority (provesReasonableBelief : Bool) : Bool := !provesReasonableBelief

end SpanishLaw.Civil.Interest
