import SpanishLaw.Business.ConsumerCredit
import SpanishLaw.Civil.InstalmentSale

/-!
# Consumer credit in default: late interest, charges, early maturity; the instalment and the annual rate by months

What the texts say today about a consumer who pays late, and what they say from 25 January 2027. TODAY THE TEXTS ARE NEARLY SILENT: Ley 16/2011 only wants the default rate and the consequences of
non-payment written in the contract, and caps the rate of tacit overdrafts; it has no ceiling for default interest and no number of unpaid instalments for early maturity. Only the sale by instalments has such
a number (Ley 28/1998). For the rest a clause is measured by the consumer code, and the court decides. Real Decreto-ley 44/2026 fills both gaps from 25 January 2027 for the credit that falls under its first book,
and repeals Ley 16/2011 on that day: what is quoted here from the act of 2011 is for contracts signed before.
Home loans have rules of their own (`Civil/Interest`, `Civil/MortgageCredit`); usury is in `Civil/Interest.usurious`.

COVERS L:2011:16 16, 20, 32
COVERS L:1998:28 2, 10, 11, 14
COVERS RDL:2026:44@2027-03-01 4, 57, 58, 70, da-5, dt-1, dt-2, dt-3, dd-unica
LEFT OUT RDL:2026:44 4: most of the kinds of credit left out, one input here; the exception for small deferred payments
LEFT OUT RDL:2026:44 70: services tied to the credit; the figures that the Banco de España will publish
LEFT OUT L:2011:16 16: the other items of the contract
LEFT OUT L:2011:16 20: information on a tacit overdraft
LEFT OUT L:2011:16 32: costs of accounts and cards, variable rates
LEFT OUT L:1998:28 10: settlement after the end of the sale, see `Civil/InstalmentSale`
LEFT OUT CC 1129: a debtor who becomes insolvent or lets the securities fall loses the term, see `Civil/Obligations`
LEFT OUT RDLEG:2007:1 82, 83, 85: the test of unfairness is in `Business/UnfairTerms`
LEFT OUT RDL:2026:44 57: end of accessory insurance
LEFT OUT RDL:2026:44 58: charges of overdraft facilities, thresholds left to a regulation
LEFT OUT RDL:2026:44 66: plan of payments for vulnerable consumers when the loan is sold
LEFT OUT RDL:2026:44 dt-1: exceptions for single draws above the limit; sale of loans
LEFT OUT RDL:2026:44 dt-2: consent of the consumer to the changes; end of the credit instead of the new limit
LEFT OUT RDL:2026:44 dt-3: credit of high cost; novations
-/

namespace SpanishLaw.Business.ConsumerCreditDefault

open SpanishLaw.Core SpanishLaw.Business

/-- First day of the new rules on default. [RDL:2026:44@2027-03-01 art. df-14] «Este real decreto-ley entrará en vigor a los dos meses de su publicación» -/
def newRulesFrom : Date := ⟨2027, 1, 25⟩

/-- [RDL:2026:44@2027-03-01 art. dd-unica] «Quedan derogadas cuantas disposiciones de igual o inferior rango se opongan a lo dispuesto en este real decreto-ley y, en particular: a) La Ley 16/2011, de 24 de junio.»
    Reading adopted: contracts signed before keep the act of 2011 where the decree-law does not apply to them; no provision says so in words. -/
def actOf2011Governs (signed : Date) : Bool := decide (signed < newRulesFrom)

/-- Whether the size of the credit keeps it in the first book of the decree-law, one of the conditions of `inBookOne` below. `homeWorksWithoutMortgage`: it pays the renovation of a home, without a mortgage or other right on land.
    [RDL:2026:44@2027-03-01 art. 4] «Los contratos de crédito cuyo importe total sea superior a 100.000 euros.» «No obstante, el libro primero se aplicará a los contratos de crédito por un importe total superior a 100.000 euros que no estén garantizados por una hipoteca sobre bienes inmuebles o por un derecho relativo a un bien inmueble, cuando dichos contratos de crédito tengan por objeto la renovación de un bien inmueble de uso residencial»
    Under the act of 2011 a credit above 75,000 euros is already outside its arts. 16, 20 and 21: `ConsumerCredit`. -/
def sizeInBookOne (total : NatCents) (homeWorksWithoutMortgage : Bool) : Bool := decide (total ≤ euros 100000) || homeWorksWithoutMortgage

/-! ## Default interest -/

/-- What the contract must say about default. [L:2011:16 art. 16] «El tipo de interés de demora aplicable en el momento de la celebración del contrato de crédito y los procedimientos para su ajuste y, cuando proceda, los gastos por impago.» «Las consecuencias en caso de impago.» -/
def contractStatesDefault (defaultRate consequences : Bool) : Bool := defaultRate && consequences

/-- Items of the contract whose omission has a consequence in art. 21, by their letter in art. 16.2.
    [L:2011:16 art. 21] «En el supuesto de que el documento del contrato no contenga la mención a la tasa anual equivalente a la que se refiere la letra g) del apartado 2 del artículo 16» «En el supuesto de que el documento del contrato no contenga la mención a que se refiere la letra h) del apartado 2 del artículo 16» -/
def lettersWithConsequence : List Char := ['g', 'h']

/-- FINDING: the act wants the default rate (letter l) and the consequences of non-payment (letter m) in the contract and says nothing of what follows if they are missing. Then nothing is agreed for the case of default, and the general rule remains (`rateOwed`). -/
theorem no_consequence_for_missing_default_rate : 'l' ∉ lettersWithConsequence ∧ 'm' ∉ lettersWithConsequence := by decide

structure Loan where
  signed : Date
  /-- Ordinary (remuneratory) yearly rate. -/
  ordinary : BasisPoints
  /-- Yearly rate agreed for the case of default. -/
  agreedDefault : Option BasisPoints
  /-- Whether the default clause imposes a compensation that is out of proportion, or is unfair for another reason. -/
  clauseUnfair : Finding
  /-- It falls under the first book of the decree-law of 2026: a consumer, and none of the kinds that its art. 4 leaves out, such as home loans, credit above 100,000 euros (`sizeInBookOne`), interest-free credit of an employer or cards settled within forty days. -/
  inBookOne : Bool
  deriving DecidableEq, Repr

/-- Highest contractual default rate that a text states; `none`: no text states one.
    Until 24 January 2027 there is none for a loan. From then on [RDL:2026:44@2027-03-01 art. 58] «El interés de demora contractual será como máximo equivalente al tipo de interés remuneratorio más tres puntos porcentuales a lo largo del período en el que aquél resulte exigible.» «Las reglas de gastos, penalizaciones e intereses de demora de cantidades vencidas y no pagadas contenidas en este artículo no admitirán pacto en contrario.»
    It holds for older contracts too: [RDL:2026:44@2027-03-01 art. dt-1] «sí será de aplicación a los contratos de crédito sujetos al ámbito de aplicación del libro primero de este real decreto-ley lo previsto en los artículos 56, sobre cobro indebido, artículo 58, sobre cargos por mora, y el artículo 66 relativo a la política de renegociación de deudas»
    For the ceiling on tacit overdrafts, measured by the annual rate, see `ConsumerCredit.overdraftRateOk`: [L:2011:16 art. 20] «superior a 2,5 veces el interés legal del dinero». -/
def defaultCap (inBookOne : Bool) (day : Date) (ordinary : BasisPoints) : Option BasisPoints := if !inBookOne || day < newRulesFrom then none else some (ordinary + 300)

/-- Yearly rate owed on what is overdue on a day; `none` while a court has not said whether the clause is unfair.
    An unfair clause binds nobody: [RDLEG:2007:1 art. 85] «Las cláusulas que supongan la imposición de una indemnización desproporcionadamente alta, al consumidor y usuario que no cumpla sus obligaciones.» [RDLEG:2007:1 art. 83] «Las cláusulas abusivas serán nulas de pleno derecho y se tendrán por no puestas.»
    Without a clause for default: [CC art. 1108] «la indemnización de daños y perjuicios, no habiendo pacto en contrario, consistirá en el pago de los intereses convenidos, y a falta de convenio, en el interés legal»
    Reading adopted: so the ordinary rate goes on when the clause is missing or falls, and the legal one if the loan had none; the texts do not say it for a clause that falls. A rate agreed above the new ceiling is cut to the ceiling. -/
def rateOwed (l : Loan) (day : Date) (legal : BasisPoints) : Option BasisPoints :=
  let base := if l.ordinary = 0 then legal else l.ordinary
  match l.agreedDefault with
  | none => some base
  | some d => l.clauseUnfair.decide base (match defaultCap l.inBookOne day l.ordinary with | none => d | some c => min d c)

/-- From 25 January 2027 no clause of a credit in the first book gives more than three points above the ordinary rate, whatever was written and whenever; before, a clause that no court has struck out gives what it says. -/
theorem cap_binds_old_contracts (l : Loan) (day : Date) (legal d r : BasisPoints) (h : ¬ day < newRulesFrom) (k : l.agreedDefault = some d)
    (u : l.clauseUnfair = .denied) (b : l.inBookOne = true) (e : rateOwed l day legal = some r) : r ≤ l.ordinary + 300 := by
  simp [rateOwed, k, u, b, Finding.decide, defaultCap, h] at e
  rw [← e]; exact Nat.min_le_right _ _

/-- A loan at 9 % with 24 % for default: 24 % until 24 January 2027 if the clause is fair, then 12 %; 9 % if a court strikes the clause out; no answer before it has spoken. Outside the first book the clause goes on as it is. -/
theorem default_rate_cases :
    let l : Loan := ⟨⟨2024, 5, 6⟩, 900, some 2400, .denied, true⟩
    rateOwed l ⟨2026, 12, 29⟩ 325 = some 2400 ∧ rateOwed l ⟨2027, 1, 25⟩ 325 = some 1200 ∧ rateOwed { l with inBookOne := false } ⟨2027, 1, 25⟩ 325 = some 2400 ∧ rateOwed { l with clauseUnfair := .established } ⟨2026, 12, 29⟩ 325 = some 900
    ∧ rateOwed { l with clauseUnfair := .unassessed } ⟨2026, 12, 29⟩ 325 = none ∧ rateOwed { l with agreedDefault := none } ⟨2026, 12, 29⟩ 325 = some 900 := by decide

/-- On what the default interest runs, for credit in the first book. New rule: [RDL:2026:44@2027-03-01 art. 58] «El prestamista solo podrá exigir intereses de demora sobre la deuda vencida y pendiente de pago, los cuales no podrán ser capitalizados, excepto en el caso de refinanciación mediante nuevo contrato.» `none`: until then the act is silent and the agreement decides, under the test of unfairness. -/
def defaultBase (day : Date) (overdue _notYetDue : NatCents) : Option NatCents := if day < newRulesFrom then none else some overdue
def mayCapitalise (day : Date) (refinancedByNewContract : Bool) : Option Bool := if day < newRulesFrom then none else some refinancedByNewContract

/-- Interest for days of delay, over a year of 365 days (reading adopted; the texts name no day count for default interest). -/
def defaultInterest (overdue : NatCents) (rate : BasisPoints) (days : Nat) : NatCents := overdue * rate * days / (10000 * 365)
theorem default_interest_example : defaultInterest (euros 365) 1200 30 = euros 3 + 60 := by decide

/-- Costs of default are no part of the annual rate, so a low annual rate says nothing about the price of paying late. [L:2011:16 art. 32] «exceptuando los gastos que éste tendría que pagar por el incumplimiento de alguna de sus obligaciones con arreglo al contrato de crédito» -/
def countsInAnnualRate (costOfDefault : Bool) : Bool := !costOfDefault

/-! ## Charges for claiming what is overdue, from 25 January 2027 -/

structure ClaimCharge where
  /-- Agreed in the contract, for each channel of claiming. -/
  agreedByChannel : Bool
  punitive : Bool
  amount : NatCents
  /-- Costs that the lender really bore. -/
  realCost : NatCents
  /-- A message before it named the overdue sum, the time to pay and the charge. -/
  warnedBefore : Bool
  /-- Charged already once for the same unpaid balance. -/
  alreadyCharged : Bool
  tacitOverdraft : Bool
  claimedBalance : NatCents
  deriving DecidableEq, Repr

/-- The most for a tacit overdraft (and for the kinds of credit that the provision names). [RDL:2026:44@2027-03-01 art. da-5] «en ningún caso podrá exceder de 15 euros cuando el saldo reclamado sea igual o inferior a 150 euros, y de 45 euros por reclamación de cuantías superiores a 150 euros» -/
def claimCap (balance : NatCents) : NatCents := if balance ≤ euros 150 then euros 15 else euros 45

/-- Readings adopted: a charge in line with the costs is one not above them; the ceiling in euros is applied to tacit overdrafts, the one kind of ordinary credit that art. 58 sends to it. [RDL:2026:44@2027-03-01 art. 58] «No tenga carácter sancionador o penalizador. b) Responda a una previsión contractual que concrete los diferentes gastos en función de los canales de recuperación empleados. c) Se realice por una cuantía acorde a los costes efectivamente soportados por el prestamista. d) Se efectúe tras una comunicación con carácter previo en la que se haya indicado el saldo deudor impagado, el plazo disponible para regularizar la situación y el importe que se va a adeudar en caso contrario. e) La repercusión de estos gastos no podrá reiterarse para un mismo saldo impagado.» -/
def ClaimCharge.lawful (c : ClaimCharge) : Bool :=
  c.agreedByChannel && !c.punitive && decide (c.amount ≤ c.realCost) && c.warnedBefore && !c.alreadyCharged && (!c.tacitOverdraft || decide (c.amount ≤ claimCap c.claimedBalance))

/-- A flat 35 euros for each unpaid instalment that cost the lender 2 is unlawful, and so is a second charge for the same balance. -/
theorem claim_charge_cases :
    ClaimCharge.lawful ⟨true, false, euros 35, euros 2, true, false, false, euros 200⟩ = false ∧ ClaimCharge.lawful ⟨true, false, euros 2, euros 2, true, true, false, euros 200⟩ = false
    ∧ ClaimCharge.lawful ⟨true, false, euros 2, euros 2, true, false, false, euros 200⟩ = true := by decide

/-! ## Early maturity -/

/-- The contract as regards early maturity. -/
structure Term where
  signed : Date
  /-- Open-ended, or of a fixed length that is prolonged. -/
  openEndedOrProlonged : Bool
  /-- Day of a change that lengthened the term or raised the limit, if any. -/
  extendedOn : Option Date
  /-- It sells, or finances the sale of, an identifiable movable by instalments under Ley 28/1998 (`InstalmentSale.Contract.governed`). -/
  instalmentSale : Bool
  /-- A clause provides for early maturity. -/
  clause : Bool
  months : Nat
  /-- Paid by monthly instalments. -/
  monthly : Bool
  /-- The clause itself says in clear and simple language that he has at least a month from the demand to pay what is overdue. -/
  clauseTellsMonth : Bool
  /-- Under the first book of the decree-law of 2026, as in `Loan`. -/
  inBookOne : Bool
  deriving DecidableEq, Repr

/-- What the debtor has failed to do and the lender has done. -/
structure Arrears where
  day : Date
  /-- Instalments due and unpaid. -/
  missed : Nat
  lastMissed : Bool
  /-- Day on which the demand to pay reached him, and whether it told him clearly that he has at least a month. -/
  demandReceived : Option Date
  demandClear : Bool
  /-- A court suspended his payments because of a defect of the thing bought with a linked credit. -/
  paymentsSuspendedByCourt : Bool
  clauseUnfair : Finding
  deriving DecidableEq, Repr

/-- Whether art. 57 of the new decree-law governs, for credit in the first book: contracts signed from 25 January 2027; older ones extended after that day (the text says after it, so not on it); those open-ended or prolonged, once the three months to adapt them are over (reading adopted).
    [RDL:2026:44@2027-03-01 art. dt-1] «no se aplicará a los contratos de crédito sujetos al ámbito de aplicación del libro primero suscritos con anterioridad a su entrada en vigor, sin perjuicio de lo previsto en la disposición transitoria segunda» «si son objeto de novación con posterioridad a esta fecha, cuando la novación sea de ampliación de plazo o de límite o importe del crédito»
    [RDL:2026:44@2027-03-01 art. dt-2] «los artículos 53, 54, 56, 57 y 58 de la sección 1.ª del capítulo II del título II sobre disposiciones generales» «deberán adaptarse a lo previsto en libro primero de este real decreto-ley en el plazo de tres meses contados desde su fecha de entrada en vigor» -/
def Term.underNewRule (t : Term) (day : Date) : Bool :=
  t.inBookOne && (decide (newRulesFrom ≤ t.signed) || (match t.extendedOn with | some e => decide (newRulesFrom < e) && decide (e ≤ day) | none => false)
    || (t.openEndedOrProlonged && decide (newRulesFrom.addMonths 3 < day)))

/-- Unpaid monthly instalments that suffice under the new rule.
    [RDL:2026:44@2027-03-01 art. 57] «En los contratos con obligaciones de pago mensuales, se estimará suficiente para la declaración del vencimiento anticipado de la deuda la existencia de tres mensualidades vencidas e impagadas. En el caso de los contratos de crédito con un plazo de vencimiento inferior a doce meses, se estimará suficiente para la declaración del vencimiento anticipado de la deuda la existencia de una mensualidad vencida e impagada.» -/
def missedNeeded (months : Nat) : Nat := if months < 12 then 1 else 3

/-- Whether the lender may claim the whole loan at once on a day; `none` where the texts give no measure and the court has not assessed the clause.
    New rule: [RDL:2026:44@2027-03-01 art. 57] «cabrá la inclusión de cláusulas que prevean el vencimiento anticipado y la exigencia de la devolución inmediata del capital adeudado vencido y pendiente de vencer, así como el pago de las demás cantidades adeudadas, en caso de que el consumidor se encuentre en mora en el pago de una parte del capital del préstamo o de los intereses y previo requerimiento del prestamista al consumidor realizado con una antelación mínima de un mes» «deberán prever en lenguaje claro y sencillo que el consumidor tiene, al menos, un mes de plazo desde la recepción de la comunicación para ponerse al corriente del pago»
    Reading adopted: fewer unpaid instalments than the number of the article are not enough in a monthly contract, though it says only what suffices. For contracts not paid by the month it gives no number: the clause, if all the rest is there, is measured by the court. A suspension ordered by the court never counts: [RDL:2026:44@2027-03-01 art. 40] «no podrá considerarse justificativa del vencimiento anticipado o resolución del contrato de crédito por parte del prestamista»
    Sale by instalments, today and for older contracts: two instalments or the last one, without any clause; what a clause gives beyond that is struck out. [L:1998:28 art. 10] «Si el comprador demora el pago de dos plazos o del último de ellos» [L:1998:28 art. 14] «Se tendrán por no puestos los pactos, cláusulas y condiciones de los contratos regulados en la presente Ley que fuesen contrarios a sus preceptos» It fills the gap of the act on consumer credit: [L:1998:28 art. 2] «La presente Ley se aplicará con carácter supletorio a los contratos a que se refiere el párrafo anterior.» The court may still grant new terms: [L:1998:28 art. 11] «con carácter excepcional y por justas causas apreciadas discrecionalmente»
    Any other loan of today: Ley 16/2011 has no rule; without a clause nothing matures early for non-payment, with one the test of unfairness decides. -/
def mayClaimAll (t : Term) (a : Arrears) : Option Bool :=
  if t.underNewRule a.day then
    if t.clause && t.clauseTellsMonth && !a.paymentsSuspendedByCourt && decide (0 < a.missed) && a.demandClear
      && (match a.demandReceived with | some r => decide (r.addMonths 1 < a.day) | none => false) then
      if t.monthly then some (decide (missedNeeded t.months ≤ a.missed)) else a.clauseUnfair.decide false true
    else some false
  else if t.instalmentSale then some (Civil.InstalmentSale.sellerMayAct a.missed a.lastMissed)
  else if !t.clause || a.missed = 0 then some false
  else a.clauseUnfair.decide false true

/-- Two unpaid instalments: enough for a car bought by instalments in 2025, a question for the court in a personal loan of 2025, not enough in one of February 2027. -/
theorem two_instalments :
    let t : Term := ⟨⟨2025, 6, 2⟩, false, none, true, true, 48, true, true, true⟩
    let a : Arrears := ⟨⟨2027, 9, 1⟩, 2, false, some ⟨2027, 7, 1⟩, true, false, .unassessed⟩
    mayClaimAll t a = some true ∧ mayClaimAll { t with instalmentSale := false } a = none ∧ mayClaimAll { t with instalmentSale := false, signed := ⟨2027, 2, 1⟩ } a = some false
    ∧ mayClaimAll { t with instalmentSale := false, signed := ⟨2027, 2, 1⟩ } { a with missed := 3 } = some true
    ∧ mayClaimAll { t with instalmentSale := false, signed := ⟨2027, 2, 1⟩, clauseTellsMonth := false } { a with missed := 3 } = some false
    ∧ mayClaimAll { t with instalmentSale := false, signed := ⟨2027, 2, 1⟩, monthly := false } { a with missed := 3 } = none := by decide

/-- Under the new rule nothing matures early without a demand, nor before a month has passed since it came. -/
theorem demand_and_month (t : Term) (a : Arrears) (h : t.underNewRule a.day = true) (k : mayClaimAll t a = some true) :
    ∃ r, a.demandReceived = some r ∧ r.addMonths 1 < a.day := by
  unfold mayClaimAll at k
  rw [ite_eq_left h] at k
  cases hr : a.demandReceived with
  | none => simp [hr] at k
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp only [hr] at k
    split at k
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact c.2
    · simp at k

/-- FINDING: an older loan of fixed length gets the new ceiling on default interest and not the new threshold for early maturity: the transitional provision names arts. 56, 58 and 66 for old contracts and not art. 57. After January 2027 its default rate is capped, and whether one or two unpaid instalments make the whole loan due is still a question for the court. -/
theorem old_loan_half_protected :
    let t : Term := ⟨⟨2025, 6, 2⟩, false, none, false, true, 60, true, false, true⟩
    t.underNewRule ⟨2027, 9, 1⟩ = false ∧ defaultCap true ⟨2027, 9, 1⟩ 900 = some 1200 ∧ mayClaimAll t ⟨⟨2027, 9, 1⟩, 1, false, none, false, false, .unassessed⟩ = none := by decide

/-- FINDING: a cliff at twelve months. In a loan of eleven months one missed instalment makes the whole due, in one of twelve months it takes three. -/
theorem twelve_month_cliff : missedNeeded 11 = 1 ∧ missedNeeded 12 = 3 := by decide

/-! ## Equal instalments -/

/-- The equal monthly payment that repays `principal` in `n` months at a nominal yearly rate, each month a twelfth of it, rounded to the nearest cent. No text prescribes this method: it is arithmetic for contracts that agree equal instalments of capital and interest; the contract must state amount, number and dates.
    [L:2011:16 art. 16] «El importe, el número y la periodicidad de los pagos que deberá efectuar el consumidor» «El cuadro de amortización indicará los pagos adeudados, así como los períodos y las condiciones de pago de tales importes.» -/
def monthlyInstalment (principal : NatCents) (nominal : BasisPoints) (n : Nat) : NatCents :=
  if nominal = 0 then divRound principal n .halfUp
  else divRound (principal * nominal * (120000 + nominal) ^ n) (120000 * ((120000 + nominal) ^ n - 120000 ^ n)) .halfUp

/-- 6,000 euros in 24 months at 9 %: 274.11 euros a month; without interest 250. -/
theorem instalment_example : monthlyInstalment (euros 6000) 900 24 = 27411 ∧ monthlyInstalment (euros 6000) 0 24 = euros 250 := by decide

/-! ## The annual rate in fractions of a year -/

/-- A payment so many periods after the first draw; the year has `k` equal periods: 12 months or 52 weeks. -/
structure PeriodFlow where
  period : Nat
  amount : NatCents
  deriving DecidableEq, Repr

/-- Greatest factor `f`, in units of 10^-12, whose `k`-th power is not above `1 + rate`; `rate` in units of 10^-5. Found by halving. -/
def factorBetween (k target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi => let m := (lo + hi) / 2; if m ^ k ≤ target then factorBetween k target fuel m hi else factorBetween k target fuel lo m
def periodFactor (k rate : Nat) : Nat := factorBetween k ((100000 + rate) * 10 ^ (12 * k - 5)) 45 (10 ^ 12) (20 * 10 ^ 12)

/-- Worth of the flows at the end of period `last` at a factor for each period, times 10^12 to the power `last`. -/
def worth (f last : Nat) (flows : List PeriodFlow) : Nat := flows.foldl (fun s p => s + p.amount * f ^ (last - p.period) * (10 ^ 12) ^ p.period) 0

/-- Whether the annual rate is at least `rate` (units of 10^-5): at that rate the payments are still worth as much as the draws.
    [L:2011:16 art. 32] «La tasa anual equivalente, que iguala sobre una base anual el valor actual de todos los compromisos existentes o futuros asumidos por el prestamista y por el consumidor, se calculará de acuerdo con la fórmula matemática que figura en la parte I del anexo I.»
    The formula of that annex counts the time from the first draw in years and fractions of a year; a year is twelve equal months or 52 weeks (or 365 days, not modelled: broken periods). -/
def rateAtLeast (k rate last : Nat) (drawn paid : List PeriodFlow) : Bool :=
  let f := periodFactor k rate
  decide (worth f last drawn ≤ worth f last paid)

/-- Tenths of a per cent of the annual rate between two bounds, by halving, rounded as the annex asks: one decimal, and from a five in the next one up. -/
def searchTenths (k last : Nat) (drawn paid : List PeriodFlow) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else let m := (lo + hi) / 2
      if rateAtLeast k (100 * m - 50) last drawn paid then searchTenths k last drawn paid fuel m hi else searchTenths k last drawn paid fuel lo m

/-- The annual rate (*TAE*) in tenths of a per cent, up to 999.9 %, for flows in which all draws come before the payments. All costs known to the lender are to be among the payments, those of default not (`countsInAnnualRate`). The result is supposed on punctual payment: [L:2011:16 art. 32] «el prestamista y el consumidor cumplirán sus obligaciones en las condiciones y en los plazos que se hayan acordado en el contrato de crédito» -/
def annualRateTenths (k : Nat) (drawn paid : List PeriodFlow) : Nat :=
  searchTenths k (paid.foldl (fun m p => max m p.period) 0) drawn paid 14 0 10000

/-- `n` equal monthly payments. -/
def equalMonthly (n : Nat) (amount : NatCents) : List PeriodFlow := (List.range n).map fun i => ⟨i + 1, amount⟩

/-- 6,000 euros in 24 payments of 274.11 (9 % nominal): 9.4 % a year; with an opening fee of 120 euros, 11.6 %. 100 euros lent for one month for 101.80: 23.9 %. -/
theorem annual_rate_examples :
    annualRateTenths 12 [⟨0, euros 6000⟩] (equalMonthly 24 27411) = 94 ∧ annualRateTenths 12 [⟨0, euros 6000⟩] (⟨0, euros 120⟩ :: equalMonthly 24 27411) = 116
    ∧ annualRateTenths 12 [⟨0, euros 100⟩] [⟨1, 10180⟩] = 239 := by decide +kernel

/-- Whether the rate printed in the contract is the one of its own payments, to the decimal of the annex. What a wrong rate leads to is graded by the court: [L:2011:16 art. 21] «se modularán, en función del perjuicio que debido a tal inexactitud sufra el consumidor, las consecuencias previstas» -/
def statedRateRight (statedTenths k : Nat) (drawn paid : List PeriodFlow) : Bool := decide (annualRateTenths k drawn paid = statedTenths)

/-- Ceiling of the annual rate between 25 February 2027 and the regulation that will set limits by segments; `smallLinked`: credit for a purchase up to 1,500 euros in monthly instalments over less than twelve months, for which seven per cent of the credit is allowed if that is more.
    [RDL:2026:44@2027-03-01 art. dt-3] «el valor máximo de la TAE del contrato de crédito se establece en 22 puntos porcentuales» «el 7 % del importe total del crédito» «vinculados a la compra de bienes y servicios por importe de hasta 1.500 euros inclusive, reembolsable mediante cuotas mensuales periódicas en un plazo inferior a doce meses»
    [RDL:2026:44@2027-03-01 art. df-14] «los artículos 70, 71 y 72, respecto a limitación de costes, entrarán en vigor a los tres meses de la publicación de este real decreto-ley» `none`: before that day, no ceiling for a loan in the texts, only the act on usury.
    `exempt`: outside the first book, or one of two kinds: [RDL:2026:44@2027-03-01 art. 70] «Contratos de crédito concedidos en forma de descubiertos tácitos, y b) contratos de crédito de alto coste.» These have limits of their own, not given here. For an older credit extended later, `signed` is the day of the extension. -/
def costWithinCeiling (exempt : Bool) (signed : Date) (rateTenths : Nat) (smallLinked : Bool) (cost total : NatCents) : Option Bool :=
  if exempt || signed < ⟨2027, 2, 25⟩ then none else some (decide (rateTenths ≤ 220) || (smallLinked && decide (100 * cost ≤ 7 * total)))

theorem ceiling_cases : costWithinCeiling false ⟨2026, 12, 29⟩ 290 false 0 0 = none ∧ costWithinCeiling false ⟨2027, 3, 1⟩ 221 false 0 0 = some false ∧ costWithinCeiling false ⟨2027, 3, 1⟩ 300 true (euros 70) (euros 1000) = some true := by decide

end SpanishLaw.Business.ConsumerCreditDefault
