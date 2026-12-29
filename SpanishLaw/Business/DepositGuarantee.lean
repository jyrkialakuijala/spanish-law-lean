import SpanishLaw.Business.ClientAssets
import SpanishLaw.Core.Days

/-!
# Deposit guarantee: interest, shares, foreign money, days to pay

What of a balance counts when a bank fails: interest not yet paid, accounts of several holders, money held for others, other currencies, debts, payments after the day of the failure; when the fund must pay and when it may put the payment off; the days that held before 2024. Who is covered, the limit of
100 000 euros and the deposits that are covered above it for three months are in `Business/ClientAssets`, whose functions are used here.

COVERS RDL:2011:16 8, 10
COVERS RD:1996:2606 4, 7-9, dt-6
LEFT OUT RDL:2011:16 8: securities entrusted to the bank, in `ClientAssets`
LEFT OUT RDL:2011:16 1-7, 9, 11-14: the fund itself, its money, help in the resolution of a bank
LEFT OUT RD:1996:2606 4: securities; which debts are deposits, in `ClientAssets`
LEFT OUT RD:1996:2606 7-bis, 9-bis: value of securities; data that banks keep ready for the fund
LEFT OUT RD:1996:2606 8, 9: securities; branches of banks of other member states and the settlement between the funds of two states
LEFT OUT RD:1996:2606 dt-6: advance of a sum for the living of the depositor until 2023
-/

namespace SpanishLaw.Business.DepositGuarantee

open SpanishLaw.Core
open SpanishLaw.Business.ClientAssets (Depositor depositFundPays guaranteeLimit SpecialDeposit depositFundPaysBy)

/-! ## The event -/

/-- What makes the fund pay for deposits. [RD:1996:2606 art. 8] «Que la entidad haya sido declarada o se tenga judicialmente por solicitada la declaración en concurso de acreedores.» «habiéndose producido impago de depósitos vencidos y exigibles, el Banco de España determine que, en su opinión y por razones directamente derivadas de la situación financiera de la entidad de que se trate, ésta se encuentra en la imposibilidad de restituirlos y no parece tener perspectivas de poder hacerlo en un futuro inmediato»
    [RDL:2011:16 art. 8] «satisfará a sus titulares el importe de los depósitos garantizados en los términos previstos reglamentariamente cuando se produzca alguno de los siguientes hechos» -/
inductive Event where
  | insolvencyDeclared
  /-- The court has taken the petition as filed. -/
  | insolvencyPetitionFiled
  /-- Decision of the Banco de España after deposits that were due were not paid back. -/
  | inabilityDetermined
  /-- Queues, rumours, blocked cards, a merger, the resolution of the bank by the authorities. -/
  | anythingElse
  deriving DecidableEq, Repr

def Event.fundPays : Event → Bool
  | .anythingElse => false
  | _ => true

/-- Last day for the Banco de España to decide, after it first found that deposits due had not been paid back. The hearing of the bank does not stop the time.
    [RD:1996:2606 art. 8] «a más tardar, dentro de los cinco días hábiles siguientes a haber comprobado por primera vez que la entidad no ha logrado restituir depósitos vencidos y exigibles» -/
def determinationBy (p : Place) (firstFound : Date) : Date := adminDaysExpiry p firstFound 5

/-! ## What counts -/

/-- A deposit account on the day of the event. -/
structure Account where
  /-- Balance on that day, in euros, less what was taken out after it. -/
  balance : NatCents
  /-- Interest earned until that day and not yet credited, by the contract. -/
  accruedInterest : NatCents
  /-- Payments in after that day. -/
  paidInLater : NatCents
  holders : Nat
  /-- The share that the contract of the deposit gives this holder, as a fraction; `none`: it says nothing. -/
  agreedShare : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- What of the account counts for this holder: balance and interest earned until the event, nothing that came later, and nothing that was taken out later; divided as the contract says, or else in equal parts.
    [RD:1996:2606 art. 7] «La garantía alcanzará los intereses devengados pero sin abonar hasta la fecha en que se produzcan los hechos contemplados en el artículo 8.1 sin que, en ningún caso, se sobrepasen los límites del citado artículo 10.1.» «Cuando una cuenta tenga más de un titular, su importe se dividirá entre los titulares, de acuerdo con lo previsto en el contrato de depósito y, en su defecto, a partes iguales.»
    [RD:1996:2606 art. 9] «no se extenderá a los efectuados con posterioridad a la fecha en que se hayan producido los hechos señalados en el artículo anterior ni a los depósitos, inversiones o importes que se hayan retirado con posterioridad a dicha fecha» «sin perjuicio de lo establecido en el artículo 7.1» -/
def Account.countsFor (a : Account) : NatCents :=
  match a.agreedShare with
  | some (own, total) => (a.balance + a.accruedInterest) * own / total
  | none => (a.balance + a.accruedInterest) / a.holders

/-- What the fund pays one holder for his accounts with one bank, together. `dueDebts`: his debts to the bank that were due by the day of the event, where law and contract let them be set off; other debts do not count.
    [RD:1996:2606 art. 7] «Las garantías previstas en este artículo se aplicarán por depositante, sea persona natural o jurídica y cualesquiera que sean el número y clase de depósitos de efectivo en que figure como titular en la misma entidad.» «Las deudas del depositante frente a la entidad de crédito no se tendrán en cuenta para calcular el importe reembolsable salvo que la fecha de exigibilidad de dichas deudas sea anterior o igual a las fechas de referencia»
    For a sum from the sale of a home, a dismissal, an insurance and the like within three months see `depositFundPays`. -/
def fundPays (d : Depositor) (accounts : List Account) (dueDebts : NatCents) (event : Date) : NatCents :=
  depositFundPays d ((accounts.map Account.countsFor).sum) [] dueDebts event

/-- With ordinary accounts nobody gets more than 100 000 euros from one bank, interest included. [RDL:2011:16 art. 10] «El importe garantizado de los depósitos tendrá como límite la cuantía de 100.000 euros» -/
theorem interest_never_lifts_the_limit (d : Depositor) (as : List Account) (debts : NatCents) (e : Date) : fundPays d as debts e ≤ euros 100000 := by
  unfold fundPays depositFundPays
  cases d.covered
  · exact Nat.zero_le _
  · simp only [ite_true, List.filter_nil, List.map_nil, List.sum_nil]
    have h := Nat.min_le_right (((as.map Account.countsFor).sum : Nat) + 0 - debts) guaranteeLimit
    unfold guaranteeLimit NatCents at *
    omega

/-- Payments made after the event change nothing. -/
theorem later_payments_do_not_count (a : Account) (x : NatCents) : { a with paidInLater := x }.countsFor = a.countsFor := rfl

/-- 99 500 euros with 800 of interest earned: 100 000 are paid, not 100 300; with 98 000 and 800: 98 800. A couple with 180 000 in one account: 90 000 each. If the contract gives one of them three quarters: 100 000 and 45 000. -/
theorem interest_and_shares :
    fundPays .ordinary [⟨euros 99500, euros 800, 0, 1, none⟩] 0 ⟨2026, 3, 2⟩ = euros 100000 ∧ fundPays .ordinary [⟨euros 98000, euros 800, euros 700, 1, none⟩] 0 ⟨2026, 3, 2⟩ = euros 98800 ∧
    fundPays .ordinary [⟨euros 180000, 0, 0, 2, none⟩] 0 ⟨2026, 3, 2⟩ = euros 90000 ∧ fundPays .ordinary [⟨euros 180000, 0, 0, 2, some (3, 4)⟩] 0 ⟨2026, 3, 2⟩ = euros 100000 ∧
    fundPays .ordinary [⟨euros 180000, 0, 0, 2, some (1, 4)⟩] 0 ⟨2026, 3, 2⟩ = euros 45000 := by decide

/-- Day whose exchange rate is used for a deposit in another currency: the day of the event, or the working day before if it is a holiday (reading adopted: a Saturday or Sunday too). The payment is made in euros.
    [RD:1996:2606 art. 7] «el importe garantizado será su equivalente aplicando los tipos de cambio del día en que se produzca alguno de los hechos citados en el artículo 8.1 de este real decreto o al día anterior hábil cuando fuese festivo» [RDL:2011:16 art. 8] «se realizarán en euros» -/
def exchangeRateDay (p : Place) (event : Date) : Date := rollBackward p.adminDay searchDays event

/-- Current accounts of a bank whose licence was withdrawn before the event: the balance of the day of the withdrawal, less what was debited since. New payments in do not count.
    [RD:1996:2606 art. 7] «En el caso de las cuentas corrientes, el saldo amparado será el existente a la fecha de la revocación menos los adeudos que tengan lugar entre la citada fecha y la de declaración del supuesto que dé lugar al pago de la indemnización.» -/
def balanceAfterRevocation (onRevocation debitedSince : NatCents) : NatCents := onRevocation - debitedSince

/-! ## Money held for others -/

/-- Who holds the deposit for others. -/
inductive Agent where
  /-- A lawyer, a property manager, a parent, a payment agent that is no financial entity; a bank, a securities firm or a portfolio manager or financial adviser (numbers 1, 2 and 6 of the list of excluded depositors). -/
  | general
  /-- Insurer, investment company, manager of funds with its funds, private equity, or another financial entity in the sense of the European regulation (numbers 3, 4, 5, 7 and 8). Whether a payment institution is one that regulation says. -/
  | listedFinancialEntity
  deriving DecidableEq, Repr

inductive CoveredPerson where
  /-- Each of those for whom the money is held, for his part and up to his own limit. -/
  | beneficiaries
  | agentHimself
  | nobody
  deriving DecidableEq, Repr

/-- Whom the guarantee covers when the holder acts for others. `identifiable`: each beneficiary was identified, or could be, before the event.
    [RD:1996:2606 art. 7] «siempre que el beneficiario legal haya sido identificado o sea identificable antes de que se produzcan las circunstancias descritas en el artículo 8, la cobertura del Fondo se aplicará a los terceros beneficiarios del depósito en la parte que les corresponda» «No obstante, lo anterior, cuando quien actúe como representante o agente sea una entidad de las excluidas de cobertura del Fondo de las recogidas en los numerales 3.º, 4.º, 5.º, 7.º y 8.º del artículo 4.4.a), se considerará que el depósito pertenece a dicha entidad y no será cubierta por el Fondo.»
    Reading adopted: with beneficiaries who cannot be identified the deposit is that of the holder, who may himself be excluded, as a bank is (`Depositor.covered`). -/
def coveredFor (a : Agent) (identifiable : Bool) : CoveredPerson :=
  match a with
  | .listedFinancialEntity => .nobody
  | .general => if identifiable then .beneficiaries else .agentHimself

/-- FINDING: the same money of the same clients is covered in the account of a securities firm and not in that of an insurer or a fund manager, though all of them are excluded as depositors: the exception leaves out the numbers 1, 2 and 6 of the list. -/
theorem clients_money_by_kind_of_agent : coveredFor .general true = .beneficiaries ∧ coveredFor .listedFinancialEntity true = .nobody := ⟨rfl, rfl⟩

/-! ## Deposits that are not paid -/

/-- Grounds on which the fund owes nothing for a deposit that is of a covered kind. -/
inductive NotOwed where
  /-- Made in breach of the law, above all with a conviction for money laundering. -/
  | madeInBreach
  /-- The client had personal terms that helped to worsen the state of the bank; `finalJudgment` says so. -/
  | personalTerms (finalJudgment : Bool)
  /-- Somebody who acts for an excluded depositor or in concert with those above. -/
  | actsForExcluded
  /-- No movement for 24 months, and less than what the payment would cost the fund. -/
  | dormantAndSmall (monthsWithoutMovement : Nat) (value costOfPayment : NatCents)
  deriving DecidableEq, Repr

/-- [RD:1996:2606 art. 4] «Con quebrantamiento de las disposiciones vigentes» «condiciones financieras que hayan contribuido a agravar la situación de la entidad, siempre que tal circunstancia haya sido determinada por sentencia firme» «Aquellas personas que actúen por cuenta de cualquiera de los depositantes excluidos en virtud del anterior y de este apartado, o en concierto con los mencionados»
    [RD:1996:2606 art. 9] «no realizará pago alguno si no ha habido ninguna operación relacionada con el depósito en los últimos 24 meses y el valor del depósito es inferior a los gastos administrativos que supondría el pago para el Fondo» -/
def NotOwed.holds : NotOwed → Bool
  | .madeInBreach | .actsForExcluded => true
  | .personalTerms finalJudgment => finalJudgment
  | .dormantAndSmall months value cost => decide (24 ≤ months) && decide (value < cost)

/-- A high interest rate alone does not cost a client the guarantee; a final judgment is needed. -/
theorem good_rate_is_no_ground : (NotOwed.personalTerms false).holds = false := rfl

/-! ## When it is paid -/

/-- Working days for the fund to pay, by the day of the event. `none`: before the present text, 8 November 2015.
    [RD:1996:2606 art. dt-6] «El plazo máximo de pago de siete días hábiles previsto en el artículo 9.1.a) no entrará en vigor hasta el 1 de enero de 2024.» «Veinte días hábiles, hasta el 31 de diciembre de 2018.» «Quince días hábiles, entre el 1 de enero de 2019 y el 31 de diciembre de 2020.» «Diez días hábiles, entre el 1 de enero de 2021 y el 31 de diciembre de 2023.»
    Reading adopted: the number is that of the day of the event, not of the day of the payment. -/
def paymentDays (event : Date) : Option Nat :=
  if event < ⟨2015, 11, 8⟩ then none
  else if event ≤ ⟨2018, 12, 31⟩ then some 20
  else if event ≤ ⟨2020, 12, 31⟩ then some 15
  else if event ≤ ⟨2023, 12, 31⟩ then some 10
  else some 7

/-- Last day for the fund to pay, without a request. `heldForOthers`: the holder acted for others, and there are up to three months.
    [RD:1996:2606 art. 9] «dentro de los siete días hábiles siguientes» «No obstante lo previsto en esta letra, los depósitos contemplados en el artículo 7.6, estarán sujetos a un período de pago de hasta tres meses» «efectuará los correspondientes pagos sin que los depositantes lo soliciten» -/
def paidBy (p : Place) (event : Date) (heldForOthers : Bool) : Option Date :=
  if heldForOthers then (paymentDays event).map fun _ => adminExpiry p event (.months 3) else (paymentDays event).map (adminDaysExpiry p event)

/-- From 2024 on this is the rule of `ClientAssets`. -/
theorem seven_days_since_2024 (p : Place) (e : Date) (h : ⟨2024, 1, 1⟩ ≤ e) : paidBy p e false = some (depositFundPaysBy p e) := by
  have a : ∀ x : Date, x < ⟨2024, 1, 1⟩ → ¬ e ≤ x := fun x hx k => absurd (Date.le_trans h k) (Int.not_le.mpr hx)
  have b : ¬ e < ⟨2015, 11, 8⟩ := fun k => absurd h (Int.not_le.mpr (Date.lt_of_lt_of_le k (by decide)))
  simp [paidBy, paymentDays, b, a ⟨2018, 12, 31⟩ (by decide), a ⟨2020, 12, 31⟩ (by decide), a ⟨2023, 12, 31⟩ (by decide), depositFundPaysBy]

/-- Why the fund may pay later. For how long the text does not say. -/
inductive PutOff where
  /-- It is not sure who has the right, or the deposit is in dispute. -/
  | unclearOrDisputed
  /-- Sanctions restrict the holder. -/
  | sanctions
  | noMovementFor24Months
  /-- The part above 100 000 euros for one of the special reasons. -/
  | specialDepositAbove100000
  /-- The fund of another member state must pay for the branch. -/
  | otherStatesFund
  /-- The holder seems tied to the causes of the failure, or is on trial for money laundering: until a court decides. -/
  | suspectedPart
  /-- Many depositors, work at the bank, a public holiday, data that came late. -/
  | workload
  deriving DecidableEq, Repr

/-- [RD:1996:2606 art. 9] «Cuando no exista certeza acerca de si una persona tiene derechos legales para recibir un pago o cuando el depósito sea objeto de litigio.» «Cuando el depósito sea objeto de sanciones que restrinjan las facultades de disposición por sus titulares.» «Cuando no se haya producido ninguna operación en relación con el depósito en los últimos 24 meses.» «el importe que ha de reembolsarse exceda de 100.000 euros» «el importe deba ser pagado por el sistema de garantía de depósitos del Estado miembro de la Unión Europea de origen de la sucursal»
    [RD:1996:2606 art. 4] «No obstante, los plazos establecidos en el artículo 9.1 de este Real Decreto, cuando a juicio de la Comisión Gestora existan circunstancias que permitan presumir la relación o participación de algún depositante con las causas motivadoras de la obligación de indemnizar, podrá suspenderse el pago» -/
def PutOff.allowed : PutOff → Bool
  | .workload => false
  | _ => true

/-- A bank fails on Monday 2 March 2026: paid by Wednesday 11 March; the money that a property manager held for his clients by 2 June. In 2022 it was ten days. -/
theorem payment_example :
    paidBy .plain ⟨2026, 3, 2⟩ false = some ⟨2026, 3, 11⟩ ∧ paidBy .plain ⟨2026, 3, 2⟩ true = some ⟨2026, 6, 2⟩ ∧ paidBy .plain ⟨2022, 3, 2⟩ false = some ⟨2022, 3, 16⟩ ∧
    exchangeRateDay .plain ⟨2026, 3, 1⟩ = ⟨2026, 2, 27⟩ := by decide

/-- Whether a depositor who comes late can still be paid: the terms of the fund are not terms against him, only the limitation of his claim under the general law is. `lapsed`: the claim is barred.
    [RD:1996:2606 art. 9] «no podrá acogerse a los plazos a que se refieren los apartados anteriores para denegar el beneficio de una garantía a un depositante o inversor que no haya podido hacer valer a tiempo su derecho» «sin perjuicio de su prescripción con arreglo a Derecho» «No obstante, si las reclamaciones a realizar por los depositantes o inversores en ejecución de la garantía se efectuasen con posterioridad a la satisfacción a los mismos de cualquier cantidad que fuese acordada en un eventual procedimiento concursal, la determinación del importe a satisfacer en virtud de la garantía deberá tomar en consideración el importe ya percibido» -/
def lateClaimStillPaid (lapsed : Bool) : Bool := !lapsed

/-- What the depositor still has against the bank after the payment; the fund takes his place for what it paid.
    [RD:1996:2606 art. 9] «se subrogará, por ministerio de la Ley, en los derechos de los depositantes o inversores, hasta un importe equivalente al de los pagos realizados» -/
def claimLeftAgainstBank (deposit paid : NatCents) : NatCents := deposit - paid

/-- 130 000 euros in the bank: 100 000 from the fund, 30 000 to claim in the insolvency. -/
theorem above_the_limit : claimLeftAgainstBank (euros 130000) (fundPays .ordinary [⟨euros 130000, 0, 0, 1, none⟩] 0 ⟨2026, 3, 2⟩) = euros 30000 := by decide

end SpanishLaw.Business.DepositGuarantee
