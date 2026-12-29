import SpanishLaw.Core.Days
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Value added tax: deduction, unpaid invoices, charging and invoicing

What a business may deduct, in which proportion and until when; how the tax on an unpaid invoice comes back; invoices and returns; the regimes of small traders, with the yearly return that comes into force on 1 January 2027 (its waiver is not modelled).

COVERS L:1992:37 80, 88, 89, 92, 94-110, 114, 148, 154, 161, 163-decies, 163-terdecies
COVERS RD:1992:1624 24, 71
COVERS RD:2012:1619 2-4, 11, 15, 18
LEFT OUT L:1992:37 80: insolvency proceedings in other states
LEFT OUT L:1992:37 88: operations that need no invoice
LEFT OUT L:1992:37 89: transactions set aside in insolvency
LEFT OUT L:1992:37 92, 94: services linked to imports; travel agents; operations abroad
LEFT OUT L:1992:37 95: accessories, fuel, parking and repair of the vehicles, which follow the vehicle for their own use
LEFT OUT L:1992:37 97: imports, farm receipts, joint purchases
LEFT OUT L:1992:37 98: new vehicles, works of art, travel agents
LEFT OUT L:1992:37 99: deductions pending when insolvency is declared, or found in an inspection
LEFT OUT L:1992:37 101: separate sectors of activity
LEFT OUT L:1992:37 102: own use of goods
LEFT OUT L:1992:37 104: currency and securities traders
LEFT OUT L:1992:37 105: interrupted activity, first years
LEFT OUT L:1992:37 107, 110: exports of investment goods; tax charged after the purchase
LEFT OUT L:1992:37 114: reversal of transactions in insolvency
LEFT OUT L:1992:37 154: acquisitions from other states and reverse charge by retailers
LEFT OUT L:1992:37 161: tobacco
LEFT OUT RD:1992:1624 24: the documents attached and what the debtor does
LEFT OUT RD:1992:1624 71: monthly payers for other reasons than turnover, joint and yearly returns, insolvency
LEFT OUT RD:2012:1619 2, 3, 4: trade with other states, sectors allowed by the agency
LEFT OUT RD:2012:1619 6: the list of contents of an invoice
LEFT OUT RD:2012:1619 11, 15: supplies to other states; the contents of the corrective invoice
-/

namespace SpanishLaw.Tax.VATDeduction

open SpanishLaw.Core

/-! ## What may be deducted -/

/-- Something bought. -/
inductive Purchase where
  /-- Used only for the business. -/
  | onlyBusiness
  /-- Current goods or services used for the business and at home at the same time or in turns. -/
  | mixedCurrent
  /-- Investment good used in part for the business, in hundredths, by well-founded forecast; and whether it is in the books and in the business assets. -/
  | mixedInvestment (businessPercent : Nat) (inTheBooks : Bool)
  /-- Car, motorcycle or trailer; `special`: goods, paid passenger transport, paid driving lessons, tests by the maker, travel of sales agents, security. `provenPercent`: another degree of use is proved. -/
  | car (special : Bool) (inTheBooks : Bool) (provenPercent : Option Nat)
  | jewels
  | foodDrinkTobacco
  | entertainment
  /-- Gifts and attentions to customers, staff or others. -/
  | attentions
  /-- Travel, hotels, restaurants; whether the expense is deductible in the income tax or the corporate tax. -/
  | travelAndMeals (deductibleExpense : Bool)
  /-- Any of the excluded goods and services, when bought by a business that habitually sells them, for sale. -/
  | forResale
  deriving DecidableEq, Repr

/-- Hundredths of the tax that may be deducted, before the pro rata.
    [L:1992:37 art. 95] «Los empresarios o profesionales no podrán deducir las cuotas soportadas o satisfechas por las adquisiciones o importaciones de bienes o servicios que no se afecten, directa y exclusivamente, a su actividad empresarial o profesional.»
    «en la medida en que dichos bienes vayan a utilizarse previsiblemente, de acuerdo con criterios fundados, en el desarrollo de la actividad empresarial o profesional» «se presumirán afectados al desarrollo de la actividad empresarial o profesional en la proporción del 50 por
    100» «se presumirán afectados al desarrollo de la actividad empresarial o profesional en la proporción del 100 por 100» «deberán regularizarse cuando se acredite que el grado efectivo de utilización de los bienes en el desarrollo de la actividad empresarial o profesional es
    diferente» «no se entenderán afectos en ninguna proporción a una actividad empresarial o profesional los bienes que se encuentren en los supuestos previstos en los números 3.º y 4.º»
    [L:1992:37 art. 96] «Las joyas, alhajas, piedras preciosas, perlas naturales o cultivadas, y objetos elaborados total o parcialmente con oro o platino.» «Los alimentos, las bebidas y el tabaco.» «Los espectáculos y servicios de carácter recreativo.»
    «Los bienes o servicios destinados a atenciones a clientes, asalariados o a terceras personas.» «Los servicios de desplazamiento o viajes, hostelería y restauración, salvo que el importe de los mismos tuviera la consideración de gasto fiscalmente deducible»
    «Los bienes destinados exclusivamente a ser objeto de entrega o cesión de uso a título oneroso, directamente o mediante transformación por empresarios o profesionales dedicados con habitualidad a la realización de tales operaciones.» «Se exceptúan de lo dispuesto en el apartado anterior» -/
def Purchase.percent : Purchase → Nat
  | .onlyBusiness | .forResale => 100
  | .mixedCurrent | .jewels | .foodDrinkTobacco | .entertainment | .attentions => 0
  | .mixedInvestment p books => if books then min p 100 else 0
  | .car special books proven => if !books then 0 else match proven with
    | some p => min p 100
    | none => if special then 100 else 50
  | .travelAndMeals expense => if expense then 100 else 0

/-- A computer used half the time for the business gives half of its tax; the telephone line used half the time gives nothing. -/
theorem mixed_use : (Purchase.mixedInvestment 50 true).percent = 50 ∧ Purchase.mixedCurrent.percent = 0 := by decide

/-- Nothing gives more than the whole tax, and a good outside the books gives none. -/
theorem never_more_than_all (p : Purchase) : p.percent ≤ 100 := by
  cases p with
  | mixedInvestment p b => cases b <;> simp [Purchase.percent] <;> omega
  | car s b q => cases b <;> cases q <;> cases s <;> simp [Purchase.percent] <;> omega
  | travelAndMeals e => cases e <;> simp [Purchase.percent]
  | _ => simp [Purchase.percent]

/-! ## Papers and time -/

/-- Whether the right may be used in a return for a period that ends on `periodEnd`. The right is born with the tax of the supplier and is used from the period in which the invoice arrives.
    [L:1992:37 art. 97] «Sólo podrán ejercitar el derecho a la deducción los empresarios o profesionales que estén en posesión del documento justificativo de su derecho.» «La factura original expedida por quien realice la entrega o preste el servicio»
    [L:1992:37 art. 98] «El derecho a la deducción nace en el momento en que se devengan las cuotas deducibles, salvo en los casos previstos en los apartados siguientes.»
    [L:1992:37 art. 99] «en la declaración-liquidación relativa al periodo de liquidación en que su titular haya soportado las cuotas deducibles o en las de los sucesivos, siempre que no hubiera transcurrido el plazo de cuatro años, contados a partir del nacimiento del mencionado
    derecho» «Se entenderán soportadas las cuotas deducibles en el momento en que el empresario o profesional que las soportó reciba la correspondiente factura» «Si el devengo del Impuesto se produjese en un momento posterior al de la recepción de la factura, dichas cuotas se
    entenderán soportadas cuando se devenguen.» -/
def mayDeduct (accrual : Date) (invoiceReceived : Option Date) (periodEnd filed : Date) : Bool :=
  match invoiceReceived with
  | none => false
  | some r => decide (accrual ≤ periodEnd) && decide (r ≤ periodEnd) && decide (filed ≤ civilExpiry accrual (.years 4))

/-- With a dispute over the right: four years from the final decision.
    [L:1992:37 art. 100] «El derecho a la deducción caduca cuando el titular no lo hubiera ejercitado en los plazos y cuantías señalados en el artículo 99 de esta Ley. No obstante, en los casos en que la procedencia del derecho a deducir o la cuantía de la deducción esté pendiente de la resolución de una controversia» «el derecho a la deducción caducará cuando hubiesen transcurrido cuatro años desde la fecha en que la resolución o sentencia sean firmes» -/
def lastDayAfterDispute (finalDecision : Date) : Date := civilExpiry finalDecision (.years 4)

theorem no_invoice_no_deduction (a p f : Date) : mayDeduct a none p f = false := rfl

/-- An excess left to carry forward counts four years from the return that shows it, not from the purchase.
    [L:1992:37 art. 99] «siempre que no hubiesen transcurrido cuatro años contados a partir de la presentación de la declaración-liquidación en que se origine dicho exceso» -/
def excessLastDay (returnFiled : Date) : Date := civilExpiry returnFiled (.years 4)

/-! ## Pro rata -/

/-- General pro rata of a business with taxed and exempt sales, in whole hundredths, rounded up; `none` without sales.
    [L:1992:37 art. 102] «efectúe conjuntamente entregas de bienes o prestaciones de servicios que originen el derecho a la deducción y otras operaciones de análoga naturaleza que no habiliten para el ejercicio del citado derecho»
    [L:1992:37 art. 104] «La prorrata de deducción resultante de la aplicación de los criterios anteriores se redondeará en la unidad superior.» -/
def generalProRata (givingRight total : NatCents) : Option Nat :=
  if total = 0 then none else some ((100 * givingRight + (total - 1)) / total)

/-- Sales that do not count on either side: own investment goods, occasional sales of immovables or financial operations, operations not subject. A lessor's letting always counts.
    [L:1992:37 art. 104] «El importe de las entregas y exportaciones de los bienes de inversión que el sujeto pasivo haya utilizado en su actividad empresarial o profesional.»
    «El importe de las operaciones inmobiliarias o financieras que no constituyan actividad empresarial o profesional habitual del sujeto pasivo.» «En todo caso se reputará actividad empresarial o profesional habitual del sujeto pasivo la de arrendamiento.» -/
inductive Sale where
  | ordinary | ownInvestmentGood | occasionalPropertyOrFinance | letting | notSubject
  deriving DecidableEq, Repr

def Sale.counts : Sale → Bool
  | .ordinary | .letting => true
  | .ownInvestmentGood | .occasionalPropertyOrFinance | .notSubject => false

/-- FINDING: rounding up gives a doctor who sells one cent of taxed goods beside a million of exempt care a general pro rata of one hundredth; without the cent he gets nothing. Where the special rule of art. 103 is compulsory, that hundredth is taken of the input tax on things of common use only. -/
theorem one_cent_is_worth_one_percent : generalProRata 1 (euros 1000000 + 1) = some 1 ∧ generalProRata 0 (euros 1000000) = some 0 := by decide

theorem all_taxed (t : NatCents) (h : 0 < t) : generalProRata t t = some 100 := by
  have h0 : t ≠ 0 := Nat.ne_of_gt h
  have : (100 * t + (t - 1)) / t = 100 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt (Nat.sub_lt h Nat.one_pos)]
  simp [generalProRata, h0, this]

/-- Input tax of a year by its use. -/
structure InputTax where
  onlyForTaxed : NatCents
  onlyForExempt : NatCents
  common : NatCents
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 106] «utilizados exclusivamente en la realización de operaciones que originen el derecho a la deducción podrán deducirse íntegramente» «utilizados exclusivamente en la realización de operaciones que no originen el derecho a deducir no podrán ser objeto de deducción»
    «podrán ser deducidas en la proporción resultante de aplicar al importe global de las mismas el porcentaje a que se refiere el artículo 104» -/
def InputTax.special (t : InputTax) (percent : Nat) : NatCents := t.onlyForTaxed + t.common * percent / 100

def InputTax.general (t : InputTax) (percent : Nat) : NatCents := (t.onlyForTaxed + t.onlyForExempt + t.common) * percent / 100

/-- [L:1992:37 art. 103] «Cuando los sujetos pasivos opten por la aplicación de dicha regla en los plazos y forma que se determinen reglamentariamente.»
    «Cuando el montante total de las cuotas deducibles en un año natural por aplicación de la regla de prorrata general exceda en un 10 por ciento o más del que resultaría por aplicación de la regla de prorrata especial.» -/
def specialApplies (t : InputTax) (percent : Nat) (chosen : Bool) : Bool :=
  chosen || decide (0 < t.general percent ∧ 110 * t.special percent ≤ 100 * t.general percent)

def deductible (t : InputTax) (percent : Nat) (chosen : Bool) : NatCents :=
  if specialApplies t percent chosen then t.special percent else t.general percent

/-- Without a choice the general rule never gives over 110 per cent of what the exact attribution gives. -/
theorem general_is_bounded (t : InputTax) (p : Nat) : deductible t p false ≤ t.special p ∨ 100 * deductible t p false < 110 * t.special p ∨ deductible t p false = 0 := by
  unfold deductible specialApplies
  by_cases h : 0 < t.general p ∧ 110 * t.special p ≤ 100 * t.general p
  · simp [h]
  · simp only [h, Bool.false_or, decide_false, Bool.false_eq_true, ite_false]
    simp only [NatCents] at *
    omega

/-! ## Investment goods -/

/-- Years over which the first deduction is checked, the first one included.
    [L:1992:37 art. 107] «deberán regularizarse durante los cuatro años naturales siguientes» «Tratándose de terrenos o edificaciones, las cuotas deducibles por su adquisición deberán regularizarse durante los nueve años naturales siguientes a la correspondiente adquisición.» -/
def parts (landOrBuilding : Bool) : Nat := if landOrBuilding then 10 else 5

/-- Payment (positive) or further deduction (negative) for one later year. Nothing if the percentage moved by ten points or less, or once the good is lost without fault.
    [L:1992:37 art. 107] «exista una diferencia superior a diez puntos»
    [L:1992:37 art. 109] «La diferencia positiva o negativa se dividirá por cinco o, tratándose de terrenos o edificaciones, por diez» -/
def yearlyAdjustment (inputTax : NatCents) (first later : Nat) (landOrBuilding : Bool) : Int :=
  if first ≤ later + 10 ∧ later ≤ first + 10 then 0
  else (((inputTax * first / 100 : Nat) : Int) - ((inputTax * later / 100 : Nat) : Int)) / (parts landOrBuilding : Int)

/-- Ten points change nothing; eleven points bring in the whole difference. -/
theorem ten_points :
    yearlyAdjustment (euros 21000) 100 90 true = 0 ∧ yearlyAdjustment (euros 21000) 100 89 true = 23100 := by decide

/-- One adjustment on a sale `yearsLater` calendar years after purchase, or after first use if later: the years left count as used only for taxed operations if the sale is taxed, only for exempt ones if not. The further deduction is capped by the tax on the sale.
    [L:1992:37 art. 110] «Si la entrega estuviere sujeta al impuesto y no exenta, se considerará que el bien de inversión se empleó exclusivamente en la realización de operaciones que originan el derecho a deducir durante todo el año en que se realizó dicha entrega y en los restantes»
    «no será deducible la diferencia entre la cantidad que resulte de la aplicación de lo dispuesto en el párrafo anterior y el importe de la cuota devengada por la entrega del bien»
    «Si la entrega resultare exenta o no sujeta, se considerará que el bien de inversión se empleó exclusivamente en la realización de operaciones que no originan el derecho a deducir»
    «Se exceptúan de lo previsto en el primer párrafo de esta regla las entregas de bienes de inversión exentas o no sujetas que originen el derecho a la deducción» «Lo dispuesto en este artículo no será de aplicación, en ningún caso, a las operaciones a que se refiere el artículo 7,
    número 1.º, de esta Ley.» -/
def saleAdjustment (inputTax : NatCents) (first : Nat) (landOrBuilding : Bool) (yearsLater : Nat) (taxed : Bool) (taxOnSale : NatCents) (wholeBusiness : Bool) : Int :=
  let left := parts landOrBuilding - yearsLater
  if wholeBusiness then 0
  else if taxed then -((min (inputTax * (100 - first) / 100 * left / parts landOrBuilding) taxOnSale : Nat) : Int)
  else ((inputTax * first / 100 * left / parts landOrBuilding : Nat) : Int)

/-- Premises bought with 42,000 euros of tax, all deducted, and sold in the third year after without waiver: seven tenths go back. With waiver, nothing. This is why the seller wants the waiver. -/
theorem premises_sold :
    saleAdjustment (euros 42000) 100 true 3 false 0 false = 2940000 ∧ saleAdjustment (euros 42000) 100 true 3 true (euros 50000) false = 0 ∧
    saleAdjustment (euros 42000) 100 true 10 false 0 false = 0 := by decide

/-- FINDING: the limit below which a good is no investment good is still written in pesetas.
    [L:1992:37 art. 108] «Cualquier otro bien cuyo valor de adquisición sea inferior a quinientas mil pesetas.» «normalmente destinados a ser utilizados por un período de tiempo superior a un año como instrumentos de trabajo o medios de explotación» -/
def isInvestmentGood (lastsOverAYear : Bool) (pesetas : Nat) : Bool := lastsOverAYear && decide (500000 ≤ pesetas)

theorem limit_in_pesetas : isInvestmentGood true 499999 = false ∧ isInvestmentGood true 500000 = true := by decide

/-! ## Unpaid invoices -/

/-- Claim whose value added tax the seller paid and never got. -/
structure UnpaidClaim where
  /-- Day from which the wait runs: that of the tax; for a price in instalments or deferred over a year, the day on which the unpaid part fell due. -/
  start : Date
  /-- Day of the tax (*devengo*), which decides on which side of an insolvency order the claim stands. -/
  accrual : Date
  /-- Taxable base without tax. -/
  base : NatCents
  debtorIsBusiness : Bool
  debtorIsPublicBody : Bool
  /-- Turnover of the seller in the year before. -/
  sellerTurnover : NatCents
  inTheBooks : Bool
  /-- Claimed in court, through a notary or in another provable way; from a public body, its certificate instead. -/
  claimed : Bool
  /-- Part covered by a real security, a bank or a credit insurance. -/
  secured : NatCents
  related : Bool
  debtorInSpain : Bool
  /-- Order opening insolvency proceedings, if any. -/
  insolvency : Option Date
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 80] «no hubiese excedido durante el año natural inmediato anterior de 6.010.121,04 euros, el plazo a que se refiere esta condición 1.ª podrá ser, de seis meses o un año» -/
def small (turnover : NatCents) : Bool := decide (turnover ≤ 601012104)

/-- Conditions other than time.
    [L:1992:37 art. 80] «Que esta circunstancia haya quedado reflejada en los Libros Registros exigidos para este Impuesto.» «Que el destinatario de la operación actúe en la condición de empresario o profesional, o, en otro caso, que la base imponible de aquella, Impuesto sobre el Valor
    Añadido excluido, sea superior a 50 euros.» «Que el sujeto pasivo haya instado su cobro mediante reclamación judicial al deudor o por medio de requerimiento notarial al mismo, o por cualquier otro medio que acredite fehacientemente la reclamación del cobro a aquel»
    «se sustituirán por una certificación expedida por el órgano competente del Ente público deudor» «Créditos que disfruten de garantía real, en la parte garantizada.» «Créditos entre personas o entidades vinculadas»
    «Tampoco procederá la modificación de la base imponible cuando el destinatario de las operaciones no esté establecido en el territorio de aplicación del Impuesto, ni en Canarias, Ceuta o Melilla.» -/
def UnpaidClaim.qualifies (c : UnpaidClaim) : Bool :=
  c.inTheBooks && (c.debtorIsBusiness || decide (euros 50 < c.base)) && c.claimed && !c.related && c.debtorInSpain && decide (c.secured < c.base)

/-- Window after waiting `wait` months: the days after the wait, for six months. -/
def inWindow (start : Date) (wait : Nat) (day : Date) : Bool :=
  decide (civilExpiry start (.months wait) < day) && decide (day ≤ civilExpiry (civilExpiry start (.months wait)) (.months 6))

/-- Whether the corrective invoice may be issued on `day` because the debt is bad.
    [L:1992:37 art. 80] «Que haya transcurrido un año desde el devengo del Impuesto repercutido sin que se haya obtenido el cobro de todo o parte del crédito derivado del mismo.» «deberá haber transcurrido un año desde el vencimiento del plazo o plazos impagados»
    «La modificación deberá realizarse en el plazo de los seis meses siguientes a la finalización del periodo de seis meses o un año»
    «con posterioridad al auto de declaración de concurso para los créditos correspondientes a cuotas repercutidas por operaciones cuyo devengo se produzca con anterioridad a dicho auto» -/
def UnpaidClaim.badDebtRelief (c : UnpaidClaim) (day : Date) : Bool :=
  c.qualifies && (inWindow c.start 12 day || (small c.sellerTurnover && inWindow c.start 6 day)) &&
  match c.insolvency with
  | some order => !(decide (c.accrual < order) && decide (order ≤ day))
  | none => true

/-- Last day with an insolvent debtor: two months after the longest time to lodge claims, today one month from the day after publication in the gazette. A debt of a public body is outside.
    [L:1992:37 art. 80] «siempre que, con posterioridad al devengo de la operación, se dicte auto de declaración de concurso» «no podrá efectuarse después de transcurrido el plazo de dos meses contados a partir del fin del plazo máximo fijado en el número 5.º del apartado 1 del artículo 21
    de la Ley 22/2003, de 9 de julio, Concursal»
    [RDLEG:2020:1 art. da-2] «se entenderán realizadas a los preceptos correspondientes del texto refundido que se aprueba»
    [RDLEG:2020:1 art. 28] «en el plazo de un mes a contar desde el día siguiente a la publicación de la declaración de concurso en el “Boletín Oficial del Estado”» -/
def insolvencyLastDay (published : Date) : Date := civilExpiry (civilExpiry published (.months 1)) (.months 2)

/-- The insolvency route: the opposite side of the bad-debt one, with no wait, no minimum and no claim, but the invoice must stand in the books in time.
    [RD:1992:1624 art. 24] «Las operaciones cuya base imponible se pretenda rectificar deberán haber sido facturadas y anotadas en el libro registro de facturas expedidas por el acreedor en tiempo y forma.» -/
def UnpaidClaim.insolvencyRelief (c : UnpaidClaim) (published day : Date) : Bool :=
  match c.insolvency with
  | some order => c.inTheBooks && decide (c.accrual < order) && decide (order ≤ day) && decide (day ≤ insolvencyLastDay published) && !c.related && c.debtorInSpain && !c.debtorIsPublicBody && decide (c.secured < c.base)
  | none => false

/-- An order for an earlier debt closes one way on the day on which it opens the other: never both, for the same day. -/
theorem one_way_at_a_time (c : UnpaidClaim) (p day : Date) (h : c.insolvencyRelief p day = true) : c.badDebtRelief day = false := by
  unfold UnpaidClaim.insolvencyRelief at h
  unfold UnpaidClaim.badDebtRelief
  cases hi : c.insolvency with
  | none => simp [hi] at h
  | some o =>
    simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1.1.1.1.1.1.2, h.1.1.1.1.1.2]

/-- Invoice of 15 January 2025 to a business. -/
def invoice (turnover : NatCents) : UnpaidClaim :=
  ⟨⟨2025, 1, 15⟩, ⟨2025, 1, 15⟩, euros 1000, true, false, turnover, true, true, 0, false, true, none⟩

/-- A small seller may act from July 2025 to July 2026, a large one only from January to July 2026. -/
theorem windows :
    (invoice (euros 1000000)).badDebtRelief ⟨2025, 7, 16⟩ = true ∧ (invoice (euros 1000000)).badDebtRelief ⟨2026, 7, 15⟩ = true ∧ (invoice (euros 1000000)).badDebtRelief ⟨2026, 7, 16⟩ = false ∧
    (invoice (euros 9000000)).badDebtRelief ⟨2025, 7, 16⟩ = false ∧ (invoice (euros 9000000)).badDebtRelief ⟨2026, 1, 16⟩ = true := by decide

/-- A machine sold in January 2024 with the price due in June 2026; the buyer goes insolvent in March 2026. The tax was born before the order, so only the insolvency route is open, though the price fell due after it. -/
theorem deferred_price_before_insolvency :
    let c : UnpaidClaim := { invoice 0 with start := ⟨2026, 6, 15⟩, accrual := ⟨2024, 1, 15⟩, insolvency := some ⟨2026, 3, 2⟩ }
    c.insolvencyRelief ⟨2026, 3, 10⟩ ⟨2026, 5, 4⟩ = true ∧ c.badDebtRelief ⟨2027, 1, 15⟩ = false := by decide

/-- FINDING: a small debt of a consumer is never relieved, so a shop with a hundred unpaid sales of 50 euros has paid their tax for good, and one with a single sale of 50 euros and a cent gets it back. -/
theorem fifty_euros (c : UnpaidClaim) (h : c.debtorIsBusiness = false) (hb : c.base ≤ euros 50) (day : Date) : c.badDebtRelief day = false := by
  have : ¬ euros 50 < c.base := Nat.not_lt.mpr hb
  simp [UnpaidClaim.badDebtRelief, UnpaidClaim.qualifies, h, this]

/-- Last day to tell the agency of the reduction, by its form.
    [RD:1992:1624 art. 24] «en el plazo de un mes contado desde la fecha de expedición de la factura rectificativa» -/
def noticeLastDay (correctiveInvoice : Date) : Date := civilExpiry correctiveInvoice (.months 1)

/-- What happens after the relief. -/
inductive AfterRelief where
  | paid
  | sellerWithdrewClaim
  | agreementToPay
  deriving DecidableEq, Repr

/-- Whether the tax rises again. A business that pays late does not make it rise; an agreement to pay does, though nothing is paid.
    [L:1992:37 art. 80] «ésta no se volverá a modificar al alza aunque el sujeto pasivo obtuviese el cobro total o parcial de la contraprestación, salvo cuando el destinatario no actúe en la condición de empresario o profesional»
    «cuando el sujeto pasivo desista de la reclamación judicial al deudor o llegue a un acuerdo de cobro con el mismo con posterioridad al requerimiento notarial efectuado, como consecuencia de éste o por cualquier otra causa, deberá modificar nuevamente la base imponible al alza» -/
def risesAgain (e : AfterRelief) (debtorIsBusiness : Bool) : Bool :=
  match e with
  | .paid => !debtorIsBusiness
  | .sellerWithdrewClaim | .agreementToPay => true

/-- FINDING: a promise to pay costs the seller the relief, payment itself does not. A business debtor who simply pays leaves the seller with the relief. -/
theorem promise_worse_than_payment : risesAgain .agreementToPay true = true ∧ risesAgain .paid true = false := by decide

/-- Tax in a partial payment: the payment includes it in proportion.
    [L:1992:37 art. 80] «se entenderá que el Impuesto sobre el Valor Añadido está incluido en las cantidades percibidas y en la misma proporción que la parte de contraprestación satisfecha» -/
def taxStillUnpaid (tax total paid : NatCents) : NatCents := tax * (total - paid) / total

theorem half_paid : taxStillUnpaid (euros 210) (euros 1210) (euros 605) = euros 105 := by decide

/-! ## Charging the tax -/

/-- A year after the tax fell due the seller can no longer charge it, and still owes it.
    [L:1992:37 art. 88] «Se perderá el derecho a la repercusión cuando haya transcurrido un año desde la fecha del devengo.» «quedando éste obligado a soportarlo siempre que la repercusión se ajuste a lo dispuesto en esta Ley, cualesquiera que fueran las estipulaciones existentes entre
    ellos» -/
def mayCharge (accrual day : Date) : Bool := decide (accrual ≤ day) && decide (day ≤ civilExpiry accrual (.years 1))

/-- Correction of an amount wrongly charged. `lawRaisedRate`: the month of the new rate and the next one.
    [L:1992:37 art. 89] «siempre que no hubiesen transcurrido cuatro años a partir del momento en que se devengó el impuesto correspondiente a la operación o, en su caso, se produjeron las circunstancias a que se refiere el citado artículo 80»
    «Cuando la rectificación no esté motivada por las causas previstas en el artículo 80 de esta Ley, implique un aumento de las cuotas repercutidas y los destinatarios de las operaciones no actúen como empresarios o profesionales, salvo en supuestos de elevación legal de los tipos
    impositivos» «resulte acreditado, mediante datos objetivos, que dicho sujeto pasivo participaba en un fraude» -/
structure Correction where
  /-- Day of the tax, or of the event of article 80. -/
  since : Date
  day : Date
  increases : Bool
  customerIsBusiness : Bool
  causeOfArticle80 : Bool
  lawRaisedRate : Bool
  /-- The agency found more tax than declared, and the seller took part in a fraud or should have known of it. -/
  fraudFound : Bool
  deriving DecidableEq, Repr

def Correction.allowed (c : Correction) : Bool :=
  decide (c.day ≤ civilExpiry c.since (.years 4)) && !c.fraudFound &&
  !(c.increases && !c.customerIsBusiness && !c.causeOfArticle80 && !c.lawRaisedRate)

/-- A shop that charged 10 instead of 21 per cent bears the difference itself; from a business customer it can still ask it. -/
theorem consumer_keeps_low_price (c : Correction) (h : c.increases = true ∧ c.customerIsBusiness = false ∧ c.causeOfArticle80 = false ∧ c.lawRaisedRate = false) : c.allowed = false := by
  simp [Correction.allowed, h]

/-- Price offered to a public body: the tax is always inside.
    [L:1992:37 art. 88] «se entenderá siempre que los sujetos pasivos del impuesto, al formular sus propuestas económicas, aunque sean verbales, han incluido dentro de las mismas el Impuesto sobre el Valor Añadido que, no obstante, deberá ser repercutido como partida independiente, cuando así proceda, en los documentos que se presenten para el cobro, sin que el importe global contratado
    experimente incremento» -/
def baseInPublicOffer (offer : NatCents) (rate : BasisPoints) : NatCents := divRound (offer * 10000) (10000 + rate) .halfUp

theorem public_offer : baseInPublicOffer (euros 12100) 2100 = euros 10000 := by decide

/-! ## Invoices and returns -/

/-- Day 16 of the next month, before which invoices to businesses must be issued. -/
def sixteenthNext (d : Date) : Date := let n := (⟨d.year, d.month, 1⟩ : Date).addMonths 1; ⟨n.year, n.month, 16⟩

/-- Last day to issue the invoice; it is sent in the same moment, or to a business by the same day.
    [RD:2012:1619 art. 11] «Las facturas deberán ser expedidas en el momento de realizarse la operación. No obstante, cuando el destinatario de la operación sea un empresario o profesional que actúe como tal, las facturas deberán expedirse antes del día 16 del mes siguiente a aquél en que
    se haya producido el devengo del Impuesto»
    [RD:2012:1619 art. 18] «cuando el destinatario sea un empresario o profesional que actúe como tal, antes del día 16 del mes siguiente a aquél en que se haya producido el devengo del Impuesto» -/
def invoiceLastDay (operation accrual : Date) (customerIsBusiness : Bool) : Date :=
  if customerIsBusiness then (sixteenthNext accrual).addDays (-1) else operation

theorem december_invoice : invoiceLastDay ⟨2026, 12, 3⟩ ⟨2026, 12, 3⟩ true = ⟨2027, 1, 15⟩ ∧ invoiceLastDay ⟨2026, 12, 3⟩ ⟨2026, 12, 3⟩ false = ⟨2026, 12, 3⟩ := by decide

/-- A simplified invoice (ticket) is enough: up to 400 euros, or 3,000 in the listed trades (retail, home delivery, passenger transport, restaurants, dance halls, hairdressers, sports, parking, laundry, toll roads), tax included, or to correct another.
    [RD:2012:1619 art. 4] «Cuando su importe no exceda de 400 euros, Impuesto sobre el Valor Añadido incluido» «cuando deba expedirse una factura rectificativa» «cuando su importe no exceda de 3.000 euros, Impuesto sobre el Valor Añadido incluido» -/
def simplifiedAllowed (total : NatCents) (listedTrade corrective : Bool) : Bool :=
  corrective || decide (total ≤ euros 400) || (listedTrade && decide (total ≤ euros 3000))

/-- Duty to invoice. Exempt operations need none, except health care, land, buildings and some more; a business customer, a legal person outside business, a public administration, or whoever needs it for a tax right, always gets one.
    [RD:2012:1619 art. 2] «Aquellas en las que el destinatario sea un empresario o profesional que actúe como tal, con independencia del régimen de tributación al que se encuentre acogido el empresario o profesional que realice la operación, así como cualesquiera otras en las que el
    destinatario así lo exija para el ejercicio de cualquier derecho de naturaleza tributaria.» «Aquellas de las que sean destinatarias personas jurídicas que no actúen como empresarios o profesionales»
    [RD:2012:1619 art. 3] «No existirá obligación de expedir factura, salvo en los supuestos contenidos en el apartado 2 del artículo 2 de este Reglamento» «la expedición de factura será obligatoria en las operaciones exentas de este Impuesto de acuerdo con el artículo 20.Uno.2.º, 3.º,
    4.º, 5.º, 15.º, 20.º, 22.º, 24.º, 25.º y 28.º de la Ley del Impuesto» -/
def mustInvoice (exempt listedExempt retailSurchargeRegime customerEntitled : Bool) : Bool :=
  customerEntitled || !((exempt && !listedExempt) || retailSurchargeRegime)

/-- A corrective invoice comes as soon as the ground is known, within four years.
    [RD:2012:1619 art. 15] «deberá efectuarse tan pronto como el obligado a expedirla tenga constancia de las circunstancias» «siempre que no hubiesen transcurrido cuatro años a partir del momento en que se devengó el Impuesto» -/
def correctiveLastDay (since : Date) : Date := civilExpiry since (.years 4)

/-- Last day of the return for a quarter, before any move from a non-working day: 20th of the next month, 30 January for the last one.
    [RD:1992:1624 art. 71] «El período de liquidación coincidirá con el trimestre natural.» «hubiese excedido durante el año natural inmediato anterior de 6.010.121,04 euros» «durante los veinte primeros días naturales del mes siguiente al correspondiente período de liquidación trimestral»
    «la declaración-liquidación correspondiente al último período del año deberá presentarse durante los treinta primeros días naturales del mes de enero» «incluso en los casos en que no existan cuotas devengadas ni se practique deducción» -/
def quarterlyReturnLastDay (year : Int) (quarter : Fin 4) : Date :=
  match quarter with
  | 0 => ⟨year, 4, 20⟩ | 1 => ⟨year, 7, 20⟩ | 2 => ⟨year, 10, 20⟩ | 3 => ⟨year + 1, 1, 30⟩

/-- Only quarterly payers use that table: the others file each month. -/
def monthlyPayer (turnoverLastYear : NatCents) : Bool := decide (601012104 < turnoverLastYear)

/-- Last day of the return for a month: the 30th of the next one, and the last of February for January.
    [RD:1992:1624 art. 71] «durante los treinta primeros días naturales del mes siguiente al correspondiente período de liquidación mensual, o hasta el último día del mes de febrero en el caso de la declaración-liquidación correspondiente al mes de enero» -/
def monthlyReturnLastDay (year : Int) (month : Nat) : Option Date :=
  if month = 0 ∨ 12 < month then none
  else if month = 12 then some ⟨year + 1, 1, 30⟩
  else if month = 1 then some ⟨year, 2, daysInMonth year 2⟩
  else some ⟨year, month + 1, 30⟩

theorem january_return : monthlyReturnLastDay 2027 1 = some ⟨2027, 2, 28⟩ ∧ monthlyReturnLastDay 2028 1 = some ⟨2028, 2, 29⟩ ∧ monthlyReturnLastDay 2027 3 = some ⟨2027, 4, 30⟩ := by decide

/-- Whether periodic returns are due at all: also without any tax to pay or deduct, but not from who does nothing but exempt operations, such as a doctor or the landlord of a home.
    [RD:1992:1624 art. 71] «no alcanzará a aquellos sujetos pasivos que realicen exclusivamente las operaciones exentas comprendidas en los artículos 20 y 26 de la Ley del Impuesto» -/
def filesReturns (onlyExemptOperations : Bool) : Bool := !onlyExemptOperations

/-! ## One return a year, from 2027 -/

/-- Special regimes and situations that shut out the yearly return. -/
inductive OtherRegime where
  | none | simplified | groupOfEntities | cash | monthlyPeriod | taxCurrentAccount
  deriving DecidableEq, Repr

/-- Whether a trader may choose one return a year: a natural person, or an entity whose members all are, with sales up to 85,000 euros in the year before, raised to a year after a start in it. A newcomer may choose it at once. Who is in the cash regime may leave it for this one in March 2027.
    [L:1992:37@2027-01-01 art. 163-novovicies] «que sean personas físicas o entidades en régimen de atribución de rentas en el Impuesto sobre la Renta de las Personas Físicas, siempre que, en este último caso, todos sus socios, herederos, comuneros o partícipes sean personas físicas, cuyo volumen de operaciones durante el año natural anterior no haya superado
    los 85.000 euros» «el importe del volumen de operaciones deberá elevarse al año»
    [L:1992:37@2027-01-01 art. 163-tricies] «opten por su aplicación en los términos que se establezcan reglamentariamente» «Los empresarios o profesionales acogidos al régimen especial del criterio de caja.»
    [RD:1992:1624@2027-01-01 art. dt-7] «podrán optar por la aplicación del régimen especial durante el mes de marzo de dicho año con efectos en el ejercicio 2027»
    [L:1992:37@2027-01-01 art. 163-untricies] «Las operaciones acogidas a cualquiera de los demás regímenes especiales, salvo las relativas al régimen especial de los bienes usados, objetos de arte, antigüedades y objetos de colección, al de oro de inversión o al de las agencias de viajes.» -/
def yearlyReturnOpen (year : Nat) (onlyNaturalPersons : Bool) (salesYearBefore : NatCents) (other : OtherRegime) : Bool :=
  decide (2027 ≤ year) && onlyNaturalPersons && decide (salesYearBefore ≤ euros 85000) && other == .none

/-- Each of the three payments on account, charged on 20 April, July and October: a quarter of the result of the year before; nothing if that was not positive or the business starts.
    [L:1992:37@2027-01-01 art. 163-duotricies] «El periodo de liquidación de los empresarios o profesionales acogidos al régimen especial coincidirá con el año natural.» «será el resultado de dividir dicho importe entre cuatro» «el importe del pago a cuenta será cero»
    [RD:1992:1624@2027-01-01 art. 61-octodecies] «los días 20 de abril, 20 de julio y 20 de octubre» «se deducirán de la cuota resultante de la declaración-liquidación anual» -/
def yearlyRegimePayment (resultYearBefore : Int) : NatCents := resultYearBefore.toNat / 4

/-- The three payments never reach the tax of the year before: a quarter of it is left for January. -/
theorem three_payments (r : Int) : 3 * yearlyRegimePayment r ≤ r.toNat := by
  unfold yearlyRegimePayment; simp only [NatCents] at *; omega

/-! ## Small traders -/

/-- Retailer under the equivalence surcharge: his suppliers charge him tax and surcharge, he files nothing and deducts nothing.
    [L:1992:37 art. 148] «se aplicará a los comerciantes minoristas que sean personas físicas o entidades en régimen de atribución de rentas»
    [L:1992:37 art. 154] «se efectuará mediante la repercusión del recargo de equivalencia efectuada por sus proveedores» «Tampoco podrán deducir las cuotas soportadas por las adquisiciones o importaciones de bienes de cualquier naturaleza»
    «sin que, en ningún caso, puedan incrementar dicho porcentaje en el importe del recargo de equivalencia»
    [L:1992:37 art. 161] «Con carácter general, el 5,2 por ciento.» «el 1,4 por ciento» «el 0,50 por ciento» -/
def surcharge (rate : BasisPoints) : Option BasisPoints :=
  if rate = 2100 then some 520 else if rate = 1000 then some 140 else if rate = 400 then some 50 else none

/-- All value added tax and surcharge on goods bought at `cost` and sold at `cost + margin`, in ten thousandths of a cent: ordinary regime and surcharge regime. -/
def ordinaryBurden (cost margin rate : Nat) : Nat := (cost + margin) * rate
def surchargeBurden (cost rate extra : Nat) : Nat := cost * (rate + extra)

/-- The surcharge does not look at the margin: at the general rate it takes less than the ordinary regime when 52 parts of the cost are less than 210 of the margin, that is above a margin of 24.8 per cent, and more below it. -/
theorem margin_that_pays (cost margin : Nat) : surchargeBurden cost 2100 520 < ordinaryBurden cost margin 2100 ↔ 52 * cost < 210 * margin := by
  unfold surchargeBurden ordinaryBurden; omega

/-- Cash regime: by choice, up to 2,000,000 euros of turnover; the tax is due when paid, at the latest on 31 December of the next year.
    [L:1992:37 art. 163-decies] «no haya superado los 2.000.000 de euros» «Quedarán excluidos del régimen de caja los sujetos pasivos cuyos cobros en efectivo respecto de un mismo destinatario durante el año natural superen la cuantía que se determine reglamentariamente.»
    [L:1992:37 art. 163-terdecies] «en el momento del cobro total o parcial del precio por los importes efectivamente percibidos o si este no se ha producido, el devengo se producirá el 31 de diciembre del año inmediato posterior a aquel en que se haya realizado la operación» -/
def cashRegimeOpen (turnoverLastYear : NatCents) (cashFromOneCustomerTooHigh : Bool) : Bool := decide (turnoverLastYear ≤ euros 2000000) && !cashFromOneCustomerTooHigh

def cashAccrual (operation : Date) (paid : Option Date) : Date :=
  let last : Date := ⟨operation.year + 1, 12, 31⟩
  match paid with
  | some p => if p < last then p else last
  | none => last

theorem cash_never_later (o : Date) (p : Option Date) : cashAccrual o p ≤ ⟨o.year + 1, 12, 31⟩ := by
  unfold cashAccrual
  cases p with
  | none => exact Int.le_refl _
  | some q =>
    by_cases h : q < (⟨o.year + 1, 12, 31⟩ : Date)
    · simp only [h, ite_true]; exact Int.le_of_lt h
    · simp only [h, ite_false]; exact Int.le_refl _

end SpanishLaw.Tax.VATDeduction
