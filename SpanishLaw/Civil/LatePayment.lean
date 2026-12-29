import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Days

/-!
# Late payment in commercial operations

Payments between businesses: how many days, what happens without a clause, the ceiling of sixty days, default without notice, the rate of eight points above that of
the European Central Bank, a fixed sum of forty euros for the costs of collection, and clauses that are void. Retail suppliers, food and road haulage have rules of their own.

COVERS L:2004:3 1-11
COVERS L:1996:7 17
COVERS L:2010:15 1-4
COVERS L:2017:9 198, 216
LEFT OUT L:2017:9 198: payments on account and their seizure; last days, suspension and end of the contract are in `Public/ProcurementPerformance`
LEFT OUT L:2017:9 216: retention of the guarantee, electronic invoices of subcontractors
LEFT OUT L:2010:15 1-4: articles that amended other acts, and the duties of the administrations to report on their payments
LEFT OUT L:2004:3 1, 11: purpose, codes of good practice
LEFT OUT L:2004:3 9: associations that join a public body to complain against buyers of high volume, and competition law
LEFT OUT L:2013:12 14-bis: the other unfair practices in the food chain, forbidden outright or unless clearly agreed
LEFT OUT L:2013:12 9: the written food contract, its other contents and the sanctions
LEFT OUT L:2010:15 dt-2, dt-3: longer ceilings until 2013, for contracts of that time
LEFT OUT L:1996:7 17: documents for deliveries, and consumable goods first delivered under another title
Payments by the administration follow the act on public contracts (L:2017:9); see `administrationTermAllowed`.
-/

namespace SpanishLaw.Civil.LatePayment

open SpanishLaw.Core

/-! ## Scope -/

inductive Party where
  /-- [L:2004:3 art. 2] «Empresa, a cualquier persona física o jurídica que actúe en el ejercicio de su actividad independiente económica o profesional.» -/
  | business
  | administration
  | consumer
  deriving DecidableEq, Repr

inductive PaymentKind where
  | priceOfGoodsOrServices
  /-- Interest under the law on cheques, notes and bills of exchange. -/
  | negotiableInstrument
  | compensationForDamage
  /-- Debt in insolvency proceedings against the debtor. -/
  | insolvencyDebt
  deriving DecidableEq, Repr

/-- [L:2004:3 art. 3] «Esta Ley será de aplicación a todos los pagos efectuados como contraprestación en las operaciones comerciales realizadas entre empresas, o entre empresas y la Administración» «así como las realizadas entre los contratistas principales y sus proveedores y subcontratistas» «Quedan fuera del
    ámbito de aplicación de esta Ley: a) Los pagos efectuados en las operaciones comerciales en las que intervengan consumidores. b) Los intereses relacionados con la legislación en materia de cheques, pagarés y letras de cambio y los pagos de indemnizaciones por daños, incluidos los pagos por entidades aseguradoras. c) Las
    deudas sometidas a procedimientos concursales incoados contra el deudor, que se regirán por lo establecido en su legislación especial.» -/
def applies (debtor creditor : Party) (k : PaymentKind) : Bool :=
  k == .priceOfGoodsOrServices &&
    (match debtor, creditor with
      | .business, .business | .administration, .business | .business, .administration => true
      | _, _ => false)

theorem consumer_is_out (p : Party) (k : PaymentKind) : applies .consumer p k = false ∧ applies p .consumer k = false := by
  cases p <;> cases k <;> decide

/-! ## How many days -/

/-- What is bought, for the ceilings that depend on it. -/
inductive Goods where
  /-- Goods without a special rule. -/
  | ordinary
  /-- Services other than road haulage. -/
  | service
  /-- Kept fit for less than thirty days, or needing a regulated temperature. -/
  | freshOrPerishableFood
  | otherFood
  /-- Fungible, bought habitually by consumers, with high rotation, and no food. -/
  | massConsumption
  /-- Price of a road haulage. -/
  | roadHaulage
  deriving DecidableEq, Repr

inductive Buyer where
  /-- Retailer, or wholesaler and intermediary treated alike: [L:1996:7 art. da-6] «será de aplicación a las entidades de cualquier naturaleza jurídica, que se dediquen al comercio mayorista o que realicen adquisiciones o presten servicios de intermediación para negociar las mismas por cuenta o encargo de
      otros comerciantes». -/
  | trader
  | otherBusiness
  | administration
  deriving DecidableEq, Repr

/-- How the days and the limit work out for one bargain; days are natural days. -/
inductive Ceiling where
  | days (n : Nat)
  /-- No number: beyond the days that need them the payment must be secured by documents (`traderDocuments`). -/
  | noNumber
  deriving DecidableEq, Repr

/-- The longest term that may be agreed for a price, `none` where another act answers. `compensated`: express agreement with an economic compensation for the supplier equal to the longer delay.
    [L:2004:3 art. 4] «Los plazos de pago indicados en los apartados anteriores podrán ser ampliados mediante pacto de las partes sin que, en ningún caso, se pueda acordar un plazo superior a 60 días naturales.»
    [L:2004:3 art. da-1] «En el ámbito de los pagos a los proveedores del comercio que regula la Ley 7/1996, de 15 de enero, de Ordenación del Comercio Minorista, se estará en primer lugar a lo dispuesto por el artículo 17 de dicha Ley, aplicándose de forma supletoria esta Ley.»
    [L:1996:7 art. 17] «Los aplazamientos de pago de productos de alimentación frescos y de los perecederos no excederán en ningún caso de treinta días. Los aplazamientos de pago para los demás productos de alimentación y gran consumo no excederán del plazo de sesenta días, salvo pacto expreso en el que se prevean
    compensaciones económicas equivalentes al mayor aplazamiento y de las que el proveedor sea beneficiario, sin que en ningún caso pueda exceder el plazo de noventa días.»
    [L:2010:15 art. da-1] «Los aplazamientos de pago de productos de alimentación frescos y perecederos no excederán en ningún caso de 30 días a partir de la fecha de la entrega de las mercancías.» «Con relación a los productos de alimentación que no sean frescos o perecederos los aplazamientos de pago no excederán en ningún
    caso de 60 días a partir de la fecha de la entrega de las mercancías.»
    Art. 17 speaks of goods (*mercancías*) alone, so that services bought by a trader stay under the sixty days. For the trader who buys goods of another kind art. 17 presupposes terms beyond sixty and even a hundred and twenty days. Road haulage: thirty days, and a longer agreed term can be void (`haulageClauseVoid`), so no number of its own; the sixty days of the general rule remain. -/
def ceiling (b : Buyer) (g : Goods) (compensated : Bool) : Option Ceiling :=
  match b, g with
  | .administration, _ => none
  | _, .freshOrPerishableFood => some (.days 30)
  | .trader, .otherFood | .trader, .massConsumption => some (.days (if compensated then 90 else 60))
  | .trader, .ordinary => some .noNumber
  | .trader, .roadHaulage | .trader, .service => some (.days 60)
  | .otherBusiness, _ => some (.days 60)

/-- The ceiling on food by the special regime of 2010 alone, which excepts nobody. -/
def foodCeiling2010 (fresh : Bool) : Nat := if fresh then 30 else 60

/-- FINDING: two acts in force give different ceilings for the same tin of tomatoes. The retail act lets a retailer pay a supplier of food that is not fresh after ninety days against a compensation; the act of 2010 says for the same goods that sixty days may be exceeded in no case. This module follows the retail act, which the Late
    Payment Act puts first; the food chain act does so too ([L:2013:12 art. 9] «sin perjuicio del régimen específico de aplicación al comercio minorista regulado en el artículo 17 de la Ley 7/1996»; [L:2013:12 art. 14-bis] «sin perjuicio del régimen específico para las operaciones entre mayorista y minorista establecido por el artículo 17 de la Ley 7/1996»). -/
theorem two_ceilings_for_tinned_food :
    ceiling .trader .otherFood true = some (.days 90) ∧ foodCeiling2010 false = 60 := by decide

/-- FINDING: the sixty days bind everybody except the traders who buy the most. For goods that are neither food nor of mass consumption art. 17 of the retail act only asks for a bill of exchange beyond sixty days and lets the supplier ask for a guarantee beyond a hundred and twenty; a factory that buys the same goods is held to
    sixty. It rests on reading the reference of the Late Payment Act, [L:2004:3 art. da-1] «se estará en primer lugar a lo dispuesto por el artículo 17 de dicha Ley», as covering the ceiling as well. -/
theorem retailers_have_no_ceiling (c : Bool) :
    ceiling .trader .ordinary c = some .noNumber ∧ ceiling .otherBusiness .ordinary c = some (.days 60) := ⟨rfl, rfl⟩

/-- The freedom of the retailer ends with goods: his cleaning firm must be paid within sixty days. -/
theorem retailer_and_services (c : Bool) : ceiling .trader .service c = some (.days 60) := rfl

/-- Documents that a long term needs in retail supply of goods without a ceiling.
    [L:1996:7 art. 17] «cuando los comerciantes acuerden con sus proveedores aplazamientos de pago que excedan de los sesenta días desde la fecha de entrega y recepción de las mercancías, el pago deberá quedar instrumentado en documento que lleve aparejada acción cambiaria, con mención expresa de la fecha de pago indicada en la
    factura. En el caso de aplazamientos superiores a noventa días, este documento será endosable a la orden.» «Para la concesión de aplazamientos de pago superiores a ciento veinte días, el vendedor podrá exigir que queden garantizados mediante aval bancario o seguro de crédito o caución.» -/
structure TraderDocuments where
  bill : Bool
  endorsable : Bool
  guaranteeOnRequest : Bool
  deriving DecidableEq, Repr

def traderDocuments (days : Nat) : TraderDocuments := ⟨60 < days, 90 < days, 120 < days⟩

theorem documents_grow_with_the_term : traderDocuments 60 = ⟨false, false, false⟩ ∧ traderDocuments 61 = ⟨true, false, false⟩ ∧ traderDocuments 121 = ⟨true, true, true⟩ := by decide

def Ceiling.permits (c : Ceiling) (days : Nat) : Bool :=
  match c with
  | .days n => decide (days ≤ n)
  | .noNumber => true

/-! ## The day of payment under the general rule -/

/-- From when the days run and how they were agreed. -/
structure Bargain where
  /-- Goods received or services rendered. -/
  received : Date
  /-- The law or the contract provides for acceptance or verification: the days agreed for it and the day on which it took place. -/
  verification : Option (Nat × Date)
  /-- Days for payment in the contract. -/
  agreedDays : Option Nat
  deriving DecidableEq, Repr

/-- Whether the verification was agreed for no more than thirty days and took place within the days agreed. [L:2004:3 art. 4] «su duración no podrá exceder de treinta días naturales a contar desde la fecha de recepción de los bienes o de la prestación de los servicios» -/
def verificationAllowed (b : Bargain) : Bool :=
  match b.verification with
  | none => true
  | some (n, d) => decide (n ≤ 30) && decide (b.received ≤ d) && decide (d ≤ b.received.addDays n)

def Bargain.start (b : Bargain) : Date :=
  match b.verification with
  | none => b.received
  | some (_, d) => d

/-- Last day for payment between businesses for goods without a special rule; `none` if the agreed days are more than sixty, since the text does not say which term takes the place of a void one, and `none` if the verification was agreed for too long or came too late, since the text does not say from which day the count then starts.
    [L:2004:3 art. 4] «El plazo de pago que debe cumplir el deudor, si no hubiera fijado fecha o plazo de pago en el contrato, será de treinta días naturales después de la fecha de recepción de las mercancías o prestación de los servicios, incluso cuando hubiera recibido la factura o solicitud de pago equivalente con anterioridad.» «En
    este caso, el plazo de pago será de treinta días después de la fecha en que tiene lugar la aceptación o verificación de los bienes o servicios, incluso aunque la factura o solicitud de pago se hubiera recibido con anterioridad a la aceptación o verificación.»
    [L:2004:3 art. 2] «Plazo de pago, se referirá a todos los días naturales del año, y serán nulos y se tendrán por no puestos los pactos que excluyan del cómputo los periodos considerados vacacionales.»
    With a term in the contract the days can start with the electronic invoice: `startByInvoice`. -/
def lastDay (b : Bargain) : Option Date :=
  if verificationAllowed b then
    match b.agreedDays with
    | none => some (civilExpiry b.start (.days 30))
    | some n => if n ≤ 60 then some (civilExpiry b.start (.days n)) else none
  else none

/-- A buyer who takes fifty days to check the goods does not gain a later day of payment by it. -/
theorem slow_verification : lastDay ⟨⟨2026, 3, 1⟩, some (30, ⟨2026, 4, 20⟩), none⟩ = none ∧ lastDay ⟨⟨2026, 3, 1⟩, some (50, ⟨2026, 4, 20⟩), none⟩ = none := by decide

/-- An agreed term may shorten or lengthen the thirty days; sixty-one are too many. -/
theorem sixty_days_threshold (r : Date) :
    (lastDay ⟨r, none, some 60⟩).isSome = true ∧ lastDay ⟨r, none, some 61⟩ = none ∧ lastDay ⟨r, none, none⟩ = lastDay ⟨r, none, some 30⟩ := ⟨rfl, rfl, rfl⟩

/-- No valid bargain keeps the supplier waiting longer than sixty days from the start of the count. -/
theorem never_beyond_sixty (b : Bargain) (d : Date) (hb : Modern b.start) (h : lastDay b = some d) : d ≤ b.start.addDays 60 := by
  unfold lastDay at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      exact addDays_le_addDays _ _ _ hb (by decide) (by decide)
    · next n _ =>
        split at h
        · next hn =>
            simp only [Option.some.injEq] at h; subst h
            exact addDays_le_addDays _ _ _ hb (by omega) (by omega)
        · simp at h
  · simp at h

/-- FINDING: the sixty days are ninety for who agrees on a verification. The days for payment then run from the acceptance, for which up to thirty more may be agreed, so that goods delivered on 1 March may lawfully be paid on 30 May. It rests on
    counting the agreed sixty days, like the thirty of the law, from the acceptance. -/
theorem ninety_days_with_verification :
    verificationAllowed ⟨⟨2026, 3, 1⟩, some (30, ⟨2026, 3, 31⟩), some 60⟩ = true ∧
    lastDay ⟨⟨2026, 3, 1⟩, some (30, ⟨2026, 3, 31⟩), some 60⟩ = some ⟨2026, 5, 30⟩ ∧
    (⟨2026, 3, 1⟩ : Date).daysBetween ⟨2026, 5, 30⟩ = 90 := by decide

/-- Where an agreed term starts to run with the electronic invoice. [L:2004:3 art. 4] «Cuando en el contrato se hubiera fijado un plazo de pago, la recepción de la factura por medios electrónicos producirá los efectos de inicio del cómputo de plazo de pago, siempre que se encuentre garantizada la identidad y autenticidad del firmante, la
    integridad de la factura, y la recepción por el interesado.» -/
def startByInvoice (termAgreed electronicAndSecure : Bool) (invoiceReceived received : Date) : Date :=
  if termAgreed && electronicAndSecure then invoiceReceived else received

/-- Last day for the supplier to send the invoice; the day of payment does not depend on it when no term was agreed. [L:2004:3 art. 4] «antes de que se cumplan quince días naturales a contar desde la fecha de recepción efectiva de las mercancías o de la prestación de los servicios» -/
def invoiceSentInTime (received sent : Date) : Bool := decide (sent < received.addDays 15)

/-- Several deliveries in one invoice: the days run from the middle of the period.
    [L:2004:3 art. 4] «Podrán agruparse facturas a lo largo de un período determinado no superior a quince días» «siempre que se tome como fecha de inicio del cómputo del plazo la fecha correspondiente a la mitad del período» «y el plazo de pago no supere los sesenta días naturales desde esa fecha» -/
def summaryInvoiceDue (periodStart : Date) (periodDays days : Nat) : Option Date :=
  if periodDays ≤ 15 && days ≤ 60 then some (periodStart.addDays (periodDays / 2 + days)) else none

/-- Deliveries of a whole month cannot be put into one such invoice. -/
theorem monthly_invoice_not_allowed (s : Date) (d : Nat) : summaryInvoiceDue s 30 d = none := by simp [summaryInvoiceDue]

/-! ### Retail suppliers and hauliers -/

/-- Day by which a trader must pay when no term was agreed: before thirty days from the delivery are over. [L:1996:7 art. 17] «A falta de plazo expreso, se entenderá que los comerciantes deben efectuar el pago del precio de las mercancías que compren antes de treinta días a partir de la fecha de su entrega.» -/
def traderPaysInTime (delivered paid : Date) : Bool := decide (paid < delivered.addDays 30)

/-- One day apart: what the retailer must do before the thirtieth day another business may still do on it. -/
theorem retailer_has_one_day_less :
    traderPaysInTime ⟨2026, 3, 1⟩ ⟨2026, 3, 31⟩ = false ∧ traderPaysInTime ⟨2026, 3, 1⟩ ⟨2026, 3, 30⟩ = true ∧ lastDay ⟨⟨2026, 3, 1⟩, none, none⟩ = some ⟨2026, 3, 31⟩ := by decide

/-- An agreed default rate in retail supply must reach this: one and a half times the legal rate. [L:1996:7 art. 17] «un tipo distinto, que en ningún caso será inferior al señalado para el interés legal incrementado en un 50 por ciento» Reading adopted: the legal
    rate is that of money (`Interest.legalRate`), not the higher one for late payment. The test is on doubled numbers, so nothing is rounded. -/
def traderRateAllowed (agreed legal : BasisPoints) : Bool := decide (3 * legal ≤ 2 * agreed)

/-- With the legal rate at 3.25 % the least is 4.875 %. -/
theorem trader_rate_example : traderRateAllowed 487 325 = false ∧ traderRateAllowed 488 325 = true := by decide

/-- Agreement for longer than thirty days on the price of a road haulage.
    [L:2009:15 art. 41] «el obligado al pago del transporte incurrirá en mora en el plazo de treinta días, en los términos previstos en la Ley 3/2004» «El pacto en contrario se considerará nulo en todos aquellos casos en que tenga un contenido abusivo en perjuicio del porteador, conforme a las reglas que, a tal efecto, señala el artículo 9 de la
    Ley 3/2004. Asimismo, carecerá de efecto el pacto en contrario cuando se contenga en unas condiciones generales respecto de las que la parte que no las ha propuesto sólo puede mostrar su aceptación o rechazo global.» «sin perjuicio de lo dispuesto en los dos artículos anteriores» -/
def haulageClauseVoid (unfair : Finding) (takeItOrLeaveIt : Bool) : Option Bool := if takeItOrLeaveIt then some true else unfair.decide true false

/-! ### Contracts of the public sector -/

/-- Whether a term agreed for a payment by an administration under an administrative contract stands: thirty natural days from the approval of the works certificate or of the conformity, which is due itself within thirty days of the delivery. The last days are in `ProcurementPerformance.payBy` and `ProcurementPerformance.noInterestUntil`; the regions may only shorten the term.
    [L:2017:9 art. 198] «La Administración tendrá la obligación de abonar el precio dentro de los treinta días siguientes a la fecha de aprobación de las certificaciones de obra o de los documentos que acrediten la conformidad con lo dispuesto en el contrato de los bienes entregados o servicios prestados» «Las Comunidades Autónomas podrán reducir los plazos»
    Reading adopted: this is a duty, so that the clauses cannot lengthen the term, although art. 4 of the Late Payment Act lets businesses go up to sixty days. -/
def administrationTermAllowed (days : Nat) : Bool := decide (days ≤ 30)

/-- Clause between the main contractor of a public contract and his subcontractor or supplier. The days are counted from the acceptance or verification, for which there are at most thirty days and in which silence accepts (`ProcurementPerformance.subcontractorAcceptedBy`).
    [L:2017:9 art. 216] «Los plazos fijados no podrán ser más desfavorables que los previstos en la Ley 3/2004» «La aceptación deberá efectuarse en un plazo máximo de treinta días desde la entrega de los bienes o la prestación del servicio.»
    «Los subcontratistas no podrán renunciar válidamente, antes o después de su adquisición, a los derechos que tengan reconocidos por este artículo, sin que sea de aplicación a este respecto el artículo 1110 del Código Civil.» -/
inductive SubcontractClause where
  | term (daysFromAcceptance : Nat)
  | acceptance (daysFromDelivery : Nat)
  /-- Waiver of the rights of art. 216, before or after they arose. -/
  | waiver
  deriving DecidableEq, Repr

def SubcontractClause.stands : SubcontractClause → Bool
  | .term n => decide (n ≤ 60)
  | .acceptance n => decide (n ≤ 30)
  | .waiver => false

/-- The administration has thirty days, its contractor up to sixty towards those who work for him. -/
theorem administration_pays_sooner :
    administrationTermAllowed 60 = false ∧ (SubcontractClause.term 60).stands = true ∧ (SubcontractClause.term 61).stands = false := by decide

/-! ## Default and its price -/

structure Delay where
  creditorPerformed : Bool
  /-- Whole sum received on this day; `none`: not yet. -/
  paid : Option Date
  /-- The debtor proves that he is not responsible for the delay. -/
  notResponsible : Bool
  deriving DecidableEq, Repr

/-- First day of default interest, `none` if there is none. No notice is needed.
    [L:2004:3 art. 5] «incurrirá en mora y deberá pagar el interés pactado en el contrato o el fijado por esta Ley automáticamente por el mero incumplimiento del pago en el plazo pactado o legalmente establecido, sin necesidad de aviso de vencimiento ni intimación alguna por parte del acreedor»
    [L:2004:3 art. 6] «a) Que haya cumplido sus obligaciones contractuales y legales. b) Que no haya recibido a tiempo la cantidad debida a menos que el deudor pueda probar que no es responsable del retraso.» «cuando alguno de los plazos no se abone en la fecha acordada, los intereses y la compensación previstas en esta ley se calcularán únicamente
    sobre la base de las cantidades vencidas» -/
def interestFrom (due : Date) (x : Delay) : Option Date :=
  if !x.creditorPerformed || x.notResponsible then none
  else match x.paid with
    | some p => if p ≤ due then none else some (due.addDays 1)
    | none => some (due.addDays 1)

theorem supplier_in_breach_gets_nothing (due : Date) (p : Option Date) (n : Bool) : interestFrom due ⟨false, p, n⟩ = none := by simp [interestFrom]

/-- Rate of default interest without agreement, for the half-year; `ecb`: the rate of the European Central Bank in its latest main refinancing operation before the first day of the half-year. It is not in the text and must be given.
    [L:2004:3 art. 7] «El interés de demora que deberá pagar el deudor será el que resulte del contrato y, en defecto de pacto, el tipo legal que se establece en el apartado siguiente.» «la suma del tipo de interés aplicado por el Banco Central Europeo a su más reciente operación principal de financiación efectuada antes del primer día del
    semestre natural de que se trate más ocho puntos porcentuales» «se aplicará durante los seis meses siguientes a su fijación» -/
def legalDefaultRate (ecb : BasisPoints) : BasisPoints := ecb + 800

/-- First day of the half-year whose rate applies on a day. -/
def halfYearStart (on : Date) : Date := ⟨on.year, if on.month ≤ 6 then 1 else 7, 1⟩

/-- Fixed sum and costs of collection.
    [L:2004:3 art. 8] «el acreedor tendrá derecho a cobrar del deudor una cantidad fija de 40 euros, que se añadirá en todo caso y sin necesidad de petición expresa a la deuda principal. Además, el acreedor tendrá derecho a reclamar al deudor una indemnización por todos los costes de cobro debidamente acreditados que haya sufrido a causa de la mora
    de éste y que superen la cantidad indicada en el párrafo anterior.» «El deudor no estará obligado a pagar la indemnización establecida en el apartado anterior cuando no sea responsable del retraso en el pago.»
    Reading adopted: of the proved costs the part above 40 euros comes on top, so that the whole is the greater of the two sums. -/
def collectionCosts (inDefault notResponsible : Bool) (proved : NatCents) : NatCents :=
  if inDefault && !notResponsible then euros 40 + (proved - euros 40) else 0

theorem costs_are_the_greater (p : Nat) : collectionCosts true false p = max (euros 40) p := by
  show (euros 40 + (p - euros 40) : Nat) = max (euros 40) p
  generalize euros 40 = q
  dsimp only [NatCents] at *; omega

theorem forty_euros_example : collectionCosts true false 0 = euros 40 ∧ collectionCosts true false (euros 350) = euros 350 ∧ collectionCosts true true (euros 350) = 0 := by decide

/-! ## Void clauses -/

/-- A clause on payment. -/
inductive Clause where
  | term (days : Nat)
  | excludesInterest | excludesCollectionCosts
  /-- Asks for a notice or a demand before interest runs. -/
  | asksForNotice
  /-- Leaves holidays out of the count. -/
  | leavesOutHolidays
  | rate (bps : BasisPoints)
  deriving DecidableEq, Repr

inductive Verdict where
  | void
  /-- Unfair by presumption; the debtor can prove that in the circumstances it is not. -/
  | presumedUnfair
  /-- Valid unless a court finds it manifestly unfair to the creditor. -/
  | openToReview
  deriving DecidableEq, Repr

/-- Fate of a clause between businesses, for goods without a special rule. `legal`: the legal default rate of art. 7.
    [L:2004:3 art. 9] «Será nula una cláusula contractual o una práctica relacionada con la fecha o el plazo de pago, el tipo de interés de demora o la compensación por costes de cobro cuando resulte manifiestamente abusiva en perjuicio del acreedor teniendo en cuenta todas las circunstancias del caso» «En todo caso, son nulas las cláusulas pactadas
    entre las partes o las prácticas que resulten contrarias a los requisitos para exigir los intereses de demora del artículo 6, o aquellas que excluyan el cobro de dicho interés de demora o el de la indemnización por costes de cobro prevista en el artículo 8.» «entendiendo que será abusivo cuando el interés pactado sea un 70 por ciento inferior al
    interés legal de demora, salvo que atendiendo a las circunstancias previstas en este artículo, pueda probarse que el interés aplicado no resulta abusivo»
    [CC art. 6] «Los actos contrarios a las normas imperativas y a las prohibitivas son nulos de pleno derecho, salvo que en ellas se establezca un efecto distinto para el caso de contravención» for a term beyond sixty days. Reading adopted: a rate is caught when it is 70 per cent lower or more. -/
def verdict (c : Clause) (legal : BasisPoints) : Verdict :=
  match c with
  | .term n => if n ≤ 60 then .openToReview else .void
  | .excludesInterest | .excludesCollectionCosts | .asksForNotice | .leavesOutHolidays => .void
  | .rate r => if r * 100 ≤ legal * 30 then .presumedUnfair else .openToReview

/-- [L:2004:3 art. 9] «Esta posible modificación del interés de demora, de acuerdo con lo previsto en esta Ley, no será de aplicación a las operaciones comerciales realizadas con la Administración.» -/
def rateMayBeAgreed (withAdministration : Bool) : Bool := !withAdministration

/-- A rate that is low enough is suspect, and every lower one too. -/
theorem lower_rate_is_worse (r s legal : Nat) (h : r ≤ s) (g : verdict (.rate s) legal = .presumedUnfair) : verdict (.rate r) legal = .presumedUnfair := by
  simp only [verdict] at *
  split at g
  · next k => rw [ite_eq_left (Nat.le_trans (Nat.mul_le_mul_right 100 h) k)]
  · simp at g

/-- A rate of nought is an exclusion in other words: it is always presumed unfair. -/
theorem zero_rate (legal : BasisPoints) : verdict (.rate 0) legal = .presumedUnfair := by simp [verdict]

/-- With a rate of the central bank of 2 % the legal default rate is 10 %: an agreed 3 % is presumed unfair, 3.01 % is open to review; ninety days are void. -/
theorem clause_examples :
    legalDefaultRate 200 = 1000 ∧ verdict (.rate 300) 1000 = .presumedUnfair ∧ verdict (.rate 301) 1000 = .openToReview ∧
    verdict (.term 90) 1000 = .void ∧ verdict (.term 60) 1000 = .openToReview := by decide

/-- What the court does with a void clause. [L:2004:3 art. 9] «El juez que declare la invalidez de dichas cláusulas abusivas integrará el contrato con arreglo a lo dispuesto en el artículo 1.258 del Código Civil y dispondrá de facultades moderadoras respecto de los derechos y obligaciones de las partes y de las consecuencias de su ineficacia.» So the
    contract stands and the rate of art. 7 fills the place of a void rate. -/
def rateDue (agreed : Option BasisPoints) (heldVoid : Bool) (legal : BasisPoints) : BasisPoints :=
  match agreed with
  | some r => if heldVoid then legal else r
  | none => legal

/-- Who can sue for all against unfair standard terms on payment, and against businesses that habitually pay late.
    [L:2004:3 art. 9] «Serán igualmente nulas las cláusulas abusivas contenidas en las condiciones generales de la contratación según lo dispuesto en el apartado 1.» «a) Las asociaciones, federaciones de asociaciones y corporaciones de empresarios, de profesionales, de trabajadores autónomos y de agricultores» «b) Las Cámaras Oficiales de Comercio, Industria y
    Navegación. c) Los colegios profesionales legalmente constituidos.» «frente a empresas incumplidoras con carácter habitual de los períodos de pago previstos en esta Ley, en los contratos que no están incluidos en el ámbito de la Ley 7/1998» -/
inductive CollectivePlaintiff where
  | businessAssociation (statutesEntrustDefence : Bool)
  | chamberOfCommerce | professionalCollege | singleCreditor
  deriving DecidableEq, Repr

def mayBringCollective : CollectivePlaintiff → Bool
  | .businessAssociation ok => ok
  | .chamberOfCommerce | .professionalCollege => true
  | .singleCreditor => false

/-- Contracts covered in time. [L:2004:3 art. dt-unica] «celebrados con posterioridad al 8 de agosto de 2002, en cuanto a sus efectos futuros» «No obstante, en cuanto a la nulidad de las cláusulas pactadas por las causas establecidas en su artículo 9, la presente Ley será aplicable a los contratos celebrados con posterioridad a su entrada en
    vigor.» First: the Act; second: its art. 9, from the day after 31 December 2004. -/
def coveredInTime (concluded : Date) : Bool × Bool := (decide (⟨2002, 8, 8⟩ < concluded), decide (⟨2004, 12, 31⟩ < concluded))

/-! ## Retention of title -/

/-- A sale between businesses with a clause on the title. -/
structure TitleClause where
  /-- Expressly agreed between buyer and seller. -/
  expressly : Bool
  agreedOn : Date
  delivered : Date
  price : NatCents
  paid : NatCents
  deriving DecidableEq, Repr

/-- Whether the title stayed with the seller. [L:2004:3 art. 10] «En las relaciones internas entre vendedor y comprador, aquél conservará la propiedad de los bienes vendidos hasta el pago total del precio, siempre que se haya convenido expresamente una cláusula de reserva de dominio entre comprador y vendedor antes de la entrega de los bienes.»
    Between the two only: what holds against others the article does not say. For sales by instalments see `InstalmentSale.reservedTitleAgainstOthers` (register), for insolvency `Business/CreditorsRanking`. Reading adopted: a clause of the day of delivery is a matter of the hour, so `none`. -/
def TitleClause.sellerOwns (c : TitleClause) : Option Bool :=
  if !c.expressly || decide (c.price ≤ c.paid) then some false
  else if c.agreedOn < c.delivered then some true else if c.delivered < c.agreedOn then some false else none

/-- The last cent keeps the title; a clause that appears first on an invoice after the delivery keeps nothing. -/
theorem title_examples :
    (⟨true, ⟨2026, 3, 2⟩, ⟨2026, 3, 9⟩, euros 5000, euros 5000 - 1⟩ : TitleClause).sellerOwns = some true ∧
    (⟨true, ⟨2026, 3, 2⟩, ⟨2026, 3, 9⟩, euros 5000, euros 5000⟩ : TitleClause).sellerOwns = some false ∧
    (⟨true, ⟨2026, 3, 12⟩, ⟨2026, 3, 9⟩, euros 5000, 0⟩ : TitleClause).sellerOwns = some false := by decide

/-- Whether the seller can put a financier in his place. [L:2004:3 art. 10] «Sin perjuicio de la aplicación del artículo 1.112 del Código Civil, el vendedor podrá subrogar en su derecho a la persona que, mediante la realización de anticipos, financiación o asunción de la obligación, realiza la contraprestación por cuenta del deudor o permite a este último adquirir derecho sobre el objeto de la reserva de dominio o utilizarlo cuando dicha contraprestación se destina, efectivamente, a ese fin.» -/
def financierTakesTitle (paysForDebtorOrLetsHimAcquire moneyUsedForIt sellerSubrogates : Bool) : Bool := paysForDebtorOrLetsHimAcquire && moneyUsedForIt && sellerSubrogates

/-- Who may hold back the papers of title. [L:2004:3 art. 10] «Entre las medidas de conservación de su derecho, el vendedor o el tercero que haya financiado la operación podrá retener la documentación acreditativa de la titularidad de los bienes sobre los que se haya pactado la reserva de dominio.» -/
def mayHoldPapers (clauseAgreed sellerOrFinancier : Bool) : Bool := clauseAgreed && sellerOrFinancier

end SpanishLaw.Civil.LatePayment
