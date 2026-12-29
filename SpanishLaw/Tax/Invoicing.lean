import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Invoices, invoicing software, electronic invoices

When an invoice is due, by which day, in which form; the software that must not allow alterations; the duty of electronic invoices between businesses, with
its dates, as the texts stand at the end of 2026.

COVERS RD:2012:1619 2-4, 6, 7, 9, 11, 13, 15, 18
COVERS L:2007:56 2-bis
COVERS RD:2023:1007 3, 13, 15, 16, df-4
COVERS RD:2026:238 3, 4, 6, 10, 12, dt-2, dt-3, df-4
COVERS L:2022:18 df-8
COVERS L:2003:58 29, 201-bis
COVERS L:2013:25 4
LEFT OUT L:2003:58 29: other formal duties
LEFT OUT L:2003:58 201: false or missing invoices, see `TaxPenalties`
LEFT OUT RD:2012:1619 2-4: which operations abroad need an invoice, authorisations of single sectors
LEFT OUT RD:2012:1619 6: new vehicles, separate series, operations taxed abroad
LEFT OUT RD:2012:1619 7: other contents allowed or asked for by the tax agency
LEFT OUT RD:2012:1619 13: goods sent to another state
LEFT OUT RD:2012:1619 15: discounts by volume, how the difference is written, other ways that the tax agency allows
LEFT OUT L:1992:37 89: rectification of the tax itself, see `VATDeduction`
LEFT OUT L:2007:56 2-bis: duties of platforms, extension to other firms
LEFT OUT RD:2012:1619 11: goods sent to another state
LEFT OUT RD:2023:1007 1, 4, 5: foral territories, operations and sectors exempted
LEFT OUT RD:2023:1007 3: entities partly exempt
LEFT OUT RD:2023:1007 7-12, 14, 17: technical requirements, inspection
LEFT OUT RD:2026:238 4, 6, da-2: exclusions by ministerial order, energy and air transport clearing, duties of platforms
LEFT OUT RD:2026:238 10, 12: partial states, documents of debit and credit
LEFT OUT RD:2026:238 df-4: entry into force itself, 20 April 2026; duties of platforms
LEFT OUT L:2022:18 df-8: other parts of the act
LEFT OUT RDLEG:2007:1 63: receipt and form of contracts with consumers
LEFT OUT RD:2023:1007 df-4: entry into force itself, 7 December 2023
LEFT OUT BOE-A-2024-22138 df-unica: refers to the dates of the decree
LEFT OUT L:2013:25 4: bodies other than companies, exceptions by regulation
-/

namespace SpanishLaw.Tax.Invoicing

open SpanishLaw.Core

/-! ## The invoice -/

inductive Customer where
  | business
  /-- Public body, or legal person that is not a business. -/
  | legalPerson
  | consumer
  deriving DecidableEq, Repr

inductive Exemption where
  | none
  /-- Art. 3.1: operations exempt from VAT under art. 20, but not those that the quotation at `invoiceDue` excepts; retailers under *recargo de equivalencia*, but for sales of buildings
      that are taxed; the simplified regime, but for sales of fixed assets and for activities taxed by their income. -/
  | listed
  /-- Art. 3.2: insurance and financial services. `taxedInUnion`: held to be supplied in Spain or in another state of the Union, and taxed there.
      `exemptInSpain`: held to be supplied in Spain (Canaries, Ceuta and Melilla included), and exempt. `byInsurerBankOrFund`: insurer, manager of investment funds or pension
      funds, securitisation fund or its manager, bank. -/
  | financial (taxedInUnion exemptInSpain byInsurerBankOrFund : Bool)
  /-- Art. 3.3: farming, stock and fishing regime, land and buildings apart; the customer then writes a receipt. -/
  | farming
  deriving DecidableEq, Repr

/-- Whether an invoice is due.
    [RD:2012:1619 art. 2] «los empresarios o profesionales están obligados a expedir factura y copia de esta por las entregas de bienes y prestaciones de servicios que realicen en el
    desarrollo de su actividad» «Aquellas en las que el destinatario sea un empresario o profesional que actúe como tal, con independencia del régimen de tributación al que se
    encuentre acogido el empresario o profesional que realice la operación, así como cualesquiera otras en las que el destinatario así lo exija para el ejercicio de cualquier
    derecho de naturaleza tributaria.» [RD:2012:1619 art. 3] «No existirá obligación de expedir factura, salvo en los supuestos contenidos en el apartado 2 del artículo 2 de este
    Reglamento» «No obstante, la expedición de factura será obligatoria en las operaciones exentas de este Impuesto de acuerdo con el artículo 20.Uno.2.º, 3.º, 4.º, 5.º, 15.º, 20.º,
    22.º, 24.º, 25.º y 28.º de la Ley del Impuesto.» «No existirá obligación de expedir factura cuando se trate de las prestaciones de servicios definidas en el artículo 20.uno.16.º y 18.º, apartados a) a n), de la Ley del
    Impuesto, salvo que: a) Conforme a las reglas de localización aplicables a las mismas, se entiendan realizadas en el territorio de aplicación del Impuesto o en otro Estado
    miembro de la Unión Europea y estén sujetas y no exentas al mismo. b) Conforme a las reglas de localización aplicables a las mismas, se entiendan realizadas en el territorio de
    aplicación del Impuesto, Canarias, Ceuta o Melilla, estén sujetas y exentas al mismo y sean realizadas por empresarios o profesionales, distintos de entidades aseguradoras,
    sociedades gestoras de instituciones de inversión colectiva, entidades gestoras de fondos de pensiones, fondos de titulización y sus sociedades gestoras, entidades de crédito»
    «Tampoco estarán obligados a expedir factura los empresarios o profesionales por las operaciones realizadas en el desarrollo de las actividades que se encuentren
    acogidas al régimen especial de la agricultura, ganadería y pesca» Only the first of the three gives way to the customer; for the others that is a reading of the
    wording, since art. 2.2 says «en todo caso» of its own cases: [RD:2012:1619 art. 2] «Deberá expedirse factura y copia de esta en todo caso en las siguientes operaciones»
    Payments in advance need an invoice of their own: «También deberá expedirse factura y copia de esta por los pagos recibidos con anterioridad a la realización de las entregas de bienes
    o prestaciones de servicios por las que deba asimismo cumplirse esta obligación» -/
def invoiceDue (c : Customer) (e : Exemption) (askedForTaxPurposes : Bool) : Bool :=
  match e with
  | .none => true
  | .listed => askedForTaxPurposes || decide (c ≠ .consumer)
  | .financial taxedInUnion exemptInSpain byInsurerBankOrFund => taxedInUnion || (exemptInSpain && !byInsurerBankOrFund)
  | .farming => false

/-- A shop on the list must invoice a business, and a consumer who needs it for taxes; an insurer need not. A broker of insurance must, and a bank for a service with VAT. -/
theorem list_gives_way : invoiceDue .business .listed false = true ∧ invoiceDue .consumer .listed true = true ∧
    invoiceDue .consumer .listed false = false ∧ invoiceDue .business (.financial false true true) true = false ∧
    invoiceDue .business (.financial false true false) false = true ∧ invoiceDue .consumer (.financial true false true) false = true := by decide

/-- Whether a simplified invoice is enough. `listed`: activity such as retail to final consumers, taxis, restaurants, hairdressers, parking. `foreignElement`: one of the operations
    with other countries for which it never is, such as goods sent to a business in another state of the Union. It must have the contents of `simplifiedContent`.
    [RD:2012:1619 art. 4] «Cuando su importe no exceda de 400 euros, Impuesto sobre el Valor Añadido incluido» «cuando deba expedirse una factura rectificativa» «cuando su importe no exceda
    de 3.000 euros, Impuesto sobre el Valor Añadido incluido» «No podrá expedirse factura simplificada por las siguientes operaciones» -/
def simplifiedEnough (withVat : NatCents) (listed correcting foreignElement : Bool) : Bool :=
  !foreignElement && (correcting || decide (withVat ≤ if listed then euros 3000 else euros 400))

theorem four_hundred_with_vat : simplifiedEnough (euros 400) false false false = true ∧ simplifiedEnough (euros 350 * 121 / 100) false false false = false := by decide

/-- Last day to issue the invoice, and to send it.
    [RD:2012:1619 art. 11] «Las facturas deberán ser expedidas en el momento de realizarse la operación. No obstante, cuando el destinatario de la operación sea un empresario o profesional que
    actúe como tal, las facturas deberán expedirse antes del día 16 del mes siguiente a aquél en que se haya producido el devengo del Impuesto correspondiente a la citada
    operación.» [RD:2012:1619 art. 18] «deberá cumplirse en el mismo momento de su expedición o bien, cuando el destinatario sea un empresario o profesional que actúe como tal, antes del día
    16 del mes siguiente» Under the cash scheme (*criterio de caja*) `chargeable` is the day of the operation: [RD:2012:1619 art. 11] «en cuyo caso deberán expedirse antes del día 16 del mes siguiente a aquel en que se
    haya realizado la operación». One invoice can gather the operations of a calendar month for the same customer; for a consumer it is due on the last day of
    the month: [RD:2012:1619 art. 13] «Podrán incluirse en una sola factura distintas operaciones realizadas en distintas fechas para un mismo destinatario, siempre que las mismas se hayan
    efectuado dentro de un mismo mes natural. 2. Estas facturas deberán ser expedidas como máximo el último día del mes natural en el que se hayan efectuado las operaciones que se
    documenten en ellas.» -/
def issueBy (c : Customer) (operation chargeable : Date) : Date :=
  match c with
  | .business => { (Date.addMonths ⟨chargeable.year, chargeable.month, 1⟩ 1) with day := 15 }
  | .consumer | .legalPerson => operation

/-- For a public body the invoice is due at once, for a business within the next fifteen days of the month after. -/
theorem december_service :
    issueBy .business ⟨2026, 12, 3⟩ ⟨2026, 12, 3⟩ = ⟨2027, 1, 15⟩ ∧ issueBy .legalPerson ⟨2026, 12, 3⟩ ⟨2026, 12, 3⟩ = ⟨2026, 12, 3⟩ := by decide

/-! ### What must stand in it -/

inductive Item where
  /-- Number, and series if any, running without gaps. -/
  | number
  | issueDate
  | issuerName
  | issuerTaxNumber
  | issuerAddress
  | customerName
  | customerTaxNumber
  | customerAddress
  /-- Description with the taxable base, unit price without tax, and discounts. -/
  | descriptionAndBase
  /-- Kind of goods or services; enough in a simplified invoice. -/
  | kindOfGoods
  | taxRate
  /-- Amount of the tax, apart. -/
  | taxAmount
  /-- Total to be paid. -/
  | total
  | operationDate
  /-- Reference to the rule, or the words that the operation is exempt. -/
  | exemptionReference
  /-- Words prescribed for a special case: [RD:2012:1619 art. 6] «facturación por el destinatario», «inversión del sujeto pasivo», «régimen especial del criterio de caja», travel
      agencies, used goods. -/
  | prescribedWords
  /-- Which invoice is corrected (and, in a simplified one, what is changed). -/
  | correctedInvoice
  deriving DecidableEq, Repr

structure InvoiceCase where
  /-- The operation, or the payment in advance, was on another day than the invoice. -/
  otherDay : Bool
  exempt : Bool
  /-- The customer is the taxable person (*inversión del sujeto pasivo*). -/
  customerOwesVat : Bool
  /-- Issued by the customer, cash scheme, travel agency, used goods and art. -/
  otherPrescribedWords : Bool
  /-- Exempt supply of goods to another state of the Union. -/
  intraUnion : Bool
  /-- Operation held to be made in Spain, by an issuer established there. -/
  domestic : Bool
  corrects : Bool
  deriving DecidableEq, Repr

private def ask (b : Bool) (i : Item) : List Item := if b then [i] else []

/-- Contents of a full invoice; only one that has them all serves to deduct the VAT.
    [RD:2012:1619 art. 6] «Toda factura y sus copias contendrán los datos o requisitos que se citan a continuación» «a) Número y, en su caso, serie.» «b) La fecha de su expedición. c) Nombre y
    apellidos, razón o denominación social completa, tanto del obligado a expedir factura como del destinatario de las operaciones. d) Número de Identificación Fiscal»
    «será obligatoria la consignación del Número de Identificación Fiscal del destinatario en los siguientes casos: 1.º Que se trate de una entrega de bienes destinados a otro Estado
    miembro que se encuentre exenta conforme al artículo 25 de la Ley del Impuesto. 2.º Que se trate de una operación cuyo destinatario sea el sujeto pasivo del Impuesto
    correspondiente a aquélla. 3.º Que se trate de operaciones que se entiendan realizadas en el territorio de aplicación del Impuesto y el empresario o profesional obligado a la
    expedición de la factura haya de considerarse establecido en dicho territorio.» «e) Domicilio, tanto del obligado a expedir factura como del destinatario de las operaciones.»
    «f) Descripción de las operaciones, consignándose todos los datos necesarios para la determinación de la base imponible del Impuesto» «incluyendo el precio unitario sin
    Impuesto de dichas operaciones, así como cualquier descuento o rebaja que no esté incluido en dicho precio unitario. g) El tipo impositivo o tipos impositivos, en su
    caso, aplicados a las operaciones. h) La cuota tributaria que, en su caso, se repercuta, que deberá consignarse por separado. i) La fecha en que se hayan efectuado las
    operaciones que se documentan o en la que, en su caso, se haya recibido el pago anticipado, siempre que se trate de una fecha distinta a la de expedición de la factura.»
    «una referencia a las disposiciones correspondientes de la Directiva 2006/112/CE» «o indicación de que la operación está exenta» «tendrá la consideración de factura aquella que
    contenga todos los datos y reúna los requisitos a que se refiere este artículo» [RD:2012:1619 art. 15] «se haga constar los datos identificativos de la factura rectificada»
    Invoices made with the software of the last part of this module carry a QR code too: [RD:2012:1619 art. 6] «mediante un código “QR”». -/
def fullContent (x : InvoiceCase) : List Item :=
  let taxed := !x.exempt && !x.customerOwesVat
  [.number, .issueDate, .issuerName, .issuerTaxNumber, .issuerAddress, .customerName, .customerAddress, .descriptionAndBase]
  ++ ask (x.intraUnion || x.customerOwesVat || x.domestic) .customerTaxNumber
  ++ ask taxed .taxRate ++ ask taxed .taxAmount ++ ask x.otherDay .operationDate ++ ask x.exempt .exemptionReference
  ++ ask (x.customerOwesVat || x.otherPrescribedWords) .prescribedWords ++ ask x.corrects .correctedInvoice

/-- Contents of a simplified invoice. `customerAsks`: a business asks, or somebody else who needs it for a right in tax matters; then the invoice serves to deduct.
    [RD:2012:1619 art. 7] «b) La fecha de su expedición. c) La fecha en que se hayan efectuado las operaciones» «d) Número de Identificación Fiscal, así como el nombre y apellidos, razón o
    denominación social completa del obligado a su expedición. e) La identificación del tipo de bienes entregados o de servicios prestados. f) Tipo impositivo aplicado y,
    opcionalmente, también la expresión «IVA incluido».» «g) Contraprestación total. h) En caso de facturas rectificativas, la referencia expresa e inequívoca de la factura
    rectificada y de las especificaciones que se modifican.» «cuando el destinatario de la operación sea un empresario o profesional y así lo exija, el expedidor de la factura
    simplificada deberá hacer constar, además, los siguientes datos: a) Número de Identificación Fiscal atribuido por la Administración tributaria española o, en su caso, por la de
    otro Estado miembro de la Unión Europea, así como el domicilio del destinatario de las operaciones. b) La cuota tributaria que, en su caso, se repercuta, que deberá
    consignarse por separado.» «cuando el destinatario de la operación no sea un empresario o profesional y así lo exija para el ejercicio de cualquier derecho de naturaleza
    tributaria» -/
def simplifiedContent (x : InvoiceCase) (customerAsks : Bool) : List Item :=
  let taxed := !x.exempt && !x.customerOwesVat
  [.number, .issueDate, .issuerName, .issuerTaxNumber, .kindOfGoods, .total]
  ++ ask taxed .taxRate ++ ask x.otherDay .operationDate ++ ask x.exempt .exemptionReference
  ++ ask (x.customerOwesVat || x.otherPrescribedWords) .prescribedWords ++ ask x.corrects .correctedInvoice
  ++ ask customerAsks .customerTaxNumber ++ ask customerAsks .customerAddress ++ ask (customerAsks && taxed) .taxAmount

/-- What an invoice lacks. If it lacks anything a corrective invoice is due. -/
def missing (required present : List Item) : List Item := required.filter fun i => !present.contains i

private def ordinary : InvoiceCase := ⟨false, false, false, false, false, true, false⟩

/-- A till receipt with everything a simplified invoice needs still lacks what the buyer has to have to deduct the tax. -/
theorem till_receipt :
    missing (simplifiedContent ordinary false) [.number, .issueDate, .issuerName, .issuerTaxNumber, .kindOfGoods, .total, .taxRate] = [] ∧
    missing (simplifiedContent ordinary true) [.number, .issueDate, .issuerName, .issuerTaxNumber, .kindOfGoods, .total, .taxRate] =
      [.customerTaxNumber, .customerAddress, .taxAmount] := by decide

/-- In every case a full invoice names both parties, the day and the number. -/
theorem always_there (x : InvoiceCase) : Item.number ∈ fullContent x ∧ Item.issueDate ∈ fullContent x ∧ Item.issuerName ∈ fullContent x ∧ Item.customerName ∈ fullContent x := by
  simp [fullContent]

/-! ### Correcting it -/

inductive Flaw where
  /-- One of the required contents is missing or wrong. -/
  | content
  /-- The tax passed on was wrongly computed. -/
  | wrongTax
  /-- The base changed later: discount, operation undone, customer insolvent (art. 80 of the act). `returnedGoodsNetted`: goods or packaging returned and deducted in the invoice of a
      later supply to the same customer with the same rate. -/
  | baseChanged (returnedGoodsNetted : Bool)
  /-- A correct simplified invoice is exchanged for a full one. -/
  | exchangeForFull
  deriving DecidableEq, Repr

/-- Whether a corrective invoice (*factura rectificativa*, in a series of its own) has to be issued.
    [RD:2012:1619 art. 15] «Deberá expedirse una factura rectificativa en los casos en que la factura original no cumpla alguno de los requisitos que se establecen en los artículos 6 ó 7»
    «Igualmente, será obligatoria la expedición de una factura rectificativa en los casos en que las cuotas impositivas repercutidas se hubiesen determinado incorrectamente o se
    hubieran producido las circunstancias que, según lo dispuesto en el artículo 80 de la Ley del Impuesto, dan lugar a la modificación de la base imponible.» «no será necesaria la
    expedición de una factura rectificativa, sino que se podrá practicar la rectificación en la factura que se expida por dicho suministro» «No obstante, las facturas que se
    expidan en sustitución o canje de facturas simplificadas expedidas con anterioridad no tendrán la condición de rectificativas, siempre que las facturas simplificadas expedidas
    en su día cumpliesen los requisitos establecidos en el artículo 7.1.» -/
def Flaw.needsCorrective : Flaw → Bool
  | .content | .wrongTax => true
  | .baseChanged returnedGoodsNetted => !returnedGoodsNetted
  | .exchangeForFull => false

/-- Last day for it. `from'`: the day on which the tax fell due, or that of the circumstances that changed the base. It is due as soon as the issuer knows, not at the end.
    [RD:2012:1619 art. 15] «La expedición de la factura rectificativa deberá efectuarse tan pronto como el obligado a expedirla tenga constancia de las circunstancias que, conforme a los
    apartados anteriores, obligan a su expedición, siempre que no hubiesen transcurrido cuatro años a partir del momento en que se devengó el Impuesto o, en su caso, se produjeron las
    circunstancias a que se refiere el artículo 80 de la Ley del Impuesto.» -/
def correctiveUntil (from' : Date) : Date := civilExpiry from' (.years 4)

/-- Whether a correction can raise the tax of the customer. Towards a consumer an error of the seller stays with the seller.
    [L:1992:37 art. 89] «no procederá la rectificación de las cuotas impositivas repercutidas en los siguientes casos: 1.º Cuando la rectificación no esté motivada por las causas previstas en
    el artículo 80 de esta Ley, implique un aumento de las cuotas repercutidas y los destinatarios de las operaciones no actúen como empresarios o profesionales, salvo en supuestos de
    elevación legal de los tipos impositivos, en que la rectificación podrá efectuarse en el mes en que tenga lugar la entrada en vigor de los nuevos tipos impositivos y en el
    siguiente.» -/
def canRaiseTax (c : Customer) (causeOfArt80 rateRaisedThisOrLastMonth : Bool) : Bool :=
  decide (c = .business) || causeOfArt80 || rateRaisedThisOrLastMonth

/-- The wrong rate on an invoice to a consumer: a correction is due, but the missing VAT cannot be asked of him. -/
theorem wrong_rate_to_consumer :
    Flaw.wrongTax.needsCorrective = true ∧ canRaiseTax .consumer false false = false ∧ canRaiseTax .business false false = true ∧
    correctiveUntil ⟨2026, 3, 10⟩ = ⟨2030, 3, 10⟩ := by decide

/-! ## Electronic invoices between businesses -/

/-- Entry into force of the order on the public platform (*Orden* HAC/1028/2026), from which everything is counted.
    [BOE-A-2026-20587 art. df-unica] «Esta orden entrará en vigor el día siguiente al de su publicación en el «Boletín Oficial del Estado», dándose inicio al cómputo de los plazos previstos en la
    disposición final octava de la Ley 18/2022» -/
def orderInForce : Date := ⟨2026, 10, 6⟩

/-- Turnover above eight million euros in the calendar year before. -/
def large (turnoverYearBefore : NatCents) : Bool := decide (euros 8000000 < turnoverYearBefore)

/-- First day on which an electronic invoice is obligatory.
    [RD:2026:238 art. df-4] «contados desde la entrada en vigor de la orden ministerial prevista en el apartado 1 de la disposición final tercera: a) Doce meses después, para los empresarios y
    profesionales cuyo volumen de operaciones, calculado conforme al artículo 121 de la Ley 37/1992, de 28 de diciembre, del Impuesto sobre el Valor Añadido, haya excedido de 8
    millones de euros durante el año natural inmediato anterior. b) Veinticuatro meses después, para el resto de los empresarios y profesionales.» -/
def electronicFrom (isLarge : Bool) : Date := orderInForce.addMonths (if isLarge then 12 else 24)

theorem two_dates : electronicFrom true = ⟨2027, 10, 6⟩ ∧ electronicFrom false = ⟨2028, 10, 6⟩ := by decide

/-- FINDING: the act counts one and two years from the approval of its regulation, which took place on 25 March 2026; the regulation counts from the later ministerial
    order. The difference is more than half a year. If the act is taken at its word, a large firm has to begin on 25 March 2027. The dates of the regulation are used here.
    [L:2022:18 art. df-8] «producirá efectos, para los empresarios y profesionales cuya facturación anual sea superior a ocho millones de euros, al año de aprobarse el desarrollo
    reglamentario. Para el resto de los empresarios y profesionales, este artículo producirá efectos a los dos años de aprobarse el desarrollo reglamentario.» It depends besides on
    leave of the Union: «está supeditada a la obtención de la excepción comunitaria». -/
theorem act_and_regulation_differ :
    (⟨2026, 3, 25⟩ : Date).addYears 1 < electronicFrom true ∧ (⟨2026, 3, 25⟩ : Date).addYears 2 < electronicFrom false := by decide

/-- One operation. `customerInSpain`: seat, permanent establishment or domicile to which it is addressed. -/
structure Operation where
  customer : Customer
  customerInSpain : Bool
  /-- Simplified invoice, except the one with the customer's data (*cualificada*). -/
  plainSimplified : Bool
  issued : Date
  issuerLarge : Bool
  deriving DecidableEq, Repr

/-- [RD:2026:238 art. 3] «deberán hacerlo en formato electrónico cuando el destinatario de la operación sea un empresario o profesional que tenga en España la sede de su actividad económica, o
    tenga en España un establecimiento permanente o, en su defecto, el lugar de su domicilio o residencia habitual»
    [RD:2026:238 art. 4] «Se exceptúan de la obligación de expedir, transmitir y entregar factura en formato electrónico las operaciones que se documenten a través de facturas simplificadas»
    «a menos que se trate de facturas simplificadas cualificadas» -/
def Operation.electronicDue (o : Operation) : Bool :=
  decide (o.customer = .business) && o.customerInSpain && !o.plainSimplified && decide (electronicFrom o.issuerLarge ≤ o.issued)

/-- The size of the issuer decides, not that of the customer; consumers never fall under it. -/
theorem consumers_out (i s : Bool) (d : Date) (l : Bool) : (Operation.mk .consumer i s d l).electronicDue = false := by
  cases i <;> cases s <;> simp [Operation.electronicDue]

theorem not_yet_in_2026 (c : Customer) (i s : Bool) : (Operation.mk c i s ⟨2026, 12, 31⟩ true).electronicDue = false := by
  cases c <;> cases i <;> cases s <;> decide

/-- Before the duty applies, and always towards consumers, an electronic invoice needs consent.
    [RD:2012:1619 art. 9] «La expedición, transmisión y recepción de la factura electrónica estará condicionada a que su destinatario haya dado su consentimiento, excepto en los supuestos de
    factura electrónica obligatoria establecidos en el artículo 8 bis.» For consumers the consent must be express and given before, and can be revoked: [RDLEG:2007:1 art. 63] «En su caso, la
    expedición de la factura electrónica estará condicionada a que el empresario haya obtenido previamente el consentimiento expreso del consumidor.» «El derecho del consumidor y usuario a recibir la factura en papel no podrá
    quedar condicionado al pago de cantidad económica alguna.» -/
def electronicAllowed (o : Operation) (consent : Bool) : Bool := o.electronicDue || consent

/-- In the first twelve months large issuers add a PDF, unless the customer waives it.
    [RD:2026:238 art. dt-2] «deberán acompañar dichas facturas electrónicas de un documento en formato PDF que asegure su legibilidad, salvo cuando el destinatario de las facturas
    electrónicas acepte voluntaria y expresamente recibirlas en su formato original» -/
def pdfToo (o : Operation) (waived : Bool) : Bool :=
  o.electronicDue && o.issuerLarge && !waived && decide (o.issued < (electronicFrom true).addMonths 12)

/-- Way in for a customer who named no platform: the public one.
    [RD:2026:238 art. 6] «se entenderá que optan por la solución pública de facturación electrónica sin que tengan que efectuar para ello manifestación expresa alguna» -/
inductive Channel where
  | publicPlatform
  | privatePlatform (id : Nat)
  deriving DecidableEq, Repr
def entryPoint (agreed : Option Nat) : Channel := match agreed with | some n => .privatePlatform n | none => .publicPlatform

/-- Free copies of an electronic invoice for the one who received it. The new wording of the article takes effect with the duty itself (`electronicFrom`), read by the regulation.
    [L:2007:56 art. 2-bis] «Durante un plazo de cuatro años desde la emisión de las facturas electrónicas, los destinatarios podrán solicitar copia de las mismas sin incurrir en costes
    adicionales.» «El receptor de la factura no podrá obligar a su emisor a la utilización de una solución, plataforma o proveedor de servicios de facturación electrónica
    predeterminado.» So a clause that prescribes one platform to the supplier is against the act; what becomes of the clause is not said. -/
def freeCopyUntil (issued : Date) : Date := civilExpiry issued (.years 4)

/-- Large service firms towards private persons: telephone, banks, insurance, water, gas, electricity, travel, transport, retail, with more than a hundred workers or 6 010 121.04
    euros of turnover (`largeService`). They have to send electronic invoices to those who accept or ask for them; travel agencies, transport and retail only if the contract was made
    electronically.
    [L:2007:56 art. 2-bis] «deberán expedir y remitir facturas electrónicas en sus relaciones con particulares que acepten recibirlas o que las hayan solicitado expresamente» «No
    obstante, las agencias de viaje, los servicios de transporte y las actividades de comercio al por menor solo están obligadas a emitir facturas electrónicas en los términos
    previstos en el párrafo anterior cuando la contratación se haya llevado a cabo por medios electrónicos.» -/
def electronicOwedToConsumer (largeService acceptedOrAsked travelTransportRetail contractedElectronically : Bool) : Bool :=
  largeService && acceptedOrAsked && (!travelTransportRetail || contractedElectronically)

/-- Fine for not offering them, or for keeping former customers from their invoices: a warning, or up to this sum. The article names no fine for a business that sends another business a
    paper invoice; for the tax side see `TaxPenalties.invoiceFine`.
    [L:2007:56 art. 2-bis] «Las empresas que, estando obligadas a ello, no ofrezcan a los usuarios la posibilidad de recibir facturas electrónicas o no permitan el acceso de las personas que
    han dejado de ser clientes a sus facturas, serán sancionadas con apercibimiento o una multa de hasta 10.000 euros.» -/
def noElectronicInvoiceFineMax : NatCents := euros 10000

/-- Rejection and full payment must be told within four days, without Saturdays, Sundays and national holidays: `national` has only the latter.
    [RD:2026:238 art. 10] «deberá remitirse en un plazo máximo de cuatro días naturales, excluyendo sábados, domingos y festivos nacionales, desde la fecha en que se produce el estado que
    se informa en cada caso» [RD:2026:238 art. 12] «En ausencia de rechazo de la factura o de una factura rectificativa posterior, se presumirá que las facturas son aceptadas.» -/
def stateReportedBy (national : Place) (event : Date) : Date := adminDaysExpiry national event 4

theorem paid_on_friday : stateReportedBy Place.plain ⟨2027, 11, 5⟩ = ⟨2027, 11, 11⟩ := by decide

/-- First day of that duty for the customer. Natural persons and entities whose members pay the income tax have a year more if they are small.
    [RD:2026:238 art. dt-3] «cuando hayan transcurrido doce meses desde la fecha en que este real decreto produzca efectos para los sujetos a que se refiere la disposición final cuarta,
    apartado 1, letra b)» «Hasta dicha fecha, el suministro de información sobre los estados de factura revestirá carácter voluntario.» -/
def statesFrom (isLarge naturalPerson : Bool) : Date :=
  if naturalPerson && !isLarge then (electronicFrom false).addMonths 12 else electronicFrom isLarge

theorem small_trader_last : statesFrom false true = ⟨2029, 10, 6⟩ ∧ statesFrom false false = ⟨2028, 10, 6⟩ := by decide

/-- Towards public bodies companies have had to invoice electronically long since; smaller sums can be exempted by each administration.
    [L:2013:25 art. 4] «En todo caso, estarán obligadas al uso de la factura electrónica y a su presentación a través del punto general de entrada que corresponda, las entidades siguientes: a)
    Sociedades anónimas; b) Sociedades de responsabilidad limitada» «podrán excluir reglamentariamente de esta obligación de facturación electrónica a las facturas cuyo importe sea de hasta
    5.000 euros» -/
def electronicToPublicBody (isCompany excludedByRegulation : Bool) (amount : NatCents) : Bool :=
  isCompany && !(excludedByRegulation && decide (amount ≤ euros 5000))

/-! ## Invoicing software -/

inductive User where
  /-- Pays corporate income tax and is not wholly exempt. -/
  | company
  /-- Natural person with an economic activity. -/
  | trader
  /-- Establishment of a non-resident, or entity whose members pay the tax. -/
  | otherTaxpayer
  /-- Keeps its VAT books on the server of the tax agency. -/
  | booksOnTaxServer
  deriving DecidableEq, Repr

/-- First day on which the software of a user must comply; `none`: not bound. Two earlier versions had 1 January and 1 July 2026, then 2027; the decree-law of 24 November 2026 ties it to
    the electronic invoice of small firms, for companies too. Without software for invoices, as with a paper pad, there is no duty: see `mustUseCompliant`.
    [RD:2023:1007 art. df-4] «los obligados tributarios a que se refiere el artículo 3.1 deberán tener adaptados los sistemas informáticos a las características y requisitos establecidos en
    este reglamento y en su normativa de desarrollo cuando se produzca el transcurso del plazo previsto en la letra b) del apartado 1 de la disposición final cuarta del Real
    Decreto 238/2026» [RD:2023:1007 art. 3] «El presente Reglamento no se aplicará a los contribuyentes que lleven los libros registros en los términos establecidos en el apartado 6 del
    artículo 62 del Reglamento del Impuesto sobre el Valor Añadido» -/
def compliantFrom : User → Option Date
  | .company | .trader | .otherTaxpayer => some (electronicFrom false)
  | .booksOnTaxServer => none

/-- [RD:2023:1007 art. 3] «que utilicen sistemas informáticos de facturación, aunque solo los usen para una parte de su actividad» -/
def mustUseCompliant (u : User) (usesSoftware : Bool) (today : Date) : Bool :=
  usesSoftware && match compliantFrom u with
    | none => false
    | some d => decide (d ≤ today)

/-- A company that prepared for 1 January 2027 has until October 2028. -/
theorem deferred : mustUseCompliant .company true ⟨2027, 1, 1⟩ = false ∧ mustUseCompliant .company true ⟨2028, 10, 6⟩ = true ∧
    mustUseCompliant .trader false ⟨2030, 1, 1⟩ = false := by decide

/-- Makers and sellers had nine months from the order on the specifications (*Orden* HAC/1177/2024, in force 29 October 2024). Software in a maintenance contract of several years concluded
    before may wait like the users.
    [RD:2023:1007 art. df-4] «deberán ofrecer sus productos plenamente adaptados al reglamento en el plazo máximo de nueve meses desde la entrada en vigor de la orden ministerial a que se refiere
    la disposición final tercera de este real decreto. No obstante, en relación con sistemas informáticos incluidos en los contratos de mantenimiento plurianual contratados antes de
    este último plazo, deberán estar adaptados al contenido del reglamento en la fecha indicada en el párrafo anterior.»
    [BOE-A-2024-22138 art. df-unica] «La presente orden entrará en vigor el día siguiente al de su publicación» -/
def makersLastDay : Date := civilExpiry ⟨2024, 10, 29⟩ (.months 9)

/-- FINDING: for more than three years the maker may sell only compliant software while the user may go on with any. -/
theorem makers_long_before_users : makersLastDay = ⟨2025, 7, 29⟩ ∧ makersLastDay.addYears 3 < electronicFrom false := by decide

/-- Whoever sends all records to the tax agency at once (*VERI*FACTU*) is presumed to comply and need not sign them. It is a choice, kept until the end of the calendar year.
    [RD:2023:1007 art. 15] «podrán remitir voluntariamente a la Agencia Estatal de Administración Tributaria» [RD:2023:1007 art. 16] «se presumirá que los «Sistemas de emisión de facturas
    verificables» cumplen por diseño los requisitos establecidos en el artículo 8 de este Reglamento» «se prolongará, al menos, hasta la finalización del año natural en el que se haya
    producido, de forma efectiva, el primer envío de los registros de facturación» -/
def bindingUntil (firstSent : Date) : Date := ⟨firstSent.year, 12, 31⟩
def mustSignRecords (sendsEverything : Bool) : Bool := !sendsEverything

/-! ## Fines for software -/

inductive SoftwareOffence where
  /-- Making or selling software that allows double books or alterations or misses the specifications: business years with sales, and types of software. -/
  | making (years types : Nat)
  /-- Selling without the certificate, by copies. The certificate is the maker's own declaration. -/
  | sellingUncertified (copies : Nat)
  /-- Keeping uncertified software where a certificate is required, or altering certified software: business years. -/
  | keeping (years : Nat)
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 201-bis] «se sancionará con multa pecuniaria fija de 150.000 euros, por cada ejercicio económico en el que se hayan producido ventas y por cada tipo distinto de sistema o programa
    informático o electrónico que sea objeto de la infracción» «No obstante, las infracciones de la letra f) del apartado 1 de este artículo se sancionarán con multa pecuniaria fija de 1.000 euros por cada sistema o programa comercializado en el que se produzca la
    falta del certificado» «se sancionará con multa pecuniaria fija de 50.000 euros por cada ejercicio» All are grave. The certificate: [RD:2023:1007 art. 13] «certificar, mediante una
    declaración responsable, que el sistema informático cumple con lo dispuesto en el artículo 29.2.j) de la Ley 58/2003» -/
def SoftwareOffence.fine : SoftwareOffence → NatCents
  | .making y t => euros 150000 * (y * t)
  | .sellingUncertified n => euros 1000 * n
  | .keeping y => euros 50000 * y

/-- Someone fined as a maker is not fined for keeping the same.
    [L:2003:58 art. 201-bis] «La misma persona o entidad que haya sido sancionada conforme al apartado anterior no podrá ser sancionada por lo dispuesto en este apartado.» -/
def keepingPunishable (alreadyFinedAsMaker : Bool) : Bool := !alreadyFinedAsMaker

/-- FINDING: the fine for keeping is a fixed 50 000 euros a year whatever the size of the business and whether or not a tax was evaded: a kiosk pays like a chain of stores, and
    more than a shop that sold 49 uncertified copies. -/
theorem fixed_whatever_the_size : (SoftwareOffence.sellingUncertified 49).fine < (SoftwareOffence.keeping 1).fine := by decide

end SpanishLaw.Tax.Invoicing
