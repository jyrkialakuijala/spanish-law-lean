import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Agreements about who bears a tax

The administration ignores them. Between the parties they hold unless a special rule forbids them. For each clause two answers: whom the
administration can pursue, and whether the clause binds between the parties.

COVERS L:2003:58 17
COVERS CC 1455
LEFT OUT L:2003:58 17: pars. 1 to 4, definitions
LEFT OUT L:2003:58 35: other persons with tax duties, joint debtors, see `TaxLiability`
LEFT OUT L:2023:12 dt-4: extension and yearly increase of leases from before the act
LEFT OUT L:2003:58 232: other persons with or without standing
LEFT OUT RD:2005:939 33: place and form of payment
LEFT OUT L:2003:58 38: withholding and payments on account
LEFT OUT L:1992:37 84: the list of operations for which the customer owes the tax, given here as input
LEFT OUT L:1992:37 88: form and time of the invoice, disputes
LEFT OUT RDLEG:1993:1 8: files of ownership, pensions, administrative concessions
LEFT OUT RDLEG:1993:1 9: the notary or officer
LEFT OUT L:2019:5 14: everything but the division of costs
LEFT OUT RDLEG:2007:1 89: everything but costs and taxes
LEFT OUT RDLEG:2007:1 83: what remains of the contract
LEFT OUT RDLEG:2007:1 60: other information before the contract
LEFT OUT RDLEG:1993:1 45: other exemptions
LEFT OUT L:1994:29 20: division of community expenses, yearly increase, meters
LEFT OUT L:1994:29 17: everything but charges added in stressed areas
LEFT OUT RDLEG:2004:2 63: administrative concessions
-/

namespace SpanishLaw.Tax.TaxPacts

open SpanishLaw.Core

/-- Parties of the operation; `first` gives (sells, lets, lends, donates), `second` receives. -/
inductive Party where
  | first | second
  deriving DecidableEq, Repr

inductive Tax where
  /-- *Impuesto sobre Bienes Inmuebles*, yearly tax on real estate. The operation is a lease, or a sale during the year. -/
  | realEstate
  /-- *Plusvalía municipal*, increase in value of urban land; `gratuitous`: gift or inheritance;
      `foreignSeller`: the one who transfers is a natural person not resident in Spain. -/
  | urbanLandGain (gratuitous foreignSeller : Bool)
  /-- *Transmisiones patrimoniales onerosas*: sales, loans and leases without VAT. -/
  | transfer
  /-- Stamp duty on a notarial deed; `mortgageLoan`: deed of a loan secured by mortgage. -/
  | notarialDeed (mortgageLoan : Bool)
  /-- VAT; `customerOwes`: one of the operations in which the customer is the taxable person. -/
  | vat (customerOwes : Bool)
  deriving DecidableEq, Repr

/-- Taxpayer by law. For the yearly tax the owner on the first of January is meant, here the seller or landlord.
    [RDLEG:2004:2 art. 63] «Son sujetos pasivos, a título de contribuyentes, las personas naturales y jurídicas y las entidades a que se refiere el artículo 35.4 de la
    Ley 58/2003, de 17 de diciembre, General Tributaria, que ostenten la titularidad del derecho que, en cada caso, sea constitutivo del hecho imponible de este
    impuesto.» [RDLEG:2004:2 art. 75] «El impuesto se devengará el primer día del período impositivo.»
    [RDLEG:2004:2 art. 106] «a título lucrativo, la persona física o jurídica, o la entidad a que se refiere el artículo 35.4 de la Ley 58/2003, de 17 de diciembre, General
    Tributaria, que adquiera el terreno» «a título oneroso, la persona física o jurídica, o la entidad a que se refiere el artículo 35.4 de la Ley 58/2003, de 17 de
    diciembre, General Tributaria, que transmita el terreno» «tendrá la consideración de sujeto pasivo sustituto del contribuyente» the acquirer
    «cuando el contribuyente sea una persona física no residente en España» [RDLEG:1993:1 art. 8] «Estará obligado al pago del Impuesto a título de contribuyente, y
    cualesquiera que sean las estipulaciones establecidas por las partes en contrario: a) En las transmisiones de bienes y derechos de toda clase, el que los
    adquiere.» «d) En la constitución de préstamos de cualquier naturaleza, el prestatario.» «f) En la constitución de arrendamientos, el arrendatario.»
    [RDLEG:1993:1 art. 29] «Será sujeto pasivo el adquirente del bien o derecho y, en su defecto, las personas que insten o soliciten los documentos notariales, o aquellos en cuyo
    interés se expidan. Cuando se trate de escrituras de préstamo con garantía hipotecaria, se considerará sujeto pasivo al prestamista.»
    [L:1992:37 art. 84] «Las personas físicas o jurídicas que tengan la condición de empresarios o profesionales y realicen las entregas de bienes o presten los servicios
    sujetos al Impuesto, salvo lo dispuesto en los números siguientes.» -/
def Tax.taxpayer : Tax → Party
  | .realEstate => .first
  | .urbanLandGain gratuitous _ => if gratuitous then .second else .first
  | .transfer => .second
  | .notarialDeed mortgageLoan => if mortgageLoan then .first else .second
  | .vat customerOwes => if customerOwes then .second else .first

/-- Whom the administration asks for payment first: the taxpayer, or the acquirer in the place of a foreign seller. -/
def Tax.payer : Tax → Party
  | .urbanLandGain false true => .second
  | t => t.taxpayer

/-- What the administration sees of a contract that puts the tax on `agreed`: nothing.
    [L:2003:58 art. 17] «Los elementos de la obligación tributaria no podrán ser alterados por actos o convenios de los particulares, que no producirán efectos ante la
    Administración, sin perjuicio de sus consecuencias jurídico-privadas.» -/
def pursued (t : Tax) (_agreed : Option Party) : Party := t.payer

theorem clause_never_moves_the_debt (t : Tax) (a b : Option Party) : pursued t a = pursued t b := rfl

/-- One who bears the tax only by contract may pay, but cannot fight the assessment before the tax tribunals.
    [L:2003:58 art. 232] «Los que asuman obligaciones tributarias en virtud de pacto o contrato.» are listed among those who «No estarán legitimados».
    [RD:2005:939 art. 33] «Puede efectuar el pago, en periodo voluntario o periodo ejecutivo, cualquier persona, tenga o no interés en el cumplimiento de la obligación, ya lo
    conozca y lo apruebe, ya lo ignore el obligado al pago. El tercero que pague la deuda no estará legitimado para ejercitar ante la Administración los derechos
    que corresponden al obligado al pago.» With VAT the customer who has to bear the tax passed on is no such stranger: [L:2003:58 art. 35] counts among those with tax duties
    «Los obligados a soportar la repercusión.» and he can bring the passing on before the tribunals: [L:2003:58 art. 227] «Las relativas a las obligaciones de repercutir y soportar la
    repercusión prevista legalmente.» -/
def canClaimBeforeTribunal (t : Tax) (who : Party) : Bool := decide (who = t.taxpayer ∨ who = t.payer ∨ t = .vat false)

theorem customer_can_dispute_vat : canClaimBeforeTribunal (.vat false) .second = true ∧ canClaimBeforeTribunal .realEstate .second = false := by decide

/-- FINDING: whoever takes over a tax by contract carries its cost and has no claim of his own before the tax tribunals against a wrong assessment; the taxpayer has the
    claim and no cost. A contract should therefore oblige the taxpayer to appeal. Whether the courts would hear the other is not modelled. -/
theorem cost_without_remedy :
    canClaimBeforeTribunal (.urbanLandGain false false) .second = false ∧ canClaimBeforeTribunal (.urbanLandGain false false) .first = true := by decide

/-! ## Between the parties -/

inductive Contract where
  /-- `dwellingFromTrader`: a consumer buys a dwelling from a business. -/
  | sale (dwellingFromTrader : Bool)
  /-- Lease of a dwelling signed on a day; includes the temporary dwelling from October 2026. -/
  | dwellingLease (signed : Date)
  | otherLease
  /-- Loan to a natural person on a dwelling, under the act on real estate credit. -/
  | dwellingLoan
  | otherwise
  deriving DecidableEq, Repr

/-- Whether taxes of the dwelling may be put on the tenant, by the day of signature. They could until October 2026, in writing and with the yearly sum. Since 8
    October 2026: [L:1994:29 art. 20] «En ningún caso podrán imponerse los tributos asociados a la vivienda a la parte arrendataria, excepto en los supuestos en los que
    dicha parte tenga la condición de obligado tributario.» «Para su validez, este pacto deberá constar por escrito y determinar el importe anual de dichos gastos a la
    fecha del contrato. El pacto que se refiera a tributos no afectará a la Administración.» A first decree with the same rule was law on 1 October
    2026 only, and lost its effect when the Congress repealed it. Contracts signed earlier: the decree has no transitional rule for this point, so the
    general one is applied, [CC art. 2] «Las leyes no tendrán efecto retroactivo, si no dispusieren lo contrario.» In the same sense, for contracts from
    before the housing act: [L:2023:12 art. dt-4] «En todo lo demás, el régimen jurídico de estos contratos será el que estuviese vigente en el momento de su celebración.» -/
def dwellingTaxesOnTenantForbidden (signed : Date) : Bool :=
  decide (signed = ⟨2026, 10, 1⟩ ∨ (⟨2026, 10, 8⟩ : Date) ≤ signed)

/-- [CC art. 1255] «Los contratantes pueden establecer los pactos, cláusulas y condiciones que tengan por conveniente, siempre que no sean contrarios a las leyes, a la moral
    ni al orden público.» A clause valid between the parties lets the one who paid recover from the other. -/
inductive ClauseEffect where
  /-- Binds: the party who took it over must refund the taxpayer. -/
  | binding
  /-- Void: what was paid under it can be claimed back. -/
  | void
  /-- Changes nothing: the law already puts the tax there. -/
  | idle
  deriving DecidableEq, Repr

/-- Clause that `agreed` shall bear the tax. The formal requirements of the lease clause are in `leaseClauseForm`.
    Sale of a dwelling to a consumer: [RDLEG:2007:1 art. 89] «En todo caso tienen la consideración de cláusulas abusivas:» «c) La estipulación que imponga al consumidor el pago de
    tributos en los que el sujeto pasivo es el empresario.» [RDLEG:2007:1 art. 83] «Las cláusulas abusivas serán nulas de pleno derecho y se tendrán por no puestas.»
    Lease of a dwelling: [L:1994:29 art. 6] «Son nulas, y se tendrán por no puestas, las estipulaciones que modifiquen en perjuicio del arrendatario o subarrendatario las normas del
    presente Título, salvo los casos en que la propia norma expresamente lo autorice.»
    Loan on a dwelling: [L:2019:5 art. 3] «tendrán carácter imperativo, no siendo disponibles para las partes contratantes salvo que la norma expresamente establezca lo
    contrario». Transfer tax: [RDLEG:1993:1 art. 8] «cualesquiera que sean las estipulaciones establecidas por las partes en contrario» is read as concerning the debt to
    the administration, so that a seller may still promise to refund the buyer. For VAT see `vatOwedByCustomer`: the passing on cannot be excluded.
    Not modelled: other contracts of a business with a consumer (`otherLease`, `otherwise`, `dwellingLoan` for other taxes), for which the control of unfair terms comes on top of
    `binding`. -/
def clauseEffect (c : Contract) (t : Tax) (agreed : Party) : ClauseEffect :=
  match t with
  | .vat false => if agreed = .second then .idle else .void
  | _ =>
    if agreed = t.taxpayer then .idle
    else match c with
      | .sale true => if agreed = .second then .void else .binding
      | .dwellingLease signed => if agreed = .second && dwellingTaxesOnTenantForbidden signed then .void else .binding
      | .dwellingLoan => if t = .notarialDeed true then .void else .binding
      | .sale false | .otherLease | .otherwise => .binding

/-- Taxes of the dwelling, one week apart. For business premises nothing changed. -/
theorem lease_before_and_after :
    clauseEffect (.dwellingLease ⟨2026, 10, 7⟩) .realEstate .second = .binding ∧
    clauseEffect (.dwellingLease ⟨2026, 10, 8⟩) .realEstate .second = .void ∧
    clauseEffect .otherLease .realEstate .second = .binding := by decide

/-- FINDING: a rule that lived one day. A lease of 1 October 2026 cannot charge the tenant with the taxes, one of 30 September or of 2 October can. -/
theorem one_day_rule :
    dwellingTaxesOnTenantForbidden ⟨2026, 9, 30⟩ = false ∧ dwellingTaxesOnTenantForbidden ⟨2026, 10, 1⟩ = true ∧
    dwellingTaxesOnTenantForbidden ⟨2026, 10, 2⟩ = false := by decide

/-- The same words, "all taxes are for the buyer", hold between two private persons and are void when a builder sells a dwelling to a consumer. In both cases
    the municipality looks to the seller. -/
theorem all_taxes_for_the_buyer :
    clauseEffect (.sale false) (.urbanLandGain false false) .second = .binding ∧
    clauseEffect (.sale true) (.urbanLandGain false false) .second = .void ∧
    pursued (.urbanLandGain false false) (some .second) = .first := by decide

/-- No clause is void for leaving the tax with the one who owes it, except for VAT: a seller cannot promise not to pass it on. -/
theorem idle_on_the_taxpayer (c : Contract) (t : Tax) (h : t ≠ .vat false) : clauseEffect c t t.taxpayer = .idle := by
  cases t with
  | vat b => cases b with
    | false => exact absurd rfl h
    | true => rfl
  | _ => simp [clauseEffect]

theorem vat_must_be_passed_on (c : Contract) : clauseEffect c (.vat false) .first = .void := rfl

/-! ## Leases -/

/-- Before October 2026 taxes were one of the general expenses a tenant of a dwelling could take over; the clause needed writing and the yearly sum at
    the date of the contract, as other general expenses still do. A clause without the sum is not valid. -/
def leaseClauseForm (inWriting yearlySumStated : Bool) : Bool := inWriting && yearlySumStated

/-- In a stressed residential market area no charge can be added that the previous contract lacked.
    [L:1994:29 art. 17] «En ningún caso podrán fijarse nuevas condiciones contractuales que supongan la repercusión al arrendatario de cuotas, gastos generales, servicios, impuestos,
    tasas, cánones, contribuciones especiales u otros conceptos análogos que no estuviesen recogidas en el contrato anterior.» -/
def newChargeInStressedArea (stressedArea inPreviousContract : Bool) : Bool := !stressedArea || inPreviousContract

/-- Yearly tax and the user of the building. Without any clause a private landlord cannot charge the tenant by this act alone: it leaves passing on to
    private law. A public body must do it, except for dwellings with capped rent.
    [RDLEG:2004:2 art. 63] «Lo dispuesto en el apartado anterior será de aplicación sin perjuicio de la facultad del sujeto pasivo de repercutir la carga tributaria soportada
    conforme a las normas de derecho común.» «repercutirán la parte de la cuota líquida del impuesto que corresponda en quienes, no reuniendo la condición de sujetos pasivos,
    hagan uso mediante contraprestación de sus bienes demaniales o patrimoniales, los cuales estarán obligados a soportar la repercusión» «Lo dispuesto en este párrafo no será
    de aplicación en el supuesto de alquiler de inmueble de uso residencial con renta limitada por una norma jurídica.» -/
def tenantBearsWithoutClause (publicOwner cappedDwelling : Bool) : Option Bool :=
  if publicOwner then (if cappedDwelling then none else some true) else none

/-- A dwelling lease for stable use pays no transfer tax; the exemption names art. 2 of the leases act, which since October 2026 defines temporary
    dwellings too, but asks for stable and permanent use. The Supreme Court annulled number 1 B) of art. 45 in 1997 only because an older exemption was missing in it.
    [RDLEG:1993:1 art. 45] «Los arrendamientos de vivienda para uso estable y permanente a los que se refiere el artículo 2 de la Ley 29/1994, de 24 de noviembre, de Arrendamientos
    Urbanos.» For other leases the landlord answers after the tenant, as a subsidiary debtor: [RDLEG:1993:1 art. 9] «En la constitución de arrendamientos, el arrendador, si hubiera percibido
    el primer plazo de renta sin exigir al arrendatario igual justificación.» -/
def leasePaysTransferTax (stableDwelling subjectToVat : Bool) : Bool := !stableDwelling && !subjectToVat
def landlordAnswersForTransferTax (taxDue tookFirstRent askedForProof : Bool) : Bool := taxDue && tookFirstRent && !askedForProof

/-! ## VAT -/

inductive Customer where
  | consumer | publicBody | business
  deriving DecidableEq, Repr

/-- What the customer owes besides the price. `priceSaysVatIncluded`: the contract or the offer says so. `chargeable`: when the tax fell due; `none` for
    the answer means that the text does not settle it: silent contract between businesses.
    [L:1992:37 art. 88] «Los sujetos pasivos deberán repercutir íntegramente el importe del impuesto sobre aquel para quien se realice la operación gravada, quedando éste obligado
    a soportarlo siempre que la repercusión se ajuste a lo dispuesto en esta Ley, cualesquiera que fueran las estipulaciones existentes entre ellos.» «Se perderá el
    derecho a la repercusión cuando haya transcurrido un año desde la fecha del devengo.» «cuyos destinatarios fuesen entes públicos se entenderá siempre que los
    sujetos pasivos del impuesto, al formular sus propuestas económicas, aunque sean verbales, han incluido dentro de las mismas el Impuesto sobre el Valor
    Añadido» [RDLEG:2007:1 art. 60] «El precio total, incluidos todos los impuestos y tasas.» has to be told to the consumer
    beforehand; reading adopted: a bare price told to him is therefore the whole. The operation is one in which the seller is the taxable person. -/
def vatOwedByCustomer (c : Customer) (priceSaysVatIncluded : Option Bool) (chargeable invoiced : Date) (vat : NatCents) : Option NatCents :=
  if civilExpiry chargeable (.years 1) < invoiced then some 0
  else match c, priceSaysVatIncluded with
    | .publicBody, _ => some 0
    | _, some true => some 0
    | .business, some false => some vat
    | .consumer, some false => some vat
    | .consumer, none => some 0
    | .business, none => none

/-- FINDING: a trader who forgets the VAT for more than a year pays it himself, whatever the contract says; the treasury may still ask him
    for four years. -/
theorem forgotten_vat_is_the_traders (c : Customer) (p : Option Bool) (v : NatCents) :
    vatOwedByCustomer c p ⟨2025, 3, 10⟩ ⟨2026, 3, 11⟩ v = some 0 := by
  have h : civilExpiry ⟨2025, 3, 10⟩ (.years 1) < (⟨2026, 3, 11⟩ : Date) := by decide
  simp only [vatOwedByCustomer, h, ite_true]

theorem last_day_for_the_vat : vatOwedByCustomer .business (some false) ⟨2025, 3, 10⟩ ⟨2026, 3, 10⟩ 2100 = some 2100 := by decide

/-! ## Notary, register and mortgage costs -/

inductive Cost where
  | originalDeed | firstCopyAndLater
  deriving DecidableEq, Repr

/-- Costs of a deed of sale without agreement.
    [CC art. 1455] «Los gastos de otorgamiento de escrituras serán de cuenta del vendedor, y los de la primera copia y los demás posteriores a la venta serán de cuenta del
    comprador, salvo pacto en contrario.» A business cannot shift to a consumer what is its own by law: [RDLEG:2007:1 art. 89] «La imposición al consumidor de los gastos
    de documentación y tramitación que por ley corresponda al empresario.» -/
def saleCost (cost : Cost) (agreed : Option Party) (consumerBuysFromTrader : Bool) : Party :=
  let byLaw : Party := match cost with | .originalDeed => .first | .firstCopyAndLater => .second
  match agreed with
  | none => byLaw
  | some p => if consumerBuysFromTrader && decide (byLaw = .first) && decide (p = .second) then byLaw else p

/-- "All costs of the deed for the buyer": valid between private persons, without effect against a consumer. -/
theorem all_costs_for_the_buyer :
    saleCost .originalDeed (some .second) false = .second ∧ saleCost .originalDeed (some .second) true = .first ∧
    saleCost .originalDeed none false = .first := by decide

theorem consumer_never_pays_the_original (a : Option Party) : saleCost .originalDeed a true = .first := by
  cases a with
  | none => rfl
  | some p => cases p <;> rfl

inductive LoanCost where
  | valuation | agency | notary | copies | register | stampDuty
  deriving DecidableEq, Repr

/-- Costs of a loan on a dwelling to a natural person; no agreement can change it. `none`: whoever asks for the copy.
    [L:2019:5 art. 14] «i. Los gastos de tasación del inmueble corresponderán a prestatario y los de gestoría al prestamista. ii. El prestamista asumirá el coste de los aranceles
    notariales de la escritura de préstamo hipotecario y los de las copias los asumirá quien las solicite.» «Los gastos de inscripción de las garantías en el registro de
    la propiedad corresponderán al prestamista. iv. El pago del impuesto de transmisiones patrimoniales y actos jurídicos documentados se realizará de conformidad con lo
    establecido en la normativa tributaria aplicable.» -/
def LoanCost.bearer : LoanCost → Option Party
  | .valuation => some .second
  | .agency | .notary | .register => some .first
  | .copies => none
  | .stampDuty => some (Tax.taxpayer (.notarialDeed true))

/-- The borrower bears only the valuation and the copies he asks for. -/
theorem borrower_bears_valuation (c : LoanCost) : c.bearer = some .second ↔ c = .valuation := by cases c <;> decide

end SpanishLaw.Tax.TaxPacts
