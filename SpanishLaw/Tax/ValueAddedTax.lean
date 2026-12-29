import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Value added tax: who, what, when and how much

Taxable persons, sale of a business, the exemptions for land, buildings, letting, care, insurance and finance, the waiver, the place of an operation, the moment of the tax, who owes it, the rates.
Deduction, bad debts and invoices are in `VATDeduction`.

COVERS L:1992:37 4, 5, 7, 20, 68-70, 75, 84, 90, 91
COVERS RD:1992:1624 8, 24-quater
LEFT OUT L:1992:37 4: operations of companies and of registrars
LEFT OUT L:1992:37 5: occasional sellers of new vehicles for another state; legal persons for services from abroad
LEFT OUT L:1992:37 7: samples, demonstrations, publicity, cooperatives, use for own purposes, public bodies that charge no price or a public charge
LEFT OUT L:1992:37 20: postal service, associations, sport, culture, gambling, authors, parties, the finer lines of payment services and of securities that stand for goods or immovables; used goods without deduction; the works that count as renovation
LEFT OUT L:1992:37 68: distance sales to consumers in other states, chains of sales, sales on board, energy, excise goods
LEFT OUT L:1992:37 69: what counts as a seat or permanent establishment
LEFT OUT L:1992:37 70: transport by the part of the way in Spain, online services to consumers and their limit, brokers for consumers, long hire of vehicles, boats
LEFT OUT L:1992:37 75: commission agents, own use, supplies to other states, public works, platforms
LEFT OUT L:1992:37 84: supplies from abroad to a customer who is not established in Spain either; gas and electricity, legal persons that are no business, emission rights
LEFT OUT L:1992:37 90: goods that come back after repair abroad
LEFT OUT L:1992:37 91: farm supplies and services, medical equipment, vehicles for the disabled, art, waste, garages of a community of owners, homes bought by letting companies
LEFT OUT RD:1992:1624 24-quater: the certificate of resellers
-/

namespace SpanishLaw.Tax.ValueAddedTax

open SpanishLaw.Core

/-! ## Taxable persons -/

/-- What a person does. -/
inductive Activity where
  /-- Orders means of production on his own account. -/
  | business
  /-- Lets a thing, or exploits one for lasting income. -/
  | letting
  /-- Develops land, or builds or renovates buildings, for sale or letting, even once. -/
  | occasionalDeveloper
  /-- Employed by contract or as a public servant. -/
  | employed
  /-- Sells things of his own household. -/
  | privateSale
  /-- Only gives for nothing. -/
  | onlyFree
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 5] «Las personas o entidades que realicen las actividades empresariales o profesionales definidas en el apartado siguiente de este artículo. No obstante, no tendrán la consideración de empresarios o profesionales quienes realicen exclusivamente entregas de
    bienes o prestaciones de servicios a título gratuito» «Las sociedades mercantiles, salvo prueba en contrario.» «En particular, tendrán dicha consideración los arrendadores de bienes.»
    «Quienes efectúen la urbanización de terrenos o la promoción, construcción o rehabilitación de edificaciones destinadas, en todos los casos, a su venta, adjudicación o cesión por cualquier título, aunque sea ocasionalmente.»
    [L:1992:37 art. 7] «Los servicios prestados por personas físicas en régimen de dependencia derivado de relaciones administrativas o laborales» -/
def Activity.taxable : Activity → Bool
  | .business | .letting | .occasionalDeveloper => true
  | .employed | .privateSale | .onlyFree => false

/-- Whether an operation is within the tax: by a taxable person, for a price, in the course of the activity, even if occasional or in winding it up.
    [L:1992:37 art. 4] «realizadas en el ámbito espacial del impuesto por empresarios o profesionales a título oneroso, con carácter habitual u ocasional, en el desarrollo de su actividad empresarial o profesional»
    «incluso las efectuadas con ocasión del cese en el ejercicio de las actividades económicas que determinan la sujeción al Impuesto» -/
def withinTax (a : Activity) (forPrice inTheActivity : Bool) : Bool := a.taxable && forPrice && inTheActivity

/-- Transfer of a business as a whole. -/
structure BusinessTransfer where
  /-- The things sold form an autonomous unit in the hands of the seller, with an organisation of means or staff, able to run by itself. -/
  autonomousUnit : Finding
  /-- The buyer shows that he means to keep them in a business, not necessarily the same one. -/
  buyerKeepsInBusiness : Bool
  /-- The seller is a taxable person only as a lessor and transfers mere goods, or only as an occasional developer. -/
  sellerOnlyLessorOrDeveloper : Bool
  deriving DecidableEq, Repr

/-- Outside the tax; `none` while the unit is not assessed. A flat with its tenant sold by a lessor without organisation is no business.
    [L:1992:37 art. 7] «constituyan o sean susceptibles de constituir una unidad económica autónoma en el transmitente, capaz de desarrollar una actividad empresarial o profesional por sus propios medios» «La mera cesión de bienes o de derechos.»
    «resultará irrelevante que el adquirente desarrolle la misma actividad a la que estaban afectos los elementos adquiridos u otra diferente, siempre que se acredite por el adquirente la intención de mantener dicha afectación al desarrollo de una actividad empresarial o
    profesional» -/
def BusinessTransfer.outsideTax (t : BusinessTransfer) : Option Bool :=
  if t.sellerOnlyLessorOrDeveloper || !t.buyerKeepsInBusiness then some false else t.autonomousUnit.decide true false

/-! ## Sale of land and buildings -/

/-- What is sold. -/
inductive Property where
  /-- Land that may be built on: a plot, or with a building licence. -/
  | buildingLand
  /-- Land with urban works done or under way. -/
  | developedLand
  /-- Rural land and other land that may not be built on, with farm buildings or ruins. -/
  | ruralLand
  /-- Building still under construction. -/
  | unfinishedBuilding
  /-- Finished building sold by its developer. `usedTwoYears`: used without a break for two years or more by the owner or tenants without option to buy, other than the buyer. -/
  | byDeveloper (usedTwoYears : Bool)
  /-- Finished building sold later. -/
  | laterSale
  deriving DecidableEq, Repr

/-- What the buyer will do with a building sold again. -/
inductive BuyersPlan where
  | ordinary
  | renovate
  | demolishAndBuild
  /-- Exercises the option of a financial lease of ten years or more. -/
  | leaseOption
  deriving DecidableEq, Repr

/-- Whether the sale by a taxable person is exempt.
    [L:1992:37 art. 20] «Las entregas de terrenos rústicos y demás que no tengan la condición de edificables» «Las de terrenos urbanizados o en curso de urbanización, excepto los destinados exclusivamente a parques y jardines públicos o a superficies viales de uso público.»
    «Las segundas y ulteriores entregas de edificaciones, incluidos los terrenos en que se hallen enclavadas, cuando tengan lugar después de terminada su construcción o rehabilitación.»
    «No obstante, no tendrá la consideración de primera entrega la realizada por el promotor después de la utilización ininterrumpida del inmueble por un plazo igual o superior a dos años por su propietario o por titulares de derechos reales de goce o disfrute o en virtud de
    contratos de arrendamiento sin opción de compra, salvo que el adquirente sea quien utilizó la edificación durante el referido plazo.»
    «A las entregas de edificaciones efectuadas en el ejercicio de la opción de compra inherente a un contrato de arrendamiento, por empresas dedicadas habitualmente a realizar operaciones de arrendamiento financiero.»
    «A las entregas de edificaciones para su rehabilitación por el adquirente» «A las entregas de edificaciones que sean objeto de demolición con carácter previo a una nueva promoción urbanística.» -/
def saleExempt (p : Property) (plan : BuyersPlan) : Bool :=
  match p with
  | .buildingLand | .developedLand | .unfinishedBuilding => false
  | .ruralLand => true
  | .byDeveloper used => used && plan == .ordinary
  | .laterSale => plan == .ordinary

/-- Waiver of the exemption, one sale at a time.
    [L:1992:37 art. 20] «podrán ser objeto de renuncia por el sujeto pasivo, en la forma y con los requisitos que se determinen reglamentariamente, cuando el adquirente sea un sujeto pasivo que actúe en el ejercicio de sus actividades empresariales o profesionales y se le
    atribuya el derecho a efectuar la deducción total o parcial del Impuesto soportado al realizar la adquisición o, cuando no cumpliéndose lo anterior, en función de su destino previsible, los bienes adquiridos vayan a ser utilizados, total o parcialmente, en la realización de
    operaciones, que originen el derecho a la deducción»
    [RD:1992:1624 art. 8] «deberá comunicarse fehacientemente al adquirente con carácter previo o simultáneo a la entrega de los correspondientes bienes» «deberá justificarse con una declaración suscrita por el adquirente» -/
structure Waiver where
  sellerTaxable : Bool
  buyerTaxable : Bool
  /-- The buyer may deduct at least a part, or the planned use gives him that right. -/
  buyerDeductsSome : Bool
  toldInProvableForm : Bool
  told : Date
  delivery : Date
  buyersSignedStatement : Bool
  deriving DecidableEq, Repr

def Waiver.valid (w : Waiver) : Bool :=
  w.sellerTaxable && w.buyerTaxable && w.buyerDeductsSome && w.toldInProvableForm && decide (w.told ≤ w.delivery) && w.buyersSignedStatement

/-- Which tax falls on a sale of land or a building. The transfer tax takes what this tax does not reach, never both.
    [L:1992:37 art. 4] «Las operaciones sujetas a este impuesto no estarán sujetas al concepto “transmisiones patrimoniales onerosas” del Impuesto sobre Transmisiones Patrimoniales y Actos Jurídicos Documentados.» «cuando estén exentos del impuesto, salvo en los casos en que
    el sujeto pasivo renuncie a la exención» -/
inductive SaleTax where
  | valueAdded | transferTax
  deriving DecidableEq, Repr

def taxOnSale (seller : Activity) (inTheActivity : Bool) (p : Property) (plan : BuyersPlan) (w : Option Waiver) : SaleTax :=
  if !withinTax seller true inTheActivity then .transferTax
  else if saleExempt p plan && !(w.any Waiver.valid) then .transferTax
  else .valueAdded

/-- A consumer never gets the waiver, and a waiver told a day after the deed is void. -/
theorem no_waiver_for_consumers (w : Waiver) (h : w.buyerTaxable = false) : taxOnSale .business true .laterSale .ordinary (some w) = .transferTax := by
  simp [taxOnSale, withinTax, Activity.taxable, saleExempt, Waiver.valid, h]

theorem late_waiver (w : Waiver) (h : w.delivery < w.told) : taxOnSale .business true .laterSale .ordinary (some w) = .transferTax := by
  have : ¬ w.told ≤ w.delivery := Int.not_le.mpr h
  simp [taxOnSale, withinTax, Activity.taxable, saleExempt, Waiver.valid, this]

/-- The same flat: new from the developer, value added tax; after two years of letting to others, transfer tax; if the tenant himself buys it, value added tax. -/
theorem developer_flat :
    taxOnSale .business true (.byDeveloper false) .ordinary none = .valueAdded ∧ taxOnSale .business true (.byDeveloper true) .ordinary none = .transferTax := by decide

/-- A home sold by a private person bears transfer tax, though he once built it for himself. -/
theorem private_seller (p : Property) (b : BuyersPlan) (w : Option Waiver) : taxOnSale .privateSale true p b w = .transferTax := by
  simp [taxOnSale, withinTax, Activity.taxable]

/-! ## Letting -/

/-- What is let. -/
inductive Letting where
  /-- Land and farm buildings for a farm. -/
  | farmLand
  /-- Land for parking, storage, business equipment, shows or publicity. -/
  | landForBusiness
  /-- Building or part of one only as a home; with garage, annexes and furniture let together. -/
  | home
  /-- Furnished flat for tourists or the like: services as in a hotel; nights for the same tenant; whether it is in the home where the lessor lives. -/
  | furnished (hotelServices : Bool) (nights : Nat) (lessorsOwnHome : Bool)
  /-- Whole building or part for subletting, not to a public housing manager or a letting company. -/
  | forSubletting
  | premises
  /-- With an option to buy a home whose sale would be taxed. -/
  | homeWithOption
  /-- Creation or transfer of a right to build on another's land (*derecho de superficie*). -/
  | surfaceRight
  deriving DecidableEq, Repr

/-- First day of the new wording for short lets, though the article shows it as in force since October; source quoted at `Letting.exempt`. -/
def shortLetsFrom : Date := ⟨2026, 12, 1⟩

/-- Whether a letting is exempt, by the day on which the tax falls due. Up to 30 November 2026 a furnished home was taxed only with hotel services; since then also when it lasts up to 30 nights, except in the lessor's own home.
    [L:1992:37 art. 20] «Los edificios o partes de los mismos destinados exclusivamente a viviendas» «La exención se extenderá a los garajes y anexos accesorios a las viviendas y los muebles, arrendados conjuntamente con aquéllos.»
    «El arrendador se obligue a la prestación de alguno de los servicios complementarios propios de la industria hotelera, tales como los de restaurante, limpieza, lavado de ropa u otros análogos.»
    «Su duración a favor de un mismo arrendatario no supere las 30 noches, excepto si se produce en el apartamento o vivienda arrendada en la que el arrendador tenga su residencia habitual, en cuyo caso estarán exentos.»
    «Los arrendamientos de edificios o parte de los mismos para ser subarrendados»
    «La constitución o transmisión de derechos reales de superficie.»
    [L:1992:37@2026-10-07 art. 20] «Los arrendamientos de apartamentos o viviendas amueblados cuando el arrendador se obligue a la prestación de alguno de los servicios complementarios propios de la industria hotelera»
    [RDL:2026:29 art. 7] «Con efectos desde el 1 de diciembre de 2026, se modifica el artículo 20.Uno.23.º, letra e´)» -/
def Letting.exempt (l : Letting) (day : Date) : Bool :=
  match l with
  | .farmLand | .home => true
  | .furnished hotel nights own => !hotel && (day < shortLetsFrom || decide (30 < nights) || own)
  | .landForBusiness | .forSubletting | .premises | .homeWithOption | .surfaceRight => false

/-- Rate of the letting: `none` if exempt.
    [L:1992:37 art. 91] «Se incluyen en este número los arrendamientos de apartamentos o viviendas amueblados a que se refiere el artículo 20.Uno.23.º, letra e’) de esta ley.» «Los arrendamientos con opción de compra de edificios o partes de los mismos destinados exclusivamente a viviendas» -/
def Letting.rate (l : Letting) (day : Date) : Option BasisPoints :=
  if l.exempt day then none else match l with
    | .furnished _ _ _ | .homeWithOption => some 1000
    | _ => some 2100

/-- A week in a holiday flat without services: free on 30 November 2026, 10 per cent the day after; 31 nights stay free. -/
theorem holiday_flat :
    (Letting.furnished false 7 false).rate ⟨2026, 11, 30⟩ = none ∧ (Letting.furnished false 7 false).rate ⟨2026, 12, 1⟩ = some 1000 ∧
    (Letting.furnished false 31 false).rate ⟨2026, 12, 1⟩ = none ∧ (Letting.furnished false 30 false).rate ⟨2026, 12, 1⟩ = some 1000 := by decide

/-- The exception for the lessor's own home stands only in the case of the short stay, so a host who lives in the home and promises cleaning or breakfast is taxed, and one who does not is free. Services decide, not the stay. -/
theorem host_with_breakfast (n : Nat) (d : Date) : (Letting.furnished true n true).exempt d = false ∧ (Letting.furnished false n true).exempt d = true := by
  simp [Letting.exempt]

/-! ## Health, teaching and care -/

/-- A service to persons. -/
inductive PersonalService where
  /-- Diagnosis, prevention or treatment by a doctor, nurse, psychologist, speech therapist or optician with an official diploma. -/
  | healthCare
  /-- By the same persons, but not for the diagnosis, prevention or treatment of disease. -/
  | otherByHealthProfessional
  | dentist
  | veterinary
  /-- Stay and care in a hospital or clinic, with meals, theatre and medicines used there; whether it is public or, if private, works at authorized or notified prices. Medicines to take away are not part of it. -/
  | hospital (publicOrRegulatedPrices : Bool)
  /-- By a school, university or centre authorized for it, public or private. -/
  | teachingByCentre
  /-- Private lessons by a natural person on a subject of the official curricula. `artistOrBusinessTariff`: the teacher must register under the business or artistic part of the tax on economic activities. -/
  | privateLesson (inCurricula artistOrBusinessTariff : Bool)
  | drivingSchoolAB
  /-- Room and board in a student residence. -/
  | studentResidence
  /-- Care of the old, disabled, children and the like by a public body or a private one of social character. -/
  | socialCare
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 20] «La exención comprende las prestaciones de asistencia médica, quirúrgica y sanitaria, relativas al diagnóstico, prevención y tratamiento de enfermedades» «Los servicios veterinarios.»
    «realizadas por entidades de Derecho público o por entidades o establecimientos privados en régimen de precios autorizados o comunicados» «La entrega de medicamentos para ser consumidos fuera de los establecimientos mencionados en el primer párrafo de este número.»
    «realizadas por Entidades de derecho público o entidades privadas autorizadas para el ejercicio de dichas actividades» «Las de alojamiento y alimentación prestadas por Colegios Mayores o Menores y residencias de estudiantes.»
    «Las efectuadas por escuelas de conductores de vehículos relativas a los permisos de conducción de vehículos terrestres de las clases A y B»
    «Las clases a título particular prestadas por personas físicas sobre materias incluidas en los planes de estudios de cualquiera de los niveles y grados del sistema educativo.»
    «aquéllas para cuya realización sea necesario darse de alta en las tarifas de actividades empresariales o artísticas del Impuesto sobre Actividades Económicas» «efectuadas por entidades de Derecho Público o entidades o establecimientos privados de carácter social» -/
def PersonalService.exempt : PersonalService → Bool
  | .healthCare | .dentist | .teachingByCentre | .socialCare => true
  | .hospital regulated => regulated
  | .privateLesson cur art => cur && !art
  | .otherByHealthProfessional | .veterinary | .drivingSchoolAB | .studentResidence => false

/-! ## Insurance and finance -/

/-- A service of an insurer, bank, broker or anybody else: the exemption looks at the operation, not at who does it. -/
inductive FinancialService where
  /-- Insurance, reinsurance, capitalisation. -/
  | insurance
  /-- Bringing the parties of an insurance together, finding customers included. -/
  | insuranceBrokerage
  /-- Deposit or account, with its payments for the depositor. -/
  | deposit
  /-- Loan or credit in money. -/
  | loan
  /-- Management of a loan, by who granted it at least in part, or by somebody else. -/
  | loanManagement (byLender : Bool)
  /-- What the agent bank does for the other lenders of a syndicated loan. -/
  | forOtherLenders
  | saleOfLoan
  /-- Surety, guarantee, letter of credit. -/
  | guarantee
  /-- Transfers, cheques, bills, cards. -/
  | paymentOrder
  /-- Collection of debts, bills or receipts for another. -/
  | debtCollection
  /-- Factoring: the money advanced, or the other services to the client. -/
  | factoring (advanceOfFunds : Bool)
  /-- Sale of shares and bonds, and services for it. -/
  | securities
  /-- Safe keeping and management of securities. -/
  | custodyOrManagement
  /-- Brokerage in the exempt financial operations. -/
  | financialBrokerage
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 20] «Las operaciones de seguro, reaseguro y capitalización.» «los servicios de mediación, incluyendo la captación de clientes, para la celebración del contrato entre las partes intervinientes en la realización de las anteriores operaciones, con independencia de la condición del empresario o profesional que los preste»
    «Los depósitos en efectivo en sus diversas formas» «La exención no se extiende a los servicios de gestión de cobro de créditos, letras de cambio, recibos y otros documentos. Tampoco se extiende la exención a los servicios prestados al cedente en el marco de los contratos de "factoring", con excepción de los de anticipo de fondos»
    «La concesión de créditos y préstamos en dinero, cualquiera que sea la forma en que se instrumente» «Las demás operaciones, incluida la gestión, relativas a préstamos o créditos efectuadas por quienes los concedieron en todo o en parte.» «La exención no alcanza a los servicios prestados a los demás prestamistas en los préstamos sindicados.»
    «La transmisión de préstamos o créditos.» «La prestación de fianzas, avales, cauciones y demás garantías reales o personales» «Las operaciones relativas a transferencias, giros, cheques, libranzas, pagarés, letras de cambio, tarjetas de pago o de crédito y otras órdenes de pago.»
    «Los servicios y operaciones, exceptuados el depósito y la gestión, relativos a acciones, participaciones en sociedades, obligaciones y demás valores» «La mediación en las operaciones exentas descritas en las letras anteriores de este número» -/
def FinancialService.exempt : FinancialService → Bool
  | .insurance | .insuranceBrokerage | .deposit | .loan | .saleOfLoan | .guarantee | .paymentOrder | .securities | .financialBrokerage => true
  | .loanManagement byLender => byLender
  | .factoring advance => advance
  | .forOtherLenders | .debtCollection | .custodyOrManagement => false

/-- The lender who manages his own loan charges no tax; the servicer to whom he hands the work does, though the work is the same. -/
theorem servicer_is_taxed : (FinancialService.loanManagement true).exempt = true ∧ (FinancialService.loanManagement false).exempt = false ∧ FinancialService.debtCollection.exempt = false := by decide

/-! ## Place of the operation -/

/-- Where somebody is established or lives, or a thing lies. Mainland and Balearic Islands are the territory of this tax. -/
inductive Region where
  | taxTerritory
  | canariesCeutaMelilla
  | otherMemberState
  | outsideUnion
  deriving DecidableEq, Repr

inductive Service where
  | general
  /-- Rights, publicity, advice, lawyers, audit, engineering, data, translation, insurance and finance, supply of staff, hire of movables other than vehicles. -/
  | intangible
  /-- Bound to land or a building: letting, building work, its architects, its management, brokers for it, hotels. -/
  | onImmovable (at_ : Region)
  /-- Restaurant and catering, not on board. -/
  | restaurant (at_ : Region)
  /-- Entrance to shows, fairs, matches and courses. -/
  | eventAccess (at_ : Region)
  /-- Work on a movable thing, or an expert's opinion on it. -/
  | workOnMovable (at_ : Region)
  /-- Hire of a vehicle for up to 30 days; where it is handed over. -/
  | shortVehicleHire (at_ : Region)
  deriving DecidableEq, Repr

/-- Place of a service by the general and special rules. A business customer counts as such if the service is for his business; his place is that of the seat or establishment that receives it.
    [L:1992:37 art. 69] «Cuando el destinatario sea un empresario o profesional que actúe como tal y radique en el citado territorio la sede de su actividad económica» «con independencia de dónde se encuentre establecido el prestador de los servicios y del lugar desde el que los preste»
    «Cuando el destinatario no sea un empresario o profesional actuando como tal, siempre que los servicios se presten por un empresario o profesional y la sede de su actividad económica o establecimiento permanente desde el que los preste» «esté establecido o tenga su domicilio o residencia habitual fuera de la Comunidad, salvo en el caso de que dicho
    destinatario esté establecido o tenga su domicilio o residencia habitual en las Islas Canarias, Ceuta o Melilla»
    [L:1992:37 art. 70] «Los relacionados con bienes inmuebles que radiquen en el citado territorio.» «Los restantes servicios de restauración y catering cuando se presten materialmente en el territorio de aplicación del Impuesto.»
    «siempre que su destinatario sea un empresario o profesional actuando como tal y dichas manifestaciones tengan lugar efectivamente en el citado territorio» «Los trabajos y las ejecuciones de obra realizados sobre bienes muebles corporales y los informes periciales, valoraciones y dictámenes relativos a dichos bienes.»
    «Los de arrendamiento a corto plazo cuando los medios de transporte se pongan efectivamente en posesión del destinatario en el citado territorio.» -/
def Service.place (s : Service) (customerIsBusiness : Bool) (supplier customer : Region) : Region :=
  match s with
  | .onImmovable a | .restaurant a | .eventAccess a | .shortVehicleHire a => a
  | .workOnMovable a => if customerIsBusiness then customer else a
  | .general => if customerIsBusiness then customer else supplier
  | .intangible => if customerIsBusiness || customer == .outsideUnion then customer else supplier

/-- Whether the service bears this tax. The use in Spain draws in the hire of vehicles, and intangible services to consumers, that would otherwise fall outside the Union.
    [L:1992:37 art. 70] «no se entiendan realizados en la Comunidad, Islas Canarias, Ceuta o Melilla, pero su utilización o explotación efectivas se realicen en dicho territorio» «Los enunciados en el apartado dos del artículo 69 de esta ley, cuyo destinatario no tenga la consideración de empresario o profesional actuando como tal.»
    «Los de arrendamiento de medios de transporte.» -/
def Service.inTaxTerritory (s : Service) (customerIsBusiness : Bool) (supplier customer : Region) (usedInTaxTerritory : Bool) : Bool :=
  match s.place customerIsBusiness supplier customer with
  | .taxTerritory => true
  | .outsideUnion => usedInTaxTerritory && (match s with
    | .intangible => !customerIsBusiness
    | .shortVehicleHire _ => true
    | _ => false)
  | _ => false

/-- A lawyer in Madrid: no Spanish tax on advice to a company in Paris, tax on advice to a consumer in Paris, none to a consumer in New York unless he uses it here, and tax in every case for advice bound to a house in Spain. -/
theorem madrid_lawyer (u : Bool) :
    Service.intangible.inTaxTerritory true .taxTerritory .otherMemberState u = false ∧ Service.intangible.inTaxTerritory false .taxTerritory .otherMemberState u = true ∧
    Service.intangible.inTaxTerritory false .taxTerritory .outsideUnion u = u ∧ (Service.onImmovable .taxTerritory).inTaxTerritory true .taxTerritory .otherMemberState u = true := by
  cases u <;> decide

/-- Between businesses the place of the supplier never matters. -/
theorem supplier_does_not_matter (s : Service) (a b c : Region) (u : Bool) : s.inTaxTerritory true a c u = s.inTaxTerritory true b c u := by
  cases s <;> simp [Service.inTaxTerritory, Service.place]

/-- Supply of goods, by what happens to them. -/
inductive GoodsSupply where
  /-- Not sent anywhere: where they are put at the disposal of the buyer. -/
  | notMoved (at_ : Region)
  /-- Sent to the buyer: where the way begins. -/
  | moved (from_ : Region)
  /-- Installed so that they cannot be moved: where the work ends. -/
  | installed (at_ : Region)
  | immovable (at_ : Region)
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 68] «Las entregas de bienes que no sean objeto de expedición o transporte, se entenderán realizadas en el territorio de aplicación del Impuesto cuando los bienes se pongan a disposición del adquirente en dicho territorio.» «cuando la expedición o transporte se inicien en el referido territorio»
    «cuando la instalación se ultime en el referido territorio y siempre que la instalación o montaje implique la inmovilización de los bienes entregados» «Las entregas de bienes inmuebles que radiquen en dicho territorio.» -/
def GoodsSupply.place : GoodsSupply → Region
  | .notMoved r | .moved r | .installed r | .immovable r => r

/-! ## Rates -/

/-- Goods and services with their rate as in force today. -/
inductive Supply where
  /-- Ordinary bread, bread flour, milk, cheese, eggs, fruit, vegetables, pulses, cereals, olive oil. -/
  | basicFood
  | otherFood
  /-- Alcoholic drinks, and soft drinks and juices with added sugar or sweeteners. -/
  | alcoholOrSweetenedDrink
  | tobacco
  | water
  /-- Book, newspaper or magazine, on paper or electronic, not mainly publicity, video or music. -/
  | book
  | medicineForHumans | medicineForAnimals
  /-- Pads, tampons, condoms and other contraceptives that are no medicines. -/
  | hygieneAndContraceptives
  /-- Home with up to two garages and annexes sold with it. -/
  | home
  /-- Subsidized home of the special regime or public promotion, or protected for good, sold by the developer. -/
  | protectedHome
  | premises
  /-- Third garage, or one sold apart. -/
  | extraGarage
  | passengerTransport
  /-- Hotel, camping, restaurant, food and drink for immediate use. -/
  | hospitality
  | culturalEvent | amateurSport | professionalSport
  | veterinaryService
  /-- Building contract made directly between developer and contractor for a building that is at least half homes. -/
  | buildingHomes
  /-- By a rule of 2026 it was 10 per cent for contracts up to 10 kW, at the latest until 30 June 2026; see `electricityRate`. -/
  | electricity
  /-- Gift of goods to a non-profit entity of Ley 49/2002 for its purposes. -/
  | giftToNonProfit
  | other
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 90] «El impuesto se exigirá al tipo del 21 por ciento, salvo lo dispuesto en el artículo siguiente.»
    [L:1992:37 art. 91] «Las bebidas alcohólicas.» «Las bebidas refrescantes, zumos y gaseosas con azúcares o edulcorantes añadidos.» «Los medicamentos de uso veterinario.»
    «Los edificios o partes de los mismos aptos para su utilización como viviendas, incluidas las plazas de garaje, con un máximo de dos unidades, y anexos en ellos situados que se transmitan conjuntamente.» «Los transportes de viajeros y sus equipajes.»
    «Los servicios de hostelería, acampamento y balneario, los de restaurantes» «conciertos, y a los demás espectáculos culturales en vivo» «Los espectáculos deportivos de carácter aficionado.»
    «consecuencia de contratos directamente formalizados entre el promotor y el contratista» «las edificaciones en las que al menos el 50 por ciento de la superficie construida se destine a dicha utilización»
    «Las frutas, verduras, hortalizas, legumbres, tubérculos y cereales, que tengan la condición de productos naturales» «Los aceites de oliva.» «Los libros, periódicos y revistas, incluso cuando tengan la consideración de servicios prestados por vía electrónica»
    «Los medicamentos de uso humano» «Las compresas, tampones, protegeslips, preservativos y otros anticonceptivos no medicinales.» «así como las viviendas protegidas sujetas a calificación permanente o indefinida, cuando las entregas se efectúen por sus promotores»
    «Se aplicará el tipo del 0 por ciento a las entregas de bienes realizadas en concepto de donativos a las entidades sin fines lucrativos» -/
def Supply.rate : Supply → BasisPoints
  | .basicFood | .book | .medicineForHumans | .hygieneAndContraceptives | .protectedHome => 400
  | .otherFood | .water | .medicineForAnimals | .home | .passengerTransport | .hospitality | .culturalEvent | .amateurSport | .buildingHomes => 1000
  | .giftToNonProfit => 0
  | .alcoholOrSweetenedDrink | .tobacco | .premises | .extraGarage | .professionalSport | .veterinaryService | .electricity | .other => 2100

/-- Electricity for a contract of small power or a severely vulnerable consumer, by the day of the tax. `endedInJune`: the rule stopped in June 2026 because the price index of April had not risen by more than 15 per cent.
    [L:1992:37 art. 90] «El tipo impositivo aplicable a cada operación será el vigente en el momento del devengo.»
    [RDL:2026:7 art. 42] «vigencia hasta el 30 de junio de 2026, se aplicará el tipo del 10 por ciento» «cuya potencia contratada (término fijo de potencia) sea inferior o igual a 10 kW» «dejará de aplicarse en el mes de junio»
    `none` before 30 April 2026, since when the article reads as quoted. -/
def electricityRate (favoured endedInJune : Bool) (day : Date) : Option BasisPoints :=
  if day < ⟨2026, 4, 30⟩ then none
  else some (if favoured && decide (day < (if endedInJune then ⟨2026, 6, 1⟩ else ⟨2026, 7, 1⟩)) then 1000 else Supply.electricity.rate)

/-- Repair and renewal of a home. -/
structure Repair where
  /-- The customer is a natural person who uses the home himself and not in a business. -/
  privateUser : Bool
  communityOfOwners : Bool
  /-- The home is let as a main home, whoever the lessor is; since 1 December 2026. -/
  letAsMainHome : Bool
  finished : Date
  started : Date
  materials : NatCents
  /-- Price without tax. -/
  price : NatCents
  /-- Paid by card, transfer, cheque to a name or into the account of the contractor. -/
  paidByBank : Bool
  deriving DecidableEq, Repr

/-- [L:1992:37 art. 91] «Que el destinatario sea persona física, no actúe como empresario o profesional y utilice la vivienda a que se refieren las obras para su uso particular.» «cuando su destinatario sea una comunidad de propietarios o cuando se trate de viviendas destinadas a su
    arrendamiento como vivienda habitual, cualquiera que sea la condición del arrendador» «mediante tarjeta de crédito o débito, transferencia bancaria, cheque nominativo o ingreso en cuentas en entidades de crédito» «haya concluido al menos dos años antes del inicio de estas
    últimas» «su coste no exceda del 40 por ciento de la base imponible de la operación»
    [L:1992:37@2026-10-07 art. 91] «también se comprenderán en este número las citadas ejecuciones de obra cuando su destinatario sea una comunidad de propietarios» -/
def Repair.rate (r : Repair) (day : Date) : BasisPoints :=
  if (r.privateUser || r.communityOfOwners || (r.letAsMainHome && decide (shortLetsFrom ≤ day))) && decide (r.finished.addYears 2 ≤ r.started) &&
     decide (100 * r.materials ≤ 40 * r.price) && r.paidByBank then 1000 else 2100

/-- Cash or one euro too much of materials brings the whole price to 21 per cent. -/
theorem kitchen :
    (⟨true, false, false, ⟨2010, 1, 1⟩, ⟨2026, 3, 1⟩, euros 4000, euros 10000, true⟩ : Repair).rate ⟨2026, 3, 20⟩ = 1000 ∧
    (⟨true, false, false, ⟨2010, 1, 1⟩, ⟨2026, 3, 1⟩, euros 4001, euros 10000, true⟩ : Repair).rate ⟨2026, 3, 20⟩ = 2100 ∧
    (⟨true, false, false, ⟨2010, 1, 1⟩, ⟨2026, 3, 1⟩, euros 4000, euros 10000, false⟩ : Repair).rate ⟨2026, 3, 20⟩ = 2100 := by decide

/-- Tax on a price without tax. -/
def tax (base : NatCents) (rate : BasisPoints) : NatCents := applyBpsHalfUp base rate

/-! ## When the tax falls due -/

/-- [L:1992:37 art. 75] «cuando tenga lugar su puesta a disposición del adquirente» «cuando los bienes que constituyan su objeto se pongan en posesión del adquirente» «en el momento en que resulte exigible la parte del precio que comprenda cada percepción»
    «se haya establecido con una periodicidad superior a un año natural, el devengo del Impuesto se producirá a 31 de diciembre de cada año» «en las operaciones sujetas a gravamen que originen pagos anticipados anteriores a la realización del hecho imponible el impuesto se devengará
    en el momento del cobro total o parcial del precio por los importes efectivamente percibidos» -/
inductive Timing where
  /-- Goods, or a service done at once: the day of delivery or performance; for a sale with reserved ownership the day of possession. -/
  | single (day : Date)
  /-- Lease or supply over time: the day on which the instalment is due, and whether instalments are agreed at most a calendar year apart. -/
  | continuing (due : Option Date) (withinAYear : Bool)
  deriving DecidableEq, Repr

/-- Day of the tax on a sum. A payment before it brings the day forward, for that sum. -/
def dueDay (t : Timing) (paid : Option Date) (year : Int) : Date :=
  let ordinary := match t with
    | .single d => d
    | .continuing (some d) true => d
    | .continuing _ _ => ⟨year, 12, 31⟩
  match paid with
  | some p => if p < ordinary then p else ordinary
  | none => ordinary

/-- A rent due and not paid bears the tax all the same. -/
theorem unpaid_rent (d : Date) (y : Int) : dueDay (.continuing (some d) true) none y = d := rfl

theorem deposit_first : dueDay (.single ⟨2026, 6, 1⟩) (some ⟨2026, 2, 1⟩) 2026 = ⟨2026, 2, 1⟩ ∧ dueDay (.single ⟨2026, 6, 1⟩) none 2026 = ⟨2026, 6, 1⟩ := by decide

/-! ## Who owes the tax -/

/-- A supply between two taxable persons. -/
inductive Trade where
  /-- By someone not established in Spain. `lettingOrBroker`: letting of immovables, or brokerage in it. -/
  | fromAbroad (lettingOrBroker : Bool)
  | scrap | goldOrSilver
  /-- Sale of an immovable: in insolvency proceedings, with waiver of the exemption, or in execution of a security, also if given for the debt. -/
  | immovableInInsolvency | immovableWithWaiver | immovableForSecuredDebt
  | immovableOther
  /-- Building work, or staff for it, from a contract between developer and contractor to develop land or to build or renovate; and down the chain of subcontractors. -/
  | buildingWork
  /-- Repair that is neither building nor renovation. -/
  | plainRepair
  /-- Mobile phones, consoles, laptops, tablets: to a reseller, and the total of the invoice without tax. -/
  | devices (toReseller : Bool) (total : NatCents)
  | other
  deriving DecidableEq, Repr

inductive Debtor where
  | supplier | customer
  deriving DecidableEq, Repr

/-- Who owes the tax. `customerTaxable`: the customer acts as a business, established in Spain in the case of a supplier from abroad; a private customer never owes it.
    [L:1992:37 art. 84] «Los empresarios o profesionales para quienes se realicen las operaciones sujetas al Impuesto en los supuestos que se indican a continuación» «Cuando se trate de prestaciones de servicios de arrendamientos de bienes inmuebles que estén sujetas y no exentas del
    Impuesto.» «Las entregas efectuadas como consecuencia de un proceso concursal.» «en las que el sujeto pasivo hubiera renunciado a la exención» «Las entregas efectuadas en ejecución de la garantía constituida sobre los bienes inmuebles»
    «consecuencia de contratos directamente formalizados entre el promotor y el contratista que tengan por objeto la urbanización de terrenos o la construcción o rehabilitación de edificaciones» «cuando los destinatarios de las operaciones sean a su vez el contratista principal u
    otros subcontratistas» «exceda de 10.000 euros, excluido el Impuesto sobre el Valor Añadido» -/
def debtor (t : Trade) (customerTaxable : Bool) : Debtor :=
  if !customerTaxable then .supplier
  else match t with
    | .fromAbroad letting => if letting then .supplier else .customer
    | .scrap | .goldOrSilver | .immovableInInsolvency | .immovableWithWaiver | .immovableForSecuredDebt | .buildingWork => .customer
    | .devices reseller total => if reseller || decide (euros 10000 < total) then .customer else .supplier
    | .immovableOther | .plainRepair | .other => .supplier

/-- A company in Spain that buys advice, software or publicity from a supplier abroad owes the tax itself: the place is here and the debtor is the customer. -/
theorem service_from_abroad (supplier : Region) :
    Service.intangible.inTaxTerritory true supplier .taxTerritory false = true ∧ debtor (.fromAbroad false) true = .customer := ⟨rfl, rfl⟩

/-- Whoever waives the exemption does not charge the tax: the buyer declares it and deducts it in the same return. -/
theorem waiver_reverses : debtor .immovableWithWaiver true = .customer ∧ debtor .immovableWithWaiver false = .supplier := by decide

/-- A person who builds a house for himself is charged the tax by the builder; a developer declares it himself. -/
theorem building_for_oneself : debtor .buildingWork false = .supplier ∧ debtor .buildingWork true = .customer := by decide

/-- In the cases of land, buildings, building work and devices the customer has to tell the supplier in time that he acts as a business. -/
def mustTellBefore : Trade → Bool
  | .immovableWithWaiver | .immovableForSecuredDebt | .buildingWork | .devices _ _ => true
  | _ => false

/-- [RD:1992:1624 art. 24-quater] «Las comunicaciones a que se refieren los apartados anteriores deberán efectuarse con carácter previo o simultáneo a la adquisición de los bienes o servicios» -/
def toldInTime (t : Trade) (told supply : Date) : Bool := !mustTellBefore t || decide (told ≤ supply)

end SpanishLaw.Tax.ValueAddedTax
