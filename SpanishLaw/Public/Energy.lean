import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# Supply of electricity and gas: contract, permanence, errors in bills, social discount, cutting off, own generation

*Ley del Sector Eléctrico* 24/2013, the *Reglamento general de suministro* of Real Decreto 88/2026, Real Decreto 897/2017 (*bono social*), Real Decreto 244/2019 (own consumption), Real Decreto 1955/2000 and, for gas, Ley 34/1998 and Real Decreto 1434/2002.
The regulated prices themselves are published values and an input. Consumer rules on withdrawal and unfair terms are in the consumer modules and apply besides.

COVERS L:2013:24 9, 44, 45-bis, 46, 52, 59, 67
COVERS RD:2026:88 6, 13, 18, 28, 31-32, 36, 45-47, 49, 51-53, df-9
COVERS RD:2017:897 3, 5-6, 9, 11, 18-20
COVERS RDL:2026:7 1
COVERS RDL:2025:1 83
COVERS RDL:2021:8 4
COVERS RD:2019:244 3-4, 8, 14, 16-18
COVERS RD:2000:1955 87
COVERS L:1998:34 57-bis, 81, 88
COVERS RD:2002:1434 55, 57
LEFT OUT RD:2019:244 4: annex I with the form of the shares, whose text is not among the sources
LEFT OUT RD:2019:244 16-18: reactive energy, meters, contracts apart for the auxiliary services, prices of tolls and charges
LEFT OUT L:2013:24 9: registers and regulations on own consumption
LEFT OUT L:2013:24 44: wholesale and technical rights
LEFT OUT L:2013:24 46: duties towards the authorities
LEFT OUT L:2013:24 52: public authorities as customers, surcharges on essential services
LEFT OUT L:2013:24 67: criteria for the amount
LEFT OUT RD:2026:88 6, 13: wholesale trade, aggregators, data files
LEFT OUT RD:2026:88 18: collective change
LEFT OUT RD:2026:88 28: recharging of vehicles, other durations set by special rules
LEFT OUT RD:2026:88 32: distributor who was not told
LEFT OUT RD:2026:88 45: periods of billing agreed in the free market
LEFT OUT RD:2026:88 51: annulment before the change is made, data protection
LEFT OUT RD:2026:88 53: homes of barracks and other parts not essential
LEFT OUT RD:2026:88 df-9: aggregators and temporary changes of power
LEFT OUT RD:2017:897 3: proof by order of the minister
LEFT OUT RD:2017:897 5: revision of old installations
LEFT OUT RD:2017:897 9: accounts of the financing
LEFT OUT RD:2017:897 19: lists sent to the communities
LEFT OUT RD:2019:244 3: definitions other than nearness
LEFT OUT RD:2019:244 4: form with shared surplus, manager of the group
LEFT OUT RD:2019:244 8: contracts of access and their correction
LEFT OUT RDL:2026:7 1: settlement among the firms
LEFT OUT RDL:2021:8 4: papers of the customer who does not hold the contract, data protection
LEFT OUT RD:2000:1955 87: civil and criminal claims
LEFT OUT L:1998:34 81: form of publication of prices
LEFT OUT L:1998:34 88: works on the network, authorities as customers
LEFT OUT RD:2002:1434 55: end of the contract of the qualified customer
-/

namespace SpanishLaw.Public.Energy

open SpanishLaw.Core

/-! ## Concluding the contract -/

/-- Who began the contact, for a natural person.
    [RD:2026:88 art. 13] «no podrá realizar publicidad ni prácticas de contratación no solicitadas por el usuario por vía telefónica, salvo que exista una petición expresa, inequívoca e informada y para una finalidad específica por parte del consumidor o la llamada sea originada por su propia iniciativa, sin perjuicio del interés legítimo»
    [L:2013:24 art. 46] «Las comercializadoras eléctricas no podrán realizar prácticas de contratación en los domicilios de los clientes de forma directa, salvo que exista una petición expresa por parte del cliente y a propia iniciativa para establecer la cita.» «no podrán realizar publicidad no solicitada en visitas domiciliarias sobre sus productos, excepto en el caso de que el destinatario haya solicitado por iniciativa propia recibir información»
    [L:1998:34 art. 81] «Los comercializadores de gas natural no podrán realizar prácticas de contratación en los domicilios de los clientes de forma directa, salvo que exista una petición expresa por parte del cliente» «excepto en el caso de que el destinatario haya solicitado por iniciativa propia recibir información sobre el servicio» -/
inductive Contact where
  | visit (askedFor : Bool)
  /-- `legitimateInterest`: the case of the circular on calls to customers, assessed outside. -/
  | call (askedFor legitimateInterest : Bool)
  | shopOrWeb
  deriving DecidableEq, Repr

inductive Fuel where
  | electricity | gas
  deriving DecidableEq, Repr

/-- True when a rule of the sector forbids the approach. A forbidden approach is an infringement; none of these texts says that the contract is void for it. -/
def Contact.forbidden : Contact → Fuel → Bool
  | .visit asked, _ => !asked
  | .call asked interest, .electricity => !asked && !interest
  | .call _ _, .gas => false
  | .shopOrWeb, _ => false

/-- The ban on sales calls stands in the regulation on electricity only, from 12 June 2026; the rules on gas speak of visits. For gas the general rules on calls (telecommunications, consumers) are left. -/
theorem gas_calls_not_in_sector_rules : (Contact.call false false).forbidden .electricity = true ∧ (Contact.call false false).forbidden .gas = false ∧ (Contact.visit false).forbidden .gas = true := by decide

/-- What a free-market dealer must have before the contract binds the customer.
    [RD:2026:88 art. 6] «será obligatorio recabar el consentimiento expreso del consumidor para la celebración del contrato específico» [RD:2026:88 art. 28] «El comercializador deberá remitir al consumidor, antes de la formalización del contrato de suministro, un documento resumen separado del contrato»
    [RD:2017:897 art. 5] «que deberá ser firmado por el consumidor como requisito necesario para la válida suscripción del nuevo contrato» -/
structure Conclusion where
  expressConsent : Bool
  summarySentBefore : Bool
  hasSocialDiscount : Bool
  signedWaiverOfDiscount : Bool
  deriving DecidableEq, Repr

/-- Valid: consent, and the signed waiver where the customer had the social discount. The regulation makes consent obligatory without naming the consequence; the waiver it calls a condition of validity. The missing summary has no consequence for the contract in the text. -/
def Conclusion.valid (c : Conclusion) : Bool := c.expressConsent && (!c.hasSocialDiscount || c.signedWaiverOfDiscount)

theorem no_waiver_no_contract (c : Conclusion) (h : c.hasSocialDiscount = true) (k : c.signedWaiverOfDiscount = false) : c.valid = false := by simp [Conclusion.valid, h, k]

/-- What can be charged after a change that the customer never asked for: nothing; the new dealer bears the cost of going back.
    [RD:2026:88 art. 18] «En ningún caso se podrá reclamar al consumidor pago alguno por el suministro no solicitado ni por los servicios adicionales asociados al mismo» «El consentimiento del consumidor se reflejará en un soporte de naturaleza duradera y se almacenará al menos durante cinco años.»
    [RD:2026:88 art. 51] «El comercializador entrante correrá con los gastos ocasionados por el cambio de comercializador erróneo hasta el momento en el que se reponga el suministro con el comercializador saliente.» -/
def dueForSupply (consentProved : Bool) (bill : Nat) : Nat := if consentProved then bill else 0

/-- Change of dealer: at most ten working days from the contract, five more for complex works on site. [RD:2026:88 art. 18] «en el plazo máximo de diez días hábiles a partir de la fecha de formalización del contrato» «podrá ampliarse cinco días hábiles» The final account comes within 42 days, for gas six weeks. [L:2013:24 art. 44] «en el plazo de 42 días como máximo» [L:1998:34 art. 57-bis] «en el plazo máximo de seis semanas a partir de la fecha del cambio de suministrador» -/
def changeDays (complexWorks : Bool) : Nat := if complexWorks then 15 else 10

def finalAccountBy (changed : Date) : Date := changed.addDays 42

/-! ## Permanence and changes -/

/-- Customer and contract, for the question whether leaving costs anything.
    [RD:2026:88 art. 28] «Con carácter general, la duración del contrato de suministro con un comercializador, que se formalizará por escrito, será anual y se prorrogará tácitamente por plazos iguales» «El contrato y sus prórrogas podrán ser rescindidos por el consumidor persona física acogido al segmento tarifario 2.0TD en cualquier momento, sin que proceda cargo alguno en concepto de penalización por rescisión de contrato, salvo exclusivamente en el caso de los contratos a precio fijo antes de la primera prórroga anual del contrato.»
    «no podrán exceder el 5% de la energía estimada pendiente de suministro» «La carga de la prueba de la pérdida económica directa del comercializador recaerá siempre sobre el mismo.» «Para los contratos formalizados por los restantes consumidores, se atenderá a lo que se acuerde libremente entre las partes.»
    In force from 12 June 2026: [RD:2026:88 art. df-9] «surtirán efectos cuatro meses después de la entrada en vigor» -/
structure Leaving where
  /-- Natural person on the tariff 2.0TD (small power). -/
  smallNaturalPerson : Bool
  fixedPrice : Bool
  beforeFirstExtension : Bool
  /-- Loss that the dealer proves, cents. -/
  provedLoss : Nat
  /-- Price of the energy estimated as still to be supplied, cents. -/
  pendingEnergy : Nat
  /-- He goes over to the regulated price, proves that he is a vulnerable customer, and the parameters of the access contract stay the same.
      [RD:2026:88 art. 28] «acreditando los requisitos para ser considerado vulnerable, siempre que no se modifiquen los parámetros recogidos en el contrato de acceso de terceros a la red, se llevará a cabo sin ningún tipo de penalización ni coste adicional para el consumidor. En estos casos, tampoco resultará de aplicación penalización alguna o permanencia asociada a los servicios adicionales contratados junto al suministro.» -/
  toRegulatedAsVulnerable : Bool
  /-- He leaves on notice of a change of the conditions. -/
  onNoticeOfChange : Bool
  deriving DecidableEq, Repr

/-- Highest penalty that can be claimed, given the clause of the contract. -/
def penalty (l : Leaving) (agreed : Nat) : Nat :=
  if l.toRegulatedAsVulnerable || l.onNoticeOfChange then 0
  else if l.smallNaturalPerson then
    (if l.fixedPrice && l.beforeFirstExtension then min agreed (min l.provedLoss (l.pendingEnergy * 5 / 100)) else 0)
  else agreed

/-- A household with a variable price can leave any day for nothing, whatever the contract says. -/
theorem variable_price_no_penalty (l : Leaving) (a : Nat) (h : l.smallNaturalPerson = true) (k : l.fixedPrice = false) : penalty l a = 0 := by simp [penalty, h, k]

/-- For a household never more than five per cent. -/
theorem five_per_cent (l : Leaving) (a : Nat) (h : l.smallNaturalPerson = true) : penalty l a ≤ l.pendingEnergy * 5 / 100 := by
  unfold penalty; rw [h]; repeat' split
  all_goals first | omega | simp_all

theorem penalty_example : penalty ⟨true, true, true, 9000, 60000, false, false⟩ 15000 = 3000 ∧ penalty ⟨true, true, false, 9000, 60000, false, false⟩ 15000 = 0 := by decide

/-- What the dealer wants to change. -/
inductive DealerChange where
  /-- New conditions. `termEnded`: they begin only when the term of the contract or of its extension has ended. -/
  | newConditions (termEnded toldOfRightToLeave : Bool)
  /-- Revision of the price by the parameters and formulas that the contract itself contains; `comparison` of old and new prices and yearly cost. -/
  | revisionByFormula (inContract comparison : Bool)
  deriving DecidableEq, Repr

/-- Changes by the dealer: never one-sided before the term has ended, whatever the kind of price; a month's notice in writing apart from the bill, with the right to leave free of charge. Within the term only a revision by the formula of the contract, and none at a fixed price.
    [L:2013:24 art. 44] «con al menos un mes de antelación, por escrito y de manera separada a su factura, de cualquier intención de modificar las condiciones del contrato que se pueda producir una vez transcurrido el plazo de vencimiento o sus prórrogas y ser informados de su derecho a rescindir el contrato sin coste alguno cuando reciban el aviso» «no resultarán de aplicación en caso de contratos a precio fijo» «deberán incluir una comparativa de los precios aplicados antes y después de la revisión, así como una estimación del coste anual del suministro»
    [L:2013:24 art. 46] «En el caso de contratos a precio fijo, no podrán modificar unilateralmente las condiciones contractuales o rescindir el contrato antes de su vencimiento.» For every contract, from 12 June 2026: [RD:2026:88 art. 13] «No modificar unilateralmente las condiciones contractuales o resolver el contrato antes de su vencimiento.»
    Gas has the same two notices, without the comparison: [L:1998:34 art. 57-bis] «de cualquier intención de modificar las condiciones del contrato que se pueda producir una vez transcurrido el plazo de vencimiento del contrato o de sus prórrogas» -/
def changeAllowed (fuel : Fuel) (c : DealerChange) (fixedPriceRunning writtenApartFromBill : Bool) (notice from_ : Date) : Bool :=
  writtenApartFromBill && decide (civilExpiry notice (.months 1) ≤ from_) &&
  match c with
  | .newConditions termEnded told => termEnded && told
  | .revisionByFormula inContract comparison => !fixedPriceRunning && inContract && (comparison || fuel == .gas)

/-- New conditions within the running term are not allowed even with notice, and even at a variable price. -/
theorem no_new_conditions_within_term (f : Fuel) (told fixed w : Bool) (a b : Date) : changeAllowed f (.newConditions false told) fixed w a b = false := by simp [changeAllowed]

/-- Services sold with the supply (maintenance and the like) end with it. [RD:2026:88 art. 32] «deberán ser rescindidos a la vez que el suministro de electricidad, salvo que el consumidor indique expresamente lo contrario» The guarantees that dealers give to the operator of the system cannot be passed on to the customer. [RD:2026:88 art. 36] «En ningún caso el distribuidor y/o el comercializador podrá exigir o repercutir al consumidor cantidad alguna por el depósito de garantías definido en el primer apartado de este artículo.» -/
def extraServiceGoesOn (customerSaidSo : Bool) : Bool := customerSaidSo

/-- New user of the same home with a just title, such as a tenant: a contract at the regulated price passes to his name without fee, and he does not take over the debts of the first customer.
    [RD:2026:88 art. 31] «Para la subrogación en derechos y obligaciones de un contrato de suministro a Precio Voluntario para el Pequeño Consumidor» «dicha aceptación no implicará asumir las obligaciones de pago que pudiera tener el consumidor inicial» «La empresa comercializadora no percibirá cantidad alguna por la expedición de los nuevos contratos» «No obstante lo anterior, en ningún caso se traspasará el derecho a percibir el bono social»
    `none`: free market, on which the article is silent. -/
def oldDebtForNewUser (regulatedPrice : Bool) : Option Nat := if regulatedPrice then some 0 else none

/-! ## Errors in the bill -/

/-- Too little was billed for `months` months: the customer may pay in as many monthly parts, and nothing older than a year is claimed. Amounts per month, cents.
    [RD:2026:88 art. 45] «la diferencia a efectos de pago podrá ser prorrateada en tantas facturas mensuales como meses transcurrieron desde el error, sin que pueda exceder el aplazamiento ni el periodo a rectificar de un año» -/
def underbilled (monthly months : Nat) : Nat := monthly * min months 12

/-- Too much was billed: all of it at once, with the legal interest plus 1.5 points, `bps` the legal rate in basis points, `days` since payment.
    [RD:2026:88 art. 45] «deberán devolverse todas las cantidades indebidamente facturadas en la primera facturación siguiente, sin que pueda producirse fraccionamiento» «el tipo de interés legal del dinero más 150 puntos básicos» -/
def overbilled (amount bps days : Nat) : Nat := amount + amount * (bps + 150) * days / (10000 * 365)

theorem one_year_back (m n : Nat) (h : 12 ≤ n) : underbilled m n = m * 12 := by simp [underbilled, Nat.min_eq_right h]

/-! ## The social discount -/

/-- Household on the regulated price in its usual home. `indicator`: the yearly IPREM of fourteen payments in cents. -/
structure Household where
  regulatedPriceAtHome : Bool
  income : Nat
  adults : Nat
  minors : Nat
  /-- Disability of 33 %, violence against women, terrorism, dependency II or III, single parent, dependence on electric devices. -/
  specialCircumstance : Bool
  largeFamily : Bool
  /-- All earners have the minimum pension and at most 500 euros besides. -/
  minimumPensioners : Bool
  minimumIncomeBenefit : Bool
  deriving DecidableEq, Repr

/-- Threshold in tenths of the indicator.
    [RD:2017:897 art. 3] «igual o inferior a 1,5 veces el Indicador Público de Renta de Efectos Múltiples (IPREM) de 14 pagas» «se incrementará en 0,3 por cada miembro adicional mayor de edad que conforme la unidad de convivencia y 0,5 por cada menor de edad de la unidad de convivencia» «se incrementarán, en cada caso, en 1 siempre que se acredite alguna de las siguientes circunstancias especiales» -/
def Household.tenths (h : Household) : Nat := 15 + 3 * (h.adults - 1) + 5 * h.minors + (if h.specialCircumstance then 10 else 0)

/-- [RD:2017:897 art. 3] «Estar en posesión del título de familia numerosa.» «Que el consumidor o algún miembro de su unidad de convivencia sea beneficiario del Ingreso Mínimo Vital» «y no perciban otros ingresos cuya cuantía agregada anual supere los 500 euros» -/
def Household.vulnerable (h : Household) (indicator : Nat) : Bool :=
  h.regulatedPriceAtHome && (decide (10 * h.income ≤ h.tenths * indicator) || h.largeFamily || h.minimumPensioners || h.minimumIncomeBenefit)

/-- [RD:2017:897 art. 3] «tenga una renta anual inferior o igual al 50 % del umbral que corresponda» «tenga una renta anual inferior o igual a una vez el IPREM a 14 pagas, en el caso de que se encuentre en la situación del apartado 2.c), o dos veces el mismo en el caso de que se encuentre en la situación del apartado 2.b)» -/
def Household.severe (h : Household) (indicator : Nat) : Bool :=
  h.vulnerable indicator && (decide (20 * h.income ≤ h.tenths * indicator) || (h.minimumPensioners && decide (h.income ≤ indicator)) || (h.largeFamily && decide (h.income ≤ 2 * indicator)))

/-- Discount in basis points for supply on `day`, up to a limit of energy. The regular figures are 35 and 50 per cent; for 2026 and January 2027 a decree-law sets higher ones. `none`: days before 2026, which had figures of their own.
    [RD:2017:897 art. 6] «un descuento del 35 por ciento en todos los términos que componen el PVPC. En el caso del consumidor vulnerable severo, el descuento será del 50 por ciento.»
    [RDL:2026:7 art. 1] «en el período comprendido entre el 1 de enero de 2026 y el 31 de enero de 2027» «El descuento correspondiente al consumidor vulnerable será del 42,5 por ciento. En el caso del consumidor vulnerable severo, el descuento será del 57,5 por ciento.» -/
def Household.discount (h : Household) (indicator : Nat) (day : Date) : Option Nat :=
  if day < ⟨2026, 1, 1⟩ then none
  else
    let raised := decide (day ≤ ⟨2027, 1, 31⟩)
    some (if h.severe indicator then (if raised then 5750 else 5000) else if h.vulnerable indicator then (if raised then 4250 else 3500) else 0)

/-- A large family is vulnerable at any income: the text asks for the title and nothing else. -/
theorem large_family_any_income (h : Household) (n : Nat) (r : h.regulatedPriceAtHome = true) (k : h.largeFamily = true) : h.vulnerable n = true := by simp [Household.vulnerable, r, k]

/-- Whoever leaves the regulated price loses the discount. -/
theorem free_market_no_discount (h : Household) (n : Nat) (k : h.regulatedPriceAtHome = false) : h.discount n ⟨2027, 2, 1⟩ = some 0 := by
  have s : h.severe n = false := by simp [Household.severe, Household.vulnerable, k]
  have v : h.vulnerable n = false := by simp [Household.vulnerable, k]
  unfold Household.discount; rw [s, v]; decide

/-- The higher figures end with January 2027: a single person without income. -/
theorem discount_falls : (⟨true, 0, 1, 0, false, false, false, false⟩ : Household).discount 840000 ⟨2027, 1, 31⟩ = some 5750 ∧ (⟨true, 0, 1, 0, false, false, false, false⟩ : Household).discount 840000 ⟨2027, 2, 1⟩ = some 5000 := by decide

/-- It runs two years and then is checked again; for large families as long as the title. A loss of the conditions must be told within a month.
    [RD:2017:897 art. 9] «El bono social se aplicará durante el plazo de dos años, salvo que con anterioridad se produzca la pérdida de alguna de las condiciones» «se extenderá al periodo en que se encuentre vigente el correspondiente título de familia numerosa» [RD:2017:897 art. 11] «en el plazo máximo de un mes desde que se produjera el cambio» -/
def discountUntil (from_ : Date) (titleOfLargeFamilyUntil : Option Date) : Date := titleOfLargeFamilyUntil.getD (from_.addYears 2)

/-! ## Cutting off -/

/-- Customers. Free-market contracts above 10 kW and businesses in the free market follow the contract. -/
inductive Customer where
  /-- Regulated price, or a natural person at home up to 10 kW. -/
  | household
  /-- With social discount. -/
  | householdWithDiscount
  /-- Natural person at home above 10 kW: contract, but a month's notice at least. -/
  | homeAboveTenKilowatt
  /-- Not at the regulated price. -/
  | business
  deriving DecidableEq, Repr

/-- Supplies that can never be cut off for debt. The essential ones must have been declared such by the region or the municipality: [RD:2026:88 art. 53] «La comunidades autónomas y las entidades locales, en el ámbito de sus competencias, podrán declarar la esencialidad de los suministros recogidos en el apartado anterior.»
    [L:2013:24 art. 52] «el suministro de energía eléctrica es imprescindible para la alimentación de un equipo médico que resulte indispensable para mantener con vida a una persona» «En ningún caso podrá suspenderse el suministro de energía eléctrica a aquellas instalaciones cuyos servicios hayan sido declarados como esenciales» «haya al menos un menor de dieciséis (16) años»
    [RD:2026:88 art. 53] «Hospitales.» «En ningún caso podrá suspenderse el suministro»
    [RD:2017:897 art. 20] «asuma al menos el 50 por ciento del importe de su factura a PVPC previo a la aplicación del descuento por bono social, y el pago sea efectuado y acreditado» «en la que haya al menos un menor de 16 años, o cuando el consumidor beneficiario del bono social o alguno de los miembros de la unidad familiar a la que pertenezca se encuentre en situación de dependencia reconocida de grado II o III, o tenga una discapacidad reconocida igual o superior al 33 %» -/
structure Protection where
  /-- Device that keeps a person alive in the home, with the paper of a doctor, and declared essential. -/
  lifeSupportDevice : Bool
  /-- Social services pay at least half of the bill of a severely vulnerable customer, in time. -/
  socialServicesPayHalf : Bool
  minorDependentOrDisabledInHome : Bool
  /-- Certificate of the social services on the vulnerability. -/
  certified : Bool
  /-- Hospital, water, prison and the like, declared essential. -/
  publicEssentialService : Bool
  /-- Lives there without holding the contract, but meets the conditions of the vulnerable customer, certified by the social services or a social mediator. -/
  vulnerableWithoutContract : Bool
  deriving DecidableEq, Repr

def Protection.neverCut (p : Protection) (c : Customer) : Bool :=
  (p.lifeSupportDevice && c != .business) || p.publicEssentialService || (c == .householdWithDiscount && (p.socialServicesPayHalf || (p.minorDependentOrDisabledInHome && p.certified)))

/-- A child in the home does not protect by itself: the household must have the social discount already. -/
theorem child_without_discount_not_enough : (⟨false, false, true, true, false, false⟩ : Protection).neverCut .household = false ∧ (⟨false, false, true, true, false, false⟩ : Protection).neverCut .householdWithDiscount = true := by decide

/-- Until 31 January 2027 no vulnerable customer can be cut off from electricity, gas or water, and that time does not count in the periods between demand and cut-off.
    [RDL:2021:8 art. 4] «no podrá suspenderse el suministro de energía eléctrica, gas natural y agua a aquellos consumidores en los que concurra la condición de consumidor vulnerable, vulnerable severo o en riesgo de exclusión social» «el periodo durante el que esté en vigor esta medida no computará a efectos de los plazos comprendidos entre el requerimiento fehaciente del pago y la suspensión del suministro por impago» «También será de aplicación la prohibición de la suspensión de suministro descrita en el apartado 1 a aquellos consumidores que, no pudiendo acreditar la titularidad del contrato de suministro, cumplan con los requisitos»
    [RDL:2025:1 art. 83] «se aplicará desde 1 de enero de 2026 hasta el 31 de enero de 2027» -/
def banUntil : Date := ⟨2027, 1, 31⟩

/-- Day from which the periods run for a vulnerable customer; for demands served from 1 January 2026. -/
def clockStart (served : Date) : Date := if served < banUntil then banUntil else served

/-- Last day before which the dealer cannot ask for the cut-off, from the day on which the first formal demand was served (or the second was sent, if the first failed). For customers with the discount: four months, then six months of minimum supply. `agreed`: the day by the clause on cutting off in the contract; `none` for a contract without such a clause.
    [L:2013:24 art. 52] «El suministro de energía eléctrica a los consumidores podrá suspenderse cuando conste dicha posibilidad en el contrato de suministro o de acceso»
    [RD:2017:897 art. 19] «cuando hayan transcurrido dos meses desde que la empresa tenga constancia de la notificación del primer requerimiento de pago» «cuando hayan transcurrido cuatro meses desde que la empresa tenga constancia de la notificación del primer requerimiento de pago» «Finalizado el periodo de aplicación del suministro mínimo vital, la empresa comercializadora podrá solicitar» «La potencia límite asociada al suministro mínimo vital se establece en 3,5 kW»
    [L:2013:24 art. 45-bis] «durante un periodo de seis meses en los que el suministro no podrá ser interrumpido» «En ningún caso podrá iniciarse el procedimiento de suspensión de un punto de suministro cuyo titular sea un consumidor vulnerable en el periodo durante cual resulte de aplicación el suministro mínimo vital»
    [RD:2026:88 art. 46] «se regirá por lo dispuesto en el capítulo VI del Real Decreto 897/2017» [RD:2026:88 art. 47] «estará sujeta a las condiciones de garantía y suspensión del suministro que se hubieran pactado entre las partes, debiendo establecerse un preaviso de al menos un mes en caso de que el consumidor sea persona física en su vivienda habitual» -/
def noCutBefore (c : Customer) (demandServed : Date) (agreed : Option Date) : Option Date :=
  match c with
  | .household => some (civilExpiry demandServed (.months 2))
  | .householdWithDiscount => some (civilExpiry (civilExpiry (clockStart demandServed) (.months 4)) (.months 6))
  | .homeAboveTenKilowatt => let least := civilExpiry demandServed (.months 1)
    agreed.map fun day => if day < least then least else day
  | .business => agreed

/-- The rest of the course: the six months of minimum supply really given (`minimumSupplyFrom`), [L:2013:24 art. 45-bis] «o si este no ha sido previamente ha aplicado»; a second demand fifteen working days before, with the exact day; and no cut on a holiday, on a day without service, or on the eve of one.
    [RD:2017:897 art. 19] «Con una antelación de quince días hábiles a la finalización del plazo establecido para el inicio del procedimiento de suspensión, la empresa comercializadora volverá a requerir fehacientemente el pago» «incluirá la fecha concreta a partir de la cual el suministro de electricidad podrá ser suspendido» «No se podrá señalar como día para la interrupción un día festivo ni aquéllos en que, por cualquier motivo, no exista servicio de atención al cliente tanto comercial como técnico a efectos de la reposición del suministro de electricidad, como tampoco la víspera»
    `complaintPending`: a consumer has complained about the very debt and has no reasoned answer yet. [L:2025:10 art. 4] «no podrá suspenderse la prestación del servicio por parte del empresario con posterioridad a la presentación de la reclamación si la reclamación está directamente relacionada con el motivo de la pretendida suspensión» The two exceptions are to be answered before this input is set: «salvo que el mantenimiento del servicio pudiera afectar a la seguridad de las personas o de las cosas» «salvo en los casos en los que así lo determine la normativa sectorial que resulte de aplicación» -/
def cutLawful (p : Protection) (c : Customer) (served : Date) (agreed minimumSupplyFrom : Option Date) (lastDemandWithDay complaintPending holidayOrNoService eveOfSuch : Bool) (day : Date) : Bool :=
  if p.neverCut c || complaintPending || holidayOrNoService || eveOfSuch then false
  else if (c == .householdWithDiscount || p.vulnerableWithoutContract) && decide (day ≤ banUntil) then false
  else
    let formal := match c with
      | .household => lastDemandWithDay
      | .householdWithDiscount => lastDemandWithDay && minimumSupplyFrom.any fun s => decide (civilExpiry s (.months 6) < day)
      | _ => true
    match noCutBefore c served agreed with
    | some d => formal && decide (d < day)
    | none => false

/-- Demand served on 1 September 2026: the plain household can be cut off from 2 November. With the discount the time runs only from February 2027: minimum supply from 1 June, cut-off not before December. -/
theorem cut_example :
    cutLawful ⟨false, false, false, false, false, false⟩ .household ⟨2026, 9, 1⟩ none none true false false false ⟨2026, 11, 1⟩ = false ∧
    cutLawful ⟨false, false, false, false, false, false⟩ .household ⟨2026, 9, 1⟩ none none true false false false ⟨2026, 11, 3⟩ = true ∧
    cutLawful ⟨false, false, false, false, false, false⟩ .householdWithDiscount ⟨2026, 9, 1⟩ none (some ⟨2027, 6, 1⟩) true false false false ⟨2027, 12, 1⟩ = false ∧
    cutLawful ⟨false, false, false, false, false, false⟩ .householdWithDiscount ⟨2026, 9, 1⟩ none (some ⟨2027, 6, 1⟩) true false false false ⟨2027, 12, 2⟩ = true := by decide

/-- Without the minimum supply first, a customer with the discount is never cut off. -/
theorem minimum_supply_first (p : Protection) (s d : Date) (a : Option Date) (w x y z : Bool) : cutLawful p .householdWithDiscount s a none w x y z d = false := by
  unfold cutLawful; split
  · rfl
  · split
    · rfl
    · simp [noCutBefore]

/-- Households: payment falls due twenty days after the bill, or as agreed in the free market (`agreedDays`); a Saturday or holiday moves it to the next working day (input `next`). [RD:2017:897 art. 18] «el período de pago se establece en 20 días naturales desde la emisión de la factura por parte de la empresa comercializadora o, en su caso, en lo establecido entre las partes en contratos en mercado libre» «En el caso de que el último día del período de pago fuera sábado o festivo, éste vencerá el primer día laborable siguiente.» -/
def payBy (issued : Date) (agreedDays : Option Nat) (lastIsSaturdayOrHoliday : Bool) (next : Date) : Date := if lastIsSaturdayOrHoliday then next else issued.addDays (agreedDays.getD 20)

/-- Immediate cut without demand or notice. [RD:2026:88 art. 49] «se regirá por lo dispuesto en el artículo 87 del Real Decreto 1955/2000» [RD:2000:1955 art. 87] «Cuando se haya realizado un enganche directo sin previo contrato.» «Cuando se manipule el equipo de medida o control o se evite su correcto funcionamiento.» «En el caso de instalaciones peligrosas.»
    The bill then is contracted power × six hours a day × one year, where nothing better is known: result in kilowatt hours. [RD:2000:1955 art. 87] «la potencia contratada, o que se hubiese debido contratar, por seis horas de utilización diarias durante un año» -/
def energyBilledForFraud (kilowatts : Nat) (objectiveKilowattHours : Option Nat) : Nat := objectiveKilowattHours.getD (kilowatts * 6 * 365)

theorem fraud_example : energyBilledForFraud 5 none = 10950 := by decide

/-- After payment (debt, interest, fee) the current is back within 24 hours. The connection fee is a published value. The cost of a justified cut is twice the connection fee; for a wrongful cut the customer receives the same.
    [RD:2026:88 art. 51] «se hará efectiva como máximo 24 horas desde que se tenga constancia del pago de la cantidad adeudada, de los intereses que haya devengado y de la cantidad autorizada en concepto de reconexión del suministro» [L:2013:24 art. 52] «le será repuesto éste en el plazo de 24 horas»
    [RD:2026:88 art. 52] «excepto en caso de corte justificado en cuyo caso los gastos serán asumidos por el consumidor, que deberá abonar una cantidad equivalente al doble de los derechos de enganche vigentes como compensación por los gastos de desconexión» «Si el corte fuera injustificado o erróneo como consecuencia de la actuación del comercializador entrante o saliente» «deberá abonar al consumidor una cantidad equivalente al doble de los derechos de enganche vigentes como compensación» Signed: what the customer pays. -/
def reconnection (connectionFee : Nat) (cutJustified : Bool) : Int := if cutJustified then 2 * connectionFee else -(2 * connectionFee : Int)

/-- Gas on the regulated tariff: two months after the formal demand, no minimum supply, back within 48 hours by the regulation. Other customers follow the contract.
    [L:1998:34 art. 88] «cuando hayan transcurrido dos meses desde que se les hubiera sido requerido fehacientemente el pago» «le será repuesto éste de inmediato» [RD:2002:1434 art. 57] «cuando hayan transcurrido al menos dos meses desde que les hubiera sido requerido fehacientemente el pago» «éste será repuesto como máximo en las cuarenta y ocho horas siguientes del abono de la cantidad adeudada, y la cantidad autorizada en concepto de reconexión del suministro, excepto en los casos en los que haya transcurrido el período que implique la rescisión del contrato» [RD:2002:1434 art. 55] «estará sujeta a las condiciones de garantía de suministro y suspensión que hubieran pactado» -/
def gasNoCutBefore (regulatedTariff vulnerable : Bool) (demandServed : Date) (agreed : Option Date) : Option Date :=
  let start := if vulnerable then clockStart demandServed else demandServed
  if regulatedTariff then some (civilExpiry start (.months 2))
  else agreed.map fun d => if vulnerable && decide (d < banUntil) then banUntil else d

/-- When the ban has ended, the social discount gives a household ten months for its electricity and nothing beyond the ordinary two for its gas: a minimum supply exists for electricity only. -/
theorem no_minimum_supply_of_gas : noCutBefore .householdWithDiscount ⟨2027, 3, 1⟩ none = some ⟨2028, 1, 1⟩ ∧ gasNoCutBefore true true ⟨2027, 3, 1⟩ none = some ⟨2027, 5, 1⟩ := by decide

/-! ## Own generation -/

/-- Generation counts as near to the consumption. Metres; `solarOrWind` up to 5 MW.
    [RD:2019:244 art. 3] «Estén conectadas a la red interior de los consumidores asociados o estén unidas a éstos a través de líneas directas.» «Estén conectadas a cualquiera de las redes de baja tensión derivada del mismo centro de transformación.» «Se encuentren conectados a una distancia inferior a 500 metros de los consumidores asociados.» «con una potencia de hasta 5 MW» «a una distancia inferior a 5.000 metros de los consumidores asociados» -/
def near (innerNetOrDirectLine sameTransformer sameCadastralUnit solarOrWind : Bool) (metres kilowatts : Nat) : Bool :=
  innerNetOrDirectLine || sameTransformer || sameCadastralUnit || decide (metres < 500) || (solarOrWind && decide (metres < 5000) && decide (kilowatts ≤ 5000))

/-- Simplified set-off of the surplus against the bill: renewable, at most 100 kW, contract of set-off, no other aid. [RD:2019:244 art. 4] «La potencia total de las instalaciones de producción asociadas no sea superior a 100 kW.» «La fuente de energía primaria sea de origen renovable.» «el consumidor haya suscrito un único contrato de suministro para el consumo asociado y para los consumos auxiliares de producción con una empresa comercializadora» «hayan suscrito un contrato de compensación de excedentes de autoconsumo» «no tenga otorgado un régimen retributivo adicional o específico»
    `oneSupplyContract`: true also where the auxiliary services need no contract. -/
def setOffOpen (renewable : Bool) (kilowatts : Nat) (oneSupplyContract contractOfSetOff specialAid : Bool) : Bool := renewable && decide (kilowatts ≤ 100) && oneSupplyContract && contractOfSetOff && !specialAid

/-- A group without surplus may join the set-off too: there is no producer, so an agreement of all the consumers stands in place of the contract. The limit of 100 kW comes from the act and holds for every set-off. Whether the source must be renewable here the decree does not say.
    [RD:2019:244 art. 14] «También podrán acogerse voluntariamente a un mecanismo de compensación simplificada los consumidores que realicen autoconsumo colectivo sin excedentes. En este caso no será necesaria la existencia de contrato de compensación de excedentes, al no existir productor, y bastará con un acuerdo entre todos los sujetos consumidores» [L:2013:24 art. 9] «que en todo caso estarán limitados a potencias de estas no superiores a 100 kW» -/
def setOffOfGroupWithoutSurplusOpen (agreementOfAll : Bool) (kilowatts : Nat) : Bool := agreementOfAll && decide (kilowatts ≤ 100)

theorem no_contract_needed_without_surplus :
    setOffOpen true 80 true false false = false ∧ setOffOfGroupWithoutSurplusOpen true 80 = true ∧ setOffOfGroupWithoutSurplusOpen true 101 = false := by decide

/-- Change of the agreement by which several consumers share one installation. The first agreement is signed by all: [RD:2019:244 art. 4] «un mismo acuerdo firmado por todos los participantes que recoja los criterios de reparto» -/
inductive SharingChange where
  /-- Some join, leave or get another share. -/
  | partialChange (signedByAllAffected : Bool)
  /-- One takes the place of another with the same share. `consentNotNeeded`: the other's supply contract ended, he died, or the holder of the supply point changed. -/
  | replacement (signedByNewcomer consentOfLeaver consentNotNeeded : Bool)
  deriving DecidableEq, Repr

/-- Only those whose share changes sign; the others are told within five working days. In force from 28 November 2026.
    [RD:2019:244 art. 4] «este deberá ser firmado únicamente por los consumidores que se incorporan, causan baja o modifican su coeficiente de reparto, o por el gestor de autoconsumo en su nombre» «firmado únicamente por el consumidor que se incorpora, sin que sea necesaria la firma del resto de los consumidores que no se ven afectados» «salvo que la baja traiga causa de la resolución de su contrato de suministro, del fallecimiento o extinción del titular o de un cambio de titularidad del punto de suministro» «en el plazo de cinco días hábiles desde dicha remisión» -/
def SharingChange.accepted : SharingChange → Bool
  | .partialChange s => s
  | .replacement n c x => n && (c || x)

/-- A replacement needs the consent of the one who leaves, unless his place has fallen free by itself; a clause that asks for the signature of all neighbours asks more than the text. -/
theorem leaver_must_agree : (SharingChange.replacement true false false).accepted = false ∧ (SharingChange.replacement true false true).accepted = true := by decide

/-- A form of own consumption, or a share, is kept for one month at least. [RD:2019:244 art. 8] «será como mínimo de un mes desde la fecha de alta o modificación del contrato o contratos de acceso» «Este periodo de un mes afectará también a los cambios de los coeficientes de reparto.» -/
def nextChangeFrom (since : Date) : Date := civilExpiry since (.months 1)

/-- The surplus can bring the energy part to nothing, never below; the billing period is one month at most. Reading adopted: a remainder is lost, since the cap is set for each period and the text knows no carrying over.
    [RD:2019:244 art. 14] «En ningún caso, el valor económico de la energía horaria excedentaria podrá ser superior al valor económico de la energía horaria consumida de la red en el periodo de facturación, el cual no podrá ser superior a un mes.» [L:2013:24 art. 9] «La energía autoconsumida de origen renovable, cogeneración o residuos estará exenta de todo tipo de cargos y peajes.» -/
def energyPart (bought surplus : Nat) : Nat := bought - surplus

theorem surplus_is_lost (b s : Nat) (h : b ≤ s) : energyPart b s = 0 := by unfold energyPart; omega

/-! ### What is exempt from tolls (*peajes*) and charges (*cargos*) -/

/-- One hour of one consumer, in watt hours. `allotted`: net generation, or his share of it by the agreement. -/
structure Hour where
  consumed : Nat
  allotted : Nat
  deriving DecidableEq, Repr

def Hour.selfConsumed (h : Hour) : Nat := min h.consumed h.allotted
def Hour.fromNetwork (h : Hour) : Nat := h.consumed - h.allotted
def Hour.surplus (h : Hour) : Nat := h.allotted - h.consumed

theorem hour_adds_up (h : Hour) : h.selfConsumed + h.fromNetwork = h.consumed ∧ h.selfConsumed + h.surplus = h.allotted := by
  simp only [Hour.selfConsumed, Hour.fromNetwork, Hour.surplus]; omega

/-- Energy on which access tolls are paid: what comes from the network and is not one's own share, also where that share travels through the network.
    [RD:2019:244 art. 17] «la energía autoconsumida de origen renovable, cogeneración o residuos estará exenta de todo tipo peajes» «Para la determinación del término de facturación de energía activa, la energía a considerar será la energía horaria consumida de la red.» «la energía a considerar será la energía horaria consumida de la red individualizada» -/
def Hour.tolled (h : Hour) : Nat := h.fromNetwork

/-- Energy on which the variable charges are paid. `cleanSource`: renewable, cogeneration or waste; from another source the own energy is charged too. Energy from a store of one's own nearby counts as renewable own consumption since 22 November 2026, but only as a regulation will set out: [L:2013:24 art. 9] «Tendrá asimismo la consideración de autoconsumo renovable el consumo de energía eléctrica proveniente de instalaciones de almacenamiento próximas a las de consumo y asociadas a estas, estén o no hibridadas con instalaciones de producción, en los términos que se establezcan reglamentariamente.»
    [RD:2019:244 art. 18] «la energía autoconsumida de origen renovable, cogeneración o residuos estará exenta de todo tipo cargos» «La aplicación de cargos variables se realizará sobre la energía horaria consumida de la red.» «En el caso de tecnologías de generación que no procedan de fuentes renovables, de cogeneración o residuos» «La aplicación de cargos variables se realizará sobre la energía horaria consumida.» -/
def Hour.charged (h : Hour) (cleanSource : Bool) : Nat := if cleanSource then h.fromNetwork else h.consumed

/-- The extra amount for the use of the distribution network, set by the competition commission: due by consumers whose share reaches them through that network. The exemption of the act is no exemption from it.
    [L:2013:24 art. 9] «En el caso en que se produzca transferencia de energía a través de la red de distribución en instalaciones próximas a efectos de autoconsumo se podrán establecer las cantidades que resulten de aplicación por el uso de dicha red de distribución.» [RD:2019:244 art. 17] «adicionalmente, los consumidores asociados deberán satisfacer una cuantía por la utilización de dicha red» «Esta cuantía será determinada por la Comisión Nacional de los Mercados y la Competencia.» -/
def Hour.networkUse (h : Hour) (throughDistributionNetwork : Bool) (amountPerWattHour : Nat) : Nat :=
  if throughDistributionNetwork then h.selfConsumed * amountPerWattHour else 0

/-- The part of the bill for power is not exempt: it follows the power measured at the border with the network. [RD:2019:244 art. 17] «el control de la potencia se realizará utilizando el equipo de medida ubicado en el punto frontera» [RD:2019:244 art. 18] «La aplicación de cargos fijos por potencia se realizará sobre la potencia a facturar al consumidor.» -/
def powerPartExempt : Bool := false

/-- A neighbour with 1 000 Wh of use and a share of 600: tolls on 400, whether the roof is his own or across the street; across the street he also owes the amount for the 600 that came through the network. -/
theorem neighbour_example :
    Hour.tolled ⟨1000, 600⟩ = 400 ∧ Hour.charged ⟨1000, 600⟩ true = 400 ∧
    Hour.networkUse ⟨1000, 600⟩ false 3 = 0 ∧ Hour.networkUse ⟨1000, 600⟩ true 3 = 1800 := by decide

/-- FINDING: act and decree free from tolls only the own energy of renewable origin, cogeneration or waste, yet the rule on how tolls are reckoned takes the energy from the network for every source. A diesel generator so pays the charges on its own energy, but no tolls. Rests on reading article 17.2 by its words: unlike article 18.2 it makes no difference by source. -/
theorem source_matters_for_charges_only (h : Hour) (o : 0 < h.selfConsumed) :
    h.tolled < h.consumed ∧ h.charged false = h.consumed ∧ h.charged true < h.charged false := by
  simp only [Hour.selfConsumed] at o
  simp only [Hour.tolled, Hour.fromNetwork, Hour.charged]
  refine ⟨by omega, by simp, by simp; omega⟩

/-- Tolls that producers pay on the surplus: not under the simplified set-off. [RD:2019:244 art. 16] «En la modalidad de autoconsumo con excedentes no acogida a compensación, los titulares de las instalaciones de producción, deberán satisfacer los peajes de acceso» [RD:2019:244 art. 14] «estará exenta de satisfacer los peajes de acceso establecidos en el Real Decreto 1544/2011» -/
def Hour.producerTolled (h : Hour) (setOff : Bool) : Nat := if setOff then 0 else h.surplus

/-- Shares of a group: what is allotted never exceeds what was generated if the shares do not. `shares` in ten-thousandths. The share of one who has left is surplus of the installation until the agreement is changed; it does not fall to the neighbours.
    [RD:2019:244 art. 4] «Hasta la incorporación de un nuevo consumidor o la modificación del acuerdo de reparto, la energía correspondiente al coeficiente de reparto del consumidor saliente tendrá la consideración de excedente de la instalación.» -/
def allotted (generated share : Nat) (left : Bool) : Nat := if left then 0 else generated * share / 10000
def vacantSurplus (generated share : Nat) (left : Bool) : Nat := if left then generated * share / 10000 else 0

theorem vacancy_conserves (g s : Nat) (l : Bool) : allotted g s l + vacantSurplus g s l = g * s / 10000 := by
  cases l <;> simp [allotted, vacantSurplus]

/-- Shared surplus (since 28 November 2026): the main consumer, on whose inner network the installation stands, uses first; the others share the rest. He has no share in the agreement.
    [RD:2019:244 art. 4] «autoconsume en primer lugar la energía generada y comparte con el resto de consumidores asociados la energía horaria excedentaria compartida» «solo podrá existir una instalación de generación que deberá estar conectada a la red interior del consumidor principal» [RD:2019:244 art. 3] «No aparece con coeficientes de reparto asignados en el acuerdo de reparto.» -/
def sharedWithOthers (generated mainConsumed : Nat) : Nat := generated - mainConsumed

theorem main_consumer_first (g m : Nat) (h : g ≤ m) : sharedWithOthers g m = 0 := by unfold sharedWithOthers; omega

/-- Group through the network: always a form with surplus, save for the main consumer; and all of a group change the form together. A consumer is in one form only, but may add to it an individual one without surplus.
    [RD:2019:244 art. 4] «el autoconsumo deberá pertenecer a la modalidad de suministro con autoconsumo con excedentes, excepto para el consumidor principal» «el cambio deberá realizarse simultáneamente por todos los consumidores asociados a la misma instalación de generación, salvo el consumidor principal» «con la única excepción de un autoconsumo individual sin excedentes combinado con cualquier otra modalidad» -/
def formAllowed (throughNetwork withSurplus mainConsumer : Bool) : Bool := !throughNetwork || withSurplus || mainConsumer
def secondFormAllowed (oneIsIndividualWithoutSurplus : Bool) : Bool := oneIsIndividualWithoutSurplus

/-- The access contract as changed by the distributor binds if the consumer does not object within fifteen working days. [RD:2019:244 art. 8] «El consumidor dispondrá de un plazo de quince días hábiles desde su recepción para notificar» «se entenderán tácitamente aceptadas las condiciones recogidas en dicho contrato» -/
def objectToAccessContractUntil (p : Place) (received : Date) : Date := adminDaysExpiry p received 15

/-- A line over private land: with leave of the administration the owner may build and fence, and he can ask for another course at his own cost if there is no technical difficulty. [L:2013:24 art. 59] «no impide al dueño del predio sirviente cercarlo o edificar sobre él dejando a salvo dicha servidumbre, siempre que sea autorizado por la Administración Pública competente» «si no existen dificultades técnicas» «corriendo a su costa los gastos de la variación» -/
def costOfMovingLine (askedByOwner : Bool) (cost : Nat) : Nat := if askedByOwner then cost else 0

/-- Highest fine for a serious infringement in euros (outside own consumption, which has a limit of its own), also limited to a tenth of the turnover. [L:2013:24 art. 67] «multa por importe no inferior a 600.001 euros ni superior a 6.000.000 euros» «no podrá superar el 10 por ciento del importe neto anual de la cifra de negocios del sujeto infractor» -/
def highestSeriousFine (turnover : Nat) : Nat := min 6000000 (turnover / 10)

end SpanishLaw.Public.Energy
