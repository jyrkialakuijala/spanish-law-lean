import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Housing law (*derecho a la vivienda*)

Large holders, stressed areas, information before a sale or a lease, limits on cheap purchases by funds, evictions of vulnerable households, letting for
short stays through platforms.
Rent limits in stressed areas are in `Civil/DwellingRent.lean`, tourist flats in condominiums in `Civil/Condominium.lean`.

COVERS L:2023:12 3
COVERS L:2023:12 18-19
COVERS L:2023:12 30-31
COVERS RDL:2026:29 1-2
COVERS RDL:2026:29 20
COVERS RD:2024:1312 2-12
LEFT OUT L:2023:12 3: the other definitions of the act
LEFT OUT L:2023:12 18: procedure and studies before the declaration, plans and programmes for the area
LEFT OUT L:2023:12 6: discrimination and harassment, whose remedies are not in the act
LEFT OUT L:2023:12 9-11, 27: duties of owners and of the administrations without a rule on contracts
LEFT OUT RDL:2026:29 dt-1: requests for the extension of leases under the decree-law of March 2026 (`Civil/DwellingLeases.lean`)
LEFT OUT L:2000:1 22, 439: end of lawsuits in general, other claims that are not admitted
LEFT OUT L:2000:1 441: other special cases of the oral procedure; removal of occupants without a title
LEFT OUT RD:2024:1312 3, 7, 10, 11, 12: single digital entry point, statistics and authorities
-/

namespace SpanishLaw.Civil.Housing

open SpanishLaw.Core

/-! ## Large holders -/

/-- What one owner holds, without garages and storerooms. Each flat of a building counts, also without a condominium. Built area in square metres, for
    residential use. -/
structure Holding where
  dwellings : Nat
  builtArea : Nat
  /-- Dwellings in one given stressed area. -/
  inThatArea : Nat
  deriving DecidableEq, Repr

/-- A large holder (*gran tenedor*). `areaThreshold`: number of dwellings fixed in the declaration of the stressed area with reasons of the region, at
    least five.
    [L:2023:12 art. 3] «la persona física o jurídica que sea titular de más de diez inmuebles urbanos de uso residencial o una superficie construida
    de más de 1.500 m² de uso residencial, excluyendo en todo caso garajes y trasteros. Esta definición podrá ser particularizada en la declaración de
    entornos de mercado residencial tensionado hasta aquellos titulares de cinco o más inmuebles de uso residencial ubicadas en dicho ámbito, cuando
    así sea motivado por la comunidad autónoma en la correspondiente memoria justificativa.» «se entenderá que cada una de dichas unidades constituye
    un inmueble independiente a efectos de cómputo, con independencia de que no exista división horizontal inscrita» A definition of the region comes
    first: «en tanto no entren en contradicción con las reguladas por las administraciones competentes en materia de vivienda, en cuyo caso, y a los
    efectos de su regulación, prevalecerán aquéllas». -/
def Holding.large (h : Holding) (areaThreshold : Option Nat) : Bool :=
  decide (10 < h.dwellings) || decide (1500 < h.builtArea) || (match areaThreshold with | some t => decide (max 5 t ≤ h.inThatArea) | none => false)

theorem large_holder_examples :
    (⟨10, 1500, 0⟩ : Holding).large none = false ∧ (⟨11, 600, 0⟩ : Holding).large none = true ∧ (⟨3, 1501, 0⟩ : Holding).large none = true ∧
    (⟨6, 500, 5⟩ : Holding).large none = false ∧ (⟨6, 500, 5⟩ : Holding).large (some 5) = true ∧ (⟨6, 500, 4⟩ : Holding).large (some 5) = false := by decide

/-- No declaration makes the owner of four dwellings and little area a large holder. -/
theorem four_dwellings_never (h : Holding) (t : Option Nat) (a : h.dwellings ≤ 4) (b : h.builtArea ≤ 1500) (c : h.inThatArea ≤ h.dwellings) : h.large t = false := by
  unfold Holding.large
  cases t with
  | none => simp; omega
  | some t => simp; omega

/-! ## Stressed areas -/

/-- Figures of an area (*zona de mercado residencial tensionado*), in hundredths of a percentage point.
    [L:2023:12 art. 18] «Que la carga media del coste de la hipoteca o del alquiler en el presupuesto personal o de la unidad de convivencia, más los
    gastos y suministros básicos, supere el treinta por ciento de los ingresos medios o de la renta media de los hogares.» «un porcentaje de
    crecimiento acumulado al menos tres puntos porcentuales superior al porcentaje de crecimiento acumulado del índice de precios de consumo de la
    comunidad autónoma correspondiente» -/
structure AreaFigures where
  /-- Average housing costs over average income. -/
  burden : Nat
  /-- Growth of prices or rents in the five years before. -/
  priceGrowth : Int
  /-- Growth of the regional consumer price index in the same time. -/
  indexGrowth : Int
  deriving DecidableEq, Repr

/-- One of the two is enough. -/
def AreaFigures.mayBeDeclared (f : AreaFigures) : Prop := 3000 < f.burden ∨ f.indexGrowth + 300 ≤ f.priceGrowth

instance (f : AreaFigures) : Decidable f.mayBeDeclared := inferInstanceAs (Decidable (_ ∨ _))

theorem area_examples :
    ¬ (⟨3000, 1799, 1500⟩ : AreaFigures).mayBeDeclared ∧ (⟨3001, 0, 1500⟩ : AreaFigures).mayBeDeclared ∧ (⟨2000, 1800, 1500⟩ : AreaFigures).mayBeDeclared := by decide

/-- Last day of the declaration. `extensions`: yearly extensions granted.
    [L:2023:12 art. 18] «La vigencia de la declaración de un ámbito territorial como zona de mercado residencial tensionado será de tres años,
    pudiendo prorrogarse anualmente siguiendo el mismo procedimiento, cuando subsistan las circunstancias que motivaron tal declaración y previa
    justificación de las medidas y acciones públicas adoptadas para revertir o mejorar la situación» -/
def declarationEnds (declared : Date) (extensions : Nat) : Date := declared.addYears (3 + extensions)

/-- Whether the measures of the act apply on a day; the ministry must have listed the area. -/
def areaStressedOn (declared : Date) (extensions : Nat) (listed : Bool) (day : Date) : Bool := listed && decide (declared ≤ day) &&
    decide (day ≤ declarationEnds declared extensions)

/-- An area declared on 14 March 2024 drops out after 14 March 2027 without an extension. -/
theorem declaration_runs_out :
    areaStressedOn ⟨2024, 3, 14⟩ 0 true ⟨2027, 3, 14⟩ = true ∧ areaStressedOn ⟨2024, 3, 14⟩ 0 true ⟨2027, 3, 15⟩ = false ∧
    areaStressedOn ⟨2024, 3, 14⟩ 1 true ⟨2027, 3, 15⟩ = true := by decide

/-- Last day for a large holder to tell the administration how the dwellings of a stressed area are used. The list of data in the article was
    annulled.
    [L:2023:12 art. 19] «La información a aportar se referirá al año natural anterior, a requerimiento de las Administraciones Públicas competentes en
    materia de vivienda, debiendo comunicarse en un plazo máximo de tres meses desde el referido requerimiento» -/
def informationDue (requested : Date) : Date := requested.addMonths 3

/-! ## Information before sale or lease -/

/-- What must be told although nobody asks, for a dwelling to be let as a home.
    [L:2023:12 art. 31] «el propietario y, en su caso, la persona que intervenga en la intermediación en la operación deberá indicar tal circunstancia
    e informar, con anterioridad a la formalización del arrendamiento, y en todo caso en el documento del contrato, de la cuantía de la última renta
    del contrato de arrendamiento de vivienda habitual que hubiese estado vigente en los últimos cinco años en la misma vivienda, así como del valor
    que le pueda corresponder atendiendo al índice de referencia de precios de alquiler de viviendas que resulte de aplicación»
    [RDL:2026:29 art. 20] «El índice de referencia del precio del alquiler de vivienda previsto en la legislación vigente siempre que el inmueble se
    ubique en una zona de mercado residencial tensionado.» «el límite de renta aplicable y la referencia a la normativa y parámetros que determinen
    dicho límite» «El número, código o título identificativo de la unidad arrendada, cuando proceda.» «La condición de gran tenedor del arrendador,
    cuando proceda.» -/
inductive Notice where
  | areaIsStressed
  | lastRentOfFiveYears
  | indexValue
  | rentLimit
  | landlordIsLargeHolder
  deriving DecidableEq, Repr

/-- Not modelled: the number that identifies the unit, *cuando proceda*. `inAdvert`: in the advertisement, from 8 October 2026; else before the contract
    and in it. `limited`: the rent is limited by law. -/
def noticesDue (inAdvert stressed limited largeHolder letInLastFiveYears : Bool) : List Notice :=
  if inAdvert then
    (if stressed then [.indexValue] else []) ++ (if limited then [.rentLimit] else []) ++ (if largeHolder then [.landlordIsLargeHolder] else [])
  else if stressed then [.areaIsStressed] ++ (if letInLastFiveYears then [.lastRentOfFiveYears] else []) ++ [.indexValue] else []

/-- FINDING: the advertisement need not show the last rent, the figure by which a tenant could check the limit. It must be told only before the
    contract is made. -/
theorem advert_without_last_rent (s l g r : Bool) : Notice.lastRentOfFiveYears ∉ noticesDue true s l g r := by
  cases s <;> cases l <;> cases g <;> cases r <;> decide

/-- On request, whoever wants to buy or rent gets the basic data before signing and before paying anything.
    [L:2023:12 art. 31] «Sin perjuicio de los principios y requerimientos contenidos en la normativa autonómica de aplicación y con carácter mínimo,
    la persona interesada en la compra o arrendamiento de una vivienda que se encuentre en oferta podrá requerir, antes de la formalización de la
    operación y de la entrega de cualquier cantidad a cuenta, la siguiente información»
    [L:2023:12 art. 30] «Se entiende incompleta, insuficiente o deficiente la información que omita datos esenciales o los contenga en términos
    capaces de inducir a error a los destinatarios» -/
def dataDueOnRequest (requested offeredOnMarket paidAlready signed : Bool) : Bool := requested && offeredOnMarket && !paidAlready && !signed

/-! ## Cheap purchases by funds, until 31 December 2030 -/

/-- Last day of the special rules of the decree-law of October 2026. -/
def specialRulesEnd : Date := ⟨2030, 12, 31⟩

/-- A purchase of a dwelling.
    [RDL:2026:29 art. 1] «toda entidad con o sin personalidad jurídica dedicada a adquirir inmuebles o carteras de préstamo hipotecarios impagados por
    un precio claramente inferior a su valor de tasación de mercado, así como las personas jurídicas que ostenten la condición de gran tenedor
    conforme a la legislación estatal de vivienda o las entidades integradas en su mismo grupo o que actúen por su cuenta, tendrá limitada la
    adquisición de una vivienda, a título gratuito o a título oneroso por un valor de contraprestación inferior al setenta por ciento de su valor de
    mercado» -/
structure Purchase where
  /-- Fund for cheap buildings and bad loans, large holder that is a legal person, or one of their group. -/
  restrictedBuyer : Bool
  /-- All sums, debts taken over and other advantages; zero for a gift. -/
  consideration : NatCents
  marketValue : NatCents
  agreed : Date
  /-- Affordable or social home until the end of 2030, care, vulnerable groups through the third sector, victims of gender violence. -/
  socialPurpose : Bool
  /-- The code of good practice is in force, and the buyer has joined and keeps it; also public housing bodies. -/
  underCode : Bool
  /-- Bought in an enforcement in court; the code is in force, and the entity that started the enforcement has joined and keeps it. -/
  courtEnforcement : Bool
  deriving DecidableEq, Repr

/-- [RDL:2026:29 art. 1] «La limitación del apartado anterior no resultará de aplicación cuando la transmisión se produzca con las siguientes
    finalidades» «Tampoco será de aplicación cuando las entidades compradoras acrediten su adhesión y cumplimiento del Código de Buenas Prácticas» «no
    se aplicará a las transmisiones de propiedad que a la entrada en vigor de esta ley se hayan elevado a escritura pública» «no se aplicará a las
    adquisiciones de propiedad que deriven de procedimientos de ejecución tramitados ante los órganos jurisdiccionales de conformidad con lo establecido
    en la legislación procesal o de procedimientos de ejecución hipotecaria cuando la entidad que inste la ejecución acredite su adhesión y cumplimiento
    del Código» «Las excepciones previstas en el apartado 2.e) y 4 no serán de aplicación hasta la aprobación y entrada en vigor del referido Código de
    Buenas Prácticas y únicamente podrán ser invocadas por las entidades que acrediten su adhesión y efectivo cumplimiento.» Reading adopted, after that
    last sentence: the code is asked for in every enforcement, not only in that of a mortgage. The decree-law says *limited*; it does not say whether a
    purchase against it is void. The day is that of the public deed. -/
def Purchase.caught (p : Purchase) : Bool :=
  p.restrictedBuyer && decide (10 * p.consideration < 7 * p.marketValue) && decide ((⟨2026, 10, 8⟩ : Date) ≤ p.agreed) && decide (p.agreed ≤ specialRulesEnd) &&
    !p.socialPurpose && !p.underCode && !p.courtEnforcement

/-- Seventy per cent sharp is free, a cent less is not; a gift is caught too. -/
theorem purchase_examples :
    let p : Purchase := ⟨true, euros 140000, euros 200000, ⟨2026, 11, 3⟩, false, false, false⟩
    p.caught = false ∧ { p with consideration := euros 140000 - 1 }.caught = true ∧ { p with consideration := 0 }.caught = true ∧
    { p with courtEnforcement := true, consideration := 0 }.caught = false ∧
    { p with consideration := 0, agreed := ⟨2026, 10, 7⟩ }.caught = false := by decide

/-! ## Vulnerable households -/

/-- Household in a lawsuit for eviction. Amounts of one month; `indicator`: monthly IPREM.
    [L:2000:1 art. 441] «el importe de la renta, si se trata de un juicio de desahucio por falta de pago, más el de los suministros de electricidad,
    gas, agua y telecomunicaciones suponga más del 30 por 100 de los ingresos de la unidad familiar y que el conjunto de dichos ingresos no alcance:
    a) Con carácter general, el límite de 3 veces el Indicador Público de Renta de Efectos Múltiples mensual» «Este límite se incrementará en 0,3
    veces el IPREM por cada hijo a cargo en la unidad familiar. El incremento aplicable por hijo a cargo será de 0,35 veces el IPREM por cada hijo en
    el caso de unidad familiar monoparental o en el caso de cada hijo con discapacidad igual o superior al 33 por ciento.» «Este límite se
    incrementará en 0,2 veces el IPREM por cada persona mayor de 65 años miembro de la unidad familiar o personas en situación de dependencia a
    cargo.» «el límite previsto en la letra a) será de 5 veces el IPREM, sin perjuicio de los incrementos acumulados por hijo a cargo» -/
structure Household where
  income : NatCents
  rent : NatCents
  supplies : NatCents
  arrearsCase : Bool
  children : Nat
  /-- Of these, those of a single parent or with a disability of a third or more. -/
  childrenAtHigherRate : Nat
  overSixtyFiveOrDependent : Nat
  /-- A member with a disability of a third or more, dependent, or lastingly unable to work. -/
  disabledMember : Bool
  deriving DecidableEq, Repr

/-- Income limit in hundredths of the indicator. With a disabled member the increments that are named are those for children; reading adopted: only
    those. -/
def Household.limitHundredths (h : Household) : Nat :=
  let kids := 30 * (h.children - h.childrenAtHigherRate) + 35 * h.childrenAtHigherRate
  if h.disabledMember then 500 + kids else 300 + kids + 20 * h.overSixtyFiveOrDependent

/-- The test the court may use; it weighs the case: [L:2000:1 art. 441] «El tribunal tomará la decisión previa valoración ponderada y proporcional del
    caso concreto». -/
def Household.economicallyVulnerable (h : Household) (indicator : NatCents) : Prop :=
  3 * h.income < 10 * ((if h.arrearsCase then h.rent else 0) + h.supplies) ∧ 100 * h.income < h.limitHundredths * indicator

instance (h : Household) (i : NatCents) : Decidable (h.economicallyVulnerable i) := inferInstanceAs (Decidable (_ ∧ _))

/-- With an indicator of 600 euros: 1800 euros is the limit alone and is not below itself; a child raises it to 1980. -/
theorem vulnerability_examples :
    let h : Household := ⟨euros 1800, euros 600, euros 100, true, 0, 0, 0, false⟩
    ¬ h.economicallyVulnerable (euros 600) ∧ { h with children := 1 }.economicallyVulnerable (euros 600) ∧
    { h with income := euros 1799 }.economicallyVulnerable (euros 600) ∧
    ¬ { h with children := 1, arrearsCase := false }.economicallyVulnerable (euros 600) := by decide

/-- FINDING: a household whose lease has run out must reach thirty per cent of its income with electricity, gas, water and telecommunications alone,
    since the rent counts only in a lawsuit for arrears. No amount of rent makes it vulnerable by this test. -/
theorem rent_ignored_without_arrears (h : Household) (i r : NatCents) (k : h.arrearsCase = false) :
    h.economicallyVulnerable i ↔ ({ h with rent := r } : Household).economicallyVulnerable i := by
  simp [Household.economicallyVulnerable, Household.limitHundredths, k]

/-! ## Evictions -/

/-- Who sues. -/
inductive Claimant where
  /-- Entity that buys cheap buildings and bad loans to get round the social function of housing or to maximise profit. -/
  | fund
  | publicHousingBody
  | legalPerson
  | naturalPerson (dwellings : Nat) (largeHolder : Bool)
  deriving DecidableEq, Repr

/-- A lawsuit to get a home back. -/
structure Eviction where
  claimant : Claimant
  /-- For unpaid rent, else end of term, no title and the like. -/
  forArrears : Bool
  tenantVulnerable : Bool
  alternativeHome : Bool
  /-- The need of the claimant prevails, as the court finds. -/
  claimantNeedPrevails : Bool
  deriving DecidableEq, Repr

inductive Course where
  | goesOn
  /-- Stopped until the end of 2030. -/
  | suspendedWithoutReview
  /-- The administration has two months to offer a home or pay all the debt and costs; if it does neither it owes in place of the tenant, and the
      lease goes on. -/
  | administrationPays
  /-- Suspended, looked at again every twelve months, three years at most; compensation for the claimant. -/
  | suspendedUpToThreeYears
  deriving DecidableEq, Repr

/-- Course of a lawsuit against a vulnerable household from 8 October 2026 to 31 December 2030.
    [RDL:2026:29 art. 2] «en el caso de que la persona demandada se encuentre en situación de vulnerabilidad, ya sea certificado a partir de informe
    de los servicios sociales, o sea por aplicación de los criterios del 441.7 de la Ley 1/2000, de 7 de enero, de Enjuiciamiento Civil, y no tenga
    alternativa habitacional» «el tribunal suspenderá por auto el proceso» «en todo caso sin resultar de aplicación a entes públicos territoriales»
    «solo en aquellos casos en los que no resulte de aplicación lo dispuesto en el artículo 5.Dos» «el tribunal suspenderá el proceso hasta que tales
    medidas sean adoptadas y se garantice una alternativa habitacional adecuada» «No procederá la suspensión cuando el tribunal aprecie, atendidas las
    circunstancias concurrentes, que debe prevalecer la situación de vulnerabilidad económica o habitacional de la parte demandante, salvo que se
    trate de una persona jurídica, o de una persona física que tenga la condición de gran tenedor.» «Tampoco prevalecerá la situación de
    vulnerabilidad económica de la parte demandada cuando la parte demandante sea una persona física titular de dos o menos viviendas.»
    [L:2000:1 art. 22] «y no aplicándose para el supuesto previsto en el artículo 2.1 del Real Decreto-ley 29/2026, de 6 de octubre» «si la
    Administración pública competente no ofrece una alternativa habitacional adecuada, estará obligada a enervar la acción mediante el pago al
    arrendador o la consignación judicial de la totalidad de las cantidades reclamadas y de las que se hayan devengado hasta el momento del pago o
    consignación, así como las costas procesales a favor del demandante» «la administración pública competente quedará subrogada automáticamente en la
    posición deudora del arrendatario, y no habrá lugar para el lanzamiento, manteniéndose vigente el contrato de arrendamiento hasta su expiración»
    The rule on arrears is lasting, the rest ends with the year 2030. The tenant's own right to stop the lawsuit by paying is `tenantMayPayAndStay`. -/
def Eviction.course (e : Eviction) : Course :=
  if !e.tenantVulnerable || e.alternativeHome then .goesOn
  else if e.claimant = .fund then .suspendedWithoutReview
  else if e.forArrears then .administrationPays
  else match e.claimant with
    | .naturalPerson n large => if n ≤ 2 || (e.claimantNeedPrevails && !large) then .goesOn else .suspendedUpToThreeYears
    | _ => .suspendedUpToThreeYears

theorem eviction_examples :
    let e : Eviction := ⟨.naturalPerson 3 false, false, true, false, false⟩
    e.course = .suspendedUpToThreeYears ∧ { e with claimant := .naturalPerson 2 false }.course = .goesOn ∧ { e with claimantNeedPrevails := true }.course = .goesOn ∧
    { e with claimant := .naturalPerson 12 true, claimantNeedPrevails := true }.course = .suspendedUpToThreeYears ∧
    { e with claimant := .fund, forArrears := true }.course = .suspendedWithoutReview ∧
    { e with tenantVulnerable := false }.course = .goesOn := by decide

/-- FINDING: the owner of one or two homes gets them back when the term is over, but not when the tenant does not pay. The exception for small owners
    stands only in the decree-law; the rule of civil procedure on arrears has none, so the lease goes on, with the administration as debtor. -/
theorem small_owner_and_arrears (n : Nat) (h : n ≤ 2) (l p : Bool) :
    (⟨.naturalPerson n l, false, true, false, p⟩ : Eviction).course = .goesOn ∧ (⟨.naturalPerson n l, true, true, false, p⟩ : Eviction).course = .administrationPays := by
  simp [Eviction.course, h]

/-- The tenant's own way to end a lawsuit for arrears: to pay everything after the claim (*enervación*). Payment by the administration does not count as
    a former one, and is possible also after a demand for payment.
    [L:2000:1 art. 22] «Lo dispuesto en el párrafo anterior no será de aplicación cuando el arrendatario hubiera enervado el desahucio en una ocasión
    anterior, excepto que el cobro no hubiera tenido lugar por causas imputables al arrendador, ni cuando el arrendador hubiese requerido de pago al
    arrendatario por cualquier medio fehaciente con, al menos, treinta días de antelación a la presentación de la demanda y el pago no se hubiese
    efectuado al tiempo de dicha presentación.» `demanded`: day of the formal demand for payment. -/
def tenantMayPayAndStay (paidThisWayBefore landlordsFaultThen : Bool) (demanded : Option Date) (claimFiled : Date) (unpaidWhenFiled : Bool) : Bool :=
  (!paidThisWayBefore || landlordsFaultThen) &&
    !(unpaidWhenFiled && (match demanded with | some d => decide (d.addDays 30 ≤ claimFiled) | none => false))

/-- A demand on 1 September closes the way for a claim filed on 1 October, not for one filed a day before. -/
theorem demand_closes_the_way :
    tenantMayPayAndStay false false (some ⟨2026, 9, 1⟩) ⟨2026, 10, 1⟩ true = false ∧ tenantMayPayAndStay false false (some ⟨2026, 9, 1⟩) ⟨2026, 9, 30⟩ true = true ∧
    tenantMayPayAndStay true false none ⟨2026, 9, 30⟩ true = false := by decide

/-- End of the suspension against a claimant that is no fund. [RDL:2026:29 art. 2] «La suspensión se alzará cuando desaparezca la vulnerabilidad, se
    ponga a disposición una alternativa habitacional adecuada y efectiva o la parte demandada la rechace sin causa justificada, previa audiencia de
    las partes, o transcurran tres años desde que se acordó la suspensión.» It is looked at again «cada doce meses». -/
def suspensionEnds (ordered : Date) : Date := ordered.addYears 3

/-- What the claimant gets for the time of the suspension; for natural persons, and companies that let affordable homes. Lost profit is not paid, and
    the household still owes the rent.
    [RDL:2026:29 art. 2] «cuando sea una persona física, o también, cuando sea una persona jurídica que se dedique al alquiler habitual asequible o
    social, que comprenderá, como máximo, la renta contractual dejada de percibir, así como costes de suministros impagados y las costas procesales a
    favor del demandante» -/
def compensation (naturalPersonOrAffordableLandlord : Bool) (lostRent supplies costs : NatCents) : NatCents :=
    if naturalPersonOrAffordableLandlord then lostRent + supplies + costs else 0

/-- Last day for the administration to offer a home or pay. [L:2000:1 art. 22] «un plazo máximo e improrrogable de dos meses desde la notificación» -/
def administrationActsBy (notified : Date) : Date := notified.addMonths 2

/-- Suspension under the lasting rule of civil procedure, in months. [L:2000:1 art. 441] «durante un plazo máximo de suspensión de dos meses si el
    demandante es una persona física o de cuatro meses si se trata de una persona jurídica» -/
def ordinarySuspensionMonths (claimantIsNaturalPerson : Bool) : Nat := if claimantIsNaturalPerson then 2 else 4

/-- Lawsuits that run on 8 October 2026 are caught as long as nobody has been put out. [RDL:2026:29 art. dt-2] «que se encuentren en curso a su
    entrada en vigor, siempre que no se hubiera practicado el lanzamiento» also «aunque el trámite previsto en dichos apartados hubiera sido resuelto
    con anterioridad o se hubiera agotado el plazo máximo de suspensión». -/
def runningCaseCaught (evictionCarriedOut : Bool) : Bool := !evictionCarriedOut

/-! ## The claim to get a home back -/

/-- What the claim must say in the lawsuits on arrears, end of term, holding without title, recovery and registered rights.
    [L:2000:1 art. 439] «Si el inmueble objeto de las mismas constituye vivienda habitual de la persona ocupante.» «Si concurre en la parte demandante
    la condición de gran tenedora de vivienda» «En el caso de indicarse que no se tiene la condición de gran tenedor, a efectos de corroborar tal
    extremo, se deberá adjuntar a la demanda certificación del Registro de la Propiedad en el que consten la relación de propiedades a nombre de la
    parte actora.» -/
structure Claim where
  saysIfHabitualHome : Bool
  saysIfLargeHolder : Bool
  claimantLargeHolder : Bool
  registerCertificate : Bool
  deriving DecidableEq, Repr

def Claim.admissible (c : Claim) : Bool := c.saysIfHabitualHome && c.saysIfLargeHolder && (c.claimantLargeHolder || c.registerCertificate)

/-- A small owner needs one paper more than a large holder. -/
theorem small_owner_needs_certificate : (⟨true, true, false, false⟩ : Claim).admissible = false ∧ (⟨true, true, true, false⟩ : Claim).admissible = true := by decide

/-- FINDING: a dead reference. The duty of a large holder to state the vulnerability of the household and to try conciliation first was annulled by
    the Constitutional Court; art. 439 is empty in number 7. Art. 441 still regulates the case in which a large holder has filed that paper.
    [L:2000:1 art. 441] «En los casos previstos por los apartados 6 y 7 del artículo 439, cuando la parte actora sea una gran tenedora de vivienda y
    hubiera presentado junto con la demanda documento acreditativo de la vulnerabilidad de la parte demandada» -/
def conciliationRequired (claimantLargeHolder suspendedSincePandemic : Bool) : Bool := claimantLargeHolder && suspendedSincePandemic

/-- Conciliation is left only for lawsuits suspended since the pandemic, to resume them from 31 December 2025 on.
    [L:2023:12 art. dt-3] «cuando la parte actora sea una gran tenedora de vivienda en los términos previstos por el artículo 3.k) de esta ley, sólo
    se reanudarán a petición expresa de la misma si la parte actora acredita que se ha sometido al procedimiento de conciliación o intermediación» -/
theorem conciliation_only_for_old_cases (l : Bool) : conciliationRequired l false = false := by cases l <;> rfl

/-! ## Short stays through platforms -/

/-- Letting for short stays under the decree. [RD:2024:1312 art. 2] «el arrendamiento por un período breve de una o varias unidades, con finalidad
    turística o no, a cambio de una remuneración» It leaves out «Hoteles y alojamientos similares» and «La oferta de alojamientos en campings y
    aparcamientos para caravanas».
    [RD:2024:1312 art. 4] «derivándose de causas de carácter temporal, tales como las vacacionales o turísticas, las laborales, de estudios, de
    tratamiento médico o cualquier otra que no suponga una necesidad de vivienda de carácter permanente de la persona arrendataria» Boats count too,
    «siempre que aquel no esté vinculado a un servicio que posibilite o determine la navegación». -/
def shortStayCovered (paid hotelOrCampsite throughPlatform temporaryNeed : Bool) : Bool := paid && !hotelOrCampsite && throughPlatform && temporaryNeed

/-- FINDING: the decree sends to a rule that no longer covers its case. It places short stays under the seasonal leases of art. 3 of the law of urban
    leases, which since 8 October 2026 (and on 1 October, by a decree-law of one day) leaves out every contract for the lodging of persons.
    [RD:2024:1312 art. 2] «siéndole aplicable la regulación del arrendamiento de temporada del artículo 3.2 de la Ley 29/1994»
    [L:1994:29 art. 3] «quedando en todo caso excluidos los que tengan por objeto el alojamiento u hospedaje de personas» -/
def otherUseCoversLodging (day : Date) : Bool := decide (day < ⟨2026, 10, 8⟩ ∧ day ≠ ⟨2026, 10, 1⟩)

theorem reference_to_seasonal_leases_is_dead : otherUseCoversLodging ⟨2026, 10, 7⟩ = true ∧ otherUseCoversLodging ⟨2026, 10, 8⟩ = false := by decide

/-- Whether the owner needed a registration number for a day of offer. The article that asked for it was annulled by the Supreme Court; it is empty
    from 8 June 2026 on. An annulment may also reach back: that the text does not say. From 2 January to 30 June 2025 the decree was in force without
    effect. -/
def registrationNumberNeeded (day : Date) : Bool := decide ((⟨2025, 7, 1⟩ : Date) ≤ day) && decide (day < ⟨2026, 6, 8⟩)

/-- Whether a platform must ask for that number before it shows an offer. The words still stand in the article, but the Supreme Court annulled them too: by the
    notes of the official gazette the article is void as far as it speaks of the single register and of the number, from 8 June 2026 on.
    [RD:2024:1312 art. 6] «Garantizar que las personas arrendadoras faciliten el número de registro que tengan asignado a sus unidades y que se
    muestre claramente como parte de sus anuncios antes de permitir la oferta de los servicios» -/
def platformMustAskForNumber (day : Date) : Bool := registrationNumberNeeded day

theorem number_asked_until_june_2026 : platformMustAskForNumber ⟨2026, 1, 1⟩ = true ∧ platformMustAskForNumber ⟨2026, 12, 1⟩ = false := by decide

/-- Hours for a platform to take down an advertisement after an order. [RD:2024:1312 art. 6] «Dar cumplimiento en un plazo de cuarenta y ocho horas
    desde la notificación a las resoluciones administrativas por las que se ordene la eliminación o inhabilitación del acceso a anuncios vinculados a un
    número de registro suspendido o retirado.» After the annulment there are no such numbers left, and no such orders either. Data on stays go to the
    single entry point every month, those of small platforms «al final de cada trimestre». -/
def takeDownHours : Nat := 48

def reportEveryMonths (smallPlatform : Bool) : Nat := if smallPlatform then 3 else 1

end SpanishLaw.Civil.Housing
