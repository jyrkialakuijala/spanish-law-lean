import SpanishLaw.Civil.DwellingRent

/-!
# Leases for other uses than dwelling, and the general rules on leases of things

Shops, offices and other premises: title III of the law of urban leases, which yields to the contract. Then the rules of the Civil Code on the
lease of things, which govern what no special law governs (garages alone, movables, what art. 5 of the law excludes) and fill the gaps of the
special laws. Farms have their own law (`Civil/FarmLeases.lean`), dwellings `Civil/DwellingLeases.lean`.

COVERS L:1994:29 29-35
COVERS L:1994:29 dt-3
COVERS CC 1542-1543
COVERS CC 1546-1582
LEFT OUT L:1994:29 21, 25: their own exceptions, which are in `Civil/DwellingRent.lean`
LEFT OUT L:1994:29 34: how the loss of customers is valued, and the arbitrator who fixes what the parties do not agree on
LEFT OUT L:1994:29 dt-1: dwellings of 1985 to 1994, which are in `Civil/DwellingLeases.lean`
LEFT OUT L:1994:29 dt-3: transfers for a price (*traspaso*), update of the rent, and compensation and preference of the former tenant
LEFT OUT CC 1546: definition of the parties
LEFT OUT CC 1553: warranty as in a sale (`Civil/Sale.lean`)
LEFT OUT CC 1557: the landlord cannot change the form of the thing
LEFT OUT CC 1559, 1560, 1561, 1564: notice of damage, disturbance by others, state on return, people of the household
LEFT OUT CC 1568: sends to the general rules on loss and breach
LEFT OUT CC 1570: repeats arts. 1577 and 1581 against an eviction without ground
LEFT OUT CC 1572: buyer with a pact of repurchase
LEFT OUT CC 1573, 1574, 1578, 1580: improvements as in usufruct; local custom on payment, harvest and repairs
LEFT OUT CC 1579: sharecropping (`Civil/FarmLeases.lean`)
-/

namespace SpanishLaw.Civil.OtherLeases

open SpanishLaw.Core
open SpanishLaw.Civil.DwellingRent (LeaseKind)

/-! ## The contract comes first -/

/-- Where the answer on a lease for another use is found.
    [L:1994:29 art. 4] «Sin perjuicio de lo dispuesto en el apartado 1, los arrendamientos para uso distinto del de vivienda se rigen por la voluntad de las
    partes, en su defecto, por lo dispuesto en el título III de la presente ley y, supletoriamente, por lo dispuesto en el Código Civil.» «La exclusión de la
    aplicación de los preceptos de esta ley, cuando ello sea posible, deberá hacerse de forma expresa respecto de cada uno de ellos.» -/
inductive Origin where
  | contract
  | statute
  deriving DecidableEq, Repr

/-- What the contract says on the matter of one rule of the act. -/
inductive OnThisMatter where
  | nothing
  /-- It settles the matter itself. -/
  | ownRule
  /-- It only sets the act aside; `namesTheRule`: this rule by name, not *the act* as a whole. -/
  | exclusion (namesTheRule : Bool)
  deriving DecidableEq, Repr

/-- An agreement on the matter itself comes first; one that only excludes the act must name each rule. Titles I and IV (deposit) it can never set
    aside. -/
def governs (mandatoryTitle : Bool) (c : OnThisMatter) : Origin :=
  if mandatoryTitle then .statute
  else match c with
    | .nothing | .exclusion false => .statute
    | .ownRule | .exclusion true => .contract

/-- *The parties waive the act on urban leases* waives nothing. -/
theorem blanket_waiver_is_empty (m : Bool) : governs m (.exclusion false) = .statute ∧ governs false .ownRule = .contract ∧ governs true .ownRule = .statute := by
  cases m <;> decide

/-- FINDING: whether the tenant of a shop can still waive the right to buy first is unclear since 8 October 2026. Title III yields to the contract, but art. 31 applies
    all of art. 25, which now says that the parties cannot agree on such a waiver. By the first rule the waiver holds, by the second it does not.
    [L:1994:29 art. 31] «Lo dispuesto en el artículo 25 de la presente ley será de aplicación a los arrendamientos que regula este Título.»
    [L:1994:29 art. 25] «Las partes no podrán pactar la renuncia del arrendatario al derecho de adquisición preferente.» -/
def waiverOfPreemption (byWillOfTheParties : Bool) : Bool := byWillOfTheParties

theorem waiver_readings_differ : waiverOfPreemption true ≠ waiverOfPreemption false := by decide

/-- The rules of the dwelling title that hold for premises too, unless excluded: repairs, improvements, works, uninhabitable home.
    [L:1994:29 art. 30] «Lo dispuesto en los artículos 21, 22, 23 y 26 de esta ley será también aplicable a los arrendamientos que regula el presente Título.
    También lo será lo dispuesto en el artículo 19 desde el comienzo del arrendamiento.» -/
def borrowedArticles : List Nat := [19, 21, 22, 23, 26]

/-- Neither the minimum duration nor the limits on the rent, its update and the charges, nor the right to withdraw, reach premises. -/
theorem dwelling_protection_not_borrowed : ∀ a ∈ [9, 10, 11, 16, 17, 18, 20], a ∉ borrowedArticles := by decide

/-- The rise of the rent for improvements is open to the landlord of premises from the first day, not after five or seven years. -/
def improvementRiseFrom (dwelling : Bool) (l : DwellingLeases.Landlord) : Nat := if dwelling then 12 * l.minimumYears else 0

/-- The deposit of premises is twice that of a dwelling and is owed whatever the contract says: title IV binds. -/
theorem deposit_doubled (p : Bool) : LeaseKind.otherUse.deposit p = 2 * LeaseKind.habitual.deposit p := by cases p <;> rfl

/-! ## Sale, assignment, death -/

/-- Whether the buyer of the premises must respect the lease; `protectedBuyer`: meets art. 34 of the mortgage law.
    [L:1994:29 art. 29] «El adquirente de la finca arrendada quedará subrogado en los derechos y obligaciones del arrendador, salvo que concurran en el adquirente los
    requisitos del artículo 34 de la Ley Hipotecaria.» -/
def buyerBound (protectedBuyer : Bool) : Bool := !protectedBuyer

/-- What the tenant of business premises does with the lease. -/
inductive Transfer where
  | partialSublease
  | fullSublease
  | assignment
  /-- Merger, change of form or division of the company that is the tenant. -/
  | corporateChange
  deriving DecidableEq, Repr

/-- Whether the landlord must consent. [L:1994:29 art. 32] «Cuando en la finca arrendada se ejerza una actividad empresarial o profesional, el
    arrendatario podrá subarrendar la finca o ceder el contrato de arrendamiento sin necesidad de contar con el consentimiento del arrendador.» «No se
    reputará cesión el cambio producido en la persona del arrendatario por consecuencia de la fusión, transformación o escisión de la sociedad
    arrendataria» For other premises (an association, a charity) the act gives no such freedom. Reading adopted: the Civil Code fills the gap, by which
    the tenant can sublet if the contract does not expressly forbid it (`subleaseByCode`), and an assignment puts a new debtor in the place of the old:
    [CC art. 1205] «La novación, que consiste en sustituirse un nuevo deudor en lugar del primitivo, puede hacerse sin el conocimiento de éste, pero no
    sin el consentimiento del acreedor.» `forbidden`: the contract expressly forbids to sublet or assign; for a business too, since title III yields to
    it. -/
def consentNeeded (businessOrProfession forbidden : Bool) : Transfer → Bool
  | .partialSublease | .fullSublease => forbidden
  | .assignment => !businessOrProfession || forbidden
  | .corporateChange => false

/-- Rise of the rent the landlord can ask for.
    [L:1994:29 art. 32] «El arrendador tiene derecho a una elevación de renta del 10 por 100 de la renta en vigor en el caso de producirse un
    subarriendo parcial, y del 20 en el caso de producirse la cesión del contrato o el subarriendo total de la finca arrendada.» «pero el arrendador
    tendrá derecho a la elevación de la renta prevista en el apartado anterior» Reading adopted: for a merger the twenty per cent of an assignment; the
    paragraph does not say which of the two. -/
def Transfer.rise : Transfer → BasisPoints
  | .partialSublease => 1000
  | .fullSublease | .assignment | .corporateChange => 2000

def rentAfterTransfer (rent : NatCents) (t : Transfer) : NatCents := rent + applyBpsFloor rent t.rise

theorem transfer_examples : rentAfterTransfer (euros 2000) .partialSublease = euros 2200 ∧ rentAfterTransfer (euros 2000) .assignment = euros 2400 := by decide

/-- Notice of the transfer in a form that proves it. [L:1994:29 art. 32] «Tanto la cesión como el subarriendo deberán notificarse de forma fehaciente al
    arrendador en el plazo de un mes desde que aquéllos se hubieran concertado.» -/
def transferNotified (agreed notified : Date) (provable : Bool) : Prop := provable = true ∧ notified ≤ agreed.addMonths 1

instance (a n : Date) (p : Bool) : Decidable (transferNotified a n p) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether the landlord of premises can end the lease outright.
    [L:1994:29 art. 35] «El arrendador podrá resolver de pleno derecho el contrato por las causas previstas en las letras a), b), d) y e) del apartado 2
    del artículo 27 y por la cesión o subarriendo del local incumpliendo lo dispuesto en el artículo 32.» -/
def landlordMayEnd (b : DwellingLeases.TenantBreach) (transferAgainstArt32 : Bool) : Bool :=
  transferAgainstArt32 || (match b with
    | .rentOrCharges | .depositOrItsUpdate | .intendedDamageOrForbiddenWorks | .nuisance => true
    | .subleaseOrAssignmentWithoutConsent | .noLongerADwelling | .anotherBreach => false)

/-- Letting others in without asking ends the lease of a home, not that of a shop. -/
theorem sublease_of_shop_no_ground :
    landlordMayEnd .subleaseOrAssignmentWithoutConsent false = false ∧
    DwellingLeases.TenantBreach.subleaseOrAssignmentWithoutConsent.endsLeaseOutright = true := by decide

/-- Whether an heir goes on with the lease of business premises.
    [L:1994:29 art. 33] «el heredero o legatario que continúe el ejercicio de la actividad podrá subrogarse en los derechos y obligaciones del
    arrendatario hasta la extinción del contrato. La subrogación deberá notificarse por escrito al arrendador dentro de los dos meses siguientes a la
    fecha del fallecimiento del arrendatario.» -/
def heirContinues (business heirOrLegatee keepsActivity written : Bool) (death notified : Date) : Prop :=
  business = true ∧ heirOrLegatee = true ∧ keepsActivity = true ∧ written = true ∧ notified ≤ death.addMonths 2

instance (a b c w : Bool) (d n : Date) : Decidable (heirContinues a b c w d n) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Compensation at the end -/

/-- What the former tenant does within six months after the end. -/
inductive Afterwards where
  | sameActivitySameTown
  | sameActivityElsewhere
  | otherActivityOrNone
  deriving DecidableEq, Repr

/-- End of a lease of a shop. -/
structure ShopEnds where
  /-- The agreed term has run out; not a breach, not a withdrawal. -/
  termExpired : Bool
  /-- Retail or other trade open to the public during the last five years. -/
  salesToPublicFiveYears : Bool
  expiry : Date
  /-- Day on which the tenant offered to renew for at least five years at the market rent. -/
  offeredRenewal : Option Date
  afterwards : Afterwards
  /-- Landlord or somebody else starts there within six months the same activity, or one that profits from the same customers. -/
  similarActivityThere : Bool
  monthlyRent : NatCents
  yearsOfLease : Nat
  /-- Moving costs and loss of customers against the first six months of the new shop. -/
  movingAndLoss : NatCents
  deriving DecidableEq, Repr

/-- [L:1994:29 art. 34] «La extinción por transcurso del término convencional del arrendamiento de una finca en la que durante los últimos cinco años se
    haya venido ejerciendo una actividad comercial de venta al público, dará al arrendatario derecho a una indemnización a cargo del arrendador, siempre
    que el arrendatario haya manifestado con cuatro meses de antelación a la expiración del plazo su voluntad de renovar el contrato por un mínimo de
    cinco años más y por una renta de mercado.» -/
def ShopEnds.entitled (s : ShopEnds) : Bool :=
  s.termExpired && s.salesToPublicFiveYears && (match s.offeredRenewal with | some d => decide (d.addMonths 4 ≤ s.expiry) | none => false)

/-- What the landlord owes, unless the contract excluded this article expressly.
    [L:1994:29 art. 34] «Si el arrendatario iniciara en el mismo municipio, dentro de los seis meses siguientes a la expiración del arrendamiento, el
    ejercicio de la misma actividad a la que viniera estando dedicada, la indemnización comprenderá los gastos del traslado y los perjuicios derivados
    de la pérdida de clientela» «Si el arrendatario iniciara dentro de los seis meses siguientes a la extinción del arrendamiento una actividad
    diferente o no iniciara actividad alguna, y el arrendador o un tercero desarrollan en la finca dentro del mismo plazo la misma actividad o una afín
    a la desarrollada por el arrendatario, la indemnización será de una mensualidad por año de duración del contrato, con un máximo de dieciocho
    mensualidades.» -/
def ShopEnds.compensation (s : ShopEnds) (excluded : Bool) : NatCents :=
  if excluded || !s.entitled then 0
  else match s.afterwards with
    | .sameActivitySameTown => s.movingAndLoss
    | .sameActivityElsewhere => 0
    | .otherActivityOrNone => if s.similarActivityThere then min s.yearsOfLease 18 * s.monthlyRent else 0

/-- An example: ten years, 1500 euros a month, offer made in time, a similar shop opens there. -/
def exampleShop : ShopEnds := ⟨true, true, ⟨2027, 6, 30⟩, some ⟨2027, 2, 28⟩, .otherActivityOrNone, true, euros 1500, 10, euros 8000⟩

theorem shop_examples :
    exampleShop.compensation false = euros 15000 ∧ { exampleShop with yearsOfLease := 25 }.compensation false = euros 27000 ∧
    { exampleShop with offeredRenewal := some ⟨2027, 3, 1⟩ }.compensation false = 0 ∧ exampleShop.compensation true = 0 := by decide

/-- FINDING: the tenant who opens the same shop again in another town gets nothing, though the clientele is lost altogether. The first case asks for the
    same municipality, the second for another activity or none. -/
theorem same_shop_elsewhere_gets_nothing (s : ShopEnds) (x : Bool) (h : s.afterwards = .sameActivityElsewhere) : s.compensation x = 0 := by
  simp [ShopEnds.compensation, h]

/-- The lump sum never exceeds eighteen monthly rents. -/
theorem lump_sum_capped (s : ShopEnds) (x : Bool) (h : s.afterwards = .otherActivityOrNone) : s.compensation x ≤ 18 * s.monthlyRent := by
  simp only [ShopEnds.compensation, h]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    · exact Nat.zero_le _

/-! ## The Civil Code: contract, parties, third persons -/

/-- [CC art. 1542] «El arrendamiento puede ser de cosas, o de obras o servicios.»
    [CC art. 1543] «una de las partes se obliga a dar a la otra el goce o uso de una cosa por tiempo determinado y precio cierto» Use without a price is
    a loan for use. -/
def isLeaseOfThing (givesUse timeDetermined certainPrice : Bool) : Bool := givesUse && timeDetermined && certainPrice

/-- An oral lease has begun and nobody can prove the price: the thing goes back.
    [CC art. 1547] «Cuando hubiese comenzado la ejecución de un contrato de arrendamiento verbal y faltare la prueba del precio convenido, el
    arrendatario devolverá al arrendador la cosa arrendada, abonándole, por el tiempo que la haya disfrutado, el precio que se regule.» -/
def mustReturnThing (oral begun priceProved : Bool) : Bool := oral && begun && !priceProved

/-- Longest lease that parents, guardians and managers without a special power can grant.
    [CC art. 1548] «Los progenitores o tutores, respecto de los bienes de los menores, y los administradores de bienes que no tengan poder especial, no
    podrán dar en arrendamiento las cosas por término que exceda de seis años.» -/
def managerMayLet (specialPower : Bool) (years : Nat) : Bool := specialPower || decide (years ≤ 6)

/-- A manager without special power can let a dwelling for the five years of the law from a private landlord; for a company the extension to seven goes
    beyond six years. -/
theorem manager_and_minimum : managerMayLet false DwellingLeases.Landlord.naturalPerson.minimumYears = true ∧
    managerMayLet false DwellingLeases.Landlord.legalPerson.minimumYears = false := by decide

/-- Whether a lease under the Code alone binds the buyer of land.
    [CC art. 1549] «Con relación a terceros, no surtirán efecto los arrendamientos de bienes raíces que no se hallen debidamente inscritos en el
    Registro de la Propiedad.»
    [CC art. 1571] «El comprador de una finca arrendada tiene derecho a que termine el arriendo vigente al verificarse la venta, salvo pacto en
    contrario y lo dispuesto en la Ley Hipotecaria.» «Si el comprador usare de este derecho, el arrendatario podrá exigir que se le deje recoger los
    frutos de la cosecha que corresponda al año agrícola corriente y que el vendedor le indemnice los daños y perjuicios que se le causen.» -/
def bindsBuyerByCode (registered agreedOtherwise : Bool) : Bool := registered || agreedOtherwise

/-- The special law turns the rule round: the buyer of a shop is bound unless protected by the register, the buyer under the Code is free unless the
    register or a pact binds. -/
theorem sale_breaks_lease_only_by_the_code : buyerBound false = true ∧ bindsBuyerByCode false false = false := by decide

/-- [CC art. 1550] «Cuando en el contrato de arrendamiento de cosas no se prohíba expresamente, podrá el arrendatario subarrendar en todo o en parte la
    cosa arrendada, sin perjuicio de su responsabilidad al cumplimiento del contrato para con el arrendador.» -/
def subleaseByCode (expresslyForbidden : Bool) : Bool := !expresslyForbidden

/-- Silence of the contract lets the tenant of a thing sublet it, and never the tenant of a home. -/
theorem silence_on_sublease (part : Bool) (p r : NatCents) :
    subleaseByCode false = true ∧ DwellingLeases.subleaseAllowed false part p r = false := ⟨rfl, by simp [DwellingLeases.subleaseAllowed]⟩

/-- What the subtenant owes the landlord directly, with whom there is no contract; `priceDue`: unpaid price of the sublease at the time of the demand;
    `paidInAdvance`: what was paid to the tenant before it was due and not by custom, which does not count as paid. Whether the claim stops at what the tenant
    owes for the lease the article does not say.
    [CC art. 1551] «Sin perjuicio de su obligación para con el subarrendador, queda el subarrendatario obligado a favor del arrendador por todos los actos
    que se refieran al uso y conservación de la cosa arrendada en la forma pactada entre el arrendador y el arrendatario.»
    [CC art. 1552] «El subarrendatario queda también obligado para con el arrendador por el importe del precio convenido en el subarriendo que se halle
    debiendo al tiempo del requerimiento, considerando no hechos los pagos adelantados, al no haberlos verificado con arreglo a la costumbre.» -/
def subtenantOwesLandlord (priceDue paidInAdvance : NatCents) (advanceByCustom : Bool) : NatCents :=
  priceDue + if advanceByCustom then 0 else paidInAdvance

theorem subtenant_example :
    subtenantOwesLandlord (euros 500) (euros 1500) false = euros 2000 ∧ subtenantOwesLandlord (euros 500) (euros 1500) true = euros 500 := by decide

/-! ## Duties and repairs -/

/-- Duties under the Code; both sides may agree otherwise unless a special law forbids it.
    [CC art. 1554] «A hacer en ella durante el arrendamiento todas las reparaciones necesarias a fin de conservarla en estado de servir para el uso a
    que ha sido destinada.» «A mantener al arrendatario en el goce pacífico del arrendamiento por todo el tiempo del contrato.»
    [CC art. 1555] «A pagar el precio del arrendamiento en los términos convenidos.» «A pagar los gastos que ocasione la escritura del contrato.» -/
inductive Duty where
  | delivery | repairs | peacefulUse
  | price | carefulUse | costOfDeed
  deriving DecidableEq, Repr

def Duty.ofLandlord : Duty → Bool
  | .delivery | .repairs | .peacefulUse => true
  | .price | .carefulUse | .costOfDeed => false

/-- The cost of the deed falls on the tenant by the Code; for a dwelling the special law forbids to pass on what the contract costs. -/
theorem cost_of_contract (w : Bool) : Duty.costOfDeed.ofLandlord = false ∧ DwellingRent.Charge.agencyOrContract.onTenant w = false := ⟨rfl, rfl⟩

/-- What the party in the right can ask for. [CC art. 1556] «Si el arrendador o el arrendatario no cumplieren las obligaciones expresadas en los
    artículos anteriores, podrán pedir la rescisión del contrato y la indemnización de daños y perjuicios, o sólo esto último, dejando el contrato
    subsistente.» -/
inductive Remedy where
  | endAndDamages
  | damagesOnly
  deriving DecidableEq, Repr

/-- Days of urgent repair without reduction of the rent.
    [CC art. 1558] «Si la reparación dura más de cuarenta días, debe disminuirse el precio del arriendo a proporción del tiempo y de la parte de la
    finca de que el arrendatario se vea privado.»
    [L:1994:29 art. 21] «Si la obra durase más de veinte días, habrá de disminuirse la renta en proporción a la parte de la vivienda de la que el
    arrendatario se vea privado.» -/
def daysWithoutReduction (urbanLaw : Bool) : Nat := if urbanLaw then 20 else 40

def rentReduced (urbanLaw : Bool) (days : Nat) : Bool := decide (daysWithoutReduction urbanLaw < days)

/-- Repairs of three to six weeks: the shopkeeper pays less rent, the tenant of a thing under the Code does not. -/
theorem weeks_that_differ (d : Nat) (h : 20 < d) (k : d ≤ 40) : rentReduced true d = true ∧ rentReduced false d = false := by
  constructor
  · exact decide_eq_true h
  · exact decide_eq_false (by simp [daysWithoutReduction]; omega)

/-- The tenant may end the lease if [CC art. 1558] «la obra es de tal naturaleza que hace inhabitable la parte que el arrendatario y su familia
    necesitan para su habitación». -/
def tenantMayEndForWorks (neededRoomsUninhabitable : Bool) : Bool := neededRoomsUninhabitable

/-- Who bears damage of the thing.
    [CC art. 1562] «A falta de expresión del estado de la finca al tiempo de arrendarla, la ley presume que el arrendatario la recibió en buen estado,
    salvo prueba en contrario.»
    [CC art. 1563] «El arrendatario es responsable del deterioro o pérdida que tuviere la cosa arrendada, a no ser que pruebe haberse ocasionado sin
    culpa suya.» -/
def tenantLiable (stateRecordedBadAtStart provedBadAtStart provedNoFault : Bool) : Bool :=
  !stateRecordedBadAtStart && !provedBadAtStart && !provedNoFault

/-- Reduction of the rent of land for a lost harvest, if the contract does not say otherwise.
    [CC art. 1575] «El arrendatario no tendrá derecho a rebaja de la renta por esterilidad de la tierra arrendada o por pérdida de frutos proveniente de
    casos fortuitos ordinarios; pero sí, en caso de pérdida de más de la mitad de frutos, por casos fortuitos extraordinarios e imprevistos, salvo
    siempre el pacto especial en contrario.»
    [CC art. 1576] «Tampoco tiene el arrendatario derecho a rebaja de la renta cuando los frutos se han perdido después de estar separados de su raíz o
    tronco.» -/
def harvestReduction (lostPercent : Nat) (extraordinaryUnforeseen separatedFromRoot excludedByContract : Bool) : Bool :=
  decide (50 < lostPercent) && extraordinaryUnforeseen && !separatedFromRoot && !excludedByContract

/-! ## Duration under the Code -/

/-- How the rent is fixed when no term was agreed. -/
inductive RentPeriod where
  | year
  | month
  | day
  deriving DecidableEq, Repr

/-- [CC art. 1581] «Si no se hubiese fijado plazo al arrendamiento, se entiende hecho por años cuando se ha fijado un alquiler anual, por meses cuando
    es mensual, por días cuando es diario. En todo caso cesa el arrendamiento, sin necesidad de requerimiento especial, cumplido el término.»
    [CC art. 1577] «El arrendamiento de un predio rústico, cuando no se fija su duración, se entiende hecho por todo el tiempo necesario para la
    recolección de los frutos que toda la finca arrendada diere en un año o pueda dar por una vez, aunque pasen dos o más años para obtenerlos.» For
    farms see first `Civil/FarmLeases.lean`. -/
def RentPeriod.span : RentPeriod → Span
  | .year => .years 1
  | .month => .months 1
  | .day => .days 1

/-- [CC art. 1565] «Si el arrendamiento se ha hecho por tiempo determinado, concluye el día prefijado sin necesidad de requerimiento.» -/
def endsOn (start : Date) (agreedEnd : Option Date) (period : RentPeriod) : Date := agreedEnd.getD (civilExpiry start period.span)

/-- Tacit new lease (*tácita reconducción*): the tenant stays with the consent of the landlord.
    [CC art. 1566] «Si al terminar el contrato, permanece el arrendatario disfrutando quince días de la cosa arrendada con aquiescencia del arrendador,
    se entiende que hay tácita reconducción por el tiempo que establecen los artículos 1.577 y 1.581, a menos que haya precedido requerimiento.» -/
def tacitNewLease (ended today : Date) (stillUses landlordAcquiesces noticeGivenBefore : Bool) : Prop :=
  ended.addDays 15 ≤ today ∧ stillUses = true ∧ landlordAcquiesces = true ∧ noticeGivenBefore = false

instance (e t : Date) (a b c : Bool) : Decidable (tacitNewLease e t a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- End of the first period of the tacit lease. Its length follows the rent, not the first contract. -/
def tacitLeaseEnds (ended : Date) (period : RentPeriod) : Date := civilExpiry ended period.span

/-- A shop let for ten years at a monthly rent goes on by the month after the term, at a yearly rent by the year. -/
theorem ten_years_then_a_month :
    tacitLeaseEnds ⟨2026, 11, 30⟩ .month = ⟨2026, 12, 30⟩ ∧ tacitLeaseEnds ⟨2026, 11, 30⟩ .year = ⟨2027, 11, 30⟩ ∧
    tacitNewLease ⟨2026, 11, 30⟩ ⟨2026, 12, 15⟩ true true false ∧ ¬ tacitNewLease ⟨2026, 11, 30⟩ ⟨2026, 12, 14⟩ true true false := by decide

/-- The tacit period of a yearly rent never ends before that of a monthly one. -/
theorem yearly_rent_binds_longer (e : Date) (h : Real e) : tacitLeaseEnds e .month ≤ tacitLeaseEnds e .year :=
  addMonths_mono e h (by decide)

/-- Guarantors of the first lease are free. [CC art. 1567] «En el caso de la tácita reconducción, cesan respecto de ella las obligaciones otorgadas por
    un tercero para la seguridad del contrato principal.» -/
def guarantorBound (tacitPeriod : Bool) : Bool := !tacitPeriod

/-- Grounds for eviction under the Code.
    [CC art. 1569] «Haber expirado el término convencional o el que se fija para la duración de los arrendamientos en los artículos 1.577 y 1.581.»
    «Falta de pago en el precio convenido.» «Infracción de cualquiera de las condiciones estipuladas en el contrato.» «Destinar la cosa arrendada a usos
    o servicios no pactados que la hagan desmerecer» -/
inductive EvictionGround where
  | termOver
  | rentUnpaid
  | conditionBroken
  | harmfulUse
  deriving DecidableEq, Repr

/-- Furniture let with a house or shop goes with it. [CC art. 1582] «el arrendamiento de éstos se entenderá por el tiempo que dure el de la finca arrendada» -/
def furnitureLeaseEnds (premisesEnd : Date) : Date := premisesEnd

/-! ## Business premises let before 9 May 1985 -/

/-- Years, counted from 1 January 1995, after which a lease in forced extension ends if the tenant is a company.
    [L:1994:29 art. dt-3] «Los arrendamientos de locales en los que se desarrollen actividades comerciales, en veinte años.» «Se exceptúan los locales cuya
    superficie sea superior a 2.500 metros cuadrados, en cuyo caso, la extinción se producirá en cinco años.» «De menos de 85.000 pesetas, en veinte años.»
    «Entre 85.001 y 130.000 pesetas, en quince años.» «Entre 130.001 y 190.000 pesetas, en diez años.» «De más de 190.000 pesetas, en cinco años.»
    `tax`: business tax of 1994 in pesetas. Reading adopted: 85.000 sharp, which the text forgets, goes with the class below. -/
def oldCompanyYears (commercial over2500SquareMetres : Bool) (tax : Nat) : Nat :=
  if commercial then (if over2500SquareMetres then 5 else 20)
  else if tax ≤ 85000 then 20 else if tax ≤ 130000 then 15 else if tax ≤ 190000 then 10 else 5

/-- [L:1994:29 art. dt-3] «Cuando en los diez años anteriores a dicha entrada en vigor se hubiera producido el traspaso del local de negocio, los plazos de
    extinción de los contratos se incrementarán en cinco años.» «los plazos previstos en el apartado 4, se incrementarán en cinco años» (the tenant asked
    for the update of the rent) Not modelled: an agreed term that ends later, which is kept. -/
def oldCompanyLeaseEnds (years : Nat) (transferredBefore rentUpdatedByTenant : Bool) : Date :=
  (⟨1995, 1, 1⟩ : Date).addYears (years + (if transferredBefore then 5 else 0) + if rentUpdatedByTenant then 5 else 0)

/-- By the act alone the last of them ended on 1 January 2025. -/
theorem old_company_leases_are_over (c o a b : Bool) (t : Nat) : oldCompanyLeaseEnds (oldCompanyYears c o t) a b ≤ ⟨2025, 1, 1⟩ := by
  have h : oldCompanyYears c o t ∈ [5, 10, 15, 20] := by
    unfold oldCompanyYears
    split
    · split <;> decide
    · split
      · decide
      · split
        · decide
        · split <;> decide
  revert h; generalize oldCompanyYears c o t = y
  intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;> decide

/-- What ends such a lease of a natural person. [L:1994:29 art. dt-3] «se extinguirán por su jubilación o fallecimiento, salvo que se subrogue su cónyuge y
    continúe la misma actividad desarrollada en el local» A descendant could follow only up to 1 January 2015: «hasta completar veinte años a contar desde
    la entrada en vigor de la ley». `twoTransfers`: the lease had changed hands twice already. -/
def oldPersonalLeaseEnds (retiredOrDead spouseContinues twoTransfers : Bool) : Bool := retiredOrDead && !(spouseContinues && !twoTransfers)

/-- Premises let from 9 May 1985 to 31 December 1994 have no forced extension by this act: after a tacit new lease title III governs.
    [L:1994:29 art. dt-1] «En el caso de tácita reconducción conforme a lo dispuesto en el artículo 1.566 del Código Civil, el arrendamiento renovado se
    regirá por las normas de la presente ley relativas a los arrendamientos para uso distinto al de vivienda.» -/
def premisesOf1985UnderThisAct (tacitlyRenewed : Bool) : Bool := tacitlyRenewed

end SpanishLaw.Civil.OtherLeases
