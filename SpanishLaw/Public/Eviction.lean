import SpanishLaw.Public.CivilProcedure
import SpanishLaw.Core.Months

/-!
# Eviction: stopping it by payment, vulnerable occupants, day of the *lanzamiento*

Proceedings to recover leased or occupied real estate: payment that ends them (*enervación*), the court's demand of ten days, what the occupant may still
object, the two stays for vulnerable persons, and the time to leave. The lease itself is in `Civil/DwellingLeases`, the sale of a mortgaged home in
`Foreclosure`.

COVERS L:2000:1 22, 441, 549, 704
COVERS RDL:2026:29 2
LEFT OUT L:2000:1 22: course of the incident; what housing is adequate; intervention of the administration beyond the two months
LEFT OUT L:2000:1 133: counting in general, in `Core.Terms` and `CivilProcedure`
LEFT OUT L:2000:1 437, 438: rules for all oral proceedings (`CivilTrial`); service of the demand; rent that falls due later
LEFT OUT L:2000:1 441: inheritance, new work, registered rights; notices to the authorities
LEFT OUT L:2000:1 444: causes outside leases and occupied dwellings
LEFT OUT L:2000:1 549: contents of the petition for enforcement
LEFT OUT RDL:2026:29 2: compensation of the claimant and its financing
-/

namespace SpanishLaw.Public.Eviction

open SpanishLaw.Core

/-! ## Paying to stop an eviction (*enervación*) -/

/-- Facts of an eviction for unpaid rent of land or buildings. `demanded` is the day of a demand in a form that proves it (*medio fehaciente*). -/
structure Eviction where
  filed : Date
  demanded : Option Date
  paidWhenFiled : Bool
  /-- A payment by the administration for a vulnerable tenant does not count.
      [L:2000:1 art. 22] «no computará como enervación anterior a los efectos de dicho apartado ni impedirá que la persona arrendataria pueda ejercer
      posteriormente, en su caso, la enervación ordinaria» -/
  stoppedOnceBefore : Bool
  /-- The earlier default was due to the landlord. -/
  thenFaultOfLandlord : Bool
  /-- All that is claimed and all that has fallen due until payment, within the time of the court order. -/
  paidAllWithinOrder : Bool
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 22] «con, al menos, treinta días de antelación a la presentación de la demanda y el pago no se hubiese efectuado al tiempo de dicha
    presentación» -/
def earlyDemandUnpaid (e : Eviction) : Bool :=
  !e.paidWhenFiled && (match e.demanded with
    | some d => decide (d.addDays 30 ≤ e.filed)
    | none => false)

/-- Whether payment ends the eviction and the lease goes on.
    [L:2000:1 art. 22] «paga al actor o pone a su disposición en el Tribunal o notarialmente, dentro del plazo conferido en el requerimiento, el importe
    de las cantidades reclamadas en la demanda y el de las que adeude en el momento de dicho pago enervador del desahucio»
    «Lo dispuesto en el párrafo anterior no será de aplicación cuando el arrendatario hubiera enervado el desahucio en una ocasión anterior, excepto
    que el cobro no hubiera tenido lugar por causas imputables al arrendador, ni cuando el arrendador hubiese requerido de pago al
    arrendatario por cualquier medio fehaciente» -/
def paymentStopsEviction (e : Eviction) : Bool :=
  e.paidAllWithinOrder && !(e.stoppedOnceBefore && !e.thenFaultOfLandlord) && !earlyDemandUnpaid e

/-- After a demand thirty days before the claim the tenant can no longer save the lease in court, however much he pays. -/
theorem early_demand_closes_door (e : Eviction) (d : Date) (hd : e.demanded = some d) (h : d.addDays 30 ≤ e.filed)
    (u : e.paidWhenFiled = false) : paymentStopsEviction e = false := by
  simp [paymentStopsEviction, earlyDemandUnpaid, hd, h, u]

/-- Demand on 2 March: a claim filed on 31 March still leaves the tenant the payment, one on 1 April does not. -/
theorem demand_examples :
    paymentStopsEviction ⟨⟨2026, 3, 31⟩, some ⟨2026, 3, 2⟩, false, false, false, true⟩ = true ∧
    paymentStopsEviction ⟨⟨2026, 4, 1⟩, some ⟨2026, 3, 2⟩, false, false, false, true⟩ = false := by decide

/-- Costs when payment stops the eviction. [L:2000:1 art. 22] «condenará al arrendatario al pago de las costas devengadas, salvo que las rentas y
    cantidades debidas no se hubiesen cobrado por causas imputables al arrendador» -/
def tenantPaysCostsAfterPayment (landlordCausedNonPayment : Bool) : Bool := !landlordCausedNonPayment

/-- What the administration does for a tenant in economic vulnerability, in proceedings from 8 October 2026 to which art. 22.6 applies.
    Proceedings already begun are caught too as long as nobody has been put out.
    [RDL:2026:29 art. dt-2] «siempre que no se hubiera practicado el lanzamiento» «antes de continuar el proceso, independientemente de la fase en la que se encuentre, deberá
    darse cumplimiento a la nueva obligación de enervación extraordinaria» -/
inductive AdministrationAnswer where
  | adequateHousing
  | fullPayment
  | nothing
  deriving DecidableEq, Repr

inductive VulnerableOutcome where
  | proceedingsGoOn
  | endedLeaseStands
  /-- The administration owes the rent, no eviction, the lease runs to its end while the vulnerability lasts. -/
  | administrationOwes
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 22] «no aplicándose para el supuesto previsto en el artículo 2.1 del Real Decreto-ley 29/2026»
    «dispondrá de un plazo máximo e improrrogable de dos meses desde la notificación para ofrecer una alternativa habitacional adecuada o, en defecto
    de esta, efectuar el pago o la consignación» «se declarará enervada la acción y terminado el procedimiento, manteniéndose vigente el contrato de
    arrendamiento» «quedará subrogada automáticamente en la posición deudora del arrendatario, y no habrá lugar para el lanzamiento»
    Reading: the two months are a time limit of the code, so that an end on a day on which courts do not sit moves on.
    [L:2000:1 art. 133] «Los plazos que concluyan en sábado, domingo u otro día inhábil se entenderán prorrogados hasta el siguiente hábil.» -/
def administrationUntil (p : Place) (notified : Date) : Date := courtExpiry p false notified (.months 2)

def vulnerableOutcome (p : Place) (notified answered : Date) : AdministrationAnswer → VulnerableOutcome
  | .nothing => .administrationOwes
  | .adequateHousing => if answered ≤ administrationUntil p notified then .proceedingsGoOn else .administrationOwes
  | .fullPayment => if answered ≤ administrationUntil p notified then .endedLeaseStands else .administrationOwes

/-- Told on 15 June 2027, the administration has until 1 September: the two months end in August. -/
theorem administration_over_summer : administrationUntil .plain ⟨2027, 6, 15⟩ = ⟨2027, 9, 1⟩ := by decide

/-- Only an offer of housing within two months lets the eviction go on. -/
theorem eviction_goes_on_only_with_housing (p : Place) (n a : Date) (x : AdministrationAnswer) (h : vulnerableOutcome p n a x = .proceedingsGoOn) :
    x = .adequateHousing ∧ a ≤ administrationUntil p n := by
  cases x with
  | nothing => simp [vulnerableOutcome] at h
  | adequateHousing =>
      refine ⟨rfl, ?_⟩
      by_cases c : a ≤ administrationUntil p n
      · exact c
      · simp [vulnerableOutcome, c] at h
  | fullPayment => by_cases c : a ≤ administrationUntil p n <;> simp [vulnerableOutcome, c] at h

/-! ## The court's demand and the defences -/

/-- What the tenant does within ten court days of the demand in an eviction for unpaid rent. -/
inductive TenantAnswer where
  | leaves
  | paysAll
  | opposes
  | silent
  deriving DecidableEq, Repr

inductive AfterDemand where
  /-- Ended by decree; the clerk states that the property is free. The debt can be enforced on request. -/
  | endedPropertyReturned
  | paymentDecides
  | hearing
  /-- Ended by decree; eviction on the day already fixed, without further notice. -/
  | evictionOnFixedDay
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 438] «requerirá a la persona demandada para que, en el plazo de diez días, desaloje el inmueble, pague al actor o, en caso de pretender la
    enervación, pague la totalidad de lo que deba» «Si el demandado no atendiere el requerimiento de pago o no compareciere para oponerse o allanarse, el letrado o
    letrada de la Administración de Justicia dictará decreto dando por terminado el juicio de desahucio y se procederá al lanzamiento en el día y la hora
    fijadas.» «la falta de oposición al requerimiento supondrá la prestación de su consentimiento a la resolución del contrato de arrendamiento»
    «Si el demandado formulara oposición, se celebrará la vista en la fecha señalada.» -/
def afterDemand : TenantAnswer → AfterDemand
  | .leaves => .endedPropertyReturned
  | .paysAll => .paymentDecides
  | .opposes => .hearing
  | .silent => .evictionOnFixedDay

def demandDays : Nat := 10

/-- A tenant who wants a lawyer free of charge asks earlier than he has to answer.
    [L:2000:1 art. 438] «en caso de solicitar asistencia jurídica gratuita el demandado, deberá hacerlo en los tres días siguientes a la práctica del requerimiento» -/
def legalAidDays : Nat := 3

/-- Demand served on Monday 1 June 2026: legal aid until 4 June, payment or opposition until 15 June. -/
theorem demand_calendar :
    courtDaysExpiry .plain false ⟨2026, 6, 1⟩ legalAidDays = ⟨2026, 6, 4⟩ ∧
    courtDaysExpiry .plain false ⟨2026, 6, 1⟩ demandDays = ⟨2026, 6, 15⟩ := by decide

/-- Offer of the landlord in the claim to forgive the debt if the tenant leaves; the time counts from the notice of the claim.
    [L:2000:1 art. 437] «asume el compromiso de condonar al arrendatario todo o parte de la deuda y de las costas, con expresión de la cantidad concreta,
    condicionándolo al desalojo voluntario de la finca dentro del plazo que se indique por el arrendador, que no podrá ser inferior al plazo de quince días desde que se
    notifique la demanda» -/
def forgivenessOfferValid (days : Nat) (amountStated : Bool) : Bool := decide (15 ≤ days) && amountStated

/-- Grounds that an occupant raises, and in which proceedings.
    [L:2000:1 art. 444] «sólo se permitirá al demandado alegar y probar el pago o las circunstancias relativas a la procedencia de la enervación» «la oposición del demandado
    podrá fundarse exclusivamente en la existencia de título suficiente frente al actor para poseer la vivienda o en la falta de título por parte del actor» -/
inductive Defence where
  | paid
  | paymentMayStopIt
  | titleToPossess
  | claimantHasNoTitle
  | defectsOfProperty
  | setOff
  deriving DecidableEq, Repr

inductive Proceedings where
  | unpaidRent
  | endOfTerm
  /-- Recovery of a dwelling of which the claimant was deprived without consent, second paragraph of art. 250.1.4. -/
  | occupiedDwelling
  deriving DecidableEq, Repr

/-- For the end of the term the article sets no limit. -/
def defenceHeard : Proceedings → Defence → Bool
  | .unpaidRent, .paid | .unpaidRent, .paymentMayStopIt => true
  | .unpaidRent, _ => false
  | .occupiedDwelling, .titleToPossess | .occupiedDwelling, .claimantHasNoTitle => true
  | .occupiedDwelling, _ => false
  | .endOfTerm, _ => true

/-- A tenant who withholds the rent because of defects cannot say so in the eviction. -/
theorem defects_not_heard : defenceHeard .unpaidRent .defectsOfProperty = false ∧ defenceHeard .unpaidRent .setOff = false := by decide

/-! ## Immediate recovery of an occupied dwelling -/

/-- [L:2000:1 art. 250] «siempre que se hayan visto privados de ella sin su consentimiento, la persona física que sea propietaria o poseedora legítima por otro título, las
    entidades sin ánimo de lucro con derecho a poseerla y las entidades públicas propietarias o poseedoras legítimas de vivienda social» -/
inductive Owner where
  | naturalPerson
  | nonProfit
  | publicSocialHousing
  | company
  deriving DecidableEq, Repr

def mayAskImmediateRecovery : Owner → Bool
  | .company => false
  | _ => true

/-- Order to leave at the start of the proceedings.
    [L:2000:1 art. 441] «se requerirá a sus ocupantes para que aporten, en el plazo de cinco días desde la notificación de aquella, título que justifique su situación
    posesoria» «Si no se aportara justificación suficiente, el tribunal ordenará mediante auto el desalojo de los ocupantes y la inmediata entrega de la posesión de la
    vivienda al demandante, siempre que el título que se hubiere acompañado a la demanda fuere bastante para la acreditación de su derecho a poseer y sin perjuicio de lo
    establecido en los apartados 5, 6 y 7 de este mismo artículo» -/
def immediateOrder (o : Owner) (requested claimantTitle occupantTitle : Bool) : Bool :=
  mayAskImmediateRecovery o && requested && claimantTitle && !occupantTitle

/-! ## Stay for vulnerability: the general rule -/

/-- Household as the court may look at it, in cents a month. -/
structure Household where
  /-- Income of the household. -/
  income : NatCents
  rent : NatCents
  /-- Electricity, gas, water and telecommunications. -/
  supplies : NatCents
  /-- Children maintained, those with a disability of 33 % or more not among them. -/
  children : Nat
  childrenWithDisability : Nat
  singleParent : Bool
  /-- Persons over 65 or dependent. -/
  elderlyOrDependent : Nat
  /-- A member has a recognised disability of 33 % or more, dependency or an illness that excludes work for good. -/
  graveCondition : Bool
  deriving DecidableEq, Repr

/-- Limit of the income in hundredths of the monthly IPREM.
    [L:2000:1 art. 441] «el límite de 3 veces el Indicador Público de Renta de Efectos Múltiples mensual (en adelante IPREM)» «Este límite se incrementará en 0,3 veces el
    IPREM por cada hijo a cargo en la unidad familiar.» «será de 0,35 veces el IPREM por cada hijo en el caso de unidad familiar monoparental o en el caso de cada hijo con
    discapacidad igual o superior al 33 por ciento» «Este límite se incrementará en 0,2 veces el IPREM por cada persona mayor de 65 años» «el límite previsto en la letra
    a) será de 5 veces el IPREM, sin perjuicio de los incrementos acumulados por hijo a cargo»
    Reading: the raise for elderly persons is added to the five times too. -/
def limitHundredths (h : Household) : Nat :=
  (if h.graveCondition then 500 else 300) + h.children * (if h.singleParent then 35 else 30) + h.childrenWithDisability * 35 + h.elderlyOrDependent * 20

/-- Indicator that the court may use, for the monthly IPREM of the year (an input).
    [L:2000:1 art. 441] «el importe de la renta, si se trata de un juicio de desahucio por falta de pago, más el de los suministros de electricidad, gas, agua y
    telecomunicaciones suponga más del 30 por 100 de los ingresos de la unidad familiar y que el conjunto de dichos ingresos no alcance» -/
def economicallyVulnerable (iprem : NatCents) (forUnpaidRent : Bool) (h : Household) : Bool :=
  decide (30 * h.income < 100 * ((if forUnpaidRent then h.rent else 0) + h.supplies)) && decide (100 * h.income < limitHundredths h * iprem)

/-- More children never take a household out of the indicator. -/
theorem more_children_no_harm (i : NatCents) (f : Bool) (h : Household) (n : Nat) (v : economicallyVulnerable i f h = true) :
    economicallyVulnerable i f { h with children := h.children + n } = true := by
  unfold economicallyVulnerable at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  refine ⟨v.1, Nat.lt_of_lt_of_le v.2 (Nat.mul_le_mul_right _ ?_)⟩
  unfold limitHundredths
  have := Nat.mul_le_mul_right (if h.singleParent then 35 else 30) (Nat.le_add_right h.children n)
  dsimp only
  omega

/-- FINDING: in an eviction at the end of the term the rent does not count towards the 30 per cent, so that the same household passes the
    test in one case and fails it in the other: a family that pays 700 of its 1 500 euros in rent and 150 for supplies is vulnerable if it stops paying, not if its lease ends. -/
theorem rent_counts_only_when_unpaid :
    let h : Household := ⟨euros 1500, euros 700, euros 150, 1, 0, false, 0, false⟩
    economicallyVulnerable (euros 600) true h = true ∧ economicallyVulnerable (euros 600) false h = false := by decide

/-- Longest stay in months while the authorities act.
    [L:2000:1 art. 441] «durante un plazo máximo de suspensión de dos meses si el demandante es una persona física o de cuatro meses si se trata de una persona jurídica» «Una
    vez adoptadas las medidas por las Administraciones Públicas competentes o transcurrido el plazo máximo de suspensión previsto en el párrafo anterior, se alzará
    ésta automáticamente» -/
def generalStayMonths (claimantNaturalPerson : Bool) : Nat := if claimantNaturalPerson then 2 else 4

/-- Paragraphs of art. 439 in force, and those to which art. 441.5 sends for claims by large holders of dwellings. -/
def article439InForce : List Nat := [1, 2, 3, 4, 5, 6, 8]

/-- FINDING: a reference that is dead in part. The rule for large holders names paragraphs 6 and 7 of art. 439. The Constitutional Court annulled paragraph 7 and letter c) of
    paragraph 6, which asked for the document on vulnerability; letters a) and b) of paragraph 6 stay. No claimant has to file that document any more, so the special notice to
    the authorities works only when a large holder files it of his own accord.
    [L:2000:1 art. 441] «En los casos previstos por los apartados 6 y 7 del artículo 439, cuando la parte actora sea una gran tenedora de vivienda y hubiera presentado
    junto con la demanda documento acreditativo de la vulnerabilidad de la parte demandada» -/
theorem dead_reference_to_439 : ¬ (∀ n ∈ [6, 7], n ∈ article439InForce) := by decide

/-! ## Stay until the end of 2030 -/

inductive Claimant where
  /-- Buys real estate or unpaid mortgage loans clearly below value, to escape the social function of housing or to maximise profit. -/
  | speculative
  /-- Public bodies and companies whose object is social housing. -/
  | publicSocialHousing
  | naturalPerson (dwellings : Nat) (largeHolder : Bool)
  | otherLegalPerson
  deriving DecidableEq, Repr

/-- Situation of the defendant: vulnerable by report of the social services or by the criteria above, and without another home. -/
structure Occupant where
  vulnerable : Bool
  noOtherHome : Bool
  /-- The authorities have offered adequate housing, before or when the court asked them for a report; no answer, or the answer that there is none, is `false`. Housing that the
      defendant refuses without a just cause counts as offered. -/
  housingOffered : Bool
  deriving DecidableEq, Repr

/-- Whether the court stays the proceedings, also after judgment while the eviction has not taken place. `extraordinaryPayment` tells that art. 22.6 of the code applies,
    `claimantPrevails` that the court puts the claimant's own vulnerability first.
    [RDL:2026:29 art. 2] «hasta el 31 de diciembre de 2030, para los procesos en los que actúe como demandante toda entidad con o sin personalidad jurídica dedicada a adquirir
    inmuebles o carteras de préstamo hipotecarios impagados por un precio claramente inferior a su valor de tasación de mercado»
    «sin resultar de aplicación a entes públicos territoriales» «el tribunal suspenderá por auto el proceso»
    «solo en aquellos casos en los que no resulte de aplicación lo dispuesto en el artículo 5.Dos» «En caso de que no se reciba respuesta o se informe de que no se cuenta con
    ellos, el tribunal suspenderá el proceso hasta que tales medidas sean adoptadas y se garantice una alternativa habitacional adecuada»
    «No procederá la suspensión cuando el tribunal aprecie, atendidas las circunstancias concurrentes, que debe prevalecer la situación de vulnerabilidad económica o
    habitacional de la parte demandante, salvo que se trate de una persona jurídica, o de una persona física que tenga la condición de gran tenedor.»
    «Tampoco prevalecerá la situación de vulnerabilidad económica de la parte demandada cuando la parte demandante sea una persona física titular de dos o menos viviendas.» -/
def stayUntil2030 (today : Date) (c : Claimant) (o : Occupant) (extraordinaryPayment : Bool) (claimantPrevails : Finding) : Option Bool :=
  if !(decide ((⟨2026, 10, 8⟩ : Date) ≤ today) && decide (today ≤ ⟨2030, 12, 31⟩) && o.vulnerable && o.noOtherHome) then some false
  else match c with
    | .speculative => some true
    | .naturalPerson n large =>
        if extraordinaryPayment || o.housingOffered || decide (n ≤ 2) then some false
        else if large then some true else claimantPrevails.decide false true
    | .otherLegalPerson | .publicSocialHousing => some (!extraordinaryPayment && !o.housingOffered)

/-- Against an owner of two dwellings, a natural person, this stay is never given. -/
theorem small_owner_not_stayed (t : Date) (n : Nat) (h : n ≤ 2) (l : Bool) (o : Occupant) (x : Bool) (f : Finding) :
    stayUntil2030 t (.naturalPerson n l) o x f = some false := by
  simp [stayUntil2030, h]

/-- For the same tenant the speculative buyer is stayed even when the authorities offer a home, the ordinary company is not. Reading: an offer is not yet another home
    (`noOtherHome`); only paragraph 2 names it beside the lack of a home, and paragraph 1 is silent.
    [RDL:2026:29 art. 2] «y no tenga alternativa habitacional, y la Administración pública competente no haya ofrecido una alternativa habitacional digna y adecuada» -/
theorem speculative_worse_off :
    stayUntil2030 ⟨2027, 5, 3⟩ .speculative ⟨true, true, true⟩ false .denied = some true ∧
    stayUntil2030 ⟨2027, 5, 3⟩ .otherLegalPerson ⟨true, true, true⟩ false .denied = some false := by decide

/-- Last day of this stay for claimants other than the speculative ones; it is reviewed every twelve months. Reading: a stay already ordered ends with the regime
    on 31 December 2030; the text gives that day for the regime and three years for the stay.
    [RDL:2026:29 art. 2] «La suspensión acordada será revisada por el tribunal cada doce meses» «transcurran tres años desde que se acordó la suspensión»
    «La suspensión se alzará cuando desaparezca la vulnerabilidad, se ponga a disposición una alternativa habitacional adecuada y efectiva o la parte demandada la rechace sin
    causa justificada» -/
def stayLastDay (ordered : Date) : Date := Date.min (ordered.addYears 3) ⟨2030, 12, 31⟩

theorem stay_ends_2030 (d : Date) : stayLastDay d ≤ ⟨2030, 12, 31⟩ := Date.min_le_right _ _

/-! ## The day of the eviction -/

/-- Days to wait after the judgment; `none` is a judgment of another kind. The twenty days do not hold for evictions for rent or at the end of the term, nor for an occupied dwelling when the occupants did not answer.
    [L:2000:1 art. 549] «El plazo de espera legal al que se refiere el artículo anterior no será de aplicación en la ejecución de resoluciones de condena de desahucio por falta de
    pago de rentas o cantidades debidas, o por expiración legal o contractual del plazo» «No obstante, cuando se trate de vivienda habitual, con carácter previo al
    lanzamiento deberá haberse procedido en los términos de los apartados 5, 6 y 7 del artículo 441 de esta ley.»
    [L:2000:1 art. 438] «si el demandado o demandados no contestaran a la parte demanda en el plazo legalmente previsto» «sin necesidad de que transcurra el plazo de veinte días previsto en
    el artículo 548» -/
def waitingDays (answered : Bool) : Option Proceedings → Nat
  | some .unpaidRent | some .endOfTerm => 0
  | some .occupiedDwelling => if answered then 20 else 0
  | none => 20

/-- An occupant who answers the claim, even without success, gains the twenty days; a tenant who does not pay never has them. -/
theorem answer_gains_twenty_days : waitingDays true (some .occupiedDwelling) = 20 ∧ waitingDays true (some .unpaidRent) = 0 := by decide

/-- What must have happened before the occupant is put out. -/
structure Execution where
  requested : Bool
  habitualDwelling : Bool
  vulnerabilityChecked : Bool
  dayAndHourFixed : Bool
  deriving DecidableEq, Repr

/-- The request in the claim itself is enough. [L:2000:1 art. 549] «la solicitud de su ejecución en la demanda de desahucio será suficiente para la ejecución directa de dichas
    resoluciones, sin necesidad de ningún otro trámite para proceder al lanzamiento en el día y hora exacta señalados»
    [L:2000:1 art. 438] «se deberá incluir el día y hora exacta en que tendrá lugar el mismo» -/
def mayEvict (e : Execution) : Bool :=
  e.requested && e.dayAndHourFixed && (!e.habitualDwelling || e.vulnerabilityChecked)

theorem home_needs_check (e : Execution) (h : e.habitualDwelling = true) (m : mayEvict e = true) : e.vulnerabilityChecked = true := by
  simp [mayEvict, h] at m; exact m.2

/-- Under other titles (reading: evictions under a lease have a day fixed beforehand and art. 549 of their own) those who live there get a month, extended once at most.
    [L:2000:1 art. 704] «Cuando el inmueble cuya posesión se deba entregar fuera vivienda habitual del ejecutado o de quienes de él dependan, el Letrado de la Administración de Justicia les
    dará un plazo de un mes para desalojarlo. De existir motivo fundado, podrá prorrogarse dicho plazo un mes más.» «para que, en el plazo de diez días, presenten los títulos
    que justifiquen su situación» (third persons) -/
def monthsToLeave (habitualDwelling groundsToExtend : Bool) : Nat :=
  if habitualDwelling then (if groundsToExtend then 2 else 1) else 0

end SpanishLaw.Public.Eviction
