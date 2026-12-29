import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months

/-!
# Opening hours of shops

Ley 1/2004: freedom of the retailer, what the Autonomous Communities may restrict and how far, Sundays and holidays, shops with full freedom, tourist areas. Sales and promotions are in `Business/Retail.lean`.
The laws of the communities fix the actual hours, days and fines; what they say is an input here, checked against the limits of the State act. The act says nothing of clauses by which a retailer binds himself towards a landlord or franchisor to open or to close:
no definition here answers whether such a clause is valid.

COVERS L:2004:1 1-6, da-1, da-2, da-3, dt-1, dt-2
LEFT OUT L:2004:1 2: principle of the competence of the communities; used in every definition
LEFT OUT L:2004:1 3: duties to inform the public about hours, which a community may add
LEFT OUT L:2004:1 dt-1: areas that were tourist areas before 2005 stay so; an input
-/

namespace SpanishLaw.Business.ShopHours

open SpanishLaw.Core

/-- What a community has ruled; `none` where it did not use its power.
    [L:2004:1 art. 1] «Dentro del marco definido por esta Ley y por el que, en su caso, desarrollen las Comunidades Autónomas, cada comerciante determinará con plena libertad el horario de apertura y cierre de sus establecimientos comerciales de venta y distribución de mercancías, así como los días festivos de apertura y el número de horas diarias o semanales en los que ejercerá su actividad.» -/
structure RegionalRule where
  /-- Most hours a shop may open on all the working days of a week together. -/
  weeklyHours : Option Nat
  /-- Another number of Sundays and holidays than that of the act. -/
  holidayCount : Option Nat
  /-- The Sundays and holidays on which shops may open in the year, if the community has named them. -/
  holidays : Option (List Date)
  deriving DecidableEq, Repr

/-- A cap below ninety hours is not allowed. [L:2004:1 art. 3] «El horario global en que los comercios podrán desarrollar su actividad durante el conjunto de días laborables de la semana no podrá restringirse por las Comunidades Autónomas a menos de 90 horas.» -/
def hoursCapLawful (hours : Nat) : Bool := decide (90 ≤ hours)

/-- Sixteen days a year, unless the community sets another number, which may not be under ten.
    [L:2004:1 art. 4] «El número mínimo de domingos y días festivos en los que los comercios podrán permanecer abiertos al público será de dieciséis.» «Las Comunidades Autónomas podrán modificar dicho número en atención a sus necesidades comerciales, incrementándolo o reduciéndolo, sin que en ningún caso se pueda limitar por debajo de diez el número mínimo de domingos y festivos de apertura autorizada.» -/
def holidayMinimum (r : RegionalRule) : Nat := r.holidayCount.getD 16

def RegionalRule.lawful (r : RegionalRule) : Bool :=
  r.weeklyHours.all hoursCapLawful && decide (10 ≤ holidayMinimum r) && r.holidays.all (fun l => decide (holidayMinimum r ≤ l.eraseDups.length))

/-- Whether so many hours on the working days of a week are allowed to an ordinary shop. The hours of each day are for the retailer. Where the community set no cap there is none.
    [L:2004:1 art. 3] «El horario de apertura y cierre dentro de los días laborables de la semana será libremente decidido por cada comerciante, respetando siempre el límite máximo del horario global que, en su caso, se establezca por la Comunidad Autónoma.»
    [L:2004:1 art. da-1] «En caso de que las Comunidades Autónomas decidan no hacer uso de la opción que les confiere el apartado 1 del artículo 3, se entenderá que los comerciantes disponen de plena libertad para determinar las horas de apertura de sus establecimientos.» -/
def weekAllowed (r : RegionalRule) (hours : Nat) : Bool := r.weeklyHours.all (fun cap => decide (hours ≤ cap))

/-- Whether an ordinary shop may open on a Sunday or holiday; the hours of that day are its own choice. Where the community did not name the days every one is free.
    [L:2004:1 art. 4] «La determinación de los domingos o días festivos en los que podrán permanecer abiertos al público los comercios, con el mínimo anual antes señalado, corresponderá a cada Comunidad Autónoma para su respectivo ámbito territorial.» «Cada comerciante determinará libremente el horario correspondiente a cada domingo o día festivo en que ejerza su actividad.»
    [L:2004:1 art. da-2] «En caso de que las Comunidades Autónomas decidan no ejercitar las opciones que les confiere el apartado 4 del artículo 4, se entenderá que los comerciantes disponen de plena libertad para determinar los domingos y festivos de apertura de sus establecimientos.» -/
def holidayAllowed (r : RegionalRule) (d : Date) : Bool := r.holidays.all (fun l => l.contains d)

/-- Sundays and holidays the community must look at first when it names the days; an order of priority, not a right of the shop to open on them.
    [L:2004:1 art. 4] «las Comunidades Autónomas deberán atender de forma prioritaria al atractivo comercial de los días para los consumidores» «La apertura en al menos un día festivo cuando se produzca la coincidencia de dos o más días festivos continuados.» «La apertura en los domingos y festivos correspondientes a los períodos de rebajas.» «La apertura en los domingos y festivos de mayor afluencia turística en la Comunidad Autónoma.» «La apertura en los domingos o festivos de la campaña de Navidad.» -/
inductive PriorityDay where
  | oneOfAdjacentHolidays | salesPeriod | touristPeak | christmasCampaign
  deriving DecidableEq, Repr

/-! ## Shops with full freedom -/

inductive Goods where
  | pastry | bread | readyMeals | press | fuel | flowersAndPlants
  /-- Chemist's shop or tobacconist, each with rules of its own. -/
  | pharmacy | tobaccoShop
  /-- Only cultural goods: the community may have special rules on their hours. -/
  | culturalOnly
  | other
  deriving DecidableEq, Repr

/-- `goods`: what the shop mainly sells. Areas in square metres, useful, for showing and selling to the public. -/
structure Shop where
  goods : Goods
  area : Nat
  /-- The firm or its distribution group is not a small or medium-sized enterprise. -/
  ofLargeGroup : Bool
  hoursADay : Nat
  /-- Shares its offer about evenly between books, press, food, records, videos, toys, gifts and sundries. -/
  mixedOffer : Bool
  atBorderPoint : Bool
  /-- In a station or a means of transport by land, sea or air. -/
  inTransport : Bool
  /-- In an area declared (or deemed declared) at the time in question: a declaration can be limited to a part of the year. -/
  inTouristArea : Bool
  deriving DecidableEq, Repr

/-- [L:2004:1 art. 5] «Se entenderá por tiendas de conveniencia aquellas que, con una superficie útil para la exposición y venta al público no superior a 500 metros cuadrados, permanezcan abiertas al público al menos dieciocho horas al día y distribuyan su oferta, en forma similar, entre libros, periódicos y revistas, artículos de alimentación, discos, vídeos, juguetes, regalos y artículos varios.» -/
def Shop.convenience (s : Shop) : Bool := decide (s.area ≤ 500) && decide (18 ≤ s.hoursADay) && s.mixedOffer

/-- Under 300 square metres, but not the small shops of large chains. What a small or medium-sized enterprise is: [L:2004:1 art. dt-2] «el criterio a utilizar será el recogido en la recomendación de la Comisión Europea de 6 de mayo de 2003» until the State defines it; an input here.
    [L:2004:1 art. 5] «los establecimientos de venta de reducida dimensión distintos de los anteriores, que dispongan de una superficie útil para la exposición y venta al público inferior a 300 metros cuadrados, excluidos los pertenecientes a empresas o grupos de distribución que no tengan la consideración de pequeña y mediana empresa según la legislación vigente» -/
def Shop.smallIndependent (s : Shop) : Bool := decide (s.area < 300) && !s.ofLargeGroup

/-- Whether the shop chooses days and hours without any cap of the community. `none` for chemists and tobacconists, whose own rules come first.
    [L:2004:1 art. 5] «Los establecimientos dedicados principalmente a la venta de pastelería y repostería, pan, platos preparados, prensa, combustibles y carburantes, floristerías y plantas y las denominadas tiendas de conveniencia, así como las instaladas en puntos fronterizos, en estaciones y medios de transporte terrestre, marítimo y aéreo y en zonas de gran afluencia turística, tendrán plena libertad para determinar los días y horas en que permanecerán abiertos al público en todo el territorio nacional.» «Las oficinas de farmacia, así como los estancos, se regirán por su normativa específica, aplicándose en su defecto las disposiciones de esta Ley.» -/
def Shop.free (s : Shop) : Option Bool :=
  match s.goods with
  | .pharmacy | .tobaccoShop => none
  | .pastry | .bread | .readyMeals | .press | .fuel | .flowersAndPlants => some true
  | _ => some (s.convenience || s.atBorderPoint || s.inTransport || s.inTouristArea || s.smallIndependent)

/-- Whether a shop may open so many hours in the working days of a week. For shops of cultural goods alone the community may have written other hours: `none` unless the shop is free.
    [L:2004:1 art. 5] «Dentro de los límites marcados por la presente Ley, las Comunidades Autónomas podrán regular específicamente los horarios comerciales de los establecimientos dedicados exclusivamente a la venta de productos culturales, así como los que presten servicios de esta naturaleza.» -/
def Shop.weekAllowed (s : Shop) (r : RegionalRule) (hours : Nat) : Option Bool :=
  s.free.bind fun free => if free then some true else if s.goods = .culturalOnly then none else some (ShopHours.weekAllowed r hours)

def Shop.holidayAllowed (s : Shop) (r : RegionalRule) (d : Date) : Option Bool :=
  s.free.bind fun free => if free then some true else if s.goods = .culturalOnly then none else some (ShopHours.holidayAllowed r d)

/-- A shop of a large chain with 299 square metres is not free, the same shop of a small firm is; at 300 neither is. -/
theorem size_and_group :
    (Shop.mk .other 299 false 12 false false false false).free = some true ∧
    (Shop.mk .other 299 true 12 false false false false).free = some false ∧
    (Shop.mk .other 300 false 12 false false false false).free = some false := by decide

/-- Whatever a community rules, it cannot bind a shop in a tourist area; the size and the owner do not matter there. -/
theorem tourist_area_frees (s : Shop) (r : RegionalRule) (h : Nat) (hg : s.goods = .other) (ht : s.inTouristArea = true) :
    s.weekAllowed r h = some true := by
  simp [Shop.weekAllowed, Shop.free, hg, ht]

/-- A convenience shop opens more hours in six working days than the lowest cap a community may set: under such a cap it can exist only because the act frees it from it. -/
theorem convenience_exceeds_lowest_cap (s : Shop) (h : s.convenience = true) : 90 < 6 * s.hoursADay := by
  simp [Shop.convenience] at h
  omega

/-- No lawful regional rule keeps a shop from ninety hours in the working days of the week. -/
theorem ninety_hours_always_allowed (r : RegionalRule) (hl : r.lawful = true) (hours : Nat) (h : hours ≤ 90) : weekAllowed r hours = true := by
  cases hw : r.weeklyHours with
  | none => simp [weekAllowed, hw]
  | some cap =>
    simp [RegionalRule.lawful, hw, hoursCapLawful] at hl
    simp [weekAllowed, hw]
    omega

/-- A lawful rule leaves at least ten Sundays or holidays; without any rule of the community on the number it is sixteen. -/
theorem lawful_rule_leaves_ten (r : RegionalRule) (hl : r.lawful = true) : 10 ≤ holidayMinimum r := by
  simp [RegionalRule.lawful] at hl
  exact hl.1.2

theorem sixteen_by_default : holidayMinimum ⟨none, none, none⟩ = 16 ∧ (RegionalRule.mk (some 72) none none).lawful = false ∧ (RegionalRule.mk (some 90) (some 10) none).lawful = true ∧ (RegionalRule.mk none (some 8) none).lawful = false := by decide

/-! ## Tourist areas -/

/-- Any one is enough for the municipality to propose the area; whether it is there is for the community to judge.
    [L:2004:1 art. 5] «Se considerarán zonas de gran afluencia turística, aquellas áreas coincidentes con la totalidad del municipio o parte del mismo en las que concurra alguna de las siguientes circunstancias» «Existencia de una concentración suficiente, cuantitativa o cualitativamente, de plazas en alojamientos y establecimientos turísticos o bien en el número de segundas residencias respecto a las que constituyen residencia habitual.» «Que haya sido declarado Patrimonio de la Humanidad o en el que se localice un bien inmueble de interés cultural integrado en el patrimonio histórico artístico.» «Que limiten o constituyan áreas de influencia de zonas fronterizas.» «Celebración de grandes eventos deportivos o culturales de carácter nacional o internacional.» «Proximidad a áreas portuarias en las que operen cruceros turísticos y registren una afluencia significativa de visitantes.» «Que constituyan áreas cuyo principal atractivo sea el turismo de compras.» «Cuando concurran circunstancias especiales que así lo justifiquen.» -/
inductive TouristGround where
  | beds | heritage | border | events | cruiseHarbour | shoppingTourism | special
  deriving DecidableEq, Repr

inductive Zone where
  | asProposed | wholeMunicipalityAllYear | none
  deriving DecidableEq, Repr

/-- What the community can answer to a proposal of the municipality in which one of the circumstances is present. A limit in time or place that is not justified enough falls away: the whole municipality, all the year.
    [L:2004:1 art. 5] «En el caso de que la Comunidad Autónoma considerase que no está suficientemente justificada esta restricción, se declarará zona de gran afluencia turística la totalidad del municipio todo el año.» -/
def zoneOnProposal (circumstance proposalLimited limitJustified : Bool) : Zone :=
  if !circumstance then .none else if proposalLimited && !limitJustified then .wholeMunicipalityAllYear else .asProposed

/-- Silence counts as yes: six months, unless the law of the community sets another time. Reading adopted: they run from the day on which the community receives the proposal; the text names no first day.
    [L:2004:1 art. 5] «Si en el plazo que determine su legislación o, en su defecto, en el plazo de seis meses, la Comunidad Autónoma competente no resolviera la solicitud del Ayuntamiento interesado, se entenderá declarada como zona de gran afluencia turística la propuesta por dicho Ayuntamiento.» -/
def deemedDeclaredAfter (p : Place) (received : Date) (regionalTerm : Option Span) : Date := adminExpiry p received (regionalTerm.getD (.months 6))

/-- Large tourist municipalities need at least one area. More than 100,000 inhabitants, and either the nights or the cruise passengers of the year before; each figure must be exceeded, not only reached.
    [L:2004:1 art. 5] «en los municipios con más de 100.000 habitantes que hayan registrado más de 600.000 pernoctaciones en el año inmediatamente anterior o que cuenten con puertos en los que operen cruceros turísticos que hayan recibido en el año inmediato anterior más de 400.000 pasajeros, se declarará, al menos, una zona de gran afluencia turística» -/
def areaCompulsory (inhabitants overnightStays cruisePassengers : Nat) : Bool :=
  decide (100000 < inhabitants) && (decide (600000 < overnightStays) || decide (400000 < cruisePassengers))

/-- If nothing is declared within six months after the figures are published, the whole municipality is such an area and every shop in it is free all the year.
    [L:2004:1 art. 5] «Si en el plazo de seis meses a partir de la publicación de estos datos, las Comunidades Autónomas competentes no hubieran declarado alguna zona de gran afluencia turística en el municipio en el que concurran las circunstancias señaladas en el párrafo anterior, se entenderá declarada como tal la totalidad del municipio y los comerciantes dispondrán de plena libertad para la apertura de sus establecimientos durante todo el año.» -/
def wholeMunicipalityFree (compulsory anyAreaDeclared : Bool) (p : Place) (published today : Date) : Bool :=
  compulsory && !anyAreaDeclared && decide (adminExpiry p published (.months 6) < today)

theorem big_harbour_town :
    areaCompulsory 100001 0 400001 = true ∧ areaCompulsory 100000 900000 900000 = false ∧
    wholeMunicipalityFree true false .plain ⟨2026, 2, 2⟩ ⟨2026, 8, 4⟩ = true ∧ wholeMunicipalityFree true true .plain ⟨2026, 2, 2⟩ ⟨2026, 8, 4⟩ = false := by decide

/-- Doing nothing never helps a community that wants to keep shops shut: with no area declared in time the whole municipality is free, with one area only that part. -/
theorem inaction_frees_more (p : Place) (published today : Date) (late : adminExpiry p published (.months 6) < today) :
    wholeMunicipalityFree true false p published today = true ∧ wholeMunicipalityFree true true p published today = false := by
  simp [wholeMunicipalityFree, late]

/-! ## Who punishes -/

/-- The State act has no fines. [L:2004:1 art. 6] «Las Comunidades Autónomas podrán establecer el sistema sancionador aplicable a las infracciones de la normativa que dicten en desarrollo de la presente Ley en relación con calendarios y horarios comerciales.»
    Municipalities can close single shops that sell alcohol, but only where the community gave them that power. [L:2004:1 art. da-3] «Las Comunidades Autónomas podrán dictar las normas necesarias para que los Ayuntamientos puedan acordar, por razones de orden público, el cierre, de manera singularizada, de establecimientos que vendan bebidas alcohólicas.» -/
def municipalClosureAllowed (regionalRuleExists sellsAlcohol publicOrder oneShopNamed : Bool) : Bool :=
  regionalRuleExists && sellsAlcohol && publicOrder && oneShopNamed

end SpanishLaw.Business.ShopHours
