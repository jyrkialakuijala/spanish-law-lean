import SpanishLaw.Core.Money

/-!
# Tobacco and nicotine devices: sale, minors, places where smoking is forbidden, fines

Ley 28/2005 as in force. Communities can forbid smoking in more places.

COVERS L:2005:28 2-5, 7-9, 19-21, da-1, da-9, da-10, da-12
LEFT OUT L:2005:28 2: definitions of the products
LEFT OUT L:2005:28 5, 7: places of sale, stations, airports and other places of the long list
LEFT OUT L:2005:28 8: emergencies in rooms for smokers
LEFT OUT L:2005:28 9: magazines of the trade, foreign press
LEFT OUT L:2005:28 19: the greater part of the serious infringements, advertising
LEFT OUT L:2005:28 20: grades of the fine, crimes
LEFT OUT L:2005:28 da-9: legal form and aims of the club
LEFT OUT L:2005:28 21: administrations as owners
-/

namespace SpanishLaw.Public.Tobacco

open SpanishLaw.Core

/-! ## Sale -/

inductive Channel where
  | stateLicensedShop
  /-- Machine inside a bar, hotel, press shop, casino or convenience shop of a petrol station, watched by the owner. -/
  | machineInAllowedPlace
  | machineElsewhere
  | distance
  /-- By hand in a bar or another place where a machine is allowed, with authorisation: only cigars with a natural wrapper. -/
  | byHandWhereMachineAllowed (cigarsWithNaturalWrapper authorised : Bool)
  | otherShop
  deriving DecidableEq, Repr

/-- [L:2005:28 art. 3] «sólo podrá realizarse en la red de expendedurías de tabaco y timbre o a través de máquinas expendedoras, ubicadas en establecimientos que cuenten con las autorizaciones administrativas oportunas» «Queda expresamente prohibida la venta o suministro al por menor de productos del tabaco de forma indirecta o no personal, mediante la venta a distancia o procedimientos similares.»
    [L:2005:28 art. 4] «en una localización que permita la vigilancia directa y permanente de su uso por parte del titular del local o de sus trabajadores» «No se podrán ubicar en las áreas anexas o de acceso previo a los locales»
    «En paralelo a la venta a través de máquinas expendedoras, se permitirá la venta manual de cigarros y cigarritos provistos de capa natural en dichos locales que cuenten con la autorización administrativa»
    [L:2005:28 art. da-1] «No obstante lo dispuesto en los artículos 3.1 y 5.g)» «se permite la venta manual de cigarros y cigarritos provistos de capa natural en los establecimientos a que se refiere la letra u) del artículo 7, que cuenten con autorización administrativa»
    [L:2005:28 art. 5] «Sin perjuicio de lo dispuesto en los artículos anteriores, queda prohibida la venta y suministro de productos del tabaco en los siguientes lugares» -/
def Channel.lawful : Channel → Bool
  | .stateLicensedShop | .machineInAllowedPlace => true
  | .byHandWhereMachineAllowed natural auth => natural && auth
  | _ => false

/-- A sale: buyer and seller must be eighteen; no single cigarettes, no discount.
    [L:2005:28 art. 3] «Se prohíbe vender o entregar a personas menores de dieciocho años productos del tabaco, así como cualquier otro producto que le imite e induzca a fumar.» «Igualmente, se prohíbe la venta de tabaco por personas menores de dieciocho años.» «se exigirá a todas las personas compradoras, salvo que sea evidente que son mayores de edad, acreditar dicha edad mediante documento de valor oficial»
    «Se prohíbe la comercialización, venta y suministro de cigarrillos y cigarritos no provistos de capa natural en unidades sueltas o empaquetamientos de menos de 20 unidades.» «Se prohíbe, asimismo, la comercialización del tabaco de uso oral.» «y la venta de productos del tabaco con descuento» -/
structure Sale where
  channel : Channel
  buyerAge : Nat
  sellerAge : Nat
  /-- Cigarettes in the packet; `none` for cigars with a natural wrapper. -/
  cigarettes : Option Nat
  discountOrSample : Bool
  /-- Tobacco to be kept in the mouth, not chewed. -/
  oralUse : Bool
  deriving DecidableEq, Repr

def Sale.lawful (s : Sale) : Bool :=
  s.channel.lawful && decide (18 ≤ s.buyerAge) && decide (18 ≤ s.sellerAge) && !s.discountOrSample && !s.oralUse && match s.cigarettes with
    | some n => decide (20 ≤ n)
    | none => true

/-- No tobacco by internet, to anybody. -/
theorem no_distance_sale (s : Sale) (h : s.channel = .distance) : s.lawful = false := by simp [Sale.lawful, h, Channel.lawful]

/-- Whether the seller must see a document. -/
def documentNeeded (evidentlyAdult : Bool) : Bool := !evidentlyAdult

/-! ## Places -/

inductive Place where
  /-- Closed: roof and more than two walls. -/
  | barOrRestaurant (covered : Bool) (walls : Nat)
  | workplace (openAir : Bool)
  /-- Offices of the administration; the act names no open air here. -/
  | publicAdministration
  /-- Also the open grounds. -/
  | hospital (openAir : Bool)
  | schoolForMinors (openAir : Bool)
  | universityOpenAirAwayFromDoors
  | playground
  | hotelRoom (smokersRoom : Bool)
  | taxi
  | companyVehicle
  /-- Only members inside. -/
  | privateSmokersClub
  /-- Only residents, in the room set aside. -/
  | smokersRoomOfCareHome
  | street
  /-- The owner forbids it. -/
  | forbiddenByOwner
  deriving DecidableEq, Repr

/-- [L:2005:28 art. 2] «se entiende por espacio al aire libre todo espacio no cubierto o todo espacio que estando cubierto esté rodeado lateralmente por un máximo de dos paredes, muros o paramentos» -/
def openAir (covered : Bool) (walls : Nat) : Bool := !covered || decide (walls ≤ 2)

/-- Whether smoking is forbidden by the act of the State.
    [L:2005:28 art. 7] «Se prohíbe fumar, además de en aquellos lugares o espacios definidos en la normativa de las Comunidades Autónomas, en» «Centros de trabajo públicos y privados, salvo en los espacios al aire libre.» «Centros y dependencias de las Administraciones públicas y entidades de Derecho público.» «Centros, servicios o establecimientos sanitarios, así como en los espacios al aire libre o cubiertos, comprendidos en sus recintos.» «Centros docentes y formativos, salvo en los espacios al aire libre de los
    centros universitarios y de los exclusivamente dedicados a la formación de adultos, siempre que no sean accesos inmediatos a los edificios o aceras circundantes.» «vehículos de transporte de empresa, taxis, ambulancias» «por decisión de su titular, se prohíba fumar» «No obstante, podrán habilitarse habitaciones fijas para fumadores» «Bares, restaurantes y demás establecimientos de restauración cerrados.» «Recintos de los parques infantiles»
    [L:2005:28 art. da-9] «mientras en las mismas haya presencia única y exclusivamente de personas socias» «En ningún caso se permitirá la entrada de menores de edad a los clubes privados de fumadores.»
    [L:2005:28 art. da-10] «no pudiendo extenderse el permiso de fumar a las habitaciones ni al resto de las zonas comunes en dichos centros» -/
def smokingForbidden : Place → Bool
  | .barOrRestaurant c w => !openAir c w
  | .workplace o => !o
  | .publicAdministration | .hospital _ | .schoolForMinors _ | .playground | .taxi | .companyVehicle | .forbiddenByOwner => true
  | .hotelRoom s => !s
  | .universityOpenAirAwayFromDoors | .privateSmokersClub | .smokersRoomOfCareHome | .street => false

/-- A terrace with a roof and three walls is indoors. -/
theorem three_walls_are_indoors : smokingForbidden (.barOrRestaurant true 3) = true ∧ smokingForbidden (.barOrRestaurant true 2) = false ∧ smokingForbidden (.barOrRestaurant false 4) = false := by decide

/-- Nicotine devices (vaping). [L:2005:28 art. da-12] «Se prohíbe el consumo de dichos dispositivos, en» «los centros y dependencias de las Administraciones públicas y entidades de derecho público» «los centros, servicios y establecimientos sanitarios» «en los centros docentes y formativos, salvo en los espacios al aire libre de los centros universitarios» «en los medios de transporte público urbano e interurbano»
    «en los recintos de los parques infantiles» «Se prohíbe la venta a distancia transfronteriza de dispositivos susceptibles de liberación de nicotina y envases de recarga.» The rules on minors and proof of age are those of tobacco: «así como a las contempladas en los apartados 2 y 3 del artículo 3». Company vehicles are not named. Reading adopted: a taxi is a means of public transport in a town. -/
def vapingForbidden : Place → Bool
  | .publicAdministration | .hospital _ | .schoolForMinors _ | .playground | .taxi => true
  | _ => false

/-- Nicotine devices are forbidden in fewer places than tobacco: in closed bars and private workplaces the act forbids only smoking. There the ban on vaping can come only from the owner, whose house rule the list for devices does not take up either. -/
theorem vaping_gap : smokingForbidden (.barOrRestaurant true 4) = true ∧ vapingForbidden (.barOrRestaurant true 4) = false ∧ smokingForbidden (.workplace false) = true ∧ vapingForbidden (.workplace false) = false := by decide

/-- Whatever is closed to devices is closed to tobacco. -/
theorem vaping_ban_is_narrower (p : Place) (h : vapingForbidden p = true) : smokingForbidden p = true := by cases p <;> simp_all [vapingForbidden, smokingForbidden]

/-- Rooms for smokers in a hotel, at most three in ten. [L:2005:28 art. 8] «se podrán reservar hasta un 30% de habitaciones fijas para huéspedes fumadores» -/
def smokersRooms (rooms : Nat) : Nat := rooms * 30 / 100

/-! ## Advertising and fines -/

/-- [L:2005:28 art. 9] «Queda prohibido el patrocinio de los productos del tabaco, así como toda clase de publicidad, y promoción de los citados productos en todos los medios y soportes» «con las siguientes excepciones» -/
def sponsorshipAllowed : Bool := false

inductive Infringement where
  /-- One smoker, once. -/
  | smokingOnce
  | noSigns
  /-- The owner lets people smoke. -/
  | lettingSmoke
  | sellingToMinor
  | machineWithoutLock
  | advertising
  deriving DecidableEq, Repr

/-- Highest fine in cents. [L:2005:28 art. 20] «Las infracciones leves se sancionarán con multa de 30 a 600 euros, salvo la consistente en fumar en lugares prohibidos prevista en el artículo 19.2.a), que será sancionada con multa de hasta 30 euros si la conducta infractora se realiza de forma aislada; las graves, con multa desde 601 euros hasta 10.000 euros, y las muy graves, desde 10.001 euros hasta 600.000 euros.»
    [L:2005:28 art. 19] «Permitir fumar en los lugares en los que existe prohibición de hacerlo.» «La acumulación de tres infracciones de las previstas en el apartado 2.a) del presente artículo.» «La venta o entrega a personas menores de dieciocho años de productos del tabaco» «Son infracciones muy graves la publicidad, promoción y patrocinio de los productos del tabaco en todos los medios» -/
def Infringement.highestFine : Infringement → NatCents
  | .smokingOnce => euros 30
  | .noSigns => euros 600
  | .lettingSmoke | .sellingToMinor | .machineWithoutLock => euros 10000
  | .advertising => euros 600000

/-- A fine below the gain is raised, up to twice the gain. [L:2005:28 art. 20] «cuando la cuantía de la multa resulte inferior al beneficio obtenido por la comisión de la infracción, la sanción será aumentada hasta el doble del importe en que se haya beneficiado el infractor» -/
def highestWithBenefit (fine benefit : NatCents) : NatCents := if fine < benefit then 2 * benefit else fine

/-- The owner risks far more than the smoker. -/
theorem owner_risks_more : 300 * Infringement.smokingOnce.highestFine < Infringement.lettingSmoke.highestFine := by decide

inductive Answerable where
  | smoker
  /-- Or, failing him, the employee in charge. -/
  | owner
  /-- Maker, importer, distributor and operator of the machine, jointly. -/
  | machineChain
  | whoHandedOver
  /-- Advertising firm, holder of the brand and owner of the place, jointly. -/
  | advertisingFirmBrandAndVenue
  deriving DecidableEq, Repr

/-- Who pays. [L:2005:28 art. 21] «responderá el titular del local, centro o establecimiento en el que se cometa la infracción o, en su defecto, el empleado de aquel que estuviese a cargo del establecimiento» «responderán solidariamente el fabricante, el importador, en su caso, el distribuidor y el explotador de la máquina» «será responsable quien hubiera realizado la entrega al menor» «responderán solidariamente con él sus padres,
    tutores, acogedores y guardadores legales o de hecho por este orden» «será considerado responsable solidario, además de la empresa publicitaria, el beneficiario de la publicidad» `gift`: tobacco handed over, not sold. -/
def answers (i : Infringement) (gift : Bool) : Answerable :=
  match i with
  | .smokingOnce => .smoker
  | .machineWithoutLock => .machineChain
  | .sellingToMinor => if gift then .whoHandedOver else .owner
  | .advertising => .advertisingFirmBrandAndVenue
  | _ => .owner

end SpanishLaw.Public.Tobacco
