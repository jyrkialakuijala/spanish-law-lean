import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Pets and potentially dangerous animals: sale, gift, adoption, breeding, keeping, licence, fines

Ley 7/2023 on the protection of animals, Ley 50/1999 and Real Decreto 287/2002 on potentially dangerous animals.
Liability for damage is in the civil code (`Civil.Tort`), hidden defects in `Civil.Sale`, custody after divorce in the family modules. Laws of the communities and cruelty as a crime are not here.

COVERS L:2023:7 1, 24-27, 29-30, 51-55, 57-58, 73-77, 79, dt-2, dt-4
COVERS L:1999:50 1-4, 6, 13, da-1
COVERS RD:2002:287 2-3, 8
LEFT OUT L:2023:7 1: farm animals registered as pets, wild animals in captivity
LEFT OUT L:2023:7 24: records of veterinary care
LEFT OUT L:2023:7 25: shows, protected birds, treatment by veterinaries
LEFT OUT L:2023:7 26: cages and aquaria
LEFT OUT L:2023:7 27: release into nature in programmes
LEFT OUT L:2023:7 29: public buildings, transport, shelters for persons in need
LEFT OUT L:1999:50 1: protected species
LEFT OUT L:2023:7 51, 54: registers and animals from abroad
LEFT OUT L:2023:7 58: adoption shown in shops
LEFT OUT L:2023:7 74: list of serious infringements, except those named here
LEFT OUT L:2023:7 75: list of very serious infringements, except those named here
LEFT OUT L:2023:7 77: other accessory sanctions
LEFT OUT L:2023:7 dt-4: rules not applied to shops in that year
LEFT OUT L:2023:7 dt-2: list of the species
LEFT OUT L:1999:50 4: import and centres
LEFT OUT L:1999:50 6: contents of the register
LEFT OUT L:1999:50 13: criminal and civil courses
LEFT OUT RD:2002:287 3: suspended licences
-/

namespace SpanishLaw.Public.Animals

open SpanishLaw.Core

/-! ## Scope -/

/-- [L:2023:7 art. 1] «Los animales utilizados en actividades específicas (las deportivas reconocidas por el Consejo Superior de Deportes, las aves de cetrería, los perros pastores y de guarda del ganado) así como los utilizados en actividades profesionales» «Igualmente quedarán excluidos los perros de caza, rehalas y animales auxiliares de caza.» «Los animales de producción» -/
inductive Use where
  | pet | hunting | herdingOrLivestockGuard | sportOrFalconry | professionalWork | farming | experiment | bullfight
  deriving DecidableEq, Repr

def Use.underAct : Use → Bool
  | .pet => true
  | _ => false

/-- The same dog is protected as a pet and outside the act as a hunting dog. -/
theorem hunting_dog_outside : Use.underAct .pet = true ∧ Use.underAct .hunting = false := by decide

/-! ## Sale, gift, adoption -/

inductive Species where
  | dog | cat | ferret
  /-- Bird, rodent, fish and the like that may be kept as a pet. -/
  | other (identified : Bool)
  /-- Not on the positive list, or of the kinds forbidden until it exists (primates, venomous reptiles, wild mammals over 5 kg). -/
  | notAllowedAsPet
  deriving DecidableEq, Repr

def Species.dogCatFerret : Species → Bool
  | .dog | .cat | .ferret => true
  | _ => false

inductive Seller where
  | registeredBreeder | petShop | privatePerson | intermediary | protectionEntity
  deriving DecidableEq, Repr

/-- Whether this kind of seller may sell this animal.
    [L:2023:7 art. 55] «La venta, de perros, gatos y hurones solo podrá realizarse directamente desde la persona criadora registrada, sin la intervención de intermediarios.» «En el caso de animales que no dispongan de un sistema de identificación individual, solo estará permitida su venta en tiendas de animales de compañía.»
    [L:2023:7 art. 27] «La comercialización de perros, gatos y hurones en tiendas de animales, así como su exhibición y exposición al público con fines comerciales.» [L:2023:7 art. 52] «Se prohíbe la cría o transmisión como animales de compañía de los animales no incluidos en el listado positivo» [L:2023:7 art. dt-2] «queda prohibida la tenencia como animales de compañía de los animales pertenecientes a especies que cumplan alguno de los siguientes criterios»
    Shops had until September 2024. [L:2023:7 art. dt-4] «un plazo de 12 meses tras la entrada en vigor de esta ley para finalizar su actividad de venta de estas especies» -/
def sellerAllowed : Seller → Species → Bool
  | _, .notAllowedAsPet => false
  | .registeredBreeder, .dog | .registeredBreeder, .cat | .registeredBreeder, .ferret => true
  | _, .dog | _, .cat | _, .ferret => false
  | .petShop, .other _ => true
  | .protectionEntity, .other _ => false
  | _, .other identified => identified

/-- A private person cannot sell the puppies of his dog. He has to enter the mother as a breeding animal first, which puts him on the register of breeders by itself; without that he may not even breed, and the puppies cannot be identified in his name for a gift.
    [L:2023:7 art. 53] «deberán inscribir obligatoriamente a los animales como reproductores en el Registro de Animales de Compañía. Esta inscripción supondrá de forma automática el alta del titular en el Registro de Criadores» [L:2023:7 art. 51] «La identificación inicial de los animales sólo podrá realizarse a nombre de una persona criadora registrada, entidad de protección animal o Administración Pública» -/
theorem private_sale_of_puppies : sellerAllowed .privatePerson .dog = false := rfl

/-- Terms of one sale. -/
structure Sale where
  seller : Seller
  species : Species
  /-- Chip or ring, and registered in the name of the seller before. -/
  identifiedAndRegistered : Bool
  writtenContract : Bool
  writtenInformation : Bool
  /-- Concluded through a web site or application; an advertisement there is allowed. -/
  concludedOnline : Bool
  born : Date
  sold : Date
  /-- Sold from the centre declared as place of birth. -/
  fromPlaceOfBirth : Bool
  /-- The buyer is not banned from keeping animals and, for a dog, has done the course; the seller has to check it. -/
  buyerChecked : Bool
  deriving DecidableEq, Repr

/-- Whether an animal of the species has to be identified one by one. -/
def Species.mustBeIdentified : Species → Bool
  | .other i => i
  | _ => true

/-- Lowest age in months for dogs and cats. [L:2023:7 art. 55] «Los perros y gatos deberán tener una edad mínima de dos meses en el momento de la venta, siempre y cuando la venta se realice desde el núcleo zoológico declarado como su lugar de nacimiento.» «a partir del momento en el que el animal cumpla los cuatro meses de edad» -/
def Sale.oldEnough (s : Sale) : Bool :=
  match s.species with
  | .dog | .cat => decide (s.born.addMonths (if s.fromPlaceOfBirth then 2 else 4) ≤ s.sold)
  | _ => true

/-- The sale keeps to the act. The act forbids and punishes; that a sale against it is void is not said.
    [L:2023:7 art. 55] «La venta de cualquier animal de compañía deberá llevar aparejado un contrato escrito de compraventa» «Queda prohibida la venta de animales no identificados según la normativa vigente debiendo estar inscritos previamente a la transacción a nombre del vendedor.» «Con carácter previo a la venta de un animal, la persona responsable de la venta deberá informar por escrito a la persona que lo recibe»
    [L:2023:7 art. 57] «Se prohíbe la venta directa de cualquier tipo de animal de compañía a través de internet, portales web o cualquier medio o aplicación telemáticos.» [L:2023:7 art. 51] «los perros, gatos y hurones, así como las aves, que serán identificadas mediante anillado desde su nacimiento»
    [L:2023:7 art. 52] «verificará a través del veterinario que inscriba la transmisión que el destinatario no está́ inhabilitado para la tenencia de animales» «que el futuro titular ha realizado el curso de formación» -/
def Sale.lawful (s : Sale) : Bool :=
  sellerAllowed s.seller s.species && (!s.species.mustBeIdentified || s.identifiedAndRegistered) && s.writtenContract && s.writtenInformation && !s.concludedOnline && s.oldEnough && s.buyerChecked

theorem no_online_sale (s : Sale) (h : s.concludedOnline = true) : s.lawful = false := by simp [Sale.lawful, h]

theorem breeder_example :
    Sale.lawful ⟨.registeredBreeder, .dog, true, true, true, false, ⟨2026, 9, 5⟩, ⟨2026, 11, 5⟩, true, true⟩ = true ∧
    Sale.lawful ⟨.registeredBreeder, .dog, true, true, true, false, ⟨2026, 9, 5⟩, ⟨2026, 11, 4⟩, true, true⟩ = false ∧
    Sale.lawful ⟨.registeredBreeder, .dog, true, true, true, false, ⟨2026, 9, 5⟩, ⟨2026, 12, 5⟩, false, true⟩ = false := by decide

/-- Advertisement: with the number of the breeder or shop and of the animal. [L:2023:7 art. 57] «deberá incluirse obligatoriamente en el anuncio el número de registro de criador o el núcleo zoológico del establecimiento de venta, así como el número de identificación del animal en su caso» -/
def advertisementLawful (sellerNumber animalNumberIfAny : Bool) : Bool := sellerNumber && animalNumberIfAny

/-- The seller answers for hidden defects by the civil code, whatever its papers say on health; registration of the sale within three working days.
    [L:2023:7 art. 55] «deberá entregar a los animales en buen estado sanitario y con los tratamientos obligatorios por edad y especie, sin perjuicio de su obligación de responder por los vicios o defectos ocultos del animal, en los términos establecidos en los artículos 1484 y siguientes del Código Civil» «en los tres días hábiles posteriores a la misma» -/
def registerSaleBy (p : Place) (sold : Date) : Date := adminDaysExpiry p sold 3

/-- Gift: written contract that says it is free, animal identified, eight weeks for dogs, cats and ferrets.
    [L:2023:7 art. 58] «La cesión gratuita de cualquier animal de compañía debe ir acompañada de un contrato de cesión en el que se declare esta condición.» «Queda prohibida la cesión o adopción de animales no identificados» «No se permitirá la cesión de perros, gatos y hurones de menos de ocho semanas de edad.» -/
def giftLawful (sp : Species) (identified writtenGift : Bool) (born handed : Date) : Bool :=
  sp != .notAllowedAsPet && (identified || !sp.mustBeIdentified) && writtenGift && (!sp.dogCatFerret || decide (born.addDays 56 ≤ handed))

/-- Adoption: only from public centres or registered entities, by contract; the price can be no more than the basic veterinary costs. Cents.
    [L:2023:7 art. 58] «solo puede realizarse por centros públicos de protección animal o entidades de protección animal registradas y debe ir acompañada de un contrato de adopción» «La adopción no será en ningún caso objeto de transacción comercial, sin perjuicio de que se pueda solicitar la compensación de los gastos veterinarios básicos.» «estar identificados y esterilizados, o con compromiso de esterilización en un plazo determinado si hay razones sanitarias» -/
def adoptionLawful (publicCentreOrRegisteredEntity writtenContract identified sterilisedOrPromised : Bool) (asked veterinaryCosts : Nat) : Bool :=
  publicCentreOrRegisteredEntity && writtenContract && identified && sterilisedOrPromised && decide (asked ≤ veterinaryCosts)

/-- Breeding, also once at home, needs entry on the register. [L:2023:7 art. 53] «solamente podrá llevarse a cabo por personas debidamente inscritas en el Registro de Criadores de Animales de Compañía» «como la cría puntual» [L:2023:7 art. 26] «Adoptar las medidas necesarias para evitar la reproducción incontrolada de los animales de compañía.» Cats are sterilised before six months. «antes de los seis meses de edad salvo aquellos inscritos en el registro de identificación como reproductores» -/
def breedingAllowed (onRegister : Bool) : Bool := onRegister

/-! ## Keeping -/

/-- Longest time alone in hours. [L:2023:7 art. 27] «Dejar sin supervisión a cualquier animal de compañía durante más de tres días consecutivos; en el caso de la especie canina, este plazo no podrá ser superior a veinticuatro horas consecutivas.» -/
def hoursAlone : Species → Nat
  | .dog => 24
  | _ => 72

/-- Deeds that the text names. [L:2023:7 art. 27] «salvo por motivos de seguridad de las personas o animales o de existencia de riesgo para la salud pública debidamente justificado por la autoridad competente» «Se prohíbe expresamente el sacrificio en los centros de protección animal» «La eutanasia solamente estará justificada bajo criterio y control veterinario» «sin que pueda servir de justificación un motivo funcional o estético de cualquier tipo» «Mantener de forma habitual a perros y gatos en terrazas, balcones, azoteas, trasteros, sótanos, patios y similares o vehículos.» «en particular collares eléctricos, de impulsos, de castigo o de ahogo»
    [L:2023:7 art. 25] «Utilizar animales como reclamo recompensa, premio, rifa o promoción.» «Utilizarlos en peleas o su adiestramiento en el desarrollo de esta práctica» -/
inductive Deed where
  | killingForLackOfRoomOrMoney
  /-- Danger for persons, animals or public health, justified by the authority. -/
  | killingForSafetyByAuthority
  /-- By a veterinary, incurable suffering. -/
  | euthanasiaForSuffering
  | cosmeticMutilation | sterilisation
  /-- As a habit; dogs and cats. -/
  | livingOnBalcony | shockCollar | asPrize | fighting
  deriving DecidableEq, Repr

def Deed.allowed : Deed → Bool
  | .killingForSafetyByAuthority | .euthanasiaForSuffering | .sterilisation => true
  | _ => false

/-- Dogs: course and liability insurance for life; the amount is left to a regulation. The keeper answers for damage. [L:2023:7 art. 30] «la persona titular deberá contratar y mantener en vigor un seguro de responsabilidad civil por daños a terceros» «un curso de formación para la tenencia de perros que tendrá una validez indefinida» [L:2023:7 art. 24] «será también responsable de los posibles daños, perjuicios o molestias que, sin mediar provocación o negligencia de un tercero, pudiera ocasionar» -/
def keeperAnswers (provocationOrNegligenceOfThird : Bool) : Bool := !provocationOrNegligenceOfThird

/-- Entry to places, for animals that are no danger: bars, hotels and shops may refuse if a sign outside says so; assistance dogs may go everywhere. Reading adopted: without the sign the animal is not turned away; the text writes only the duty to show it.
    [L:2023:7 art. 29] «En caso de no admitir la entrada y estancia del animal deberán mostrar un distintivo que lo indique, visible desde el exterior del establecimiento.» «En todo caso los perros de asistencia podrán acceder a cualquier espacio acompañando a la persona a la que asistan.» -/
def mayBeRefused (assistanceDog signOutside : Bool) : Bool := !assistanceDog && signOutside

/-! ## Potentially dangerous animals -/

/-- Whether the act of 1999 applies at all. [L:1999:50 art. 1] «no será de aplicación a los perros y animales pertenecientes a las Fuerzas Armadas, Fuerzas y Cuerpos de Seguridad del Estado, Cuerpos de Policía de las Comunidades Autónomas, Policía Local y empresas de seguridad con autorización oficial» -/
def act1999Applies (ofForcesPoliceOrSecurityFirm : Bool) : Bool := !ofForcesPoliceOrSecurityFirm

/-- Dogs count as such by breed (annex), by most of the listed features, or by attacks and marked aggression as found by the authority.
    [RD:2002:287 art. 2] «Los que pertenezcan a las razas relacionadas en el anexo I del presente real decreto y a sus cruces.» «Aquellos cuyas características se correspondan con todas o la mayoría de las que figuran en el anexo II, salvo que se trate de perros-guía o de perros de asistencia acreditados» «que manifiesten un carácter marcadamente agresivo o que hayan protagonizado agresiones a personas o a otros animales»
    [L:1999:50 art. 2] «pertenecen a especies o razas que tengan capacidad de causar la muerte o lesiones a las personas o a otros animales y daños a las cosas» -/
def dangerousDog (listedBreedOrCross mostFeatures assistance foundAggressive : Bool) : Bool := listedBreedOrCross || (mostFeatures && !assistance) || foundAggressive

/-- [RD:2002:287 art. 3] «Ser mayor de edad.» «No haber sido condenado por delitos de homicidio, lesiones, torturas» «un seguro de responsabilidad civil por daños a terceros con una cobertura no inferior a ciento veinte mil euros (120.000 €)» «La licencia tendrá un periodo de validez de cinco años» [L:1999:50 art. 3] «requerirá la previa obtención de una licencia administrativa» -/
structure Keeper where
  adult : Bool
  barredByConvictionOrSanction : Bool
  certificates : Bool
  /-- Cover in cents. -/
  insurance : Nat
  granted : Date
  deriving DecidableEq, Repr

/-- The licence ends of itself when a condition fails. [RD:2002:287 art. 3] «la licencia perderá su vigencia en el momento en que su titular deje de cumplir cualquiera de los requisitos» -/
def Keeper.licensed (k : Keeper) (today : Date) : Bool :=
  k.adult && !k.barredByConvictionOrSanction && k.certificates && decide (12000000 ≤ k.insurance) && decide (today ≤ civilExpiry k.granted (.years 5))

/-- Without insurance no licence, though the paper says five years. -/
theorem lapsed_insurance (k : Keeper) (d : Date) (h : k.insurance = 0) : k.licensed d = false := by simp [Keeper.licensed, h]

/-- Sale or gift of such an animal: both sides licensed before, health card; entry in the register within fifteen days of the licence.
    [L:1999:50 art. 4] «así como su venta o transmisión por cualquier título estarán condicionadas a que tanto el importador, vendedor o transmitente como el adquirente hayan obtenido la licencia» «Acreditación de la cartilla sanitaria actualizada.» [L:1999:50 art. 6] «dentro de los quince días siguientes a la fecha en que haya obtenido la correspondiente licencia» -/
def dangerousTransferAllowed (giver taker : Keeper) (healthCard : Bool) (day : Date) : Bool := giver.licensed day && taker.licensed day && healthCard

/-- In public: muzzle, lead under two metres, one dog for each person, licence and proof of registration carried. [RD:2002:287 art. 8] «lleve consigo la licencia administrativa a que se refiere el artículo 3 de este Real Decreto, así como certificación acreditativa de la inscripción del animal» «con cadena o correa no extensible de menos de 2 metros, sin que pueda llevarse más de uno de estos perros por persona» «deberán llevar obligatoriamente bozal» [L:1999:50 art. da-1] «correa o cadena de menos de dos metros de longitud, así como un bozal homologado» Lead in centimetres. -/
def walkLawful (muzzle : Bool) (lead dogs : Nat) (licenceCarried registrationCarried : Bool) : Bool :=
  muzzle && decide (0 < lead) && decide (lead < 200) && decide (dogs ≤ 1) && licenceCarried && registrationCarried

/-! ## Fines -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Lowest and highest fine in cents; for a minor one a warning is possible. [L:2023:7 art. 76] «Las infracciones leves con apercibimiento o multa de quinientos a diez mil euros.» «Las infracciones graves con multa de diez mil uno a cincuenta mil euros.» «Las infracciones muy graves con multa de cincuenta mil uno a doscientos mil euros.» -/
def Gravity.fine : Gravity → Nat × Nat
  | .minor => (euros 500, euros 10000)
  | .serious => (euros 10001, euros 50000)
  | .verySerious => (euros 50001, euros 200000)

/-- In cents. [L:1999:50 art. 13] «Infracciones leves, desde 150,25 hasta 300,51 euros.» «Infracciones graves, desde 300,52 hasta 2.404,05 euros.» «Infracciones muy graves, desde 2.404,06 hasta 15.025,30 euros.» -/
def Gravity.fineDangerous : Gravity → Nat × Nat
  | .minor => (15025, 30051)
  | .serious => (30052, 240405)
  | .verySerious => (240406, 1502530)

/-- [L:2023:7 art. 74] «No cumplir las obligaciones de identificación del animal.» «El abandono de uno o más animales.» [L:2023:7 art. 75] «la venta de perros, gatos y hurones en tiendas de animales» «así como el sacrificio de animales no autorizado» «La cría, el comercio o la exposición de animales con fines comerciales por personas no autorizadas» [L:2023:7 art. 73] «sin provocar daños físicos ni alteraciones de su comportamiento al animal» -/
inductive Offence where
  | breachWithoutHarm | notIdentified | abandonment | saleInShopOrUnregistered | unlawfulKilling
  deriving DecidableEq, Repr

def Offence.gravity : Offence → Gravity
  | .breachWithoutHarm => .minor
  | .notIdentified | .abandonment => .serious
  | .saleInShopOrUnregistered | .unlawfulKilling => .verySerious

/-- To abandon a dog is "very serious" under the act of 1999 and only "serious" under that of 2023, but the lower class carries the higher fine. The act of 2023 repeals what is contrary to it, without naming the older rule. [L:2023:7 art. dd-unica] «Quedan derogadas cuantas disposiciones, de igual o inferior rango, se opongan a lo dispuesto en esta ley.»
    [L:1999:50 art. 13] «Abandonar un animal potencialmente peligroso, de cualquier especie y cualquier perro» -/
theorem lower_class_higher_fine : (Offence.gravity .abandonment).fine.2 > (Gravity.verySerious).fineDangerous.2 ∧ Offence.gravity .abandonment = .serious := by decide

/-- Not reporting a lost animal within 48 hours. Two letters of the same list class it. [L:2023:7 art. 24] «en el plazo máximo de cuarenta y ocho horas desde que se produjo la misma»
    First: [L:2023:7 art. 74] «No se considerará como falta grave, sino como leve, la falta de comunicación de la pérdida o sustracción de un animal» -/
def lossByLetterK : Gravity := .minor
/-- Second: [L:2023:7 art. 74] «No denunciar la pérdida o sustracción del animal» -/
def lossByLetterM : Gravity := .serious

/-- FINDING: article 74 calls the same omission minor in letter k and serious in letter m: the lowest fine is 500 euros by one letter and 10 001 by the other. That one letter says "communicate" and the other "report" does not keep them apart: both speak of loss or theft, and the act has one duty only, in art. 24. -/
theorem loss_classed_twice : lossByLetterK ≠ lossByLetterM ∧ lossByLetterK.fine.1 = euros 500 ∧ lossByLetterM.fine.1 = euros 10001 := by decide

/-- Besides the fine: loss of the animal, ban on keeping animals up to five or ten years; all who did the damage answer jointly. [L:2023:7 art. 77] «por un periodo máximo de cinco años para las infracciones graves y de cinco a diez años para las muy graves» [L:2023:7 art. 79] «será siempre solidaria entre todos los causantes del daño» -/
def longestBan : Gravity → Nat
  | .minor => 0
  | .serious => 5
  | .verySerious => 10

end SpanishLaw.Public.Animals
