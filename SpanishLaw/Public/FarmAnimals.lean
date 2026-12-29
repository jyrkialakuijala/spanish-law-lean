import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Farm animals: registration, identification, movement, size and place of farms, welfare, disease, fines

Ley 8/2003 on animal health, Ley 32/2007 on the care of animals, and the decrees on the register of farms (479/2004), identification (787/2023), pigs (306/2020), poultry (637/2021), cattle (1053/2022), bees (209/2002), calves (1047/1994), laying hens (3/2002) and chickens for meat (692/2010). Pets are in `Public/Animals.lean`. Regions add rules; the regulations of the Union (identification, transport, slaughter) and the annexes of the decrees (livestock units, distances for pigs, cages) are not in the texts here. Livestock units (*UGM*) are given in hundredths, lengths in metres.

COVERS L:2003:8 5, 20-21, 36, 38-39, 50, 83-85, 88-89
COVERS L:2007:32 2, 14-16, 18, 23
COVERS RD:2004:479 4-5
COVERS RD:2023:787 16, 21, 25, dt-2
COVERS RD:2020:306 1-3, 15
COVERS RD:2021:637 2, 7-8, 18
COVERS RD:2022:1053 1, 3, 7, 16, df-4
COVERS RD:2002:209 2, 8, 11
COVERS RD:1994:1047 3
COVERS RD:2002:3 1, 3
COVERS RD:2010:692 2, 5
LEFT OUT L:2003:8 1-4, 6-19, 22-35, 37, 40-49, 51-82, 86-87, 90-107: duties of administrations, laboratories, products, fairs, inspection, very serious offences, levies
LEFT OUT L:2003:8 20, 36: rare breeds, isolation of the farm
LEFT OUT L:2003:8 83, 84, 85: the other offences
LEFT OUT L:2007:32 1, 3-13, 17, 19-22, 24: definitions, slaughter, transport, experiments, inspection
LEFT OUT L:2007:32 2, 14: wild animals, the other offences
LEFT OUT RD:2004:479 4: sheep and horses
LEFT OUT RD:2023:787 dt-2: content and reissue of the document
LEFT OUT RD:2023:787 16, 21, 25: wild horses, deer from the wild, foals, sectoral rules
LEFT OUT RD:2020:306 1, 2, 3, 15: extensive and special farms, zootechnical classes, village zones
LEFT OUT RD:2021:637 2, 7, 8, 18: laying down of numbers in the annexes, islands, manure, provisional permits
LEFT OUT RD:2022:1053 1, 3, 7, 16: articles not applied to each group, kinds of farm, milking, fences
LEFT OUT RD:2022:1053 df-4: training, emissions, manure
LEFT OUT RD:2002:3 1: hens kept for breeding
LEFT OUT RD:2002:209 2, 8, 11: farms for own use, settlements among themselves, moves of standing hives
LEFT OUT RD:1994:1047 3: farms built before 1998, calves kept with their mothers
-/

namespace SpanishLaw.Public.FarmAnimals

open SpanishLaw.Core

/-! ## Register and identification -/

/-- Every farm is registered before it begins, changes are told within a month, and the count of animals each year before the first of March.
    [L:2003:8 art. 38] «Todas las explotaciones de animales deben estar registradas en la comunidad autónoma en que radiquen»
    [RD:2004:479 art. 4] «antes del comienzo de su actividad» «no podrá exceder de un mes desde que se produzcan» «el censo se comunicará antes del 1 de marzo de cada año» -/
def censusInTime (year : Int) (told : Date) : Bool := decide (told < ⟨year, 3, 1⟩)
def changeLatest (happened : Date) : Date := civilExpiry happened (.months 1)

/-- Shape of the farm code: ES, two digits of the province, three of the municipality, seven of the farm. [RD:2004:479 art. 5] «Dos dígitos que identifican la provincia» «Tres dígitos que identifican el municipio» «Siete dígitos que identifican la explotación dentro del municipio de forma única» -/
def codeShape (country : String) (province town farm : Nat) : Bool := country == "ES" && decide (province < 100) && decide (town < 1000) && decide (farm < 10000000)

inductive Species where | cattle | sheepOrGoat | pig | deerOrCamelid | horse deriving DecidableEq, Repr

/-- Term to put on the means of identification, from birth. The nine months for cattle need an authorisation, only for extensive or semi-extensive farms.
    [L:2003:8 art. 39] «La obligación de identificación corresponde a los titulares de las explotaciones ganaderas»
    [RD:2023:787 art. 16] «en un plazo no superior a los veinte días desde la fecha de nacimiento» «hasta los sesenta días, cuando se emplee como segundo medio de identificación» «La autoridad competente podrá ampliar los plazos del apartado anterior hasta los nueve meses» «en un plazo no superior a los nueve meses desde la fecha de nacimiento» «en un plazo no superior a un año desde la fecha de su nacimiento» -/
def Species.term (s : Species) (extended secondMeansIsBolus : Bool) : Span :=
  match s with
  | .cattle => if extended then .months 9 else if secondMeansIsBolus then .days 60 else .days 20
  | .sheepOrGoat | .pig | .deerOrCamelid => .months 9
  | .horse => .years 1

/-- In any case before the animal leaves the farm of birth. [RD:2023:787 art. 16] «se identificarán en la explotación de nacimiento y, en cualquier caso, antes de abandonar la misma» «No obstante lo establecido en el apartado 1, los equinos no destetados» -/
def identifyBy (s : Species) (born : Date) (extended bolus : Bool) (leaves : Option Date) : Date :=
  let t := civilExpiry born (s.term extended bolus)
  match leaves with
  | some d => if d < t then d else t
  | none => t

theorem calf_and_lamb :
    identifyBy .cattle ⟨2026, 3, 1⟩ false false none = ⟨2026, 3, 21⟩ ∧ identifyBy .sheepOrGoat ⟨2026, 3, 1⟩ false false none = ⟨2026, 12, 1⟩ ∧
    identifyBy .sheepOrGoat ⟨2026, 3, 1⟩ false false (some ⟨2026, 5, 10⟩) = ⟨2026, 5, 10⟩ := by decide

/-- Birth and death told to the register; `none` where the article gives no term. Births may be counted from the day of the ear tag.
    [RD:2023:787 art. 25] «el titular dispondrá de un plazo máximo de siete días en el caso de los bovinos y de un plazo máximo de 3 meses para los ovinos, caprinos, camélidos y cérvidos» «podrá computarse desde la fecha de implantación de los medios de identificación» «un plazo máximo de siete días en el caso de los bovinos y equinos y de un plazo máximo de tres meses» -/
def Species.birthTerm : Species → Option Span
  | .cattle => some (.days 7)
  | .sheepOrGoat | .deerOrCamelid => some (.months 3)
  | .pig | .horse => none
def Species.deathTerm : Species → Option Span
  | .cattle | .horse => some (.days 7)
  | .sheepOrGoat | .deerOrCamelid => some (.months 3)
  | .pig => none

/-! ## Movement -/

/-- A move of farm animals (not of pets) needs a health certificate of the place of origin (valid seven days at most), except between two farms of the same holder, who also owns the animals, in one municipality, neither a slaughterhouse nor a gathering centre, and while the exception is not suspended for disease.
    [L:2003:8 art. 50] «Para el movimiento de animales, salvo los domésticos» «No obstante, dicho certificado no será preciso cuando se trasladen animales de producción» «siempre que el titular de ambas y del ganado, óvulos, semen o embriones, sea el mismo, que dichas explotaciones se encuentren radicadas dentro del mismo término municipal, y que una de ellas no sea un matadero o un centro de concentración» «podrá suspender por el tiempo necesario esta excepción»
    [RD:2023:787 art. 21] «tendrá un plazo máximo de validez de siete días» -/
structure Move where
  sameHolderAndOwner : Bool
  sameTown : Bool
  slaughterhouseOrGathering : Bool
  exceptionSuspended : Bool
  deriving DecidableEq, Repr
def Move.needsCertificate (m : Move) : Bool := !(m.sameHolderAndOwner && m.sameTown && !m.slaughterhouseOrGathering && !m.exceptionSuspended)

/-- Cattle also travel with their identification document inside Spain for five years more; a region may waive it for moves within the region.
    [RD:2023:787 art. dt-2] «Se establece un periodo transitorio de cinco años desde la entrada en vigor del presente real decreto, durante el cual los bovinos irán acompañados del documento de identificación también en los movimientos dentro del territorio nacional.» «Se podrá excepcionar de la emisión del documento de identificación a los animales bovinos cuando estos se desplacen dentro del territorio de una comunidad autónoma, si la autoridad competente de dicha comunidad autónoma así lo decide.» -/
def cattleDocumentNeeded (day : Date) (withinRegion regionWaives : Bool) : Bool :=
  decide (day ≤ civilExpiry ⟨2024, 1, 2⟩ (.years 5)) && !(withinRegion && regionWaives)

theorem cattle_document_until_2029 : cattleDocumentNeeded ⟨2029, 1, 2⟩ false false = true ∧ cattleDocumentNeeded ⟨2029, 1, 3⟩ false false = false := by decide

/-- To the slaughterhouse always with certificate. -/
theorem slaughter_needs_paper (a b d : Bool) : (Move.mk a b true d).needsCertificate = true := by cases a <;> cases b <;> cases d <;> decide

/-! ## Size of farms -/

/-- Intensive pig farms by size. A farm for the family's own use (three fatteners a year, no sows) is not classed at all.
    [RD:2020:306 art. 3] «Explotación reducida: aquéllas así definidas en el artículo 2.2.g), con una capacidad máxima de 5,1 UGM.» «Grupo primero: explotaciones con capacidad hasta 120 UGM.» «superior a 120 UGM y hasta 480 UGM» «superior a 480 UGM y hasta 720 UGM» «sin que en ningún caso pueda aumentarse la citada capacidad en más de un 20 por 100»
    [RD:2020:306 art. 2] «con una producción máxima por año de 3 cerdos de cebo, y sin disponer de reproductoras» «alberga un número máximo de 5 reproductoras, pudiendo mantener un número no superior a 25 animales de cebo»
    [RD:2020:306 art. 1] «A las explotaciones para autoconsumo según se define en el artículo 2.2.f) no les será de aplicación lo establecido en los artículos 3, 4, 6, 7, 9, 10, 11 y 12.» «no les será de aplicación lo establecido en los artículos 4, 6, 7, 9, 10 y 11» -/
inductive PigGroup where | ownUse | reduced | first | second | third | tooLarge deriving DecidableEq, Repr
/-- `regionalIncrease` in percent, at most 20. `familyOnly`: only for the family; the fatteners are then those of a year. -/
def pigGroup (units sows fatteners regionalIncrease : Nat) (familyOnly : Bool := false) : PigGroup :=
  if familyOnly && sows = 0 && fatteners ≤ 3 then .ownUse
  else if units ≤ 510 && sows ≤ 5 && fatteners ≤ 25 then .reduced
  else if units ≤ 12000 then .first
  else if units ≤ 48000 then .second
  else if units ≤ 720 * (100 + min regionalIncrease 20) then .third
  else .tooLarge

theorem pig_limits : pigGroup 72000 0 6000 0 = .third ∧ pigGroup 72001 0 6000 0 = .tooLarge ∧ pigGroup 86400 0 7200 50 = .third ∧ pigGroup 86401 0 7200 50 = .tooLarge := by decide

/-- Cattle: 850 units at most (a region may add a tenth); a larger farm at work before 30 December 2022 stays but may never grow. `extensiveOrPasture`: such farms, old or new, have no maximum.
    [RD:2022:1053 art. 1] «será de 850 UGM»
    [RD:2022:1053 art. 1] «A las explotaciones tipo pasto, tal y como se definen en el artículo 3.1.b) no le serán de aplicación los artículos 1.2, 3.4,» «se clasifiquen como extensivas, tal y como se establece en el artículo 3.3.a), no le serán de aplicación los artículos 1.2, 3.4,»
    [RD:2022:1053 art. 3] «hasta un máximo de un 10 %»
    [RD:2022:1053 art. 16] «podrán mantener dicha capacidad, pero no podrán en ningún caso ampliarla» -/
def cattleSizeAllowed (now asked regionalIncrease : Nat) (existedBefore extensiveOrPasture : Bool) : Bool :=
  let top := 850 * (100 + min regionalIncrease 10)
  extensiveOrPasture || decide (asked ≤ top) || (existedBefore && decide (asked ≤ now))

theorem big_dairy : cattleSizeAllowed 0 85000 0 false false = true ∧ cattleSizeAllowed 0 85100 0 false false = false ∧ cattleSizeAllowed 300000 300000 0 true false = true ∧ cattleSizeAllowed 300000 300001 0 true false = false ∧ cattleSizeAllowed 0 85100 0 false true = true := by decide

/-- Upper limits of groups I and II, for farms that are not extensive; the second is higher for fattening farms. [RD:2022:1053 art. 3] «explotaciones con capacidad de hasta 20 UGM inclusive» «explotaciones con capacidad superior a 20 y hasta 180 UGM inclusive» «explotaciones con capacidad superior a 20 y hasta 360 UGM inclusive» -/
def cattleGroupLimits (fattening : Bool) : Nat × Nat := (2000, if fattening then 36000 else 18000)

/-- An authorised enlargement into a higher group makes the farm a new one, with all duties of a new one, unless it passes the lower limit of the new group by no more than 50 units. [RD:2022:1053 art. 16] «pasará a tener la consideración de explotación de Grupo II o III de nueva instalación» «no supere en 50 UGMs el límite inferior del nuevo grupo» -/
def countsAsNewCattleFarm (before after limitOfGroup : Nat) : Bool := decide (before ≤ limitOfGroup) && decide (limitOfGroup + 5000 < after)

theorem fifty_units_grace : countsAsNewCattleFarm 18000 23000 18000 = false ∧ countsAsNewCattleFarm 18000 23001 18000 = true := by decide

/-- Poultry for own use: up to 0.15 units and nothing sold, no ostriches. [RD:2021:637 art. 2] «como máximo 0,15 Unidades de Ganado Mayor (UGMs)» «un máximo de 0,75 UGMs» «No podrán tener esta consideración las explotaciones que mantengan o críen especies de aves corredoras (ratites)» -/
inductive PoultryClass where | ownUse | reduced | ordinary deriving DecidableEq, Repr
def poultryClass (units : Nat) (sells ratites : Bool) : PoultryClass :=
  if units ≤ 15 && !sells && !ratites then .ownUse else if units ≤ 75 || ratites then .reduced else .ordinary

/-! ## Authorisation and distances -/

/-- New farms and enlargements need a prior authorisation; silence refuses it, for pigs, poultry and cattle alike. Poultry kept for own use needs none.
    [L:2003:8 art. 36] «además de disponer de la previa autorización de la autoridad competente»
    [RD:2020:306 art. 15] «el sentido del silencio administrativo de las solicitudes será desestimatorio»
    [RD:2021:637 art. 18] «salvo las de autoconsumo, deberán haber sido autorizadas previamente por la autoridad competente» «el sentido del silencio administrativo de las solicitudes será desestimatorio»
    [RD:2022:1053 art. 16] «el sentido del silencio administrativo de las solicitudes será desestimatorio» -/
def mayBegin (ownUsePoultry : Bool) (answer : Option Bool) : Bool := ownUsePoultry || answer.getD false

inductive PoultryFarm where | ordinary | breedingOrMultiplying | selection deriving DecidableEq, Repr

/-- Distance of a new poultry farm (not one for own use) to other poultry farms, slaughterhouses, dumps and the like. An exceptional permit takes off a tenth, and another tenth if the way over the ground is over 30 % longer and natural barriers exist (both tenths taken here from the full distance).
    [RD:2021:637 art. 8] «una distancia mínima de 500 metros con respecto a las explotaciones avícolas ya existentes» «esta distancia deberá aumentar hasta los 1.000 metros y en el caso de las de selección esta distancia deberá aumentar hasta los 2.000 metros» «una reducción del 10 % en las distancias mínimas» «superen en más de un 30 % las mediciones sobre plano» «en un 10 % de manera adicional con respecto del párrafo anterior» -/
def PoultryFarm.distance (f : PoultryFarm) (exceptional barriers : Bool) : Nat :=
  let full := match f with | .ordinary => 500 | .breedingOrMultiplying => 1000 | .selection => 2000
  full * (100 - (if exceptional then 10 else 0) - (if exceptional && barriers then 10 else 0)) / 100

theorem poultry_distances : PoultryFarm.ordinary.distance false false = 500 ∧ PoultryFarm.ordinary.distance true true = 400 ∧ PoultryFarm.selection.distance true false = 1800 := by decide

/-- Enlargement of a poultry farm that existed in July 2021, by article 8. [RD:2021:637 art. 8] «de forma que solo podrán llevarse a cabo si se respetan las condiciones establecidas en el apartado 1» -/
def enlargeByArticle8 (distancesKept : Bool) : Bool := distancesKept
/-- And by article 18. [RD:2021:637 art. 18] «aunque no cumplan con las condiciones sobre ubicación y separación sanitaria que establece el artículo 8, siempre que la ampliación de la explotación o el cambio de orientación zootécnica, no implique una reducción de las distancias existentes» «ni, a juicio de la autoridad competente, un incremento del riesgo sanitario» -/
def enlargeByArticle18 (distancesKept shorterThanBefore moreRisk : Bool) : Bool := distancesKept || (!shorterThanBefore && !moreRisk)

/-- FINDING: the decree on poultry says both that an old farm may be enlarged "only" if it keeps the distances, and that it may be authorised although it does not keep them. A farm of before 2021 that is too near to another, and enlarges on the far side, is refused by article 8 and may be allowed by article 18. -/
theorem poultry_enlargement_contradiction : enlargeByArticle8 false = false ∧ enlargeByArticle18 false false false = true := by decide

/-- Old pig farms too near to others: enlargement allowed within the group, if no distance shrinks; and beyond that, for the first group in mountain areas that are also to be revitalised, up to 240 units.
    [RD:2020:306 art. 15] «No superen los límites de capacidad productiva de cada uno de los grupos en el que están clasificadas» «la ampliación de la explotación, o el cambio de orientación zootécnica, no implique una reducción de las distancias existentes» «Como excepción a lo establecido en el párrafo anterior» «no podrá superar un máximo de 240 UGM tras realizar la ampliación» «Sin perjuicio de lo que establece el apartado anterior» -/
def pigEnlargementAllowed (unitsAfter topOfGroup : Nat) (shrinksDistance firstGroup mountainToRevitalise : Bool) : Bool :=
  !shrinksDistance && (decide (unitsAfter ≤ topOfGroup) || (firstGroup && mountainToRevitalise && decide (unitsAfter ≤ 24000)))

/-! ### Bees -/

inductive NearHives where | townOrPublicPlace | inhabitedHouseOrFarm | nationalRoad | regionalRoad | localWay deriving DecidableEq, Repr

/-- Metres to keep from hives. A slope over two metres above a road halves the distance to it; a fence of two metres on that side takes off up to 75 %. The larger of the two is applied here: the decree does not say that they add up.
    [RD:2002:209 art. 8] «Establecimientos colectivos de carácter público y centros urbanos, núcleos de población: 400 metros.» «Viviendas rurales habitadas e instalaciones pecuarias: 100 metros.» «Carreteras nacionales: 200 metros.» «Carreteras comarcales: 50 metros.» «Caminos vecinales: 25 metros.» «podrá reducirse en un 50 por 100 si el colmenar está en pendiente» «hasta un máximo del 75 por 100, siempre que los colmenares cuenten con una cerca de, al menos, dos metros de altura»
    The result is in centimetres, so that no quarter of a metre is lost. -/
def NearHives.centimetres (p : NearHives) (onSlope fence : Bool) : Nat :=
  let (full, road) : Nat × Bool := match p with
    | .townOrPublicPlace => (40000, false)
    | .inhabitedHouseOrFarm => (10000, false)
    | .nationalRoad => (20000, true)
    | .regionalRoad => (5000, true)
    | .localWay => (2500, true)
  if fence then full / 4 else if road && onSlope then full / 2 else full

theorem hives : NearHives.inhabitedHouseOrFarm.centimetres true false = 10000 ∧ NearHives.inhabitedHouseOrFarm.centimetres false true = 2500 ∧ NearHives.nationalRoad.centimetres true false = 10000 := by decide

/-- Professional from 150 hives; for own use at most 15. [RD:2002:209 art. 2] «Profesional: la que tiene 150 colmenas o más.» «El número máximo de colmenas para estas explotaciones no podrá superar las 15.» -/
def professionalBeekeeper (hives : Nat) : Bool := decide (150 ≤ hives)
/-- Programme of moves to another region: told a week before the first move; a change of the region of destination at most 48 hours (172 800 seconds) after. [RD:2002:209 art. 11] «con una antelación mínima de una semana sobre la fecha de comienzo del primer movimiento de colmenas» «como máximo, 48 horas después de que aquél se haya producido» -/
def beeProgrammeInTime (told firstMove : Date) : Bool := decide (told.addDays 7 ≤ firstMove)

/-! ## Welfare -/

/-- Chickens for meat: kilograms of live weight for each square metre; farms under 500, breeding farms, hatcheries, organic and free-range ones are outside.
    [RD:2010:692 art. 5] «no excederá en ningún momento de 33 kilogramos de peso vivo por metro cuadrado» «no exceda en ningún momento de 39 kilogramos de peso vivo por metro cuadrado» «se incremente en 3 kilogramos de peso vivo por metro cuadrado de zona utilizable, como máximo» «No obstante lo dispuesto en el apartado anterior»
    [RD:2010:692 art. 2] «Explotaciones con capacidad autorizada menor de 500 pollos.» «No obstante lo previsto en el apartado anterior, no será de aplicación en los siguientes supuestos» -/
def chickenDensity (authorisedHigher authorisedExtra : Bool) : Nat := if authorisedHigher then (if authorisedExtra then 42 else 39) else 33

/-- Laying hens: the decree applies from 350; bare cages have been forbidden since 2012. [RD:2002:3 art. 1] «Los establecimientos de menos de 350 gallinas ponedoras.» [RD:2002:3 art. 3] «No obstante, este sistema de cría quedará prohibido a partir del 1 de enero de 2012» -/
def bareCageForbidden (hens : Nat) (today : Date) : Bool := decide (350 ≤ hens) && decide (⟨2012, 1, 1⟩ ≤ today)

/-- FINDING: the ban on bare cages stands in a decree that does not apply under 350 hens. A henhouse of 349 falls under the general decree on farm animals instead. [RD:2002:3 art. 1] «Dichos establecimientos permanecen sujetos a los requisitos pertinentes establecidos en el Real Decreto 348/2000» -/
theorem small_henhouse : bareCageForbidden 349 ⟨2026, 12, 29⟩ = false ∧ bareCageForbidden 350 ⟨2026, 12, 29⟩ = true := by decide

/-- Free space of a calf kept in a group, in square centimetres. [RD:1994:1047 art. 3] «a 1,5 metros cuadrados para cada ternero de peso vivo inferior a 150 kilogramos» «de 1,7 metros cuadrados» «de 1,8 metros cuadrados para cada ternero de un peso en vivo igual o superior a 220 kilogramos» -/
def calfSpace (kilograms : Nat) : Nat := if kilograms < 150 then 15000 else if kilograms < 220 then 17000 else 18000

theorem calf_space_grows (a b : Nat) (h : a ≤ b) : calfSpace a ≤ calfSpace b := by
  unfold calfSpace; repeat' split
  all_goals omega

/-- May a calf be kept in a pen of its own, by the decree of 1994? [RD:1994:1047 art. 3] «No se mantendrá encerrado a ningún ternero de más de ocho semanas de edad en recintos individuales, a menos que un veterinario haya certificado» «No obstante, las disposiciones del punto a) del presente apartado no se aplicarán» «A las explotaciones con menos de seis terneros.» -/
def singlePen1994 (ageDays calves : Nat) (vet : Bool) : Bool := decide (ageDays ≤ 56) || vet || decide (calves < 6)
/-- And by the decree on cattle farms. [RD:2022:1053 art. 7] «Los terneros de edad superior a ocho semanas de edad no se mantendrán en recintos individuales, salvo recomendación veterinaria.» -/
def singlePen2022 (ageDays : Nat) (vet : Bool) : Bool := decide (ageDays ≤ 56) || vet

/-- FINDING: farms with fewer than six calves are exempt from the ban on single pens in the decree of 1994 (whose third paragraph was still reworded in 2023), while the decree of 2022 bans them for all cattle farms without that exemption. Five calves of nine weeks may be penned singly by the one and not by the other. -/
theorem five_calves : singlePen1994 63 5 false = true ∧ singlePen2022 63 false = false := by decide

/-- Day from which cattle farms with permanent housing must give a bedded lying place: old ones by size, new ones since 30 December 2022.
    [RD:2022:1053 art. df-4] «No obstante lo previsto en el párrafo anterior» «las semiextensivas y no extensivas de grupo I según su capacidad productiva, el 1 de enero de 2030» «Para las explotaciones semiextensivas y no extensivas de grupo II, el 1 de enero de 2028.» «de grupo III y IV, el 1 de enero de 2025»
    [RD:2022:1053 art. 7] «deberán disponer de un lugar para acostarse con suelo uniforme, provisto de cama cómoda, limpia y seca» -/
def beddingFrom (existing extensive : Bool) (group : Nat) : Date :=
  if !existing then ⟨2022, 12, 30⟩ else if extensive || group ≤ 1 then ⟨2030, 1, 1⟩ else if group = 2 then ⟨2028, 1, 1⟩ else ⟨2025, 1, 1⟩

/-- Room to move freely, shelter from the weather and clean air: the same days, but never for extensive farms. [RD:2022:1053 art. 7] «dispongan de espacio que les permita moverse libremente» [RD:2022:1053 art. 1] «se clasifiquen como extensivas, tal y como se establece en el artículo 3.3 a), no le serán de aplicación los artículos 1.2, 3.4, 5.4, 5.8, 5.10, 5.11, 5.12, 5.13, 5.14, 5.15, 5.16, 6.1.a), 6.1.b), 6.1.e), 6.1.g), 6.1.k), 6.1.p) 6.1.q), 6.2.a), 6.2.d), 7.1.c)» -/
def roomFrom (existing extensive : Bool) (group : Nat) : Option Date := if extensive then none else some (beddingFrom existing extensive group)

/-- What the last provision says of the same rule (7.1 c) for old extensive farms. [RD:2022:1053 art. df-4] «los requisitos en materia de bienestar que establece el artículo 7.1 a) y 7.1 c), entrarán en vigor» «Para las explotaciones de sistema productivo extensivo» -/
def roomFromByLastProvision : Date := ⟨2030, 1, 1⟩

/-- FINDING: for old extensive cattle farms the decree sets a day (1 January 2030) on which the rule on room and shelter begins, and in its first article says that the same rule does not apply to them at all. -/
theorem extensive_room_contradiction : roomFrom true true 0 = none ∧ roomFromByLastProvision = beddingFrom true true 0 := by decide

/-- Uses of devices that give electric shocks to cattle. -/
inductive ShockUse where
  | traditionalFence
  | virtualFence
  /-- `pregnantOrNewborn`: a pregnant cow or the time around birth. -/
  | training (pregnantOrNewborn : Bool)
  /-- By specially trained staff. -/
  | semen
  | other
  deriving DecidableEq, Repr

/-- Forbidden but for fences and, with a permit and under a veterinary, training, semen and virtual fences.
    [RD:2022:1053 art. 7] «No obstante lo anterior, el uso de cercados eléctricos tradicionales así como de aparatos que suministren descargas eléctricas estará permitido en los términos establecidos en la normativa europea.» «No estará permitido el uso de los aparatos mencionados en hembras gestantes y durante el periodo perinatal.» «Mantener a los animales en un espacio determinado mediante cercados virtuales.» «un profesional veterinario supervisará las condiciones y parámetros de uso de los equipos» -/
def ShockUse.allowed (u : ShockUse) (permit veterinary : Bool) : Bool :=
  match u with
  | .traditionalFence => true
  | .virtualFence | .semen => permit && veterinary
  | .training p => permit && veterinary && !p
  | .other => false

/-- The rule on these devices can be enforced from 9 March 2027. [RD:2022:1053 art. 7] «Se prohíbe el uso de aparatos que produzcan descargas eléctricas.» [RD:2022:1053 art. df-4] «salvo lo que ya esté regulado por la normativa de la Unión Europea» «serán exigibles a partir del 9 de marzo de 2027» -/
def shockRuleEnforceable (today : Date) : Bool := decide (⟨2027, 3, 9⟩ ≤ today)

theorem shock_rule_not_yet : shockRuleEnforceable ⟨2026, 12, 29⟩ = false := by decide

/-- Beak trimming only with a permit, when nothing else has stopped the pecking, on the advice of the veterinary, under ten days of age; plucking of ostriches, geese and ducks never. [RD:2021:637 art. 7] «No obstante, la autoridad competente podrá autorizar» «una vez agotadas las demás medidas destinadas a evitar el picoteo de las plumas y el canibalismo» «solo a los polluelos de menos de diez días» «Se prohíbe arrancar pluma o plumón» -/
def beakTrimming (permit othersExhausted vetAdvice trainedStaff : Bool) (ageDays : Nat) : Bool := permit && othersExhausted && vetAdvice && trainedStaff && decide (ageDays < 10)

/-! ## Disease -/

/-- Everybody must tell the authority of an outbreak at once; for notifiable diseases without a special term within 24 hours (86 400 seconds). `none`: at once, with no number of hours. [L:2003:8 art. 5] «Toda persona, física o jurídica, pública o privada, estará obligada a comunicar a la autoridad competente, de forma inmediata» «éste será de 24 horas como máximo para las enfermedades de declaración obligatoria» -/
def outbreakTermSeconds (notifiable : Bool) (special : Option Nat) : Option Nat := special <|> (if notifiable then some 86400 else none)

/-- Compulsory slaughter, and death from treatments or measures that the authority imposed, is compensated by the official scales, but only to an owner who kept the health rules. [L:2003:8 art. 20] «podrá establecerse el sacrificio obligatorio de los animales sospechosos, enfermos, que corran el riesgo de ser afectados» [L:2003:8 art. 21] «dará lugar a la correspondiente indemnización por la autoridad competente, en función de los baremos aprobados oficialmente» «Serán indemnizables los animales que mueran por causa directa tras haberlos sometido a tratamientos o manipulaciones preventivos o con fines de diagnóstico» «deberá haberse cumplido por el propietario de los animales o medios de producción la normativa de sanidad animal aplicable en cada caso» -/
def compensation (scale : NatCents) (keptHealthRules : Finding) : Option NatCents := keptHealthRules.decide scale 0

/-! ## Fines -/

inductive Grade where | light | serious | verySerious deriving DecidableEq, Repr

/-- Animals without some element of identification, among those on the farm: under 10 % light, over 10 % serious; and serious if a farm animal cannot be identified by any means. The serious one is very serious if it can put the health of people at risk.
    [L:2003:8 art. 83] «La tenencia de menos del 10 por ciento de animales, cuando la identificación sea obligatoria»
    [L:2003:8 art. 85] «Las infracciones graves previstas en los apartados 1, 3, 5, 6 y 25 del artículo anterior, que puedan producir un riesgo para la salud de las personas.»
    [L:2003:8 art. 84] «no pueda ser establecida mediante ninguno de los elementos de identificación» «la tenencia de más de un 10 por ciento de animales» -/
def missingTags (withoutElement total : Nat) (someWithNone : Bool) (riskToPeople : Bool := false) : Option Grade :=
  let heavier := if riskToPeople then Grade.verySerious else .serious
  if someWithNone then some heavier
  else if withoutElement = 0 then none
  else if 10 * withoutElement < total then some .light
  else if total < 10 * withoutElement then some heavier
  else none

/-- FINDING: exactly ten percent is no listed offence of either grade: the light one ends under ten and the serious one begins over ten. In a herd of 100, nine and eleven animals without a full tag are named, ten are not. (The general light offence for simple irregularities may be left for it; in transport the light offence does reach up to ten percent.) -/
theorem ten_percent_gap : missingTags 9 100 false = some .light ∧ missingTags 10 100 false = none ∧ missingTags 11 100 false = some .serious := by decide

/-- Fines for animal health and for welfare, in cents. For a light offence a warning may do instead; in animal health only without intent and without a sanction in the two years before.
    [L:2003:8 art. 88] «una multa de 60.001 a 1.200.000 euros» «una multa de 3.001 a 60.000 euros» «una multa de 600 a 3.000 euros o apercibimiento» «El apercibimiento sólo se impondrá si no hubiera mediado dolo y en los últimos dos años el responsable no hubiera sido sancionado»
    [L:2007:32 art. 16] «una multa de, al menos, 6.001 euros y hasta un límite máximo de 100.000 euros» «una multa de, al menos, 601 euros y hasta un límite máximo de 6.000 euros» «una sanción de multa hasta un límite máximo de 600 euros o apercibimiento en su defecto» -/
def healthFine : Grade → NatCents × NatCents
  | .light => (euros 600, euros 3000)
  | .serious => (euros 3001, euros 60000)
  | .verySerious => (euros 60001, euros 1200000)
def welfareFine : Grade → NatCents × NatCents
  | .light => (0, euros 600)
  | .serious => (euros 601, euros 6000)
  | .verySerious => (euros 6001, euros 100000)

/-- Highest fine when the offence paid: up to double the profit once the profit is above the ordinary maximum. For welfare the fine is also never below the profit.
    [L:2003:8 art. 88] «podrá superarse hasta el duplo del beneficio obtenido por el infractor, cuando dicho beneficio exceda de la cuantía máxima de la multa»
    [L:2007:32 art. 16] «en ningún caso podrá ser inferior en su cuantía al mismo» «El límite superior de las multas podrá superarse hasta el duplo del beneficio obtenido por el infractor» -/
def topWithProfit (top profit : NatCents) : NatCents := if top < profit then 2 * profit else top
def welfareRange (g : Grade) (profit : NatCents) : NatCents × NatCents := (max (welfareFine g).1 profit, topWithProfit (welfareFine g).2 profit)

theorem welfare_range_sound (g : Grade) (p : Nat) : (show Nat from (welfareRange g p).1) ≤ (welfareRange g p).2 := by
  cases g <;> simp only [welfareRange, welfareFine, topWithProfit, euros] <;> grind

theorem profitable_cruelty : welfareRange .serious (euros 20000) = (euros 20000, euros 40000) := by decide

/-- The same grade costs far more under the act on health than under that on welfare. -/
theorem health_dearer (g : Grade) : (show Nat from (welfareFine g).2) < (healthFine g).2 := by cases g <;> decide

/-- Grade of a breach of the duties of care by its result. [L:2007:32 art. 14] «cuando concurra la intención de provocar la tortura o muerte de los mismos» «cuando produzca lesiones de gravedad o permanentes, deformaciones o defectos graves de los mismos o una situación de estrés grave» «siempre que no se produzcan lesiones permanentes, deformidades o defectos graves, o la muerte de los animales» -/
inductive Harm where | none | graveInjuryOrStress | death deriving DecidableEq, Repr
def careBreach (h : Harm) (meantTortureOrDeath : Bool) : Option Grade :=
  if meantTortureOrDeath then some .verySerious else match h with
  | .none => some .light
  | .graveInjuryOrStress => some .serious
  | .death => Option.none

/-- FINDING: a farmer whose neglect kills animals without his meaning it falls, by the letter, between the grades: the light offence excludes death, the serious one lists grave injuries, deformities and stress but not death, the very serious one asks for intent. (My reading: only by holding that whoever kills has first gravely injured is it serious.) -/
theorem death_by_neglect_unnamed : careBreach .death false = none ∧ careBreach .graveInjuryOrStress false = some .serious ∧ careBreach .none false = some .light := by decide

/-- A second offence of the same grade within two years of a final sanction: a light one becomes serious and a serious one very serious. `earlier`: grade of the first. For the start of the two years see `two_clocks`. [L:2007:32 art. 14] «La segunda o ulterior infracción grave que suponga reincidencia con otra infracción grave cometida en el plazo de dos años» «La segunda o ulterior infracción leve que suponga reincidencia con otra infracción leve cometida en el plazo de dos años»
    [L:2003:8 art. 84] «La segunda o ulterior infracción leve que suponga reincidencia con otra infracción leve cometida en el plazo de dos años» -/
def Grade.repeated : (now earlier : Grade) → Grade
  | .light, .light => .serious
  | .serious, .serious => .verySerious
  | g, _ => g

/-- Repetition under the act on welfare, by its two articles: the one counts the two years from the final sanction of the first offence, the other from the day the first offence was committed (or ended).
    [L:2007:32 art. 14] «cometida en el plazo de dos años, contados desde la sanción por resolución firme en vía administrativa de la primera de ellas» [L:2007:32 art. 15] «La fecha a partir de la cual se contará dicho plazo será el día que conste en autos que cometió la primera infracción o, si es continuada, desde el día que dejó de cometerla.» -/
def repeatedByArticle14 (firstSanctionFinal second : Date) : Bool := decide (firstSanctionFinal ≤ second) && decide (second ≤ civilExpiry firstSanctionFinal (.years 2))
def repeatedByArticle15 (firstCommitted firstSanctionFinal second : Date) : Bool := decide (firstSanctionFinal ≤ second) && decide (second ≤ civilExpiry firstCommitted (.years 2))

/-- FINDING: the act on welfare has two clocks for repetition. An offence of January 2024, sanctioned for good in January 2025, and a second one of June 2026: repeated by article 14 (which raises the grade), not repeated by article 15 (which defines repetition). -/
theorem two_clocks : repeatedByArticle14 ⟨2025, 1, 15⟩ ⟨2026, 6, 1⟩ = true ∧ repeatedByArticle15 ⟨2024, 1, 15⟩ ⟨2025, 1, 15⟩ ⟨2026, 6, 1⟩ = false := by decide

/-- The act on welfare may add half to the fine of a repeated offender, and take off a fifth from one who admits the offence without pleading. [L:2007:32 art. 18] «podrá reducir la cuantía de la sanción pecuniaria hasta en un 20 por cien si el presunto infractor reconoce la comisión de la infracción» «podrá incrementar la cuantía hasta en un 50 por ciento si el infractor es reincidente»
    [L:2007:32 art. 15] «Existe reincidencia si se produce la comisión de más de una infracción de la misma naturaleza en el término de dos años» -/
def leastAfterAdmission (fine : NatCents) : NatCents := fine - fine * 20 / 100

/-- One fact that breaks several rules of animal health is fined only for the gravest. [L:2003:8 art. 89] «Cuando un solo hecho sea constitutivo de dos o más infracciones, se sancionará solamente por la más grave.» «No obstante lo dispuesto en el párrafo anterior, si, en razón de las circunstancias concurrentes, se apreciara una cualificada disminución de la culpabilidad del imputado» -/
def gravest (a b : Grade) : Grade := match a, b with
  | .verySerious, _ | _, .verySerious => .verySerious
  | .serious, _ | _, .serious => .serious
  | _, _ => .light

/-- Welfare offences are barred after four years, three years and one year from the act, or from its end if it went on. [L:2007:32 art. 23] «Las infracciones muy graves prescribirán a los cuatro años, las graves a los tres años y las leves al año» -/
def barredFrom (ended : Date) (g : Grade) : Date := civilExpiry ended (.years (match g with | .verySerious => 4 | .serious => 3 | .light => 1))

/-- The act on welfare is for vertebrates kept for production, wild species bred for it included, and for animals in experiments: not for pets, hunting and fishing, bullfights or regulated sports. [L:2007:32 art. 2] «Los animales vertebrados de producción.» «La caza y la pesca.» «Los espectáculos taurinos previstos en los artículos 2 y 10 de la Ley 10/1991, de 4 de abril, sobre potestades administrativas en materia de espectáculos taurinos, y las competiciones deportivas regladas» «animales utilizados con fines de experimentación u otros fines científicos» «Los animales de compañía» -/
inductive AnimalUse where | production | experiment | pet | huntOrFishing | bullfightOrSport | bees deriving DecidableEq, Repr
def AnimalUse.underWelfareAct : AnimalUse → Bool | .production | .experiment => true | _ => false

end SpanishLaw.Public.FarmAnimals
