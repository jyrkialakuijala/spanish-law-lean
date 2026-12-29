import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Hunting: who may hunt, whose is the game, who pays for the damage

Ley 1/1970 on hunting, article 65 of the act on nature (Ley 42/2007) and the seventh additional provision of the traffic act on cars that hit game. Almost every autonomous community has its own act on hunting, which is applied first in its territory and is not modelled; seasons and species too are fixed there. Areas are square metres, times seconds.
The crimes and misdemeanours of articles 42 and 43 of the act of 1970 were repealed as far as the criminal code of 1995 says so; they are not modelled.

COVERS L:1970:1 3, 6, 16, 19, 22, 31, 33, 34, 48, 49, 52
COVERS L:2007:42 65
COVERS RDLEG:2015:6 da-7
COVERS LO:1995:10 19
LEFT OUT L:1970:1 1, 2, 4, 5, 7-15, 17, 18, 20, 21, 23-30, 32: aims, kinds of land, seasons, local reserves, crops
LEFT OUT L:1970:1 31: the other prohibitions (night, snow, beats, protected species and so on)
LEFT OUT L:1970:1 35, 37-47, 50, 51, 53, da-unica, dt-1, dt-2, df-1, df-2, df-3: levies, councils, wardens, crimes, two months to report an offence, confiscation, safety measures
LEFT OUT L:1970:1 16: smaller areas in the islands, land inside the reserve, co-owned land
LEFT OUT L:1970:1 19, 34, 52: parks and gardens, renewal of the licence, special licences (falconry, ferrets, packs of dogs), compensation above the insured sum
LEFT OUT L:1970:1 49: one fact that breaks several rules, offenders whose office is to enforce the act
LEFT OUT L:2007:42 65: species, forbidden methods, fences
-/

namespace SpanishLaw.Public.Hunting

open SpanishLaw.Core

/-! ## The hunter -/

structure Hunter where
  /-- Whole years of age. -/
  age : Nat
  emancipated : Bool
  licence : Bool
  consentOfRepresentative : Bool
  /-- With one or more hunters of full age. -/
  accompaniedByAdult : Bool
  /-- Finally sanctioned under the act and has not yet paid or served it. -/
  openSanction : Bool
  deriving DecidableEq, Repr

/-- A licence can be had by a minor only with the written consent of his representative; by nobody with an unpaid sanction. [L:1970:1 art. 3] «Para obtener la licencia de caza el menor de edad no emancipado necesitará autorización escrita de la persona que legalmente le represente.» [L:1970:1 art. 34] «no podrán obtener o renovar dicha licencia sin acreditar, previamente, que han cumplido las penas impuestas o abonado el importe de las multas» -/
def Hunter.mayGetLicence (h : Hunter) : Bool := (decide (18 ≤ h.age) || h.emancipated || h.consentOfRepresentative) && !h.openSanction

/-- May hunt, with or without a gun (firearm, air or gas gun). "Over fourteen" is read as having reached fourteen.
    [L:1970:1 art. 3] «El derecho a cazar corresponde a toda persona mayor de catorce años que esté en posesión de la licencia de caza» «Para cazar con armas de fuego o accionadas por aire u otros gases comprimidos será necesario haber alcanzado la mayoría de edad penal o ir acompañado por otro u otros cazadores mayores de edad» [L:1970:1 art. 31] «quienes no hubieran alcanzado los dieciocho años de edad y no fueren acompañados por otro cazador mayor de edad»
    [LO:1995:10 art. 19] «Los menores de dieciocho años no serán responsables criminalmente con arreglo a este Código.» -/
def Hunter.mayHunt (h : Hunter) (withGun : Bool) : Bool :=
  decide (14 ≤ h.age) && h.licence && (!withGun || decide (18 ≤ h.age) || h.accompaniedByAdult)

/-- Beaters and helpers who carry no uncased hunting weapon need no licence. [L:1970:1 art. 34] «sin portar armas de caza desenfundadas, a ojeos, batidas o monterías, no precisarán licencia de caza» -/
def needsLicence (helperOnly carriesUncasedWeapon : Bool) : Bool := !helperOnly || carriesUncasedWeapon

/-- Being emancipated opens the licence but not the gun: the age for the gun is that of criminal responsibility. -/
theorem emancipated_still_accompanied :
    let h : Hunter := ⟨16, true, true, false, false, false⟩
    h.mayGetLicence = true ∧ h.mayHunt true = false ∧ h.mayHunt false = true ∧ { h with accompaniedByAdult := true }.mayHunt true = true := by decide

/-! ## The land -/

/-- Least area of a private reserve, in square metres (250 hectares are 2 500 000).
    [L:1970:1 art. 16] «de 250 hectáreas si el objeto principal del aprovechamiento cinegético es la caza menor, y de 500 hectáreas si se trata de caza mayor» «serán de 500 hectáreas en el caso de caza menor y de 1.000 hectáreas en el de caza mayor» -/
def leastArea (bigGame severalOwners : Bool) : Nat :=
  2500000 * (if bigGame then 2 else 1) * (if severalOwners then 2 else 1)

/-- Smaller reserves of one single owner that the administration may authorise where nothing else can be hunted. The first area must be exceeded; that for waterfowl may be lowered further in exceptional cases.
    [L:1970:1 art. 16] «No obstante, en zonas donde la única explotación cinegética viable sea la caza menor de pelo, el Ministerio de Agricultura podrá autorizar la constitución de cotos privados de un solo propietario, cuando la superficie de la finca sea superior a 20 hectáreas. En circunstancias similares, tratándose de aves acuáticas, la superficie mínima será de 100 hectáreas, salvo casos excepcionales» -/
inductive SpecialZone where | onlyHaresAndRabbits | onlyWaterfowl deriving DecidableEq, Repr
def SpecialZone.mayBeAuthorised (z : SpecialZone) (squareMetres : Nat) (exceptional : Bool) : Bool :=
  match z with
  | .onlyHaresAndRabbits => decide (200000 < squareMetres)
  | .onlyWaterfowl => decide (1000000 ≤ squareMetres) || exceptional

/-- FINDING: two neighbours who join need twice the land that one of them would need alone. Each with 200 hectares, they reach 400 and may found no private reserve for small game; a single owner of the same 400 may. -/
theorem joining_costs_double : leastArea false true > 4000000 ∧ leastArea false false ≤ 4000000 := by decide

/-- Fenced land not under a special regime: hunting forbidden, unless one can walk in by usable ways and the owner has put up no sign. [L:1970:1 art. 19] «la caza estará permanentemente prohibida, salvo en el supuesto contenido en el número siguiente» «se considerarán, a efectos cinegéticos, como terrenos abiertos, salvo que el propietario haga patente mediante carteles o señales la prohibición de entrada» -/
def openForHunting (fenced usableEntries signs : Bool) : Bool := !fenced || (usableEntries && !signs)

/-! ## The game -/

structure Pursuit where
  /-- The game was wounded where the hunter was allowed to hunt. -/
  woundedLawfully : Bool
  /-- It fell on fenced land. -/
  fenced : Bool
  /-- On land under a special hunting regime, such as another reserve. -/
  specialRegime : Bool
  smallGame : Bool
  aloneWithoutGunOrDog : Bool
  visibleFromBoundary : Bool
  deriving DecidableEq, Repr

/-- May he follow the wounded animal onto another's land without asking? `none`: he had no right to it from the start.
    [L:1970:1 art. 22] «tiene derecho a cobrarla, aunque entre en propiedad ajena» «Cuando el predio ajeno estuviere cercado, o sometido a régimen cinegético especial, necesitará permiso del dueño de la finca» «En los terrenos abiertos sometidos a régimen cinegético especial, y para piezas de caza menor, no será necesario el permiso» -/
def Pursuit.withoutPermission (p : Pursuit) : Option Bool :=
  if !p.woundedLawfully then none
  else if p.fenced then some false
  else if p.specialRegime then some (p.smallGame && p.aloneWithoutGunOrDog && p.visibleFromBoundary)
  else some true

/-- On common hunting land nobody may shoot at game that another hunter has raised and still follows with a reasonable chance. [L:1970:1 art. 22] «cualquier otro cazador deberá abstenerse, en tanto dure la persecución, de abatir o intentar abatir dicha pieza» «vaya en su seguimiento y tenga una razonable posibilidad de cobrarla» -/
def othersMustAbstain (commonLand followed reasonableChance : Bool) : Bool := commonLand && followed && reasonableChance

/-- Who refuses entry must hand over the animal if it is found and can be caught. [L:1970:1 art. 22] «El que se negare a conceder el permiso de acceso estará obligado a entregar la pieza, herida o muerta, siempre que fuere hallada y pudiere ser aprehendida.» -/
def mustHandOver (refused found canBeCaught : Bool) : Bool := refused && found && canBeCaught

inductive Claim where | firstBlood | kill deriving DecidableEq, Repr

/-- In doubt, after local custom: small game to who killed it, big game to who drew the first blood. [L:1970:1 art. 22] «Cuando haya duda respecto a la propiedad de las piezas de caza, se aplicarán los usos y costumbres del lugar.» «corresponderá al cazador que le hubiere dado muerte cuando se trate de caza menor, y al autor de la primera sangre cuando se trate de caza mayor» -/
def winner (custom : Option Claim) (bigGame : Bool) : Claim := custom.getD (if bigGame then .firstBlood else .kill)

theorem boar_and_hare : winner none true = .firstBlood ∧ winner none false = .kill ∧ winner (some .kill) true = .kill := by decide

/-! ## Damage -/

inductive Payer where | holderOfHunting | landowner | driver | roadOwner | hunter | wholeParty | huntingService | nobody deriving DecidableEq, Repr

/-- Where the game came from. -/
inductive Origin where
  /-- Private or local reserve (*terrenos acotados*). -/
  | reserve
  /-- Refuge, national reserve, national park or land under controlled hunting. -/
  | stateManaged
  | commonLand
  deriving DecidableEq, Repr

/-- Damage by game (crops, cattle): the holder of the hunting rights, and in the second place the owner of the land, or for land managed by the state its hunting service. The text asks for no fault. For game from common land it names nobody (empty list). [L:1970:1 art. 33] «serán responsables de los daños originados por las piezas de caza procedentes de los terrenos acotados. Subsidiariamente, serán responsables los propietarios de los terrenos.» «De los daños producidos por la caza procedente de Refugios, Reservas Nacionales y Parques Nacionales y de los que ocasione la procedente de terrenos de caza controlada responderán los titulares de los aprovechamientos de caza y subsidiariamente el Servicio de Pesca Continental, Caza y Parques Nacionales.»
    [L:1970:1 art. 6] «corresponderán al propietario o a los titulares de otros derechos reales o personales que lleven consigo el uso y disfrute del aprovechamiento de la caza» -/
def payersForGame : Origin → List Payer
  | .reserve => [.holderOfHunting, .landowner]
  | .stateManaged => [.holderOfHunting, .huntingService]
  | .commonLand => []

/-- Damage by the hunter himself: he pays unless only the victim's fault or *force majeure* caused it; if nobody knows who shot a person, the whole party is liable jointly (hunting with weapons only). `nobody`: this act names no one.
    [L:1970:1 art. 33] «Todo cazador estará obligado a indemnizar los daños que causare con motivo del ejercicio de la caza, excepto cuando el hecho fuera debido únicamente a culpa o negligencia del perjudicado o a fuerza mayor.» «En la caza con armas, si no consta el autor del daño causado a las personas, responderán solidariamente todos los miembros de la partida de caza» -/
def payerForShot (onlyVictimOrForceMajeure authorKnown harmToPerson withWeapons : Bool) : Payer :=
  if onlyVictimOrForceMajeure then .nobody else if authorKnown then .hunter else if harmToPerson && withWeapons then .wholeParty else .nobody

/-- FINDING: the joint liability of the party covers harm to persons only. If one of several hunters shoots a cow or a car and it is not known who, this act names nobody who pays. -/
theorem unknown_shot_at_a_cow : payerForShot false false true true = .wholeParty ∧ payerForShot false false false true = .nobody := by decide

/-- Insurance is compulsory for whoever hunts with weapons, and only for harm to persons. [L:1970:1 art. 52] «Todo cazador con armas deberá concertar un contrato de seguro que cubra la obligación de indemnizar los daños a las personas» -/
def mustInsure (withWeapon : Bool) : Bool := withWeapon

/-- A car hits game on a public road. The driver bears it, and nobody may ask him for the value of the animal. The holder of the hunting rights (failing him the owner of the land) pays if the accident is the direct result of a collective hunt for big game on the same day or ended within twelve hours before (reading adopted: the text says "ended twelve hours before", taken as twelve hours at most). The owner of the road may be liable for a fence not mended in time or a missing sign on a stretch with many such accidents: open, so an input.
    [RDLEG:2015:6 art. da-7] «será responsable de los daños a personas o bienes el conductor del vehículo, sin que pueda reclamarse por el valor de los animales que irrumpan en aquéllas» «No obstante, será responsable de los daños a personas o bienes el titular del aprovechamiento cinegético o, en su defecto, el propietario del terreno» «consecuencia directa de una acción de caza colectiva de una especie de caza mayor llevada a cabo el mismo día o que haya concluido doce horas antes de aquél» «También podrá ser responsable el titular de la vía pública en la que se produzca el accidente como consecuencia de no haber reparado la valla de cerramiento en plazo, en su caso, o por no disponer de la señalización específica de animales sueltos en tramos con alta accidentalidad» -/
structure RoadAccident where
  directResultOfCollectiveBigGameHunt : Bool
  huntOnSameDay : Bool
  /-- Seconds from the end of the hunt to the accident. -/
  sinceHunt : Nat
  roadFenceOrSignMissing : Finding
  deriving DecidableEq, Repr

def RoadAccident.payer (a : RoadAccident) (holderExists : Bool) : Payer :=
  if a.directResultOfCollectiveBigGameHunt && (a.huntOnSameDay || decide (a.sinceHunt ≤ 43200)) then
    if holderExists then .holderOfHunting else .landowner
  else .driver
def RoadAccident.roadOwnerToo (a : RoadAccident) : Option Bool := a.roadFenceOrSignMissing.decide true false

/-- FINDING: against the road user the traffic act turns the rule of the hunting act round. The holder of a reserve pays without fault for the crops that his boars eat, but for the car that the same boar hits he pays only after a collective hunt; otherwise the driver bears his own damage. -/
theorem boar_in_field_and_on_road (h : Bool) (s : Nat) (f : Finding) :
    (payersForGame .reserve).head? = some .holderOfHunting ∧ (RoadAccident.mk false h s f).payer true = .driver := by
  simp [payersForGame, RoadAccident.payer]

theorem hunt_ended_the_evening_before :
    (RoadAccident.mk true false 43200 .denied).payer true = .holderOfHunting ∧ (RoadAccident.mk true false 43201 .denied).payer true = .driver := by decide

/-! ## Prohibitions and fines -/

/-- General bans of the act on nature: birds in the mating, breeding and rearing season and migrants on their way back to breed; having or using lead shot in wetlands of the Ramsar list, of Natura 2000 or in protected natural areas.
    [L:2007:42 art. 65] «Queda prohibido con carácter general el ejercicio de la caza de aves durante la época de celo, reproducción y crianza y la caza durante el trayecto de regreso hacia los lugares de cría en el caso de especies migratorias» «Se prohíbe la tenencia y el uso de munición que contega plomo durante el ejercicio de la caza y el tiro deportivo, cuando estas actividades se ejerzan en zonas húmedas incluidas en la Lista del Convenio relativo a Humedales de Importancia Internacional, en las de la Red Natura 2000 y en las incluidas en espacios naturales protegidos» -/
def bannedByNatureAct (birdInBreedingOrReturn leadShot protectedWetland : Bool) : Bool := birdInBreedingOrReturn || (leadShot && protectedWetland)

inductive Grade where | light | lessSerious | serious deriving DecidableEq, Repr

/-- Highest fine, in pesetas, as the text gives it. [L:1970:1 art. 48] «las graves, con multa de 3.500 hasta 5.000 pesetas; las menos graves, con multa de 2.000 hasta 3.500 pesetas, y las leves con multa de 250 hasta 2.000 pesetas» -/
def Grade.maxPesetas : Grade → Nat
  | .light => 2000
  | .lessSerious => 3500
  | .serious => 5000

/-- With repetition: half more the first time, double from the second. Offences five years old or more when the new one is reported do not count. [L:1970:1 art. 49] «No se tendrán en cuenta infracciones cometidas con cinco o más años de anterioridad, contados a partir de la fecha de la denuncia.» «incrementando el importe de la multa en el 50 por 100 cuando se trate de reincidencia simple, y en el 100 por 100o cuando se reincida por segunda o más veces» -/
def fineWithRepetition (pesetas repetitions : Nat) : Nat :=
  if repetitions = 0 then pesetas else if repetitions = 1 then pesetas + pesetas / 2 else 2 * pesetas

def countsAsRepetition (earlier reported : Date) : Bool := decide (reported < earlier.addMonths 60)

/-- With a mitigating circumstance the two higher grades may be fined down to half of their minimum. [L:1970:1 art. 49] «si a juicio de la Administración concurriere alguna circunstancia atenuante, podrá reducirse el importe de la multa hasta el 50 por 100 de su límite mínimo» -/
def Grade.minPesetas : Grade → Nat
  | .light => 250
  | .lessSerious => 2000
  | .serious => 3500
def Grade.leastPesetas (g : Grade) (mitigated : Bool) : Nat := if mitigated && g ≠ .light then g.minPesetas / 2 else g.minPesetas

/-- FINDING: mitigation is only for the higher grades, but even so a mitigated serious offence (1750 pesetas) can cost less than an ordinary light one (up to 2000). -/
theorem mitigated_serious_below_light : Grade.serious.leastPesetas true < Grade.light.maxPesetas := by decide

/-- FINDING: the fines of the state act have stayed in pesetas since 1970: no administrative fine of this act for one hunting offence passes 10 000 pesetas, however often it is repeated. Beside it stands the loss of the licence. [L:1970:1 art. 48] «La reincidencia en infracciones administrativas graves y menos graves de caza llevará consigo la retirada de la licencia o la privación de la facultad de obtenerla por tiempo comprendido entre dos meses y un año.» «Tratándose de multas derivadas del incumplimiento de medidas acordadas por la Administración» «sin exceder de 5.000 pesetas cada una ni de 50.000 pesetas en total» -/
theorem fines_of_1970 (g : Grade) (n : Nat) : fineWithRepetition g.maxPesetas n ≤ 10000 := by
  unfold fineWithRepetition; cases g <;> simp only [Grade.maxPesetas] <;> split <;> (try split) <;> omega

end SpanishLaw.Public.Hunting
