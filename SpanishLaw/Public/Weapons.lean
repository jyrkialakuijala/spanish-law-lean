import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Weapons: who may buy, keep and sell them

Real Decreto 137/1993. The fines of the act on public security are in `PublicSecurity`; possession without licence can be a crime, which is not here.

COVERS LO:2015:4 36, 39
COVERS RD:1993:137 3-5, 45-46, 49, 51-52, 54, 88, 90, 93-97, 98-102, 104-106, 109, 129, 132-133, 144, 146, 156, 165
LEFT OUT RD:1993:137 133: storage in clubs and firms for custody
LEFT OUT RD:1993:137 146: signs in public places
LEFT OUT LO:2015:4 36, 39: other infringements, confiscation (see `PublicSecurity`)
LEFT OUT RD:1993:137 3: other weapons of each class
LEFT OUT RD:1993:137 4: museums and collectors
LEFT OUT RD:1993:137 5: weapons of the police and army, chargers, ammunition, imitations
LEFT OUT RD:1993:137 45: shows and exhibitions of weapons
LEFT OUT RD:1993:137 46: safety of shops
LEFT OUT RD:1993:137 49: residents of other member states
LEFT OUT RD:1993:137 90: review of the weapons of officials
LEFT OUT RD:1993:137 93: weapons of historical value
LEFT OUT RD:1993:137 96: weapons of officials and guards
LEFT OUT RD:1993:137 98: officials in service
LEFT OUT RD:1993:137 105: number of weapons under each card
LEFT OUT RD:1993:137 109: junior classes of sport shooting
LEFT OUT RD:1993:137 156: fines of makers and dealers
LEFT OUT RD:1993:137 165: weapons of officials and of historical value
-/

namespace SpanishLaw.Public.Weapons

open SpanishLaw.Core

/-- The classes of article 3 that private persons meet. -/
inductive Weapon where
  /-- Class 1. -/
  | handgun
  /-- Class 2.2: rifle for big game. -/
  | bigGameRifle
  /-- Class 3.1: rimfire rifle of calibre .22 for sport. -/
  | sportRifle
  /-- Class 3.2. -/
  | shotgun
  /-- Class 3.3: air rifle above 24.2 joules at the muzzle. -/
  | strongAirRifle
  /-- Class 4.1: repeating or semi-automatic air weapon; 4.2: single shot. -/
  | repeatingAirGun | singleShotAirGun
  /-- Class 5.1: knives and blades that are not forbidden. -/
  | blade
  /-- Class 7.2. -/
  | crossbow
  /-- Class 7.5: bows, spear guns. -/
  | bow
  /-- Class 7.6: alarm pistols, flares, for a use the decree admits. For any other use they are forbidden, like the last case. [RD:1993:137 art. 5] «Las armas de alarma y señales que no vayan a emplearse para actividades deportivas, adiestramiento canino profesional, espectáculos públicos, actividades recreativas, filmaciones cinematográficas y artes escénicas, así como para fines de coleccionismo.» -/
  | alarmPistol
  /-- Folding knife, not automatic, blade over 11 centimetres. -/
  | longFoldingKnife
  /-- Dagger, sword stick, automatic knife, knuckleduster, nunchaku, truncheon, stun gun, silencer, sawn-off gun, defence spray without the approval of the Ministry of Health. -/
  | forbidden
  deriving DecidableEq, Repr

/-- What the holder needs.
    [RD:1993:137 art. 96] «La tenencia y el uso de las armas de las categorías 1.ª, 2.ª y 3.ª precisará de licencia de armas.» «La licencia de armas B para armas de fuego cortas de particulares.» «La licencia D de arma larga rayada para caza mayor.» «Los poseedores de armas de las categorías 3.ª y 7.ª, 2 y 3, precisarán licencia de armas E.» «Para llevar y usar armas de la categoría 4.ª se necesita obtener tarjeta de armas.»
    Licence F, for registered sport shooters, covers a handgun or long gun for competition. [RD:1993:137 art. 106] «La adquisición y tenencia de armas de la categoría 5.ª, 1, es libre para personas mayores de edad.» -/
inductive Paper where
  | licenceB | licenceD | licenceE | licenceF
  /-- Card of the mayor, for use outside the home. -/
  | municipalCard
  /-- Sport card in force. -/
  | sportCard
  /-- Identity document that proves full age; the holder of any other paper has one too. -/
  | proofOfAge
  deriving DecidableEq, Repr

/-- Does this paper let its holder buy and keep this weapon at home? Class 4 needs no card for that, only the declaration of the sale. Licence F only for weapons of competition.
    [RD:1993:137 art. 54] «se podrán adquirir y tener en el propio domicilio, sin otro trámite que la declaración de la venta» «requerirá la acreditación ante el establecimiento vendedor y su consignación en los correspondientes libros de las respectivas tarjetas deportivas en vigor» «previa acreditación de la mayoría de edad del comprador»
    [RD:1993:137 art. 4] «Se prohíbe la fabricación, importación, circulación, publicidad, compraventa, tenencia y uso de las siguientes armas o de sus imitaciones» «Los bastones-estoque, los puñales de cualquier clase y las navajas llamadas automáticas.»
    [RD:1993:137 art. 5] «se prohíbe la comercialización, publicidad, compraventa, tenencia y uso de las navajas no automáticas cuya hoja exceda de 11 centímetros» «la compraventa y la tenencia exclusivamente en el propio domicilio, con fines de ornato y coleccionismo» -/
def Paper.allows (competitionWeapon : Bool) : Paper → Weapon → Bool
  | .licenceB, .handgun => true
  | .licenceD, .bigGameRifle => true
  | .licenceE, .sportRifle | .licenceE, .shotgun | .licenceE, .strongAirRifle | .licenceE, .crossbow => true
  | .licenceF, .handgun | .licenceF, .bigGameRifle | .licenceF, .sportRifle | .licenceF, .shotgun => competitionWeapon
  | .sportCard, .bow => true
  | .proofOfAge, .blade | .proofOfAge, .alarmPistol => true
  | _, .repeatingAirGun | _, .singleShotAirGun => true
  | _, _ => false

/-- No paper of a private person lets him buy a forbidden weapon. -/
theorem forbidden_for_all (p : Paper) (c : Bool) : p.allows c .forbidden = false := by cases p <;> rfl

/-- The document of the weapon itself, besides the licence of the person; it passes a review every five years, with the renewal of the licence. [RD:1993:137 art. 90] «Las armas que precisen guía de pertenencia, pasarán revista cada cinco años.» [RD:1993:137 art. 88] «cada arma habrá de estar documentada con su correspondiente guía de pertenencia» -/
def Weapon.needsOwnershipGuide : Weapon → Bool
  | .handgun | .bigGameRifle | .sportRifle | .shotgun | .strongAirRifle | .crossbow => true
  | _ => false

/-! ## Obtaining a licence -/

structure Applicant where
  born : Date
  residesInSpain : Bool
  /-- Psychological and physical report, clean record and conduct as the authority finds them. -/
  fit : Bool
  /-- Passed the test for rifles for big game and for shotguns. -/
  passedTest : Bool
  /-- Qualified as a sport shooter under the rules of sport. -/
  sportShooter : Bool
  /-- For a handgun: special risk and necessity, found by the *Guardia Civil*. -/
  specialRiskAndNeed : Bool
  deriving Repr

/-- May the paper be granted? The authority weighs fitness, conduct and need: they are inputs. `forShotgun`: licence E is asked for a shotgun, and then needs the test; for a rimfire rifle or an air rifle the text asks for none. The age of fourteen is said for card A (repeating air weapons) only; for the card of a single-shot weapon, and for the sport card, the decree names no age: `none`.
    [RD:1993:137 art. 129] «que estén habilitados con arreglo a las normas deportivas para la práctica del tiro olímpico o de cualquiera otra modalidad deportiva»
    [RD:1993:137 art. 102] «solamente podrán ser expedidas a los españoles y extranjeros con residencia en España, que sean mayores de edad» «las personas que superen las pruebas de capacitación»
    [RD:1993:137 art. 98] «el hecho de haber tenido una condena por un delito doloso violento se considerará indicativo de dicho riesgo»
    [RD:1993:137 art. 97] «Certificado de antecedentes penales en vigor.»
    [RD:1993:137 art. 99] «la razón de defensa de personas o bienes, por sí sola, no justifica la concesión de la licencia, cuya expedición tendrá carácter restrictivo, limitándose a supuestos de existencia de riesgo especial y de necesidad» -/
def mayObtain (a : Applicant) (today : Date) (forShotgun repeatingAirWeapon : Bool) : Paper → Option Bool
  | .licenceB => some (a.fit && a.residesInSpain && decide (18 ≤ completedAgeYears a.born today) && a.specialRiskAndNeed)
  | .licenceD => some (a.fit && a.residesInSpain && decide (18 ≤ completedAgeYears a.born today) && a.passedTest)
  | .licenceE => some (a.fit && a.residesInSpain && decide (18 ≤ completedAgeYears a.born today) && (!forShotgun || a.passedTest))
  | .licenceF => some (a.fit && a.residesInSpain && decide (18 ≤ completedAgeYears a.born today) && a.sportShooter)
  | .municipalCard =>
      if !a.fit then some false
      else if repeatingAirWeapon then some (decide (14 ≤ completedAgeYears a.born today))
      else none
  | .sportCard => none
  | .proofOfAge => some (decide (18 ≤ completedAgeYears a.born today))

/-- Wishing to defend one's home is not enough for a handgun. -/
theorem self_defence_not_enough (a : Applicant) (d : Date) (s r : Bool) (h : a.specialRiskAndNeed = false) : mayObtain a d s r .licenceB = some false := by simp [mayObtain, h]

/-- Five years; for those past sixty-seven a visa at three years (*mayores de*: the birthday has passed, as with full age). The authority may ask for proof of health more often. How many weapons.
    [RD:1993:137 art. 99] «Estas licencias tendrán cinco años de validez» «Nadie podrá poseer más de una licencia B, y cada licencia no amparará más de un arma.» [RD:1993:137 art. 100] «tendrá cinco años de validez y autorizará para llevar y usar hasta cinco armas de la categoría 2.ª, 2» [RD:1993:137 art. 101] «Su número no excederá de seis escopetas o de seis armas largas rayadas para tiro deportivo, ni de doce armas en total.»
    [RD:1993:137 art. 104] «las expedidas a mayores de sesenta y siete años necesitarán ser visadas a los tres años desde la fecha de su expedición» -/
def firstRenewalOrVisa (issued : Date) (age : Nat) : Date := issued.addYears (if 67 ≤ age then 3 else 5)

def holdingsWithinLicenceE (shotguns sportRifles total : Nat) : Bool := decide (shotguns ≤ 6) && decide (sportRifles ≤ 6) && decide (total ≤ 12)

/-- How many weapons one licence covers. Licence F depends on the class of the shooter, 1 to 3; under class 2 and 1 it "may" reach the number given. `none`: no number in the paper.
    [RD:1993:137 art. 132] «La de tercera clase autorizará la tenencia y el uso de un arma corta o un arma larga de concurso» «hasta seis armas de concurso» «hasta diez armas de concurso» -/
def Paper.mostWeapons (shooterClass : Nat) : Paper → Option Nat
  | .licenceB => some 1
  | .licenceD => some 5
  | .licenceE => some 12
  | .licenceF => some (if shooterClass == 1 then 10 else if shooterClass == 2 then 6 else 1)
  | _ => none

/-- A further weapon under licence D, or under F, needs its own leave to acquire; the first does not, nor do weapons under E.
    [RD:1993:137 art. 100] «La adquisición de cada una de las restantes requerirá la obtención previa de una autorización especial» [RD:1993:137 art. 132] «La licencia autorizará la adquisición de un arma de concurso.»
    [RD:1993:137 art. 49] «Para adquirir armas de fuego en España será necesario haber obtenido una autorización previa a tal efecto.» «No será necesaria dicha autorización especial de adquisición para personas residentes en España que previamente hubieran obtenido la licencia necesaria» -/
def needsLeaveToAcquire (p : Paper) (alreadyHeld : Nat) : Bool :=
  match p with
  | .licenceD | .licenceF => decide (0 < alreadyHeld)
  | _ => false

/-! ## Minors -/

inductive JuniorUse where
  | hunting
  /-- Sport shooting under rules that know the class "junior". -/
  | juniorSport
  deriving DecidableEq, Repr

/-- Use, not possession, and only beside an adult with a licence who has bound himself to watch. From sixteen rifles; from fourteen shotguns, and in sport also strong air rifles.
    [RD:1993:137 art. 109] «y las de la categoría 3.ª, 2 y 3, para competiciones deportivas en cuyos Reglamentos se halle reconocida la categoría «junior»»
    [RD:1993:137 art. 109] «que sean mayores de dieciséis años y menores de dieciocho, podrán utilizar exclusivamente para la caza o para el tiro deportivo» «pero no poseer ni llevar dentro de las poblaciones» «los mayores de catorce años y menores de dieciocho podrán utilizar las armas de la categoría 3.ª, 2, para la caza» «estén sometidos a la supervisión de un adulto titular de licencia de armas D, E o F» -/
def minorMayUse (age : Nat) (specialPermit supervised : Bool) (use : JuniorUse) (w : Weapon) : Bool :=
  specialPermit && supervised && decide (age < 18) &&
    match w with
    | .shotgun => decide (14 ≤ age)
    | .strongAirRifle => decide (14 ≤ age) && use == .juniorSport
    | .bigGameRifle | .sportRifle => decide (16 ≤ age)
    | _ => false

/-- A boy of fifteen may hunt with his father's shotgun, but may not buy a kitchen knife that counts as a weapon. -/
theorem fifteen : minorMayUse 15 true true .hunting .shotgun = true ∧ mayObtain ⟨⟨2011, 1, 1⟩, true, true, true, false, false⟩ ⟨2026, 6, 1⟩ false false .proofOfAge = some false := by decide

/-! ## Sale -/

inductive Seller where
  /-- Licensed dealer. -/
  | dealer
  | privatePerson
  deriving DecidableEq, Repr

structure Transfer where
  seller : Seller
  weapon : Weapon
  buyerPaper : Paper
  competition : Bool
  buyerAdult : Bool
  /-- Weapons the buyer already has under this paper. -/
  alreadyHeld : Nat
  /-- Class of a sport shooter, 1 to 3; of no weight under other papers. -/
  shooterClass : Nat
  /-- The special leave for a further weapon was given. -/
  leaveGiven : Bool
  /-- A dealer: the shop is authorised to sell firearms. -/
  shopAuthorised : Bool
  /-- The *Intervención de Armas* knows and changes the guide; for air weapons of class 4, the sale was declared to it and to the mayor. -/
  registeredWithGuard : Bool
  /-- Contract at a distance on a firearm or alarm weapon: identity and paper checked at delivery at the latest. -/
  atDistance : Bool
  identityChecked : Bool
  /-- For a long folding knife: only to keep at home as an ornament or in a collection. -/
  forDisplayAtHome : Bool
  deriving Repr

/-- [RD:1993:137 art. 94] «El particular que desee enajenar un arma tiene que hacer la cesión a persona que posea la licencia, tarjeta o certificado de inutilización correspondientes, siempre que sea necesario» «La cesión se hará con conocimiento de la Intervención de Armas, la cual recogerá la guía de pertenencia del vendedor y, a la vista del arma, extenderá una nueva al comprador»
    [RD:1993:137 art. 51] «informará de toda cesión o entrega que tenga lugar en España, a la Intervención de Armas de la Guardia Civil» [RD:1993:137 art. 52] «Dicho parte deberá ir acompañado de la licencia de armas del comprador» [RD:1993:137 art. 95] «podrán ser enajenadas las armas de fuego por sus titulares a comerciantes debidamente autorizados»
    [RD:1993:137 art. 49] «antes o, a más tardar, en el momento de la entrega de las armas, el armero o corredor autorizado o, en su caso, el Interventor de Armas y Explosivos comprobará la identidad del adquiriente y la licencia» [RD:1993:137 art. 46] «es precisa la correspondiente autorización»
    Whether the contract is void for this breach the decree does not say. The shop's authorisation is for firearms; the check at a distance is asked of firearms, the weapons treated like them and alarm weapons, not of blades or bows. That a private buyer of a bow shows a sport card is asked of shops only. -/
def Weapon.firearm : Weapon → Bool
  | .handgun | .bigGameRifle | .sportRifle | .shotgun => true
  | _ => false

def Transfer.lawful (t : Transfer) : Bool :=
  let airWeapon := t.weapon == .repeatingAirGun || t.weapon == .singleShotAirGun
  t.weapon != .forbidden
    && (t.buyerAdult || airWeapon || t.weapon == .bow)
    && (match t.weapon with
        | .longFoldingKnife => t.forDisplayAtHome
        | .blade | .alarmPistol => t.buyerAdult
        | .bow => t.buyerPaper == .sportCard || t.seller == .privatePerson
        | w => t.buyerPaper.allows t.competition w)
    && (!t.weapon.needsOwnershipGuide
        || (decide (t.alreadyHeld < (t.buyerPaper.mostWeapons t.shooterClass).getD (t.alreadyHeld + 1))
            && (!needsLeaveToAcquire t.buyerPaper t.alreadyHeld || t.leaveGiven)))
    && (!(t.weapon.needsOwnershipGuide || airWeapon) || t.registeredWithGuard)
    && (t.seller != .dealer || !t.weapon.firearm || t.shopAuthorised)
    && (!(t.atDistance && (t.weapon.needsOwnershipGuide || t.weapon == .alarmPistol)) || t.identityChecked)

/-- A shotgun handed over with only a private paper, the buyer holding licence E: not lawful until the guide is changed. -/
theorem private_paper_not_enough :
    Transfer.lawful ⟨.privatePerson, .shotgun, .licenceE, false, true, 0, 0, false, false, false, false, false, false⟩ = false
      ∧ Transfer.lawful ⟨.privatePerson, .shotgun, .licenceE, false, true, 0, 0, false, false, true, false, false, false⟩ = true := by decide

/-- The second rifle for big game needs its own leave, and a sixth is beyond the licence even with it. -/
theorem second_rifle :
    Transfer.lawful ⟨.dealer, .bigGameRifle, .licenceD, false, true, 1, 0, false, true, true, false, false, false⟩ = false
      ∧ Transfer.lawful ⟨.dealer, .bigGameRifle, .licenceD, false, true, 1, 0, true, true, true, false, false, false⟩ = true
      ∧ Transfer.lawful ⟨.dealer, .bigGameRifle, .licenceD, false, true, 5, 0, true, true, true, false, false, false⟩ = false := by decide

/-- A hunter of big game (licence D) cannot take over a shotgun. -/
theorem wrong_licence : Transfer.lawful ⟨.privatePerson, .shotgun, .licenceD, false, true, 0, 0, false, false, true, false, false, false⟩ = false := by decide

/-- Handguns and rifles for big game are advertised only in specialised papers; forbidden weapons and long folding knives not at all (for ornament and collection the text frees their trade and keeping, without a word on advertising). [RD:1993:137 art. 45] «sólo podrán ser objeto de publicidad en revistas, catálogos o folletos especializados» -/
def mayAdvertiseToAll : Weapon → Bool
  | .handgun | .bigGameRifle | .forbidden | .longFoldingKnife => false
  | _ => true

/-! ## Inheritance and loss of the licence -/

/-- The heirs must hand the weapons in as soon as they know, at the latest six months after the death; then one year to sell, to take over with an own licence or to make them useless.
    [RD:1993:137 art. 93] «los herederos o albaceas deberán depositar las armas en la Intervención de Armas de la Guardia Civil» «en cualquier caso dentro de los seis meses siguientes al fallecimiento» «Transcurrido el plazo de un año desde su depósito sin que el arma hubiera recibido ninguno de los destinos previstos en los apartados anteriores, la Dirección General de la Guardia Civil podrá llevar a cabo su destrucción» -/
def heirsDepositBy (p : Place) (death : Date) : Date := adminExpiry p death (.months 6)
def heirsDecideBy (p : Place) (deposited : Date) : Date := adminExpiry p deposited (.years 1)

/-- The same year when the licence ends, but the deposit is at once. [RD:1993:137 art. 165] «Al cesar en la habilitación para la tenencia legal de las armas, el interesado deberá depositarlas inmediatamente» -/
theorem heirs_example : heirsDepositBy .plain ⟨2026, 1, 15⟩ = ⟨2026, 7, 15⟩ := by decide

/-! ## Keeping and carrying -/

/-- At home. A handgun under licence B: a safe place under lock; any weapon under licence F: an approved safe. The weapons may also be left with a club or a firm for custody. What article 101 asks for class 3 names 3.1 and 3.2 only, not the strong air rifle, and the general duty of article 144 speaks of firearms: there `none`, as for the other weapons without a rule here. Ammunition may lie in the same safe in a compartment with its own lock.
    [RD:1993:137 art. 99] «en un lugar seguro bajo llave separada de su munición» [RD:1993:137 art. 133] «En los propios domicilios de los titulares, en cajas fuertes o armeros autorizados por la Dirección General de la Guardia Civil.»
    [RD:1993:137 art. 100] «en cajas fuertes o armeros autorizados por la Dirección General de la Guardia Civil» [RD:1993:137 art. 101] «en lugares seguros bajo llave, de forma que las armas y municiones no sean accesibles de manera conjunta» [RD:1993:137 art. 144] «A declarar, inmediatamente, en la Intervención de Armas correspondiente, la pérdida, destrucción, robo o sustracción» -/
def storageLawful (w : Weapon) (underLicenceF approvedSafe lockedPlace ammunitionApart : Bool) : Option Bool :=
  if w.firearm && (underLicenceF || w == .bigGameRifle) then some (approvedSafe && ammunitionApart)
  else if w.firearm then some ((approvedSafe || lockedPlace) && ammunitionApart)
  else none

/-- A handgun in the bedside drawer. -/
theorem drawer : storageLawful .handgun false false false false = some false := by decide

/-- Carrying outside the home. Whether there was need for a knife is for the officer to judge. In bars, meetings and places of leisure carrying is as a rule to be held unlawful ("in general", so the authority still judges); for those convicted of an offence against persons or property, or for misuse of weapons, or fined over weapons, always.
    [RD:1993:137 art. 146] «Deberá en general estimarse ilícito el hecho de llevar o usar cualquier clase de armas los concurrentes a establecimientos públicos y lugares de reunión, concentración, recreo o esparcimiento, así como en todo caso los que hubieran sufrido condena por delito contra las personas o la propiedad»
    [RD:1993:137 art. 146] «Queda prohibido portar, exhibir y usar fuera del domicilio, del lugar de trabajo, en su caso, o de las correspondientes actividades deportivas, cualquiera clase de armas de fuego cortas y armas blancas» «Queda al prudente criterio de las autoridades y sus agentes apreciar si el portador de las armas tiene o no necesidad de llevarlas consigo»
    [RD:1993:137 art. 105] «Su validez quedará limitada a los respectivos términos municipales.» «haber cumplido catorce años de edad» -/
def mayCarryBlade (atHomeWorkOrSport convictedOrFined : Bool) (needFound : Finding) : Option Bool :=
  if convictedOrFined then some false
  else if atHomeWorkOrSport then some true
  else needFound.decide true false

/-! ## Fines -/

/-- The fine of the decree for a private person who keeps a handgun or a rifle carelessly, in cents: 300.51 to 3 005.06 euros; if it is lost or stolen through that, up to 6 010.12. For a shotgun the scale ends at 1 502.53.
    [RD:1993:137 art. 156] «de las armas que posean los particulares, en los domicilios o lugares de uso, o en circulación, si es de armas de defensa personal, de armas de vigilancia y guardería o de armas largas rayadas, con multa de 300,51 a 3.005,06 euros» -/
def decreeCarelessKeeping : Nat × Nat := (30051, 300506)

/-- The act of 2015 puts the omission of the measures of safety among the serious infringements, which start at 601 euros.
    (The Constitutional Court annulled words only in paragraph 23, on images of officers.) [LO:2015:4 art. 36] «la omisión, insuficiencia, o falta de eficacia de las medidas de seguridad o precauciones que resulten obligatorias» [LO:2015:4 art. 39] «las graves, con multa de 601 a 30.000 euros» -/
def actSerious : Nat × Nat := (60100, 3000000)

/-- FINDING: act and decree fine the same neglect, both as a serious infringement, on different scales: the decree begins at half the lowest fine of the act and stops at a tenth of the highest. The article was amended in December 2026 and this scale left as it was. -/
theorem decree_scale_outdated : decreeCarelessKeeping.1 < actSerious.1 ∧ decreeCarelessKeeping.2 < actSerious.2 := by decide

end SpanishLaw.Public.Weapons
