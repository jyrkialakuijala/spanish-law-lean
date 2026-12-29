import SpanishLaw.Core.Months
import SpanishLaw.Core.Days

/-!
# Civil law of the regions: who is under which

Spain has several civil laws. Which of them binds a Spaniard depends on the *vecindad civil*: how it is got at birth, by residence, by choice and with a new nationality, and how conflicts between the civil laws are solved.

COVERS CC 13-16
COVERS BOE-A-1958-18486 225
LEFT OUT BOE-A-1958-18486 225: choice of a new Spaniard under the older wording of the code
LEFT OUT CC 13: which rules hold everywhere
LEFT OUT CC 14, 15: help of a representative; support of disabled persons; nationality by decree and its recovery; local customs
LEFT OUT CC 16: share of the widowed in Aragon against the forced share
-/

namespace SpanishLaw.Public.RegionalCivilStatus

open SpanishLaw.Core

/-- Civil law of a territory. -/
inductive Territory where
  /-- Civil Code. -/
  | common
  /-- Territory with a law of its own, by a number. -/
  | special (n : Nat)
  deriving DecidableEq, Repr

/-- Status at birth, and in the same way at adoption before emancipation. A child with one parent: write that parent twice.
    [CC art. 14] «Por la adopción, el adoptado no emancipado adquiere la vecindad civil de los adoptantes.» «los nacidos de padres que tengan tal vecindad» «el hijo tendrá la que corresponda a aquél de los dos respecto del cual la filiación haya sido
    determinada antes; en su defecto, tendrá la del lugar del nacimiento y, en último término, la vecindad de derecho común» «podrán atribuir al hijo la vecindad
    civil de cualquiera de ellos en tanto no transcurran los seis meses siguientes al nacimiento o a la adopción» -/
structure Birth where
  parentA : Territory
  parentB : Territory
  /-- Status of the parent whose descent was established first, if one was. -/
  establishedFirst : Option Territory
  /-- None if born abroad. -/
  bornIn : Option Territory
  /-- Status of one of the parents given by them within six months. -/
  givenByParents : Option Territory
  deriving DecidableEq, Repr

def Birth.status (b : Birth) : Territory :=
  if b.parentA = b.parentB then b.parentA
  else match b.givenByParents.filter fun t => t = b.parentA || t = b.parentB with
    | some t => t
    | none => (b.establishedFirst.orElse fun _ => b.bornIn).getD .common

/-- What happens to the parents later does not touch the status of the child.
    [CC art. 14] «La privación o suspensión en el ejercicio de la patria potestad, o el cambio de vecindad de los padres, no afectarán a la vecindad civil de los hijos.» -/
def childAfterParentsChange (own _newOfParents : Territory) : Territory := own

/-- The place of birth does not count when both parents have the same status. -/
theorem same_parents (t : Territory) (e p g : Option Territory) : (Birth.mk t t e p g).status = t := by simp [Birth.status]

theorem mixed_parents :
    (Birth.mk .common (.special 1) none (some (.special 2)) none).status = .special 2 ∧
    (Birth.mk .common (.special 1) none none none).status = .common ∧
    (Birth.mk .common (.special 1) none (some (.special 2)) (some (.special 1))).status = .special 1 := by decide

/-- Last day on which the child itself can choose, if nothing emancipates it before it comes of age: from fourteen until a year after its emancipation.
    [CC art. 14] «desde que cumpla catorce años y hasta que transcurra un año después de su emancipación podrá optar bien por la vecindad civil del lugar de su
    nacimiento, bien por la última vecindad de cualquiera de sus padres» -/
def childMayChoose (born emancipated day : Date) : Bool := decide (born.addYears 14 ≤ day) && decide (day ≤ emancipated.addYears 1)

/-- What the child can choose, and with whose help. [CC art. 14] «Si no estuviera emancipado, habrá de ser asistido en la opción por el representante legal.» -/
def openToChild (birthplace : Option Territory) (lastOfParents : List Territory) (chosen : Territory) : Bool := decide (some chosen = birthplace) || lastOfParents.contains chosen
def childNeedsHelp (emancipated day : Date) : Bool := decide (day < emancipated)

theorem choice_example : childMayChoose ⟨2008, 5, 4⟩ ⟨2026, 5, 4⟩ ⟨2027, 5, 4⟩ = true ∧ childMayChoose ⟨2008, 5, 4⟩ ⟨2026, 5, 4⟩ ⟨2027, 5, 5⟩ = false := by decide

/-- Change by residence without a break: after two years for whoever declares that he wants it, after ten by itself unless he has declared against it before the ten years were over. For the ten years `since` is the day given by `tenYearsCountFrom`.
    [CC art. 14] «Por residencia continuada durante dos años, siempre que el interesado manifieste ser esa su voluntad.» «Por residencia continuada de diez años,
    sin declaración en contrario durante este plazo.» «Ambas declaraciones se harán constar en el Registro Civil y no necesitan ser reiteradas.» [BOE-A-1958-18486 art. 225] «a no ser que antes de terminar este plazo el interesado formule la declaración en contrario» -/
inductive Declared where
  | wantsIt (on : Date)
  | against (on : Date)
  | nothing
  deriving DecidableEq, Repr

def acquired (since day : Date) (d : Declared) : Bool := match d with
  | .wantsIt on => (decide (since.addYears 2 ≤ day) && decide (on ≤ day)) || decide (since.addYears 10 ≤ day)
  | .nothing => decide (since.addYears 10 ≤ day)
  | .against on => decide (since.addYears 10 ≤ day) && decide (since.addYears 10 ≤ on)

/-- Start of the ten years: not before the person governs himself. Reading: for a child, not before it is emancipated or comes of age. For the two years nothing is said.
    [BOE-A-1958-18486 art. 225] «En el plazo de los diez años no se computa el tiempo en que el interesado no pueda legalmente regir su persona.» -/
def tenYearsCountFrom (residentSince governsHimselfSince : Date) : Date := Date.max residentSince governsHimselfSince

/-- Brought to Catalonia at eight, silent ever since: at eighteen nothing has changed, at twenty-eight it has. -/
theorem childhood_does_not_count :
    acquired (tenYearsCountFrom ⟨2006, 9, 1⟩ ⟨2016, 5, 4⟩) ⟨2016, 9, 1⟩ .nothing = false ∧ acquired (tenYearsCountFrom ⟨2006, 9, 1⟩ ⟨2016, 5, 4⟩) ⟨2026, 5, 4⟩ .nothing = true := by decide

/-- Whoever moves and says nothing changes the law of his inheritance after ten years without knowing it. -/
theorem ten_silent_years :
    acquired ⟨2016, 9, 1⟩ ⟨2026, 8, 31⟩ .nothing = false ∧ acquired ⟨2016, 9, 1⟩ ⟨2026, 9, 1⟩ .nothing = true ∧ acquired ⟨2016, 9, 1⟩ ⟨2026, 9, 1⟩ (.against ⟨2020, 1, 7⟩) = false := by decide

/-- A declaration made in time to stay as one was need not be repeated: that residence never changes the status. One made after the ten years comes too late. -/
theorem declared_once (s on d : Date) (h : on < s.addYears 10) : acquired s d (.against on) = false := by
  have k : ¬ s.addYears 10 ≤ on := fun l => Int.not_le.mpr h l
  simp [acquired, k]

theorem declared_too_late : acquired ⟨2016, 9, 1⟩ ⟨2026, 10, 1⟩ (.against ⟨2026, 9, 15⟩) = true ∧ acquired ⟨2024, 9, 1⟩ ⟨2026, 8, 31⟩ (.wantsIt ⟨2026, 1, 1⟩) = false ∧
    acquired ⟨2024, 9, 1⟩ ⟨2026, 9, 1⟩ (.wantsIt ⟨2026, 9, 1⟩) = true := by decide

/-- Marriage changes nothing by itself; a spouse who is not separated can at any time choose the status of the other.
    [CC art. 14] «El matrimonio no altera la vecindad civil. No obstante, cualquiera de los cónyuges no separados, ya sea legalmente o de hecho, podrá, en todo
    momento, optar por la vecindad civil del otro.» -/
def afterMarriage (own ofSpouse : Territory) (choosesSpouses separated : Bool) : Territory := if choosesSpouses && !separated then ofSpouse else own

/-- In doubt, the place of birth. [CC art. 14] «En caso de duda prevalecerá la vecindad civil que corresponda al lugar de nacimiento.» -/
def inDoubt (ofBirthplace : Territory) : Territory := ofBirthplace

/-- What a new Spaniard can choose from; he must choose. [CC art. 15] «deberá optar, al inscribir la adquisición de la nacionalidad, por cualquiera de las
    vecindades siguientes» «La correspondiente al lugar de residencia.» «La del lugar del nacimiento.» «La última vecindad de cualquiera de sus progenitores o
    adoptantes.» «La del cónyuge.» -/
def openToNewSpaniard (residence : Territory) (birthplace spouse : Option Territory) (parents : List Territory) (chosen : Territory) : Bool :=
  decide (chosen = residence) || decide (some chosen = birthplace) || decide (some chosen = spouse) || parents.contains chosen

/-- Conflicts between the civil laws use the rules for foreign laws, with the status in place of nationality and without characterisation, return or public
    policy. [CC art. 16] «Será ley personal la determinada por la vecindad civil.» «No será aplicable lo dispuesto en los apartados 1, 2 y 3 del artículo 12 sobre
    calificación, remisión y orden público.» [CC art. 13] «regirá el Código Civil como derecho supletorio» -/
inductive Limit where
  | characterisation
  | returnOfReference
  | publicPolicy
  | evasion
  deriving DecidableEq, Repr

def Limit.holdsWithinSpain : Limit → Bool
  | .evasion => true
  | _ => false

/-- No regional law can be set aside as against public policy, but one can still be escaped by evasion. -/
theorem region_and_public_policy : Limit.publicPolicy.holdsWithinSpain = false ∧ Limit.evasion.holdsWithinSpain = true := by decide

/-- Property of spouses, both Spanish, when the steps of art. 9 give no law: Civil Code, with separation of goods if both personal laws would have led to a
    system of separation. [CC art. 16] «se regularán por la ley española que resulte aplicable según los criterios del artículo 9 y, en su defecto, por el Código
    Civil» «se aplicará el régimen de separación de bienes del Código Civil si conforme a una y otra ley personal de los contrayentes hubiera de regir un sistema
    de separación» -/
inductive Regime where
  | byLaw (t : Territory)
  | codeCommunity
  | codeSeparation
  deriving DecidableEq, Repr

def spousesRegime (byArt9 : Option Territory) (bothLawsSeparate : Bool) : Regime := match byArt9 with
  | some t => .byLaw t
  | none => if bothLawsSeparate then .codeSeparation else .codeCommunity

theorem two_separating_laws : spousesRegime none true = .codeSeparation ∧ spousesRegime none false = .codeCommunity := by decide

/-- Usufruct of the widowed under the law of Aragon: for spouses under its matrimonial regime, wherever they have moved, and also when the one who died was of Aragon at his death.
    [CC art. 16] «corresponde a los cónyuges sometidos al régimen económico matrimonial de dicha Compilación, aunque después cambie su vecindad civil» «El usufructo viudal corresponde también al cónyuge supérstite cuando el premuerto tuviese vecindad civil aragonesa en el momento de su muerte.» -/
def aragoneseUsufruct (regimeOfAragon deceasedOfAragonAtDeath : Bool) : Bool := regimeOfAragon || deceasedOfAragonAtDeath

/-- Before the death, the expected right cannot be held against a buyer for value in good faith, if the goods lie where no such right is known, the contract was made outside that territory and the seller's regime was not stated.
    [CC art. 16] «El derecho expectante de viudedad no podrá oponerse al adquirente a título oneroso y de buena fe de los bienes que no radiquen en territorio donde se reconozca tal derecho, si el contrato se hubiera celebrado fuera de dicho territorio, sin haber hecho constar el régimen económico matrimonial del transmitente.» -/
def buyerSafeFromExpectedRight (forValue goodFaith goodsOutside contractOutside regimeStated : Bool) : Bool := forValue && goodFaith && goodsOutside && contractOutside && !regimeStated

theorem stated_regime_binds_buyer : buyerSafeFromExpectedRight true true true true true = false ∧ buyerSafeFromExpectedRight true true true true false = true := by decide

end SpanishLaw.Public.RegionalCivilStatus
