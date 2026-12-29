import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Liability without contract

Damage by fault, liability for children, wards, employees and pupils, for animals, buildings and things thrown from a house, and the year in which the claim must be
raised. Accidents of motor vehicles are in `Civil/MotorLiability.lean`.

COVERS CC 1902-1910
LEFT OUT CC 1968: action for possession, which has the same year; and defamation, which follows the Penal Code
LEFT OUT CC 1909: the time in which the claim against architect and builder must be raised, which the article leaves to other rules
LEFT OUT CC 1106: rules on damage in contracts

Damage by crimes follows the Penal Code (CC 1092), by defective products the consumer act, by public bodies the act on the public sector. The chapter has no
general rule on a victim who contributed to the damage; it is not filled here.
-/

namespace SpanishLaw.Civil.Tort

open SpanishLaw.Core

/-! ## Own fault -/

/-- [CC art. 1902] «El que por acción u omisión causa daño a otro, interviniendo culpa o negligencia, está obligado a reparar el daño causado.»
    Fault is an assessment. -/
def liableForOwnAct (causedDamage : Bool) (fault : Finding) : Option Bool :=
  if causedDamage then fault.decide true false else some false

/-- What is to be made good: loss and gain that was missed.
    [CC art. 1106] «La indemnización de daños y perjuicios comprende, no sólo el valor de la pérdida que haya sufrido, sino también el de la
    ganancia que haya dejado de obtener el acreedor, salvas las disposiciones contenidas en los artículos siguientes.» The rule stands in the
    chapter on obligations of all sources. -/
def damages (loss missedGain : NatCents) : NatCents := loss + missedGain

/-! ## For others -/

/-- Who answers for whom. The flags are the conditions of the article. -/
inductive Tie where
  /-- Parent and child. -/
  | parent (inTheirCustody : Bool)
  | guardian (minorUnderAuthority livesWithHim : Bool)
  | curator (fullRepresentation livesTogether : Bool)
  /-- Owner or director of a business and one who depends on him. -/
  | employer (inServiceOrOnOccasion : Bool)
  /-- School below higher education and pupil. -/
  | school (pupilIsMinor underSupervision schoolActivity : Bool)
  | other
  deriving DecidableEq, Repr

/-- Whether the tie is one for which the person answers.
    [CC art. 1903] «La obligación que impone el artículo anterior es exigible no sólo por los actos u omisiones propios, sino por los de aquellas
    personas de quienes se debe responder. Los padres son responsables de los daños causados por los hijos que se encuentren bajo su guarda. Los
    tutores lo son de los perjuicios causados por los menores que están bajo su autoridad y habitan en su compañía. Los curadores con facultades
    de representación plena lo son de los perjuicios causados por la persona a quien presten apoyo, siempre que convivan con ella. Lo son
    igualmente los dueños o directores de un establecimiento o empresa respecto de los perjuicios causados por sus dependientes en el servicio de
    los ramos en que los tuvieran empleados, o con ocasión de sus funciones. Las personas o entidades que sean titulares de un Centro docente de
    enseñanza no superior responderán por los daños y perjuicios que causen sus alumnos menores de edad durante los períodos de tiempo en que los
    mismos se hallen bajo el control o vigilancia del profesorado del Centro, desarrollando actividades escolares o extraescolares y
    complementarias.» -/
def Tie.answers : Tie → Bool
  | .parent c => c
  | .guardian a l => a && l
  | .curator f l => f && l
  | .employer s => s
  | .school m v a => m && v && a
  | .other => false

/-- Whether he pays. The proof of diligence lies on him, so doubt on it goes against him.
    [CC art. 1903] «La responsabilidad de que trata este artículo cesará cuando las personas en él mencionadas prueben que emplearon toda la
    diligencia de un buen padre de familia para prevenir el daño.» -/
def Tie.liable (t : Tie) (causedDamage : Bool) (diligence : Finding) : Bool :=
  t.answers && causedDamage && !diligence.isEstablished

/-- The same doubt frees the one who acted, whose fault must be shown, and binds the one who answers for him. -/
theorem doubt_cuts_both_ways :
    liableForOwnAct true .unassessed = none ∧ (Tie.parent true).liable true .unassessed = true := ⟨rfl, rfl⟩

/-- FINDING: living together decides for guardians and curators and not for parents. The guardian of a child who lives in another house is free
    by the text; the parent who has the custody answers although the child lives elsewhere. -/
theorem guardian_freed_by_distance (d : Finding) :
    (Tie.guardian true false).liable true d = false ∧ (Tie.parent true).liable true .denied = true := ⟨rfl, rfl⟩

/-- What the one who paid can claim back. `fault`: of the one who did it.
    [CC art. 1904] «El que paga el daño causado por sus dependientes puede repetir de éstos lo que hubiese satisfecho. Cuando se trate de Centros
    docentes de enseñanza no superior, sus titulares podrán exigir de los profesores las cantidades satisfechas, si hubiesen incurrido en dolo o
    culpa grave en el ejercicio de sus funciones que fuesen causa del daño.» -/
def recourse (isSchoolAgainstTeacher : Bool) (paid : NatCents) (fault : Fault) : NatCents :=
  if isSchoolAgainstTeacher then (if fault.atLeastGross then paid else 0) else paid

/-- A teacher in slight fault is spared; another employee in the same fault bears all by this article. -/
theorem teachers_are_spared (p : NatCents) : recourse true p .slight = 0 ∧ recourse false p .slight = p := ⟨rfl, rfl⟩

/-! ## Without proof of fault -/

/-- What broke the link between the source of danger and the liability. -/
inductive Cause where
  | ordinary | forceMajeure | faultOfVictim
  deriving DecidableEq, Repr

/-- Animals. [CC art. 1905] «El poseedor de un animal, o el que se sirve de él, es responsable de los perjuicios que causare, aunque se le escape
    o extravíe. Sólo cesará esta responsabilidad en el caso de que el daño proviniera de fuerza mayor o de culpa del que lo hubiese sufrido.» -/
def animalLiability (possessesOrUses : Bool) (c : Cause) (_escaped _wasCareful : Bool) : Bool := possessesOrUses && c == .ordinary

/-- Care does not free the one who has the animal, nor its escape. -/
theorem care_does_not_free : animalLiability true .ordinary true true = true := rfl

/-- Game of a hunting estate. [CC art. 1906] «El propietario de una heredad de caza responderá del daño causado por ésta en las fincas vecinas,
    cuando no haya hecho lo necesario para impedir su multiplicación o cuando haya dificultado la acción de los dueños de dichas fincas para
    perseguirla.» Hunting acts of the regions are not read here. -/
def gameLiability (letItMultiply hinderedNeighbours : Bool) : Bool := letItMultiply || hinderedNeighbours

/-- Sources of danger on land and in buildings. -/
inductive Hazard where
  | ruin (forLackOfRepair : Bool)
  | machineExplosion (tendedWithCare : Bool)
  | explosives (safePlace : Bool)
  | smoke (excessive harmful : Bool)
  /-- A tree on a place where people pass. -/
  | fallenTree (forceMajeure : Bool)
  | sewerOrInfectiousStore (properPrecautions : Bool)
  deriving DecidableEq, Repr

/-- Liability of the owner.
    [CC art. 1907] «El propietario de un edificio es responsable de los daños que resulten de la ruina de todo o parte de él, si ésta
    sobreviniere por falta de las reparaciones necesarias.»
    [CC art. 1908] «Igualmente responderán los propietarios de los daños causados: 1.º Por la explosión de máquinas que no hubiesen sido cuidadas
    con la debida diligencia, y la inflamación de sustancias explosivas que no estuviesen colocadas en lugar seguro y adecuado. 2.º Por los humos
    excesivos, que sean nocivos a las personas o a las propiedades. 3.º Por la caída de árboles colocados en sitios de tránsito, cuando no sea
    ocasionada por fuerza mayor. 4.º Por las emanaciones de cloacas o depósitos de materias infectantes, construidos sin las precauciones
    adecuadas al lugar en que estuviesen.» -/
def Hazard.ownerLiable : Hazard → Bool
  | .ruin r => r
  | .machineExplosion c => !c
  | .explosives s => !s
  | .smoke e h => e && h
  | .fallenTree f => !f
  | .sewerOrInfectiousStore p => !p

inductive Debtor where
  | owner | architect | builder | nobodyByTheseArticles
  deriving DecidableEq, Repr

/-- Against whom the injured third person turns. `faultInDesign`: the defect is one of the architect's and not of the builder's work, an
    assessment put in.
    [CC art. 1909] «Si el daño de que tratan los dos artículos anteriores resultare por defecto de construcción, el tercero que lo sufra sólo
    podrá repetir contra el arquitecto, o, en su caso, contra el constructor, dentro del tiempo legal.» -/
def Hazard.debtor (h : Hazard) (constructionDefect faultInDesign : Bool) : Debtor :=
  if constructionDefect then (if faultInDesign then .architect else .builder)
  else if h.ownerLiable then .owner else .nobodyByTheseArticles

/-- FINDING: where the damage of arts. 1907 and 1908 comes from a defect of construction the owner is out; the victim must find architect or
    builder, and has nobody by these two articles if they are gone. Whether an owner who knew of the defect still answers for his own fault under
    art. 1902 is not said. [CC art. 1909] «sólo podrá repetir contra el arquitecto» -/
theorem owner_freed_by_defect (h : Hazard) (d : Bool) : h.debtor true d ≠ .owner := by cases d <;> simp [Hazard.debtor]

/-- Things thrown or fallen from a house: the head of the family who lives there, not the owner as such, and without a word on fault.
    [CC art. 1910] «El cabeza de familia que habita una casa o parte de ella, es responsable de los daños causados por las cosas que se arrojaren
    o cayeren de la misma.» -/
def thrownThings (headOfFamily livesThere : Bool) : Bool := headOfFamily && livesThere

/-! ## The year for the claim -/

/-- Last day for the claim, from the day on which the injured person knew, with the acts that interrupted the time, in their order. An act after
    the last day is too late and changes nothing.
    [CC art. 1968] «Prescriben por el transcurso de un año:» «La acción para exigir la responsabilidad civil por injuria o calumnia y por las
    obligaciones derivadas de la culpa o negligencia de que se trata en el artículo 1.902, desde que lo supo el agraviado.»
    [CC art. 1973] «La prescripción de las acciones se interrumpe por su ejercicio ante los Tribunales, por reclamación extrajudicial del
    acreedor y por cualquier acto de reconocimiento de la deuda por el deudor.»
    Readings adopted: the year holds for all liability under arts. 1902-1910, though the article names only art. 1902; after an interruption the
    whole year runs anew, which the article does not say. The duration of a lawsuit is not modelled. -/
def claimUntil (known : Date) : List Date → Date
  | [] => civilExpiry known (.years 1)
  | i :: rest => if i ≤ civilExpiry known (.years 1) then claimUntil (Date.max known i) rest else civilExpiry known (.years 1)

/-- Known on 10 March 2025; a letter on 9 March 2026 saves the claim for a year, one on 11 March 2026 does not. -/
theorem claim_example :
    claimUntil ⟨2025, 3, 10⟩ [] = ⟨2026, 3, 10⟩ ∧ claimUntil ⟨2025, 3, 10⟩ [⟨2026, 3, 9⟩] = ⟨2027, 3, 9⟩ ∧ claimUntil ⟨2025, 3, 10⟩ [⟨2026, 3, 11⟩] = ⟨2026, 3, 10⟩ := by decide

/-- FINDING: the year has no outer limit. It starts with the knowledge of the injured person, and whatever number of years has passed since the
    act, a claim raised on the day of the knowledge is in time; art. 1968 sets no longest time from the act. -/
theorem no_longest_time (known : Date) (h : Real known) : known ≤ claimUntil known [] := by
  have := addMonths_ge known h (12 * 1)
  show known.toEpochDays ≤ (known.addMonths (12 * 1)).toEpochDays
  omega

end SpanishLaw.Civil.Tort
