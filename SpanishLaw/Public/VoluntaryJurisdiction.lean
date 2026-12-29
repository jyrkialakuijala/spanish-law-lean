import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Voluntary jurisdiction: general rules

Court proceedings without a dispute (*jurisdicción voluntaria*): who decides, whether a lawyer is needed, what an opposition does, appeals, and what the decision binds.

COVERS L:2015:15 1-9, 11-22
LEFT OUT L:2015:15 3: proceedings begun by the court or the prosecutor
LEFT OUT L:2015:15 5, 7-bis, 14, 15, 16: evidence; adjustments for disabled persons; form of the request; joinder; defects
LEFT OUT L:2015:15 9, 11: international competence; entry of foreign decisions in registers
LEFT OUT L:2015:15 13: relation to the special rules
LEFT OUT L:2015:15 18: hearing of minors
LEFT OUT L:2015:15 22: registers
-/

namespace SpanishLaw.Public.VoluntaryJurisdiction

open SpanishLaw.Core

/-- Whether the matter belongs here at all. [L:2015:15 art. 1] «sin que exista controversia que deba sustanciarse en un proceso contencioso» [L:2015:15 art. 6] «No se podrá iniciar o continuar con la tramitación de un expediente de jurisdicción voluntaria que verse sobre un objeto que esté siendo sustanciado en un proceso jurisdiccional.» «proseguirá la tramitación del que primero se hubiera iniciado» -/
def admissible (courtActNeeded disputeForContentiousCase sameObjectInLawsuit : Bool) : Bool := courtActNeeded && !disputeForContentiousCase && !sameObjectInLawsuit

/-- Who decides when no rule names him. [L:2015:15 art. 2] «Cuando no venga atribuida la competencia expresamente a ninguno de ellos, el Juez decidirá los expedientes que afecten al interés público, al estado civil de las personas, los que precisen la tutela de normas sustantivas o puedan deparar actos de disposición, reconocimiento, creación o extinción de derechos subjetivos, así como cuando afecten a los derechos de
    menores o personas con discapacidad con medidas de apoyo para el ejercicio de su capacidad jurídica. El resto de expedientes serán resueltos por el Secretario judicial.» -/
inductive Decider where
  | judge
  | clerk
  deriving DecidableEq, Repr

structure Matter where
  /-- Named by a special rule. -/
  assigned : Option Decider
  publicInterestOrCivilStatus : Bool
  substantiveProtectionOrRights : Bool
  minorOrSupportedPerson : Bool
  deriving DecidableEq, Repr

def Matter.decider (m : Matter) : Decider := m.assigned.getD (if m.publicInterestOrCivilStatus || m.substantiveProtectionOrRights || m.minorOrSupportedPerson then .judge else .clerk)

theorem minors_go_to_the_judge (a b : Bool) : (Matter.mk none a b true).decider = .judge := by cases a <;> cases b <;> rfl

/-- The parties cannot choose the place. [L:2015:15 art. 2] «sin que quepa modificarla por sumisión expresa o tácita» -/
def agreementOnPlaceCounts : Bool := false

/-- The prosecutor takes part. [L:2015:15 art. 4] «cuando afecten al estado civil o condición de la persona o esté comprometido el interés de un menor o una persona con discapacidad con medidas de apoyo para el ejercicio de su capacidad jurídica, y en aquellos otros casos en que la ley expresamente así lo declare» -/
def prosecutorTakesPart (civilStatus : Bool) (m : Matter) (actSaysSo : Bool) : Bool := civilStatus || m.minorOrSupportedPerson || actSaysSo

/-- Lawyer and *procurador*: where the act says so, always for an appeal and as soon as somebody opposes.
    [L:2015:15 art. 3] «en aquellos expedientes en que así lo prevea la presente Ley» «En todo caso, será necesaria la actuación de Abogado y Procurador para la presentación de los recursos de revisión y apelación que en su caso se interpongan contra la resolución definitiva que se dicte en el expediente, así como a partir del momento en que se formulase oposición.» -/
def lawyerNeeded (actRequires appeal opposed : Bool) : Bool := actRequires || appeal || opposed

theorem opposition_brings_lawyers : lawyerNeeded false false true = true ∧ lawyerNeeded false false false = false := by decide

/-- An opposition, to be made within five days of the summons, does not turn it into a lawsuit unless an act says so.
    [L:2015:15 art. 17] «deberá hacerlo en los 5 días siguientes a su citación, y no se hará contencioso el expediente, ni impedirá que continúe su tramitación hasta que sea resuelto, salvo que la ley expresamente lo prevea» «con al menos quince días de antelación a su celebración» «siempre que concurra alguna de las circunstancias siguientes» -/
def becomesContentious (opposed actSaysSo : Bool) : Bool := opposed && actSaysSo
def oppositionUntil (p : Place) (summoned : Date) : Date := courtDaysExpiry p false summoned 5

theorem opposition_example : oppositionUntil .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 9⟩ ∧ becomesContentious true false = false := by decide

/-- Who stays away. [L:2015:15 art. 18] «Si el solicitante no asistiere a la comparecencia, el Juez o el Secretario judicial, dependiendo de a quién corresponda la resolución del expediente, acordará el archivo del expediente, teniéndole por desistido del mismo. Si no asistiese alguno de los demás citados, se celebrará el acto y continuará el expediente» -/
def goesOn (applicantPresent : Bool) : Bool := applicantPresent

/-- Remedy against the final decision; an appeal does not suspend. [L:2015:15 art. 20] «Las resoluciones definitivas dictadas por el Juez en los expedientes de jurisdicción voluntaria podrán ser recurridas en apelación por cualquier interesado que se considere perjudicado por ella» «Si la decisión proviene del Secretario judicial, deberá interponerse recurso de revisión ante el Juez competente» «El recurso de apelación no tendrá
    efectos suspensivos, salvo que la ley expresamente disponga lo contrario.» -/
inductive Remedy where
  | appeal
  | reviewByJudge
  deriving DecidableEq, Repr

def Decider.remedy : Decider → Remedy
  | .judge => .appeal
  | .clerk => .reviewByJudge

/-- What a final decision bars.
    [L:2015:15 art. 19] «Resuelto un expediente de jurisdicción voluntaria y una vez firme la resolución, no podrá iniciarse otro sobre idéntico objeto, salvo que cambien las circunstancias que dieron lugar a aquél. Lo allí decidido vinculará a cualquier otra actuación o expediente posterior que resulten conexos a aquél.» «La resolución de un expediente de jurisdicción voluntaria no impedirá la incoación de un proceso
    jurisdiccional posterior con el mismo objeto que aquél, debiendo pronunciarse la resolución que se dicte sobre la confirmación, modificación o revocación» -/
inductive Later where
  /-- Another proceeding of the same kind on the same object. -/
  | sameProceeding (circumstancesChanged : Bool)
  | lawsuit
  deriving DecidableEq, Repr

def Later.open : Later → Bool
  | .sameProceeding c => c
  | .lawsuit => true

/-- No *res judicata*: a lawsuit on the same object stays open. -/
theorem lawsuit_stays_open : Later.lawsuit.open = true ∧ (Later.sameProceeding false).open = false := by decide

/-- Taken as abandoned after six months without activity of those interested. [L:2015:15 art. 21] «si, pese al impulso de oficio de las actuaciones, no se produce actividad promovida por los interesados en el plazo de seis meses desde la última notificación practicada»
    Reading: the six months are a time of court, counted as the civil procedure act counts months, so a last day that is no court day moves (art. 8). -/
def abandoned (p : Place) (lastNotice today : Date) (activity : Bool) : Bool := !activity && decide (courtExpiry p false lastNotice (.months 6) < today)

/-- Six months from 14 February end in August, when the courts rest: the case still lives at the end of that month. -/
theorem summer_does_not_kill : abandoned .plain ⟨2026, 2, 14⟩ ⟨2026, 8, 31⟩ false = false ∧ abandoned .plain ⟨2026, 2, 14⟩ ⟨2026, 9, 2⟩ false = true := by decide

/-- Expenses: the applicant, unless an act says otherwise; witnesses and experts, whoever proposes them. There is no winner who recovers them. [L:2015:15 art. 7] «serán a cargo del solicitante, salvo que la ley disponga otra cosa» «serán a cargo de quien los proponga» -/
inductive Payer where
  | applicant
  | proposer
  | asTheActSays
  deriving DecidableEq, Repr

def expenses (ofWitnessOrExpert actSaysOtherwise : Bool) : Payer := if ofWitnessOrExpert then .proposer else if actSaysOtherwise then .asTheActSays else .applicant

/-- Foreign acts of this kind that are final: grounds to refuse them, and no others.
    [L:2015:15 art. 12] «Los actos de jurisdicción voluntaria acordados por las autoridades extranjeras que sean firmes surtirán efectos en España» «manifiestamente incompetente» «vínculos fundados con el Estado extranjero» «con manifiesta infracción de los derechos de defensa de cualquiera de los implicados» «Se considerará, en todo caso, que las autoridades extranjeras son manifiestamente incompetentes cuando el supuesto afecte a una materia cuya competencia exclusiva corresponda a los órganos judiciales o autoridades españolas.» «efectos manifiestamente contrarios al orden público español» «la violación de un derecho fundamental o
    libertad pública» -/
structure ForeignAct where
  final : Bool
  exclusiveSpanishCompetence : Bool
  manifestlyIncompetent : Finding
  defenceInfringed : Finding
  againstPublicOrder : Finding
  againstFundamentalRight : Finding
  deriving DecidableEq, Repr

def ForeignAct.recognised (a : ForeignAct) : Option Bool :=
  let grounds := [a.manifestlyIncompetent, a.defenceInfringed, a.againstPublicOrder, a.againstFundamentalRight]
  if !a.final || a.exclusiveSpanishCompetence || grounds.contains .established then some false
  else if grounds.contains .unassessed then none else some true

theorem one_ground_is_enough (a : ForeignAct) (h : a.againstPublicOrder = .established) : a.recognised = some false := by
  simp [ForeignAct.recognised, h]

/-- Everything not regulated here follows the civil procedure act. [L:2015:15 art. 8] «serán de aplicación supletoria a los expedientes de jurisdicción voluntaria en todo lo no regulado por la presente Ley» -/
def ruleFrom {α : Type} (special general : Option α) : Option α := special.orElse fun _ => general

end SpanishLaw.Public.VoluntaryJurisdiction
