import SpanishLaw.Family.ForcedHeirship
import SpanishLaw.Family.Wills

/-!
# Who cannot inherit: incapacity, forbidden beneficiaries, unworthiness, disinheritance

Dispositions in favour of guardians, carers, notaries, witnesses and priests; the grounds of unworthiness, their pardon and the time for
the action; disinheritance, its closed list of causes and what a failed one leaves standing.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 744-762, 848-857
LEFT OUT CC 746: legal persons can acquire by will, under their own rules
LEFT OUT CC 747, 749: distribution of goods left for the soul or for the poor in general
LEFT OUT CC 759: death before the condition is met, in `Family/WillProvisions`
LEFT OUT CC 760: return of the goods with all fruits by one who took possession without capacity
-/

namespace SpanishLaw.Family.Incapacity

open SpanishLaw.Core
open SpanishLaw.Family.Wills (Tie Form)
open SpanishLaw.Family.ForcedHeirship (Effect)

/-! ## Capacity to succeed -/

/-- [CC art. 744] «Podrán suceder por testamento o abintestato los que no estén incapacitados por la ley.»
    [CC art. 745] «Son incapaces de suceder: 1.º Las criaturas abortivas, entendiéndose tales las que no reúnan las circunstancias expresadas en
    el artículo 30. 2.º Las asociaciones o corporaciones no permitidas por la ley.»
    [CC art. 30] «La personalidad se adquiere en el momento del nacimiento con vida, una vez producido el entero desprendimiento del seno
    materno.» -/
inductive Successor where
  | born
  | conceived (laterBornAlive : Bool)
  | legalPerson (permittedByLaw : Bool)
  deriving DecidableEq, Repr

def Successor.capable : Successor → Bool
  | .born => true
  | .conceived alive => alive
  | .legalPerson permitted => permitted

/-- [CC art. 748] «La institución hecha a favor de un establecimiento público bajo condición o imponiéndole un gravamen sólo será válida si el Gobierno
    la aprueba.» -/
def publicEstablishmentValid (conditionOrCharge approvedByGovernment : Bool) : Bool := !conditionOrCharge || approvedByGovernment

/-- [CC art. 750] «Toda disposición en favor de persona incierta será nula, a menos que por algún evento pueda resultar cierta.»
    [CC art. 751] «La disposición hecha genéricamente en favor de los parientes del testador se entiende hecha en favor de los más próximos en grado.»
    So the relatives named as a class are no uncertain persons. -/
def uncertainPersonValid (canBecomeCertain : Bool) : Bool := canBecomeCertain

/-! ## Forbidden beneficiaries -/

/-- What the beneficiary was to the testator or to the will. -/
inductive Role where
  /-- The priest who heard the testator's confession in the last illness, a relative of his to the fourth degree, his church or community. -/
  | confessor (madeInLastIllness : Bool)
  /-- Guardian, or *curador* with powers of representation. -/
  | guardian (madeAfterEnd : Bool)
  /-- Owner, administrator or employee of the establishment in which the testator lived for health or care when making the disposition, and
      who cared for the testator. -/
  | staffOfEstablishment
  /-- That establishment itself. -/
  | establishment
  /-- Any other natural person who gave care, assistance or the like. -/
  | carer
  /-- The notary who authorised the will, or somebody tied to the notary. -/
  | notary (tie : Tie) (isTheNotary : Bool)
  /-- A witness of the open will, or witness or official of a special will, or somebody tied to them. -/
  | witness (tie : Tie) (isTheWitness : Bool)
  | nobodyBarred
  deriving DecidableEq, Repr

/-- The circle of art. 754: spouse, blood and affinity, all to the fourth degree. -/
def withinFourth : Tie → Bool
  | .none => false
  | .spouse => true
  | .blood d | .marriage d => decide (d ≤ 4)

/-- A disposition in a will.
    `intestateRelative`: the beneficiary is a relative with a right to succeed without a will.
    `smallLegacy`: a legacy of a movable or a sum of little importance (art. 682). -/
structure Disposition where
  role : Role
  form : Form
  intestateRelative : Bool
  smallLegacy : Bool
  deriving DecidableEq, Repr

/-- [CC art. 752] «No producirán efecto las disposiciones testamentarias que haga el testador durante su última enfermedad en favor del sacerdote que
    en ella le hubiese confesado, de los parientes del mismo dentro del cuarto grado, o de su iglesia, cabildo, comunidad o instituto.»
    [CC art. 753] «Tampoco surtirá efecto la disposición testamentaria en favor de quien sea tutor o curador representativo del testador, salvo cuando
    se haya hecho después de la extinción de la tutela o curatela. Será nula la disposición hecha por las personas que se encuentran internadas por
    razones de salud o asistencia, a favor de sus cuidadores que sean titulares, administradores o empleados del establecimiento público o privado en
    el que aquellas estuvieran internadas. También será nula la disposición realizada a favor de los citados establecimientos. Las demás personas
    físicas que presten servicios de cuidado, asistenciales o de naturaleza análoga al causante, solo podrán ser favorecidas en la sucesión de este
    si es ordenada en testamento notarial abierto. Serán, sin embargo, válidas las disposiciones hechas en favor del tutor, curador o cuidador que
    sea pariente con derecho a suceder ab intestato.»
    [CC art. 754] «El testador no podrá disponer del todo o parte de su herencia en favor del Notario que autorice su testamento, o del cónyuge,
    parientes o afines del mismo dentro del cuarto grado, con la excepción establecida en el artículo 682. Esta prohibición será aplicable a los
    testigos del testamento abierto, otorgado con o sin Notario. Las disposiciones de este artículo son también aplicables a los testigos y personas
    ante quienes se otorguen los testamentos especiales.» -/
def Disposition.stands (d : Disposition) : Bool :=
  match d.role with
  | .confessor lastIllness => !lastIllness
  | .guardian afterEnd => afterEnd || d.intestateRelative
  | .staffOfEstablishment => d.intestateRelative
  | .establishment => false
  | .carer => d.form == .openWill || d.intestateRelative
  | .notary tie self | .witness tie self => d.smallLegacy || !(self || withinFourth tie)
  | .nobodyBarred => true

/-- [CC art. 755] «Será nula la disposición testamentaria a favor de un incapaz, aunque se la disfrace bajo la forma de contrato oneroso o se haga a
    nombre de persona interpuesta.» So the role is that of the person who profits in the end. -/
def standsForRealBeneficiary (_onPaper real : Disposition) : Bool := real.stands

/-- The form of the will saves the carer at home and never the staff of a home for the elderly. -/
theorem open_will_saves_only_the_carer_at_home (small : Bool) (f : Form) :
    (Disposition.mk .carer .openWill false small).stands = true ∧ (Disposition.mk .carer .holograph false small).stands = false ∧
    (Disposition.mk .staffOfEstablishment f false small).stands = false := by
  cases small <;> cases f <;> decide

/-- Kinship lifts the bar for guardian and carer, not for the confessor, the notary or a witness. -/
theorem kinship_lifts_only_the_bars_of_care (d : Disposition) (h1 : d.stands = false) (h2 : ({ d with intestateRelative := true } : Disposition).stands = true) :
    d.role = .guardian false ∨ d.role = .staffOfEstablishment ∨ d.role = .carer := by
  obtain ⟨r, f, i, s⟩ := d
  cases r with
  | guardian a => cases a <;> simp_all [Disposition.stands]
  | _ => simp_all [Disposition.stands]

/-- Art. 752 bars the priest of the last illness and says nothing of the doctor. A doctor at the bedside at home falls under the last
    group of art. 753, and only if the service counts as assistance: then an open will of the last hours in the doctor's favour stands, and
    the same will in the priest's favour does not. -/
theorem priest_and_doctor :
    (Disposition.mk (.confessor true) .openWill false false).stands = false ∧ (Disposition.mk .carer .openWill false false).stands = true := by
  decide

/-! ## Unworthiness -/

/-- The grounds of art. 756, with its numbers.
    [CC art. 756] «1.º El que fuera condenado por sentencia firme por haber atentado contra la vida, o a pena grave por haber causado lesiones o por
    haber ejercido habitualmente violencia física o psíquica en el ámbito familiar al causante, su cónyuge, persona a la que esté unida por análoga
    relación de afectividad o alguno de sus descendientes o ascendientes.»
    «2.º El que fuera condenado por sentencia firme por delitos contra la libertad, la integridad moral y la libertad e indemnidad sexual, si el
    ofendido es el causante, su cónyuge, la persona a la que esté unida por análoga relación de afectividad o alguno de sus descendientes o
    ascendientes. Asimismo el condenado por sentencia firme a pena grave por haber cometido un delito contra los derechos y deberes familiares
    respecto de la herencia de la persona agraviada. También el privado por resolución firme de la patria potestad, o removido del ejercicio de la
    tutela o acogimiento familiar de un menor o del ejercicio de la curatela de una persona con discapacidad por causa que le sea imputable, respecto
    de la herencia del mismo.»
    «3.º El que hubiese acusado al causante de delito para el que la ley señala pena grave, si es condenado por denuncia falsa.»
    «4.º El heredero mayor de edad que, sabedor de la muerte violenta del testador, no la hubiese denunciado dentro de un mes a la justicia cuando
    ésta no hubiera procedido ya de oficio.»
    «5.º El que, con amenaza, fraude o violencia, obligare al testador a hacer testamento o a cambiarlo. 6.º El que por iguales medios impidiere a
    otro hacer testamento, o revocar el que tuviese hecho, o suplantare, ocultare o alterare otro posterior. 7.º Tratándose de la sucesión de una
    persona con discapacidad, las personas con derecho a la herencia que no le hubieren prestado las atenciones debidas, entendiendo por tales las
    reguladas en los artículos 142 y 146 del Código Civil.» -/
inductive Ground where
  | attemptOnLife
  | gravePenaltyForHarmOrViolence
  | crimeAgainstFreedomOrIntegrity
  | gravePenaltyForFamilyCrime
  | lostAuthorityOverMinorOrDisabled
  | falseAccusation
  | violentDeathNotReported
  | forcedTheWill
  | preventedOrForgedTheWill
  | neglectedPersonWithDisability
  deriving DecidableEq, Repr

def Ground.number : Ground → Nat
  | .attemptOnLife | .gravePenaltyForHarmOrViolence => 1
  | .crimeAgainstFreedomOrIntegrity | .gravePenaltyForFamilyCrime | .lostAuthorityOverMinorOrDisabled => 2
  | .falseAccusation => 3
  | .violentDeathNotReported => 4
  | .forcedTheWill => 5
  | .preventedOrForgedTheWill => 6
  | .neglectedPersonWithDisability => 7

/-- Grounds that exist only through a judgment or a final decision. -/
def Ground.needsFinalDecision (g : Ground) : Bool := decide (g.number ≤ 3)

/-- For which grounds the question stays open after the death until the judgment is final.
    [CC art. 758] «Para calificar la capacidad del heredero o legatario se atenderá al tiempo de la muerte de la persona de cuya sucesión se trate. En
    los casos 2.º y 3.º del artículo 756 se esperará a que se dicte la sentencia firme, y en el número 4.º a que transcurra el mes señalado para
    la denuncia. Si la institución o legado fuere condicional, se atenderá además al tiempo en que se cumpla la condición.» -/
def Ground.waitsForJudgment (g : Ground) : Bool := g.number == 2 || g.number == 3

/-- FINDING: who killed the testator must be convicted by a final judgment to be unworthy (no. 1), but art. 758 waits for the judgment only in the
    cases 2 and 3. By its letter the capacity of one who killed the testator is judged at the time of the death, when there can be no
    conviction yet. -/
theorem no_wait_for_the_conviction_of_the_killer (g : Ground) :
    (g.needsFinalDecision = true ∧ g.waitsForJudgment = false) ↔ (g = .attemptOnLife ∨ g = .gravePenaltyForHarmOrViolence) := by
  cases g <;> decide

/-- A ground against one heir. -/
structure Charge where
  ground : Ground
  /-- For the grounds 1 to 3 this is the final decision, for the others what the court of the succession finds. -/
  found : Finding
  /-- The testator knew of it and made a will afterwards. -/
  knownWhenMakingWill : Bool
  pardonedInPublicDocument : Bool
  deriving DecidableEq, Repr

/-- [CC art. 757] «Las causas de indignidad dejan de surtir efecto si el testador las conocía al tiempo de hacer testamento, o si habiéndolas sabido
    después, las remitiere en documento público.»
    `none`: nothing has been found yet. -/
def Charge.unworthy (c : Charge) : Option Bool :=
  if c.knownWhenMakingWill || c.pardonedInPublicDocument then some false else c.found.decide true false

/-- A testator who knows and makes a new will without a word on the matter has forgiven. -/
theorem silence_in_a_later_will_forgives (g : Ground) (f : Finding) (p : Bool) : (Charge.mk g f true p).unworthy = some false := rfl

/-- Last day for an heir of full age to report the violent death. Reading adopted: the month of ground 4 counts from the day on which the heir
    learnt of it; the article says only that the heir knew. -/
def reportUntil (learnt : Date) : Date := civilExpiry learnt (.months 1)

/-- Whether ground 4 is there. [CC art. 756] «Cesará esta prohibición en los casos en que, según la Ley, no hay la obligación de acusar.» -/
def deathNotReported (adult startedByCourt noDutyToAccuse : Bool) (learnt : Date) (reported : Option Date) (today : Date) : Bool :=
  adult && !startedByCourt && !noDutyToAccuse && decide (reportUntil learnt < reported.getD today)

/-- Last day of the action. [CC art. 762] «No puede deducirse acción para declarar la incapacidad pasados cinco años desde que el incapaz esté en
    posesión de la herencia o legado.» -/
def actionUntil (possessionSince : Date) : Date := civilExpiry possessionSince (.years 5)

/-- While the unworthy heir has no possession, no time runs. -/
def actionOpen (possessionSince : Option Date) (today : Date) : Bool :=
  match possessionSince with
  | none => true
  | some d => decide (today ≤ actionUntil d)

/-- [CC art. 761] «Si el excluido de la herencia por incapacidad fuera hijo o descendiente del testador y tuviere hijos o descendientes, adquirirán
    éstos su derecho a la legítima.» The other heirs named in a will transmit nothing.
    [CC art. 766] «El heredero voluntario que muere antes que el testador, el incapaz de heredar y el que renuncia a la herencia no transmiten ningún
    derecho a sus herederos, salvo lo dispuesto en los artículos 761 y 857.» -/
def issueKeepsPortion (excludedIsDescendant hasIssue : Bool) : Bool := excludedIsDescendant && hasIssue

/-- [CC art. 674] «El que con dolo, fraude o violencia impidiere que una persona, de quien sea heredero abintestato, otorgue libremente su última
    voluntad, quedará privado de su derecho a la herencia, sin perjuicio de la responsabilidad criminal en que haya incurrido.» It is the first part
    of ground 6 for an heir of the law. -/
def deprivedForPreventing (intestateHeir : Bool) (byDeceitFraudOrViolence : Finding) : Bool :=
  intestateHeir && byDeceitFraudOrViolence.isEstablished

/-! ## Disinheritance -/

inductive ForcedHeir where
  | descendant
  | ascendant
  | spouse
  deriving DecidableEq, Repr

/-- The causes: a ground of unworthiness, or one of the special ones. -/
inductive Cause where
  | unworthiness (g : Ground)
  | maintenanceRefused          -- 853.1, 854.2, 855.3
  | illTreatmentOrGraveInsult   -- 853.2
  | groundsOfArt170             -- 854.1 (lost parental authority), 855.2 (what leads to its loss)
  | attemptOnOtherParent        -- 854.3, if the parents were not reconciled
  | conjugalDutiesBroken        -- 855.1
  | attemptOnTestatorSpouse     -- 855.4, if there was no reconciliation
  deriving DecidableEq, Repr

/-- The numbers of art. 756 that count for each forced heir.
    [CC art. 853] «además de las señaladas en el artículo 756 con los números 2, 3, 5 y 6»
    [CC art. 854] «además de las señaladas en el artículo 756 con los números 1, 2, 3, 5 y 6»
    [CC art. 855] «además de las señaladas en el artículo 756 con los números 2.º, 3.º, 5.º y 6.º» -/
def numbersFor : ForcedHeir → List Nat
  | .descendant | .spouse => [2, 3, 5, 6]
  | .ascendant => [1, 2, 3, 5, 6]

/-- [CC art. 848] «La desheredación sólo podrá tener lugar por alguna de las causas que expresamente señala la ley.»
    [CC art. 853] «1.ª Haber negado, sin motivo legítimo, los alimentos al padre o ascendiente que le deshereda. 2.ª Haberle maltratado de obra o
    injuriado gravemente de palabra.»
    [CC art. 854] «1.ª Haber perdido la patria potestad por las causas expresadas en el artículo 170. 2.ª Haber negado los alimentos a sus hijos o
    descendientes sin motivo legítimo. 3.ª Haber atentado uno de los padres contra la vida del otro, si no hubiere habido entre ellos
    reconciliación.»
    [CC art. 855] «1.ª Haber incumplido grave o reiteradamente los deberes conyugales. 2.ª Las que dan lugar a la pérdida de la patria potestad,
    conforme el artículo 170. 3.ª Haber negado alimentos a los hijos o al otro cónyuge. 4.ª Haber atentado contra la vida del cónyuge testador, si no
    hubiere mediado reconciliación.» -/
def isCause (h : ForcedHeir) : Cause → Bool
  | .unworthiness g => (numbersFor h).contains g.number
  | .maintenanceRefused => true
  | .illTreatmentOrGraveInsult => h == .descendant
  | .groundsOfArt170 => h != .descendant
  | .attemptOnOtherParent => h == .ascendant
  | .conjugalDutiesBroken | .attemptOnTestatorSpouse => h == .spouse

/-- FINDING: art. 852 announces number 1 of art. 756 among the just causes, in the terms that the next articles set; of these only art. 854
    takes it up. An attempt on the life of a parent is no cause, as such, to disinherit a child, though it makes the child unworthy once
    convicted; the testator must rely on ill-treatment (853, 2.ª). For the spouse art. 855 has a cause of its own.
    [CC art. 852] «Son justas causas para la desheredación, en los términos que específicamente determinan los artículos ochocientos cincuenta y tres,
    ochocientos cincuenta y cuatro y ochocientos cincuenta y cinco, las de incapacidad por indignidad para suceder, señaladas en el artículo
    setecientos cincuenta y seis con los números 1º, 2º, 3º, 5º y 6º.» -/
theorem attempt_on_life_and_the_child :
    isCause .descendant (.unworthiness .attemptOnLife) = false ∧ isCause .ascendant (.unworthiness .attemptOnLife) = true ∧
    isCause .spouse .attemptOnTestatorSpouse = true := by decide

/-- FINDING: who neglected a relative with a disability is unworthy (no. 7, added to art. 756 later than the others), but no forced heir can be disinherited for
    it: artt. 852 to 855 do not name the number. The testator who knows of the neglect and makes a will even forgives it (art. 757). -/
theorem neglect_is_no_cause (h : ForcedHeir) : isCause h (.unworthiness .neglectedPersonWithDisability) = false := by cases h <;> decide

structure Disinheritance where
  heir : ForcedHeir
  inWill : Bool
  statedCause : Option Cause
  deniedByHeir : Bool
  /-- Proof brought by the heirs of the testator. -/
  proved : Finding
  reconciledLater : Bool
  deriving DecidableEq, Repr

/-- [CC art. 849] «La desheredación sólo podrá hacerse en testamento, expresando en él la causa legal en que se funde.»
    [CC art. 850] «La prueba de ser cierta la causa de la desheredación corresponderá a los herederos del testador si el desheredado la negare.»
    [CC art. 856] «La reconciliación posterior del ofensor y del ofendido priva a éste del derecho de desheredar, y deja sin efecto la desheredación ya
    hecha.» -/
def Disinheritance.just (d : Disinheritance) : Bool :=
  d.inWill && !d.reconciledLater &&
  (match d.statedCause with
    | none => false
    | some c => isCause d.heir c) &&
  (!d.deniedByHeir || d.proved.isEstablished)

/-- What a failed disinheritance does to the will: the heir gets the portion and no more.
    [CC art. 851] «La desheredación hecha sin expresión de causa, o por causa cuya certeza, si fuere contradicha, no se probare, o que no sea una de las
    señaladas en los cuatro siguientes artículos, anulará la institución de heredero en cuanto perjudique al desheredado; pero valdrán los legados,
    mejoras y demás disposiciones testamentarias en lo que no perjudiquen a dicha legítima.» -/
def Disinheritance.effect (d : Disinheritance) : Effect := if d.just then .none else .portionOnly

/-- A denial puts the burden of proof on the heirs; in doubt the disinheritance fails. -/
theorem doubt_favours_the_disinherited (d : Disinheritance) (h1 : d.deniedByHeir = true) (h2 : d.proved = .unassessed) : d.just = false := by
  simp [Disinheritance.just, h1, h2, Finding.isEstablished]

/-- A child disinherited without any cause gets the portion; a child of whom the will says nothing by oversight topples the institution of heir. -/
theorem unjustly_disinherited_gets_less_than_forgotten (inWill denied : Bool) (p : Finding) (r : Bool) :
    (Disinheritance.mk .descendant inWill none denied p r).effect = .portionOnly ∧
    (ForcedHeirship.Omission.mk true false false false false).effect = .institutionVoid := by
  constructor
  · simp [Disinheritance.effect, Disinheritance.just]
  · decide

/-- [CC art. 857] «Los hijos o descendientes del desheredado ocuparán su lugar y conservarán los derechos de herederos forzosos respecto a la
    legítima.» So the free part does not grow when a child with issue is disinherited. -/
def portionAfterDisinheritance (just hasIssue : Bool) (portion : Rat) : Rat × Rat :=
  (if just then 0 else portion, if just && hasIssue then portion else 0)

theorem issue_keeps_the_portion (just : Bool) (p : Rat) :
    (portionAfterDisinheritance just true p).1 + (portionAfterDisinheritance just true p).2 = p := by
  cases just <;> simp [portionAfterDisinheritance] <;> grind

end SpanishLaw.Family.Incapacity
