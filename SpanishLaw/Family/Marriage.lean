import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Sources
import SpanishLaw.Family.Kinship

/-!
# Marriage: promise, capacity, impediments, form, nullity, duties

Civil Code, artt. 42-80, with the rules of the law on the civil register on the file that comes first. The text on who celebrates is the one
in force since 3 April 2025: the justice of the peace is no longer named.

COVERS CC 42-80
COVERS L:2011:20 58-58
LEFT OUT CC 13: only the scope of the title on marriage
LEFT OUT CC 49, 50: marriage abroad and between foreigners; private international law
LEFT OUT CC 54, 64: secret marriage, authorised by the minister
LEFT OUT CC 59, 63: religious form and its registration, left to the agreements with each confession
LEFT OUT CC 80: civil effect of decisions of church courts, a matter of procedure
LEFT OUT L:2011:20 58: only competence, terms and appeals are modelled
-/

namespace SpanishLaw.Family.Marriage

open SpanishLaw.Core SpanishLaw.Family.Kinship

/-! ## Where the rules hold -/

/-- Whether the Code governs a question of its title on marriage (artt. 42-107), under the civil law `l` of the person.
    [CC art. 13] «así como las del título IV del libro I, con excepción de las normas de este último relativas al régimen económico matrimonial,
    tendrán aplicación general y directa en toda España» -/
def governedByCode (l : CivilLaw) (onMatrimonialProperty : Bool) : Bool := l == .common || !onMatrimonialProperty

/-- Capacity, form, nullity, separation and divorce are the same in every region. -/
theorem marriage_same_everywhere (l : CivilLaw) : governedByCode l false = true := by cases l <;> rfl

/-! ## Promise of marriage -/

/-- What a party to a broken promise may claim. -/
inductive PromiseClaim where
  | performance          -- that the marriage be contracted
  | agreedPenalty        -- what was stipulated in case it is not
  | expenses             -- expenses made in view of the marriage
  | obligations          -- obligations contracted in view of it
  | otherLoss            -- any other loss
  deriving DecidableEq, Repr

/-- The facts of a promise. -/
structure Promise where
  promisorAdultOrEmancipated : Bool
  /-- *Promesa cierta*. -/
  certain : Finding
  /-- *Incumplimiento sin causa*. -/
  withoutCause : Finding
  refused : Date

/-- Whether a claim is given by the promise; time apart. `none` while the court has not assessed the facts.
    [CC art. 42] «La promesa de matrimonio no produce obligación de contraerlo ni de cumplir lo que se hubiere estipulado para el supuesto de
    su no celebración. No se admitirá a trámite la demanda en que se pretenda su cumplimiento.»
    [CC art. 43] «El incumplimiento sin causa de la promesa cierta de matrimonio hecha por persona mayor de edad o por menor emancipado sólo
    producirá la obligación de resarcir a la otra parte de los gastos hechos y las obligaciones contraídas en consideración al matrimonio
    prometido.» -/
def Promise.gives (p : Promise) (c : PromiseClaim) : Option Bool :=
  match c with
  | .performance | .agreedPenalty | .otherLoss => some false
  | .expenses | .obligations =>
      if !p.promisorAdultOrEmancipated || p.certain == .denied || p.withoutCause == .denied then some false
      else if p.certain == .established && p.withoutCause == .established then some true
      else none

/-- [CC art. 43] «Esta acción caducará al año contado desde el día de la negativa a la celebración del matrimonio.» Last day. -/
def Promise.lastDay (p : Promise) : Date := civilExpiry p.refused (.years 1)

/-- No facts whatever make a penalty clause for the case of refusal, or the promise itself, enforceable. -/
theorem penalty_never (p : Promise) : p.gives .agreedPenalty = some false ∧ p.gives .performance = some false := ⟨rfl, rfl⟩

/-- A promise by a minor who is not emancipated gives nothing, whatever a court might find. -/
theorem minor_promise_gives_nothing (p : Promise) (h : p.promisorAdultOrEmancipated = false) (c : PromiseClaim) :
    p.gives c = some false := by
  cases c <;> simp [Promise.gives, h]

/-! ## Who cannot marry -/

/-- A person who wants to marry, on the day of the marriage. -/
structure Party where
  birth : Date
  emancipated : Bool
  /-- *Ligado con vínculo matrimonial*. -/
  married : Bool
  deriving Repr

def Party.minor (p : Party) (on : Date) : Bool := decide (completedAgeYears p.birth on < 18)

/-- Impediments to marriage. -/
inductive Impediment where
  | notEmancipated         -- a minor who is not emancipated
  | bond                   -- already married
  | directLine             -- direct line, by blood or adoption
  | siblings               -- collaterals of the second degree by blood
  | thirdDegree            -- collaterals of the third degree by blood
  | killedSpouse           -- convicted for a part in the intentional death of the spouse or partner
  deriving DecidableEq, Repr

/-- [CC art. 46] «No pueden contraer matrimonio: 1.° Los menores de edad no emancipados. 2.° Los que estén ligados con vínculo
    matrimonial.» -/
def Party.impediments (p : Party) (on : Date) : List Impediment :=
  (if p.minor on && !p.emancipated then [.notEmancipated] else []) ++ (if p.married then [.bond] else [])

/-- `x` descends from `y` within `n` generations, by birth or adoption. -/
def descends (f : Family) (n x y : Nat) : Bool := (List.range n).any fun k => (f.byBoth.above (k + 1) x).contains y

/-- Impediments between the two, computed on the family tree up to `n` generations. For collaterals only blood counts, and adoption does not
    undo it.
    [CC art. 47] «Tampoco pueden contraer matrimonio entre sí: 1. Los parientes en línea recta por consanguinidad o adopción. 2. Los
    colaterales por consanguinidad hasta el tercer grado. 3. Los condenados por haber tenido participación en la muerte dolosa del
    cónyuge o persona con la que hubiera estado unida por análoga relación de afectividad a la conyugal.»
    [CC art. 178] «se entiende sin perjuicio de lo dispuesto sobre impedimentos matrimoniales» -/
def mutualImpediments (f : Family) (n x y : Nat) (convictedOfKilling : Bool) : List Impediment :=
  (if descends f n x y || descends f n y x then [.directLine]
   else match f.byBlood.degree 3 x y with
    | some 2 => [.siblings]
    | some 3 => [.thirdDegree]
    | _ => []) ++ (if convictedOfKilling then [.killedSpouse] else [])

/-- Whether a judge can dispense with the impediment, for *justa causa*.
    [CC art. 48] «El Juez podrá dispensar, con justa causa y a instancia de parte, mediante resolución previa dictada en expediente de
    jurisdicción voluntaria, los impedimentos de muerte dolosa del cónyuge o persona con la que hubiera estado unida por análoga relación de
    afectividad a la conyugal y de parentesco de grado tercero entre colaterales.» -/
def Impediment.dispensable : Impediment → Bool
  | .thirdDegree | .killedSpouse => true
  | _ => false

/-- The two may marry: no impediment is left without dispensation. -/
def mayMarry (impediments dispensed : List Impediment) : Bool := impediments.all fun i => i.dispensable && dispensed.contains i

/-- A dispensation granted for an impediment outside art. 48 changes nothing. -/
theorem no_dispensation_for_the_others (is ds : List Impediment) (i : Impediment) (hi : i ∈ is) (h : i.dispensable = false) :
    mayMarry is ds = false := by
  simp only [mayMarry, List.all_eq_false]
  exact ⟨i, hi, by simp [h]⟩

/-- More impediments never help, more dispensations never harm. -/
theorem mayMarry_mono (is js ds es : List Impediment) (h : ∀ i ∈ is, i ∈ js) (k : ∀ i ∈ ds, i ∈ es)
    (hm : mayMarry js ds = true) : mayMarry is es = true := by
  simp only [mayMarry, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at *
  intro i hi
  exact ⟨(hm i (h i hi)).1, k i (hm i (h i hi)).2⟩

/-- Uncle and niece can marry with a dispensation, siblings and those in the direct line never. Siblings by adoption only are not barred at
    all, while siblings by blood remain barred after an adoption that has made them strangers in law. The adoptive parent and the child are
    barred like parent and child. -/
theorem adoption_and_impediments :
    mutualImpediments sample 4 4 8 false = [.thirdDegree] ∧ mayMarry [.thirdDegree] [.thirdDegree] = true ∧
    mutualImpediments sample 4 3 4 false = [.siblings] ∧ sample.inLaw.degree 4 3 4 = none ∧
    mutualImpediments sample 4 4 7 false = [] ∧ sample.inLaw.degree 4 4 7 = some 2 ∧
    mutualImpediments sample 4 4 5 false = [.directLine] ∧ mutualImpediments sample 4 9 6 false = [.directLine] := by decide

/-- The least age at which one can marry follows from the rules on emancipation alone.
    [CC art. 241] «se requiere que el menor tenga dieciséis años cumplidos y que la consienta»
    [CC art. 244] «La autoridad judicial podrá conceder la emancipación de los hijos mayores de dieciséis años»
    [CC art. 245] «al sujeto a tutela mayor de dieciséis años que lo solicitare» -/
def emancipationPossible (p : Party) (on : Date) : Prop := p.emancipated = true → 16 ≤ completedAgeYears p.birth on

theorem nobody_marries_under_sixteen (p : Party) (on : Date) (h : emancipationPossible p on) (k : completedAgeYears p.birth on < 16) :
    .notEmancipated ∈ p.impediments on := by
  have he : p.emancipated = false := by
    cases hb : p.emancipated with
    | false => rfl
    | true => have := h hb; omega
  have hm : p.minor on = true := by simp only [Party.minor, decide_eq_true_eq]; omega
  simp [Party.impediments, he, hm]

/-! ## Consent -/

/-- Consent as declared, perhaps with a clause that qualifies it. -/
structure Consent where
  given : Bool
  /-- A condition, term or mode attached to it. -/
  qualified : Bool
  deriving DecidableEq, Repr

/-- [CC art. 45] «No hay matrimonio sin consentimiento matrimonial. La condición, término o modo del consentimiento se tendrá por no
    puesta.» The clause falls and the marriage stands. -/
def Consent.effective (c : Consent) : Consent := { c with qualified := false }

theorem clause_does_not_matter (g : Bool) : (Consent.mk g true).effective = (Consent.mk g false).effective := rfl

/-- Marriage by proxy.
    [CC art. 55] «Uno de los contrayentes podrá contraer matrimonio por apoderado, a quien tendrá que haber concedido poder especial en
    forma auténtica, siendo siempre necesaria la asistencia personal del otro contrayente. En el poder se determinará la persona con quien ha de
    celebrarse el matrimonio» «El poder se extinguirá por la revocación del poderdante, por la renuncia del apoderado o por la muerte de
    cualquiera de ellos. En caso de revocación por el poderdante bastará su manifestación en forma auténtica antes de la celebración del
    matrimonio.» -/
structure Proxy where
  special : Bool
  authentic : Bool
  namesTheOther : Bool
  /-- Revoked in authentic form before the celebration, renounced, or one of the two dead. -/
  ended : Bool
  deriving DecidableEq, Repr

def Proxy.valid (p : Proxy) : Bool := p.special && p.authentic && p.namesTheOther && !p.ended

/-- How the two attend; `none` is attendance in person. -/
def attendanceValid (a b : Option Proxy) : Bool :=
  match a, b with
  | none, none => true
  | some p, none | none, some p => p.valid
  | some _, some _ => false

/-- Two proxies never marry their principals, whatever the powers say. -/
theorem never_two_proxies (p q : Proxy) : attendanceValid (some p) (some q) = false := rfl

/-! ## Who certifies and who celebrates -/

/-- Those who certify that nothing stands in the way (*acta* or *expediente*).
    [CC art. 51] «corresponderá al Secretario judicial, Notario o Encargado del Registro Civil del lugar del domicilio de uno de los
    contrayentes o al funcionario diplomático o consular Encargado del Registro Civil si residiesen en el extranjero» -/
inductive Certifier where
  | courtClerk    -- letrado de la Administración de Justicia, formerly secretario judicial
  | notary
  | registrar     -- encargado del Registro Civil
  | consul
  deriving DecidableEq, Repr

/-- [CC art. 51] «2. Será competente para celebrar el matrimonio: 1.º El Alcalde del municipio donde se celebre el matrimonio o concejal en
    quien éste delegue. 2.º El Secretario judicial o Notario libremente elegido por ambos contrayentes que sea competente en el lugar de
    celebración. 3.º El funcionario diplomático o consular Encargado del Registro Civil en el extranjero.» -/
inductive Celebrant where
  | mayor         -- or the councillor to whom he delegates
  | courtClerk
  | notary
  | consul
  deriving DecidableEq, Repr

/-- Who can celebrate, given who certified.
    [CC art. 57] «El matrimonio tramitado por el letrado o letrada de la Administración de Justicia o por personal funcionario consular o
    diplomático podrá celebrarse ante el mismo u otro distinto, o ante Alcalde o Concejal en quien este delegue, a elección de los contrayentes.
    Si se hubiere tramitado por el Encargado o Encargada del Registro Civil, el matrimonio deberá celebrarse ante el Alcalde o Concejal en
    quien éste delegue, que designen los contrayentes. Finalmente, si fuera el notario o la notaria quien hubiera extendido el acta matrimonial, los
    contrayentes podrán otorgar el consentimiento, a su elección, ante el mismo notario o notaria u otro distinto del que hubiera tramitado el
    acta previa, Alcalde o Concejal en quien este delegue.» The other one is of the same office:
    [L:2011:20 art. 58] «el matrimonio se podrá celebrar ante el mismo u otro letrado o letrada de la Administración de Justicia, Alcalde o Concejal en
    quien este delegue» -/
def mayCelebrate : Certifier → Celebrant → Bool
  | _, .mayor => true
  | .courtClerk, .courtClerk => true
  | .notary, .notary => true
  | .consul, .consul => true
  | _, _ => false

/-- FINDING: art. 51 lets the spouses freely choose a notary or a court clerk to celebrate, but art. 57 undoes the choice by whom they went to
    first: after the file of the registrar only the mayor is left, and a notary can follow only a notary, a court clerk only a court clerk. The
    mayor is the one celebrant open to everybody. -/
theorem first_step_binds_the_second :
    (∀ c, mayCelebrate .registrar c = true ↔ c = .mayor) ∧ (∀ c, mayCelebrate c .notary = true ↔ c = .notary) ∧
    (∀ c, (∀ k, mayCelebrate k c = true) ↔ c = .mayor) := by
  refine ⟨by intro c; cases c <;> decide, by intro c; cases c <;> decide, ?_⟩
  intro c
  constructor
  · intro h; have := h .registrar; cases c <;> simp_all [mayCelebrate]
  · rintro rfl k; cases k <;> rfl

/-- Last day for a civil marriage after the notices.
    [L:2011:20 art. 58] «Pasado un año desde la publicación de los anuncios o de las diligencias sustitutorias sin que se haya contraído el
    matrimonio, no podrá celebrarse este sin nueva publicación o diligencias.» -/
def fileUsableUntil (notices : Date) : Date := civilExpiry notices (.years 1)

/-- Last day on which consent can be given in the form of a confession of *notorio arraigo*: six months counted from date to date have passed when
    this day is over.
    [L:2011:20 art. 58-bis] «el consentimiento deberá prestarse antes de que hayan transcurrido seis meses desde la fecha del acta o resolución
    que contenga el juicio de capacidad matrimonial» -/
def religiousFormUntil (certificate : Date) : Date := civilExpiry certificate (.months 6)

/-- [CC art. 60] «el reconocimiento de efectos civiles requerirá el cumplimiento de los siguientes requisitos: a) La tramitación de un acta o
    expediente previo de capacidad matrimonial con arreglo a la normativa del Registro Civil. b) La libre manifestación del consentimiento
    ante un ministro de culto debidamente acreditado y dos testigos mayores de edad.» For confessions with *notorio arraigo*. -/
def religiousFormHasCivilEffect (fileDone accreditedMinister : Bool) (adultWitnesses : Nat) (certificate married : Date) : Bool :=
  fileDone && accreditedMinister && decide (2 ≤ adultWitnesses) && decide (married ≤ religiousFormUntil certificate)

/-- For the same certificate the religious form has half the time of the civil one, when notices and certificate bear the same day. -/
theorem religious_file_ends_first (d : Date) (h : Real d) : religiousFormUntil d ≤ fileUsableUntil d :=
  addMonths_mono d h (by decide)

/-- Whom a refusal can be taken to. Section 4 of the article sends it to the registrar first, section 7 to the directorate.
    [L:2011:20 art. 58] «4. Contra esta resolución cabe recurso ante el encargado o encargada del Registro Civil, cuya resolución se someterá al
    régimen de recursos ante la Dirección General de Seguridad Jurídica y Fe Pública previsto por esta ley.» «7. Si el juicio del letrado o
    letrada de la Administración de Justicia, notario o notaria, encargado o encargada del Registro Civil fuera desfavorable se procederá al
    cierre del acta o expediente y los interesados podrán recurrir ante la Dirección General de Seguridad Jurídica y Fe Pública» -/
inductive AppealBody where
  | registrar
  | directorate
  deriving DecidableEq, Repr

def firstAppealBySection : Nat → Option AppealBody
  | 4 => some .registrar
  | 7 => some .directorate
  | _ => none

/-- FINDING: two sections of the same article name different bodies for the first appeal against the same refusal. -/
theorem two_first_appeals : firstAppealBySection 4 ≠ firstAppealBySection 7 := by decide

/-! ## Danger of death -/

/-- A marriage of a person in danger of death.
    [CC art. 52] «Podrán celebrar el matrimonio del que se halle en peligro de muerte: 1.º El Alcalde o Concejal en quien delegue, letrado o
    letrada de la Administración de Justicia, notario o notaria, o personal funcionario a que se refiere el artículo 51. 2.º El Oficial o Jefe superior
    inmediato respecto de los militares en campaña. 3.º El Capitán o Comandante respecto de los matrimonios que se celebren a bordo de nave o
    aeronave. El matrimonio en peligro de muerte no requerirá para su celebración la previa tramitación del acta o expediente matrimonial, pero
    sí la presencia, en su celebración, de dos testigos mayores de edad y, cuando el peligro de muerte derive de enfermedad o estado físico de
    alguno de los contrayentes, dictamen médico sobre su capacidad para la prestación del consentimiento y la gravedad de la situación, salvo
    imposibilidad acreditada, sin perjuicio de lo establecido en el artículo 65.» -/
structure DeathbedMarriage where
  adultWitnesses : Nat
  dangerFromIllness : Bool
  medicalOpinion : Bool
  opinionProvenImpossible : Bool
  deriving DecidableEq, Repr

def DeathbedMarriage.formKept (m : DeathbedMarriage) : Bool :=
  decide (2 ≤ m.adultWitnesses) && (!m.dangerFromIllness || m.medicalOpinion || m.opinionProvenImpossible)

/-- The file left out before must be made up before registration.
    [CC art. 65] «antes de realizar las actuaciones que procedan para su inscripción, deberá comprobar si concurren los requisitos legales para su
    validez, mediante la tramitación del acta o expediente al que se refiere este artículo» -/
def registrable (fileBefore checkedAfter : Bool) : Bool := fileBefore || checkedAfter

/-! ## The ordinary celebration and its effects -/

/-- [CC art. 56] «Quienes deseen contraer matrimonio acreditarán previamente en acta o expediente tramitado conforme a la legislación del
    Registro Civil, que reúnen los requisitos de capacidad o la inexistencia de impedimentos o su dispensa»
    [CC art. 58] «preguntará a cada uno de los contrayentes si consiente en contraer matrimonio con el otro y si efectivamente lo contrae en
    dicho acto y, respondiendo ambos afirmativamente, declarará que los mismos quedan unidos en matrimonio»
    [CC art. 62] «se hará constar mediante acta o escritura pública que será firmada por aquél ante quien se celebre, los contrayentes y dos
    testigos» -/
structure Celebration where
  fileFavourable : Bool
  bothSaidYes : Bool
  celebrantPresent : Bool
  witnesses : Nat
  recorded : Bool
  deriving DecidableEq, Repr

def Celebration.regular (c : Celebration) : Bool :=
  c.fileFavourable && c.bothSaidYes && c.celebrantPresent && decide (2 ≤ c.witnesses) && c.recorded

/-- The equal treatment of all couples. [CC art. 44] «El matrimonio tendrá los mismos requisitos y efectos cuando ambos contrayentes sean del
    mismo o de diferente sexo.» No definition of this module asks for the sex of a party. Whom the marriage binds, and from when:
    [CC art. 61] «El matrimonio produce efectos civiles desde su celebración. Para el pleno reconocimiento de los mismos será necesaria su
    inscripción en el Registro Civil. El matrimonio no inscrito no perjudicará los derechos adquiridos de buena fe por terceras personas.» -/
def opposableTo (registered thirdPartyInGoodFaith : Bool) : Bool := registered || !thirdPartyInGoodFaith

/-! ## Nullity -/

/-- [CC art. 73] «Es nulo cualquiera que sea la forma de su celebración: 1.º El matrimonio celebrado sin consentimiento matrimonial. 2.º El
    matrimonio celebrado entre las personas a que se refieren los artículos 46 y 47, salvo los casos de dispensa conforme al artículo 48. 3.º El
    que se contraiga sin la intervención del Alcalde o Concejal, letrado o letrada de la Administración de Justicia, notario o notaria, o personal
    funcionario ante quien deba celebrarse, o sin la de los testigos. 4.º El celebrado por error en la identidad de la persona del otro
    contrayente o en aquellas cualidades personales que, por su entidad, hubieren sido determinantes de la prestación del consentimiento. 5.º El
    contraído por coacción o miedo grave.» -/
inductive Ground where
  | noConsent
  | impediment (i : Impediment)
  | noCelebrantOrWitnesses
  | mistake
  | coercion
  deriving DecidableEq, Repr

/-- The celebrant was there but was not competent or not appointed.
    [CC art. 53] «La validez del matrimonio no quedará afectada por la incompetencia o falta de nombramiento del Alcalde, Concejal/a, letrado o
    letrada de la Administración de Justicia, notario o notaria, o personal funcionario ante quien se celebre, siempre que al menos uno de los
    cónyuges hubiera procedido de buena fe y aquellos ejercieran sus funciones públicamente.» -/
def incompetenceCured (oneSpouseInGoodFaith actedPublicly : Bool) : Bool := oneSpouseInGoodFaith && actedPublicly

/-- Whether another defect of form makes the marriage void.
    [CC art. 78] «El Juez no acordará la nulidad de un matrimonio por defecto de forma, si al menos uno de los cónyuges lo contrajo de buena fe,
    salvo lo dispuesto en el número 3 del artículo 73.» -/
def formDefectVoids (missingCelebrantOrWitnesses oneSpouseInGoodFaith : Bool) : Bool :=
  missingCelebrantOrWitnesses || !oneSpouseInGoodFaith

/-- Good faith cures every defect of form but one: no celebrant or no witnesses. -/
theorem good_faith_cures_form (missing : Bool) : formDefectVoids missing true = missing := by cases missing <;> rfl

/-- Who sues. -/
inductive Plaintiff where
  /-- The spouse who was a minor, or who suffered the mistake or the coercion. -/
  | affectedSpouse
  | otherSpouse
  /-- Parents, guardians or those who keep the minor spouse. -/
  | parentsOrGuardians
  | prosecutor
  /-- Another person with a direct and legitimate interest. -/
  | interested
  deriving DecidableEq, Repr

/-- The state of things on the day the action is brought. For `sinceCure`: the first day of full age, or the day after which the mistake was
    dispelled or the force or the cause of the fear had ceased; `none` before that. `livedTogetherUntil`: the last day up to which the spouses
    lived together without a break from then on. -/
structure Suit where
  sinceCure : Option Date
  livedTogetherUntil : Option Date

/-- A year of life together after full age, or after the defect of consent was gone. -/
def Suit.livedAYear (s : Suit) : Bool :=
  match s.sinceCure, s.livedTogetherUntil with
  | some a, some b => decide (civilExpiry a (.years 1) ≤ b)
  | _, _ => false

/-- Whether the plaintiff has the action.
    [CC art. 74] «La acción para pedir la nulidad del matrimonio corresponde a los cónyuges, al Ministerio Fiscal y a cualquier persona que tenga
    interés directo y legítimo en ella, salvo lo dispuesto en los artículos siguientes.»
    [CC art. 75] «Si la causa de nulidad fuere la falta de edad, mientras el contrayente sea menor sólo podrá ejercitar la acción cualquiera de
    sus padres, tutores o guardadores y, en todo caso, el Ministerio Fiscal. Al llegar a la mayoría de edad sólo podrá ejercitar la acción el
    contrayente menor, salvo que los cónyuges hubieren vivido juntos durante un año después de alcanzada aquélla.»
    [CC art. 76] «En los casos de error, coacción o miedo grave solamente podrá ejercitar la acción de nulidad el cónyuge que hubiera sufrido el
    vicio. Caduca la acción y se convalida el matrimonio si los cónyuges hubieran vivido juntos durante un año después de desvanecido el error o de
    haber cesado la fuerza o la causa del miedo.»
    For parents under art. 74 a direct interest is an input: enter them as `interested`. -/
def Suit.open (s : Suit) (g : Ground) (who : Plaintiff) : Bool :=
  match g with
  | .impediment .notEmancipated =>
      match s.sinceCure with
      | none => who == .parentsOrGuardians || who == .prosecutor
      | some _ => who == .affectedSpouse && !s.livedAYear
  | .mistake | .coercion => who == .affectedSpouse && !s.livedAYear
  | .noConsent | .impediment _ | .noCelebrantOrWitnesses =>
      who == .affectedSpouse || who == .otherSpouse || who == .prosecutor || who == .interested

/-- For want of age nobody can sue both before and after full age: the action passes from parents and prosecutor to the spouse. The other
    spouse never has it. -/
theorem want_of_age_action_passes (d : Date) (u : Option Date) (who : Plaintiff) :
    (Suit.open ⟨none, u⟩ (.impediment .notEmancipated) who && Suit.open ⟨some d, u⟩ (.impediment .notEmancipated) who) = false ∧
    Suit.open ⟨none, u⟩ (.impediment .notEmancipated) .otherSpouse = false ∧
    Suit.open ⟨some d, u⟩ (.impediment .notEmancipated) .otherSpouse = false := by
  refine ⟨?_, rfl, rfl⟩
  cases who <;> simp [Suit.open]

/-- A year of life together ends the action for want of age, mistake and coercion; it never cures a second marriage, a marriage of siblings or
    a want of consent. -/
theorem a_year_together (s : Suit) (h : s.livedAYear = true) (who : Plaintiff) :
    s.open (.impediment .notEmancipated) who = false ∧ s.open .mistake who = false ∧ s.open .coercion who = false ∧
    s.open (.impediment .bond) .prosecutor = true ∧ s.open (.impediment .siblings) .prosecutor = true ∧
    s.open .noConsent .prosecutor = true := by
  have hs : ∃ a, s.sinceCure = some a := by
    cases hc : s.sinceCure with
    | none => simp [Suit.livedAYear, hc] at h
    | some a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hs
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩ <;> simp [Suit.open, ha, h]

/-- Coerced into marriage, free since 1 March 2025, together until 28 February 2026: the action is still open; one day more closes it. -/
theorem year_together_example :
    Suit.open ⟨some ⟨2025, 3, 1⟩, some ⟨2026, 2, 28⟩⟩ .coercion .affectedSpouse = true ∧
    Suit.open ⟨some ⟨2025, 3, 1⟩, some ⟨2026, 3, 1⟩⟩ .coercion .affectedSpouse = false := by decide

/-- A dispensation after the marriage makes it valid from its beginning.
    [CC art. 48] «La dispensa ulterior convalida, desde su celebración, el matrimonio cuya nulidad no haya sido instada judicialmente por alguna
    de las partes.» -/
def laterDispensationValidates (i : Impediment) (suedBySpouse : Bool) : Bool := i.dispensable && !suedBySpouse

/-- FINDING: only an action by one of the parties stops a later dispensation. The prosecutor has the action too (art. 74), but his suit does not
    stand in its way. Reading adopted: the parties are the spouses.
    [CC art. 48] «por alguna de las partes» -/
theorem prosecutor_does_not_stop_dispensation :
    Suit.open ⟨none, none⟩ (.impediment .thirdDegree) .prosecutor = true ∧ laterDispensationValidates .thirdDegree false = true := by decide

/-! ### Effects of a void marriage -/

/-- [CC art. 79] «La declaración de nulidad del matrimonio no invalidará los efectos ya producidos respecto de los hijos y del contrayente o
    contrayentes de buena fe. La buena fe se presume.» -/
inductive AffectedPerson where
  | child
  | spouse (badFaithProved : Bool)
  deriving DecidableEq, Repr

def pastEffectsKept : AffectedPerson → Bool
  | .child => true
  | .spouse badFaithProved => !badFaithProved

/-- Children keep the past effects even if both spouses were in bad faith. -/
theorem children_always_keep (b : Bool) : pastEffectsKept .child = true ∧ (pastEffectsKept (.spouse b) = true ↔ b = false) := by
  cases b <;> decide

/-! ## Rights and duties of the spouses -/

/-- The duties between spouses, the same for both.
    [CC art. 66] «Los cónyuges son iguales en derechos y deberes.»
    [CC art. 67] «Los cónyuges deben respetarse y ayudarse mutuamente y actuar en interés de la familia.»
    [CC art. 68] «Los cónyuges están obligados a vivir juntos, guardarse fidelidad y socorrerse mutuamente. Deberán, además, compartir las
    responsabilidades domésticas y el cuidado y atención de ascendientes y descendientes y otras personas dependientes a su cargo.»
    The articles attach no sanction to a breach. -/
inductive Duty where
  | respect | help | familyInterest | lifeTogether | fidelity | support | shareHousework | shareCare
  deriving DecidableEq, Repr

/-- Whether spouses count as living together. [CC art. 69] «Se presume, salvo prueba en contrario, que los cónyuges viven juntos.» -/
def presumedTogether (contraryProved : Bool) : Bool := !contraryProved

/-- Who fixes the family home. [CC art. 70] «Los cónyuges fijarán de común acuerdo el domicilio conyugal y, en caso de discrepancia, resolverá el
    Juez, teniendo en cuenta el interés de la familia.» One spouse alone never does; `none`: the court must decide. -/
def familyHome {α : Type} [DecidableEq α] (one other : α) (court : Option α) : Option α := if one = other then some one else court

/-- Whether an act in the name of the other spouse binds him.
    [CC art. 71] «Ninguno de los cónyuges puede atribuirse la representación del otro sin que le hubiere sido conferida.» What one spouse can do
    for family needs in his own name is in `PropertyRegime` (art. 1319). -/
def actsInNameOfSpouse (powerConferred : Bool) : Bool := powerConferred

end SpanishLaw.Family.Marriage
