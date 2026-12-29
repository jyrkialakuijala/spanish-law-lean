import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Months

/-!
# Executors

Appointment, powers, time and accounts of the executors of a will (*albaceas*).
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 892-911
COVERS L:2015:15 91
LEFT OUT CC 903: sale of goods to pay funeral and legacies, first movables, then immovables
LEFT OUT CC 1459: the other persons who may not buy, in the law of sale
LEFT OUT L:2015:15 91: which court is competent
-/

namespace SpanishLaw.Family.Executors

open SpanishLaw.Core

/-- [CC art. 892] «El testador podrá nombrar uno o más albaceas.»
    [CC art. 893] «No podrá ser albacea el que no tenga capacidad para obligarse. El menor no podrá serlo, ni aún con la autorización del padre o del
    tutor.» So an emancipated minor is barred too: the article makes no exception. -/
def mayBeExecutor (age : Nat) (canBindOneself : Bool) : Bool := decide (18 ≤ age) && canBindOneself

/-- How several executors act. -/
inductive Mode where
  | joint | successive | several
  deriving DecidableEq, Repr

/-- [CC art. 894] «En todo caso, los albaceas podrán ser nombrados mancomunada, sucesiva o solidariamente.»
    [CC art. 897] «Si el testador no establece claramente la solidaridad de los albaceas, ni fija el orden en que deben desempeñar su encargo, se
    entenderán nombrados mancomunadamente» -/
def modeOf (clearlySeveral orderFixed : Bool) : Mode := if clearlySeveral then .several else if orderFixed then .successive else .joint

theorem silence_means_joint : modeOf false false = .joint := rfl

/-- Whether an act of joint executors is valid. `inFavour` counts those who want it, `total` all in office. Reading adopted: the greater number
    is more than half of all.
    [CC art. 895] «Cuando los albaceas fueren mancomunados, sólo valdrá lo que todos hagan de consuno, o lo que haga uno de ellos legalmente autorizado por los
    demás, o lo que, en caso de disidencia, acuerde el mayor número.»
    [CC art. 896] «En los casos de suma urgencia podrá uno de los albaceas mancomunados practicar, bajo su responsabilidad personal, los actos que fueren
    necesarios, dando cuenta inmediatamente a los demás.» -/
def jointActValid (total inFavour : Nat) (oneAuthorisedByOthers extremeUrgency : Bool) : Bool :=
  decide (total < 2 * inFavour) || oneAuthorisedByOthers || extremeUrgency

/-- Two who disagree cannot act; three can by two. -/
theorem two_are_a_deadlock : jointActValid 2 1 false false = false ∧ jointActValid 3 2 false false = true := by decide

/-! ## Taking and leaving the office -/

/-- Last day to decline. After it the office is taken.
    [CC art. 898] «El albaceazgo es cargo voluntario, y se entenderá aceptado por el nombrado para desempeñarlo si no se excusa dentro de los seis días siguientes a
    aquel en que tenga noticia de su nombramiento, o, si éste le era ya conocido, dentro de los seis días siguientes al en que supo la muerte del
    testador.» -/
def declineUntil (learntOfAppointment learntOfDeath : Date) : Date :=
  civilExpiry (if learntOfDeath ≤ learntOfAppointment then learntOfAppointment else learntOfDeath) (.days 6)

def accepted (learntOfAppointment learntOfDeath : Date) (declined : Option Date) (today : Date) : Bool :=
  let last := declineUntil learntOfAppointment learntOfDeath
  match declined with
  | some d => decide (last < d)
  | none => decide (last < today)

/-- Silence for a week makes an executor, as silence for thirty days after a demand makes an heir (`Family/Acceptance`). -/
theorem silence_accepts : accepted ⟨2020, 5, 1⟩ ⟨2026, 5, 1⟩ none ⟨2026, 5, 8⟩ = true ∧
    accepted ⟨2020, 5, 1⟩ ⟨2026, 5, 1⟩ none ⟨2026, 5, 7⟩ = false := by decide

/-- What an executor who does not serve gets, if the will left `left`; `portion` is the forced portion, 0 for one who is no forced heir.
    [CC art. 899] «El albacea que acepta el cargo se constituye en la obligación de desempeñarlo; pero lo podrá renunciar alegando causa justa al criterio del
    Secretario judicial o del Notario.»
    [CC art. 900] «El albacea que no acepte el cargo, o lo renuncie sin justa causa, perderá lo que le hubiese dejado el testador, salvo siempre el derecho que
    tuviere a la legítima.» -/
def keeps (left portion : Nat) (declined resigned justCause : Bool) : Nat :=
  if declined || (resigned && !justCause) then portion else left

/-- Even a just cause does not save the legacy of one who declines at the outset; it saves that of one who resigns later. -/
theorem better_to_resign_than_to_decline (l p : Nat) : keeps l p true false true = p ∧ keeps l p false true true = l := ⟨rfl, rfl⟩

/-- [CC art. 909] «El albacea no podrá delegar el cargo si no tuviese expresa autorización del testador.» -/
def mayDelegate (expresslyAuthorised : Bool) : Bool := expresslyAuthorised

/-- [CC art. 908] «El albaceazgo es cargo gratuito. Podrá, sin embargo, el testador señalar a los albaceas la remuneración que tenga por conveniente; todo sin
    perjuicio del derecho que les asista para cobrar lo que les corresponda por los trabajos de partición u otros facultativos. Si el testador lega o señala
    conjuntamente a los albaceas alguna retribución, la parte de los que no admitan el cargo acrecerá a los que lo desempeñen.» -/
def feeOfEach (setByTestatorForAll : Option Nat) (serving : Nat) : Rat :=
  match setByTestatorForAll with
  | none => 0
  | some total => if serving = 0 then 0 else (total : Rat) / serving

/-! ## Powers -/

inductive Act where
  | funeral | payLegaciesInMoney | defendWill | conserveGoods
  | other
  deriving DecidableEq, Repr

/-- `granted`: the testator gave the power expressly; `powersGivenAtAll`: the will says anything special about the powers.
    [CC art. 901] «Los albaceas tendrán todas las facultades que expresamente les haya conferido el testador y no sean contrarias a las leyes.»
    [CC art. 902] «No habiendo el testador determinado especialmente las facultades de los albaceas, tendrán las siguientes: 1.ª Disponer y pagar los sufragios y el
    funeral del testador con arreglo a lo dispuesto por él en el testamento; y, en su defecto, según la costumbre del pueblo. 2.ª Satisfacer los legados que
    consistan en metálico, con el conocimiento y beneplácito del heredero. 3.ª Vigilar sobre la ejecución de todo lo demás ordenado en el testamento, y
    sostener, siendo justo, su validez en juicio y fuera de él. 4.ª Tomar las precauciones necesarias para la conservación y custodia de los bienes, con
    intervención de los herederos presentes.» -/
def hasPower (a : Act) (powersGivenAtAll granted againstLaw heirApproves : Bool) : Bool :=
  if powersGivenAtAll then granted && !againstLaw
  else match a with
    | .funeral | .defendWill | .conserveGoods => true
    | .payLegaciesInMoney => heirApproves
    | .other => false

/-- An executor may not buy what is in his or her hands, not even at auction or through another.
    [CC art. 1459] «No podrán adquirir por compra, aunque sea en subasta pública o judicial, por sí ni por persona alguna intermedia:» «3.º Los albaceas, los bienes
    confiados a su cargo.» -/
def mayBuy (entrustedToExecutor : Bool) : Bool := !entrustedToExecutor

/-! ## Time -/

/-- The term of the office. -/
structure Term where
  accepted : Date
  /-- End of the lawsuits on the validity of the will, if there were any. -/
  lawsuitsEnded : Option Date
  /-- Term set by the testator, counted as he or she wished. -/
  setByTestator : Option Date
  /-- The testator wanted a longer term than the legal one: with a length, or without. -/
  extension : Option (Option Span)
  deriving DecidableEq, Repr

/-- [CC art. 904] «El albacea, a quien el testador no haya fijado plazo, deberá cumplir su encargo dentro de un año, contado desde su aceptación, o desde que
    terminen los litigios que se promovieren sobre la validez o nulidad del testamento o de algunas de sus disposiciones.»
    [CC art. 905] «Si el testador quisiera ampliar el plazo legal, deberá señalar expresamente el de la prórroga. Si no lo hubiese señalado, se entenderá
    prorrogado el plazo por un año.» -/
def Term.legalEnd (t : Term) : Date := civilExpiry (t.lawsuitsEnded.getD t.accepted) (.years 1)

def Term.ends (t : Term) : Date :=
  match t.setByTestator with
  | some d => d
  | none => match t.extension with
    | none => t.legalEnd
    | some none => civilExpiry t.legalEnd (.years 1)
    | some (some s) => civilExpiry t.legalEnd s

/-- Accepted on 10 January 2026: one year; two if the testator wanted more and named no length. -/
theorem term_example :
    (Term.mk ⟨2026, 1, 10⟩ none none none).ends = ⟨2027, 1, 10⟩ ∧ (Term.mk ⟨2026, 1, 10⟩ none none (some none)).ends = ⟨2028, 1, 10⟩ := by decide

/-- Who can lengthen the term once more, and by how much; `none` in the second place is no limit.
    [CC art. 905] «Si, transcurrida esta prórroga, no se hubiese cumplido todavía la voluntad del testador, podrá el Secretario judicial o el Notario conceder otra por el
    tiempo que fuere necesario, atendidas las circunstancias del caso.»
    [CC art. 906] «Los herederos y legatarios podrán, de común acuerdo, prorrogar el plazo del albaceazgo por el tiempo que crean necesario; pero, si el acuerdo fuese
    sólo por mayoría, la prórroga no podrá exceder de un año.» -/
inductive Extender where
  /-- By the article the clerk or notary comes in when the extension of the testator has run out and the will is still not carried out. -/
  | clerkOrNotary (testatorsExtensionRanOut stillToDo : Bool)
  | allHeirsAndLegatees | majorityOfThem | minority
  deriving DecidableEq, Repr

def mayExtendTo (e : Extender) (currentEnd newEnd : Date) : Bool :=
  match e with
  | .clerkOrNotary ranOut toDo => ranOut && toDo
  | .allHeirsAndLegatees => true
  | .majorityOfThem => decide (newEnd ≤ civilExpiry currentEnd (.years 1))
  | .minority => false

/-- One dissenting legatee is enough to bring the extension down to a year. -/
theorem dissent_costs_the_longer_term :
    let e : Date := ⟨2027, 1, 10⟩
    mayExtendTo .allHeirsAndLegatees e ⟨2029, 1, 10⟩ = true ∧ mayExtendTo .majorityOfThem e ⟨2029, 1, 10⟩ = false ∧
    mayExtendTo .majorityOfThem e ⟨2028, 1, 10⟩ = true := by decide

/-- [CC art. 910] «Termina el albaceazgo por la muerte, imposibilidad, renuncia o remoción del albacea, y por el lapso del término señalado por el testador, por la
    ley y, en su caso, por los interesados. La remoción deberá ser apreciada por el Juez.»
    [CC art. 911] «En los casos del artículo anterior, y en el de no haber el albacea aceptado el cargo, corresponderá a los herederos la ejecución de la voluntad del
    testador.» -/
def inOffice (accepted deadUnableOrGone : Bool) (ends today : Date) : Bool := accepted && !deadUnableOrGone && decide (today ≤ ends)

inductive CarriesOut where
  | executor | heirs
  deriving DecidableEq, Repr

def whoCarriesOut (executorInOffice : Bool) : CarriesOut := if executorInOffice then .executor else .heirs

/-! ## Accounts -/

inductive AccountsTo where
  | heirs | court
  deriving DecidableEq, Repr

/-- [CC art. 907] «Los albaceas deberán dar cuenta de su encargo a los herederos. Si hubieren sido nombrados no para entregar los bienes a herederos determinados,
    sino para darles la inversión o distribución que el testador hubiese dispuesto en los casos permitidos por derecho, rendirán sus cuentas al Juez.» -/
def accountsTo (forDistributionToNoFixedHeir : Bool) : AccountsTo := if forDistributionToNoFixedHeir then .court else .heirs

/-- Whether a clause that frees the executors from accounts is valid. [CC art. 907] «Toda disposición del testador contraria a este artículo será nula.» -/
def waiverOfAccountsValid : Bool := false

/-- What a testator can grant and what not: a fee and the power to delegate, yes; freedom from accounts, no. -/
theorem limits_of_the_testator : mayDelegate true = true ∧ 0 < feeOfEach (some 100) 1 ∧ waiverOfAccountsValid = false := by
  refine ⟨rfl, ?_, rfl⟩; decide +kernel

/-- Who decides in court proceedings about executors.
    [L:2015:15 art. 91] «Para los casos de renuncia del albacea a su cargo o de prórroga del plazo del albaceazgo.» «La decisión de estos expedientes corresponderá al
    Juez, salvo la resolución de los supuestos previstos en el número 1.º del apartado 1 de este artículo, que corresponderá al Secretario judicial.» «no será
    preceptiva la intervención de Abogado ni Procurador cuando la cuantía del haber hereditario sea inferior a 6.000 euros» -/
inductive Proceeding where
  | resignation | extension | removal | accounts | permissionToDispose
  deriving DecidableEq, Repr

def needsJudge : Proceeding → Bool
  | .resignation | .extension => false
  | _ => true

end SpanishLaw.Family.Executors
