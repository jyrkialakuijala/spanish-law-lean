import SpanishLaw.Core.Days
import SpanishLaw.Core.OpenTexture

/-!
# Administrative acts: reasons, effect, nullity, cure, enforcement

When an act has effect, which defects make it null, voidable or merely irregular, what can be cured, and how it is enforced.

COVERS L:2015:39 34-39, 47-52, 97-105
LEFT OUT L:2015:39 34: competence and purpose of the act, the general clause behind the defects of articles 47 and 48
LEFT OUT L:2015:39 36: written form; an oral act is a defect of form
LEFT OUT L:2015:39 39: the request to another administration to annul its act, a case of suspension in `Public/AdministrativeProcedure.lean`
LEFT OUT L:2015:39 98: means of payment
LEFT OUT L:2015:39 101: the collection procedure has rules of its own
-/

namespace SpanishLaw.Public.AdministrativeActs

open SpanishLaw.Core

/-! ## Defects -/

/-- What is wrong with an individual act. -/
inductive Defect where
  /-- [L:2015:39 art. 47] «a) Los que lesionen los derechos y libertades susceptibles de amparo constitucional.» -/
  | protectedRight
  /-- [L:2015:39 art. 47] «b) Los dictados por órgano manifiestamente incompetente por razón de la materia o del territorio.» -/
  | manifestIncompetence
  /-- [L:2015:39 art. 47] «c) Los que tengan un contenido imposible.» -/
  | impossible
  /-- [L:2015:39 art. 47] «d) Los que sean constitutivos de infracción penal o se dicten como consecuencia de ésta.» -/
  | crime
  /-- [L:2015:39 art. 47] «e) Los dictados prescindiendo total y absolutamente del procedimiento legalmente establecido» -/
  | noProcedureAtAll
  /-- [L:2015:39 art. 47] «o de las normas que contienen las reglas esenciales para la formación de la voluntad de los órganos colegiados» -/
  | collegiateRules
  /-- [L:2015:39 art. 47] «f) Los actos expresos o presuntos contrarios al ordenamiento jurídico por los que se adquieren facultades o derechos cuando se carezca de los
      requisitos esenciales para su adquisición.» -/
  | rightWithoutEssentialRequirement
  /-- [L:2015:39 art. 47] «g) Cualquier otro que se establezca expresamente en una disposición con rango de Ley.» -/
  | nullByStatute
  /-- An individual decision against a regulation, art. 37. -/
  | againstRegulation
  /-- An individual decision against a statute, without any of the grounds above. -/
  | againstStatute
  /-- Lack of competence that is not manifest, or is one of rank only. -/
  | otherIncompetence
  | misuseOfPower
  | missingAuthorisation
  /-- A defect of form or of a step. `defeats`: the act cannot reach its end, or a party could not defend itself. -/
  | form (defeats : Bool)
  /-- Done after its time. `essential`: the nature of the time limit demands it. -/
  | late (essential : Bool)
  deriving DecidableEq, Repr

inductive Validity where
  /-- *Nulo de pleno derecho.* -/
  | null
  /-- *Anulable.* -/
  | voidable
  /-- A defect without effect on validity. -/
  | valid
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 47] «Los actos de las Administraciones Públicas son nulos de pleno derecho en los casos siguientes: a) Los que lesionen los derechos y libertades
    susceptibles de amparo constitucional. b) Los dictados por órgano manifiestamente incompetente por razón de la materia o del territorio. c) Los
    que tengan un contenido imposible. d) Los que sean constitutivos de infracción penal o se dicten como consecuencia de ésta.» and the further cases
    named at each defect.
    [L:2015:39 art. 37] «no podrán vulnerar lo establecido en una disposición de carácter general, aunque aquéllas procedan de un órgano de igual o superior
    jerarquía al que dictó la disposición general» «Son nulas las resoluciones administrativas que vulneren lo establecido en una disposición reglamentaria, así como aquellas que incurran en
    alguna de las causas recogidas en el artículo 47.»
    [L:2015:39 art. 48] «Son anulables los actos de la Administración que incurran en cualquier infracción del ordenamiento jurídico, incluso la desviación de poder. 2. No
    obstante, el defecto de forma sólo determinará la anulabilidad cuando el acto carezca de los requisitos formales indispensables para alcanzar su
    fin o dé lugar a la indefensión de los interesados. 3. La realización de actuaciones administrativas fuera del tiempo establecido para ellas sólo
    implicará la anulabilidad del acto cuando así lo imponga la naturaleza del término o plazo.» -/
def Defect.effect : Defect → Validity
  | .protectedRight | .manifestIncompetence | .impossible | .crime | .noProcedureAtAll | .collegiateRules
  | .rightWithoutEssentialRequirement | .nullByStatute | .againstRegulation => .null
  | .againstStatute | .otherIncompetence | .misuseOfPower | .missingAuthorisation => .voidable
  | .form d => if d then .voidable else .valid
  | .late e => if e then .voidable else .valid

/-- FINDING: a decision against a mere regulation is null by art. 37, while the same decision against a statute, a norm of higher rank, is only voidable by art. 48
    unless one of the grounds of art. 47 is met. The breach of the lower norm weighs more than that of the higher one. -/
theorem regulation_better_protected_than_statute : Defect.effect .againstRegulation = .null ∧ Defect.effect .againstStatute = .voidable := ⟨rfl, rfl⟩

/-- A mere fault of form, or a decision that comes late, leaves the act valid. -/
theorem harmless_defects : Defect.effect (.form false) = .valid ∧ Defect.effect (.late false) = .valid := ⟨rfl, rfl⟩

def Validity.gravity : Validity → Nat
  | .valid => 0
  | .voidable => 1
  | .null => 2

/-- Validity of an act with several defects: the gravest counts. -/
def validity : List Defect → Validity
  | [] => .valid
  | d :: ds => if (validity ds).gravity ≤ d.effect.gravity then d.effect else validity ds

/-- One ground of nullity is enough, whatever else is right. -/
theorem one_ground_suffices (l : List Defect) (d : Defect) (h : d ∈ l) (k : d.effect = .null) : validity l = .null := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [validity]
    rcases List.mem_cons.mp h with e | e
    · subst e
      rw [k]
      have : (validity t).gravity ≤ Validity.gravity .null := by cases validity t <;> decide
      simp [this]
    · rw [ih e]
      cases a.effect <;> simp [Validity.gravity]

/-- What a general regulation of the administration may not do; there is no mere voidability of regulations.
    [L:2015:39 art. 47] «También serán nulas de pleno derecho las disposiciones administrativas que vulneren la Constitución, las leyes u otras disposiciones administrativas de rango
    superior, las que regulen materias reservadas a la Ley, y las que establezcan la retroactividad de disposiciones sancionadoras no favorables o
    restrictivas de derechos individuales.» -/
def regulationNull (againstHigherNorm matterReservedToStatute retroactiveUnfavourable : Bool) : Bool :=
  againstHigherNorm || matterReservedToStatute || retroactiveUnfavourable

/-! ## Extent and cure -/

/-- Whether the invalidity of one part reaches the rest. [L:2015:39 art. 49] «La nulidad o anulabilidad en parte del acto administrativo no implicará la de las partes del mismo
    independientes de aquélla, salvo que la parte viciada sea de tal importancia que sin ella el acto administrativo no hubiera sido dictado.» -/
def restFalls (independent decisive : Bool) : Bool := !independent || decisive

/-- Later acts of the procedure fall only if they depend on the invalid one. [L:2015:39 art. 49] «La nulidad o anulabilidad de un acto no implicará la de los sucesivos en el
    procedimiento que sean independientes del primero.»
    [L:2015:39 art. 51] «dispondrá siempre la conservación de aquellos actos y trámites cuyo contenido se hubiera mantenido igual de no haberse cometido la infracción» -/
def laterActFalls (independent sameContentAnyway : Bool) : Bool := !independent && !sameContentAnyway

/-- An act that lives on as another. [L:2015:39 art. 50] «Los actos nulos o anulables que, sin embargo, contengan los elementos constitutivos de otro distinto producirán los efectos
    de éste.» -/
def converts (hasElementsOfOtherAct : Bool) : Bool := hasElementsOfOtherAct

/-- Who cures. -/
inductive Curer where
  | sameBody
  /-- The competent body, superior in rank to the author. -/
  | competentSuperior
  /-- The competent body, not superior in rank. -/
  | competentOther
  /-- The body whose authorisation was missing. -/
  | authorisingBody
  deriving DecidableEq, Repr

/-- Whether a defect may be cured. Reading adopted: for defects other than lack of competence or of an authorisation the article names nobody; the author and the competent superior
    are taken as able. [L:2015:39 art. 52] «La Administración podrá convalidar los actos anulables, subsanando los vicios de que adolezcan.» «Si el vicio consistiera en
    incompetencia no determinante de nulidad, la convalidación podrá realizarse por el órgano competente cuando sea superior jerárquico del que dictó el
    acto viciado. 4. Si el vicio consistiese en la falta de alguna autorización, podrá ser convalidado el acto mediante el otorgamiento de la misma por el
    órgano competente.» -/
def curable (d : Defect) (c : Curer) : Bool :=
  d.effect == .voidable && match d with
    | .otherIncompetence => c == .competentSuperior
    | .missingAuthorisation => c == .authorisingBody
    | _ => c == .sameBody || c == .competentSuperior

/-- A null act cannot be cured by anybody. -/
theorem null_never_cured (d : Defect) (c : Curer) (h : d.effect = .null) : curable d c = false := by simp [curable, h]

/-- Day from which the cured act has effect. `backdated`: retroactive effect was given under art. 39.
    [L:2015:39 art. 52] «El acto de convalidación producirá efecto desde su fecha, salvo lo dispuesto en el artículo 39.3 para la retroactividad de los actos administrativos.» -/
def curedFrom (cured original : Date) (backdated : Bool) : Date := if backdated then original else cured

/-! ## Effect and reasons -/

/-- Day from which an act has effect; `none`: not yet. `ownDay`: the act says another day; `waitsFor`: content or law makes it wait for notification, publication or
    approval, and that day, if it has come.
    [L:2015:39 art. 39] «Los actos de las Administraciones Públicas sujetos al Derecho Administrativo se presumirán válidos y producirán efectos desde la fecha en que se dicten, salvo
    que en ellos se disponga otra cosa. 2. La eficacia quedará demorada cuando así lo exija el contenido del acto o esté supeditada a su notificación,
    publicación o aprobación superior.» An act that waits and names a later day has effect from the later of the two. -/
def effectFrom (decided : Date) (ownDay : Option Date) (waitsFor : Option (Option Date)) : Option Date :=
  match waitsFor with
  | some w => w.map fun d => (ownDay.map (Date.max d)).getD d
  | none => some (ownDay.getD decided)

/-- An order of 1 June 2026 that shall hold from 1 September, notified on 5 June, holds from 1 September; notified on 10 September, from that day. -/
theorem later_of_notice_and_own_day :
    effectFrom ⟨2026, 6, 1⟩ (some ⟨2026, 9, 1⟩) (some (some ⟨2026, 6, 5⟩)) = some ⟨2026, 9, 1⟩ ∧
    effectFrom ⟨2026, 6, 1⟩ (some ⟨2026, 9, 1⟩) (some (some ⟨2026, 9, 10⟩)) = some ⟨2026, 9, 10⟩ := by decide

/-- Whether an act may have effect back to an earlier day. [L:2015:39 art. 39] «Excepcionalmente, podrá otorgarse eficacia retroactiva a los actos cuando se dicten en sustitución de actos anulados,
    así como cuando produzcan efectos favorables al interesado, siempre que los supuestos de hecho necesarios existieran ya en la fecha a que se
    retrotraiga la eficacia del acto y ésta no lesione derechos o intereses legítimos de otras personas.» Reading adopted: the two conditions apply to both cases. -/
def mayBackdate (replacesAnnulled favourable factsExisted harmsOthers : Bool) : Bool :=
  (replacesAnnulled || favourable) && factsExisted && !harmsOthers

/-- A burden cannot be backdated, unless the act takes the place of an annulled one. -/
theorem no_backdated_burden (f h : Bool) : mayBackdate false false f h = false := by simp [mayBackdate]

/-- Acts that must state facts and legal grounds. [L:2015:39 art. 35] «Serán motivados, con sucinta referencia de hechos y fundamentos de derecho: a) Los actos que limiten derechos
    subjetivos o intereses legítimos. b) Los actos que resuelvan procedimientos de revisión de oficio de disposiciones o actos administrativos, recursos
    administrativos y procedimientos de arbitraje y los que declaren su inadmisión. c) Los actos que se separen del criterio seguido en actuaciones
    precedentes o del dictamen de órganos consultivos. d) Los acuerdos de suspensión de actos, cualquiera que sea el motivo de ésta, así como la adopción
    de medidas provisionales previstas en el artículo 56. e) Los acuerdos de aplicación de la tramitación de urgencia, de ampliación de plazos y de
    realización de actuaciones complementarias. f) Los actos que rechacen pruebas propuestas por los interesados.» «g) Los actos que
    acuerden la terminación del procedimiento por la imposibilidad material de continuarlo por causas sobrevenidas, así como los que acuerden el desistimiento por la
    Administración en procedimientos iniciados de oficio.» «h) Las propuestas de resolución en los
    procedimientos de carácter sancionador, así como los actos que resuelvan procedimientos de carácter sancionador o de responsabilidad patrimonial. i)
    Los actos que se dicten en el ejercicio de potestades discrecionales, así como los que deban serlo en virtud de disposición legal o reglamentaria expresa.»
    For the end of a selective or competitive procedure the reasons follow the rules of its call, «debiendo, en todo caso, quedar acreditados en el procedimiento los fundamentos de la
    resolución que se adopte». -/
inductive Kind where
  | limitsRights | decidesReviewOrAppeal | departsFromPractice | suspensionOrProvisional | urgencyOrExtension | refusesEvidence
  | endsForImpossibilityOrWithdrawal | sanctionOrLiability | discretionary | reasonsPrescribed
  /-- A bound decision that gives what was asked. -/
  | plainGrant
  deriving DecidableEq, Repr

def Kind.needsReasons : Kind → Bool
  | .plainGrant => false
  | _ => true

/-- The refusal of an application without reasons. The article does not say which defect that is; as a defect of form it leads to annulment when the person could not defend
    itself. -/
def missingReasons (k : Kind) (stated defenceImpaired : Bool) : Option Defect :=
  if k.needsReasons && !stated then some (.form defenceImpaired) else none

/-! ## Enforcement -/

/-- What stands in the way of immediate enforcement. [L:2015:39 art. 98] «Los actos de las Administraciones Públicas sujetos al Derecho Administrativo serán inmediatamente ejecutivos, salvo que:
    a) Se produzca la suspensión de la ejecución del acto. b) Se trate de una resolución de un procedimiento de naturaleza sancionadora contra la que quepa
    algún recurso en vía administrativa, incluido el potestativo de reposición. c) Una disposición establezca lo contrario. d) Se necesite aprobación o
    autorización superior.»
    [L:2015:39 art. 38] «serán ejecutivos con arreglo a lo dispuesto en esta Ley» -/
structure Enforceability where
  suspended : Bool
  sanction : Bool
  /-- An appeal within the administration, the optional one included, is still open or pending. -/
  administrativeAppealOpen : Bool
  otherProvision : Bool
  needsApproval : Bool
  deriving DecidableEq, Repr

def Enforceability.immediate (e : Enforceability) : Bool :=
  !e.suspended && !(e.sanction && e.administrativeAppealOpen) && !e.otherProvision && !e.needsApproval

/-- An open appeal holds up a fine and nothing else. -/
theorem appeal_holds_up_only_sanctions :
    Enforceability.immediate ⟨false, true, true, false, false⟩ = false ∧ Enforceability.immediate ⟨false, false, true, false, false⟩ = true := by decide

/-- What the act demands. -/
inductive Duty where
  | money
  /-- Something that another could do. -/
  | replaceable
  /-- A personal act to do. -/
  | personalToDo
  /-- A personal duty not to do or to bear something. -/
  | personalToBear
  deriving DecidableEq, Repr

inductive Means where
  /-- *Apremio sobre el patrimonio.* -/
  | seizure
  /-- *Ejecución subsidiaria*, at the cost of the obliged person. -/
  | substitution
  /-- *Multa coercitiva.* -/
  | periodicFine
  /-- *Compulsión sobre las personas.* -/
  | directForce
  deriving DecidableEq, Repr

/-- Whether a means fits the duty. `statute`: a law authorises it expressly for the case.
    [L:2015:39 art. 101] «Si en virtud de acto administrativo hubiera de satisfacerse cantidad líquida se seguirá el procedimiento previsto en las normas reguladoras del procedimiento de
    apremio.»
    [L:2015:39 art. 102] «cuando se trate de actos que por no ser personalísimos puedan ser realizados por sujeto distinto del obligado»
    [L:2015:39 art. 103] «Cuando así lo autoricen las Leyes, y en la forma y cuantía que éstas determinen» «a) Actos personalísimos en que no proceda la compulsión directa sobre la persona del
    obligado. b) Actos en que, procediendo la compulsión, la Administración no la estimara conveniente. c) Actos cuya ejecución pueda el obligado encargar a
    otra persona.» «La multa coercitiva es independiente de las sanciones que puedan imponerse con tal carácter y compatible con ellas.»
    [L:2015:39 art. 104] «Los actos administrativos que impongan una obligación personalísima de no hacer o soportar podrán ser ejecutados por compulsión directa sobre las personas en los
    casos en que la ley expresamente lo autorice» -/
def Means.fits (m : Means) (d : Duty) (statute : Bool) : Bool :=
  match m, d with
  | .seizure, .money => true
  | .substitution, .replaceable => true
  | .periodicFine, .replaceable | .periodicFine, .personalToDo | .periodicFine, .personalToBear => statute
  | .directForce, .personalToBear => statute
  | _, _ => false

/-- Whether an act may put a duty to pay on somebody. `byStatute`: the duty is laid down in accordance with a norm that has the rank of law.
    [L:2015:39 art. 101] «En cualquier caso no podrá imponerse a los administrados una obligación pecuniaria que no estuviese establecida con arreglo a una norma de rango legal.» -/
def dutyToPayLawful (byStatute : Bool) : Bool := byStatute

/-- Without a statute no fine to compel and no force on persons. -/
theorem force_and_fines_need_a_statute (d : Duty) : Means.fits .periodicFine d false = false ∧ Means.fits .directForce d false = false := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- A personal duty to do something can never be forced; what remains is damages. [L:2015:39 art. 104] «Si, tratándose de obligaciones personalísimas de hacer, no se realizase la prestación, el obligado
    deberá resarcir los daños y perjuicios» -/
theorem nobody_forced_to_act (s : Bool) : Means.fits .directForce .personalToDo s = false := by cases s <;> rfl

/-- Whether forced enforcement of an act is lawful. `warned`: *apercibimiento*. `home`: a dwelling or another closed place must be entered; `consentOrCourt`: its holder agrees
    or a court has allowed it. `judicialMatter`: the Constitution or the law asks for a court.
    [L:2015:39 art. 97] «no iniciarán ninguna actuación material de ejecución de resoluciones que limite derechos de los particulares sin que previamente haya sido adoptada la resolución que le
    sirva de fundamento jurídico»
    [L:2015:39 art. 99] «podrán proceder, previo apercibimiento, a la ejecución forzosa de los actos administrativos, salvo en los supuestos en que se suspenda la ejecución de acuerdo con la
    Ley, o cuando la Constitución o la Ley exijan la intervención de un órgano judicial»
    [L:2015:39 art. 100] «Si fuese necesario entrar en el domicilio del afectado o en los restantes lugares que requieran la autorización de su titular, las Administraciones Públicas deberán obtener
    el consentimiento del mismo o, en su defecto, la oportuna autorización judicial.»
    Among several fitting means «se elegirá el menos restrictivo de la libertad individual»: that choice is not computed. -/
def enforcementLawful (decisionTaken notified warned : Bool) (e : Enforceability) (judicialMatter fits home consentOrCourt : Bool) : Bool :=
  decisionTaken && notified && warned && e.immediate && !judicialMatter && fits && (!home || consentOrCourt)

theorem no_enforcement_without_warning (d n j f h c : Bool) (e : Enforceability) : enforcementLawful d n false e j f h c = false := by
  simp [enforcementLawful]

/-- Whether an action for possession lies against the administration. [L:2015:39 art. 105] «No se admitirán a trámite acciones posesorias contra las actuaciones de los órganos administrativos realizadas en
    materia de su competencia y de acuerdo con el procedimiento legalmente establecido.» -/
def possessoryActionBarred (competent byProcedure : Bool) : Bool := competent && byProcedure

end SpanishLaw.Public.AdministrativeActs
