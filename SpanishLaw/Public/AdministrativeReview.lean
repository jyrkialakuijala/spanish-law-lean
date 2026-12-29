import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money
import SpanishLaw.Public.AdministrativeActs

/-!
# Review of administrative acts: review ex officio, hierarchical, optional and extraordinary appeal

Which remedy lies, until when, and what silence on it means; how the administration may take back its own acts.

COVERS L:2015:39 106-126
LEFT OUT L:2015:39 111: which body of the State reviews whose acts
LEFT OUT L:2015:39 112: special procedures instead of an appeal, and tax claims, which have a law of their own
LEFT OUT L:2015:39 114: which bodies of the State end the administrative stage; an input here
LEFT OUT L:2015:39 115: contents of the appeal; a wrong name does no harm
LEFT OUT L:2015:39 120: several appeals on one act and a pending court case
-/

namespace SpanishLaw.Public.AdministrativeReview

open SpanishLaw.Core
open SpanishLaw.Public.AdministrativeActs (Defect Validity)

/-! ## Which remedy -/

inductive Remedy where
  /-- *Recurso de alzada*, to the superior. -/
  | hierarchical
  /-- *Recurso potestativo de reposición*, to the author. -/
  | optional
  /-- *Recurso extraordinario de revisión.* -/
  | extraordinary
  /-- Action before the administrative courts. -/
  | court
  deriving DecidableEq, Repr

/-- What is attacked. -/
inductive Target where
  | finalDecision
  /-- A step that decides the matter, stops the procedure, or causes defencelessness or irreparable harm. -/
  | qualifiedStep
  | otherStep
  | generalRegulation
  deriving DecidableEq, Repr

/-- Where an individual act stands. -/
structure State where
  /-- It ends the administrative stage (*pone fin a la vía administrativa*). -/
  endsStage : Bool
  /-- It is itself the decision on a hierarchical appeal, or its refusal by silence. -/
  decidedHierarchical : Bool
  /-- It is itself the decision on an optional appeal. -/
  decidedOptional : Bool
  /-- An optional appeal was filed and neither decided nor refused by silence. -/
  optionalPending : Bool
  /-- No ordinary appeal is possible any more. -/
  firm : Bool
  deriving DecidableEq, Repr

/-- Whether a target can be attacked within the administration at all.
    [L:2015:39 art. 112] «Contra las resoluciones y los actos de trámite, si estos últimos deciden directa o indirectamente el fondo del asunto, determinan la imposibilidad de continuar el
    procedimiento, producen indefensión o perjuicio irreparable a derechos e intereses legítimos, podrán interponerse por los interesados los
    recursos de alzada y potestativo de reposición, que cabrá fundar en cualquiera de los motivos de nulidad o anulabilidad previstos en los artículos 47
    y 48 de esta Ley. La oposición a los restantes actos de trámite podrá alegarse por los interesados para su consideración en la resolución que ponga
    fin al procedimiento.» «Contra las disposiciones administrativas de carácter general no cabrá recurso en vía administrativa.» -/
def Target.appealable : Target → Bool
  | .finalDecision | .qualifiedStep => true
  | .otherStep | .generalRegulation => false

/-- Whether a remedy is open, the time limit and the special grounds of the extraordinary one aside.
    [L:2015:39 art. 121] «cuando no pongan fin a la vía administrativa, podrán ser recurridos en alzada ante el órgano superior jerárquico del que los dictó»
    [L:2015:39 art. 122] «Contra la resolución de un recurso de alzada no cabrá ningún otro recurso administrativo, salvo el recurso extraordinario de revisión, en los casos establecidos en el
    artículo 125.1.»
    [L:2015:39 art. 123] «Los actos administrativos que pongan fin a la vía administrativa podrán ser recurridos potestativamente en reposición ante el mismo órgano que los hubiera dictado
    o ser impugnados directamente ante el orden jurisdiccional contencioso-administrativo. 2. No se podrá interponer recurso contencioso-administrativo hasta que
    sea resuelto expresamente o se haya producido la desestimación presunta del recurso de reposición interpuesto.»
    [L:2015:39 art. 124] «Contra la resolución de un recurso de reposición no podrá interponerse de nuevo dicho recurso.»
    [L:2015:39 art. 113] «Contra los actos firmes en vía administrativa, sólo procederá el recurso extraordinario de revisión cuando concurra alguna de las circunstancias previstas en el
    artículo 125.1.»
    [L:2015:39 art. 114] «Ponen fin a la vía administrativa: a) Las resoluciones de los recursos de alzada.» «c) Las resoluciones de los órganos administrativos que carezcan de superior jerárquico,
    salvo que una Ley establezca lo contrario.» -/
def Remedy.open (r : Remedy) (t : Target) (s : State) : Bool :=
  if t = .generalRegulation then r == .court else t.appealable && match r with
    | .hierarchical => !s.endsStage && !s.decidedHierarchical && !s.firm
    | .optional => (s.endsStage && !s.decidedHierarchical) && !s.decidedOptional && !s.optionalPending && !s.firm
    | .extraordinary => s.firm
    | .court => (s.endsStage || s.decidedHierarchical) && !s.optionalPending

/-- The hierarchical and the optional appeal are never open together. -/
theorem never_both (t : Target) (s : State) : (Remedy.hierarchical.open t s && Remedy.optional.open t s) = false := by
  cases t <;> cases h : s.endsStage <;> simp [Remedy.open, Target.appealable, h]

/-- While the optional appeal is pending the court is closed. -/
theorem court_waits (t : Target) (s : State) (k : t ≠ .generalRegulation) (h : s.optionalPending = true) : Remedy.court.open t s = false := by
  simp [Remedy.open, h, k]

/-- A regulation goes straight to the court: no appeal within the administration is ever open against it. -/
theorem regulation_only_in_court (r : Remedy) (s : State) : r.open .generalRegulation s = true ↔ r = .court := by simp [Remedy.open]

/-- After the decision on a hierarchical appeal there is no optional one, only the court. -/
theorem only_the_court_after_alzada (s : State) (h : s.decidedHierarchical = true) (k : s.optionalPending = false) :
    Remedy.hierarchical.open .finalDecision s = false ∧ Remedy.optional.open .finalDecision s = false ∧ Remedy.court.open .finalDecision s = true := by
  simp [Remedy.open, Target.appealable, h, k]

/-! ## Time limits -/

/-- What an ordinary appeal is directed at. -/
inductive Act where
  | express (notified : Date)
  /-- The effects of silence arose on that day. -/
  | silence (on : Date)
  deriving DecidableEq, Repr

/-- Last day of the hierarchical or optional appeal; `none`: no last day.
    [L:2015:39 art. 122] «El plazo para la interposición del recurso de alzada será de un mes, si el acto fuera expreso. Transcurrido dicho plazo sin haberse interpuesto el recurso, la
    resolución será firme a todos los efectos. Si el acto no fuera expreso el solicitante y otros posibles interesados podrán interponer recurso de alzada en
    cualquier momento a partir del día siguiente a aquel en que, de acuerdo con su normativa específica, se produzcan los efectos del silencio administrativo.»
    [L:2015:39 art. 124] «El plazo para la interposición del recurso de reposición será de un mes, si el acto fuera expreso. Transcurrido dicho plazo, únicamente podrá interponerse
    recurso contencioso-administrativo, sin perjuicio, en su caso, de la procedencia del recurso extraordinario de revisión.» «Si el acto no fuera expreso, el solicitante y
    otros posibles interesados podrán interponer recurso de reposición en cualquier momento a partir del día siguiente a aquel en que, de acuerdo con su normativa específica, se
    produzca el acto presunto.» -/
def lastDayOfAppeal (p : Place) : Act → Option Date
  | .express n => some (adminExpiry p n (.months 1))
  | .silence _ => none

/-- First day of an appeal against silence: the day after its effects. -/
def firstDayOfAppeal : Act → Date
  | .express n => n
  | .silence d => d.addDays 1

def appealInTime (p : Place) (a : Act) (filed : Date) : Bool :=
  decide (firstDayOfAppeal a ≤ filed) && match lastDayOfAppeal p a with
    | none => true
    | some l => decide (filed ≤ l)

/-- Who got no answer can appeal on any later day. -/
theorem silence_can_always_be_appealed (p : Place) (d f : Date) (h : d.addDays 1 ≤ f) : appealInTime p (.silence d) f = true := by
  simp [appealInTime, lastDayOfAppeal, firstDayOfAppeal, h]

/-- The month is not thirty days: notified on 13 July 2026, the last day is 13 August; notified on 31 January, the last day is Monday 2 March. -/
theorem month_cases : lastDayOfAppeal .plain (.express ⟨2026, 7, 13⟩) = some ⟨2026, 8, 13⟩ ∧
    lastDayOfAppeal .plain (.express ⟨2026, 1, 31⟩) = some ⟨2026, 3, 2⟩ := by decide

/-- Months that the administration has for each appeal, until notification. [L:2015:39 art. 122] «El plazo máximo para dictar y notificar la resolución será de tres meses. Transcurrido este plazo sin
    que recaiga resolución, se podrá entender desestimado el recurso, salvo en el supuesto previsto en el artículo 24.1, tercer párrafo.»
    [L:2015:39 art. 124] «El plazo máximo para dictar y notificar la resolución del recurso será de un mes.»
    [L:2015:39 art. 126] «Transcurrido el plazo de tres meses desde la interposición del recurso extraordinario de revisión sin haberse dictado y notificado la resolución, se entenderá
    desestimado, quedando expedita la vía jurisdiccional contencioso-administrativa.» -/
def Remedy.monthsToDecide : Remedy → Option Nat
  | .hierarchical | .extraordinary => some 3
  | .optional => some 1
  | .court => none

/-- Grounds of the extraordinary appeal. [L:2015:39 art. 125] «a) Que al dictarlos se hubiera incurrido en error de hecho, que resulte de los propios documentos incorporados al expediente. b) Que
    aparezcan documentos de valor esencial para la resolución del asunto que, aunque sean posteriores, evidencien el error de la resolución recurrida. c) Que en la
    resolución hayan influido esencialmente documentos o testimonios declarados falsos por sentencia judicial firme, anterior o posterior a aquella resolución. d)
    Que la resolución se hubiese dictado como consecuencia de prevaricación, cohecho, violencia, maquinación fraudulenta u otra conducta punible y se haya declarado
    así en virtud de sentencia judicial firme.» -/
inductive Ground where
  | errorOfFact (notified : Date)
  | newDocuments (known : Date)
  | falseEvidence (judgmentFinal : Date)
  | crime (judgmentFinal : Date)
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 125] «dentro del plazo de cuatro años siguientes a la fecha de la notificación de la resolución impugnada. En los demás casos, el plazo será de tres meses a contar desde el
    conocimiento de los documentos o desde que la sentencia judicial quedó firme» -/
def Ground.lastDay (p : Place) : Ground → Date
  | .errorOfFact n => adminExpiry p n (.years 4)
  | .newDocuments k => adminExpiry p k (.months 3)
  | .falseEvidence j | .crime j => adminExpiry p j (.months 3)

/-- An error of law opens no extraordinary appeal: none of the four grounds is one. A mistake in the reading of the statute must be raised within the month. -/
inductive Error where
  | ofLaw | ofFactInFile | ofFactOutsideFile
  deriving DecidableEq, Repr

def Error.isGround : Error → Bool
  | .ofFactInFile => true
  | _ => false

/-- Whether an extraordinary appeal may be refused at once, with reasons and without the opinion of the Council of State.
    [L:2015:39 art. 126] «cuando el mismo no se funde en alguna de las causas previstas en el apartado 1 del artículo anterior o en el supuesto de que se hubiesen desestimado en cuanto al
    fondo otros recursos sustancialmente iguales» Otherwise the body decides «no sólo sobre la procedencia del recurso, sino también, en su caso, sobre el fondo de la cuestión». -/
def extraordinaryRefusedAtOnce (onOneOfTheGrounds sameRefusedOnTheMerits : Bool) : Bool := !onOneOfTheGrounds || sameRefusedOnTheMerits

/-! ## Conduct of the appeal -/

/-- [L:2015:39 art. 116] «a) Ser incompetente el órgano administrativo, cuando el competente perteneciera a otra Administración Pública. El recurso deberá remitirse al órgano competente»
    «b) Carecer de legitimación el recurrente. c) Tratarse de un acto no susceptible de recurso. d) Haber transcurrido el plazo para la interposición del recurso. e) Carecer
    el recurso manifiestamente de fundamento.»
    [L:2015:39 art. 115] «El error o la ausencia de la calificación del recurso por parte del recurrente no será obstáculo para su tramitación, siempre que se deduzca su verdadero carácter.» -/
structure Filing where
  otherAdministration : Bool
  standing : Bool
  target : Target
  inTime : Bool
  manifestlyUnfounded : Bool
  /-- The writing has the wrong name or none, but its nature can be told. -/
  wrongName : Bool
  deriving DecidableEq, Repr

def Filing.admissible (f : Filing) : Bool :=
  !f.otherAdministration && f.standing && f.target.appealable && f.inTime && !f.manifestlyUnfounded

theorem name_does_not_matter (f : Filing) (b : Bool) : ({ f with wrongName := b }).admissible = f.admissible := rfl

/-- Whether the author of a defect may rely on it. [L:2015:39 art. 115] «Los vicios y defectos que hagan anulable un acto no podrán ser alegados por quienes los hubieren causado.» Nullity may be
    pleaded by anybody with standing. -/
def mayPlead (d : Defect) (causedIt : Bool) : Bool := !(d.effect == .voidable && causedIt)

/-- Whether the act is suspended while the appeal is pending, seen from `today`. `asked`: entry of the request in the register of the competent body; `answer`: the express decision and
    its day of notification. `automatic`: a provision orders suspension by the appeal itself.
    [L:2015:39 art. 117] «La interposición de cualquier recurso, excepto en los casos en que una disposición establezca lo contrario, no suspenderá la ejecución del acto impugnado.» «No obstante lo
    dispuesto en el apartado anterior, el órgano a quien competa resolver el recurso, previa ponderación, suficientemente razonada» «podrá suspender, de oficio o a solicitud del
    recurrente, la ejecución del acto impugnado» «a) Que la ejecución pudiera causar perjuicios de imposible o difícil reparación. b) Que la impugnación se fundamente en
    alguna de las causas de nulidad de pleno derecho previstas en el artículo 47.1 de esta Ley. 3. La ejecución del acto impugnado se entenderá suspendida si transcurrido un
    mes desde que la solicitud de suspensión haya tenido entrada en el registro electrónico de la Administración u Organismo competente para decidir sobre la misma, el órgano a
    quien competa resolver el recurso no ha dictado y notificado resolución expresa al respecto. En estos casos, no será de aplicación lo establecido en el artículo 21.4
    segundo párrafo, de esta Ley.»
    `asked = none`: a suspension that the body orders of its own motion. Reading adopted: a refusal notified after the month does not lift the suspension that silence brought.
    Not modelled: a suspension that needs security has effect only once it is given. -/
def suspended (p : Place) (automatic : Bool) (asked : Option Date) (answer : Option (Date × Bool)) (today : Date) : Bool :=
  automatic || match asked, answer with
    | none, none => false
    | none, some (n, granted) => decide (n ≤ today) && granted
    | some a, none => decide (adminExpiry p a (.months 1) < today)
    | some a, some (n, granted) => if n ≤ adminExpiry p a (.months 1) then decide (n ≤ today) && granted else decide (adminExpiry p a (.months 1) < today)

/-- The body may suspend without any request. -/
theorem suspension_of_own_motion (p : Place) (n t : Date) (h : n ≤ t) : suspended p false none (some (n, true)) t = true := by simp [suspended, h]

/-- Here silence helps the appellant: a month without an answer to the request suspends the act, although silence on the appeal itself refuses it. -/
theorem silence_on_suspension_grants (p : Place) (a t : Date) (h : adminExpiry p a (.months 1) < t) : suspended p false (some a) none t = true := by
  simp [suspended, h]

/-- The appeal alone suspends nothing. -/
theorem appeal_alone_does_not_suspend (p : Place) (t : Date) : suspended p false none none t = false := rfl

/-- Whether new facts or documents of the appellant are heard. [L:2015:39 art. 118] «No se tendrán en cuenta en la resolución de los recursos, hechos, documentos o alegaciones del recurrente, cuando
    habiendo podido aportarlos en el trámite de alegaciones no lo haya hecho.» Other parties get between ten and fifteen working days: «en un plazo no inferior a diez días ni
    superior a quince» -/
def newFactsHeard (couldHaveBroughtBefore : Bool) : Bool := !couldHaveBroughtBefore

/-- Whether the decision on the appeal may leave the appellant with `after` where the act gave `before` (a burden, as a fine in cents).
    [L:2015:39 art. 119] «El órgano que resuelva el recurso decidirá cuantas cuestiones, tanto de forma como de fondo, plantee el procedimiento, hayan sido o no alegadas por los interesados. En este
    último caso se les oirá previamente. No obstante, la resolución será congruente con las peticiones formuladas por el recurrente, sin que en ningún caso pueda agravarse su situación
    inicial.» «Cuando existiendo vicio de forma no se estime procedente resolver sobre el fondo se ordenará la retroacción del procedimiento al momento en el que el vicio fue
    cometido, sin perjuicio de que eventualmente pueda acordarse la convalidación de actuaciones» -/
def outcomeLawful (before after : NatCents) : Prop := after ≤ before

/-! ## The administration takes its acts back -/

/-- How an act that favours or burdens somebody may be taken back. -/
inductive TakingBack where
  /-- *Revisión de oficio.* -/
  | declareNull
  /-- *Declaración de lesividad* and then an action in court. -/
  | declareHarmful
  /-- *Revocación.* -/
  | revoke
  /-- Correction of a clerical, factual or arithmetical error. -/
  | correctError
  deriving DecidableEq, Repr

/-- The act and its circumstances. -/
structure Reviewed where
  validity : Validity
  favourable : Bool
  decided : Date
  /-- The time for appeals has passed or the act ended the administrative stage. -/
  finalInAdministration : Bool
  /-- *Dictamen favorable* of the Council of State or of the regional body. -/
  favourableOpinion : Bool
  partiesHeard : Bool
  /-- Limitation, for a burdensome act. -/
  limitationPassed : Bool
  /-- The revocation would be a forbidden dispensation, or against equality, the public interest or the law. -/
  revocationUnlawful : Bool
  /-- [L:2015:39 art. 110] «cuando por prescripción de acciones, por el tiempo transcurrido o por otras circunstancias, su ejercicio resulte contrario a la equidad, a la buena fe, al derecho de los
      particulares o a las leyes» -/
  inequitable : Finding
  deriving DecidableEq, Repr

/-- Whether the way is open on day `on`; `none`: the limits of art. 110 are not assessed.
    [L:2015:39 art. 106] «Las Administraciones Públicas, en cualquier momento, por iniciativa propia o a solicitud de interesado, y previo dictamen favorable del Consejo de Estado u órgano consultivo
    equivalente de la Comunidad Autónoma, si lo hubiere, declararán de oficio la nulidad de los actos administrativos que hayan puesto fin a la vía administrativa o que no hayan sido
    recurridos en plazo, en los supuestos previstos en el artículo 47.1.»
    [L:2015:39 art. 107] «podrán impugnar ante el orden jurisdiccional contencioso-administrativo los actos favorables para los interesados que sean anulables conforme a lo dispuesto en el artículo 48,
    previa su declaración de lesividad para el interés público. 2. La declaración de lesividad no podrá adoptarse una vez transcurridos cuatro años desde que se dictó el acto
    administrativo y exigirá la previa audiencia de cuantos aparezcan como interesados» «Sin perjuicio de su examen como presupuesto procesal de admisibilidad»
    [L:2015:39 art. 109] «podrán revocar, mientras no haya transcurrido el plazo de prescripción, sus actos de gravamen o desfavorables, siempre que tal revocación no constituya dispensa o exención no
    permitida por las leyes, ni sea contraria al principio de igualdad, al interés público o al ordenamiento jurídico» «rectificar en cualquier momento, de oficio o a instancia de los
    interesados, los errores materiales, de hecho o aritméticos existentes en sus actos»
    `clericalError`: what is corrected is such an error. -/
def TakingBack.open (w : TakingBack) (a : Reviewed) (clericalError : Bool) (on : Date) : Option Bool :=
  a.inequitable.decide false <| match w with
    | .declareNull => a.validity == .null && a.finalInAdministration && a.favourableOpinion
    | .declareHarmful => a.validity == .voidable && a.favourable && a.partiesHeard && decide (on ≤ a.decided.addYears 4)
    | .revoke => !a.favourable && !a.limitationPassed && !a.revocationUnlawful
    | .correctError => clericalError

/-- A valid act that favours somebody cannot be taken back by any of the ways, but for the correction of an error. -/
theorem favourable_valid_act_stands (w : TakingBack) (a : Reviewed) (d : Date) (v : a.validity = .valid) (f : a.favourable = true) :
    w.open a false d ≠ some true := by
  cases w <;> cases h : a.inequitable <;> simp [TakingBack.open, Finding.decide, h, v, f]

/-- A voidable grant is safe after four years. -/
theorem voidable_grant_safe_after_four_years (w : TakingBack) (a : Reviewed) (d : Date) (v : a.validity = .voidable) (f : a.favourable = true)
    (h : ¬ d ≤ a.decided.addYears 4) : w.open a false d ≠ some true := by
  cases w <;> cases k : a.inequitable <;> simp [TakingBack.open, Finding.decide, k, v, f, h]

/-- End of a procedure of review after six months. [L:2015:39 art. 106] «Cuando el procedimiento se hubiera iniciado de oficio, el transcurso del plazo de seis meses desde su inicio sin dictarse resolución producirá la
    caducidad del mismo. Si el procedimiento se hubiera iniciado a solicitud de interesado, se podrá entender la misma desestimada por silencio administrativo.» «sin perjuicio de que,
    tratándose de una disposición, subsistan los actos firmes dictados en aplicación de la misma»
    [L:2015:39 art. 107] «Transcurrido el plazo de seis meses desde la iniciación del procedimiento sin que se hubiera declarado la lesividad, se producirá la caducidad del mismo.» -/
inductive AfterSixMonths where
  | lapsed | refused
  deriving DecidableEq, Repr

def afterSixMonths (onRequest : Bool) : AfterSixMonths := if onRequest then .refused else .lapsed

/-- Whether a request for review may be refused without the opinion of the Council of State.
    [L:2015:39 art. 106] «cuando las mismas no se basen en alguna de las causas de nulidad del artículo 47.1 o carezcan manifiestamente de fundamento, así como en el supuesto de que se hubieran desestimado
    en cuanto al fondo otras solicitudes sustancialmente iguales» -/
def refusedAtOnce (groundOfNullity manifestlyUnfounded sameRefusedBefore : Bool) : Bool := !groundOfNullity || manifestlyUnfounded || sameRefusedBefore

/-- During the review the act may be suspended. [L:2015:39 art. 108] «podrá suspender la ejecución del acto, cuando ésta pudiera causar perjuicios de imposible o difícil reparación» -/
def reviewSuspends (irreparableHarm : Finding) : Option Bool := irreparableHarm.decide true false

/-- The person burdened by a null act may ask for its review at any time, but the person burdened by an act that is only voidable has no way back after the month: the
    administration may still revoke it, and no article gives a right to ask. -/
theorem ground_decides_between_ever_and_a_month (a : Reviewed) (d : Date) (v : a.validity = .voidable) (o : a.favourable = false) :
    TakingBack.declareNull.open a false d ≠ some true ∧ TakingBack.declareHarmful.open a false d ≠ some true := by
  cases k : a.inequitable <;> simp [TakingBack.open, Finding.decide, k, v, o]

end SpanishLaw.Public.AdministrativeReview
