import SpanishLaw.Core.Days
import SpanishLaw.Core.OpenTexture

/-!
# Foreign judgments and lawsuits abroad

When a foreign judgment or deed has effect in Spain, on which grounds it is refused, the court and the days, and what a lawsuit already pending abroad does. This act comes last: regulations of the Union, treaties and special acts go before it.

COVERS L:2015:29 1-3, 37-61, da-1, dt-unica
LEFT OUT L:2015:29 1, 3: subject; refusal of cooperation to a state by decree
LEFT OUT L:2015:29 38, 40, 42, 43, 45, 49, 51, 53: procedure of the plea; related claims; name and definitions; judgments open to change; recognition in part; enforcement of settlements; legal aid
LEFT OUT L:2015:29 54, 55: papers of the claim; suspension of the enforcement on appeal
LEFT OUT L:2015:29 57, 58, 61: adaptation of unknown institutions; registers
LEFT OUT L:2015:29 39: when a stayed case is taken up again
LEFT OUT L:2000:1 477: conditions of cassation in other matters
LEFT OUT L:2015:29 59: how the registrar notifies and what the parties can do
-/

namespace SpanishLaw.Public.ForeignJudgments

open SpanishLaw.Core

/-- Order of the sources.
    [L:2015:29 art. 2] «Las normas de la Unión Europea y los tratados internacionales en los que España sea parte.» «Las normas especiales del Derecho
    interno.» «Subsidiariamente, por la presente ley.» [L:2015:29 art. da-1] «El artículo 46 de la Ley 60/2003, de 23 de diciembre, de Arbitraje.» -/
inductive Source where
  | unionOrTreaty
  | specialAct
  | thisAct
  deriving DecidableEq, Repr

def source (unionOrTreatyRule specialRule : Bool) : Source := if unionOrTreatyRule then .unionOrTreaty else if specialRule then .specialAct else .thisAct

/-- A judgment in a matter that a regulation of the Union governs never reaches these rules. -/
theorem union_first (s : Bool) : source true s = .unionOrTreaty := rfl

/-! ## Recognition -/

/-- What is brought.
    [L:2015:29 art. 41] «las resoluciones extranjeras firmes recaídas en un procedimiento contencioso» «las resoluciones extranjeras definitivas adoptadas en el
    marco de un procedimiento de jurisdicción voluntaria» «Sólo serán susceptibles de reconocimiento y ejecución las medidas cautelares y provisionales, cuando
    su denegación suponga una vulneración de la tutela judicial efectiva, y siempre que se hubieran adoptado previa audiencia de la parte contraria.» -/
inductive Decision where
  | contentious (final : Bool)
  | voluntary (definitive : Bool)
  | interimMeasure (refusalWouldDenyProtection otherSideHeard : Bool)
  deriving DecidableEq, Repr

def Decision.eligible : Decision → Bool
  | .contentious f => f
  | .voluntary d => d
  | .interimMeasure n h => n && h

/-- An order made abroad without hearing the other side is never recognised under this act. -/
theorem ex_parte_order (n : Bool) : (Decision.interimMeasure n false).eligible = false := by cases n <;> rfl

/-- Judgment that cannot stand together with the foreign one, both between the same interests. -/
structure Rival where
  inSpain : Bool
  given : Date
  /-- For one of another state: it meets the conditions for recognition here. -/
  recognisable : Bool
  deriving DecidableEq, Repr

/-- Whether it stops the foreign judgment. A Spanish one does whatever its date.
    [L:2015:29 art. 46] «Cuando la resolución fuera inconciliable con una resolución dictada en España.» «Cuando la resolución fuera inconciliable con una resolución dictada con anterioridad en otro Estado, cuando esta última resolución reuniera las condiciones necesarias para su reconocimiento en España.» -/
def Rival.stops (r : Rival) (foreignGiven : Date) : Bool := r.inSpain || (r.recognisable && decide (r.given < foreignGiven))

/-- Facts for the grounds of refusal.
    [L:2015:29 art. 46] «Cuando fueran contrarias al orden público.» «se entiende que concurre una manifiesta infracción de los derechos de defensa si no se
    entregó al demandado cédula de emplazamiento o documento equivalente de forma regular y con tiempo suficiente para que pudiera defenderse» «Cuando la
    resolución extranjera se hubiere pronunciado sobre una materia respecto a la cual fueren exclusivamente competentes los órganos jurisdiccionales españoles
    o, respecto a las demás materias, si la competencia del juez de origen no obedeciere a una conexión razonable. Se presumirá la existencia de una conexión
    razonable con el litigio cuando el órgano jurisdiccional extranjero hubiere basado su competencia judicial internacional en criterios similares a los
    previstos en la legislación española.» «Cuando existiera un litigio pendiente en España entre las mismas partes y con el mismo objeto, iniciado con anterioridad al
    proceso en el extranjero.» -/
structure Grounds where
  given : Date
  againstPublicPolicy : Finding
  byDefault : Bool
  servedRegularlyAndInTime : Bool
  otherInfringementOfDefence : Finding
  exclusivelySpanish : Bool
  /-- Reasonable link of the case with the foreign court; presumed when it took the case on criteria like ours. -/
  reasonableLink : Finding
  irreconcilableWith : List Rival
  earlierLawsuitInSpain : Bool
  deriving DecidableEq, Repr

def Grounds.refused (g : Grounds) : Option Bool :=
  if g.exclusivelySpanish || g.irreconcilableWith.any (·.stops g.given) || g.earlierLawsuitInSpain ||
      (g.byDefault && !g.servedRegularlyAndInTime) then some true
  else if g.againstPublicPolicy = .established ∨ g.otherInfringementOfDefence = .established ∨ g.reasonableLink = .denied then some true
  else if g.againstPublicPolicy = .unassessed ∨ g.otherInfringementOfDefence = .unassessed ∨ g.reasonableLink = .unassessed then none
  else some false

/-- The finding on the link where nothing is proved against the presumption. -/
def linkOf (criteriaLikeOurs : Bool) (assessed : Finding) : Finding := if criteriaLikeOurs ∧ assessed = .unassessed then .established else assessed

def recognised (d : Decision) (g : Grounds) : Option Bool := if !d.eligible then some false else g.refused.map (!·)

/-- A judgment without any ground against it, by a court that took the case on criteria like ours. -/
def plain : Grounds := ⟨⟨2026, 3, 2⟩, .denied, false, true, .denied, false, linkOf true .unassessed, [], false⟩

theorem plain_judgment : recognised (.contentious true) plain = some true ∧ recognised (.contentious false) plain = some false := by decide

/-- A defendant served too late to defend himself is safe; one who was served well and stayed away is not. -/
theorem default_judgments : recognised (.contentious true) { plain with byDefault := true, servedRegularlyAndInTime := false } = some false ∧
    recognised (.contentious true) { plain with byDefault := true } = some true := by decide

/-- FINDING: an irreconcilable Spanish judgment always stops the foreign one, also when the Spanish one came later; a judgment of a third state stops it only when it came first. The date of the Spanish judgment is not asked. So whoever has lost abroad can sue again in Spain, and wins if the other side does not bring the foreign judgment into that case. The act gives
    the other side the means, recognition within the case (art. 44) or, if the lawsuit abroad was pending first, the end of the Spanish one (art. 39); but once a Spanish judgment is there, nothing in art. 46 asks which came first. -/
theorem later_spanish_judgment_wins (spanish foreign : Date) (r : Bool) :
    Grounds.refused { plain with given := foreign, irreconcilableWith := [⟨true, spanish, r⟩] } = some true ∧
    (foreign ≤ spanish → Grounds.refused { plain with given := foreign, irreconcilableWith := [⟨false, spanish, r⟩] } = some false) := by
  constructor
  · simp [Grounds.refused, Rival.stops]
  · intro h
    have k : ¬ spanish < foreign := fun l => Int.not_lt.mpr h l
    simp [Grounds.refused, Rival.stops, plain, linkOf, k]

/-- A settlement made in a court abroad fails only against public policy. [L:2015:29 art. 46] «Las transacciones judiciales extranjeras no se reconocerán cuando fueran contrarias al orden público.» -/
def settlementRecognised (againstPublicPolicy : Finding) : Option Bool := againstPublicPolicy.decide false true

/-- No second look at the merits; the wrong choice of the law applied is no ground.
    [L:2015:29 art. 48] «En ningún caso la resolución extranjera podrá ser objeto de una revisión en cuanto al fondo. En particular, no podrá denegarse el
    reconocimiento por el hecho de que el órgano judicial extranjero haya aplicado un ordenamiento distinto al que habría correspondido según las reglas del
    Derecho Internacional privado español.» -/
inductive Objection where
  | wrongOnFacts
  | wrongLawApplied
  | groundOfArt46
  deriving DecidableEq, Repr

def Objection.heard : Objection → Bool
  | .groundOfArt46 => true
  | _ => false

/-- Collective actions bind those in Spain who did not join only if they were told here and had the same chances to join or leave. The court abroad must have
    rested on a forum equal to ours; a mere reasonable link is not enough.
    [L:2015:29 art. 47] «para su oponibilidad en España a afectados que no se hayan adherido expresamente será exigible que la acción colectiva extranjera haya
    sido comunicada o publicada en España por medios equivalentes a los exigidos por la ley española y que dichos afectados hayan tenido las mismas
    oportunidades de participación o desvinculación» «no se reconocerá cuando la competencia del órgano jurisdiccional de origen no se hubiera basado en un foro
    equivalente a los previstos en la legislación española» -/
def bindsInSpain (joined noticeInSpain sameChances forumEquivalent : Bool) : Bool := forumEquivalent && (joined || (noticeInSpain && sameChances))

theorem class_member_not_told (s f : Bool) : bindsInSpain false false s f = false := by cases s <;> cases f <;> rfl

/-- Recognition by the way holds only in that case. Either gives the effects of the state of origin and no more.
    [L:2015:29 art. 44] «podrá producir en España los mismos efectos que en el Estado de origen» «quedará limitada a lo resuelto en el proceso principal y no
    impedirá que se solicite el exequátur» «si bien tal adaptación no tendrá más efectos que los dispuestos en el Derecho del Estado de origen» -/
inductive Recognition where
  | incidental
  | exequatur
  deriving DecidableEq, Repr

def Recognition.holdsElsewhere : Recognition → Bool
  | .incidental => false
  | .exequatur => true

/-- Enforcement needs the exequatur, and force in the state of origin.
    [L:2015:29 art. 50] «Las resoluciones judiciales extranjeras que tengan fuerza ejecutiva en el Estado de origen serán ejecutables en España una vez se haya
    obtenido el exequátur» «incluyendo la caducidad de la acción ejecutiva» [L:2015:29 art. 54] «No obstante, no se procederá a la ejecución hasta que se haya
    dictado resolución decretando el exequátur.» -/
def enforceable (forceAtHome : Bool) (r : Option Recognition) : Bool := forceAtHome && decide (r = some .exequatur)

theorem incidental_is_not_enough : enforceable true (some .incidental) = false := by decide

/-- Foreign deeds.
    [L:2015:29 art. 56] «serán ejecutables en España si lo son en su país de origen y no resultan contrarios al orden público» «deberán tener al menos la misma o
    equivalente eficacia que los expedidos o autorizados por autoridades españolas»
    [L:2015:29 art. 60] «siempre que la autoridad extranjera haya intervenido en la confección del documento desarrollando funciones equivalentes» -/
def deedEnforceable (enforceableAtHome againstPublicPolicy equivalentEfficacy : Bool) : Bool := enforceableAtHome && !againstPublicPolicy && equivalentEfficacy

/-- Entry in the land, trade or movables register without an exequatur: the registrar himself looks at the grounds; a decision that is not final gives only a
    provisional note.
    [L:2015:29 art. 59] «No se requerirá procedimiento especial para la inscripción» «Si no fueren firmes o definitivas, solo podrán ser objeto de anotación
    preventiva.» «se suspenderá la inscripción solicitada y el registrador remitirá a las partes al juez»
    `partiesReached`: the notices could be served; if not, the case goes to the court as well: «Cuando no hubiere podido practicarse la notificación en los domicilios indicados» -/
inductive Entry where
  | entered
  | provisionalNote
  | sentToCourt
  deriving DecidableEq, Repr

def registration (final registrarFindsGround partiesReached : Bool) : Entry := if registrarFindsGround || !partiesReached then .sentToCourt else if final then .entered else .provisionalNote

/-! ## Procedure -/

/-- Court for the exequatur, in this order.
    [L:2015:29 art. 52] «corresponde a los Juzgados de Primera Instancia del domicilio de la parte frente a la que se solicita el reconocimiento o ejecución, o
    de la persona a quien se refieren los efectos de la resolución judicial extranjera. Subsidiariamente, la competencia territorial se determinará por el lugar
    de ejecución o por el lugar en el que la resolución deba producir sus efectos, siendo competente, en último caso, el Juzgado de Primera Instancia ante el
    cual se interponga la demanda de exequátur.» -/
def exequaturPlace {Town : Type} (domicile effects : Option Town) (filed : Town) : Town := (domicile.orElse fun _ => effects).getD filed

/-- Every exequatur can be asked somewhere in Spain. -/
theorem always_a_court {Town : Type} (t : Town) : exequaturPlace none none t = t := rfl

/-- Thirty court days to oppose, ten for the court; lawyer and *procurador* are needed and the prosecutor always takes part.
    [L:2015:29 art. 54] «para que se oponga en el plazo de treinta días» «resolverá por medio de auto lo que proceda en el plazo de diez días» «El Ministerio
    Fiscal intervendrá siempre en estos procesos» «deberán estar representadas por procurador y asistidas de letrado» -/
def oppositionUntil (p : Place) (served : Date) : Date := courtDaysExpiry p false served 30

theorem opposition_example : oppositionUntil .plain ⟨2026, 3, 2⟩ = ⟨2026, 4, 14⟩ := by decide

/-- What is open after the decision on appeal. The appeal for breach of procedure has been taken out of the procedure act (its arts. 468 to 476 have no text any more). Cassation is left, but for orders the procedure act names only those under treaties, regulations of the Union and other international rules, so whether an order on exequatur under this act
    can be brought there is not settled: `none`.
    [L:2015:29 art. 55] «podrá interponer el recurso extraordinario por infracción procesal o el recurso de casación de conformidad con las previsiones de la Ley de Enjuiciamiento Civil» «solo cabe interponer recurso de apelación»
    [L:2000:1 art. 477] «los autos y sentencias dictados en apelación en procesos sobre reconocimiento y ejecución de sentencias extranjeras en materia civil y mercantil al amparo de los tratados y convenios internacionales, así como de Reglamentos de la Unión Europea u otras normas internacionales, cuando la facultad de recurrir se reconozca en el correspondiente instrumento» -/
inductive LastAppeal where
  | breachOfProcedure
  | cassation
  deriving DecidableEq, Repr

def LastAppeal.opens : LastAppeal → Option Bool
  | .breachOfProcedure => some false
  | .cassation => none

/-- FINDING: of the two remedies that the act names after the appeal, one no longer exists and the other is granted by the procedure act in words that do not fit an order under this act. -/
theorem no_sure_last_appeal (a : LastAppeal) : a.opens ≠ some true := by cases a <;> decide

/-- In force for exequatur claims filed since 20 August 2015 (reading: that day included), whatever the date of the judgment.
    [L:2015:29 art. dt-unica] «con independencia de la fecha en que se hubiese dictado la resolución extranjera» -/
def exequaturRulesApply (claimFiled : Date) : Bool := decide (⟨2015, 8, 20⟩ ≤ claimFiled)

/-! ## Lawsuit abroad -/

/-- Same parties, object and cause pending abroad first. The Spanish court can stay its case if a party asks and the prosecutor has reported, all conditions
    being met.
    [L:2015:29 art. 39] «Cuando exista un proceso pendiente con idéntico objeto y causa de pedir, entre las mismas partes, ante los órganos jurisdiccionales de
    un Estado extranjero en el momento en que se interpone una demanda ante un órgano jurisdiccional español» «a instancia de parte y previo informe del
    Ministerio Fiscal» «Que la competencia del órgano jurisdiccional extranjero obedezca a una conexión razonable con el litigio.» «Que sea previsible que el
    órgano jurisdiccional extranjero dicte una resolución susceptible de ser reconocida en España.» «considere necesaria la suspensión del procedimiento en aras
    de la buena administración de justicia» «pondrá fin al proceso y archivará las actuaciones si el proceso ante el órgano jurisdiccional del otro Estado ha
    concluido con una resolución susceptible de reconocimiento» [L:2015:29 art. 37] «desde el momento de interposición de la demanda, si después es admitida» -/
structure Abroad where
  claimFiledAbroad : Date
  admittedAbroad : Bool
  claimFiledHere : Date
  partyAsks : Bool
  reasonableLink : Bool
  recognisableJudgmentLikely : Bool
  stayNeeded : Bool
  endedWithRecognisableJudgment : Bool
  deriving DecidableEq, Repr

inductive Here where
  | goesOn
  | mayBeStayed
  | closed
  deriving DecidableEq, Repr

def Abroad.here (a : Abroad) : Here :=
  if !a.admittedAbroad || !decide (a.claimFiledAbroad < a.claimFiledHere) then .goesOn
  else if a.endedWithRecognisableJudgment then .closed
  else if a.partyAsks && a.reasonableLink && a.recognisableJudgmentLikely && a.stayNeeded then .mayBeStayed
  else .goesOn

/-- The Spanish court does not stay its case by itself. -/
theorem stay_only_if_asked (a : Abroad) (h : a.partyAsks = false) : a.here ≠ .mayBeStayed := by
  simp only [Abroad.here, h, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · simp
  · split <;> simp

/-- An earlier lawsuit in Spain is not moved by a later one abroad. -/
theorem first_in_spain (a : Abroad) (h : a.claimFiledHere ≤ a.claimFiledAbroad) : a.here = .goesOn := by
  have k : ¬ a.claimFiledAbroad < a.claimFiledHere := fun l => Int.not_lt.mpr h l
  simp [Abroad.here, k]

end SpanishLaw.Public.ForeignJudgments
