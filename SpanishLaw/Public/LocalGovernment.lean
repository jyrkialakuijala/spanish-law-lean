import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Municipal government: organs, sessions, majorities, ordinances, control by State and region, councillors

Elections, censure and confidence are in `LocalElections`, municipal goods in `LocalProperty`.
COVERS L:1985:7 18, 20-23, 25-26, 29, 46-47, 49, 52, 63, 65-67, 70, 70-bis, 73-78, 75-ter, 84, 111, 121-124, 126-127
COVERS RDLEG:1986:781 48, 52, 54-55
LEFT OUT L:1985:7 1-17, 19, 24, 27-28, 30-45, 48, 50-51, 53-62, 64, 68-69, 71-72, 75-bis, 79-83, 85-110, 112-120, 125, 128-141: territory, provinces, other entities, cooperation, services, staff, finance, organs of large cities
LEFT OUT L:1985:7 18, 22, 25, 26: lists of rights, powers and services beyond those modelled; coordination by the province
LEFT OUT L:1985:7 20: complementary organs
LEFT OUT L:1985:7 21, 123: credit, staff and penalties inside the powers of the mayor; organic matters of the large cities
LEFT OUT L:1985:7 46: nominal vote, sessions at a distance
LEFT OUT L:1985:7 23, 122, 124, 126, 127: internal organisation of the large cities and delegation in detail
LEFT OUT L:1985:7 73, 75: funds of the groups, declarations of interests, pay
LEFT OUT L:1985:7 70-bis: single window; reports of the officials
LEFT OUT RDLEG:1986:781 1-47, 49-51, 53, 56-450: organisation repeated from Act 7/1985, staff, goods, services, finance
-/

namespace SpanishLaw.Public.LocalGovernment

open SpanishLaw.Core

/-! ## Two regimes and their organs -/

/-- Population and rank that decide on Title X. [L:1985:7 art. 121] «A los municipios cuya población supere los 250.000 habitantes.» «A los municipios capitales de provincia cuya población sea superior a los 175.000 habitantes.» «A los municipios que sean capitales de provincia, capitales autonómicas o sedes de las instituciones autonómicas.»
    «se exigirá que así lo decidan las Asambleas Legislativas correspondientes a iniciativa de los respectivos ayuntamientos» -/
structure Town where
  inhabitants : Nat
  provincialCapital : Bool
  regionalCapitalOrSeat : Bool
  specialCircumstances : Bool
  regionalAssemblyDecided : Bool
  /-- [L:1985:7 art. 121] «continuarán rigiéndose por el mismo aun cuando su cifra oficial de población se reduzca posteriormente por debajo del límite» -/
  alreadyLarge : Bool
  deriving DecidableEq, Repr

inductive Regime where
  | common | largeCity
  deriving DecidableEq, Repr

def Town.regime (t : Town) : Regime :=
  if t.alreadyLarge || decide (250000 < t.inhabitants) || (t.provincialCapital && decide (175000 < t.inhabitants))
    || (t.regionalAssemblyDecided && (t.provincialCapital || t.regionalCapitalOrSeat || (t.specialCircumstances && decide (75000 < t.inhabitants)))) then .largeCity else .common

example : Town.regime ⟨250000, false, false, false, false, false⟩ = .common ∧ Town.regime ⟨250001, false, false, false, false, false⟩ = .largeCity ∧ Town.regime ⟨60000, true, false, false, true, false⟩ = .largeCity := by decide

/-- [L:1985:7 art. 20] «El Alcalde, los Tenientes de Alcalde y el Pleno existen en todos los ayuntamientos.» «La Junta de Gobierno Local existe en todos los municipios con población superior a 5.000 habitantes y en los de menos, cuando así lo disponga su reglamento orgánico o así lo acuerde el Pleno de su ayuntamiento.» -/
def hasGoverningBoard (inhabitants : Nat) (ownDecision : Bool) : Bool := decide (5000 < inhabitants) || ownDecision

/-- Greatest number of councillors on the board beside the mayor. [L:1985:7 art. 23] «un número de Concejales no superior al tercio del número legal de los mismos» [L:1985:7 art. 126] «cuyo número no podrá exceder de un tercio del número legal de miembros del Pleno, además del Alcalde»
    The sentence that let the mayor name persons who are no councillors in large cities is struck out in the source as unconstitutional. -/
def boardMax (councillors : Nat) : Nat := councillors / 3

/-- Acts whose organ is asked for most, in each regime. -/
inductive Decision where
  | licence | ordinance | organicRegulation | budget | dismissalOfStaff | initialGeneralPlan | developmentPlan | emergencyMeasures | harmfulnessDeclaration
  | actionInCourtUrgent
  deriving DecidableEq, Repr

inductive Organ where
  | mayor | council | board
  deriving DecidableEq, Repr

/-- [L:1985:7 art. 21] «El otorgamiento de las licencias, salvo que las leyes sectoriales lo atribuyan expresamente al Pleno o a la Junta de Gobierno Local.» «Las aprobaciones de los instrumentos de planeamiento de desarrollo del planeamiento general no expresamente atribuidas al Pleno» «incluida la separación del servicio de los funcionarios de la Corporación y el despido del personal laboral, dando cuenta al Pleno»
    «Adoptar personalmente, y bajo su responsabilidad, en caso de catástrofe o de infortunios públicos o grave riesgo de los mismos, las medidas necesarias y adecuadas dando cuenta inmediata al Pleno.» «en caso de urgencia, en materias de la competencia del Pleno, en este supuesto dando cuenta al mismo en la primera sesión que celebre para su ratificación»
    [L:1985:7 art. 22] «La aprobación del reglamento orgánico y de las ordenanzas.» «La aprobación inicial del planeamiento general» «La declaración de lesividad de los actos del Ayuntamiento.»
    [L:1985:7 art. 123] «La aprobación y modificación de las ordenanzas y reglamentos municipales.» [L:1985:7 art. 124] «Adoptar las medidas necesarias y adecuadas en casos de extraordinaria y urgente necesidad, dando cuenta inmediata al Pleno.»
    [L:1985:7 art. 127] «La concesión de cualquier tipo de licencia, salvo que la legislación sectorial la atribuya expresamente a otro órgano.» «la separación del servicio de los funcionarios del Ayuntamiento, sin perjuicio de lo dispuesto en el artículo 99 de esta ley, el despido del personal laboral»
    For the declaration of harmfulness in a large city Title X names no organ in these words, only the review by each organ of its own acts: `none`. A sector statute may name another organ for the licence. -/
def organ (r : Regime) : Decision → Option Organ
  | .licence | .dismissalOfStaff | .developmentPlan => some (if r = .largeCity then .board else .mayor)
  | .ordinance | .organicRegulation | .budget | .initialGeneralPlan => some .council
  | .emergencyMeasures | .actionInCourtUrgent => some .mayor
  | .harmfulnessDeclaration => if r = .common then some .council else none

/-- The same building licence comes from the mayor in a town of the common regime and from the board in a large city. -/
theorem licence_organ_differs : organ .common .licence = some .mayor ∧ organ .largeCity .licence = some .board := by decide

/-- Powers the mayor of the common regime cannot delegate. [L:1985:7 art. 21] «El Alcalde puede delegar el ejercicio de sus atribuciones, salvo las de convocar y presidir las sesiones del Pleno y de la Junta de Gobierno Local, decidir los empates con el voto de calidad, la concertación de operaciones de crédito, la jefatura superior de todo el personal, la separación del servicio de los funcionarios y el despido del personal laboral, y las enunciadas en los párrafos a), e), j), k), l) y m) del apartado 1 de este artículo. No obstante, podrá delegar en la Junta de Gobierno Local el ejercicio de las atribuciones contempladas en el párrafo j).»
    `letter`: paragraph of article 21.1 for `byLetter`. -/
inductive MayorPower where
  | presideSessions | castingVote | credit | headOfStaff | dismissal
  | byLetter (letter : Char)
  deriving DecidableEq, Repr

def MayorPower.delegable (toBoard : Bool) : MayorPower → Bool
  | .byLetter 'j' => toBoard
  | .byLetter l => !(['a', 'e', 'k', 'l', 'm'].contains l)
  | _ => false

example : (MayorPower.byLetter 'q').delegable false = true ∧ (MayorPower.byLetter 'e').delegable true = false ∧ (MayorPower.byLetter 'j').delegable false = false := by decide

/-! ## Sessions of the council -/

/-- Greatest interval between ordinary sessions, in months. [L:1985:7 art. 46] «El Pleno celebra sesión ordinaria como mínimo cada mes en los Ayuntamientos de municipios de más de 20.000 habitantes y en las Diputaciones Provinciales; cada dos meses en los Ayuntamientos de los municipios de una población entre 5.001 habitantes y 20.000 habitantes; y cada tres en los municipios de hasta 5.000 habitantes.» -/
def ordinaryEveryMonths (inhabitants : Nat) : Nat := if 20000 < inhabitants then 1 else if 5000 < inhabitants then 2 else 3

/-- Request of an extraordinary session. [L:1985:7 art. 46] «lo solicite la cuarta parte, al menos, del número legal de miembros de la Corporación, sin que ningún concejal pueda solicitar más de tres anualmente» -/
def requestValid (councillors askers : Nat) (someAskerHadThree : Bool) : Bool := decide (councillors ≤ 4 * askers) && !someAskerHadThree

/-- Last day for the session, and the day on which the council meets without the mayor's call if it was not convened.
    [L:1985:7 art. 46] «no podrá demorarse por más de quince días hábiles desde que fuera solicitada» «quedará automáticamente convocado para el décimo día hábil siguiente al de la finalización de dicho plazo, a las doce horas» -/
def requestedSession (p : Place) (requested : Date) : Date × Date := let last := adminDaysExpiry p requested 15; (last, adminDaysExpiry p last 10)

/-- Good Friday falls into the second term. -/
example : requestedSession .plain ⟨2026, 3, 2⟩ = (⟨2026, 3, 23⟩, ⟨2026, 4, 7⟩) := by decide

/-- FINDING: the consolidated text of 1986 still tells the mayor to convene within four days of the request, while article 46 of the Act, rewritten later, gives fifteen working days for the session itself. Both stand in the source.
    [RDLEG:1986:781 art. 48] «el Presidente vendrá obligado a convocarla dentro de los cuatro días siguientes al de la solicitud»
    Reading adopted: they add up, since one speaks of the call and the other of the session; the mayor who calls on the fifth day breaks the first rule and may still keep the second. -/
theorem call_and_session_terms_differ : adminDaysExpiry .plain ⟨2026, 3, 2⟩ 4 = ⟨2026, 3, 6⟩ ∧ (requestedSession .plain ⟨2026, 3, 2⟩).1 = ⟨2026, 3, 23⟩ := by decide

/-- Call at least two working days before. [L:1985:7 art. 46] «Las sesiones plenarias han de convocarse, al menos, con dos días hábiles de antelación, salvo las extraordinarias que lo hayan sido con carácter urgente, cuya convocatoria con este carácter deberá ser ratificada por el Pleno.»
    [RDLEG:1986:781 art. 48] «salvo en supuestos de urgencia debidamente motivada y con expresión de los asuntos a que se han de circunscribir las deliberaciones y acuerdos, sin que puedan tratarse otros distintos»
    Reading adopted: two full working days lie between the call and the session. -/
def callInTime (p : Place) (called session : Date) (urgent ratified : Bool) : Bool := if urgent then ratified else decide (adminDaysExpiry p called 2 < session)

/-- Members who must be there all through, beside the mayor and the secretary or their substitutes.
    [L:1985:7 art. 46] «con la asistencia de un tercio del mínimo legal de miembros del mismo, que nunca podrá ser inferior a tres. En los municipios de hasta 100 residentes, que no funcionen en régimen de Concejo Abierto, el Pleno se constituirá válidamente con la asistencia del número legal de miembros del mismo, que nunca deberá ser inferior a dos. Estos quórums deberán mantenerse durante toda la sesión.» «se requiere la asistencia del Presidente y del Secretario de la Corporación o de quienes legalmente les sustituyan»
    A session that councillors asked for and that meets by itself needs no mayor: «será presidido por el miembro de la Corporación de mayor edad entre los presentes». Its subject may not be put on the agenda of another session with more matters «si no lo autorizan expresamente los solicitantes de la convocatoria». -/
def quorum (residents councillors : Nat) : Nat := if residents ≤ 100 then councillors else max 3 ((councillors + 2) / 3)

def sessionValid (residents councillors present : Nat) (mayorAndSecretary : Bool) : Bool := mayorAndSecretary && decide (quorum residents councillors ≤ present)

example : quorum 90 3 = 3 ∧ quorum 200 5 = 3 ∧ quorum 8000 13 = 5 ∧ quorum 60000 25 = 9 := by decide

/-! ## Votes -/

/-- A vote; who left the room after the debate began counts as abstaining. [L:1985:7 art. 46] «La ausencia de uno o varios Concejales o Diputados, una vez iniciada la deliberación de un asunto, equivale, a efectos de la votación correspondiente, a la abstención.»
    `secondRound`: votes for and against in the repeated ballot after a tie. `mayorFavours`: the casting vote. -/
structure Ballot where
  councillors : Nat
  inFavour : Nat
  against : Nat
  secondRound : Nat × Nat
  mayorFavours : Bool
  deriving DecidableEq, Repr

/-- [L:1985:7 art. 47] «se adoptan, como regla general, por mayoría simple de los miembros presentes. Existe mayoría simple cuando los votos afirmativos son más que los negativos.»
    [L:1985:7 art. 46] «En el caso de votaciones con resultado de empate, se efectuará una nueva votación, y si persistiera el empate, decidirá el voto de calidad del Presidente.» -/
def Ballot.simple (b : Ballot) : Bool :=
  if b.inFavour = b.against then (if b.secondRound.1 = b.secondRound.2 then b.mayorFavours else decide (b.secondRound.2 < b.secondRound.1)) else decide (b.against < b.inFavour)

/-- [L:1985:7 art. 47] «Se requiere el voto favorable de la mayoría absoluta del número legal de miembros de las corporaciones» -/
def Ballot.absolute (b : Ballot) : Bool := decide (b.councillors < 2 * b.inFavour)

/-- Matters voted on, with the share of the ordinary revenue in the budget in basis points where it counts. -/
inductive Matter where
  | boundariesNameOrFlag | organicRegulation | jointBodies | transferOrDelegation (imposedByStatute : Bool)
  | commonLandUse
  | concession (years : Nat) (share : BasisPoints)
  | monopoly
  | credit (share : BasisPoints)
  | generalPlan
  | sale (share : BasisPoints)
  | changeOfLegalQuality
  | freeTransferToPublicBody
  | ordinance | budget | otherMatter
  deriving DecidableEq, Repr

/-- Whether an absolute majority is needed. Common regime: [L:1985:7 art. 47] «salvo que por ley se impongan obligatoriamente» «Concesión de bienes o servicios por más de cinco años, siempre que su cuantía exceda del 20 por ciento de los recursos ordinarios del presupuesto.» «cuando su importe supere el 10 por ciento de los recursos ordinarios de su presupuesto»
    «Enajenación de bienes, cuando su cuantía exceda del 20 por ciento de los recursos ordinarios de su presupuesto.» «Alteración de la calificación jurídica de los bienes demaniales o comunales.» «Cesión gratuita de bienes a otras Administraciones o instituciones públicas.»
    Large cities: [L:1985:7 art. 47] «Las normas relativas a adopción de acuerdos en los municipios señalados en el artículo 121 de esta ley, son las contenidas en el apartado 2 del artículo 123.»
    [L:1985:7 art. 123] «para la adopción de los acuerdos referidos en los párrafos c), e), f), j) y o) y para los acuerdos que corresponda adoptar al Pleno en la tramitación de los instrumentos de planeamiento general previstos en la legislación urbanística. Los demás acuerdos se adoptarán por mayoría simple de votos.»
    `credit` counts operations by their sum; those of article 158.5 of the former Act 39/1988 on local finance need the absolute majority whatever the sum. Decisions caused by a merger of municipalities need only a simple one (article 13.6).
    Other statutes can ask for more: they are not in this list. -/
def Matter.needsAbsolute (r : Regime) : Matter → Bool
  | .boundariesNameOrFlag | .organicRegulation | .jointBodies | .generalPlan => true
  | .transferOrDelegation imposed => !imposed
  | .ordinance | .budget | .otherMatter => false
  | .commonLandUse | .monopoly | .changeOfLegalQuality | .freeTransferToPublicBody => r = .common
  | .concession years share => r = .common && decide (5 < years) && decide (2000 < share)
  | .credit share => r = .common && decide (1000 < share)
  | .sale share => r = .common && decide (2000 < share)

def adopted (r : Regime) (m : Matter) (b : Ballot) : Bool := if m.needsAbsolute r then b.absolute else b.simple

/-- Large cities never need more than the common regime does for the same matter. -/
theorem large_city_never_stricter (m : Matter) (h : m.needsAbsolute .largeCity = true) : m.needsAbsolute .common = true := by
  cases m <;> simp_all [Matter.needsAbsolute]

/-- The casting vote helps only a simple majority: where an absolute one is needed, a tie in a council loses. -/
theorem casting_vote_useless (r : Regime) (m : Matter) (b : Ballot) (hm : m.needsAbsolute r = true) (tie : b.inFavour = b.against) (cast : b.inFavour + b.against ≤ b.councillors) :
    adopted r m b = false := by
  simp only [adopted, hm, ite_true, Ballot.absolute, decide_eq_false_iff_not]; omega

/-- Six for, five against, two abstain, of thirteen: an ordinance passes, an organic regulation fails. -/
example : adopted .common .ordinance ⟨13, 6, 5, (0, 0), true⟩ = true ∧ adopted .common .organicRegulation ⟨13, 6, 5, (0, 0), true⟩ = false
    ∧ adopted .common (.sale 2001) ⟨13, 6, 5, (0, 0), true⟩ = false ∧ adopted .largeCity (.sale 2001) ⟨27, 6, 5, (0, 0), true⟩ = true := by decide

/-- Matters with a special majority need the report of the secretary before the vote, and acts must be in the book of minutes.
    [RDLEG:1986:781 art. 54] «Siempre que se trate de asuntos sobre materias para las que se exija una mayoría especial.» [RDLEG:1986:781 art. 52] «No serán válidos los acuerdos no reflejados en el correspondiente libro de actas que reúna los requisitos expresados en el apartado anterior.» -/
def formallyComplete (r : Regime) (m : Matter) (secretaryReport inMinutes : Bool) : Bool := inMinutes && (!m.needsAbsolute r || secretaryReport)

/-- Open council: a third way of government. [L:1985:7 art. 29] «requiere petición de la mayoría de los vecinos, decisión favorable por mayoría de dos tercios de los miembros del Ayuntamiento y aprobación por la Comunidad Autónoma»
    Below 100 residents the mayor may ask the neighbours once and is then bound: «No obstante lo anterior, los alcaldes de las corporaciones de municipios de menos de 100 residentes podrán convocar a sus vecinos a Concejo Abierto para decisiones de especial trascendencia para el municipio. Si así lo hicieren deberán someterse obligatoriamente al criterio de la Asamblea vecinal constituida al efecto.» -/
def openCouncilFormed (neighbours petitioners members inFavour : Nat) (regionApproves : Bool) : Bool := decide (neighbours < 2 * petitioners) && decide (2 * members ≤ 3 * inFavour) && regionApproves

/-! ## Ordinances -/

/-- [L:1985:7 art. 49] «Información pública y audiencia a los interesados por el plazo mínimo de treinta días para la presentación de reclamaciones y sugerencias.» «En el caso de que no se hubiera presentado ninguna reclamación o sugerencia, se entenderá definitivamente adoptado el acuerdo hasta entonces provisional.»
    `consultationDays`: working days, since the article does not say otherwise (reading adopted).
    [RDLEG:1986:781 art. 55] «En ningún caso contendrán preceptos opuestos a las leyes.» -/
structure Ordinance where
  initialApproval : Bool
  consultationDays : Nat
  complaints : Nat
  finalApprovalResolvingAll : Bool
  taxOrBudget : Bool
  fullTextPublished : Option Date
  /-- Day on which the State and the region received the communication of the act. -/
  received : Option Date
  deriving DecidableEq, Repr

def Ordinance.finallyApproved (o : Ordinance) : Bool := o.initialApproval && decide (30 ≤ o.consultationDays) && (o.complaints == 0 || o.finalApprovalResolvingAll)

/-- First day in force. [L:1985:7 art. 70] «no entrarán en vigor hasta que se haya publicado completamente su texto y haya transcurrido el plazo previsto en el artículo 65.2 salvo los presupuestos y las ordenanzas fiscales»
    Reading adopted: the fifteen working days of article 65.2 run from the receipt of the communication, as that article says, and the later of the two conditions decides. `none`: not in force, or a tax ordinance or budget, which follow their own rules: [L:1985:7 art. 111] «sin que les sea de aplicación lo previsto en el artículo 70.2 en relación con el 65.2» -/
def Ordinance.inForceFrom (p : Place) (o : Ordinance) : Option Date :=
  if o.taxOrBudget || !o.finallyApproved then none
  else match o.fullTextPublished, o.received with
    | some pub, some rec => some ((Date.max pub (adminDaysExpiry p rec 15)).addDays 1)
    | _, _ => none

/-- An ordinance whose text was never published in full binds nobody, whatever the vote. -/
theorem unpublished_never_in_force (p : Place) (o : Ordinance) (h : o.fullTextPublished = none) : o.inForceFrom p = none := by simp [Ordinance.inForceFrom, h]

/-- Published at once in the bulletin, it still waits for the fifteen working days in which State or region may demand its annulment. -/
example : Ordinance.inForceFrom .plain ⟨true, 30, 0, false, false, some ⟨2026, 3, 3⟩, some ⟨2026, 3, 2⟩⟩ = some ⟨2026, 3, 24⟩ := by decide

/-- Signatures for a popular initiative, in basis points of the neighbours. [L:1985:7 art. 70-bis] «Hasta 5.000 habitantes, el 20 por ciento.» «De 5.001 a 20.000 habitantes, el 15 por ciento.» «A partir de 20.001 habitantes, el 10 por ciento.» «Tales iniciativas deberán ser sometidas a debate y votación en el Pleno, sin perjuicio de que sean resueltas por el órgano competente por razón de la materia.» «Lo dispuesto en este apartado se entiende sin perjuicio de la legislación autonómica en esta materia.» -/
def initiativeBps (inhabitants : Nat) : BasisPoints := if inhabitants ≤ 5000 then 2000 else if inhabitants ≤ 20000 then 1500 else 1000

/-- Means of control of what citizens do must be needed and proportionate. A licence of another administration is not enough by itself.
    [L:1985:7 art. 84] «Las licencias o autorizaciones otorgadas por otras Administraciones Públicas no eximen a sus titulares de obtener las correspondientes licencias de las Entidades locales, respetándose en todo caso lo dispuesto en las correspondientes leyes sectoriales.» For services: «No obstante, cuando se trate del acceso y ejercicio de actividades de servicios incluidas en el ámbito de aplicación de la Ley 17/2009» -/
def municipalLicenceStillNeeded (sectorStatuteExempts : Bool) : Bool := !sectorStatuteExempts

/-! ## Sessions are public -/

/-- [L:1985:7 art. 70] «Las sesiones del Pleno de las corporaciones locales son públicas. No obstante, podrán ser secretos el debate y votación de aquellos asuntos que puedan afectar al derecho fundamental de los ciudadanos a que se refiere el artículo 18.1 de la Constitución, cuando así se acuerde por mayoría absoluta.» «No son públicas las sesiones de la Junta de Gobierno Local.» -/
def debateMayBeSecret (touchesPrivacyOrHonour absoluteMajority : Bool) : Bool := touchesPrivacyOrHonour && absoluteMajority

/-! ## Challenge -/

inductive Challenger where
  | state | region
  | councillor (votedAgainst : Bool)
  | personWithGeneralStanding
  deriving DecidableEq, Repr

/-- [L:1985:7 art. 63] «Los miembros de las corporaciones que hubieran votado en contra de tales actos y acuerdos.» A councillor who abstained or was absent has no standing under this paragraph.
    [L:1985:7 art. 52] «podrán ejercer las acciones que procedan ante la jurisdicción competente, pudiendo no obstante interponer con carácter previo y potestativo recurso de reposición»; the acts of council, mayor and board end the administrative way «salvo en los casos excepcionales en que una ley sectorial requiera la aprobación ulterior» -/
def Challenger.standing : Challenger → Bool
  | .councillor v => v
  | _ => true

/-- Last day of the demand to annul, and last day the town has to obey. The demand is optional: State and region may go to court at once.
    [L:1985:7 art. 65] «en el plazo de quince días hábiles a partir de la recepción de la comunicación del acuerdo» «para que anule dicho acto en el plazo máximo de un mes» «sin necesidad de formular requerimiento» [L:1985:7 art. 66] «podrán ser impugnados por cualquiera de los procedimientos previstos en el artículo anterior»; the court suspends such an act when the demand for it is well founded, «No obstante, a instancia de la entidad local y oyendo a la Administración demandante, podrá alzar en cualquier momento, en todo o en parte, la suspensión decretada» -/
def demandUntil (p : Place) (received : Date) : Date := adminDaysExpiry p received 15

/-- Acts that gravely harm the general interest of Spain. The Government delegate demands annulment within ten days, gives at most five days, may then suspend within ten, and must go to court within ten more.
    [L:1985:7 art. 67] «dentro de los diez días siguientes al de la recepción de aquéllos» «no podrá ser superior a cinco días. El del ejercicio de la facultad de suspensión será de diez días, contados a partir del siguiente al de la finalización del plazo del requerimiento o al de la respuesta del Presidente de la Corporación, si fuese anterior» «el Delegado del Gobierno deberá impugnarlo en el plazo de diez días desde la suspensión» Reading adopted: working days, as in the general rule for terms in days. -/
def suspensionTimely (p : Place) (received demanded : Date) (daysGiven : Nat) (answered : Option Date) (suspended challenged : Date) : Bool :=
  let demandEnds := adminDaysExpiry p demanded daysGiven
  let from_ := match answered with | some a => Date.min a demandEnds | none => demandEnds
  decide (demanded ≤ adminDaysExpiry p received 10) && decide (daysGiven ≤ 5) && decide (suspended ≤ adminDaysExpiry p from_ 10) && decide (challenged ≤ adminDaysExpiry p suspended 10)

/-- The same suspension is in time if the mayor kept silent and late if he refused at once. -/
example : suspensionTimely .plain ⟨2026, 3, 2⟩ ⟨2026, 3, 4⟩ 5 none ⟨2026, 3, 25⟩ ⟨2026, 3, 27⟩ = true ∧ suspensionTimely .plain ⟨2026, 3, 2⟩ ⟨2026, 3, 4⟩ 5 (some ⟨2026, 3, 5⟩) ⟨2026, 3, 25⟩ ⟨2026, 3, 27⟩ = false := by decide

/-! ## Councillors -/

/-- [L:1985:7 art. 76] «deberán abstenerse de participar en la deliberación, votación, decisión y ejecución de todo asunto cuando concurra alguna de las causas a que se refiere la legislación de procedimiento administrativo y contratos» «Sin perjuicio de las causas de incompatibilidad establecidas por la Ley» «implicará, cuando haya sido determinante, la invalidez de los actos en que hayan intervenido» -/
def voteSpoilt (b : Ballot) (conflictedInFavour : Nat) (r : Regime) (m : Matter) : Bool := adopted r m b && !adopted r m { b with inFavour := b.inFavour - conflictedInFavour }

/-- The vote of one interested councillor voids a decision by seven to six, not one by eight to five. -/
example : voteSpoilt ⟨13, 7, 6, (0, 0), false⟩ 1 .common .otherMatter = true ∧ voteSpoilt ⟨13, 8, 5, (0, 0), false⟩ 1 .common .otherMatter = false := by decide

/-- Requests for information: natural days here, unlike other terms. [L:1985:7 art. 77] «habrá de ser resuelta motivadamente en los cinco días naturales siguientes a aquél en que se hubiese presentado» -/
def informationUntil (asked : Date) : Date := asked.addDays 5

/-- Who answers for an unlawful decision. [L:1985:7 art. 78] «Son responsables de los acuerdos de las Corporaciones locales los miembros de las mismas que los hubiesen votado favorablemente.» «cuando por dolo o culpa grave, hayan causado daños y perjuicios a la Corporación o a terceros, si éstos hubiesen sido indemnizados por aquélla» -/
def councillorPaysBack (votedInFavour intentOrGrossFault thirdPersonDamage compensated : Bool) : Bool := votedInFavour && intentOrGrossFault && (!thirdPersonDamage || compensated)

/-- Members outside the groups have no more rights than they had in it. If most of a group leave the party, those who stay are the group.
    [L:1985:7 art. 73] «que tendrán la consideración de miembros no adscritos» «no podrán ser superiores a los que les hubiesen correspondido de permanecer en el grupo de procedencia» «serán los concejales que permanezcan en la citada formación política los legítimos integrantes de dicho grupo político a todos los efectos» Not for a party that leaves its coalition: «Esta previsión no será de aplicación en el caso de candidaturas presentadas como coalición electoral, cuando alguno de los partidos políticos que la integren decida abandonarla.»
    A councillor without full dedication keeps the place of work. [L:1985:7 art. 74] «sin que puedan ser trasladados u obligados a concursar a otras plazas vacantes en distintos lugares»
    Pay by kind of dedication: [L:1985:7 art. 75] «Sólo los miembros de la Corporación que no tengan dedicación exclusiva ni dedicación parcial percibirán asistencias por la concurrencia efectiva a las sesiones de los órganos colegiados» -/
inductive Dedication where
  | full | partTime | none
  deriving DecidableEq, Repr

inductive Pay where
  | salary | salaryForTimeWorked | attendanceFees
  deriving DecidableEq, Repr

def Dedication.pay : Dedication → Pay
  | .full => .salary
  | .partTime => .salaryForTimeWorked
  | .none => .attendanceFees

/-- Most members with full dedication, by inhabitants; `none`: no paragraph names the population. Madrid (45) and Barcelona (32) have their own.
    [L:1985:7 art. 75-ter] «En los Ayuntamientos de Municipios con población inferior a 1.000 habitantes, ningún miembro podrá prestar sus servicios en régimen de dedicación exclusiva.» «En los Ayuntamientos de Municipios con población comprendida entre 1.001 y 2.000 habitantes, solo un miembro podrá prestar sus servicios en régimen de dedicación exclusiva.» -/
def fullTimeMax (n : Nat) : Option Nat :=
  if n < 1000 then some 0 else if n = 1000 then Option.none else if n ≤ 2000 then some 1 else if n ≤ 3000 then some 2 else if n ≤ 10000 then some 3 else if n ≤ 15000 then some 5
  else if n ≤ 20000 then some 7 else if n ≤ 35000 then some 10 else if n ≤ 50000 then some 11 else if n ≤ 100000 then some 15 else if n ≤ 300000 then some 18
  else if n ≤ 500000 then some 20 else if n ≤ 700000 then some 22 else if n ≤ 1000000 then some 25 else Option.none

/-- FINDING: a town of exactly one thousand inhabitants falls between the first two paragraphs, so the article sets no limit for it; nor for a city above one million other than Madrid and Barcelona. Every other population has one.
    [L:1985:7 art. 75-ter] «inferior a 1.000 habitantes» «entre 1.001 y 2.000 habitantes» -/
theorem one_thousand_has_no_limit (n : Nat) (h : n ≤ 1000000) : fullTimeMax n = Option.none ↔ n = 1000 := by
  constructor
  · intro k
    refine Decidable.byContradiction fun hn => ?_
    have t : (fullTimeMax n).isSome = true := by
      unfold fullTimeMax
      by_cases h0 : n < 1000
      · rw [ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right hn]
        repeat' (first | rfl | (split; rfl))
    rw [k] at t; cases t
  · intro k; subst k; decide

/-! ## Services that every town owes -/

inductive Service where
  | lighting | cemetery | wasteCollection | streetCleaning | drinkingWater | sewers | access | paving
  | park | library | wasteTreatment
  | civilProtection | socialNeeds | fireService | sportsGrounds
  | urbanTransport | urbanEnvironment
  deriving DecidableEq, Repr

/-- Inhabitants above which the service is owed. [L:1985:7 art. 26] «En los Municipios con población superior a 5.000 habitantes, además: parque público, biblioteca pública y tratamiento de residuos.» «En los Municipios con población superior a 20.000 habitantes, además: protección civil, evaluación e información de situaciones de necesidad social y la atención inmediata a personas en situación o riesgo de exclusión social, prevención y extinción de incendios e instalaciones deportivas de uso público.»
    «En los Municipios con población superior a 50.000 habitantes, además: transporte colectivo urbano de viajeros y medio ambiente urbano.» A neighbour can demand them: [L:1985:7 art. 18] «Exigir la prestación y, en su caso, el establecimiento del correspondiente servicio público, en el supuesto de constituir una competencia municipal propia de carácter obligatorio.»
    Judgment 111/2016 of the Constitutional Court annulled the words of article 26.2 that left the decision on provincial coordination to the Ministry; Judgment 214/1989 upheld article 25.3 as it interprets it.
    [L:1985:7 art. 25] lists the matters of municipal power; letters p (community energy) and q (disabled persons) are new in 2026.
    Entry in the register of inhabitants proves no lawful residence: [L:1985:7 art. 18] «no constituirá prueba de su residencia legal en España ni les atribuirá ningún derecho que no les confiera la legislación vigente» -/
def Service.above : Service → Nat
  | .lighting | .cemetery | .wasteCollection | .streetCleaning | .drinkingWater | .sewers | .access | .paving => 0
  | .park | .library | .wasteTreatment => 5000
  | .civilProtection | .socialNeeds | .fireService | .sportsGrounds => 20000
  | .urbanTransport | .urbanEnvironment => 50000

def owed (inhabitants : Nat) (s : Service) : Bool := decide (0 < inhabitants) && decide (s.above = 0 ∨ s.above < inhabitants)

/-- Growth of a town only adds duties. -/
theorem services_only_grow (a b : Nat) (s : Service) (h : a ≤ b) (o : owed a s = true) : owed b s = true := by
  simp only [owed, Bool.and_eq_true, decide_eq_true_eq] at o ⊢; omega

end SpanishLaw.Public.LocalGovernment
