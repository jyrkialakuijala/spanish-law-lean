import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Transparency: who is bound, access to public information, limits, time limits, complaint, penalties of good government

Conflicts of interest of high officials and incompatibilities of public staff are in `ConflictsOfInterest`.
COVERS L:2013:19 2-3, 12-20, 22-26, 28-30, 32, da-1, da-4
LEFT OUT L:2013:19 1, 4-11, 21, 27, 31, 33-40, da-2, da-3: aim, active publicity, information units, organs and conduct of proceedings, organisation of the Council
LEFT OUT L:2013:19 14, 22: publication of decisions that apply a limit, electronic form of access
LEFT OUT L:2015:39 24, 122: treated in `AdministrativeReview`; here only the day of silence and the late decision
LEFT OUT L:2013:19 25, 26, 28, 29: elected office held besides, list of principles and of infringements
LEFT OUT L:2013:19 30: order of the disciplinary and other proceedings, duty to pay back
-/

namespace SpanishLaw.Public.Transparency

open SpanishLaw.Core

/-! ## Who is bound -/

/-- [L:2013:19 art. 2] «Las corporaciones de Derecho Público, en lo relativo a sus actividades sujetas a Derecho Administrativo.» «La Casa de su Majestad el Rey, el Congreso de los Diputados, el Senado, el Tribunal Constitucional y el Consejo General del Poder Judicial»
    «en relación con sus actividades sujetas a Derecho Administrativo» «Las sociedades mercantiles en cuyo capital social la participación, directa o indirecta, de las entidades previstas en este artículo sea superior al 50 por 100.»
    [L:2013:19 art. 3] «Los partidos políticos, organizaciones sindicales y organizaciones empresariales.» «Las entidades privadas que perciban durante el período de un año ayudas o subvenciones públicas en una cuantía superior a 100.000 euros o cuando al menos el 40 % del total de sus ingresos anuales tengan carácter de ayuda o subvención pública, siempre que alcancen como mínimo la cantidad de 5.000 euros.»
    `stateAdministration` stands for letters a to d, h and i of the State; `regionalOrLocal` for the same of a region or a town; `constitutionalOrgan` for letter f. -/
inductive Body where
  | stateAdministration | regionalOrLocal
  | publicCorporation | constitutionalOrgan
  | company (publicShare : BasisPoints)
  | partyUnionOrEmployers
  | privateEntity (aidInYear income : NatCents)
  deriving DecidableEq, Repr

inductive Regime where
  | full            -- publicity and access
  | publicityOnly   -- chapter II alone
  | outside
  deriving DecidableEq, Repr

/-- `administrative`: the information concerns an activity under administrative law. -/
def Body.regime (b : Body) (administrative : Bool) : Regime :=
  match b with
  | .stateAdministration | .regionalOrLocal => .full
  | .publicCorporation | .constitutionalOrgan => if administrative then .full else .outside
  | .company share => if 5000 < share then .full else .outside
  | .partyUnionOrEmployers => .publicityOnly
  | .privateEntity aid income => if euros 100000 < aid ∨ (euros 5000 ≤ aid ∧ 40 * income ≤ 100 * aid) then .publicityOnly else .outside

/-- Nobody can ask a party, a union or a subsidised firm for information under this act: chapter III, the right of access, does not reach them.
    [L:2013:19 art. 3] «Las disposiciones del capítulo II de este título serán también aplicables a:» -/
theorem no_access_against_private (aid income : NatCents) (a : Bool) :
    (Body.privateEntity aid income).regime a ≠ .full ∧ Body.partyUnionOrEmployers.regime a ≠ .full := by
  refine ⟨?_, by simp [Body.regime]⟩
  unfold Body.regime; dsimp only; split <;> simp

/-- A company held half and half is outside: the share must exceed 50 %. -/
example : (Body.company 5000).regime true = .outside ∧ (Body.company 5001).regime false = .full := by decide

/-- A small association that lives on 4,999 euros of aid is outside, with 5,000 euros it is inside. -/
example : (Body.privateEntity (euros 4999) (euros 4999)).regime false = .outside ∧ (Body.privateEntity (euros 5000) (euros 12500)).regime false = .publicityOnly := by decide

/-! ## The request -/

/-- [L:2013:19 art. 12] «Todas las personas tienen derecho a acceder a la información pública» [L:2013:19 art. 13] «los contenidos o documentos, cualquiera que sea su formato o soporte, que obren en poder de alguno de los sujetos incluidos en el ámbito de aplicación de este título y que hayan sido elaborados o adquiridos en el ejercicio de sus funciones»
    [L:2013:19 art. 17] «El solicitante no está obligado a motivar su solicitud de acceso a la información.» «No obstante, la ausencia de motivación no será por si sola causa de rechazo de la solicitud.»
    No field for nationality, interest or reason: none is asked for. -/
structure Request where
  heldByBody : Bool
  competentKnown : Bool             -- the body knows who holds what it does not hold itself
  madeOrObtainedInOffice : Bool
  mainlyMadeByAnother : Bool        -- wholly or in its main part made by another body
  informationIdentified : Bool      -- one can tell which information is meant
  identifiesApplicant : Bool
  givesContact : Bool
  inPreparation : Bool              -- letter a
  auxiliary : Bool                  -- letter b
  needsReworking : Bool             -- letter c
  repetitiveOrAbusive : Finding     -- letter e
  deriving DecidableEq, Repr

/-- What the body first does with a request. -/
inductive Entry where
  | examine | inadmissible | sendOn | notPublicInformation | correct
  | clarify          -- the applicant is asked to say what is meant
  | authorDecides    -- the body that made the information decides on access
  deriving DecidableEq, Repr

/-- [L:2013:19 art. 18] «Se inadmitirán a trámite, mediante resolución motivada, las solicitudes: a) Que se refieran a información que esté en curso de elaboración o de publicación general.» «información que tenga carácter auxiliar o de apoyo como la contenida en notas, borradores, opiniones, resúmenes, comunicaciones e informes internos»
    «información para cuya divulgación sea necesaria una acción previa de reelaboración» «Dirigidas a un órgano en cuyo poder no obre la información cuando se desconozca el competente.» «Que sean manifiestamente repetitivas o tengan un carácter abusivo no justificado con la finalidad de transparencia de esta Ley.»
    [L:2013:19 art. 19] «Si la solicitud se refiere a información que no obre en poder del sujeto al que se dirige, éste la remitirá al competente, si lo conociera, e informará de esta circunstancia al solicitante.»
    «Cuando la solicitud no identifique de forma suficiente la información, se pedirá al solicitante que la concrete» «haya sido elaborada o generada en su integridad o parte principal por otro, se le remitirá la solicitud a éste para que decida sobre el acceso»
    Reading adopted: the body that holds the information first sees whether the request can be understood, then sends it to the author.
    Reading adopted: a request without identity or address is sent back for correction (article 17.2 asks for them, no ground of inadmission names them). -/
def Request.entry (r : Request) : Option Entry :=
  if !r.heldByBody then some (if r.competentKnown then .sendOn else .inadmissible)
  else if !r.madeOrObtainedInOffice then some .notPublicInformation
  else if !(r.identifiesApplicant && r.givesContact) then some .correct
  else if !r.informationIdentified then some .clarify
  else if r.mainlyMadeByAnother then some .authorDecides
  else if r.inPreparation || r.auxiliary || r.needsReworking then some .inadmissible
  else r.repetitiveOrAbusive.decide .inadmissible .examine

/-- A request sent to the wrong office is refused only when that office does not know the right one. -/
theorem wrong_office (r : Request) (h : r.heldByBody = false) : r.entry = some .inadmissible ↔ r.competentKnown = false := by
  unfold Request.entry; rw [h]; cases r.competentKnown <;> simp

/-! ## Limits -/

/-- [L:2013:19 art. 14] «El derecho de acceso podrá ser limitado cuando acceder a la información suponga un perjuicio para:» -/
inductive ProtectedInterest where
  | nationalSecurity | defence | foreignRelations | publicSafety
  | punishmentOfOffences | equalityOfParties | inspection
  | commercialInterests | economicPolicy | professionalSecrecyAndIntellectualProperty
  | confidentialDecisionMaking | environment
  deriving DecidableEq, Repr

inductive Answer where
  | all | part | refused
  deriving DecidableEq, Repr

/-- `harm`: access would harm a protected interest; `superior`: a public or private interest outweighs it in the case; `wholeAffected`: nothing remains outside the limit; `restMakesSense`: what remains is neither distorted nor meaningless.
    [L:2013:19 art. 14] «La aplicación de los límites será justificada y proporcionada a su objeto y finalidad de protección y atenderá a las circunstancias del caso concreto, especialmente a la concurrencia de un interés público o privado superior que justifique el acceso.»
    [L:2013:19 art. 16] «se concederá el acceso parcial previa omisión de la información afectada por el límite salvo que de ello resulte una información distorsionada o que carezca de sentido» -/
def answerUnderLimit (harm superior : Finding) (wholeAffected restMakesSense : Bool) : Option Answer :=
  match harm, superior with
  | .denied, _ => some .all
  | .unassessed, _ => none
  | .established, .established => some .all
  | .established, .unassessed => none
  | .established, .denied => some (if !wholeAffected && restMakesSense then .part else .refused)

/-- No limit of article 14 works by itself: a refusal needs a harm found and a superior interest denied. -/
theorem refusal_needs_two_findings (h s : Finding) (w r : Bool) (k : answerUnderLimit h s w r = some .refused) :
    h = .established ∧ s = .denied := by
  cases h <;> cases s <;> simp_all [answerUnderLimit]

/-- Personal data in the information asked for. `identifyingOnly`: names tied to the organisation or public activity of the body.
    [L:2013:19 art. 15] «datos personales que revelen la ideología, afiliación sindical, religión o creencias» «datos personales que hagan referencia al origen racial, a la salud o a la vida sexual, incluyese datos genéticos o biométricos o contuviera datos relativos a la comisión de infracciones penales o administrativas que no conllevasen la amonestación pública al infractor»
    «datos meramente identificativos relacionados con la organización, funcionamiento o actividad pública del órgano» -/
inductive PersonalData where
  | none | beliefs | sensitive | identifyingOnly | other
  deriving DecidableEq, Repr

inductive Consent where
  | absent | express | expressInWriting
  deriving DecidableEq, Repr

/-- `privacyPrevails`: the outcome of the weighing. `anonymised`: names removed so that nobody can be identified. Only `beliefs` looks at earlier publication by the person, only `sensitive` at a rule with the rank of statute.
    [L:2013:19 art. 15] «el acceso únicamente se podrá autorizar en caso de que se contase con el consentimiento expreso y por escrito del afectado, a menos que dicho afectado hubiese hecho manifiestamente públicos los datos con anterioridad a que se solicitase el acceso»
    «el acceso solo se podrá autorizar en caso de que se cuente con el consentimiento expreso del afectado o si aquel estuviera amparado por una norma con rango de ley»
    «Con carácter general, y salvo que en el caso concreto prevalezca la protección de datos personales u otros derechos constitucionalmente protegidos sobre el interés público en la divulgación que lo impida, se concederá el acceso» «previa ponderación suficientemente razonada del interés público en la divulgación de la información y los derechos de los afectados»
    «No será aplicable lo establecido en los apartados anteriores si el acceso se efectúa previa disociación de los datos de carácter personal» -/
def dataAllow (d : PersonalData) (anonymised : Bool) (c : Consent) (madePublic statute : Bool) (privacyPrevails : Finding) : Option Bool :=
  if anonymised then some true else
  match d with
  | .none => some true
  | .beliefs => some (c == .expressInWriting || madePublic)
  | .sensitive => some (c != .absent || statute)
  | .identifyingOnly | .other => privacyPrevails.decide false true

/-- A statute can open health data but not beliefs: for these the act names consent in writing and earlier publication only. -/
theorem statute_does_not_open_beliefs (f : Finding) (c : Consent) (h : c ≠ .expressInWriting) :
    dataAllow .beliefs false c false true f = some false ∧ dataAllow .sensitive false c false true f = some true := by
  cases c <;> simp_all [dataAllow]

/-- Removing the identity opens every kind of data, whatever the weighing would have said. -/
theorem anonymised_opens (d : PersonalData) (c : Consent) (m s : Bool) (f : Finding) : dataAllow d true c m s f = some true := by simp [dataAllow]

/-! ## Time limits, silence and delivery -/

/-- Last day to notify the decision. `received`: the day the competent organ got the request; `extended`: extension for volume or complexity, notified beforehand; `suspended`: days the term stood still for a clarification or for the statements of a third party.
    [L:2013:19 art. 20] «en el plazo máximo de un mes desde la recepción de la solicitud por el órgano competente para resolver» «Este plazo podrá ampliarse por otro mes en el caso de que el volumen o la complejidad de la información que se solicita así lo hagan necesario y previa notificación al solicitante.»
    [L:2013:19 art. 19] «en un plazo de diez días, con indicación de que, en caso de no hacerlo, se le tendrá por desistido, así como de la suspensión del plazo para dictar resolución» «hasta que se hayan recibido las alegaciones o haya transcurrido el plazo para su presentación»
    Reading adopted: the days of suspension are added to the end of the month, and a last day that is not a working day moves on. -/
def decisionDue (p : Place) (received : Date) (extended : Bool) (suspended : Nat) : Date :=
  rollForward p.adminDay searchDays ((received.addMonths (if extended then 2 else 1)).addDays suspended)

/-- [L:2013:19 art. 19] «se les concederá un plazo de quince días para que puedan realizar las alegaciones que estimen oportunas» -/
def thirdPartyDue (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 15

/-- [L:2013:19 art. 19] «se pedirá al solicitante que la concrete en un plazo de diez días» -/
def clarificationDue (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 10

inductive Outcome where
  | granted | refusedExpressly | refusedBySilence | pending
  deriving DecidableEq, Repr

/-- `decision`: day of notification and whether it grants. A decision notified late is still a decision, but silence has already opened the way to a complaint.
    [L:2013:19 art. 20] «Transcurrido el plazo máximo para resolver sin que se haya dictado y notificado resolución expresa se entenderá que la solicitud ha sido desestimada.» -/
def outcome (due today : Date) (decision : Option (Date × Bool)) : Outcome :=
  match decision with
  | some (d, grants) => if d ≤ today then (if grants then .granted else .refusedExpressly) else if due < today then .refusedBySilence else .pending
  | none => if due < today then .refusedBySilence else .pending

/-- Silence never gives access. -/
theorem silence_never_grants (due today : Date) : outcome due today none ≠ .granted := by
  unfold outcome; dsimp only; split <;> simp

/-- Request received on 30 January 2026: the month ends on the last day of February, a Saturday, so on Monday 2 March; silence from 3 March. -/
example : decisionDue .plain ⟨2026, 1, 30⟩ false 0 = ⟨2026, 3, 2⟩ ∧ outcome ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ none = .pending ∧ outcome ⟨2026, 3, 2⟩ ⟨2026, 3, 3⟩ none = .refusedBySilence := by decide

/-- Reasons owed. [L:2013:19 art. 20] «Serán motivadas las resoluciones que denieguen el acceso, las que concedan el acceso parcial o a través de una modalidad distinta a la solicitada y las que permitan el acceso cuando haya habido oposición de un tercero.» -/
def reasonsOwed (a : Answer) (otherForm thirdPartyOpposed : Bool) : Bool := a != .all || otherForm || thirdPartyOpposed

/-- State of the third party's action before the court. -/
inductive ThirdPartyAction where
  | noOpposition
  | termRunning
  | termExpiredUnused
  | pending
  | decidedForAccess
  | decidedAgainstAccess
  deriving DecidableEq, Repr

/-- When information that was granted may be handed over.
    [L:2013:19 art. 22] «Si ha existido oposición de tercero, el acceso sólo tendrá lugar cuando, habiéndose concedido dicho acceso, haya transcurrido el plazo para interponer recurso contencioso administrativo sin que se haya formalizado o haya sido resuelto confirmando el derecho a recibir la información.» -/
def mayHandOver : ThirdPartyAction → Bool
  | .noOpposition | .termExpiredUnused | .decidedForAccess => true
  | .termRunning | .pending | .decidedAgainstAccess => false

/-- [L:2013:19 art. 22] «Cuando no pueda darse el acceso en el momento de la notificación de la resolución deberá otorgarse, en cualquier caso, en un plazo no superior a diez días.» For cases without opposition of a third party. -/
def deliveryDue (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 10

/-- What the applicant pays: access is free; only copies or a change of format can be charged under the rules on fees.
    [L:2013:19 art. 22] «El acceso a la información será gratuito. No obstante, la expedición de copias o la trasposición de la información a un formato diferente al original podrá dar lugar a la exigencia de exacciones» -/
def mayCharge (copiesOrNewFormat : Bool) : Bool := copiesOrNewFormat

/-- An applicant who is a party to pending proceedings asks for their file under the rules of those proceedings, and matters with an access regime of their own follow it, this act only filling gaps.
    [L:2013:19 art. da-1] «La normativa reguladora del correspondiente procedimiento administrativo será la aplicable al acceso por parte de quienes tengan la condición de interesados en un procedimiento administrativo en curso a los documentos que se integren en el mismo.» «Se regirán por su normativa específica, y por esta Ley con carácter supletorio, aquellas materias que tengan previsto un régimen jurídico específico de acceso a la información.» -/
inductive AccessRules where
  | thisAct | rulesOfTheProceedings | ownRulesThenThisAct
  deriving DecidableEq, Repr

def accessRules (partyToPendingProceedings ownRegime : Bool) : AccessRules :=
  if partyToPendingProceedings then .rulesOfTheProceedings else if ownRegime then .ownRulesThenThisAct else .thisAct

/-! ## The complaint -/

inductive Remedy where
  | councilOrCourt          -- optional complaint to the Council, or the court at once
  | regionalOrganOrCourt
  | courtOnly
  deriving DecidableEq, Repr

/-- `councilByAgreement`: the region has given these complaints to the Council; `assemblyLike`: a regional parliament or a regional institution similar to the Council of State, the Economic and Social Council, the Court of Audit or the Ombudsman.
    [L:2013:19 art. 23] «No obstante lo dispuesto en el apartado anterior, contra las resoluciones dictadas por los órganos previstos en el artículo 2.1.f) sólo cabrá la interposición de recurso contencioso-administrativo»
    [L:2013:19 art. 24] «con carácter potestativo y previo a su impugnación en vía contencioso-administrativa» «salvo en aquellos supuestos en que las Comunidades Autónomas atribuyan dicha competencia a un órgano específico, de acuerdo con lo establecido en la disposición adicional cuarta de esta Ley»
    [L:2013:19 art. 20] «son recurribles directamente ante la Jurisdicción Contencioso-administrativa, sin perjuicio de la posibilidad de interposición de la reclamación potestativa prevista en el artículo 24»
    [L:2013:19 art. da-4] «al órgano independiente que determinen las Comunidades Autónomas» «No obstante lo dispuesto en el párrafo anterior, contra las resoluciones dictadas por las Asambleas Legislativas y las instituciones análogas» «Las Comunidades Autónomas podrán atribuir la competencia para la resolución de la reclamación prevista en el artículo 24 al Consejo de Transparencia y Buen Gobierno.» -/
def remedy (constitutionalOrgan regionalOrLocal assemblyLike councilByAgreement : Bool) : Remedy :=
  if constitutionalOrgan || assemblyLike then .courtOnly
  else if regionalOrLocal && !councilByAgreement then .regionalOrganOrCourt
  else .councilOrCourt

/-- Last day of the complaint. `start`: the day of notification, or the day on which silence takes effect: the last day of the term to decide (reading adopted from [L:2015:39 art. 24] «Los mismos producen efectos desde el vencimiento del plazo máximo»).
    [L:2013:19 art. 24] «en el plazo de un mes a contar desde el día siguiente al de la notificación del acto impugnado o desde el día siguiente a aquel en que se produzcan los efectos del silencio administrativo» -/
def complaintDue (p : Place) (start : Date) : Date := adminExpiry p start (.months 1)

/-- [L:2013:19 art. 24] «El plazo máximo para resolver y notificar la resolución será de tres meses, transcurrido el cual, la reclamación se entenderá desestimada.» -/
def complaintDecisionDue (p : Place) (filed : Date) : Date := adminExpiry p filed (.months 3)

/-- Whether a complaint against silence is still in time under the common rules on the administrative appeal: [L:2015:39 art. 122] «Si el acto no fuera expreso el solicitante y otros posibles interesados podrán interponer recurso de alzada en cualquier momento a partir del día siguiente a aquel en que, de acuerdo con su normativa específica, se produzcan los efectos del silencio administrativo.» -/
def commonAppealInTime (silenceEffect filed : Date) : Bool := decide (silenceEffect < filed)

/-- FINDING: the complaint takes the place of the administrative appeals, and their rules govern it, but against silence it is lost after a month while the appeal it replaces can be lodged at any time. The way is not shut for good: the body still owes a decision, a late refusal opens a new month, and the court can be asked at once.
    The month stands by the reading that the special term of article 24.2 was not repealed by the later common act, which leaves room for special statutes only in its first additional provision. [L:2015:39 art. 24] «la resolución expresa posterior al vencimiento del plazo se adoptará por la Administración sin vinculación alguna al sentido del silencio»
    [L:2013:19 art. 23] «La reclamación prevista en el artículo siguiente tendrá la consideración de sustitutiva de los recursos administrativos» [L:2013:19 art. 24] «La tramitación de la reclamación se ajustará a lo dispuesto en materia de recursos» (of an act of 1992, now repealed) -/
theorem silence_complaint_lost_after_a_month :
    ∃ effect filed : Date, commonAppealInTime effect filed = true ∧ ¬ filed ≤ complaintDue .plain effect :=
  ⟨⟨2026, 3, 2⟩, ⟨2026, 4, 7⟩, by decide⟩

/-- The King's House, the Houses of Parliament and the other organs of article 2.1.f answer to the court alone. -/
theorem constitutional_organs_court_only (r a c : Bool) : remedy true r a c = .courtOnly := by simp [remedy]

/-- Refusal notified on 31 July 2026: the complaint ends on Monday 31 August; August is not excluded from an administrative term. Filed that day it is dismissed by silence if nothing is notified by 30 November. -/
example : complaintDue .plain ⟨2026, 7, 31⟩ = ⟨2026, 8, 31⟩ ∧ complaintDecisionDue .plain ⟨2026, 8, 31⟩ = ⟨2026, 11, 30⟩ := by decide

/-! ## Good government: penalties of high officials -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

inductive Penalty where
  | reprimand | declaredAndPublished | lossOfCompensation | dismissal | barredFromHighOffice
  deriving DecidableEq, Repr

/-- Whether a penalty can follow; for a serious infringement the authority picks some of the first two, for a very serious one all apply. `leftOffice`: the person has already left.
    [L:2013:19 art. 25] «a los miembros del Gobierno, a los Secretarios de Estado y al resto de los altos cargos de la Administración General del Estado» [L:2013:19 art. 28] «Constituyen infracciones muy graves las siguientes conductas cuando sean culpables:» [L:2013:19 art. 29] «La comisión de una infracción grave cuando el autor hubiera sido sancionado por dos infracciones graves a lo largo del año anterior»
    A breach of the principles of [L:2013:19 art. 26] is only a minor infringement: [L:2013:19 art. 29] «el incumplimiento de los principios de actuación del artículo 26.2.b) cuando ello no constituya infracción grave o muy grave o la conducta no se encuentre tipificada en otra norma»
    [L:2013:19 art. 30] «Las infracciones leves serán sancionadas con una amonestación.» «algunas de las siguientes sanciones: a) La declaración del incumplimiento y su publicación en el «Boletín Oficial del Estado» o diario oficial que corresponda. b) La no percepción, en el caso de que la llevara aparejada, de la correspondiente indemnización para el caso de cese en el cargo.»
    «Los sancionados por la comisión de una infracción muy grave serán destituidos del cargo que ocupen salvo que ya hubiesen cesado» -/
def penaltyPossible (g : Gravity) (leftOffice : Bool) : Penalty → Bool
  | .reprimand => g == .minor
  | .declaredAndPublished | .lossOfCompensation => g != .minor
  | .dismissal => g == .verySerious && !leftOffice
  | .barredFromHighOffice => g == .verySerious

/-- [L:2013:19 art. 30] «no podrán ser nombrados para ocupar ningún puesto de alto cargo o asimilado durante un periodo de entre cinco y diez años» -/
def barYearsAllowed (years : Nat) : Bool := decide (5 ≤ years) && decide (years ≤ 10)

/-- Limitation of the infringement and, with the same figures, of the penalty.
    [L:2013:19 art. 32] «cinco años para las infracciones muy graves, tres años para las graves y un año para las leves» -/
def Gravity.limitationYears : Gravity → Nat
  | .minor => 1
  | .serious => 3
  | .verySerious => 5

/-- Leaving office saves from dismissal but not from the bar on new appointments. -/
theorem leaving_does_not_escape_the_bar :
    penaltyPossible .verySerious true .dismissal = false ∧ penaltyPossible .verySerious true .barredFromHighOffice = true := by decide

end SpanishLaw.Public.Transparency
