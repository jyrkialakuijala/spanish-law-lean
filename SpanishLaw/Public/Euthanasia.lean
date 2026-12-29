import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Help to die: who can ask, the two requests, the steps and their terms

Ley Orgánica 3/2021. The medical notions (grave and incurable illness, grave, chronic and disabling suffering) are assessed by the doctor and are an input.

COVERS LO:2021:3 3-19, da-1, da-2, da-5
LEFT OUT LO:2021:3 3: definitions of the illness and of the persons
LEFT OUT LO:2021:3 12: contents of the two documents
LEFT OUT LO:2021:3 8: that the doctor in charge also explains the information himself
LEFT OUT LO:2021:3 15: security of the files
LEFT OUT LO:2021:3 17: creation and rules of the commissions, left to the regions
LEFT OUT L:2015:39 30: terms in hours
LEFT OUT LO:2021:3 18: reports and advice of the commission
-/

namespace SpanishLaw.Public.Euthanasia

open SpanishLaw.Core

/-- Link with Spain; one of three is enough.
    [LO:2021:3 art. 5] «Tener la nacionalidad española o residencia legal en España o certificado de empadronamiento que acredite un tiempo de permanencia en territorio español superior a doce meses, tener mayoría de edad y ser capaz y consciente en el momento de la solicitud.» -/
structure Person where
  spanish : Bool
  legalResident : Bool
  /-- Months on the municipal register, one begun counted as a whole one, for the text wants more than twelve: twelve months and a day are 13 here. -/
  registeredMonths : Nat
  adult : Bool
  /-- Capable and conscious when asking. -/
  capable : Bool
  /-- One of the two states of illness, certified by the doctor in charge. -/
  illness : Finding
  /-- An advance document that asks for this help, signed earlier. -/
  advanceDocument : Bool
  deriving Repr

def Person.linked (p : Person) : Bool := p.spanish || p.legalResident || decide (12 < p.registeredMonths)

/-- Steps that the person takes. [LO:2021:3 art. 5] «Haber formulado dos solicitudes de manera voluntaria y por escrito, o por otro medio que permita dejar constancia, y que no sea el resultado de ninguna presión externa, dejando una separación de al menos quince días naturales entre ambas. Si el médico responsable considera que la pérdida de la capacidad de la persona solicitante
    para otorgar el consentimiento informado es inminente, podrá aceptar cualquier periodo menor que considere apropiado» «Prestar consentimiento informado previamente a recibir la prestación de ayuda para morir.» -/
structure Requests where
  first : Date
  second : Date
  /-- The doctor accepts a shorter time because the capacity is about to be lost. -/
  shorterAccepted : Bool
  /-- Not the result of any pressure from outside. -/
  free : Bool
  informedInWriting : Bool
  consent : Bool
  deriving DecidableEq, Repr

/-- First day for the second request. -/
def secondFrom (first : Date) : Date := first.addDays 15

def Requests.complete (r : Requests) : Bool := r.free && r.informedInWriting && r.consent && (decide (secondFrom r.first ≤ r.second) || (r.shorterAccepted && decide (r.first ≤ r.second)))

/-- Whether the conditions are met: with two requests, or by the earlier document when the person can no longer decide.
    [LO:2021:3 art. 5] «No será de aplicación lo previsto en las letras b), c) y e) del apartado anterior en aquellos casos en los que el médico responsable certifique que el paciente no se encuentra en el pleno uso de sus facultades» «y haya suscrito con anterioridad un documento de instrucciones previas, testamento vital, voluntades anticipadas o documentos equivalentes legalmente reconocidos»
    [LO:2021:3 art. 6] «El documento deberá firmarse en presencia de un profesional sanitario que lo rubricará.» «podrá revocar su solicitud en cualquier momento»
    For the person without capacity another adult hands in the document, or the doctor: «podrá ser presentada al médico responsable por otra persona mayor de edad y plenamente capaz» «En caso de que no exista ninguna persona que pueda presentar la solicitud en nombre del paciente, el médico que lo trata podrá presentar la solicitud de eutanasia.»
    [LO:2021:3 art. 9] «el médico responsable está obligado a aplicar lo previsto en las instrucciones previas o documento equivalente» -/
def mayReceive (p : Person) (r : Option Requests) (revoked : Bool) : Bool :=
  p.linked && p.adult && p.illness.isEstablished && !revoked &&
    if p.capable then (match r with
      | some q => q.complete
      | none => false)
    else p.advanceDocument

/-- Parents can never ask for a child. -/
theorem never_for_minors (p : Person) (r : Option Requests) (b : Bool) (h : p.adult = false) : mayReceive p r b = false := by simp [mayReceive, h]

/-- One who has lost capacity and left no document cannot be helped, whoever asks for him. -/
theorem no_document_no_help (p : Person) (r : Option Requests) (b : Bool) (h : p.capable = false) (k : p.advanceDocument = false) : mayReceive p r b = false := by simp [mayReceive, h, k]

/-- FINDING: art. 5.2 sets aside letters b), c) and e) for the person without capacity, but not letter a), which wants him capable and conscious when he asks. The request is not the old document, but what another hands in later with it (art. 6.4), so that read to the letter the case of art. 5.2 could never arise. Here capacity is not asked in that case, as the rest of art. 5.2 supposes. -/
theorem letter_a_would_empty_the_exception (p : Person) (capableAsLetterA : Bool) (h : p.capable = false) (k : capableAsLetterA = p.capable) (r : Option Requests) (b : Bool) :
    (capableAsLetterA && mayReceive p r b) = false := by simp [k, h]

/-! ## Terms -/

/-- Last day to refuse, in writing and with reasons. [LO:2021:3 art. 7] «Las denegaciones de la prestación de ayuda para morir deberán realizarse siempre por escrito y de manera motivada por el médico responsable.» «en el plazo máximo de diez días naturales desde la primera solicitud» -/
def refusalBy (firstRequest : Date) : Date := firstRequest.addDays 10

/-- Last day to complain to the commission. [LO:2021:3 art. 7] «en el plazo máximo de quince días naturales una reclamación ante la Comisión de Garantía y Evaluación competente»
    Reading adopted: the commission is an administrative body ([LO:2021:3 art. 17] «tendrán la naturaleza de órgano administrativo»), so a last day that is no working day moves to the next one: [L:2015:39 art. 30] «Cuando el último día del plazo sea inhábil, se entenderá prorrogado al primer día hábil siguiente.» -/
def complaintBy (p : Place) (refused : Date) : Date := adminExpiry p refused (.days 15)

/-- Last day for the doctor who refused to send the two documents to the commission, whether or not the patient complains. The act does not call these five days calendar days; reading adopted as in `ControlStep.lastDay`: working days.
    [LO:2021:3 art. 7] «con independencia de que se haya formulado o no una reclamación ante la Comisión de Garantía y Evaluación competente, deberá remitir, en el plazo de cinco días contados a partir de que se le haya notificado la denegación al paciente, los dos documentos especificados en el artículo 12» -/
def refusalPapersBy (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 5

/-- A refusal: in writing, with reasons, in time, and telling the patient that he can complain. -/
def refusalInOrder (firstRequest on : Date) (written reasoned toldOfComplaint : Bool) : Bool := written && reasoned && toldOfComplaint && decide (on ≤ refusalBy firstRequest)

/-- Refused on Thursday 12 March 2026: papers by the 19th; the complaint until Friday 27 March. Refused on 13 March: the fifteenth day is a Saturday, and Monday the 30th is in time. -/
theorem refusal_example :
    refusalPapersBy .plain ⟨2026, 3, 12⟩ = ⟨2026, 3, 19⟩ ∧ complaintBy .plain ⟨2026, 3, 12⟩ = ⟨2026, 3, 27⟩ ∧ complaintBy .plain ⟨2026, 3, 13⟩ = ⟨2026, 3, 30⟩ := by decide

/-! ### From the first request to the control: each step with its time -/

/-- How a request can be signed. [LO:2021:3 art. 6] «debiendo estar el documento fechado y firmado por el paciente solicitante, o por cualquier otro medio que permita dejar constancia de la voluntad inequívoca de quien la solicita, así como del momento en que se solicita» «otra persona mayor de edad y plenamente capaz podrá fecharlo y firmarlo en su presencia. Dicha persona ha de mencionar el hecho de que quien demanda la prestación de ayuda para morir no se encuentra en condiciones de firmar el documento e indicar las razones.» «El documento deberá firmarse en presencia de un profesional sanitario que lo rubricará.» -/
inductive Signature where
  | byPatient
  /-- Another medium that records will and time without doubt. -/
  | otherMedium
  | byAnother (adultAndCapable inHisPresence patientCannotSign statesReasons : Bool)
  deriving DecidableEq, Repr
def Signature.valid (s : Signature) (dated beforeHealthProfessional : Bool) : Bool :=
  dated && beforeHealthProfessional && (match s with | .byPatient | .otherMedium => true | .byAnother a b c d => a && b && c && d)

/-- The steps of the doctor in charge, the consultant and the team. -/
inductive Step where
  /-- Talk with the patient on diagnosis, treatments and palliative care, after the first request. -/
  | firstTalk
  /-- The same information in writing. -/
  | writtenInformation
  /-- The talk is taken up again after the second request. -/
  | secondTalk
  /-- Doubts of the patient after the second request are answered. -/
  | doubtsAnswered
  | consultantReport
  /-- Conclusions of the consultant told to the patient. -/
  | conclusionsTold
  deriving DecidableEq, Repr

/-- The event from which the time of a step runs. -/
inductive Event where | firstRequest | secondRequest | consultantReport
  deriving DecidableEq, Repr

/-- [LO:2021:3 art. 8] «Una vez recibida la primera solicitud de prestación de ayuda para morir a la que se refiere el artículo 5.1.c), el médico responsable, en el plazo máximo de dos días naturales, una vez verificado que se cumplen los requisitos previstos en el artículo 5.1.a), c) y d), realizará con el paciente solicitante un proceso deliberativo sobre su diagnóstico, posibilidades terapéuticas y resultados esperables, así como sobre posibles cuidados paliativos» «la misma deberá facilitarse igualmente por escrito, en el plazo máximo de cinco días naturales»
    «Transcurrido el plazo previsto en el artículo 5.1.c), y una vez recibida la segunda solicitud, el médico responsable, en el plazo de dos días naturales, retomará con el paciente solicitante el proceso deliberativo al objeto de atender, en el plazo máximo de cinco días naturales, cualquier duda o necesidad de ampliación de información»
    «en el plazo máximo de diez días naturales desde la fecha de la segunda solicitud» «Las conclusiones de dicho informe deberán ser comunicadas al paciente solicitante en el plazo máximo de veinticuatro horas.»
    Reading adopted: the five days run, as the two do, from the request; the text does not name their first day. The twenty-four hours are counted as the next day. -/
def Step.from_ : Step → Event
  | .firstTalk | .writtenInformation => .firstRequest
  | .secondTalk | .doubtsAnswered | .consultantReport => .secondRequest
  | .conclusionsTold => .consultantReport
def Step.days : Step → Nat | .firstTalk | .secondTalk => 2 | .writtenInformation | .doubtsAnswered => 5 | .consultantReport => 10 | .conclusionsTold => 1

/-- Last day of a step, given the day of its event. These are times of the health service, not of a procedure before an authority: calendar days, never moved by a holiday (reading adopted). -/
def Step.lastDay (s : Step) (event : Date) : Date := civilExpiry event (.days s.days)

/-- FINDING: the act asks the doctor to verify, within two days of the first request, also the conditions of letter c) of art. 5.1, that is the two requests fifteen days apart; at that time only one can exist. Here the days on which the talk is due after the first request on 2 March 2026, and the first on which letter c) can be met. Only where the doctor shortens the wait can it be otherwise. -/
theorem letter_c_cannot_be_verified_yet : Step.firstTalk.lastDay ⟨2026, 3, 2⟩ = ⟨2026, 3, 4⟩ ∧ Step.firstTalk.lastDay ⟨2026, 3, 2⟩ < secondFrom ⟨2026, 3, 2⟩ := by decide

/-- Asking for the decision to go on: not before twenty-four hours after the talks ended. Hours since the end of the talks. [LO:2021:3 art. 8] «Transcurridas veinticuatro horas tras la finalización del proceso deliberativo al que se refiere el apartado anterior, el médico responsable recabará del paciente solicitante su decisión de continuar o desistir» -/
def mayAskDecision (hoursSinceTalksEnded : Nat) : Bool := decide (24 ≤ hoursSinceTalksEnded)

/-- What follows from the decision: if he goes on he signs the informed consent, and the team is told; relatives only if he asks. [LO:2021:3 art. 8] «el médico responsable deberá comunicar esta circunstancia al equipo asistencial, especialmente a los profesionales de enfermería, así como, en el caso de que así lo solicitara el paciente, a los familiares o allegados que señale. Igualmente, deberá recabar del paciente la firma del documento del consentimiento informado.» -/
def relativesTold (patientAsks : Bool) : Bool := patientAsks

/-- Who can be the consulting doctor. [LO:2021:3 art. 3] «facultativo con formación en el ámbito de las patologías que padece el paciente y que no pertenece al mismo equipo del médico responsable» -/
def consultantOk (doctor trainedInTheIllness sameTeam : Bool) : Bool := doctor && trainedInTheIllness && !sameTeam

/-- He must study the file and see the patient himself. [LO:2021:3 art. 8] «quien, tras estudiar la historia clínica y examinar al paciente, deberá corroborar el cumplimiento de las condiciones establecidas en el artículo 5.1, o en su caso en el 5.2» -/
def consultantReportOk (studiedFile examinedPatient : Bool) : Bool := studiedFile && examinedPatient

/-- Last day for the notice to the president of the commission, after all steps before are done. [LO:2021:3 art. 8] «Una vez cumplido lo previsto en los apartados anteriores, el médico responsable, antes de la realización de la prestación de ayuda para morir, lo pondrá en conocimiento del presidente de la Comisión de Garantía y Evaluación, en el plazo máximo de tres días hábiles» -/
def noticeBy (p : Place) (stepsDone : Date) : Date := adminDaysExpiry p stepsDone 3

/-- For the person without capacity the steps that need two requests, information and consent fall away; the consultant, the notice and the control remain. The act gives the consultant ten days from the second request, which does not exist then: no term. [LO:2021:3 art. 5] «No será de aplicación lo previsto en las letras b), c) y e) del apartado anterior» -/
def Step.due (withCapacity : Bool) : Step → Bool
  | .consultantReport | .conclusionsTold => true
  | _ => withCapacity

/-- FINDING: the consultant must also corroborate the conditions of art. 5.2, but his time runs only from the second request, which a person without capacity does not make: for the case of the earlier document the act sets him no time. -/
theorem consultant_without_a_term : Step.due false .consultantReport = true ∧ Step.consultantReport.from_ = .secondRequest ∧ (∀ s, Step.from_ s = .secondRequest → s ≠ .consultantReport → Step.due false s = false) := by
  refine ⟨rfl, rfl, ?_⟩; intro s; cases s <;> decide

/-- What was done and when, for one conscious patient. -/
structure Course where
  requests : Requests
  talk : Date
  informationWritten : Date
  secondTalk : Date
  doubtsAnswered : Date
  /-- Full hours between the end of the talks and the question. -/
  hoursBeforeDecision : Nat
  consultant : Date
  conclusionsTold : Date
  notice : Date
  deriving DecidableEq, Repr

/-- The course breaks no time limit of the act. A time overstepped by the doctors takes nothing from the patient: the act attaches no loss of the right to it, only the liability of da-2. -/
def Course.inTime (p : Place) (c : Course) : Bool :=
  c.requests.complete && decide (c.requests.first ≤ c.talk) && decide (c.talk ≤ Step.firstTalk.lastDay c.requests.first) && decide (c.informationWritten ≤ Step.writtenInformation.lastDay c.requests.first)
    && decide (c.requests.second ≤ c.secondTalk) && decide (c.secondTalk ≤ Step.secondTalk.lastDay c.requests.second) && decide (c.doubtsAnswered ≤ Step.doubtsAnswered.lastDay c.requests.second)
    && mayAskDecision c.hoursBeforeDecision && decide (c.consultant ≤ Step.consultantReport.lastDay c.requests.second) && decide (c.conclusionsTold ≤ Step.conclusionsTold.lastDay c.consultant)
    && decide (c.conclusionsTold ≤ c.notice) && decide (c.notice ≤ noticeBy p c.conclusionsTold)

/-- First request on 2 March 2026, second on the 17th, consultant on the 27th, his conclusions on the 28th, notice by 1 April. A second request on the 16th breaks the act unless the doctor accepted less time. -/
theorem course_example :
    let c : Course := ⟨⟨⟨2026, 3, 2⟩, ⟨2026, 3, 17⟩, false, true, true, true⟩, ⟨2026, 3, 4⟩, ⟨2026, 3, 7⟩, ⟨2026, 3, 19⟩, ⟨2026, 3, 22⟩, 24, ⟨2026, 3, 27⟩, ⟨2026, 3, 28⟩, ⟨2026, 4, 1⟩⟩
    c.inTime .plain = true ∧ { c with requests := { c.requests with second := ⟨2026, 3, 16⟩ } }.inTime .plain = false ∧ { c with hoursBeforeDecision := 23 }.inTime .plain = false
    ∧ { c with notice := ⟨2026, 4, 2⟩ }.inTime .plain = false := by decide

/-- The second doctor reports within ten days from the second request; if against, the way to the commission is open, with the fifteen days of `complaintBy`. [LO:2021:3 art. 8] «en el plazo máximo de diez días naturales desde la fecha de la segunda solicitud» «En caso de informe desfavorable del médico consultor sobre el cumplimiento de las condiciones del artículo 5.1, el paciente podrá recurrir a la Comisión» -/
def consultantBy (secondRequest : Date) : Date := secondRequest.addDays 10
theorem consultant_step_agrees (d : Date) : Step.consultantReport.lastDay d = consultantBy d := rfl

/-- FINDING: the term for a refusal by the doctor in charge (ten days from the first request) always ends before the second request can be made (fifteen days), unless he shortens the wait: for a refusal of what comes to light with the second request there is no term.
    Only the unfavourable report of the consulting doctor has a way of its own to the commission (art. 8.4). -/
theorem refusal_term_ends_before_second_request : refusalBy ⟨2026, 3, 2⟩ = ⟨2026, 3, 12⟩ ∧ secondFrom ⟨2026, 3, 2⟩ = ⟨2026, 3, 17⟩ ∧ refusalBy ⟨2026, 3, 2⟩ < secondFrom ⟨2026, 3, 2⟩ := by decide

/-- Steps of the previous control: the president names a doctor and a lawyer, they report, the result goes to the doctor in charge. Before it the doctor in charge has three working days for his notice.
    [LO:2021:3 art. 8] «en el plazo máximo de tres días hábiles» [LO:2021:3 art. 10] «designará, en el plazo máximo de dos días, a dos miembros de la misma, un profesional médico y un jurista» «En el plazo máximo de siete días naturales, emitirán un informe» «en el plazo máximo de dos días naturales» -/
inductive ControlStep where
  | naming | report | passingOn
  deriving DecidableEq, Repr

/-- Last day of a step that begins with the event of the day `d`. Reading adopted: the two days for the naming, which the act does not call calendar days as it does the others, are working days by the rule of the act on administrative procedure.
    [L:2015:39 art. 30] «Siempre que por Ley o en el Derecho de la Unión Europea no se exprese otro cómputo, cuando los plazos se señalen por días, se entiende que éstos son hábiles» -/
def ControlStep.lastDay (p : Place) (d : Date) : ControlStep → Date
  | .naming => adminDaysExpiry p d 2
  | .report => adminExpiry p d (.days 7)
  | .passingOn => adminExpiry p d (.days 2)

/-- What the two members of the commission say. [LO:2021:3 art. 10] «Si la decisión es favorable, el informe emitido servirá de resolución» «En los casos en que no haya acuerdo entre los dos miembros citados en el apartado 1 de este artículo, se elevará la verificación al pleno de la Comisión de Garantía y Evaluación, que decidirá definitivamente.»
    `none`: the plenary decides. -/
def verification (doctorFavourable lawyerFavourable : Bool) : Option Bool := if doctorFavourable = lawyerFavourable then some doctorFavourable else none

/-- Last day for the commission to decide on a complaint or a disagreement. Silence is a refusal, and the courts are open.
    [LO:2021:3 art. 18] «Resolver en el plazo máximo de veinte días naturales las reclamaciones» «El transcurso del plazo de veinte días naturales sin haberse dictado resolución dará derecho a los solicitantes a entender denegada su solicitud de prestación de ayuda para morir, quedando abierta la posibilidad de recurso ante la jurisdicción contencioso-administrativa.» -/
def commissionDecidesBy (p : Place) (complaint : Date) : Date := adminExpiry p complaint (.days 20)
def silenceGrants : Bool := false

/-- Who decides a complaint against an unfavourable control: the commission without the two who made it. [LO:2021:3 art. 18] «También resolverá en el plazo de veinte días naturales las reclamaciones a las que se refiere el apartado 3 del artículo 10, sin que puedan participar en la resolución de las mismas los dos miembros designados inicialmente para verificar el cumplimiento de los requisitos de la solicitud.» -/
def maySitOnComplaint (madeTheControl : Bool) : Bool := !madeTheControl

/-- Refusals and the way against each. -/
inductive Refusal where
  | byDoctorInCharge | byConsultant | byTheTwoMembers
  /-- Decision of the commission against the patient, or its silence. -/
  | byCommission
  deriving DecidableEq, Repr
inductive Remedy where | commission | administrativeCourts
  deriving DecidableEq, Repr

/-- [LO:2021:3 art. 10] «Si la decisión es desfavorable a la solicitud planteada, quedará abierta la posibilidad de reclamar en virtud de lo previsto en la letra a) del artículo 18.» «Las resoluciones de la Comisión que informen desfavorablemente la solicitud de la prestación de ayuda para morir podrán ser recurridas ante la jurisdicción contencioso-administrativa.»
    The courts deal with it as with a violation of fundamental rights: [LO:2021:3 art. da-5] «se tramitarán por el procedimiento previsto para la protección de los derechos fundamentales de la persona» -/
def Refusal.remedy : Refusal → Remedy
  | .byCommission => .administrativeCourts
  | _ => .commission

/-- Days for the complaint, `none` where the act names none. -/
def Refusal.complaintDays : Refusal → Option Nat
  | .byDoctorInCharge | .byConsultant => some 15
  | .byTheTwoMembers | .byCommission => none

/-- Every refusal by a doctor can be brought before the commission, and every one of the commission before a court. -/
theorem no_refusal_is_final (r : Refusal) : r.remedy = .commission ∨ r.remedy = .administrativeCourts := by cases r <;> simp [Refusal.remedy]
/-- FINDING: for the complaint against the two members of the commission the act names no time; the fifteen days are written for the refusal by the doctor in charge and, by reference, for the report of the consultant. -/
theorem no_time_against_the_two : Refusal.byTheTwoMembers.remedy = .commission ∧ Refusal.byTheTwoMembers.complaintDays = none := by decide

/-- Last day for the hospital to provide the help by another doctor when the commission upholds the complaint. [LO:2021:3 art. 18] «para que en el plazo máximo de siete días naturales facilite la prestación solicitada a través de otro médico del centro o de un equipo externo de profesionales sanitarios» -/
def hospitalProvidesBy (p : Place) (required : Date) : Date := adminExpiry p required (.days 7)

/-- `withdrawnOrPostponed`: he can take the request back or put the help off at any time. [LO:2021:3 art. 6] «podrá revocar su solicitud en cualquier momento, incorporándose su decisión en su historia clínica. Asimismo, podrá pedir el aplazamiento de la administración de la ayuda para morir.»
    Help needs the positive decision of the commission before: by the previous control, or on a complaint, which also overcomes the refusal of the doctor in charge or an unfavourable consultant. [LO:2021:3 art. 11] «Una vez recibida la resolución positiva» -/
def mayProceed (doctorInCharge consultant control complaintUpheld withdrawnOrPostponed : Bool) : Bool := ((doctorInCharge && consultant && control) || complaintUpheld) && !withdrawnOrPostponed

/-- Nothing is done without a positive decision of the commission. -/
theorem never_without_the_commission (a b w : Bool) : mayProceed a b false false w = false := by cases a <;> cases b <;> cases w <;> decide

/-- After the death: report within five working days, check by the commission within two months; in law the death is natural.
    [LO:2021:3 art. 12] «en el plazo máximo de cinco días hábiles después de esta» [LO:2021:3 art. 18] «Verificar en el plazo máximo de dos meses» [LO:2021:3 art. da-1] «tendrá la consideración legal de muerte natural a todos los efectos» -/
def reportBy (p : Place) (death : Date) : Date := adminDaysExpiry p death 5
def countsAsNaturalDeath : Bool := true

/-- The team stays until the death in both forms; with self-administration it watches and supports. [LO:2021:3 art. 11] «asistirán al paciente hasta el momento de su muerte» «mantendrá la debida tarea de observación y apoyo a este hasta el momento de su fallecimiento» -/
def teamStays : Bool := true

/-- Who chooses between help by the doctor and self-administration. [LO:2021:3 art. 11] «En el caso de que el paciente se encuentre consciente, este deberá comunicar al médico responsable la modalidad en la que quiere recibir la prestación de ayuda para morir.» `false`: the article names nobody who chooses. -/
def patientChoosesForm (conscious : Bool) : Bool := conscious

/-- After the death the commission works on the second document, without names. It may open the first by a simple majority in case of doubt. [LO:2021:3 art. 18] «en caso de duda, la Comisión podrá decidir por mayoría simple levantar el anonimato y acudir a la lectura del documento primero» -/
def anonymityLifted (doubt simpleMajority : Bool) : Bool := doubt && simpleMajority

/-- Members of the commission are bound to secrecy, and the centres to confidentiality; breaches of the act are punished under the general health act. [LO:2021:3 art. 19] «estarán obligados a guardar secreto sobre el contenido de sus deliberaciones» [LO:2021:3 art. 15] «adoptarán las medidas necesarias para asegurar la intimidad de las personas solicitantes de la prestación»
    [LO:2021:3 art. da-2] «quedan sometidas al régimen sancionador previsto en el capítulo VI del título I de la Ley 14/1986, General de Sanidad, sin perjuicio de las posibles responsabilidades civil, penal y profesional o estatutaria que puedan corresponder» -/
def mayDisclose : Bool := false

/-- Who may not take part. [LO:2021:3 art. 14] «No podrán intervenir en ninguno de los equipos profesionales quienes incurran en conflicto de intereses ni quienes resulten beneficiados de la práctica de la eutanasia.» It is given in public and private centres and at home, at public cost. [LO:2021:3 art. 13] «será de financiación pública» -/
def mayTakePart (conflictOfInterests benefits : Bool) : Bool := !conflictOfInterests && !benefits

/-! ## Staff -/

/-- Conscientious objection is individual, beforehand and in writing: a hospital as such has none. [LO:2021:3 art. 16] «es una decisión individual del profesional sanitario directamente implicado en su realización, la cual deberá manifestarse anticipadamente y por escrito» -/
def objectionValid (individual directlyInvolved beforehand written : Bool) : Bool := individual && directlyInvolved && beforehand && written

theorem no_objection_of_the_hospital (a b c : Bool) : objectionValid false a b c = false := by simp [objectionValid]

/-- The decision is to be autonomous. If the patient is conscious he chooses the mode. [LO:2021:3 art. 4] «Se reconoce el derecho de toda persona que cumpla los requisitos previstos en esta Ley a solicitar y recibir la prestación de ayuda para morir.» «sin intromisiones, injerencias o influencias indebidas» It is given by the staff or taken by the person. [LO:2021:3 art. 3] «La administración directa al paciente de una sustancia por parte del
    profesional sanitario competente.» «de manera que esta se la pueda auto administrar» -/
inductive Mode where
  | administeredByStaff | selfAdministered
  deriving DecidableEq, Repr

theorem worked_case :
    mayReceive ⟨false, false, 13, true, true, .established, false⟩ (some ⟨⟨2026, 3, 2⟩, ⟨2026, 3, 17⟩, false, true, true, true⟩) false = true ∧
    mayReceive ⟨false, false, 12, true, true, .established, false⟩ (some ⟨⟨2026, 3, 2⟩, ⟨2026, 3, 17⟩, false, true, true, true⟩) false = false ∧
    mayReceive ⟨true, false, 0, true, true, .established, false⟩ (some ⟨⟨2026, 3, 2⟩, ⟨2026, 3, 16⟩, false, true, true, true⟩) false = false := by decide

end SpanishLaw.Public.Euthanasia
