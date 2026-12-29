import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Labour.Whistleblowing

/-!
# Reporting breaches: how an oral report is recorded, and the channels of the financial supervisors

Voice messages, calls and meetings in the internal channel: warning, consent, recording or transcript, correction by the reporter. The reports of anybody, and so of the
staff of a bank or investment firm, to the Banco de España and to the securities commission (*CNMV*): who, how, with or without a name, what the authority answers, who
learns the name, and what an employer may not do. The internal system itself is in `Labour/Whistleblowing`.

COVERS L:2023:2 7
COVERS L:2014:10 119-122
COVERS L:2023:6 274-278
LEFT OUT L:2014:10 119, 121: what the bank publishes on its website, data sent under the general rules on data protection
LEFT OUT L:2023:6 274, 276: the long list of EU regulations whose breach can be reported
LEFT OUT L:2023:6 278: it only lets the ministry and the commission fill in details
-/

namespace SpanishLaw.Labour.OralReportsAndSupervisors

open SpanishLaw.Core

/-! ## Oral reports in the internal channel -/

/-- How somebody reports by word of mouth. -/
inductive OralWay where
  | telephone | voiceMessage
  /-- Meeting in person, which the reporter can demand. -/
  | meeting
  deriving DecidableEq, Repr

/-- How the report is put down. -/
inductive Record where
  /-- `goodFormat`: safe, durable and accessible. -/
  | recording (goodFormat : Bool)
  /-- `completeAndExact`: word for word, and by the staff who handle reports. -/
  | transcript (completeAndExact offeredForCheckAndSignature : Bool)
  /-- A summary, or a note from memory. -/
  | summary
  | nothing
  deriving DecidableEq, Repr

/-- What happened around an oral report. -/
structure OralReport where
  way : OralWay
  record : Record
  /-- The reporter agreed beforehand to this form. -/
  consented : Bool
  /-- He was warned that he would be recorded. -/
  warnedOfRecording : Bool
  /-- He was told how his data are processed. -/
  toldOfDataProcessing : Bool
  /-- He was told of the outside channels of the authorities. -/
  toldOfExternalChannels : Bool
  deriving DecidableEq, Repr

/-- Whether the record is one of the two that the act allows. The transcript is offered to the reporter to check, correct and accept by signature; for a recording there is no such offer. This stands beside his rights over his data: [L:2023:2 art. 7] «Sin perjuicio de los derechos que le corresponden de acuerdo a la normativa sobre protección de datos».
[L:2023:2 art. 7] «mediante una grabación de la conversación en un formato seguro, duradero y accesible» «a través de una transcripción completa y exacta de la conversación realizada por el personal responsable de tratarla.» «se ofrecerá al informante la oportunidad de comprobar, rectificar y aceptar mediante su firma la transcripción de la conversación.» -/
def Record.allowed : Record → Bool
  | .recording good => good
  | .transcript exact offered => exact && offered
  | _ => false

def Record.isRecording : Record → Bool
  | .recording _ => true
  | _ => false

/-- [L:2023:2 art. 7] «Las comunicaciones verbales, incluidas las realizadas a través de reunión presencial, telefónicamente o mediante sistema de mensajería de voz, deberán documentarse de alguna de las maneras siguientes, previo consentimiento del informante» «se advertirá al informante de que la comunicación será grabada y se le informará del tratamiento de sus datos» «a quienes realicen la comunicación a través de canales internos se les informará, de forma clara y accesible, sobre los canales externos de información ante las autoridades competentes» -/
def OralReport.lawful (r : OralReport) : Bool :=
  r.record.allowed && r.consented && (!r.record.isRecording || r.warnedOfRecording) && r.toldOfDataProcessing && r.toldOfExternalChannels

/-- What to do if the reporter refuses both forms. The act demands a record and demands his consent to it: `none`. -/
def withoutConsent (refusesRecording refusesTranscript : Bool) : Option Record :=
  if !refusesTranscript then some (.transcript true true) else if !refusesRecording then some (.recording true) else none

/-- Last day for the meeting that the reporter asked for. The days are not called working days. [L:2023:2 art. 7] «A solicitud del informante, también podrá presentarse mediante una reunión presencial dentro del plazo máximo de siete días.» -/
def meetingBy (asked : Date) : Date := civilExpiry asked (.days 7)

/-- Where he gets the notices: he chooses. [L:2023:2 art. 7] «podrá indicar un domicilio, correo electrónico o lugar seguro a efectos de recibir las notificaciones.» -/
inductive NoticePlace where
  | home | email | safePlace | officeDesk
  deriving DecidableEq, Repr
def noticeGoesTo (chosen : NoticePlace) : NoticePlace := chosen

/-- A report of somebody without a name is taken and followed up too. [L:2023:2 art. 7] «permitirán incluso la presentación y posterior tramitación de comunicaciones anónimas.» Matters outside the act may come by the same channel, but without its protection: «dichas comunicaciones y sus remitentes quedarán fuera del ámbito de protección dispensado por la misma.» -/
def protectedByAct (withinArticleTwo : Bool) : Bool := withinArticleTwo

/-- FINDING: every oral report must be put down in one of two forms, and both need the consent of the reporter; for one who refuses both, the act gives no way to take the report. -/
theorem refusal_of_both : withoutConsent true true = none := rfl

/-- A summary by the responsible person is never enough, even if the reporter signs it. -/
theorem no_summary (r : OralReport) (h : r.record = .summary) : r.lawful = false := by simp [OralReport.lawful, Record.allowed, h]

/-- An exact transcript that was not offered for correction is not in order either. -/
theorem transcript_needs_offer (r : OralReport) (e : Bool) (h : r.record = .transcript e false) : r.lawful = false := by simp [OralReport.lawful, Record.allowed, h]

/-! ## The supervisors -/

inductive Supervisor where
  | bancoDeEspana
  /-- *Comisión Nacional del Mercado de Valores*. -/
  | cnmv
  deriving DecidableEq, Repr

/-- Who may report: anybody, employee or not. The knowledge or the founded suspicion is a finding.
[L:2014:10 art. 119] «Toda persona que disponga de conocimiento o sospecha fundada de incumplimiento de las obligaciones en materia de supervisión prudencial de entidades de crédito» [L:2023:6 art. 274] «Toda persona que tenga conocimiento o sospecha fundada de la comisión de posibles infracciones» The subject is narrower at the bank: solvency and supervision, not the treatment of clients. -/
def mayReport (_ : Supervisor) (knowledgeOrFoundedSuspicion : Finding) : Option Bool := knowledgeOrFoundedSuspicion.decide true false

/-- Whether the report may be anonymous.
[L:2014:10 art. 119] «cualquier vía que permita la constancia fehaciente de la identidad del comunicante y de su presentación» [L:2014:10 art. 120] «deberán incluir la identificación de la persona que las formula»
[L:2023:6 art. 275] «podrán ser anónimas o incluir la identificación de la persona que las formula.» «se efectuarán de modo que se mantenga el anonimato en todo caso, salvo que la persona comunicante expresamente decida lo contrario.» -/
def anonymousTaken : Supervisor → Bool
  | .bancoDeEspana => false
  | .cnmv => true

/-- In what form. [L:2023:6 art. 274] «De forma escrita, en formato electrónico o papel» «de forma oral, por vía telefónica, que podría ser grabada» «a través de reunión física con el personal especializado de la CNMV» For the bank any way that proves identity and the fact of the report: a call without more does not. -/
inductive Form where
  | written | telephone | meeting
  deriving DecidableEq, Repr
def formTaken (s : Supervisor) (f : Form) (identityProved : Bool) : Bool :=
  match s with
  | .cnmv => match f with | .written | .telephone | .meeting => true
  | .bancoDeEspana => identityProved

/-- What must be in it. [L:2014:10 art. 120] «presentar elementos fácticos de los que razonablemente derive, al menos, una sospecha fundada de infracción.» [L:2023:6 art. 275] «deberán presentar elementos fácticos de los que razonablemente derive, al menos, una sospecha fundada de infracción.» -/
def contentEnough (s : Supervisor) (facts named : Bool) : Bool := facts && (named || anonymousTaken s)

/-- Whether the commission sends a receipt. [L:2023:6 art. 274] «el acuse de recibo escrito de la información recibida a la dirección postal o electrónica elegida por la persona que la suministra, salvo que esta solicite expresamente lo contrario o que el acuse ponga en peligro la protección de su identidad.» The act on banks has no receipt. -/
def receiptOwed (s : Supervisor) (askedForNone endangersIdentity : Bool) : Bool := s == .cnmv && !askedForNone && !endangersIdentity

/-- Last day for the commission to find whether the suspicion is founded; if not, it asks for more, and says with reasons when nothing came of it. The days are taken as working days, for the commission is an administration. The bank has no time limit: `none`.
[L:2023:6 art. 275] «Dentro del plazo de los 20 días siguientes a la recepción de la información, la CNMV determinará si existe o no sospecha fundada de infracción. De no existir, requerirá a la persona que envía la información para que aclare el contenido o lo complemente con nueva información en un plazo razonable» «se notificará tal circunstancia de forma motivada a la persona que envía la información.» -/
def assessedBy (s : Supervisor) (p : Place) (received : Date) : Option Date :=
  match s with
  | .cnmv => some (adminDaysExpiry p received 20)
  | .bancoDeEspana => none

/-- What the reporter learns of the outcome: that proceedings began, and that the facts went to another authority. He is no party to the proceedings.
[L:2014:10 art. 120] «Si tras la comunicación se iniciase procedimiento sancionador a partir de los hechos comunicados, el Banco de España informará de su inicio al comunicante. La comunicación no otorgará por sí misma la condición de interesado en el procedimiento sancionador a la persona comunicante.» [L:2023:6 art. 275] «la CNMV informará a la persona que envía la comunicación del inicio, en su caso, de un procedimiento sancionador a partir de los hechos comunicados o de la remisión de los hechos a otras autoridades» -/
def tellReporter (_ : Supervisor) (proceedingsBegun factsPassedOn : Bool) : Bool := proceedingsBegun || factsPassedOn
def reporterIsPartyByReporting (_ : Supervisor) : Bool := false

/-- Whether the report itself proves anything or enters the file. [L:2014:10 art. 121] «Las comunicaciones recibidas no tendrán valor probatorio y no podrán ser incorporadas directamente a diligencias administrativas o judiciales.» [L:2023:6 art. 276] «Las comunicaciones recibidas no tendrán valor probatorio y no podrán ser incorporadas directamente a las diligencias judiciales o administrativas.» -/
def isEvidence (_ : Supervisor) : Bool := false

/-- Who wants the name of the reporter. -/
inductive NameSeeker where
  | accusedFirm
  /-- `essential`: the name is essential to the criminal case. -/
  | criminalCourt (expresslyRequired essential : Bool)
  | civilOrLabourCourt
  /-- Supervisor of another state that needs it and meets the rules. `equalProtection`: of the Union, or of a third state that protects the data as Spain does. -/
  | equivalentForeignAuthority (needed equalProtection : Bool)
  deriving DecidableEq, Repr

/-- [L:2014:10 art. 121] «Cuando los datos personales del comunicante sean expresamente requeridos por un órgano judicial del orden penal en el curso de diligencias de investigación o proceso penal.» [L:2023:6 art. 276] «así sea expresamente requerido por un órgano judicial competente del orden penal en el curso de diligencias de investigación o proceso penal, cuando constituya un elemento esencial para dicho proceso» «siempre que el nivel de protección de la confidencialidad de los datos personales resulte equivalente al vigente en España»
The accused firm never gets it. For a civil or labour court the list of the commission has no case; that of the Banco de España ends with an open one, so `none`: [L:2014:10 art. 121] «Cuando así lo permita la normativa de protección de datos.» -/
def nameGivenTo (s : Supervisor) : NameSeeker → Option Bool
  | .accusedFirm => some false
  | .civilOrLabourCourt => if s == .cnmv then some false else none
  | .criminalCourt req essential => some (req && (s == .bancoDeEspana || essential))
  | .equivalentForeignAuthority needed equal => some (needed && equal)

/-- What an employer or contract partner might hold against the reporter. -/
inductive Reproach where
  /-- Breach of a duty of secrecy, by contract or by law. -/
  | secrecy
  /-- An infringement of labour law. -/
  | labourInfringement
  /-- Unjust or discriminating treatment. -/
  | unjustTreatment
  /-- Compensation, though it was agreed to tell the firm first. -/
  | compensationForSkippingTheFirm
  deriving DecidableEq, Repr

/-- None of them holds against a report of what the articles cover, that is, with knowledge or a founded suspicion. For a report without it they say nothing: `none`. [L:2014:10 art. 122] «No constituirá violación o incumplimiento de las restricciones sobre divulgación de información impuestas por vía contractual o por cualquier disposición legal» «No constituirá infracción de ningún tipo en el ámbito de la normativa laboral por parte de la persona comunicante, ni de ella podrá derivar trato injusto o discriminatorio por parte del empleador.» «aun cuando se hubiera pactado la obligación de comunicación previa a dicha empresa o a un tercero.»
[L:2023:6 art. 277] «no generará ningún derecho de compensación o indemnización a favor de la empresa a la que presta servicios la persona comunicante o de un tercero, aun cuando se hubiera pactado la obligación de comunicación previa» -/
def reproachHolds (_ : Supervisor) (_ : Reproach) (founded : Finding) : Option Bool :=
  match founded with
  | .established => some false
  | _ => none

/-- Who protects the reporter. The supervisor always gives him advice on remedies and, where fit, a certificate that he is one. [L:2023:6 art. 277] «emitiendo, en su caso, la correspondiente certificación de su condición de denunciante para hacerla efectiva ante la jurisdicción laboral.» [L:2014:10 art. 122] «emitiendo, en su caso, la correspondiente certificación de su condición de denunciante para hacerla efectiva ante los tribunales de justicia.»
Who also falls under act 2/2023 gets the measures of protection from the independent authority: [L:2014:10 art. 122] «será la Autoridad Independiente de Protección del Informante, A.A.I. quien adoptará las medidas de protección al informante previstas en la referida ley.» The article on the commission has no such sentence: `none`. -/
inductive Helper where
  | supervisorItself | independentAuthority
  deriving DecidableEq, Repr
def measuresOfProtectionBy (s : Supervisor) (coveredByAct2_2023 : Bool) : Option Helper :=
  if !coveredByAct2_2023 then some .supervisorItself else if s == .bancoDeEspana then some .independentAuthority else none

/-- FINDING: a bank clerk who wants to stay unknown can report misselling of securities to the commission, but not a breach of the solvency rules to the Banco de España: its act of 2014 wants his name, although article 7 of act 2/2023 makes even the bank's own channel take reports without one. -/
theorem name_needed_at_the_central_bank :
    contentEnough .cnmv true false = true ∧ contentEnough .bancoDeEspana true false = false := by decide

/-- FINDING: a criminal court gets the name from the commission only if it is essential to the case, from the Banco de España on express demand alone. -/
theorem weaker_shield_at_the_central_bank :
    nameGivenTo .cnmv (.criminalCourt true false) = some false ∧ nameGivenTo .bancoDeEspana (.criminalCourt true false) = some true := by decide

/-- No clause to ask the firm first has any effect on a founded report to either supervisor, and the firm never gets the name from them. -/
theorem firm_cannot_hold_it_against_him (s : Supervisor) :
    reproachHolds s .compensationForSkippingTheFirm .established = some false ∧ nameGivenTo s .accusedFirm = some false := ⟨rfl, rfl⟩

/-! ## Worked cases -/

/-- Meeting asked for on 28 December 2026: by 4 January 2027, holidays or not. -/
example : meetingBy ⟨2026, 12, 28⟩ = ⟨2027, 1, 4⟩ := by decide

/-- A voice message that is kept in a safe format, but of which the caller was not warned. -/
example : (OralReport.mk .voiceMessage (.recording true) true false true true).lawful = false := by decide

/-- Report to the commission on Monday 11 January 2027: assessed by Monday 8 February. -/
example : assessedBy .cnmv .plain ⟨2027, 1, 11⟩ = some ⟨2027, 2, 8⟩ := by decide

end SpanishLaw.Labour.OralReportsAndSupervisors
