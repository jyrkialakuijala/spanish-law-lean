import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Foreigners: stay, residence, work, rooting, sanctions, expulsion; families of citizens of the Union

Ley Orgánica 4/2000 and its regulation (Real Decreto 1155/2024, in force since 20 May 2025, amended by Real Decreto 316/2026 from 16 April 2026);
Real Decreto 240/2007 for citizens of the Union and the European Economic Area and their families, to whom the general regime does not apply.

On 8 July 2026 the Supreme Court annulled parts of the regulation (the BOE notes it in artt. 94, 97, 98, 101, 159, 160, 166, 196 and 197); what touches the rules
below is said at each definition.

COVERS LO:2000:4 30-32, 36, 38, 41, 52-58, da-1
COVERS RD:2024:1155 24, 48-49, 57, 60, 66-67, 73-74, 79-80, 94-95, 97-98, 101, 125-127, 131, 176, 183, 197, da-8, da-14, da-20, da-21
COVERS RD:2007:240 2, 2-bis, 3, 7-8, 10
LEFT OUT LO:2000:4 30: extension of a stay with a visa shorter than three months
LEFT OUT LO:2000:4 30-bis, 32: definition of a resident, status acquired in another member state, international protection
LEFT OUT LO:2000:4 31-bis: residence of victims of gender or sexual violence, beyond the suspension of sanctions
LEFT OUT LO:2000:4 36: prisoners, and the cases in which a benefit changes the status
LEFT OUT LO:2000:4 38: catalogue of occupations and powers of the regions
LEFT OUT LO:2000:4 53: address in the register of inhabitants, exits by closed posts
LEFT OUT LO:2000:4 54: duties of carriers
LEFT OUT LO:2000:4 55: graduation, confiscation, which authority decides
LEFT OUT LO:2000:4 57: foreigners under criminal prosecution, residence permits of other member states
LEFT OUT LO:2000:4 58: immediate return at the border
LEFT OUT LO:2000:4 da-1: visas for transit and short stay, for which the law of the Union sets fifteen days
LEFT OUT L:2015:39 30: hours and the rest of the computation (`Core/Terms.lean`)
LEFT OUT RD:2024:1155 60: stay for studies, and the list of the kinds of temporary permit
LEFT OUT RD:2024:1155 24: applicants for asylum whose case belongs to another state
LEFT OUT RD:2024:1155 49: documents and procedure of the extension
LEFT OUT RD:2024:1155 57: activity on one's own account and competence of the regions
LEFT OUT RD:2024:1155 94, 95, 97: proof of kinship, custody of stepchildren, renewal, procedure at consulates
LEFT OUT RD:2024:1155 101: change of employer and chains of seasonal contracts
LEFT OUT RD:2024:1155 197: who may file for somebody else
LEFT OUT RD:2024:1155 66, 67: proof of kinship and of housing, reduced means in the interest of minors, items left out of the count
LEFT OUT RD:2024:1155 73, 79: map of the permit where the national employment situation does not matter; the procedure for the change of employer
LEFT OUT RD:2024:1155 74: exceptions for certain occupations and persons
LEFT OUT RD:2024:1155 80: assessment of criminal records, debts and integration on renewal
LEFT OUT RD:2024:1155 127: supporting reports and kinds of training
LEFT OUT RD:2024:1155 176, 183: blue card, international protection, special ties, pensioners and former wards
LEFT OUT RD:2024:1155 da-20, da-21: the procedure, which could be started only until 30 June 2026
LEFT OUT RD:2007:240 2-bis: proof of a stable partnership, one year together or common children
LEFT OUT RD:2007:240 3: access to public service and equal treatment
LEFT OUT RD:2007:240 7: how long the status of worker is kept after dismissal, and the narrower family of students
LEFT OUT RD:2007:240 10: permanent residence before five years
-/

namespace SpanishLaw.Public.Foreigners

open SpanishLaw.Core

/-! ## Stay -/

/-- One presence in the Schengen area, first and last day included. -/
structure Presence where
  entry : Date
  exit : Date
  deriving DecidableEq, Repr

/-- Days of the presence that fall in the window of 180 days that ends on `today`. -/
def Presence.daysInWindow (p : Presence) (today : Date) : Nat :=
  let first := max p.entry.toEpochDays (today.toEpochDays - 179)
  let last := min p.exit.toEpochDays today.toEpochDays
  (last - first + 1).toNat

/-- Whether somebody without a residence permit is still within the short stay on day `today`. Days under a long-stay visa or a residence permit are not
    put in `stays`. [RD:2024:1155 art. 48] «no se considerarán los períodos de permanencia autorizados mediante un visado nacional de larga duración o un
    permiso de residencia»
    [LO:2000:4 art. 30] «Estancia es la permanencia en territorio español por un período de tiempo no superior a 90 días, sin perjuicio de lo dispuesto en
    el artículo 33 para la admisión a efectos de estudios, intercambio de alumnos, prácticas no laborales o servicios de voluntariado.»
    [RD:2024:1155 art. 48] «cuya duración total no exceda de noventa días naturales en cualquier periodo de ciento ochenta días naturales» «la fecha de
    entrada se considerará como primer día de estancia en el territorio de los Estados miembros, y la fecha de salida como último día de estancia» -/
def shortStayLawful (stays : List Presence) (today : Date) : Bool :=
  decide ((stays.map (·.daysInWindow today)).foldl (· + ·) 0 ≤ 90)

/-- Entered on 1 March 2026 and still here: 29 May is the ninetieth day. Three months of the calendar would be one or two days more. -/
theorem ninetieth_day :
    shortStayLawful [⟨⟨2026, 3, 1⟩, ⟨2026, 12, 31⟩⟩] ⟨2026, 5, 29⟩ = true ∧
    shortStayLawful [⟨⟨2026, 3, 1⟩, ⟨2026, 12, 31⟩⟩] ⟨2026, 5, 30⟩ = false := by decide

/-- Leaving for a day starts no new period. -/
theorem border_run_is_no_use :
    shortStayLawful [⟨⟨2026, 3, 1⟩, ⟨2026, 5, 29⟩⟩, ⟨⟨2026, 5, 31⟩, ⟨2026, 8, 1⟩⟩] ⟨2026, 5, 31⟩ = false := by decide

/-- Longest extension without visa, and only for exceptional reasons. [RD:2024:1155 art. 49] «con un límite temporal de tres meses adicionales a la estancia
    inicial» [LO:2000:4 art. 30] «Transcurrido dicho tiempo, para permanecer en España será preciso obtener o una prórroga de estancia o una autorización
    de residencia.» -/
def extensionMonths : Nat := 3

/-- Last day to leave after a refusal. [RD:2024:1155 art. 24] «dentro del plazo establecido en la resolución denegatoria de la solicitud formulada, o, en su
    caso, en el plazo máximo de quince días contado desde el momento en que se notifique la resolución denegatoria, salvo que concurran circunstancias
    excepcionales y se justifique que se cuenta con medios económicos suficientes; en tal caso, se podrá prorrogar el plazo hasta un máximo de noventa
    días» `exceptional`: days granted then. The regulation does not say which days; only a law could make them days of the calendar.
    [L:2015:39 art. 30] «Siempre que por Ley o en el Derecho de la Unión Europea no se exprese otro cómputo, cuando los plazos se señalen por días, se entiende que
    éstos son hábiles» The decision can fix a shorter time. -/
def leaveBy (p : Place) (notified : Date) (exceptional : Option Nat) : Date :=
  adminDaysExpiry p notified (match exceptional with | none => 15 | some n => min n 90)

/-- Hours to leave after a refused extension of a short stay, if the first stay has already ended.
    [RD:2024:1155 art. 49] «que deberá realizarse antes de que finalice el periodo de estancia inicial o, de haber transcurrido éste, en el plazo fijado en la resolución
    denegatoria, que no podrá ser superior a setenta y dos horas» -/
def leaveAfterRefusedExtensionHours : Nat := 72

/-! ## Work -/

/-- What title somebody holds. -/
inductive Status where
  /-- No permit, or one that has expired without renewal. -/
  | none
  /-- Short stay, with or without visa. -/
  | shortStay
  /-- Long stay for higher studies (art. 52.1.a of the regulation). -/
  | higherStudies
  /-- Long stay for other training or exchange. -/
  | otherStudies
  /-- Residence without work (*no lucrativa*). -/
  | nonLucrative
  /-- First permit for work as an employee, for one occupation and one region. -/
  | initialEmployee
  | renewedEmployee
  /-- Family member of a Spaniard, or of a citizen of the Union. -/
  | familyOfCitizen
  /-- Applicant for international protection. -/
  | asylumApplicant (admitted : Bool) (monthsSinceApplication : Nat)
  /-- Holds the notice that a procedure has begun which itself authorises to work until the decision (family of a Spaniard who applies in Spain; the regularisation
      of 2026). -/
  | provisional
  | rootingTraining
  /-- Any other rooting. -/
  | rootingOther
  | longTerm
  deriving DecidableEq, Repr

/-- The work somebody is to be hired for. -/
structure Job where
  hoursPerWeek : Nat
  /-- The occupation and the region of the permit; for students the region of the permit or a place that borders on it, or an exception was made. -/
  withinPermit : Bool
  compatibleWithStudies : Bool
  /-- Intensive vocational training, within the hours that its own law sets. -/
  intensiveTrainingHours : Bool
  /-- Three months of the first permit have passed, or the first employer was in grave breach or could not start. -/
  sameEmployerOrChangeAllowed : Bool
  /-- A separate work permit has been granted to a student. -/
  studentWorkPermit : Bool
  deriving DecidableEq, Repr

/-- Weekly hours of a student. -/
def Job.studentHours (j : Job) : Bool := decide (j.hoursPerWeek ≤ 30) || j.intensiveTrainingHours

/-- Whether an employer may put the person to work. Below the age of work (sixteen) nobody may.
    [LO:2000:4 art. 36] «Los extranjeros mayores de dieciséis años precisarán, para ejercer cualquier actividad lucrativa, laboral o profesional, de la
    correspondiente autorización administrativa previa para residir y trabajar. La autorización de trabajo se concederá conjuntamente con la de residencia»
    [LO:2000:4 art. 32] «autoriza a residir y trabajar en España indefinidamente, en las mismas condiciones que los españoles»
    [LO:2000:4 art. 38] «se limitará, salvo en los casos previstos por la Ley y los Convenios Internacionales firmados por España, a un determinado territorio y
    ocupación» «A partir de la primera concesión, las autorizaciones se concederán sin limitación alguna de ámbito geográfico u ocupación.»
    [RD:2024:1155 art. 57] «autorizará a trabajar por cuenta propia y ajena, automáticamente y sin necesidad de un trámite adicional, siempre que esta actividad
    laboral sea compatible con la realización de esos estudios» «no podrá ser superior a las treinta horas semanales, salvo en el caso de la formación profesional de
    régimen intensivo» «La autorización se limitará geográficamente a la comunidad autónoma en la que se haya concedido la autorización de estancia de larga duración.»
    [RD:2024:1155 art. da-14] «estarán autorizados para trabajar en España una vez transcurridos seis meses desde la fecha de la solicitud, siempre que ésta hubiera
    sido admitida a trámite y no estuviera resuelta por causa no imputable al interesado»
    [RD:2024:1155 art. 97] «se autorizará, de forma provisional, a las personas solicitantes a residir y, en caso de que se encuentre en edad laboral, a trabajar por cuenta
    ajena y por cuenta propia» «La denegación de la solicitud supondrá la automática pérdida de vigencia de la autorización provisional»
    [RD:2024:1155 art. 95] «Dicha autorización les habilita para trabajar por cuenta ajena o por cuenta propia, y en cualquier parte del territorio español, ocupación o
    sector de actividad.»
    [RD:2024:1155 art. 79] «Transcurridos tres meses de la vigencia de la autorización y durante el primer año se permitirá a la persona trabajadora el cambio de
    empleador en la misma ocupación.»
    [RD:2024:1155 art. 131] «llevará aparejada una autorización de trabajo por cuenta propia o ajena en España sin limitación de ámbito geográfico y ocupación»
    «La que se conceda por arraigo socioformativo que habilitará para trabajar por cuenta ajena un máximo de treinta horas a la semana en cómputo global»
    The Supreme Court annulled the exception for dependent parents and grown children (1 June 2010). [RD:2007:240 art. 3] «tienen derecho a acceder a cualquier
    actividad, tanto por cuenta ajena como por cuenta propia, prestación de servicios o estudios, en las mismas condiciones que los españoles, sin perjuicio de la
    limitación establecida en el artículo 39.4 del Tratado» -/
def mayWork (s : Status) (j : Job) : Bool :=
  match s with
  | .none | .shortStay | .nonLucrative => false
  | .asylumApplicant admitted m => admitted && decide (6 ≤ m)
  | .higherStudies => j.compatibleWithStudies && j.withinPermit && j.studentHours
  | .otherStudies => j.studentWorkPermit && j.compatibleWithStudies && j.withinPermit && j.studentHours
  | .initialEmployee => j.withinPermit && j.sameEmployerOrChangeAllowed
  | .rootingTraining => decide (j.hoursPerWeek ≤ 30)
  | .renewedEmployee | .familyOfCitizen | .provisional | .rootingOther | .longTerm => true

/-- Persons who need no work permit: scientists invited by the state, professors of a university, accredited correspondents, religious ministers …
    [LO:2000:4 art. 41] «No será necesaria la obtención de autorización de trabajo para el ejercicio de las actividades siguientes» «Los profesores extranjeros
    invitados o contratados por una universidad española.» «Los artistas que vengan a España a realizar actuaciones concretas que no supongan una actividad
    continuada.» -/
def mayWorkOrExempt (exempt : Bool) (s : Status) (j : Job) : Bool := exempt || mayWork s j

/-- A full-time contract with a student is not covered by the permit of the student. -/
theorem student_not_full_time (s : Status) (j : Job) (h : s = .higherStudies ∨ s = .otherStudies) (k : 30 < j.hoursPerWeek)
    (v : j.intensiveTrainingHours = false) : mayWork s j = false := by
  have : ¬ j.hoursPerWeek ≤ 30 := by omega
  rcases h with h | h <;> simp [h, mayWork, Job.studentHours, this, v]

/-- Seasonal work: months in a calendar year. An agency of temporary work can hold the permit too: the Supreme Court annulled the paragraph of art. 101 that forbade it
    (8 July 2026). [RD:2024:1155 art. 101] «tendrán una duración de cuatro años y habilitarán a sus titulares, durante su periodo de vigencia, a trabajar por un periodo de
    actividad máximo de nueve meses durante cada año natural» -/
def seasonalMonthsOk (monthsThisYear : Nat) : Bool := decide (monthsThisYear ≤ 9)

/-- What the lack of a permit does to the contract between the parties.
    [LO:2000:4 art. 36] «La carencia de la autorización de residencia y trabajo, sin perjuicio de las responsabilidades del empresario a que dé lugar, incluidas las de
    Seguridad Social, no invalidará el contrato de trabajo respecto a los derechos del trabajador extranjero» «En todo caso, el trabajador que carezca de
    autorización de residencia y trabajo no podrá obtener prestaciones por desempleo.» -/
structure WithoutPermit where
  wagesDue : Bool
  dismissalProtection : Bool
  unemploymentBenefit : Bool
  deriving DecidableEq, Repr

def withoutPermit : WithoutPermit := ⟨true, true, false⟩

/-- An offer on which a first work permit from abroad is asked. -/
structure Offer where
  signedByBoth : Bool
  coversWholePermit : Bool
  /-- The start depends on the permit taking effect. -/
  startConditional : Bool
  meetsLawAndAgreement : Bool
  partTime : Bool
  yearlyPay : NatCents
  employerUpToDate : Bool
  employerHasMeans : Bool
  deriving DecidableEq, Repr

/-- [RD:2024:1155 art. 74] «Que el empleador presente un contrato de trabajo firmado por la persona trabajadora y por él mismo y que se establezca para la persona
    trabajadora una actividad continuada durante el periodo de vigencia de la autorización» «La fecha de comienzo del contrato deberá estar condicionada al momento de
    eficacia de la autorización» «En el caso de que la contratación fuera a tiempo parcial, la retribución total a percibir por la persona solicitante deberá ser igual o
    superior al salario mínimo interprofesional para jornada completa y en cómputo anual.» «Que el empleador se encuentre al corriente del cumplimiento de sus
    obligaciones tributarias y frente a la Seguridad Social.» `minimumWage`: the yearly minimum wage for full time.
    Not modelled: the national employment situation and the qualification of the worker. -/
def Offer.good (o : Offer) (minimumWage : NatCents) : Bool :=
  o.signedByBoth && o.coversWholePermit && o.startConditional && o.meetsLawAndAgreement && (!o.partTime || decide (minimumWage ≤ o.yearlyPay)) &&
    o.employerUpToDate && o.employerHasMeans

/-- Half the hours need the whole minimum wage. -/
theorem part_time_needs_full_minimum (o : Offer) (m : NatCents) (p : o.partTime = true) (h : o.yearlyPay < m) : o.good m = false := by
  have : ¬ m ≤ o.yearlyPay := Nat.not_le.mpr h
  simp [Offer.good, p, this]

/-- Months of the first permit as an employee. [RD:2024:1155 art. 73] «tendrá una duración igual a la de la actividad a desarrollar, con el máximo de un año» -/
def firstPermitMonths (contractMonths : Nat) : Nat := min contractMonths 12

/-- Last day to register the worker with the social security, on which the effect of the permit depends.
    [RD:2024:1155 art. 73] «siempre que hayan sido dados de alta en el régimen correspondiente de la Seguridad Social dentro del plazo de tres meses desde su entrada
    legal en España» [LO:2000:4 art. 36] «La eficacia de la autorización de residencia y trabajo inicial se condicionará al alta del trabajador en la Seguridad
    Social.» -/
def registerBy (p : Place) (entry : Date) : Date := adminExpiry p entry (.months 3)

/-- Where an application for renewal falls. -/
inductive Renewal where
  | tooEarly
  | inTime
  /-- Accepted, but a minor infringement. -/
  | lateButAccepted
  | tooLate
  deriving DecidableEq, Repr

/-- [RD:2024:1155 art. 80] «durante los dos meses previos a la fecha de expiración de la vigencia de su autorización. La presentación de la solicitud en este plazo prorrogará
    la validez de la autorización anterior hasta la resolución del procedimiento.» «dentro de los tres meses posteriores a la fecha en que hubiera finalizado la vigencia
    de la anterior autorización, sin perjuicio de la incoación del correspondiente procedimiento sancionador»
    [LO:2000:4 art. 52] «El retraso, hasta tres meses, en la solicitud de renovación de las autorizaciones una vez hayan caducado.» -/
def renewal (p : Place) (expires applied : Date) : Renewal :=
  if applied.addMonths 2 < expires then .tooEarly
  else if applied ≤ expires then .inTime
  else if applied ≤ adminExpiry p expires (.months 3) then .lateButAccepted
  else .tooLate

/-- Whether the old permit lasts until the decision. -/
def Renewal.keepsPermit : Renewal → Bool
  | .inTime | .lateButAccepted => true
  | .tooEarly | .tooLate => false

theorem renewal_windows :
    renewal .plain ⟨2026, 9, 30⟩ ⟨2026, 7, 15⟩ = .tooEarly ∧ renewal .plain ⟨2026, 9, 30⟩ ⟨2026, 8, 3⟩ = .inTime ∧
    renewal .plain ⟨2026, 9, 30⟩ ⟨2026, 12, 30⟩ = .lateButAccepted ∧ renewal .plain ⟨2026, 9, 30⟩ ⟨2026, 12, 31⟩ = .tooLate := by decide

/-- What is asked for. -/
inductive Application where
  /-- Extension or renewal of a residence or work permit. -/
  | renewal
  | longTermResidence
  /-- Another region or occupation than those of the first permit. -/
  | wideningOfFirstPermit
  | changeOfEmployer
  | familyOfSpaniard
  /-- First permits, rooting, extension of a short stay. -/
  | anyOther
  deriving DecidableEq, Repr

/-- Months for the decision. [LO:2000:4 art. da-1] «El plazo general máximo para notificar las resoluciones de las solicitudes de autorizaciones que formulen los
    interesados a tenor de lo previsto en esta Ley será de tres meses» «se resolverán y notificarán por la administración autonómica o estatal competente en el plazo máximo
    de un mes» [RD:2024:1155 art. 79] «en el plazo máximo de un mes»
    [RD:2024:1155 art. 97] «El órgano competente resolverá y notificará en el plazo de dos meses desde la fecha de presentación de solicitud.» -/
def Application.months : Application → Nat
  | .wideningOfFirstPermit | .changeOfEmployer => 1
  | .familyOfSpaniard => 2
  | _ => 3

/-- Whether silence after that time grants what was asked. [LO:2000:4 art. da-1] «Transcurrido el plazo para notificar las resoluciones de las solicitudes, salvo lo dispuesto
    en el apartado siguiente, éstas podrán entenderse desestimadas.» «se entenderá que la prórroga o renovación han sido concedidas» «se entenderá que la solicitud ha sido
    concedida» [RD:2024:1155 art. 80] «Transcurrido el plazo de tres meses para resolver y notificar sobre una solicitud de renovación de autorización de residencia y trabajo
    por cuenta ajena sin que se haya dictado resolución expresa, esta se entenderá estimada.» [RD:2024:1155 art. 79] «Transcurrido dicho plazo sin resolución expresa la
    solicitud se entenderá desestimada.» [RD:2024:1155 art. da-8] «podrán entenderse desestimadas» Reading adopted: the words of da-1 on what is granted name only extension
    and renewal, but the paragraph is about long-term residence too. -/
def Application.silenceGrants : Application → Bool
  | .renewal | .longTermResidence | .wideningOfFirstPermit => true
  | .changeOfEmployer | .familyOfSpaniard | .anyOther => false

/-- Whether a natural person must file by electronic means only because art. 197.2 of the regulation says so: no, since the Supreme Court annulled that paragraph (8 and
    29 July 2026). [RD:2024:1155 art. 197] «se entenderá cumplida la exigencia de comparecencia personal, tanto si la presentación se realiza de forma presencial, como si
    realiza a través de medios electrónicos» -/
def personMustFileElectronically : Bool := false

/-! ## Rooting (*arraigo*) -/

inductive Rooting where
  | secondChance
  | socioLabour
  | social
  | trainingRooting
  | family
  deriving DecidableEq, Repr

/-- Months of the permit. [RD:2024:1155 art. 125] «La duración de estas autorizaciones es de un año, salvo por razón de arraigo familiar, cuya duración será de cinco años.» -/
def Rooting.permitMonths : Rooting → Nat
  | .family => 60
  | _ => 12

/-- Months of residence that count as temporary by the law. [LO:2000:4 art. 31] «La residencia temporal es la situación que autoriza a permanecer en España por un período
    superior a 90 días e inferior a cinco años.» -/
def isTemporaryLength (months : Nat) : Bool := decide (months < 60)

/-- FINDING: the regulation gives a *temporary* permit for family rooting that lasts five years, but by the organic law, and by the regulation itself, a temporary residence
    lasts less than five years. [RD:2024:1155 art. 60] «por un periodo superior a noventa días naturales e inferior a cinco años» -/
theorem family_rooting_is_not_temporary : isTemporaryLength Rooting.family.permitMonths = false ∧ isTemporaryLength Rooting.social.permitMonths = true := by decide

/-- An applicant for rooting. -/
structure Applicant where
  inSpain : Bool
  /-- An application for international protection without final decision, courts included. -/
  asylumPending : Bool
  /-- Months of uninterrupted presence before the application; the time as applicant for asylum is not in it. -/
  monthsPresent : Nat
  noThreatNoRecordNoBan : Bool
  /-- Holds a permit of stay or residence, or has asked for one that is not yet decided. -/
  otherPermitOrProcedure : Bool
  /-- Residence permit held in the last two years, not one for exceptional circumstances, lost for other reasons than public order. -/
  formerPermit : Bool
  contractHours : Nat
  contractsAtMinimumWage : Bool
  /-- The employers meet art. 74 (pay and conditions, taxes and contributions paid, means), except for the employment situation. -/
  employersMeetRequirements : Bool
  /-- Spouse, registered partner, parent or child. -/
  relativesWithPermit : Bool
  meansOfHundredPercentIprem : Bool
  /-- Favourable, or proved otherwise if it was not issued in time. -/
  integrationReport : Bool
  /-- Enrolled in one of the kinds of training, or bound to one that the employment service promotes. -/
  enrolled : Bool
  /-- Parent or guardian of a minor of another member state of the Union who has the minor in charge and lives with him or fulfils the duties to him; or relative who
      supports a person of such a state with a disability, in charge and living together. -/
  dependantOfUnion : Bool
  deriving DecidableEq, Repr

/-- [RD:2024:1155 art. 126] «Haber permanecido en territorio nacional de forma continuada durante, al menos, los dos años anteriores a la presentación de dicha solicitud.» «no será
    computable el tiempo de permanencia en España durante la tramitación de la solicitud de protección internacional» «El arraigo familiar no requerirá ninguna permanencia
    mínima.» «No ser titular de una autorización de estancia o residencia ni ostentar la condición de persona interesada en procedimientos que tengan por objeto la
    concesión, prórroga, renovación o modificación de autorizaciones de estancia o residencia.» The last one only since 16 April 2026. -/
def Applicant.general (a : Applicant) (r : Rooting) : Bool :=
  a.inSpain && !a.asylumPending && a.noThreatNoRecordNoBan && !a.otherPermitOrProcedure && (r = .family || decide (24 ≤ a.monthsPresent))

/-- [RD:2024:1155 art. 127] «cuya suma represente una jornada semanal no inferior a veinte horas en cómputo global» «El empleador o empleadores deberá cumplir los requisitos del artículo 74
    excepto lo establecido en el apartado 1.a).» «al menos el salario mínimo interprofesional o el salario
    establecido, en su caso, en el convenio colectivo aplicable» «al menos, el 100 % del IPREM» «En caso de que no se acredite la existencia de ese tipo de vínculos
    familiares se valorará el esfuerzo de integración de la persona extranjera.» «haber sido titular de una autorización de residencia, que no hubiera sido otorgada por
    circunstancias excepcionales, en los dos años inmediatamente anteriores a la fecha de presentación de la solicitud» «estar matriculado o estar cursando alguna de las
    formaciones» «Junto a los anteriores requisitos se exigirá un informe de integración social» «Ser padre, madre o tutor de un menor, nacional de otro Estado miembro de
    la Unión Europea, del Espacio Económico Europeo o de Suiza»
    Reading adopted: for social rooting the means are needed with and without relatives.
    [LO:2000:4 art. 31] «En estos supuestos no será exigible el visado.» -/
def Applicant.specific (a : Applicant) : Rooting → Bool
  | .secondChance => a.formerPermit
  | .socioLabour => a.contractsAtMinimumWage && a.employersMeetRequirements && decide (20 ≤ a.contractHours)
  | .social => a.meansOfHundredPercentIprem && (a.relativesWithPermit || a.integrationReport)
  | .trainingRooting => a.enrolled && a.integrationReport
  | .family => a.dependantOfUnion

/-- The authority may grant it. -/
def Applicant.mayObtain (a : Applicant) (r : Rooting) : Bool := a.general r && a.specific r

/-- A pending application for asylum closes every kind of rooting. -/
theorem asylum_and_rooting_exclude (a : Applicant) (r : Rooting) (h : a.asylumPending = true) : a.mayObtain r = false := by
  simp [Applicant.mayObtain, Applicant.general, h]

/-- The best contract does not replace the two years. -/
theorem contract_does_not_replace_time (a : Applicant) (h : a.monthsPresent < 24) : a.mayObtain .socioLabour = false := by
  have : ¬ 24 ≤ a.monthsPresent := by omega
  simp [Applicant.mayObtain, Applicant.general, this]

/-- The extraordinary regularisation of 2026, for persons who were in Spain or had asked for asylum before 1 January 2026.
    [RD:2024:1155 art. da-21] «las personas extranjeras que se encontraran en España antes del 1 de enero de 2026 podrán solicitar una autorización de residencia temporal por
    circunstancias excepcionales por razón de arraigo extraordinario» «podrá ser solicitada hasta el 30 de junio de 2026»
    [RD:2024:1155 art. da-20] «podrá ser solicitada hasta el 30 de junio de 2026» «se habilitará, de forma provisional, a las personas solicitantes a residir y a trabajar por cuenta ajena
    y por cuenta propia en todo el territorio nacional y en cualquier ocupación o sector de actividad» -/
def extraordinaryOpen (applied : Date) : Bool := decide (⟨2026, 4, 16⟩ ≤ applied ∧ applied ≤ ⟨2026, 6, 30⟩)

theorem closed_since_july : extraordinaryOpen ⟨2026, 6, 30⟩ = true ∧ extraordinaryOpen ⟨2026, 7, 1⟩ = false := by decide

/-! ## Long-term residence -/

/-- Absences during the five years. -/
structure Residence where
  months : Nat
  /-- Months in stay for studies, not in `months`; they count for half. -/
  studyMonths : Nat
  /-- Now in residence, not in stay. -/
  nowResident : Bool
  longestAbsence : Nat
  totalAbsence : Nat
  absencesForWork : Bool
  /-- One of the departures was irregular: then no absence is forgiven. -/
  irregularDeparture : Bool
  /-- Absences by force majeure that the authority accepts, or as aid worker for a recognised organisation; only for the national kind. -/
  absencesExcused : Bool
  deriving DecidableEq, Repr

def Residence.absencesHarmless (r : Residence) : Bool :=
  r.totalAbsence == 0 ||
    (!r.irregularDeparture && decide (r.longestAbsence ≤ 6) && decide (r.totalAbsence ≤ if r.absencesForWork then 18 else 10))

/-- Right to long-term residence. [LO:2000:4 art. 32] «Tendrán derecho a residencia de larga duración los que hayan tenido residencia temporal en España durante cinco años de forma
    continuada, que reúnan las condiciones que se establezcan reglamentariamente.»
    [RD:2024:1155 art. 176] «La continuidad no quedará afectada por ausencias del territorio español de hasta seis meses continuados, siempre que la suma de éstas no supere el total de
    diez meses dentro del periodo de permanencia de cinco años exigible, salvo que las correspondientes salidas se hubieran efectuado de manera irregular. En caso de ausencias
    por motivos laborales, la continuidad de la residencia no quedará afectada por ausencias del territorio español de hasta seis meses continuados, siempre que la suma de éstas no
    supere el total de dieciocho meses dentro de los cinco años requeridos.» «en el 50 % de la duración total de los mismos, siempre que en el momento de la solicitud de la
    autorización de residencia de larga duración-UE, la persona extranjera se encuentre en situación de residencia en España» Means and insurance are further conditions of the kind
    for the whole Union. -/
def Residence.enoughForLongTermEU (r : Residence) : Bool :=
  decide (120 ≤ 2 * r.months + (if r.nowResident then r.studyMonths else 0)) && r.absencesHarmless

/-- The national kind has the same rule on absences, with two excuses more, and says nothing on time in studies.
    [RD:2024:1155 art. 183] «las personas extranjeras que hayan residido legalmente y de forma continuada en el territorio español durante los cinco años previos a la presentación de la
    solicitud» «siempre que la suma de éstas no supere el total de diez meses dentro de los cinco años referidos en el apartado 1, salvo que las correspondientes salidas se hubieran
    efectuado de manera irregular» «por causas de fuerza mayor debidamente justificadas» `none`: five years only with the time of study, which the law calls stay and
    not residence, while art. 183 is silent on it. -/
def Residence.enoughForLongTermNational (r : Residence) : Option Bool :=
  if !(r.absencesHarmless || r.absencesExcused) then some false
  else if 60 ≤ r.months then some true
  else if r.nowResident && decide (120 ≤ 2 * r.months + r.studyMonths) then none else some false

/-- Four years of residence after two of studies are enough for long-term residence of the Union; for the national kind the text does not say it. -/
theorem studies_count_for_the_union_kind :
    Residence.enoughForLongTermEU ⟨48, 24, true, 2, 4, false, false, false⟩ = true ∧
    Residence.enoughForLongTermNational ⟨48, 24, true, 2, 4, false, false, false⟩ = none := by decide

/-- Whoever has enough for the kind of the Union is never refused the national kind for lack of time or for absences. -/
theorem union_kind_never_refused_national (r : Residence) (h : r.enoughForLongTermEU = true) : r.enoughForLongTermNational ≠ some false := by
  unfold Residence.enoughForLongTermEU at h
  unfold Residence.enoughForLongTermNational
  cases hn : r.nowResident <;> simp_all <;> omega

/-- Loss by absence. [LO:2000:4 art. 32] «Cuando se produzca la ausencia del territorio de la Unión Europea durante 12 meses consecutivos. Reglamentariamente se establecerán las
    excepciones a la pérdida de la autorización por este motivo» -/
def lostByAbsence (monthsOutsideUnion : Nat) (exception : Bool) : Bool := decide (12 ≤ monthsOutsideUnion) && !exception

/-! ## Family -/

inductive Relative where
  | spouse
  | registeredPartner
  /-- Twelve months of life together, or a common child. -/
  | stablePartner
  | child (age : Nat) (needsCare dependent : Bool)
  | parent (age : Nat) (dependent humanitarian : Bool)
  /-- Brother, sister, grandparent of a foreign resident or another relative; true: lives at the expense of the citizen, or with him, in the country they come from, or
      needs his care. -/
  | other (dependent : Bool)
  /-- Grown child who comes to care for the sponsor, whose dependency has a recognised degree. -/
  | childAsCarer
  deriving DecidableEq, Repr

/-- Whom a foreign resident can bring. [RD:2024:1155 art. 66] «Su cónyuge mayor de dieciocho años, siempre que no se encuentre separado de hecho o de derecho y que el matrimonio no se haya
    celebrado en fraude de ley. En ningún caso podrá reagruparse a más de un cónyuge» «siempre que sean menores de dieciocho años en el momento de la solicitud» «los mayores de edad
    que no sean objetivamente capaces de proveer a sus propias necesidades debido a su estado de salud» «cuando estén a su cargo, sean mayores de sesenta y cinco años y existan razones
    que justifiquen la necesidad de autorizar su residencia en España» «cuando concurran razones de carácter humanitario, se podrá reagrupar a las personas ascendientes menores de
    sesenta y cinco años» «vaya a ejercer la condición de cuidador de la persona reagrupante» Age of a child: on the day of the application.
    Reading adopted: *mayores de sesenta y cinco* from the sixty-fifth birthday. Parents only in the first degree. -/
def foreignerCanBring : Relative → Bool
  | .spouse | .registeredPartner | .stablePartner | .childAsCarer => true
  | .child age needsCare _ => decide (age < 18) || needsCare
  | .parent age dependent humanitarian => dependent && (decide (65 ≤ age) || humanitarian)
  | .other _ => false

/-- Whom a citizen of another state of the Union or of the Area can bring. The Supreme Court annulled the words by which legal separation ended the right (1 June 2010): only nullity or divorce does.
    [RD:2007:240 art. 2] «A su cónyuge, siempre que no haya recaído el acuerdo o la declaración de nulidad del vínculo matrimonial, divorcio» «menores de veintiún años, mayores de dicha edad que
    vivan a su cargo, o incapaces» «A sus ascendientes directos, y a los de su cónyuge o pareja registrada que vivan a su cargo»
    [RD:2007:240 art. 2-bis] «Que, en el país de procedencia, estén a su cargo o vivan con él.» «La pareja de hecho con la que mantenga una relación estable debidamente probada»
    «Las autoridades valorarán individualmente las circunstancias personales del solicitante y resolverán motivadamente» «En todo caso, se entenderá la existencia de este
    vínculo si se acredita un tiempo de convivencia marital de, al menos, un año continuado» `none`: the authority weighs the case. -/
def unionCitizenCanBring : Relative → Option Bool
  | .spouse | .registeredPartner | .stablePartner => some true
  | .child age needsCare dependent => some (decide (age < 21) || needsCare || dependent)
  | .parent _ dependent _ => some dependent
  | .other dependent => if dependent then none else some false
  | .childAsCarer => some false

/-- Whom a foreign resident can bring, a citizen of the Union can bring too, except the grown child who comes as a carer. -/
theorem union_is_wider (r : Relative) (h : foreignerCanBring r = true) (c : r ≠ .childAsCarer) : unionCitizenCanBring r = some true := by
  cases r with
  | child a n d =>
    simp only [foreignerCanBring, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [unionCitizenCanBring, Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq]
    rcases h with h | h
    · exact .inl (.inl (by omega))
    · exact .inl (.inr h)
  | parent a d m => simp_all [foreignerCanBring, unionCitizenCanBring]
  | _ => simp_all [foreignerCanBring, unionCitizenCanBring]

/-- Relatives of a Spaniard, for whom the regulation has its own regime. -/
inductive RelativeOfSpaniard where
  | spouseOrRegisteredPartner
  | stablePartner
  /-- `ownFamily`: married or with a family of one's own. -/
  | child (age : Nat) (dependent needsSupport ownFamily : Bool)
  /-- First degree, of the Spaniard or of the partner. -/
  | parent (dependentWithoutFamilyAtHome humanitarian : Bool)
  /-- Parent or guardian of a Spanish minor; true: has the minor in charge and lives with him, or fulfils the duties to him. -/
  | parentOfSpanishMinor (caresOrFulfilsDuties : Bool)
  /-- A single relative up to the second degree who cares for a Spaniard with a recognised degree of dependency. -/
  | carer
  /-- Child, of any age, of a father or mother who is or was Spanish by origin. -/
  | childOfSpaniardByOrigin
  | other (dependent : Bool)
  deriving DecidableEq, Repr

/-- [RD:2024:1155 art. 94] «Podrán solicitar una autorización de residencia temporal de familiar de una persona de nacionalidad española, siempre que convivan» «menores de veintiséis
    años, o mayores de dicha edad que estén a su cargo, o que tengan una discapacidad para la que precisen apoyo para el ejercicio de su capacidad jurídica» «no estén casados o hayan
    constituido su propia unidad familiar» «cuando acrediten que viven a su cargo y carezcan de apoyo familiar en origen» «cuando concurran razones de carácter humanitario»
    «siempre que el solicitante tenga a cargo al menor y conviva con este o esté al corriente de sus obligaciones respecto al mismo» «Un único familiar, hasta el segundo grado»
    «Los hijos y las hijas cuyo padre o madre sean o hubieran sido españoles de origen.» «Otros miembros de su familia no incluidos en los apartados anteriores, y acrediten, de forma
    fehaciente, en el momento de la solicitud, que se encuentran a su cargo.»
    The Supreme Court annulled on 8 July 2026 the words by which the tie with a Spanish minor had to be made under Spanish law, and in art. 196 the demand that dependence arise in the
    country of origin. A child with a family of one's own can come only as another dependent relative, with the whole family dependent. -/
def spaniardCanBring : RelativeOfSpaniard → Bool
  | .spouseOrRegisteredPartner | .stablePartner | .carer | .childOfSpaniardByOrigin => true
  | .child age dependent needsSupport ownFamily => if ownFamily then dependent else decide (age < 26) || dependent || needsSupport
  | .parent dependentAlone humanitarian => dependentAlone || humanitarian
  | .parentOfSpanishMinor cares => cares
  | .other dependent => dependent

/-- A child of twenty-two who is not dependent: only a Spaniard can bring it. -/
theorem child_of_twenty_two :
    spaniardCanBring (.child 22 false false false) = true ∧ unionCitizenCanBring (.child 22 false false) = some false ∧
    foreignerCanBring (.child 22 false false) = false := by decide

/-- What a criminal record does to the permit of a relative of a Spaniard. -/
inductive RecordEffect where
  | noObstacle
  /-- Refusal only for a real, present and grave threat in the person's own conduct. -/
  | weighed
  | refused
  deriving DecidableEq, Repr

/-- [RD:2024:1155 art. 98] «La existencia de condenas penales anteriores, dentro o fuera de España, no constituirá, por sí sola, razón automática para acordar la denegación de la autorización
    o del visado, salvo en el caso de los familiares incluidos en las letras c), g), h) e i) del artículo 94» The Supreme Court annulled the automatic refusal (8 July 2026) for the cases of
    art. 20 of the Treaty on the Functioning of the European Union: `treatyCase`, an input. -/
def recordEffect (record treatyCase : Bool) (r : RelativeOfSpaniard) : RecordEffect :=
  if !record then .noObstacle
  else match r with
    | .stablePartner | .carer | .childOfSpaniardByOrigin | .other _ => if treatyCase then .weighed else .refused
    | _ => .weighed

theorem no_automatic_refusal_in_treaty_cases (b : Bool) (r : RelativeOfSpaniard) : recordEffect b true r ≠ .refused := by
  cases b <;> cases r <;> simp [recordEffect]

/-- Monthly income that a foreign resident must prove, in cents; `iprem`: the monthly amount of the index; `brought`: number of relatives.
    [RD:2024:1155 art. 67] «al 150 % del IPREM, en unidades familiares que incluyan a la persona reagrupante y a un familiar reagrupado, y del 50 % del IPREM por cada miembro adicional» -/
def meansNeeded (iprem : NatCents) (brought : Nat) : NatCents := if brought = 0 then 0 else (iprem * (150 + 50 * (brought - 1)) + 99) / 100

theorem second_relative_costs_half : meansNeeded (euros 600) 1 = euros 900 ∧ meansNeeded (euros 600) 3 = euros 1500 := by decide

/-- Stay of a citizen of the Union for more than three months. [RD:2007:240 art. 7] «Es un trabajador por cuenta ajena o por cuenta propia en España» «de recursos suficientes para no
    convertirse en una carga para la asistencia social en España durante su período de residencia, así como de un seguro de enfermedad que cubra todos los riesgos en España» «Está
    matriculado en un centro público o privado» «garantiza a la autoridad nacional competente, mediante una declaración o por cualquier otro medio equivalente de su elección, que posee
    recursos suficientes» «Es un miembro de la familia que acompaña a un ciudadano de la Unión Europea» -/
def unionCitizenMayReside (worker enoughMeans insurance studentWhoDeclaresMeans relativeOfOneWhoMay : Bool) : Bool :=
  worker || (enoughMeans && insurance) || (studentWhoDeclaresMeans && insurance) || relativeOfOneWhoMay

/-- Last day for a citizen of the Union to register, and to apply for the card of a relative who is no such citizen.
    [RD:2007:240 art. 7] «Dicha solicitud deberá presentarse en el plazo de tres meses contados desde la fecha de entrada en España»
    [RD:2007:240 art. 8] «deberá presentarse en el plazo de tres meses desde la fecha de entrada en España»
    [RD:2007:240 art. 3] «que pretendan permanecer o fijar su residencia en España durante más de tres meses estarán obligados a solicitar un certificado de registro o una tarjeta» -/
def familyCardBy (p : Place) (entry : Date) : Date := adminExpiry p entry (.months 3)

/-- [RD:2007:240 art. 10] «que hayan residido legalmente en España durante un período continuado de cinco años» -/
def permanentAfterMonths : Nat := 60

/-! ## Infringements -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

inductive Infringement where
  /-- [LO:2000:4 art. 52] «Encontrarse trabajando en España sin haber solicitado autorización administrativa para trabajar por cuenta propia, cuando se cuente con autorización de
      residencia temporal.» -/
  | ownAccountWithoutPermit
  /-- [LO:2000:4 art. 52] «Encontrarse trabajando en una ocupación, sector de actividad, o ámbito geográfico no contemplado por la autorización de residencia y trabajo de la que se es titular.» -/
  | workOutsidePermit
  /-- [LO:2000:4 art. 52] «La contratación de trabajadores cuya autorización no les habilita para trabajar en esa ocupación o ámbito geográfico, incurriéndose en una infracción por cada uno de
      los trabajadores extranjeros ocupados.» -/
  | hiringOutsidePermit
  /-- [LO:2000:4 art. 53] «Encontrarse irregularmente en territorio español, por no haber obtenido la prórroga de estancia, carecer de autorización de residencia o tener caducada más de tres
      meses la mencionada autorización, y siempre que el interesado no hubiere solicitado la renovación de la misma en el plazo previsto reglamentariamente.» -/
  | irregularStay
  /-- [LO:2000:4 art. 53] «Encontrarse trabajando en España sin haber obtenido autorización de trabajo o autorización administrativa previa para trabajar, cuando no cuente con autorización de
      residencia válida.» -/
  | workWithoutAnyPermit
  /-- [LO:2000:4 art. 53] «No dar de alta, en el Régimen de la Seguridad Social que corresponda, al trabajador extranjero cuya autorización de residencia y trabajo por cuenta ajena hubiera
      solicitado» «No obstante, estará exento de esta responsabilidad el empresario que comunique a las autoridades competentes la concurrencia de razones sobrevenidas» -/
  | notRegisteringPermittedWorker
  /-- [LO:2000:4 art. 53] «Contraer matrimonio, simular relación afectiva análoga o constituirse en representante legal de un menor, cuando dichas conductas se realicen con ánimo de lucro o con
      el propósito de obtener indebidamente un derecho de residencia, siempre que tales hechos no constituyan delito.» -/
  | shamMarriage
  /-- [LO:2000:4 art. 54] «La contratación de trabajadores extranjeros sin haber obtenido con carácter previo la correspondiente autorización de residencia y trabajo, incurriéndose en una infracción
      por cada uno de los trabajadores extranjeros ocupados, siempre que el hecho no constituya delito.» -/
  | hiringWithoutPermit
  /-- [LO:2000:4 art. 54] «Simular la relación laboral con un extranjero, cuando dicha conducta se realice con ánimo de lucro o con el propósito de obtener indebidamente derechos reconocidos en
      esta Ley» -/
  | shamEmployment
  deriving DecidableEq, Repr

def Infringement.gravity : Infringement → Gravity
  | .ownAccountWithoutPermit | .workOutsidePermit | .hiringOutsidePermit => .minor
  | .irregularStay | .workWithoutAnyPermit | .notRegisteringPermittedWorker | .shamMarriage => .serious
  | .hiringWithoutPermit | .shamEmployment => .verySerious

/-- What a foreigner at work holds. -/
inductive Holding where
  | noValidResidence
  /-- Temporary residence that does not allow work, such as the non-lucrative one. -/
  | residenceOnly
  | residenceAndWork (withinScope : Bool)
  deriving DecidableEq, Repr

/-- The infringement of the foreigner who works, by artt. 52.c, 52.d and 53.1.b; the employer has infringements of his own. -/
def infringementOfWorker (h : Holding) (asEmployee : Bool) : Option Infringement :=
  match h with
  | .noValidResidence => some .workWithoutAnyPermit
  | .residenceOnly => if asEmployee then none else some .ownAccountWithoutPermit
  | .residenceAndWork inScope => if inScope then none else some .workOutsidePermit

/-- FINDING: whoever has a residence permit without work and works as an employee fits none of the infringements for workers: art. 52.c is only for work on one's own account, 52.d for holders of
    a permit of residence *and* work, 53.1.b for those without valid residence. The same person working on his own account, or without any permit, is fined. -/
theorem employee_with_residence_only : infringementOfWorker .residenceOnly true = none ∧
    infringementOfWorker .residenceOnly false = some .ownAccountWithoutPermit ∧ infringementOfWorker .noValidResidence true = some .workWithoutAnyPermit := by decide

/-- Lowest and highest fine. [LO:2000:4 art. 55] «Las infracciones leves con multa de hasta 500 euros.» «Las infracciones graves con multa de 501 hasta 10.000 euros.» «Las infracciones muy graves con
    multa desde 10.001 hasta 100.000 euros, excepto la prevista en el artículo 54.2.b)» which is for carriers. -/
def Gravity.fine : Gravity → NatCents × NatCents
  | .minor => (0, euros 500)
  | .serious => (euros 501, euros 10000)
  | .verySerious => (euros 10001, euros 100000)

/-- Whether one infringement is counted for each worker. -/
def Infringement.perWorker : Infringement → Bool
  | .hiringOutsidePermit | .hiringWithoutPermit => true
  | _ => false

/-- Fines that an employer risks for `n` workers. -/
def exposure (i : Infringement) (n : Nat) : NatCents × NatCents :=
  let k := if i.perWorker then n else min n 1
  (i.gravity.fine.1 * k, i.gravity.fine.2 * k)

/-- Three workers without permit cost the employer at least 30.003 euros. -/
theorem three_workers : (exposure .hiringWithoutPermit 3).1 = euros 30003 := by decide

/-- For the same work without permit the employer risks ten times what the worker does. -/
theorem employer_risks_more : (Infringement.hiringWithoutPermit.gravity.fine).2 = 10 * (Infringement.workWithoutAnyPermit.gravity.fine).2 := by decide

/-- Whether the main contractor answers jointly for the fine of a subcontractor, and for its other liabilities to the administration and the worker.
    [LO:2000:4 art. 55] «Si el sancionado por una infracción prevista en los artículos 52.e) o 54.1.d) de esta Ley fuera subcontratista de otra empresa, el contratista principal y todos los subcontratistas intermedios que conocieran que la empresa sancionada empleaba a extranjeros sin contar con la correspondiente
    autorización, responderán, solidariamente, tanto de las sanciones económicas derivadas de las sanciones, como de las demás responsabilidades» «no podrán ser considerados responsables si
    hubieran respetado la diligencia debida» -/
def contractorAnswers (i : Infringement) (knew dueDiligence : Bool) : Bool :=
  (i == .hiringOutsidePermit || i == .hiringWithoutPermit) && knew && !dueDiligence

/-- Closing of the premises, months. [LO:2000:4 art. 55] «la clausura del establecimiento o local desde seis meses a cinco años» -/
def closureMonths (i : Infringement) : Option (Nat × Nat) := if i = .hiringWithoutPermit then some (6, 60) else none

/-- Months of limitation of the infringement and of the sanction. [LO:2000:4 art. 56] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis
    meses.» «Las sanciones impuestas por infracciones muy graves prescribirán a los cinco años, las graves a los dos años y las impuestas por infracciones leves al año.» -/
def Gravity.limitation : Gravity → Nat × Nat
  | .minor => (6, 12)
  | .serious => (24, 24)
  | .verySerious => (36, 60)

/-- The sanction never lapses before the infringement would have. -/
theorem sanction_lasts_as_long (g : Gravity) : g.limitation.1 ≤ g.limitation.2 := by cases g <;> decide

/-! ## Expulsion -/

inductive Sanction where
  | fineOnly
  /-- Expulsion instead of the fine, by a reasoned decision that weighs the facts. -/
  | fineOrExpulsion
  deriving DecidableEq, Repr

/-- [LO:2000:4 art. 57] «Cuando los infractores sean extranjeros y realicen conductas de las tipificadas como muy graves, o conductas graves de las previstas en los apartados a), b), c), d) y f) del
    artículo 53.1 de esta Ley Orgánica, podrá aplicarse, en atención al principio de proporcionalidad, en lugar de la sanción de multa, la expulsión del territorio español» «En ningún caso podrán
    imponerse conjuntamente las sanciones de expulsión y multa.» -/
def sanctionOf (foreigner : Bool) (i : Infringement) : Sanction :=
  if !foreigner then .fineOnly
  else match i with
    | .irregularStay | .workWithoutAnyPermit | .hiringWithoutPermit | .shamEmployment => .fineOrExpulsion
    | _ => .fineOnly

/-- A sham marriage is by itself no ground for expulsion: art. 53.2.b is not among the paragraphs that art. 57 names. -/
theorem sham_marriage_only_a_fine (f : Bool) : sanctionOf f .shamMarriage = .fineOnly := by cases f <;> rfl

/-- Persons who can hardly be expelled. [LO:2000:4 art. 57] «La sanción de expulsión no podrá ser impuesta, salvo que la infracción cometida sea la prevista en el artículo 54, letra a) del apartado 1, o
    suponga una reincidencia en la comisión, en el término de un año, de una infracción de la misma naturaleza sancionable con la expulsión» «Los nacidos en España que hayan residido legalmente en los
    últimos cinco años.» «Los residentes de larga duración.» «Los que hayan sido españoles de origen y hubieran perdido la nacionalidad española.» «así como los que perciban una prestación contributiva
    por desempleo» -/
def expulsionBarred (protectedPerson againstNationalSecurity repeatedWithinYear : Bool) : Bool := protectedPerson && !againstNationalSecurity && !repeatedWithinYear

/-- [LO:2000:4 art. 57] «que el extranjero haya sido condenado, dentro o fuera de España, por una conducta dolosa que constituya en nuestro país delito sancionado con pena privativa de libertad superior a
    un año, salvo que los antecedentes penales hubieran sido cancelados» -/
def expulsionForConviction (intentional : Bool) (offenceOverOneYear recordCancelled : Bool) : Bool := intentional && offenceOverOneYear && !recordCancelled

/-- Longest entry ban in years. One who is only sent back at the border gets no ban by that alone: the Constitutional Court annulled those words of paragraph 7 (judgment 17/2013).
    Whoever leaves in the time given by art. 24 of the regulation gets none either. [LO:2000:4 art. 58] «su vigencia no excederá de cinco años» «podrá imponerse un período de
    prohibición de entrada de hasta diez años» [RD:2024:1155 art. 24] «no serán objeto de prohibición de entrada en el país» -/
def longestBan (graveThreat : Bool) : Nat := if graveThreat then 10 else 5

/-- Whether a proceeding for irregular stay can be opened against a woman who reports violence.
    [LO:2000:4 art. 31-bis] «no se incoará el expediente administrativo sancionador por infracción del artículo 53.1.a), y se suspenderá el expediente administrativo sancionador que se hubiera incoado
    por la comisión de dicha infracción con anterioridad a la denuncia» If the criminal case ends without a sign of violence, the proceeding goes on. -/
def stayProceedingPossible (reportedViolenceAndCaseOpen : Bool) : Bool := !reportedViolenceAndCaseOpen

end SpanishLaw.Public.Foreigners
