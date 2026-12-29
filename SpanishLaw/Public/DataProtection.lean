import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Personal data and digital rights

What Ley Orgánica 3/2018 adds to Regulation (EU) 2016/679: consent, minors, credit bureaus, cameras, blocking, processors, the delegate,
limitation, and the digital rights at work and on the internet. The Regulation itself is outside the sources: where a rule only points to
it, the answer is an input, and no function here says that a processing satisfies the Regulation. Internal reporting channels are in
`Labour/Whistleblowing.lean`.

COVERS LO:2018:3 3, 5-13, 19-24, 27, 32-34, 36-37, 64-65, 70-78, 84-90, 92-96
COVERS LO:2018:3 da-3, da-6, da-7, da-16
LEFT OUT LO:2018:3 3: evidence of the mandate of the deceased, and minors or persons with disabilities who died
LEFT OUT LO:2018:3 9, 28, 31: what the Regulation asks of the controller (further grounds for special data, impact assessment, register)
LEFT OUT LO:2018:3 12: exercise through the processor and special regimes of other laws
LEFT OUT LO:2018:3 13: what the remote access system must still be completed with
LEFT OUT LO:2018:3 20, 23, 32: profiles made from credit files, who runs exclusion lists, secure copies instead of blocking (`Public/DataAfterObjection.lean`)
LEFT OUT LO:2018:3 21: only the deletion after a failed operation is modelled
LEFT OUT LO:2018:3 22: cameras of the police, in prisons and for traffic, which other laws govern
LEFT OUT LO:2018:3 64-65: complaints that other authorities forward, warnings without a fine, and suspension of the time limits
LEFT OUT LO:2018:3 70: certification bodies and supervisors of codes of conduct
LEFT OUT LO:2018:3 71, 76: the amounts of the fines are in the Regulation
LEFT OUT LO:2018:3 73, 74: only the infringements that a contract or a procedure can contain are listed
LEFT OUT LO:2018:3 77: discipline of the officials responsible
LEFT OUT L:2023:2 32: how long reports are kept and who sees them (`Labour/Whistleblowing.lean`)
LEFT OUT LO:2018:3 84-86: duties of parents, networks and media without a number or a sanction of their own
LEFT OUT LO:2018:3 96: minors and persons with disabilities who died, and the regional civil laws
-/

namespace SpanishLaw.Public.DataProtection

open SpanishLaw.Core

/-! ## Time limits -/

/-- Last day of a time limit in days of the Regulation or of this law, also between private persons.
    [LO:2018:3 art. da-3] «con independencia de que se refieran a relaciones entre particulares o con entidades del sector público»
    «Cuando los plazos se señalen por días, se entiende que estos son hábiles, excluyéndose del cómputo los sábados, los domingos y los declarados
    festivos.» -/
def expiryInDays (p : Place) (start : Date) (n : Nat) : Date := adminDaysExpiry p start n

/-- Last day of a time limit in months or years.
    [LO:2018:3 art. da-3] «Si en el mes de vencimiento no hubiera día equivalente a aquel en que comienza el cómputo, se entenderá que el plazo
    expira el último día del mes.» «Cuando el último día del plazo sea inhábil, se entenderá prorrogado al primer día hábil siguiente.» -/
def expiryInMonths (p : Place) (start : Date) (n : Nat) : Date := adminExpiry p start (.months n)

/-- Between private persons too these limits end later than, or together with, the civil ones. -/
theorem not_before_the_civil_term (p : Place) (d : Date) (n : Nat) (h : Modern ((Span.months n).lastDay d)) :
    civilExpiry d (.months n) ≤ expiryInMonths p d n := civil_le_admin p d (.months n) h

/-! ## Consent -/

/-- A consent as given, with what the law asks of it. -/
structure Consent where
  free : Bool
  specific : Bool
  informed : Bool
  unambiguous : Bool
  /-- A statement or a clear affirmative act. -/
  affirmativeAct : Bool
  /-- How many purposes it is asked for, and for how many it was given expressly and separately. -/
  purposes : Nat
  purposesConsented : Nat
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 6] «toda manifestación de voluntad libre, específica, informada e inequívoca por la que este acepta, ya sea mediante una
    declaración o una clara acción afirmativa, el tratamiento de datos personales que le conciernen» «Cuando se pretenda fundar el tratamiento de
    los datos en el consentimiento del afectado para una pluralidad de finalidades será preciso que conste de manera específica e inequívoca que
    dicho consentimiento se otorga para todas ellas.» -/
def Consent.valid (c : Consent) : Bool :=
  c.free && c.specific && c.informed && c.unambiguous && c.affirmativeAct && decide (c.purposes ≤ c.purposesConsented)

/-- Whether a contract may make its performance depend on a consent.
    [LO:2018:3 art. 6] «No podrá supeditarse la ejecución del contrato a que el afectado consienta el tratamiento de los datos personales para
    finalidades que no guarden relación con el mantenimiento, desarrollo o control de la relación contractual.» -/
def mayConditionContract (purposeServesContract : Bool) : Bool := purposeServesContract

/-- One consent for two purposes, given for one of them only, is no consent for the whole. -/
theorem every_purpose_needs_consent (c : Consent) (h : c.purposesConsented < c.purposes) : c.valid = false := by
  simp [Consent.valid, Nat.not_le.mpr h]

/-- Who gives the consent for a minor. -/
inductive ConsentBy where
  | minor
  | parentsOrGuardian
  /-- A law asks that the parents assist in the act itself in whose context the data are collected. -/
  | withAssistance
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 7] «El tratamiento de los datos personales de un menor de edad únicamente podrá fundarse en su consentimiento cuando sea mayor de
    catorce años. Se exceptúan los supuestos en que la ley exija la asistencia de los titulares de la patria potestad o tutela para la
    celebración del acto o negocio jurídico en cuyo contexto se recaba el consentimiento para el tratamiento.» «El tratamiento de los datos de los
    menores de catorce años, fundado en el consentimiento, solo será lícito si consta el del titular de la patria potestad o tutela»
    Reading adopted: *mayor de catorce años* from the fourteenth birthday, since the second paragraph is only for those below fourteen. -/
def consentOfMinor (birth today : Date) (lawAsksForAssistance : Bool) : ConsentBy :=
  if completedAgeYears birth today < 14 then .parentsOrGuardian
  else if lawAsksForAssistance then .withAssistance else .minor

theorem fourteenth_birthday :
    consentOfMinor ⟨2012, 5, 10⟩ ⟨2026, 5, 9⟩ false = .parentsOrGuardian ∧ consentOfMinor ⟨2012, 5, 10⟩ ⟨2026, 5, 10⟩ false = .minor := by decide

/-- Photographs of pupils or players on a social network of the school or club.
    [LO:2018:3 art. 92] «Cuando dicha publicación o difusión fuera a tener lugar a través de servicios de redes sociales o servicios equivalentes
    deberán contar con el consentimiento del menor o sus representantes legales, conforme a lo prescrito en el artículo 7 de esta ley orgánica.» -/
def mayPublishMinorOnNetwork (birth today : Date) (minorConsents parentsConsent : Bool) : Bool :=
  match consentOfMinor birth today false with
  | .minor => minorConsents
  | _ => parentsConsent

/-- Data that consent alone does not open. [LO:2018:3 art. 9] «el solo consentimiento del afectado no bastará para levantar la prohibición del
    tratamiento de datos cuya finalidad principal sea identificar su ideología, afiliación sindical, religión, orientación sexual, creencias u origen
    racial o étnico» -/
inductive SpecialData where
  | ideology | unionMembership | religion | sexualOrientation | beliefs | racialOrEthnicOrigin
  /-- Health, genetic or biometric data, sexual life: special under the Regulation but not in this list. -/
  | otherSpecial
  deriving DecidableEq, Repr

/-- Whether express consent, taken alone, lifts the prohibition; `none`: this law does not forbid it, and the answer is in the Regulation.
    [LO:2018:3 art. 9] «Lo dispuesto en el párrafo anterior no impedirá el tratamiento de dichos datos al amparo de los restantes supuestos
    contemplados en el artículo 9.2 del Reglamento (UE) 2016/679, cuando así proceda.» -/
def consentLiftsProhibition (d : SpecialData) (mainPurposeIsToIdentify : Bool) : Option Bool :=
  if d ≠ .otherSpecial ∧ mainPurposeIsToIdentify then some false else none

/-- Asking employees for their union membership in order to know it cannot rest on their consent. -/
theorem consent_is_not_enough (d : SpecialData) (h : d ≠ .otherSpecial) : consentLiftsProhibition d true = some false := by
  simp [consentLiftsProhibition, h]

/-- Who may process data on convictions and crimes, outside of the prosecution itself.
    [LO:2018:3 art. 10] «solo podrá llevarse a cabo cuando se encuentre amparado en una norma de Derecho de la Unión, en esta ley orgánica o en otras
    normas de rango legal» «solo serán posibles cuando sean llevados a cabo por abogados y procuradores y tengan por objeto recoger la información
    facilitada por sus clientes para el ejercicio de sus funciones» -/
def mayProcessConvictions (lawAllows lawyerForClient : Bool) : Bool := lawAllows || lawyerForClient

/-- An employer without a law that says so cannot ask for a criminal record, and consent is no argument of the rule. -/
theorem criminal_record_needs_a_law : mayProcessConvictions false false = false := rfl

/-- Data on administrative infringements and sanctions. Unlike for convictions, consent is enough here.
    [LO:2018:3 art. 27] «Que los responsables de dichos tratamientos sean los órganos competentes para la instrucción del procedimiento sancionador,
    para la declaración de las infracciones o la imposición de las sanciones.» «Que el tratamiento se limite a los datos estrictamente necesarios para la
    finalidad perseguida por aquel.» «Cuando no se cumpla alguna de las condiciones previstas en el apartado anterior, los tratamientos de datos referidos a
    infracciones y sanciones administrativas habrán de contar con el consentimiento del interesado o estar autorizados por una norma con rango de ley»
    «Fuera de los supuestos señalados en los apartados anteriores» «solo serán posibles cuando sean llevados a cabo por abogados y procuradores» -/
def mayProcessAdministrativeSanctions (competentBody strictlyNecessary consent lawAllows lawyerForClient : Bool) : Bool :=
  (competentBody && strictlyNecessary) || consent || lawAllows || lawyerForClient

/-- Consent opens the data on fines, never by itself those on crimes. -/
theorem consent_counts_for_fines_only :
    mayProcessAdministrativeSanctions false false true false false = true ∧ mayProcessConvictions false false = false := by decide

/-- Whether a legal duty or a public task can be the ground of a processing: a contract, a circular or an internal rule is no such ground.
    [LO:2018:3 art. 8] «solo podrá considerarse fundado en el cumplimiento de una obligación legal exigible al responsable» «cuando así lo prevea una
    norma de Derecho de la Unión Europea o una norma con rango de ley» «solo podrá considerarse fundado en el cumplimiento de una misión realizada en
    interés público o en el ejercicio de poderes públicos conferidos al responsable» «cuando derive de una competencia atribuida por una norma con rango
    de ley» -/
inductive PublicGround where
  | legalDuty (byUnionLaw byStatute : Bool)
  | publicTask (competenceByStatute : Bool)
  deriving DecidableEq, Repr

def PublicGround.canCarry : PublicGround → Bool
  | .legalDuty u s => u || s
  | .publicTask s => s

/-- Contact data of the staff of a company, and data of sole traders and professionals: presumed to be covered by legitimate interest.
    [LO:2018:3 art. 19] «Salvo prueba en contrario, se presumirá amparado en lo dispuesto en el artículo 6.1.f) del Reglamento (UE) 2016/679»
    «Que el tratamiento se refiera únicamente a los datos necesarios para su localización profesional.» «Que la finalidad del tratamiento sea únicamente
    mantener relaciones de cualquier índole con la persona jurídica en la que el afectado preste sus servicios.» «cuando se refieran a ellos únicamente en
    dicha condición y no se traten para entablar una relación con los mismos como personas físicas» -/
inductive BusinessContact where
  | staffOfLegalPerson (onlyProfessionalContactData onlyForRelationsWithTheFirm : Bool)
  | soleTraderOrProfessional (onlyInThatCapacity toDealAsPrivatePerson : Bool)
  deriving DecidableEq, Repr

def BusinessContact.presumedLawful : BusinessContact → Bool
  | .staffOfLegalPerson d p => d && p
  | .soleTraderOrProfessional c q => c && !q

/-! ## Information, access, confidentiality -/

/-- First layer of the information. [LO:2018:3 art. 11] «La identidad del responsable del tratamiento y de su representante, en su caso.»
    «La finalidad del tratamiento.» «La posibilidad de ejercer los derechos establecidos en los artículos 15 a 22 del Reglamento (UE) 2016/679.»
    «Las categorías de datos objeto de tratamiento.» «Las fuentes de las que procedieran los datos.» -/
structure FirstLayer where
  controller : Bool
  purpose : Bool
  rights : Bool
  profilingSaid : Bool
  /-- The right to object to automated decisions, where the Regulation gives it. -/
  automatedDecisionsSaid : Bool
  categories : Bool
  sources : Bool
  /-- An electronic address or other simple and immediate way to the rest. -/
  linkToTheRest : Bool
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 11] «Si los datos obtenidos del afectado fueran a ser tratados para la elaboración de perfiles, la información básica comprenderá
    asimismo esta circunstancia. En este caso, el afectado deberá ser informado de su derecho a oponerse a la adopción de decisiones individuales
    automatizadas que produzcan efectos jurídicos sobre él o le afecten significativamente de modo similar, cuando concurra este derecho» «Cuando los datos
    personales no hubieran sido obtenidos del afectado» `rightAgainstAutomated`: art. 22 of the Regulation gives the right. -/
def FirstLayer.sufficient (l : FirstLayer) (fromThePerson profiling rightAgainstAutomated : Bool) : Bool :=
  l.controller && l.purpose && l.rights && l.linkToTheRest && (!profiling || (l.profilingSaid && (!rightAgainstAutomated || l.automatedDecisionsSaid)))
    && (fromThePerson || (l.categories && l.sources))

/-- Whether a request for access can be treated as repetitive; `lastRequest`: the request before.
    [LO:2018:3 art. 13] «se podrá considerar repetitivo el ejercicio del derecho de acceso en más de una ocasión durante el plazo de seis meses, a
    menos que exista causa legítima para ello» -/
def accessIsRepetitive (p : Place) (lastRequest : Option Date) (today : Date) (legitimateCause : Bool) : Bool :=
  !legitimateCause && match lastRequest with
    | none => false
    | some d => decide (today ≤ expiryInMonths p d 6)

/-- Whether the controller can ask for money.
    [LO:2018:3 art. 12] «Serán gratuitas las actuaciones llevadas a cabo por el responsable del tratamiento para atender las solicitudes de ejercicio
    de estos derechos, sin perjuicio de lo dispuesto en los artículos 12.5 y 15.3 del Reglamento (UE) 2016/679 y en los apartados 3 y 4 del artículo
    13 de esta ley orgánica.» [LO:2018:3 art. 13] «Cuando el afectado elija un medio distinto al que se le ofrece que suponga un coste
    desproporcionado, la solicitud será considerada excesiva, por lo que dicho afectado asumirá el exceso de costes que su elección comporte.»
    `otherwiseUnderRegulation`: artt. 12(5) or 15(3) of the Regulation allow a fee. -/
def feeAllowed (repetitive costlyMeansChosen otherwiseUnderRegulation : Bool) : Bool :=
  repetitive || costlyMeansChosen || otherwiseUnderRegulation

theorem first_access_is_free (p : Place) (t : Date) (c : Bool) : feeAllowed (accessIsRepetitive p none t c) false false = false := by
  cases c <;> rfl

/-- Whether the duty of confidentiality still binds; the end of the contract makes no difference.
    [LO:2018:3 art. 5] «así como todas las personas que intervengan en cualquier fase de este estarán sujetas al deber de confidencialidad»
    «Las obligaciones establecidas en los apartados anteriores se mantendrán aun cuando hubiese finalizado la relación del obligado con el responsable o
    encargado del tratamiento.» -/
def boundToConfidentiality (tookPart _relationEnded : Bool) : Bool := tookPart

theorem confidentiality_has_no_end (e : Bool) : boundToConfidentiality true e = true := rfl

/-- Access to the data of a dead person by relatives, partners, heirs and those whom the dead person named.
    [LO:2018:3 art. 3] «Las personas vinculadas al fallecido por razones familiares o de hecho así como sus herederos podrán dirigirse al responsable o
    encargado del tratamiento» «Como excepción, las personas a las que se refiere el párrafo anterior no podrán acceder a los datos del causante, ni
    solicitar su rectificación o supresión, cuando la persona fallecida lo hubiese prohibido expresamente o así lo establezca una ley. Dicha
    prohibición no afectará al derecho de los herederos a acceder a los datos de carácter patrimonial del causante.» «Las personas o instituciones a las que
    el fallecido hubiese designado expresamente para ello podrán también solicitar, con arreglo a las instrucciones recibidas, el acceso» -/
def mayAccessDataOfDeceased (relativeOrPartner heir forbidden patrimonial namedAndWithinInstructions : Bool) : Bool :=
  namedAndWithinInstructions || if forbidden then heir && patrimonial else relativeOrPartner || heir

/-- Content on services of the information society, and profiles.
    [LO:2018:3 art. 96] «Dicha prohibición no afectará al derecho de los herederos a acceder a los contenidos que pudiesen formar parte del caudal
    relicto.» «Las personas legitimadas en el apartado anterior podrán decidir acerca del mantenimiento o eliminación de los perfiles personales de
    personas fallecidas en redes sociales o servicios equivalentes, a menos que el fallecido hubiera decidido acerca de esta circunstancia, en cuyo caso
    se estará a sus instrucciones.» `instruction`: `some true` keep, `some false` delete. -/
def profileKept (instruction : Option Bool) (entitledWantIt : Bool) : Bool := instruction.getD entitledWantIt

theorem the_dead_decide_first (i a b : Bool) : profileKept (some i) a = profileKept (some i) b := rfl

/-! ## Credit bureaus -/

/-- The entry of an unpaid debt in a common system of credit information (*fichero de morosos*). -/
structure DebtEntry where
  reportedByCreditor : Bool
  certainDueAndPayable : Bool
  /-- The debtor has claimed against existence or amount before an authority, a court or a binding alternative procedure. -/
  disputed : Bool
  /-- Warned in the contract or when payment was asked, with the systems named. -/
  warnedByCreditor : Bool
  dueOn : Date
  stillUnpaid : Bool
  principal : NatCents
  /-- Day on which the system notified the debtor of the entry. -/
  reportedToSystem : Date
  systemNotified : Option Date
  /-- The keeper of the system has joined other data on the debtor, from other sources, for a profile or a score. -/
  joinedToOtherDataForProfile : Bool
  deriving DecidableEq, Repr

/-- Last day on which the data can stay. [LO:2018:3 art. 20] «Que los datos únicamente se mantengan en el sistema mientras persista el
    incumplimiento, con el límite máximo de cinco años desde la fecha de vencimiento de la obligación dineraria, financiera o de crédito.»
    Reading adopted: a *límite máximo* of storage is no *plazo*, so da-3 does not move its end. -/
def DebtEntry.lastDay (e : DebtEntry) : Date := e.dueOn.addYears 5

/-- [LO:2018:3 art. da-6] «No se incorporarán a los sistemas de información crediticia a los que se refiere el artículo 20.1 de esta ley orgánica
    deudas en que la cuantía del principal sea inferior a cincuenta euros.» -/
def DebtEntry.bigEnough (e : DebtEntry) : Bool := decide (euros 50 ≤ e.principal)

/-- Last day for the notice to the debtor; the data stay blocked until then, whether or not the notice has been sent.
    [LO:2018:3 art. 20] «deberá notificar al afectado la inclusión de tales datos» «dentro de los treinta días siguientes a la notificación de la deuda al
    sistema, permaneciendo bloqueados los datos durante ese plazo» -/
def DebtEntry.noticeDeadline (p : Place) (e : DebtEntry) : Date := expiryInDays p e.reportedToSystem 30

/-- Without a notice the entry is regular as long as the days for it run. -/
def DebtEntry.noticeInTime (p : Place) (e : DebtEntry) (today : Date) : Bool :=
  match e.systemNotified with
  | none => decide (today ≤ e.noticeDeadline p)
  | some d => decide (d ≤ e.noticeDeadline p)

/-- Whether the presumption of lawfulness covers the entry on day `today`.
    [LO:2018:3 art. 20] «Salvo prueba en contrario, se presumirá lícito» «Que los datos hayan sido facilitados por el acreedor o por quien actúe por su
    cuenta o interés.» «Que los datos se refieran a deudas ciertas, vencidas y exigibles, cuya existencia o cuantía no hubiese sido objeto de reclamación
    administrativa o judicial por el deudor o mediante un procedimiento alternativo de resolución de disputas vinculante entre las partes.» «Que el
    acreedor haya informado al afectado en el contrato o en el momento de requerir el pago acerca de la posibilidad de inclusión en dichos sistemas,
    con indicación de aquéllos en los que participe.» «no ampara los supuestos en que la información crediticia fuese asociada por la entidad que mantuviera
    el sistema a informaciones adicionales a las contempladas en dicho apartado, relacionadas con el deudor y obtenidas de otras fuentes, a fin de llevar a
    cabo un perfilado del mismo» False means only that the presumption fails, except for debts below fifty euros, which da-6 forbids to list. -/
def DebtEntry.presumedLawful (p : Place) (e : DebtEntry) (today : Date) : Bool :=
  e.reportedByCreditor && e.certainDueAndPayable && !e.disputed && e.warnedByCreditor && e.stillUnpaid && decide (today ≤ e.lastDay) &&
    e.bigEnough && e.noticeInTime p today && !e.joinedToOtherDataForProfile

/-- Whether others can see the entry: not while the days for the notice run. -/
def DebtEntry.visible (p : Place) (e : DebtEntry) (today : Date) : Bool := e.presumedLawful p today && decide (e.noticeDeadline p < today)

/-- An entry of which the debtor was never told is never regular and visible at the same time. -/
theorem unnotified_entry_is_never_visible (p : Place) (e : DebtEntry) (t : Date) (h : e.systemNotified = none) : e.visible p t = false := by
  unfold DebtEntry.visible DebtEntry.presumedLawful DebtEntry.noticeInTime
  rw [h]
  by_cases k : e.noticeDeadline p < t
  · have : ¬ t ≤ e.noticeDeadline p := Int.not_le.mpr k
    simp [this]
  · simp [k]

/-- Paying ends the entry at once, not after some months. -/
theorem paid_debt_leaves (p : Place) (e : DebtEntry) (t : Date) (h : e.stillUnpaid = false) : e.presumedLawful p t = false := by
  simp [DebtEntry.presumedLawful, h]

/-- After five years from the due date no debt stays, however unpaid, and a later report starts no new period. -/
theorem five_years_from_due_date (p : Place) (e : DebtEntry) (t : Date) (h : ¬ t ≤ e.dueOn.addYears 5) : e.presumedLawful p t = false := by
  simp [DebtEntry.presumedLawful, DebtEntry.lastDay, h]

theorem disputed_debt_is_not_listed (p : Place) (e : DebtEntry) (t : Date) (h : e.disputed = true) : e.presumedLawful p t = false := by
  simp [DebtEntry.presumedLawful, h]

/-- Why somebody consults the system. [LO:2018:3 art. 20] «cuando quien consulte el sistema mantuviese una relación contractual con el afectado que
    implique el abono de una cuantía pecuniaria o este le hubiera solicitado la celebración de un contrato que suponga financiación, pago aplazado o
    facturación periódica» -/
inductive Enquiry where
  | runningContractWithPayments
  | applicationForCreditOrPeriodicBilling
  /-- Job applicant, spot sale for cash, curiosity. -/
  | anythingElse
  deriving DecidableEq, Repr

def mayConsult (q : Enquiry) : Bool := q != .anythingElse

/-- What the system may answer while the debtor contests the accuracy. [LO:2018:3 art. 20] «Cuando se hubiera ejercitado ante el sistema el derecho a la
    limitación del tratamiento de los datos impugnando su exactitud» «el sistema informará a quienes pudieran consultarlo con arreglo al párrafo anterior
    acerca de la mera existencia de dicha circunstancia, sin facilitar los datos concretos» -/
inductive SystemAnswer where
  | theDebt | onlyThatItIsContested | nothing
  deriving DecidableEq, Repr

def systemAnswer (q : Enquiry) (accuracyContestedAndPending : Bool) : SystemAnswer :=
  if !mayConsult q then .nothing else if accuracyContestedAndPending then .onlyThatItIsContested else .theDebt

/-- [LO:2018:3 art. 20] «en el caso de que se denegase la solicitud de celebración del contrato, o éste no llegara a celebrarse, como consecuencia de la
    consulta efectuada, quien haya consultado el sistema informe al afectado del resultado de dicha consulta» -/
def mustTellResult (consulted contractConcluded becauseOfConsultation : Bool) : Bool := consulted && !contractConcluded && becauseOfConsultation

/-- [LO:2018:3 art. 20] «Corresponderá al acreedor garantizar que concurren los requisitos exigidos para la inclusión en el sistema de la deuda,
    respondiendo de su inexistencia o inexactitud.» -/
inductive Answers where
  | creditor
  | system
  deriving DecidableEq, Repr

def answersForWrongDebt : Answers := .creditor

/-! ## Failed acquisitions -/

/-- Data that were handed over for a merger or the purchase of a business.
    [LO:2018:3 art. 21] «Salvo prueba en contrario, se presumirán lícitos los tratamientos de datos, incluida su comunicación con carácter previo»
    «siempre que los tratamientos fueran necesarios para el buen fin de la operación y garanticen, cuando proceda, la continuidad en
    la prestación de los servicios» «En el caso de que la operación no llegara a concluirse, la entidad cesionaria deberá proceder con carácter inmediato
    a la supresión de los datos, sin que sea de aplicación la obligación de bloqueo prevista en esta ley orgánica.» -/
inductive AfterOperation where
  | presumedLawful
  | deleteAtOnceWithoutBlocking
  | notCovered
  deriving DecidableEq, Repr

inductive OperationState where
  | pending | concluded | failed
  deriving DecidableEq, Repr

def buyerOfBusiness (necessary servicesContinueWhereDue : Bool) : OperationState → AfterOperation
  | .failed => .deleteAtOnceWithoutBlocking
  | _ => if necessary && servicesContinueWhereDue then .presumedLawful else .notCovered

/-! ## Video surveillance -/

/-- Last day on which images of a security camera can be kept; recorded sound at work follows the same rule (art. 89.3).
    [LO:2018:3 art. 22] «Los datos serán suprimidos en el plazo máximo de un mes desde su captación, salvo cuando hubieran de ser conservados para
    acreditar la comisión de actos que atenten contra la integridad de personas, bienes o instalaciones.» `none`: no last day here, kept as evidence.
    Reading adopted: the text calls this month a *plazo*, for the act of deletion, so by da-3 it ends on the next working day if its last day is not one. -/
def imagesUntil (p : Place) (captured : Date) (evidenceOfAttack : Bool) : Option Date :=
  if evidenceOfAttack then none else some (expiryInMonths p captured 1)

/-- Hours to hand evidence over. [LO:2018:3 art. 22] «las imágenes deberán ser puestas a disposición de la autoridad competente en un plazo máximo de
    setenta y dos horas desde que se tuviera conocimiento de la existencia de la grabación» -/
def handOverInTime (hoursSinceKnown : Nat) : Bool := decide (hoursSinceKnown ≤ 72)

/-- A policy that keeps images for sixty days fails even in the best case of the calendar. -/
theorem sixty_days_are_too_long :
    ∃ d : Date, imagesUntil .plain ⟨2026, 3, 10⟩ false = some d ∧ d < (⟨2026, 3, 10⟩ : Date).addDays 60 := ⟨⟨2026, 4, 10⟩, by decide, by decide⟩

/-- What the camera sees. [LO:2018:3 art. 22] «Solo podrán captarse imágenes de la vía pública en la medida en que resulte imprescindible para la
    finalidad mencionada en el apartado anterior. No obstante, será posible la captación de la vía pública en una extensión superior cuando fuese
    necesario para garantizar la seguridad de bienes o instalaciones estratégicos o de infraestructuras vinculadas al transporte, sin que en ningún caso
    pueda suponer la captación de imágenes del interior de un domicilio privado.» -/
inductive View where
  | ownPremises
  | streetIndispensable
  | streetBeyond
  | insideAHomeOfOthers
  deriving DecidableEq, Repr

def viewAllowed (strategicOrTransport : Bool) : View → Bool
  | .ownPremises | .streetIndispensable => true
  | .streetBeyond => strategicOrTransport
  | .insideAHomeOfOthers => false

/-- The sign. [LO:2018:3 art. 22] «mediante la colocación de un dispositivo informativo en lugar suficientemente visible identificando, al menos, la
    existencia del tratamiento, la identidad del responsable y la posibilidad de ejercitar los derechos previstos en los artículos 15 a 22 del Reglamento
    (UE) 2016/679» -/
def signSufficient (visible existence controller rights : Bool) : Bool := visible && existence && controller && rights

/-- Whether the law governs at all. [LO:2018:3 art. 22] «se considera excluido de su ámbito de aplicación el tratamiento por una persona física de
    imágenes que solamente capten el interior de su propio domicilio. Esta exclusión no abarca el tratamiento realizado por una entidad de seguridad
    privada que hubiera sido contratada para la vigilancia de un domicilio y tuviese acceso a las imágenes.» -/
def householdExempt (naturalPerson onlyInsideOwnHome securityCompanyHasAccess : Bool) : Bool :=
  naturalPerson && onlyInsideOwnHome && !securityCompanyHasAccess

/-! ## Cameras, sound, position and devices at work -/

inductive Zone where
  | workArea
  /-- [LO:2018:3 art. 89] «lugares destinados al descanso o esparcimiento de los trabajadores o los empleados públicos, tales como vestuarios, aseos,
      comedores y análogos» -/
  | restArea
  deriving DecidableEq, Repr

/-- A monitoring measure of an employer. -/
structure Monitoring where
  zone : Zone
  recordsSound : Bool
  /-- For the control of work within its legal frame and limits. -/
  forControlWithinLimits : Bool
  informedBeforehand : Bool
  representativesInformed : Bool
  hasRepresentatives : Bool
  /-- Relevant risks for installations, goods and persons that come from the activity, with proportionality and least intervention. -/
  soundRiskAndProportion : Finding
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 89] «Los empleadores habrán de informar con carácter previo, y de forma expresa, clara y concisa, a los trabajadores o los empleados
    públicos y, en su caso, a sus representantes, acerca de esta medida.» -/
def Monitoring.informed (m : Monitoring) : Bool := m.informedBeforehand && (!m.hasRepresentatives || m.representativesInformed)

/-- Whether the measure is allowed; `none` while the risk that justifies sound has not been assessed.
    [LO:2018:3 art. 89] «En ningún caso se admitirá la instalación de sistemas de grabación de sonidos ni de videovigilancia en lugares destinados al
    descanso o esparcimiento» «La utilización de sistemas similares a los referidos en los apartados anteriores para la grabación de sonidos en el lugar
    de trabajo se admitirá únicamente cuando resulten relevantes los riesgos para la seguridad de las instalaciones, bienes y personas derivados de la
    actividad que se desarrolle en el centro de trabajo y siempre respetando el principio de proporcionalidad, el de intervención mínima y las garantías
    previstas en los apartados anteriores.» -/
def Monitoring.allowed (m : Monitoring) : Option Bool :=
  if m.zone = .restArea || !m.forControlWithinLimits || !m.informed then some false
  else if m.recordsSound then m.soundRiskAndProportion.decide true false else some true

/-- No information, purpose or risk opens a changing room or a canteen to cameras. -/
theorem rest_areas_are_closed (m : Monitoring) (h : m.zone = .restArea) : m.allowed = some false := by simp [Monitoring.allowed, h]

/-- Images of a flagrant unlawful act without prior information of the staff.
    [LO:2018:3 art. 89] «En el supuesto de que se haya captado la comisión flagrante de un acto ilícito por los trabajadores o los empleados públicos se
    entenderá cumplido el deber de informar cuando existiese al menos el dispositivo al que se refiere el artículo 22.4 de esta ley orgánica.» -/
def dutyToInformMet (m : Monitoring) (flagrantUnlawfulAct sign : Bool) : Bool := m.informed || (flagrantUnlawfulAct && sign)

theorem hidden_camera_never_informs (m : Monitoring) (f : Bool) (h : m.informed = false) : dutyToInformMet m f false = false := by
  simp [dutyToInformMet, h]

/-- Position of vehicles and telephones. [LO:2018:3 art. 90] «Con carácter previo, los empleadores habrán de informar de forma expresa, clara e
    inequívoca a los trabajadores o los empleados públicos y, en su caso, a sus representantes, acerca de la existencia y características de estos
    dispositivos. Igualmente deberán informarles acerca del posible ejercicio de los derechos de acceso, rectificación, limitación del tratamiento y
    supresión.» -/
def geolocationAllowed (forControlWithinLimits staffInformed representativesInformedOrNone rightsExplained : Bool) : Bool :=
  forControlWithinLimits && staffInformed && representativesInformedOrNone && rightsExplained

/-- Why the employer opens the content of a computer or telephone that it gave to an employee. -/
inductive DevicePurpose where
  | controlOfDuties
  | integrityOfDevice
  | anythingElse
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 87] «El empleador podrá acceder a los contenidos derivados del uso de medios digitales facilitados a los trabajadores a los solos
    efectos de controlar el cumplimiento de las obligaciones laborales o estatutarias y de garantizar la integridad de dichos dispositivos.» «El acceso por
    el empleador al contenido de dispositivos digitales respecto de los que haya admitido su uso con fines privados requerirá que se especifiquen de modo
    preciso los usos autorizados y se establezcan garantías para preservar la intimidad de los trabajadores»
    «Los trabajadores deberán ser informados de los criterios de utilización a los que se refiere este apartado.» `criteriaSet`: with the part of the
    representatives that the next definition quotes. -/
def mayOpenDevice (why : DevicePurpose) (criteriaSet staffInformed privateUseAdmitted usesSpecified guarantees : Bool) : Bool :=
  why != .anythingElse && criteriaSet && staffInformed && (!privateUseAdmitted || (usesSpecified && guarantees))

/-- Who takes part in the criteria for devices. [LO:2018:3 art. 87] «En su elaboración deberán participar los representantes de los trabajadores.» For the
    policy on disconnection they are only heard. [LO:2018:3 art. 88] «El empleador, previa audiencia de los representantes de los trabajadores, elaborará
    una política interna dirigida a trabajadores, incluidos los que ocupen puestos directivos, en la que definirán las modalidades de ejercicio del
    derecho a la desconexión y las acciones de formación y de sensibilización del personal sobre un uso razonable de las herramientas tecnológicas» -/
structure DisconnectionPolicy where
  representativesHeard : Bool
  coversManagers : Bool
  definesModalities : Bool
  trainingAndAwareness : Bool
  coversRemoteWork : Bool
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 88] «En particular, se preservará el derecho a la desconexión digital en los supuestos de realización total o parcial del trabajo a
    distancia» -/
def DisconnectionPolicy.complete (d : DisconnectionPolicy) (hasRemoteWork : Bool) : Bool :=
  d.representativesHeard && d.coversManagers && d.definesModalities && d.trainingAndAwareness && (!hasRemoteWork || d.coversRemoteWork)

/-- Whether the employee has the right at a given moment. Managers have it too, and the size of the firm is no argument.
    [LO:2018:3 art. 88] «Los trabajadores y los empleados públicos tendrán derecho a la desconexión digital a fin de garantizar, fuera del tiempo de
    trabajo legal o convencionalmente establecido, el respeto de su tiempo de descanso, permisos y vacaciones» -/
def mayStayDisconnected (withinWorkingTime : Bool) : Bool := !withinWorkingTime

/-- A policy that leaves the managers out is not the one that the law asks for. -/
theorem managers_cannot_be_left_out (d : DisconnectionPolicy) (r : Bool) (h : d.coversManagers = false) : d.complete r = false := by
  simp [DisconnectionPolicy.complete, h]

/-! ## Advertising -/

/-- Whether direct marketing can be sent. [LO:2018:3 art. 23] «Quienes pretendan realizar comunicaciones de mercadotecnia directa, deberán previamente
    consultar los sistemas de exclusión publicitaria que pudieran afectar a su actuación, excluyendo del tratamiento los datos de los afectados que
    hubieran manifestado su oposición o negativa al mismo.» «No será necesario realizar la consulta a la que se refiere el párrafo anterior cuando el
    afectado hubiera prestado, conforme a lo dispuesto en esta ley orgánica, su consentimiento para recibir la comunicación a quien pretenda
    realizarla.» True means only that this article does not forbid it; calls have rules of their own (`Public/Telecommunications.lean`). -/
def marketingNotBarred (consentToSender listsConsulted onTheList : Bool) : Bool := consentToSender || (listsConsulted && !onTheList)

/-- Processing for the protection of those who report infringements is lawful if it is needed for that.
    [LO:2018:3 art. 24] «Serán lícitos los tratamientos de datos personales necesarios para garantizar la protección de las personas que informen sobre
    infracciones normativas.» How long and by whom: `Labour/Whistleblowing.lean`. -/
def reportingSystemLawful (necessaryForProtection : Bool) : Bool := necessaryForProtection

/-! ## Blocking and processors -/

/-- What to do with data that are rectified or deleted. -/
inductive Disposal where
  | block
  | deleteWithoutBlocking
  | destroy
  deriving DecidableEq, Repr

/-- Data for which the law itself says that the duty to block does not hold. [LO:2018:3 art. 22] «No será de aplicación a estos tratamientos la obligación de
    bloqueo prevista en el artículo 32 de esta ley orgánica.»
    [L:2023:2 art. 32] «Las comunicaciones a las que no se haya dado curso solamente podrán constar de forma anonimizada, sin que sea de aplicación la
    obligación de bloqueo prevista en el artículo 32 de la Ley Orgánica 3/2018» -/
inductive DataKind where
  | ordinary
  | securityCameras
  | failedOperation
  /-- Reports to an internal channel that were not pursued: `Labour/Whistleblowing.lean`. -/
  | reportNotPursued
  /-- An exception that the authority has fixed. -/
  | exceptedByAuthority
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 32] «El responsable del tratamiento estará obligado a bloquear los datos cuando proceda a su rectificación o supresión.» «y solo por el
    plazo de prescripción de las mismas. Transcurrido ese plazo deberá procederse a la destrucción de los datos» «podrán fijar excepciones a la
    obligación de bloqueo establecida en este artículo» `liabilitiesOpen`: liabilities from the processing are not yet time-barred. -/
def onDeletion (k : DataKind) (liabilitiesOpen : Bool) : Disposal :=
  match k with
  | .ordinary => if liabilitiesOpen then .block else .destroy
  | _ => .deleteWithoutBlocking

/-- For whom blocked data can be opened. [LO:2018:3 art. 32] «excepto para la puesta a disposición de los datos a los jueces y tribunales, el Ministerio
    Fiscal o las Administraciones Públicas competentes, en particular de las autoridades de protección de datos, para la exigencia de posibles
    responsabilidades derivadas del tratamiento» «Los datos bloqueados no podrán ser tratados para ninguna finalidad distinta de la señalada en el apartado
    anterior.» -/
inductive BlockedUse where
  | courtsProsecutorAuthorityForLiability
  | ownDefenceOrBusiness
  | marketing
  deriving DecidableEq, Repr

def mayUseBlocked (u : BlockedUse) : Bool := u == .courtsProsecutorAuthorityForLiability

/-- A supplier named processor in the contract. -/
structure Supplier where
  /-- Acts in its own name towards the persons and does not say that it acts for another. -/
  ownNameTowardsPersons : Bool
  underPublicProcurement : Bool
  usesDataForOwnPurposes : Bool
  deriving DecidableEq, Repr

/-- Whether the supplier is really a controller, whatever the contract calls it.
    [LO:2018:3 art. 33] «Tendrá la consideración de responsable del tratamiento y no la de encargado quien en su propio nombre y sin que conste que actúa por
    cuenta de otro, establezca relaciones con los afectados aun cuando exista un contrato o acto jurídico con el contenido fijado en el artículo 28.3 del
    Reglamento (UE) 2016/679. Esta previsión no será aplicable a los encargos de tratamiento efectuados en el marco de la legislación de contratación del
    sector público. Tendrá asimismo la consideración de responsable del tratamiento quien figurando como encargado utilizase los datos para sus propias
    finalidades.» -/
def Supplier.isController (s : Supplier) : Bool := (s.ownNameTowardsPersons && !s.underPublicProcurement) || s.usesDataForOwnPurposes

/-- What a processor does with the data at the end of the service. -/
inductive AtEnd where
  | destroy | giveBack | handToNewProcessor
  deriving DecidableEq, Repr

/-- [LO:2018:3 art. 33] «El responsable del tratamiento determinará si, cuando finalice la prestación de los servicios del encargado, los datos personales
    deben ser destruidos, devueltos al responsable o entregados, en su caso, a un nuevo encargado. No procederá la destrucción de los datos cuando exista
    una previsión legal que obligue a su conservación, en cuyo caso deberán ser devueltos al responsable» -/
def atEnd (controllerChooses : AtEnd) (lawAsksToKeep : Bool) : AtEnd :=
  if lawAsksToKeep && controllerChooses = .destroy then .giveBack else controllerChooses

/-- [LO:2018:3 art. 33] «El encargado del tratamiento podrá conservar, debidamente bloqueados, los datos en tanto pudieran derivarse responsabilidades de su
    relación con el responsable del tratamiento.» -/
def processorMayKeep (blocked liabilitiesPossible : Bool) : Bool := blocked && liabilitiesPossible

theorem data_that_must_be_kept_are_not_destroyed (c : AtEnd) : atEnd c true ≠ .destroy := by cases c <;> decide

/-! ## The delegate -/

/-- Entities that need a delegate (*delegado de protección de datos*) in any case. [LO:2018:3 art. 34] «y, en todo caso, cuando se trate de las siguientes
    entidades» «Los colegios profesionales y sus consejos generales.» «Los centros docentes que ofrezcan enseñanzas en cualquiera de los niveles establecidos
    en la legislación reguladora del derecho a la educación, así como las Universidades públicas y privadas.» «cuando traten habitual y sistemáticamente datos
    personales a gran escala» «cuando elaboren a gran escala perfiles de los usuarios del servicio» «Los establecimientos financieros de crédito.» «Las
    entidades aseguradoras y reaseguradoras.» «Los distribuidores y comercializadores de energía eléctrica y los distribuidores y comercializadores de gas
    natural.» «cuando lleven a cabo tratamientos basados en las preferencias de los afectados o realicen actividades que impliquen la elaboración de perfiles de
    los mismos» «Los centros sanitarios legalmente obligados al mantenimiento de las historias clínicas de los pacientes.» «Las entidades que tengan como
    uno de sus objetos la emisión de informes comerciales que puedan referirse a personas físicas.» «Las empresas de seguridad privada.» «Las federaciones
    deportivas cuando traten datos de menores de edad.» -/
inductive Entity where
  | professionalBody
  | schoolOrUniversity
  | electronicCommunications (regularAndLargeScale : Bool)
  | onlineService (profilesOnLargeScale : Bool)
  | creditInstitutionOrCreditFinance
  | insurer
  | investmentFirm
  | electricityOrGasSupplier
  | creditOrFraudBureau
  | advertising (byPreferencesOrProfiles : Bool)
  | healthCentre
  /-- A doctor or other health professional in a practice of one's own. -/
  | healthProfessionalAlone
  | commercialReports
  | onlineGambling
  | privateSecurity
  | sportsFederation (dataOfMinors : Bool)
  | anyOther
  deriving DecidableEq, Repr

/-- Whether a delegate must be designated; `byRegulation`: art. 37(1) of the Regulation asks for one (public bodies, large scale).
    [LO:2018:3 art. 34] «en los supuestos previstos en el artículo 37.1 del Reglamento (UE) 2016/679» «Se exceptúan los profesionales de la salud que, aun
    estando legalmente obligados al mantenimiento de las historias clínicas de los pacientes, ejerzan su actividad a título individual.» -/
def needsDelegate (e : Entity) (byRegulation : Bool) : Bool :=
  byRegulation || match e with
    | .electronicCommunications b | .onlineService b | .advertising b | .sportsFederation b => b
    | .healthProfessionalAlone | .anyOther => false
    | _ => true

/-- Size does not matter: neither does the list ask for a number of employees nor for a number of clients. A small insurer or a school needs one. -/
theorem insurers_and_schools_need_one (b : Bool) : needsDelegate .insurer b = true ∧ needsDelegate .schoolOrUniversity b = true := by
  cases b <;> decide

/-- Last day to tell the authority that a delegate was named or has left, voluntary ones too: ten working days by da-3.
    [LO:2018:3 art. 34] «Los responsables y encargados del tratamiento comunicarán en el plazo de diez días a la Agencia Española de Protección de Datos o, en
    su caso, a las autoridades autonómicas de protección de datos, las designaciones, nombramientos y ceses» -/
def delegateNoticeDeadline (p : Place) (event : Date) : Date := expiryInDays p event 10

/-- Ten days are ten working days: a change of 1 December 2026 can still be told on the 16th. -/
theorem ten_days_are_working_days : delegateNoticeDeadline .plain ⟨2026, 12, 1⟩ = ⟨2026, 12, 16⟩ := by decide

/-- Whether this law lets a natural person on the staff be dismissed as delegate or punished; for a delegate from outside it says nothing.
    [LO:2018:3 art. 36] «el delegado de protección de datos no podrá ser removido ni sancionado por el responsable o el encargado por desempeñar sus funciones
    salvo que incurriera en dolo o negligencia grave en su ejercicio» -/
def mayRemoveDelegate (forPerformingFunctions : Bool) (f : Fault) : Bool := !forPerformingFunctions || f.atLeastGross

/-- [LO:2018:3 art. 36] «no pudiendo oponer a este acceso el responsable o el encargado del tratamiento la existencia de cualquier deber de confidencialidad
    o secreto, incluyendo el previsto en el artículo 5 de esta ley orgánica» -/
def secrecyStopsDelegate : Bool := false

/-- Last day for the delegate to answer: two months to the person, one month when the authority sends the complaint; a controller without a
    delegate has the same month. [LO:2018:3 art. 37] «en el plazo máximo de dos meses a contar desde la recepción de la reclamación» «a fin de que este
    responda en el plazo de un mes» [LO:2018:3 art. 65] «el responsable o encargado deberá dar respuesta a la reclamación en el plazo de un mes» -/
def delegateAnswerBy (p : Place) (received : Date) (fromAuthority : Bool) : Date := expiryInMonths p received (if fromAuthority then 1 else 2)

/-- Decision of the Agency on admission. [LO:2018:3 art. 65] «deberá notificarse al reclamante en el plazo de tres meses. Si transcurrido este plazo no se
    produjera dicha notificación, se entenderá que prosigue la tramitación de la reclamación» «sin perjuicio de la facultad de la Agencia de archivar
    posteriormente y de forma expresa la reclamación» Silence therefore admits, but does not bind the Agency to the end. -/
def complaintGoesOn (p : Place) (lodged today : Date) (refusedInTime : Bool) : Option Bool :=
  if refusedInTime then some false else if today ≤ expiryInMonths p lodged 3 then none else some true

/-- What a procedure of the Agency is about. -/
inductive Procedure where
  /-- Only a request for access, rectification, deletion and the like that was not attended to. -/
  | requestNotAttended
  | infringement
  deriving DecidableEq, Repr

inductive Overdue where
  | complaintDeemedUpheld
  | lapsed
  deriving DecidableEq, Repr

/-- Months for the decision and what follows when they pass; from the notice of admission to the claimant, or from the decision to open.
    [LO:2018:3 art. 64] «el plazo para resolver el procedimiento será de seis meses a contar desde la fecha en que hubiera sido notificado al reclamante el
    acuerdo de admisión a trámite. Transcurrido ese plazo, el interesado podrá considerar estimada su reclamación.» «El procedimiento tendrá una duración
    máxima de doce meses a contar desde la fecha del acuerdo de inicio. Transcurrido ese plazo se producirá su caducidad» -/
def Procedure.months : Procedure → Nat
  | .requestNotAttended => 6
  | .infringement => 12

def Procedure.whenOverdue (k : Procedure) (p : Place) (start today : Date) : Option Overdue :=
  if today ≤ expiryInMonths p start k.months then none
  else some (match k with | .requestNotAttended => .complaintDeemedUpheld | .infringement => .lapsed)

/-- Silence helps the claimant in the one procedure and the accused in the other. -/
theorem silence_has_two_faces :
    Procedure.requestNotAttended.whenOverdue .plain ⟨2026, 1, 12⟩ ⟨2026, 7, 14⟩ = some .complaintDeemedUpheld ∧
    Procedure.infringement.whenOverdue .plain ⟨2026, 1, 12⟩ ⟨2026, 7, 14⟩ = none ∧
    Procedure.infringement.whenOverdue .plain ⟨2026, 1, 12⟩ ⟨2027, 1, 13⟩ = some .lapsed := by decide

/-! ## Infringements and limitation -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Years after which an infringement is time-barred. [LO:2018:3 art. 72] «se consideran muy graves y prescribirán a los tres años»
    [LO:2018:3 art. 73] «se consideran graves y prescribirán a los dos años» [LO:2018:3 art. 74] «Se consideran leves y prescribirán al año» -/
def Gravity.limitationYears : Gravity → Nat
  | .minor => 1
  | .serious => 2
  | .verySerious => 3

/-- Infringements that contracts and procedures often contain. -/
inductive Infringement where
  /-- [LO:2018:3 art. 72] «El tratamiento de datos personales sin que concurra alguna de las condiciones de licitud del tratamiento» -/
  | noLegalBasis
  /-- [LO:2018:3 art. 72] «La omisión del deber de informar al afectado acerca del tratamiento de sus datos personales» -/
  | noInformationAtAll
  /-- [LO:2018:3 art. 74] «por no facilitar toda la información exigida por los artículos 13 y 14 del Reglamento (UE) 2016/679» -/
  | incompleteInformation
  /-- [LO:2018:3 art. 72] «La vulneración del deber de confidencialidad establecido en el artículo 5 de esta ley orgánica.» -/
  | breachOfConfidentiality
  /-- [LO:2018:3 art. 72] «El impedimento o la obstaculización o la no atención reiterada del ejercicio de los derechos» -/
  | rightsObstructedOrRepeatedlyIgnored
  /-- [LO:2018:3 art. 74] «No atender las solicitudes de ejercicio de los derechos establecidos en los artículos 15 a 22 del Reglamento (UE) 2016/679, salvo que
      resultase de aplicación lo dispuesto en el artículo 72.1.k) de esta ley orgánica.» -/
  | requestIgnoredOnce
  /-- [LO:2018:3 art. 72] «El incumplimiento de la obligación de bloqueo de los datos establecida en el artículo 32 de esta ley orgánica cuando la misma sea
      exigible.» -/
  | noBlocking
  /-- [LO:2018:3 art. 72] «La utilización de los datos para una finalidad que no sea compatible con la finalidad para la cual fueron recogidos, sin contar con
      el consentimiento del afectado o con una base legal para ello.» -/
  | incompatiblePurpose
  /-- [LO:2018:3 art. 72] «La transferencia internacional de datos personales a un destinatario que se encuentre en un tercer país o a una organización
      internacional, cuando no concurran las garantías, requisitos o excepciones» -/
  | transferWithoutGuarantees
  /-- [LO:2018:3 art. 73] «La falta de adopción de aquellas medidas técnicas y organizativas que resulten apropiadas para garantizar un nivel de seguridad
      adecuado al riesgo del tratamiento» -/
  | noAppropriateSecurity
  /-- [LO:2018:3 art. 73] «El incumplimiento del deber del encargado del tratamiento de notificar al responsable del tratamiento las violaciones de seguridad
      de las que tuviera conocimiento.» -/
  | processorHidesBreach
  /-- [LO:2018:3 art. 74] «El incumplimiento por el encargado de las estipulaciones impuestas en el contrato o acto jurídico que regula el tratamiento o las
      instrucciones del responsable del tratamiento, salvo que esté legalmente obligado a ello» -/
  | processorBreaksInstructions
  /-- [LO:2018:3 art. 74] «No publicar los datos de contacto del delegado de protección de datos, o no comunicarlos a la autoridad de protección de datos,
      cuando su nombramiento sea exigible» -/
  | delegateNotPublishedOrTold
  /-- [LO:2018:3 art. 73] «Encargar el tratamiento de datos a un tercero sin la previa formalización de un contrato u otro acto jurídico escrito» -/
  | processorWithoutWrittenContract
  /-- [LO:2018:3 art. 73] «La contratación por un encargado del tratamiento de otros encargados sin contar con la autorización previa del responsable» -/
  | subprocessorWithoutAuthorisation
  /-- [LO:2018:3 art. 73] «El tratamiento de datos personales de un menor de edad sin recabar su consentimiento, cuando tenga capacidad para ello, o el del
      titular de su patria potestad o tutela» -/
  | minorWithoutConsent
  /-- [LO:2018:3 art. 73] «El incumplimiento de la obligación de designar un delegado de protección de datos cuando sea exigible su nombramiento» -/
  | noDelegate
  /-- [LO:2018:3 art. 73] «No disponer del registro de actividades de tratamiento» -/
  | noRegister
  /-- [LO:2018:3 art. 73] «El incumplimiento del deber de notificación a la autoridad de protección de datos de una violación de seguridad de los datos
      personales» -/
  | breachNotNotified
  /-- [LO:2018:3 art. 74] «La notificación incompleta, tardía o defectuosa a la autoridad de protección de datos de la información relacionada con una violación de
      seguridad» -/
  | breachNotifiedLate
  deriving DecidableEq, Repr

def Infringement.gravity : Infringement → Gravity
  | .noLegalBasis | .noInformationAtAll | .breachOfConfidentiality | .rightsObstructedOrRepeatedlyIgnored | .noBlocking | .incompatiblePurpose
  | .transferWithoutGuarantees => .verySerious
  | .noAppropriateSecurity | .processorHidesBreach | .processorWithoutWrittenContract | .subprocessorWithoutAuthorisation | .minorWithoutConsent | .noDelegate | .noRegister | .breachNotNotified => .serious
  | .incompleteInformation | .requestIgnoredOnce | .breachNotifiedLate | .processorBreaksInstructions | .delegateNotPublishedOrTold => .minor

/-- For the notice of a breach and for the information to the person, doing late or in part is classed lower than not doing at all. -/
theorem partial_performance_is_milder :
    Infringement.breachNotifiedLate.gravity.limitationYears < Infringement.breachNotNotified.gravity.limitationYears ∧
    Infringement.incompleteInformation.gravity.limitationYears < Infringement.noInformationAtAll.gravity.limitationYears := by decide

/-- Who can be punished: controllers, processors and their representatives, not the delegate.
    [LO:2018:3 art. 70] «No será de aplicación al delegado de protección de datos el régimen sancionador establecido en este Título.» Public bodies only get a
    declaration. [LO:2018:3 art. 77] «dictará resolución declarando la infracción y estableciendo, en su caso, las medidas que proceda adoptar para que cese la
    conducta o se corrijan los efectos de la infracción que se hubiese cometido, con excepción de la prevista en el artículo 58.2.i del Reglamento (UE)
    2016/679» That excepted measure is the fine. -/
inductive Offender where
  | privateControllerOrProcessor
  /-- State, regions, municipalities, their public bodies, independent authorities, the Bank of Spain, public universities, constitutional bodies,
      courts, public foundations, consortia, parliamentary and municipal groups; professional bodies and other corporations only where they use
      public powers. -/
  | publicBody
  | delegate
  deriving DecidableEq, Repr

def canBeFined (o : Offender) : Bool := o == .privateControllerOrProcessor

/-- Years after which a fine that was imposed can no longer be collected.
    [LO:2018:3 art. 78] «Las sanciones por importe igual o inferior a 40.000 euros, prescriben en el plazo de un año.» «Las sanciones por importe comprendido
    entre 40.001 y 300.000 euros prescriben a los dos años.» «Las sanciones por un importe superior a 300.000 euros prescriben a los tres años.»
    `none`: more than 40.000 and less than 40.001 euros. -/
def fineLimitationYears (fine : Nat) : Option Nat :=
  if fine ≤ euros 40000 then some 1
  else if fine < euros 40001 then none
  else if fine ≤ euros 300000 then some 2
  else some 3

/-- FINDING: the bands of art. 78 are not contiguous: a fine of 40.000,50 euros is in none of them, while at 300.000 euros the next band begins at once. -/
theorem fines_between_the_bands : fineLimitationYears 4000050 = none ∧ fineLimitationYears 30000050 = some 3 := by decide

/-- A higher fine is never barred sooner. -/
theorem higher_fine_lasts_longer (a b x y : Nat) (h : a ≤ b) (hx : fineLimitationYears a = some x) (hy : fineLimitationYears b = some y) : x ≤ y := by
  unfold fineLimitationYears euros at *
  (repeat' split at hx) <;> (repeat' split at hy) <;> simp only [Option.some.injEq, reduceCtorEq] at hx hy <;> omega

/-- Where the proceedings stand for the limitation. -/
inductive Interruption where
  | notOpened
  /-- Opened with the knowledge of the person, and not at a standstill for more than six months without that person's fault. -/
  | running
  /-- The day on which the six months of standstill have passed. -/
  | restarted (on : Date)
  deriving DecidableEq, Repr

/-- Last day before the infringement is time-barred; `none`: interrupted. [LO:2018:3 art. 75] «Interrumpirá la prescripción la iniciación, con conocimiento del interesado, del procedimiento sancionador, reiniciándose
    el plazo de prescripción si el expediente sancionador estuviere paralizado durante más de seis meses por causas no imputables al presunto infractor.» The
    period begins again as a whole. Reading adopted: da-3 holds for all *plazos* of this law, so also for this one (*plazo de prescripción*). -/
def infringementBarredAfter (p : Place) (g : Gravity) (committed : Date) : Interruption → Option Date
  | .notOpened => some (expiryInMonths p committed (12 * g.limitationYears))
  | .running => none
  | .restarted d => some (expiryInMonths p d (12 * g.limitationYears))

/-- [LO:2018:3 art. 76] «cuando la autoridad competente sea la Agencia Española de Protección de Datos, la sanción fuese superior a un millón de euros y el infractor
    sea una persona jurídica» -/
def publishedInGazette (byStateAgency legalPerson : Bool) (fine : NatCents) : Bool := byStateAgency && legalPerson && decide (euros 1000000 < fine)

/-! ## Identification in public notices -/

/-- How a person is named in a published administrative act and in a notification by announcement; `digitsShown`: random digits of the document.
    [LO:2018:3 art. da-7] «se identificará al mismo mediante su nombre y apellidos, añadiendo cuatro cifras numéricas aleatorias del documento nacional de
    identidad» «Cuando se trate de la notificación por medio de anuncios» «se identificará al afectado exclusivamente mediante el número completo de su
    documento nacional de identidad» «Cuando el afectado careciera de cualquiera de los documentos mencionados en los dos párrafos anteriores, se identificará
    al afectado únicamente mediante su nombre y apellidos.» «En ningún caso debe publicarse el nombre y apellidos de manera conjunta con el número
    completo del documento nacional de identidad, número de identidad de extranjero, pasaporte o documento equivalente.» -/
inductive Notice where
  | publishedAct
  | notificationByAnnouncement
  deriving DecidableEq, Repr

def publicationAllowed (k : Notice) (hasDocument nameShown : Bool) (digitsShown : Nat) (fullNumber : Bool) : Bool :=
  if !hasDocument then nameShown && !fullNumber && digitsShown == 0
  else match k with
    | .publishedAct => nameShown && !fullNumber && digitsShown == 4
    | .notificationByAnnouncement => fullNumber && !nameShown

theorem never_name_and_full_number (k : Notice) (h : Bool) (n : Nat) : publicationAllowed k h true n true = false := by
  cases k <;> cases h <;> simp [publicationAllowed]

/-! ## Right to be forgotten in social networks -/

/-- Who gave the data to the network. -/
inductive GivenBy where
  | thePerson
  | thirdPrivately
  | thirdOtherwise
  deriving DecidableEq, Repr

/-- Whether the service must delete. [LO:2018:3 art. 94] «Toda persona tiene derecho a que sean suprimidos, a su simple solicitud, los datos personales que hubiese
    facilitado para su publicación por servicios de redes sociales y servicios de la sociedad de la información equivalentes.» «Se exceptúan de lo dispuesto en
    este apartado los datos que hubiesen sido facilitados por personas físicas en el ejercicio de actividades personales o domésticas.» «durante su minoría de
    edad, el prestador deberá proceder sin dilación a su supresión por su simple solicitud, sin necesidad de que concurran las circunstancias mencionadas en el
    apartado 2» `inadequate`: inadequate, inexact, no longer relevant or excessive, or the situation of the person prevails. -/
def networkMustDelete (g : GivenBy) (duringMinority : Bool) (inadequate : Finding) : Option Bool :=
  match g with
  | .thePerson => some true
  | _ => if duringMinority then some true
    else if g = .thirdPrivately then some false
    else inadequate.decide true false

/-- For data of one's minority the reason does not matter, nor who gave them. -/
theorem minority_needs_no_reason (g : GivenBy) (f : Finding) : networkMustDelete g true f = some true := by cases g <;> rfl

/-- Search engines. [LO:2018:3 art. 93] «Este derecho subsistirá aun cuando fuera lícita la conservación de la información publicada en el sitio web al que se
    dirigiera el enlace» «no impedirá el acceso a la información publicada en el sitio web a través de la utilización de otros criterios de búsqueda distintos del
    nombre de quien ejerciera el derecho» -/
def linkMustGo (searchByName : Bool) (inadequate : Finding) : Option Bool := if searchByName then inadequate.decide true false else some false

/-- Portability of content. [LO:2018:3 art. 95] «así como a que los prestadores los transmitan directamente a otro prestador designado por el usuario, siempre que
    sea técnicamente posible» -/
def mustTransmitDirectly (contentGivenByUser technicallyPossible : Bool) : Bool := contentGivenByUser && technicallyPossible

/-! ## Aggressive offers of adaptation -/

/-- Practices of consultants that are aggressive under the law of unfair competition.
    [LO:2018:3 art. da-16] «Actuar con intención de suplantar la identidad de la Agencia Española de Protección de Datos» «Generar la apariencia de que se está
    actuando en nombre, por cuenta o en colaboración con la Agencia Española de Protección de Datos» «Realizar prácticas comerciales en las que se coarte el
    poder de decisión de los destinatarios mediante la referencia a la posible imposición de sanciones» «Ofrecer cualquier tipo de documento por el que se
    pretenda crear una apariencia de cumplimiento» «de forma complementaria a la realización de acciones formativas sin haber llevado a cabo las actuaciones
    necesarias para verificar que dicho cumplimiento se produce efectivamente» «Asumir, sin designación expresa del responsable o el encargado del
    tratamiento, la función de delegado de protección de datos y comunicarse en tal condición con la Agencia Española de Protección de Datos» -/
inductive OfferPractice where
  | impersonatesAuthority
  | seemsToActForAuthority
  | pressureByThreatOfFines
  | certificateWithTrainingWithoutCheck
  | actsAsDelegateWithoutDesignation
  | anyOther
  deriving DecidableEq, Repr

def OfferPractice.aggressive (o : OfferPractice) : Bool := o != .anyOther

end SpanishLaw.Public.DataProtection
