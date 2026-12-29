import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Patients: information, consent, records, advance instructions; organs and research

*Ley de autonomía del paciente* (Ley 41/2002), Ley 30/1979 and Real Decreto 1723/2012 on transplants, Ley 14/2007 on biomedical research. Abortion, euthanasia and tobacco have modules of their own.

COVERS L:2002:41 2, 4-5, 7-11, 17-18, 21
COVERS L:1979:30 2, 4-5
COVERS RD:2012:1723 7-9
COVERS L:2007:14 4, 7, 14, 18, 20, 58
LEFT OUT L:2002:41 4: information withheld by law
LEFT OUT L:2002:41 9: compulsory admission for public health; clinical trials
LEFT OUT L:2002:41 17: which data the courts can ask for
LEFT OUT L:2002:41 11: registers of advance instructions
LEFT OUT L:2002:41 17: data on birth and filiation
LEFT OUT RD:2012:1723 8, 9: hearing before the judge, medical protocols, certificate of death
LEFT OUT L:2007:14 4: genetic findings, sick relatives
LEFT OUT L:2007:14 14: proportion of risks and benefits
LEFT OUT L:2007:14 18: other rules on insurance

LEFT OUT L:2007:14 20: a person whom the judgment on his incapacity lets consent himself
LEFT OUT L:2007:14 58: use of old samples without consent, samples of minors
-/

namespace SpanishLaw.Public.Health

open SpanishLaw.Core

/-! ## Consent -/

/-- The patient, as the doctor in charge finds him. -/
structure Patient where
  age : Nat
  emancipated : Bool
  /-- Able to decide and to take in his situation, in the judgement of the doctor. -/
  ableToDecide : Finding
  /-- A judgment has changed his capacity and says so for this. -/
  capacityChangedByJudgment : Bool
  deriving Repr

/-- The act. -/
structure Treatment where
  /-- Surgery, invasive procedure, or notable and foreseeable risk. -/
  surgeryInvasiveOrRisky : Bool
  /-- Grave risk for the life or health of a minor, in the judgement of the doctor. -/
  graveRiskForMinor : Bool
  deriving DecidableEq, Repr

inductive Consenter where
  | patient
  /-- Legal representative; the minor is heard. -/
  | representative
  /-- Legal representative, or, for an adult without one, the family and those close to him. -/
  | representativeOrFamily
  | unassessed
  deriving DecidableEq, Repr

/-- Who consents, in the wording since 18 August 2015; `consentByRepresentative2003` has the former rule on grave risk. Reading adopted: those over sixteen are all from the sixteenth birthday on. Not for trials and assisted reproduction: `needsFullAge`. Abortion: `Reproduction.needsRepresentative`.
    [L:2002:41 art. 9] «Cuando el paciente no sea capaz de tomar decisiones, a criterio del médico responsable de la asistencia, o su estado físico o psíquico no le permita hacerse cargo de su situación. Si el paciente carece de representante legal, el consentimiento lo prestarán las personas vinculadas a él por razones
    familiares o de hecho.» «Cuando el paciente tenga la capacidad modificada judicialmente y así conste en la sentencia.» «Cuando el paciente menor de edad no sea capaz intelectual ni emocionalmente de comprender el alcance de la intervención. En este caso, el consentimiento lo dará el representante legal del menor, después de
    haber escuchado su opinión» «Cuando se trate de menores emancipados o mayores de 16 años que no se encuentren en los supuestos b) y c) del apartado anterior, no cabe prestar el consentimiento por representación. No obstante lo dispuesto en el párrafo anterior, cuando se trate de una actuación de grave riesgo para la vida o
    salud del menor, según el criterio del facultativo, el consentimiento lo prestará el representante legal del menor» -/
def whoConsents (p : Patient) (t : Treatment) : Consenter :=
  if p.age < 18 && t.graveRiskForMinor && (decide (16 ≤ p.age) || p.emancipated) then .representative
  else if p.capacityChangedByJudgment then .representative
  else match p.ableToDecide with
    | .established => .patient
    | .denied => if p.age < 18 then .representative else .representativeOrFamily
    | .unassessed => .unassessed

/-- What needs the age of majority whatever the maturity.
    [L:2002:41 art. 9] «La práctica de ensayos clínicos y la práctica de técnicas de reproducción humana asistida se rigen por lo establecido con carácter general sobre la mayoría de edad y por las disposiciones especiales de aplicación.»
    Until 4 July 2010 the same held for abortion: [L:2002:41@2009-01-01 art. 9] «La interrupción voluntaria del embarazo, la práctica de ensayos clínicos» -/
def needsFullAge (clinicalTrial assistedReproduction : Bool) : Bool := clinicalTrial || assistedReproduction

/-- Grave risk for a minor of sixteen or emancipated: since 18 August 2015 the representative consents; before, the parents were only told.
    [L:2002:41@2009-01-01 art. 9] «en caso de actuación de grave riesgo, según el criterio del facultativo, los padres serán informados y su opinión será tenida en cuenta para la toma de la decisión correspondiente» -/
def graveRiskConsenter (day : Date) : Consenter := if day < ⟨2015, 8, 18⟩ then .patient else .representative

theorem grave_risk_since_2015 : graveRiskConsenter ⟨2015, 8, 17⟩ = .patient ∧ graveRiskConsenter ⟨2015, 8, 18⟩ = .representative := by decide

/-- What becomes of a decision of the representative or the family.
    [L:2002:41 art. 9] «la decisión deberá adoptarse atendiendo siempre al mayor beneficio para la vida o salud del paciente. Aquellas decisiones que sean contrarias a dichos intereses deberán ponerse en conocimiento de la autoridad judicial» «salvo que, por razones de urgencia, no fuera posible recabar la autorización judicial, en cuyo caso los profesionales sanitarios
    adoptarán las medidas necesarias en salvaguarda de la vida o salud del paciente» -/
inductive AfterProxyDecision where
  | followed | toTheJudge | doctorsActAtOnce
  deriving DecidableEq, Repr

def proxyDecision (againstLifeOrHealth noTimeForJudge : Bool) : AfterProxyDecision :=
  if !againstLifeOrHealth then .followed else if noTimeForJudge then .doctorsActAtOnce else .toTheJudge

/-- Parents who refuse a transfusion that saves their child do not decide. -/
theorem refusal_against_the_child (u : Bool) : proxyDecision true u ≠ .followed := by cases u <;> decide

/-- FINDING: a fifteen-year-old who understands consents alone even to a dangerous operation, a sixteen-year-old does not. The rule on grave risk stands in the paragraph on emancipated minors and those over sixteen, and is an exception to that paragraph; for younger ones only the test of maturity is written. -/
theorem grave_risk_binds_the_older_minor :
    whoConsents ⟨15, false, .established, false⟩ ⟨true, true⟩ = .patient ∧ whoConsents ⟨16, false, .established, false⟩ ⟨true, true⟩ = .representative := by decide

/-- An adult who is able decides, whatever the risk and whatever the family thinks. -/
theorem able_adult_decides (p : Patient) (t : Treatment) (a : 18 ≤ p.age) (b : p.ableToDecide = .established) (c : p.capacityChangedByJudgment = false) : whoConsents p t = .patient := by
  have : ¬ p.age < 18 := by omega
  simp [whoConsents, b, c, this]

/-- Form. [L:2002:41 art. 8] «El consentimiento será verbal por regla general. Sin embargo, se prestará por escrito en los casos siguientes: intervención quirúrgica, procedimientos diagnósticos y terapéuticos invasores y, en general, aplicación de procedimientos que suponen riesgos o inconvenientes de notoria y previsible repercusión negativa sobre la
    salud del paciente.» «El consentimiento escrito del paciente será necesario para cada una de las actuaciones especificadas en el punto anterior de este artículo, dejando a salvo la posibilidad de incorporar anejos» «El paciente puede revocar libremente por escrito su consentimiento en cualquier momento.»
    [L:2002:41 art. 2] «Su negativa al tratamiento constará por escrito.» -/
structure Consent where
  /-- Or he waived the information in writing, or it was withheld in a state of therapeutic need. -/
  informedBefore : Bool
  free : Bool
  written : Bool
  /-- Given for this act and not once for all. -/
  forThisAct : Bool
  revokedInWriting : Bool
  deriving DecidableEq, Repr

def Consent.valid (c : Consent) (t : Treatment) : Bool := c.informedBefore && c.free && !c.revokedInWriting && (!t.surgeryInvasiveOrRisky || (c.written && c.forThisAct))

/-- A blanket form signed at admission does not cover an operation. -/
theorem blanket_form_is_not_enough (c : Consent) (g : Bool) (h : c.forThisAct = false) : c.valid ⟨true, g⟩ = false := by simp [Consent.valid, h]

/-- What must be said before a written consent. [L:2002:41 art. 10] «Las consecuencias relevantes o de importancia que la intervención origina con seguridad.» «Los riesgos relacionados con las circunstancias personales o profesionales del paciente.» «Los riesgos probables en condiciones normales» «Las contraindicaciones.»
    [L:2002:41 art. 4] «La información, que como regla general se proporcionará verbalmente dejando constancia en la historia clínica» «toda persona tiene derecho a que se respete su voluntad de no ser informada» -/
structure Information where
  certainConsequences : Bool
  personalRisks : Bool
  probableRisks : Bool
  contraindications : Bool
  deriving DecidableEq, Repr

def Information.complete (i : Information) : Bool := i.certainConsequences && i.personalRisks && i.probableRisks && i.contraindications

/-- Treatment without consent. [L:2002:41 art. 9] «Cuando existe riesgo para la salud pública a causa de razones sanitarias establecidas por la Ley.» «Cuando existe riesgo inmediato grave para la integridad física o psíquica del enfermo y no es posible conseguir su autorización»
    A patient who can speak and refuses is not covered by the second case. [L:2002:41 art. 2] «Todo paciente o usuario tiene derecho a negarse al tratamiento, excepto en los casos determinados en la Ley.» -/
def withoutConsent (publicHealthByLaw immediateGraveRisk cannotObtainConsent : Bool) : Bool := publicHealthByLaw || (immediateGraveRisk && cannotObtainConsent)

/-- A waiver of information leaves the need for consent. [L:2002:41 art. 9] «se respetará su voluntad haciendo constar su renuncia documentalmente, sin perjuicio de la obtención de su consentimiento previo para la intervención»
    Relatives are told only as far as the patient allows. [L:2002:41 art. 5] «en la medida que el paciente lo permita de manera expresa o tácita» «Cuando el paciente, según el criterio del médico que le asiste, carezca de capacidad para entender la información a causa de su estado físico o psíquico, la información se pondrá en conocimiento de las personas
    vinculadas a él por razones familiares o de hecho.» «Se entenderá por necesidad terapéutica la facultad del médico para actuar profesionalmente sin informar antes al paciente» «comunicará su decisión a las personas vinculadas al paciente» [L:2002:41 art. 7] «que nadie pueda acceder a ellos sin previa autorización amparada por la Ley»
    `none` while the doctor has not judged whether the patient understands. -/
def relativesInformed (patientAllows therapeuticNeed : Bool) (understands : Finding) : Option Bool :=
  if patientAllows || therapeuticNeed then some true else understands.decide false true

/-- Discharge of one who refuses the treatment. [L:2002:41 art. 21] «se propondrá al paciente o usuario la firma del alta voluntaria. Si no la firmara, la dirección del centro sanitario, a propuesta del médico responsable, podrá disponer el alta forzosa» «no dará lugar al alta forzosa cuando existan tratamientos alternativos, aunque tengan carácter paliativo, siempre
    que los preste el centro sanitario y el paciente acepte recibirlos» «si persiste en su negativa, lo pondrá en conocimiento del juez para que confirme o revoque la decisión» -/
def forcedDischargePossible (refusesTreatment signsVoluntary alternativeOfferedAndAccepted : Bool) : Bool := refusesTreatment && !signsVoluntary && !alternativeOfferedAndAccepted

/-! ## Advance instructions -/

/-- Validity of *instrucciones previas*. [L:2002:41 art. 11] «una persona mayor de edad, capaz y libre, manifiesta anticipadamente su voluntad» «deberán constar siempre por escrito» «podrán revocarse libremente en cualquier momento dejando constancia por escrito» -/
structure Instructions where
  adult : Bool
  capableAndFree : Bool
  written : Bool
  revokedInWriting : Bool
  /-- Contrary to the legal order or to medical practice. -/
  contraryToLawOrPractice : Bool
  /-- The case that has come is the one foreseen. -/
  fitsTheCase : Bool
  deriving DecidableEq, Repr

/-- [L:2002:41 art. 11] «No serán aplicadas las instrucciones previas contrarias al ordenamiento jurídico» «ni las que no se correspondan con el supuesto de hecho que el interesado haya previsto en el momento de manifestarlas» -/
def Instructions.applied (i : Instructions) : Bool := i.adult && i.capableAndFree && i.written && !i.revokedInWriting && !i.contraryToLawOrPractice && i.fitsTheCase

/-- A person of seventeen may refuse a treatment today, but cannot write down the same refusal for the time when he will no longer be able to speak. -/
theorem minor_cannot_look_ahead (i : Instructions) (h : i.adult = false) :
    whoConsents ⟨17, false, .established, false⟩ ⟨true, false⟩ = .patient ∧ i.applied = false := by
  constructor
  · decide
  · simp [Instructions.applied, h]

/-! ## Records -/

/-- Last day on which the record of one episode of care must still be kept. [L:2002:41 art. 17] «durante el tiempo adecuado a cada caso y, como mínimo, cinco años contados desde la fecha del alta de cada proceso asistencial» Communities may ask for more; what is adequate to the case may be longer. -/
def recordKeptUntil (discharge : Date) (adequateYears : Nat) : Date := civilExpiry discharge (.years (max 5 adequateYears))

theorem five_years_at_least : recordKeptUntil ⟨2021, 6, 15⟩ 0 = ⟨2026, 6, 15⟩ ∧ recordKeptUntil ⟨2021, 6, 15⟩ 10 = ⟨2031, 6, 15⟩ := by decide

inductive Seeker where
  | patient
  | authorisedRepresentative
  /-- Family or close person of a dead patient. -/
  | closeToDeceased (deceasedForbade : Bool)
  /-- Third person whose own health is at risk: only the data that matter for it. -/
  | thirdAtRisk
  /-- Without the consent of the patient. -/
  | employerOrInsurer
  deriving DecidableEq, Repr

/-- Access and copy. [L:2002:41 art. 18] «El paciente tiene el derecho de acceso, con las reservas señaladas en el apartado 3 de este artículo, a la documentación de la historia clínica y a obtener copia de los datos que figuran en ella.» «puede ejercerse también por representación debidamente acreditada» «sólo facilitarán el acceso a la historia clínica de los pacientes
    fallecidos a las personas vinculadas a él, por razones familiares o de hecho, salvo que el fallecido lo hubiese prohibido expresamente y así se acredite» -/
def mayRead : Seeker → Bool
  | .patient | .authorisedRepresentative | .thirdAtRisk => true
  | .closeToDeceased f => !f
  | .employerOrInsurer => false

/-- What may be held back. [L:2002:41 art. 18] «ni en perjuicio del derecho de los profesionales participantes en su elaboración, los cuales pueden oponer al derecho de acceso la reserva de sus anotaciones subjetivas» «No se facilitará información que afecte a la intimidad del fallecido ni a las anotaciones subjetivas de los profesionales, ni que perjudique a terceros.» -/
inductive Entry where
  | resultsAndReports | subjectiveNotes | confidentialDataOfThirdPersons
  /-- Towards the family of a dead patient. -/
  | intimateMatterOfDeceased
  deriving DecidableEq, Repr

def Entry.mayBeWithheld : Entry → Bool
  | .resultsAndReports => false
  | _ => true

/-! ## Organs -/

/-- [L:1979:30 art. 2] «No se podrá percibir compensación alguna por la donación de órganos.» «ni se exigirá al receptor precio alguno por el órgano trasplantado»
    [RD:2012:1723 art. 7] «No se podrá percibir gratificación alguna por la donación de órganos humanos por el donante, ni por cualquier otra persona física o jurídica.» «El principio de gratuidad no impedirá a los donantes vivos el resarcimiento de los gastos y la pérdida de ingresos directamente relacionados con la donación.» «a través de los
    mecanismos que se puedan prever a tal efecto por las administraciones competentes» «Se prohíbe hacer cualquier publicidad sobre la necesidad de un órgano o sobre su disponibilidad, ofreciendo o buscando algún tipo de gratificación o remuneración.» -/
inductive OrganPayment where
  | priceToDonor | priceFromRecipient | broker | expensesAndLostIncomeByAdministration | expensesPaidPrivatelyByRecipient
  deriving DecidableEq, Repr

def OrganPayment.allowed : OrganPayment → Bool
  | .expensesAndLostIncomeByAdministration => true
  | _ => false

/-- Living donors. [L:1979:30 art. 4] «Que el donante sea mayor de edad.» «Que el donante goce de plenas facultades mentales y haya sido previamente informado» «por escrito, ante la autoridad pública que reglamentariamente se determine» «Que el destino del órgano extraído sea su transplante a una persona determinada»
    [RD:2012:1723 art. 8] «Tampoco podrá realizarse la obtención de órganos de menores de edad, aun con el consentimiento de los padres o tutores.» «compatible con la vida» «será preceptivo disponer de un informe del Comité de Ética» «El donante deberá otorgar su consentimiento expreso ante el Juez»
    «No se obtendrán ni se utilizarán órganos de donantes vivos si no se esperan suficientes posibilidades de éxito del trasplante, si existen sospechas de que se altera el libre consentimiento del donante» «deberá ser acreditado por un médico cualificado distinto de aquéllos que vayan a efectuar la extracción y el trasplante»
    «Entre la firma del documento de cesión del órgano y la extracción del mismo deberán transcurrir al menos veinticuatro horas, pudiendo el donante revocar su consentimiento en cualquier momento antes de la intervención sin sujeción a formalidad alguna.» -/
structure LivingDonation where
  age : Nat
  fullFaculties : Bool
  informed : Bool
  consentBeforeJudge : Bool
  compatibleWithLife : Bool
  forCertainPerson : Bool
  ethicsReport : Bool
  noPressure : Finding
  /-- Health of body and mind certified by a doctor who takes no part in the operations. -/
  healthCertifiedByOtherDoctor : Bool
  successExpected : Bool
  /-- Whole hours between the signature of the document of cession and the operation. -/
  hoursSinceSignature : Nat
  revoked : Bool
  deriving Repr

def LivingDonation.lawful (d : LivingDonation) : Bool :=
  decide (18 ≤ d.age) && d.fullFaculties && d.informed && d.consentBeforeJudge && d.compatibleWithLife && d.forCertainPerson && d.ethicsReport && d.noPressure.isEstablished &&
    d.healthCertifiedByOtherDoctor && d.successExpected && decide (24 ≤ d.hoursSinceSignature) && !d.revoked

theorem parents_cannot_give_a_childs_kidney (d : LivingDonation) (h : d.age < 18) : d.lawful = false := by
  have : ¬ 18 ≤ d.age := by omega
  simp [LivingDonation.lawful, this]

/-- Dead donors: what counts is the opposition of the dead person; for minors and persons without capacity that of their representatives.
    [L:1979:30 art. 5] «en el caso de que éstos no hubieran dejado constancia expresa de su oposición»
    [RD:2012:1723 art. 9] «En el caso de que se trate de menores de edad o personas incapacitadas, la oposición podrá hacerse constar por quienes hubieran ostentado en vida de aquéllos su representación legal» «En los casos de muerte accidental, así como cuando medie una investigación judicial, antes de efectuarse la obtención de órganos deberá recabarse la autorización del juez» -/
def removalFromDeadAllowed (deadOpposed minorOrIncapable representativesOpposed accidentOrInvestigation judgeAuthorises : Bool) : Bool :=
  !deadOpposed && !(minorOrIncapable && representativesOpposed) && (!accidentOrInvestigation || judgeAuthorises)

/-- The family of an adult has no veto by the text. -/
theorem family_has_no_veto (r : Bool) : removalFromDeadAllowed false false r false false = true := by cases r <;> decide

/-! ## Research -/

/-- Taking part in research, for an adult who is able: consent in writing before, open to revocation without harm to the care; without direct benefit for him only at the least risk, in the judgement of the ethics committee.
    [L:2007:14 art. 4] «será preciso que hayan prestado previamente su consentimiento expreso y escrito una vez recibida la información adecuada» «podrán revocar su consentimiento en cualquier momento» «no supondrá perjuicio alguno en la asistencia sanitaria del sujeto»
    [L:2007:14 art. 18] «exigirá el aseguramiento previo de los daños y perjuicios»
    [L:2007:14 art. 14] «sólo podrá llevarse a cabo en ausencia de una alternativa de eficacia comparable» «sólo podrá ser iniciada en el caso de que represente un riesgo y una carga mínimos para dicho sujeto, a juicio del Comité de Ética de la Investigación» -/
structure Research where
  informedInWriting : Bool
  writtenConsent : Bool
  revoked : Bool
  invasive : Bool
  insuredBefore : Bool
  noComparableAlternative : Bool
  directBenefitPossible : Bool
  leastRiskByCommittee : Bool
  deriving DecidableEq, Repr

def Research.mayGoOn (r : Research) : Bool := r.informedInWriting && r.writtenConsent && !r.revoked && (!r.invasive || r.insuredBefore) && r.noComparableAlternative &&
    (r.directBenefitPossible || r.leastRiskByCommittee)

/-- Minors and persons without capacity. [L:2007:14 art. 20] «Que los resultados de la investigación puedan producir beneficios reales o directos para su salud.» «Que no se pueda realizar una investigación de eficacia comparable en individuos capaces de otorgar su consentimiento.» «Que los representantes legales de la persona que vaya a participar en la investigación hayan prestado
    su consentimiento por escrito» «haya sido informada por escrito de sus derechos» «a menos que esa persona no esté en situación de recibir la información»
    Without benefit for himself, by way of exception, if it is authorised for this: «a un resultado beneficioso para otras personas de la misma edad o con la misma enfermedad o condición» «un riesgo y una carga mínimos para el individuo participante» «Que la autorización de la investigación se ponga en conocimiento del Ministerio Fiscal.» -/
def researchOnMinor (directBenefit notPossibleWithCapable informedOrUnable representativesConsentInWriting benefitForSameGroup leastRisk prosecutorTold : Bool) : Bool :=
  notPossibleWithCapable && informedOrUnable && representativesConsentInWriting && (directBenefit || (benefitForSameGroup && leastRisk && prosecutorTold))

/-- Who must prove that a damage to health comes from the research. [L:2007:14 art. 18] «Se presume, salvo prueba en contrario, que los daños que afecten a la salud de la persona sujeta a la investigación, durante su realización y en el año siguiente a su terminación, se han producido como consecuencia de la investigación.» «una vez concluido el año, el sujeto de aquélla estará obligado a probar
    el daño y el nexo» «responderán solidariamente de aquéllos, aunque no medie culpa» -/
def causePresumed (endOfResearch damage : Date) : Bool := decide (damage ≤ civilExpiry endOfResearch (.years 1))

theorem presumption_ends : causePresumed ⟨2026, 5, 4⟩ ⟨2027, 5, 4⟩ = true ∧ causePresumed ⟨2026, 5, 4⟩ ⟨2027, 5, 5⟩ = false := by decide

/-- Samples are given free; only trouble and expenses may be made good; the donor gives up any share in the results.
    [L:2007:14 art. 7] «La donación y la utilización de muestras biológicas humanas será gratuita» «la renuncia por parte de los donantes a cualquier derecho de naturaleza económica o de otro tipo sobre los resultados»
    [L:2007:14 art. 58] «podrá fijarse una compensación económica por las molestias físicas, los gastos y otros inconvenientes que puedan derivarse de la toma de la muestra» «Dicho consentimiento será revocable.» -/
inductive SamplePayment where
  | price | shareOfProfits | compensationForTroubleAndExpenses
  deriving DecidableEq, Repr

def SamplePayment.allowed : SamplePayment → Bool
  | .compensationForTroubleAndExpenses => true
  | _ => false

end SpanishLaw.Public.Health
