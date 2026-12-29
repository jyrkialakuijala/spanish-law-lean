import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# European arrest warrant

*Orden europea de detención y entrega*, Ley 23/2014: when a Spanish judge may issue one, and when and how Spain surrenders a person to another member state of the Union. The grounds of refusal have had new wordings since 3 April 2025.

COVERS L:2014:23 20, 32-60
LEFT OUT L:2014:23 20: fines, protection orders
LEFT OUT L:2014:23 32: immunity, freedom of the press; freezing and seizure of property
LEFT OUT L:2014:23 33: other instruments, for which absence at the trial does not count
LEFT OUT L:2014:23 35, 36, 38, 40, 41, 42, 44, 46, 59: form, sending, information, objects, promise to send a person back; the judge who decides in Spain is the central examining judge
LEFT OUT L:2014:23 39: hearing of the prosecutor within two days
LEFT OUT L:2014:23 43, 52: surrender for a time and questioning before the decision
LEFT OUT L:2014:23 45, 53: prison or bail
LEFT OUT L:2014:23 49: copy of the judgment, review of the detention after a new trial is asked for
LEFT OUT L:2014:23 50: lawyer in the other state and waiver of him
LEFT OUT L:2014:23 51: bail and absence at the hearing
LEFT OUT L:2014:23 54: what is told to the other judge
LEFT OUT L:2014:23 57: which of two warrants, or a warrant and an extradition, comes first
LEFT OUT L:2014:23 58: surrender while a case or a sentence runs in Spain
LEFT OUT LO:2025:1 dt-9: other proceedings
LEFT OUT LO:1985:6 184: days that count outside criminal investigation
LEFT OUT L:2014:23 60: how Spain decides on a later request, surrender on to a third state
-/

namespace SpanishLaw.Criminal.EuropeanArrestWarrant

open SpanishLaw.Core

/-- What the person is wanted for.
    [L:2014:23 art. 34] «para el ejercicio de acciones penales o para la ejecución de una pena o una medida de seguridad privativas de libertad o medida de internamiento en centro de menores» -/
inductive Purpose where
  /-- Trial; the longest sentence the law allows for the offence, in months. -/
  | trial (longestSentence : Nat)
  /-- To serve a sentence; its length in months, and the longest the law allows for the offence. -/
  | sentence (imposed longestSentence : Nat)
  deriving DecidableEq, Repr

def Purpose.longest : Purpose → Nat
  | .trial m => m | .sentence _ m => m

/-! ## Warrants issued by a Spanish judge -/

/-- [L:2014:23 art. 37] «cuya duración máxima sea, al menos, de doce meses» «no inferior a cuatro meses de privación de libertad» -/
def Purpose.seriousEnough : Purpose → Bool
  | .trial m => decide (12 ≤ m)
  | .sentence i _ => decide (4 ≤ i)

/-- Further conditions.
    [L:2014:23 art. 39] «concurran además los previstos en la Ley de Enjuiciamiento Criminal para acordar el ingreso en prisión preventiva del reclamado» «Sólo si el Ministerio Fiscal o, en su caso, la acusación particular interesara la emisión de la orden europea de detención y entrega para el ejercicio de acciones penales,
    podrá acordarlo el Juez, por auto motivado.» «no sea posible la sustitución ni la suspensión de la pena privativa de libertad a que haya sido condenado» -/
structure Issue where
  purpose : Purpose
  groundsForPretrialPrison : Bool
  askedByProsecutorOrPrivateAccuser : Bool
  sentenceCanBeSuspendedOrReplaced : Bool
  deriving DecidableEq, Repr
def Issue.mayIssue (i : Issue) : Bool := i.purpose.seriousEnough && match i.purpose with
  | .trial _ => i.groundsForPretrialPrison && i.askedByProsecutorOrPrivateAccuser
  | .sentence _ _ => !i.sentenceCanBeSuspendedOrReplaced

/-- The judge cannot call for trial of his own motion, however grave the offence. -/
theorem judge_not_alone (m : Nat) (g s : Bool) : (Issue.mk (.trial m) g false s).mayIssue = false := by simp [Issue.mayIssue]

/-! ## Double criminality -/

/-- The 32 kinds of offence for which the deed need not be an offence in Spain, in the order of the act.
    [L:2014:23 art. 20] «Pertenencia a una organización delictiva. Terrorismo. Trata de seres humanos. Explotación sexual de menores y pornografía infantil. Tráfico ilícito de drogas y sustancias psicotrópicas. Tráfico ilícito de armas, municiones y explosivos. Corrupción. Fraude, incluido el que afecte a los intereses financieros de
    las Comunidades Europeas. Blanqueo de los productos del delito. Falsificación de moneda. Delitos informáticos. Delitos contra el medio ambiente, incluido el tráfico ilícito de especies animales protegidas y de especies y variedades vegetales protegidas. Ayuda a la entrada y residencia en situación ilegal. Homicidio voluntario y agresión
    con lesiones graves. Tráfico ilícito de órganos y tejidos humanos. Secuestro, detención ilegal y toma de rehenes. Racismo y xenofobia. Robos organizados o a mano armada. Tráfico ilícito de bienes culturales, incluidas las antigüedades y las obras de arte. Estafa. Chantaje y extorsión de fondos. Violación de derechos de propiedad
    intelectual o industrial y falsificación de mercancías. Falsificación de documentos administrativos y tráfico de documentos falsos. Falsificación de medios de pago. Tráfico ilícito de sustancias hormonales y otros factores de crecimiento. Tráfico ilícito de materias nucleares o radiactivas. Tráfico de vehículos robados. Violación.
    Incendio provocado. Delitos incluidos en la jurisdicción de la Corte Penal Internacional. Secuestro de aeronaves y buques. Sabotaje.» -/
inductive ListedOffence where
  | criminalOrganization | terrorism | humanTrafficking | childExploitation | drugs | weapons | corruption | fraud | moneyLaundering | counterfeitMoney | computerCrime | environment | illegalEntry | homicideOrSeriousInjury
  | organTrade | kidnapping | racism | organizedOrArmedRobbery | culturalGoods | swindling | extortion | piracyOfProducts | forgedDocuments | forgedMeansOfPayment | hormones | nuclearMaterial | stolenVehicles | rape | arson
  | internationalCriminalCourt | hijacking | sabotage
  deriving DecidableEq, Repr

/-- A warrant that came to Spain. -/
structure Warrant where
  purpose : Purpose
  /-- As the issuing state classes it. -/
  offence : Option ListedOffence
  /-- The deed is an offence under Spanish law, whatever its name or elements. -/
  offenceInSpain : Bool
  /-- Taxes, customs or exchange control, and the only obstacle is that Spain has no such tax or rule. -/
  onlyTaxLawsDiffer : Bool
  deriving DecidableEq, Repr

inductive Surrender where
  /-- Must be granted, as far as this test goes. -/
  | due
  /-- The judge may demand that the deed be an offence in Spain, and it is not. -/
  | mayRefuse
  /-- Too light: no warrant can be based on it. -/
  | tooLight
  deriving DecidableEq, Repr

/-- [L:2014:23 art. 47] «cuya duración máxima sea, al menos, de tres años, se acordará la entrega de la persona reclamada sin control de la doble tipificación de los hechos» «En los restantes supuestos no contemplados en el apartado anterior, siempre que estén castigados en el Estado de emisión con una pena o medida de seguridad privativa de
    libertad o con una medida de internamiento en régimen cerrado de un menor cuya duración máxima sea, al menos, de doce meses o, cuando la reclamación tuviere por objeto el cumplimiento de condena a una pena o medida de seguridad no inferior a cuatro meses de privación de libertad, la entrega podrá supeditarse al requisito de que los hechos» «sean
    constitutivos de un delito conforme a la legislación española, con independencia de los elementos constitutivos o la calificación del mismo»
    [L:2014:23 art. 20] «no podrá denegarse la ejecución de la resolución si el fundamento fuere que la legislación española no establece el mismo tributo o no contiene la misma regulación en materia tributaria, aduanera y de control de cambios que la legislación del Estado de emisión»
    Reading adopted: twelve months is the measure for a trial, four months imposed that for a sentence, as in article 37; a sentence of two months is too light even for an offence that could have brought two years. -/
def Warrant.test (w : Warrant) : Surrender :=
  if w.offence.isSome && decide (36 ≤ w.purpose.longest) then .due
  else if w.purpose.seriousEnough then
    if w.offenceInSpain || w.onlyTaxLawsDiffer then .due else .mayRefuse
  else .tooLight

/-- For what is an offence in both states the list has no weight. -/
theorem list_matters_only_without_double_criminality (w : Warrant) (h : w.offenceInSpain = true) : w.test ≠ .mayRefuse := by
  unfold Warrant.test
  split
  · simp
  · split <;> simp [h]

/-- To be on the list is not enough: swindling with at most two years of prison in the issuing state stays under the test. -/
theorem list_needs_three_years :
    (Warrant.mk (.trial 24) (some .swindling) false false).test = .mayRefuse ∧ (Warrant.mk (.trial 36) (some .swindling) false false).test = .due ∧ (Warrant.mk (.trial 36) none false false).test = .mayRefuse ∧
    (Warrant.mk (.trial 11) none true false).test = .tooLight ∧ (Warrant.mk (.sentence 4 10) none true false).test = .due ∧
    (Warrant.mk (.sentence 2 24) none true false).test = .tooLight := by decide

/-! ## Grounds of refusal -/

/-- Where an earlier final judgment on the same deed was given. -/
inductive Court where
  | spain | otherMemberState
  /-- A state outside the Union. -/
  | thirdState
  deriving DecidableEq, Repr

/-- How it ended. -/
inductive Earlier where
  | acquitted
  | convicted (servedOrBeingServedOrNoLongerEnforceable : Bool)
  deriving DecidableEq, Repr
def Earlier.bars : Earlier → Bool
  | .acquitted => true | .convicted s => s

inductive Ground where
  /-- Final judgment on the same deed against the same person. -/
  | judgedBefore (c : Court) (e : Earlier)
  | pardonedInSpainForPunishableDeed
  /-- Too young to answer for crime under Spanish law; age at the deed. -/
  | age (years : Nat)
  | formMissingOrWrongAndNotMended
  | caseRunsInSpain
  /-- Warrant to serve a sentence against a Spaniard, or one who lives in Spain, who does not agree to serve it there. -/
  | spaniardOrResidentServesHere (agrees : Bool)
  | deedOutsideIssuingStateNotPunishableAbroad
  | deedWhollyOrMainlyInSpain
  | barredByTimeInSpainWithSpanishJurisdiction
  | spainDroppedTheCase
  /-- Another final decision of a member state on the same deed that stands in the way of prosecution. -/
  | otherFinalDecisionInMemberState
  | absentAtTrial
  deriving DecidableEq, Repr

inductive Effect where
  | mustRefuse | mayRefuse | noGround
  deriving DecidableEq, Repr

/-- Age from which a person answers for crime, by the act on minors. [LO:2000:5 art. 1] «mayores de catorce años y menores de dieciocho» -/
def responsibleFrom : Nat := 14

/-- Effect by article 48 and, for time, place and form, article 32.
    [L:2014:23 art. 48] «a) Cuando la persona reclamada haya sido indultada en España de la pena impuesta por los mismos hechos en que se funda la orden europea de detención y entrega y éste fuera perseguible por la jurisdicción española. b) Cuando sobre la persona que fuere objeto de la orden europea de detención y entrega haya recaído en otro Estado
    miembro de la Unión Europea una resolución definitiva por los mismos hechos siempre que, en caso de condena, la sanción haya sido ejecutada o esté en esos momentos en curso de ejecución o ya no pueda ejecutarse en virtud del Derecho del Estado miembro de condena. c) Cuando la persona que sea objeto de la orden europea de detención y entrega aún no
    pueda ser, por razón de su edad, considerada responsable penalmente de los hechos en que se base dicha orden, con arreglo al Derecho español.» «podrá denegar la ejecución de la orden europea de detención y entrega en los casos siguientes: a) Cuando la persona que fuere objeto de la orden europea de detención y entrega esté sometida a un procedimiento
    penal en España por el mismo hecho» «siendo la persona reclamada de nacionalidad española, con residencia o que habite en España, salvo que consienta en cumplir la misma en el Estado de emisión. En otro caso, deberá cumplir la pena en España.» «a hechos que se hayan cometido fuera del Estado emisor y el Derecho español no permita la persecución de dichas
    infracciones cuando se hayan cometido fuera de su territorio» «haya sido juzgada definitivamente por los mismos hechos en un tercer Estado no miembro de la Unión Europea, siempre que, en caso de condena, la sanción haya sido ejecutada o esté en esos momentos en curso de ejecución o ya no pueda ejecutarse en virtud del Derecho del Estado de condena» «no
    incoar acción penal por la infracción que sea objeto de la orden europea de detención y entrega, o bien concluirla» «otra resolución definitiva por los mismos hechos que obstaculice el posterior ejercicio de diligencias penales»
    [L:2014:23 art. 32] «Cuando el formulario o el certificado que ha de acompañar a la solicitud de adopción de las medidas esté incompleto o sea manifiestamente incorrecto o no responda a la medida, o cuando falte el certificado, sin perjuicio de lo dispuesto en el artículo 19.» «Cuando se refiera a hechos que el Derecho español considere cometidos en su
    totalidad o en una parte importante o fundamental en territorio español.» «Cuando la orden o resolución se refiera a hechos para cuyo enjuiciamiento sean competentes las autoridades españolas y, de haberse dictado la condena por un órgano jurisdiccional español, el delito o la sanción impuesta hubiese prescrito» -/
def Ground.effect : Ground → Effect
  | .judgedBefore .thirdState e => if e.bars then .mayRefuse else .noGround
  | .judgedBefore _ e => if e.bars then .mustRefuse else .noGround
  | .pardonedInSpainForPunishableDeed | .formMissingOrWrongAndNotMended => .mustRefuse
  | .age y => if y < responsibleFrom then .mustRefuse else .noGround
  | .spaniardOrResidentServesHere agrees => if agrees then .noGround else .mayRefuse
  | .absentAtTrial => .mayRefuse
  | _ => .mayRefuse

/-- Earlier judgment by the general article 32, which names any state but the issuing one.
    [L:2014:23 art. 32] «Cuando se haya dictado en España o en otro Estado distinto al de emisión una resolución firme, condenatoria o absolutoria, contra la misma persona y respecto de los mismos hechos, y su ejecución vulnerase el principio non bis in ídem» «siempre que, en caso de condena, la sanción haya sido ejecutada o esté en esos momentos en curso de
    ejecución o ya no pueda ejecutarse en virtud del Derecho del Estado de condena» -/
def judgedBeforeByArticle32 (_ : Court) (e : Earlier) : Effect := if e.bars then .mustRefuse else .noGround

/-- FINDING: for a judgment of a state outside the Union the act answers twice. Article 32 says that the judge shall refuse, for a final judgment of any other state; article 48 says that he may. Reading adopted in `Ground.effect`: the special article on this warrant. For Spain and the member states both articles agree. -/
theorem third_state_judgment_collision (c : Court) (e : Earlier) :
    (judgedBeforeByArticle32 c e ≠ (Ground.judgedBefore c e).effect) ↔ (c = .thirdState ∧ e.bars = true) := by
  cases c <;> cases e with
  | acquitted => decide
  | convicted s => cases s <;> decide

/-- A sentence that the person escaped is no shield. -/
theorem unserved_sentence_is_no_shield (c : Court) : (Ground.judgedBefore c (.convicted false)).effect = .noGround := by cases c <;> rfl

/-- The nationality of the person never obliges the judge to refuse. -/
theorem own_nationals_may_go (a : Bool) : (Ground.spaniardOrResidentServesHere a).effect ≠ .mustRefuse := by cases a <;> decide

/-- Whether the wording of April 2025 governs the case. What counts is the day on which the proceedings were opened, not that of the decision; a case opened before it keeps the old grounds, by which a discharge in Spain, a judgment of a third state and absence at the trial make refusal a duty.
    [LO:2025:1 art. dt-9] «Las previsiones recogidas por la presente ley serán aplicables exclusivamente a los procedimientos incoados con posterioridad a su entrada en vigor.»
    [L:2014:23@2025-04-02 art. 33] «La autoridad judicial española denegará también la ejecución de la orden o resolución»
    [L:2014:23@2025-04-02 art. 48] «b) Cuando se haya acordado el sobreseimiento libre en España por los mismos hechos.» -/
def newGrounds (opened : Date) : Bool := decide ((⟨2025, 4, 3⟩ : Date) ≤ opened)

/-- What makes a trial in absence harmless.
    [L:2014:23 art. 33] «con la suficiente antelación, el imputado fue citado en persona e informado de la fecha y el lugar previstos para el juicio del que se deriva esa resolución, o recibió dicha información oficial por otros medios que dejen constancia de su efectivo conocimiento y que, además, fue informado de que podría dictarse una resolución en caso de
    incomparecencia» «el imputado designó abogado para su defensa en el juicio y fue efectivamente defendido por éste en el juicio celebrado» «declaró expresamente que no impugnaba la resolución, o no solicitó la apertura de un nuevo juicio ni interpuso recurso dentro del plazo»
    [L:2014:23 art. 49] «que no se notificó personalmente al imputado la resolución pero se le notificará sin demora tras la entrega, momento en el que será informado de su derecho a un nuevo juicio o a interponer un recurso» -/
structure AbsentTrial where
  summonedAndWarned : Bool
  defendedByChosenLawyer : Bool
  acceptedOrLetTermPass : Bool
  willBeServedWithRightToNewTrial : Bool
  deriving DecidableEq, Repr

/-- Whether the judge may refuse for the absence. Reading adopted: the fourth case, which article 49 adds for this warrant, saves the warrant as each of the three of article 33 does. -/
def AbsentTrial.mayRefuse (a : AbsentTrial) : Bool := !(a.summonedAndWarned || a.defendedByChosenLawyer || a.acceptedOrLetTermPass || a.willBeServedWithRightToNewTrial)

/-! ## Conditions of the surrender -/

inductive Condition where
  /-- The other state can review a life sentence or grant clemency. -/
  | reviewOfLifeSentence
  /-- The person comes back to serve the sentence. -/
  | returnToSpain
  deriving DecidableEq, Repr

/-- Conditions that must (`true`) or may (`false`) be set.
    [L:2014:23 art. 55] «estará sujeta a la condición de que el Estado miembro de emisión tenga dispuesto en su ordenamiento una revisión de la pena impuesta o la aplicación de medidas de clemencia» «fuera de nacionalidad española o residente en España, su entrega se podrá supeditar, después de ser oída al respecto, a la condición de que sea devuelta a España» -/
def conditions (lifeSentence forTrial spaniardOrResident : Bool) : List (Condition × Bool) :=
  (if lifeSentence then [(.reviewOfLifeSentence, true)] else []) ++ (if forTrial && spaniardOrResident then [(.returnToSpain, false)] else [])

/-- With another case pending in Spain the surrender may wait for the trial or the end of the sentence. [L:2014:23 art. 56] «podrá suspender la entrega hasta la celebración de juicio o hasta el cumplimiento de la pena impuesta» -/
def mayPostpone (otherCaseInSpain : Bool) : Bool := otherCaseInSpain

/-! ## Terms -/

/-- Hours from arrest to the judge, and from the judge to the hearing. For persons under 18 the first is shorter.
    [L:2014:23 art. 50] «En el plazo máximo de setenta y dos horas tras su detención» «En el caso de menores de edad, a partir de los catorce años, el plazo se reducirá a veinticuatro horas»
    [L:2014:23 art. 51] «se celebrará en el plazo máximo de setenta y dos horas desde la puesta a disposición» -/
def hoursToJudge (minor : Bool) : Nat := if minor then 24 else 72
def hoursToHearing : Nat := 72

/-- Consent to be surrendered.
    [L:2014:23 art. 51] «comprobará si el consentimiento a la entrega por parte de la persona detenida ha sido prestado libremente y con pleno conocimiento de sus consecuencias, en especial de su carácter irrevocable» «Contra este auto no cabrá recurso alguno.» «Contra este auto podrá interponerse recurso de apelación directo ante la Sala de lo penal de la Audiencia
    Nacional» -/
structure Consent where
  givenBeforeJudge : Bool
  freeAndInformed : Bool
  waivesSpeciality : Bool
  deriving DecidableEq, Repr
def Consent.valid (c : Consent) : Bool := c.givenBeforeJudge && c.freeAndInformed
def Consent.appealOpen (c : Consent) : Bool := !c.valid

/-- Last day for the decision. With consent ten days from the hearing; without it a final decision within sixty days of the arrest; thirty more for good reasons. Reading adopted: calendar days, since every day counts in criminal investigation and the text says only days.
    [L:2014:23 art. 54] «en los diez días siguientes a la celebración de la audiencia» «el plazo máximo para adoptar una resolución firme será de sesenta días desde que se produjera la detención» «éstos podrán prorrogarse por otros treinta días»
    [LO:1985:6 art. 184] «todos los días del año y todas las horas serán hábiles para la instrucción de las causas criminales, sin necesidad de habilitación especial» -/
def decideBy (arrest hearing : Date) (consents extended : Bool) : Date :=
  (if consents then hearing.addDays 10 else arrest.addDays 60).addDays (if extended then 30 else 0)

/-- Without consent, in calendar days too: hearing within three days, order within ten days after it. [L:2014:23 art. 51] «que deberá celebrarse en un plazo máximo de tres días» «deberá dictarse en el plazo máximo de diez días tras la vista» -/
def contestedHearingBy (firstHearing : Date) : Date := firstHearing.addDays 3
def orderBy (contestedHearing : Date) : Date := contestedHearing.addDays 10

/-- The surrender itself. [L:2014:23 art. 58] «siempre dentro de los diez días siguientes a la decisión judicial de entrega» «dentro de un nuevo plazo de diez días desde la fecha inicialmente fijada» «se procederá a la puesta en libertad de la persona reclamada» «sin que ello sea fundamento para la denegación de la ejecución de una posterior orden europea de detención y
    entrega basada en los mismos hechos» -/
def surrenderBy (decision : Date) : Date := decision.addDays 10
def newSurrenderBy (dateFirstFixed : Date) : Date := dateFirstFixed.addDays 10

/-- After the last day the person goes free, unless held in a case of Spain, or unless grave humanitarian reasons put the surrender off. [L:2014:23 art. 58] «podrá suspender provisionalmente la entrega por motivos humanitarios graves, pero ésta deberá realizarse en cuanto dichos motivos dejen de existir» -/
def mustBeFreed (lastDay today : Date) (humanitarianDelay heldInSpanishCase : Bool) : Bool := decide (lastDay < today) && !humanitarianDelay && !heldInSpanishCase

theorem worked_case :
    decideBy ⟨2026, 3, 2⟩ ⟨2026, 3, 6⟩ true false = ⟨2026, 3, 16⟩ ∧ decideBy ⟨2026, 3, 2⟩ ⟨2026, 3, 6⟩ false false = ⟨2026, 5, 1⟩ ∧ decideBy ⟨2026, 3, 2⟩ ⟨2026, 3, 6⟩ false true = ⟨2026, 5, 31⟩ ∧
    surrenderBy ⟨2026, 5, 1⟩ = ⟨2026, 5, 11⟩ := by decide

/-- Days of detention for the warrant count towards the sentence. [L:2014:23 art. 58] «a fin de que sea deducido de la pena o medida de seguridad que se imponga»
    [L:2014:23 art. 45] «cualquier período de privación de libertad derivado de la ejecución de una orden europea de detención y entrega» -/
def daysStillToServe (sentence heldForWarrant : Nat) : Nat := sentence - heldForWarrant

/-! ## Speciality: trial for another, earlier offence after the surrender -/

/-- Why another offence committed before the surrender can be tried without the consent of the state that surrendered the person.
    [L:2014:23 art. 60] «la persona entregada a España no podrá ser procesada, condenada o privada de libertad por una infracción cometida antes de su entrega distinta de la que hubiere motivado ésta, salvo que el Estado de ejecución lo autorizase» «Cuando la persona hubiere renunciado expresamente ante la autoridad judicial de ejecución al principio de especialidad antes de la
    entrega.» «la persona no lo haya hecho en un plazo de cuarenta y cinco días desde su puesta en libertad definitiva, o haya vuelto a dicho territorio después de haber salido del mismo» «Cuando la infracción no sea sancionable con una pena o medida de seguridad privativas de libertad.»
    «Cuando la persona hubiere renunciado expresamente, después de la entrega, a acogerse al principio de especialidad en relación con determinadas infracciones anteriores a su entrega.» «Con este fin, la persona tendrá derecho a la asistencia de un abogado.» «Cuando el proceso penal no concluye con la aplicación de
    una medida restrictiva de la libertad individual de la persona.» «Cuando la persona esté sujeta a una pena o medida no privativa de libertad, incluidas las sanciones pecuniarias» -/
structure Later where
  sameOffence : Bool
  committedAfterSurrender : Bool
  /-- In this case, or by a general consent notified to the Council and not excluded in the surrender decision. -/
  stateAuthorizes : Bool
  /-- Before the surrender, before the judge of the state that gave him up. -/
  waived : Bool
  /-- After the surrender, before the Spanish judge, for this very offence, freely and with the right to a lawyer. -/
  waivedAfterwards : Bool
  /-- Days since the final release in which he could have left and did not. -/
  daysStayed : Nat
  cameBack : Bool
  noPrisonForIt : Bool
  /-- The case ends without a measure that restricts liberty, or with a fine or another penalty that is not prison. -/
  endsWithoutPrison : Bool
  deriving DecidableEq, Repr
def Later.triable (l : Later) : Bool :=
  l.sameOffence || l.committedAfterSurrender || l.stateAuthorizes || l.waived || l.waivedAfterwards || decide (45 < l.daysStayed) || l.cameBack || l.noPrisonForIt || l.endsWithoutPrison

/-- An earlier offence that could bring prison may be tried all the same when only a fine comes of it. -/
theorem fine_needs_no_consent : (Later.mk false false false false false 0 false false true).triable = true := by decide

/-- To consent to the surrender is not to waive speciality: the waiver is a second declaration. [L:2014:23 art. 51] «En la misma acta se hará constar la renuncia a acogerse al principio de especialidad, si se hubiere producido.» -/
theorem consent_is_not_waiver : (Consent.mk true true false).valid = true ∧ (Later.mk false false false (Consent.mk true true false).waivesSpeciality false 10 false false false).triable = false := by decide

end SpanishLaw.Criminal.EuropeanArrestWarrant
