import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.AbbreviatedProcedure

/-!
# Fast trials and trials for light offences, with all their terms

*Procedimiento para el enjuiciamiento rápido* and *juicio sobre delitos leves*. Which offences come to the fast trial (art. 795) and the size of the penalties for which the
court on duty can give judgment by acceptance (art. 801) are in `Criminal/Procedure` (`FastCase.fast`, `dutyCourtPlea`); here the steps.

COVERS LECRIM 795, 796, 797, 797-bis, 798-802, 803, 962-971, 973-977
LEFT OUT LECRIM 212: the older general terms for appeal, only its rule for light offences is used
LEFT OUT LECRIM 795: the conditions of the procedure are in `Procedure.FastCase`
LEFT OUT LECRIM 796: tests of alcohol and drugs, laboratories, valuations and the calendar agreed with the court on duty
LEFT OUT LECRIM 797: the list of measures of the court on duty, evidence taken beforehand, police officers as witnesses
LEFT OUT LECRIM 798: precautionary measures
LEFT OUT LECRIM 800: citations, evidence that the parties propose
LEFT OUT LECRIM 801: promise to pay or to be treated in place of the ordinary conditions for a suspended penalty
LEFT OUT LECRIM 803: enforcement
LEFT OUT LECRIM 962, 964, 966: contents of the citations, police report sent for the other light offences
LEFT OUT LECRIM 967: the light offences for which a lawyer is needed are in `Procedure.lawyerNeededForLight`
LEFT OUT LECRIM 969: order of the trial; the complaint of a private accuser needs no lawyer's signature
LEFT OUT LECRIM 972: recording of the trial
-/

namespace SpanishLaw.Criminal.FastTrials

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Police and court on duty -/

/-- Last day for the police to send the report when the suspect is not yet found but soon may be; later the fast way is closed.
    [LECRIM art. 796] «cuando la Policía Judicial tuviera conocimiento de la comisión de un hecho incardinable en alguna de las circunstancias previstas en el apartado 1 del artículo 795, respecto del cual, no habiendo sido detenido ni localizado el presunto responsable, fuera no obstante previsible su rápida identificación y localización, continuará las investigaciones iniciadas, que se harán constar en un único atestado, el cual se remitirá al juzgado de guardia tan pronto como el presunto responsable sea detenido o citado de acuerdo con lo previsto en los apartados anteriores, y en cualquier caso, dentro de los cinco días siguientes.»
    The article does not say from which day the five run; reading adopted: from the knowledge of the act. All days count (art. 201). -/
def reportBy (known : Date) : Date := known.addDays 5

/-- Who is told to come to the court on duty is told of the lawyer; if he does not say that he brings one, one is appointed.
    [LECRIM art. 796] «Si el interesado no manifestare expresamente su voluntad de comparecer asistido de abogado, la Policía Judicial recabará del Colegio de Abogados la designación de un letrado de oficio.» -/
def dutyLawyerAppointed (saysHeBringsLawyer : Bool) : Bool := !saysHeBringsLawyer

/-- The order that opens the urgent measures, and the one that finds them sufficient, cannot be appealed.
    [LECRIM art. 797] «incoará, si procede, diligencias urgentes. Contra este auto no cabrá recurso alguno.»
    [LECRIM art. 798] «dictará auto en forma oral, que deberá documentarse y no será susceptible de recurso alguno, ordenando seguir el procedimiento del capítulo siguiente» -/
def urgentOrdersAppealable : Bool := false

/-- Hours that the judge has: the time on duty, and seventy-two more only where the duty is not permanent and lasts above twenty-four hours, for reports that came in its last forty-eight.
    [LECRIM art. 799] «Las diligencias y resoluciones señaladas en los artículos anteriores deberán ser practicadas y adoptadas durante el servicio de guardia del Juzgado de Instrucción.» «No obstante lo dispuesto, en aquellos partidos judiciales en que el servicio de guardia no sea permanente y tenga una duración superior a veinticuatro horas, el plazo establecido en el apartado anterior podrá prorrogarse por el Juez por un período adicional de setenta y dos horas en aquellas actuaciones en las que el atestado se hubiera recibido dentro de las cuarenta y ocho anteriores a la finalización del servicio de guardia.»
    `hoursLeft`: from the coming of the report to the end of the duty. -/
def hoursForMeasures (permanentDuty : Bool) (dutyLength hoursLeft : Nat) (prolonged : Bool) : Nat :=
  if prolonged && !permanentDuty && decide (24 < dutyLength) && decide (hoursLeft ≤ 48) then hoursLeft + 72 else hoursLeft

/-- A week on duty: a report of its last two days can be worked on for five days, one of its first day for the week. No case gets more than the longer of the duty and 120 hours. -/
theorem duty_cases : hoursForMeasures false 168 48 true = 120 ∧ hoursForMeasures false 168 160 true = 160 ∧ hoursForMeasures true 24 10 true = 10 := by decide
theorem duty_bound (p : Bool) (l h : Nat) (e : Bool) : hoursForMeasures p l h e ≤ max h 120 := by
  unfold hoursForMeasures; split
  · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; omega
  · omega

/-- Before the court for violence against women the measures are taken in office hours, and the citations are for the nearest working day; the arrested person is brought to the court on duty if that court cannot see him.
    [LECRIM art. 797-bis] «deberán ser practicadas y adoptadas durante las horas de audiencia» «en el día hábil más próximo, entre aquéllos que se fijen reglamentariamente. No obstante el detenido, si lo hubiere, habrá de ser puesto a disposición del Juzgado de Instrucción de Guardia, a los solos efectos de regularizar su situación personal, cuando no sea posible la presentación ante el Juzgado de Violencia sobre la Mujer que resulte competente» -/
def nextWorkingDay (p : Place) (d : Date) : Date := adminDaysExpiry p d 1

/-- What the judge on duty decides.
    [LECRIM art. 798] «En el caso de que considere suficientes las diligencias practicadas, dictará auto en forma oral» «salvo que estime procedente alguna de las decisiones previstas en las reglas 1.ª y 3.ª del apartado 1 del artículo 779, en cuyo caso dictará el correspondiente auto. Si el juez de guardia reputa falta el hecho que hubiera dado lugar a la formación de las diligencias, procederá a su enjuiciamiento inmediato conforme a lo previsto en el artículo 963.»
    «En el caso de que considere insuficientes las diligencias practicadas, ordenará que el procedimiento continúe como diligencias previas del procedimiento abreviado.» -/
inductive DutyDecision where
  | fastTrial
  /-- Dismissal, or to the military courts or the prosecutor for minors. -/
  | dismissedOrSentAway
  | lightOffenceAtOnce
  /-- He must say which measures are missing, or what makes them impossible. -/
  | abbreviatedProcedure
  deriving DecidableEq, Repr
def dutyDecision (sufficient dismissOrSendAway lightOffence : Bool) : DutyDecision :=
  if !sufficient then .abbreviatedProcedure else if dismissOrSendAway then .dismissedOrSentAway else if lightOffence then .lightOffenceAtOnce else .fastTrial

/-! ## Accusation, defence, day of the trial -/

/-- Last day for the briefs of the accusers. Without a private accuser the prosecutor accuses at once, in writing or by word of mouth; with one, both get at most two days, never prolonged.
    [LECRIM art. 800] «Abierto el juicio oral, si no se hubiere constituido acusación particular, el Ministerio Fiscal presentará de inmediato su escrito de acusación, o formulará ésta oralmente.» «Si se hubiere constituido acusación particular que hubiere solicitado la apertura del juicio oral y así lo hubiere acordado el Juez de guardia, éste emplazará en el acto a aquélla y al Ministerio Fiscal para que presenten sus escritos dentro de un plazo improrrogable y no superior a dos días.»
    `days`: what the judge gave. Reading adopted here and in `superiorBy` and `defenceBy`: days of court; for urgent acts August is not left out (`urgent`, an input). -/
def accusationBy (p : Place) (urgent privateAccuser : Bool) (opened : Date) (days : Nat) : Date :=
  if privateAccuser then courtDaysExpiry p urgent opened (min days 2) else opened

/-- If the prosecutor does not accuse in time, his superior has two days; if he is silent too, that counts as a request for dismissal for good.
    [LECRIM art. 800] «requerirá inmediatamente al superior jerárquico del Fiscal para que, en el plazo de dos días, presente el escrito que proceda. Si el superior jerárquico tampoco presentare dicho escrito en plazo, se entenderá que no pide la apertura de juicio oral y que considera procedente el sobreseimiento libre.» -/
def superiorBy (p : Place) (urgent : Bool) (asked : Date) : Date := courtDaysExpiry p urgent asked 2
inductive Silence where | countsAsDismissal | noConsequenceStated
  deriving DecidableEq, Repr
def silenceOfSuperior (fastTrial : Bool) : Silence := if fastTrial then .countsAsDismissal else .noConsequenceStated

/-- FINDING: in the fast trial the silence of the superior of the prosecutor has an effect by law; in the abbreviated procedure, where he has ten days and must explain the delay, art. 781.3 states none.
    [LECRIM art. 781] «para que en el plazo de diez días presente el escrito que proceda, dando razón de los motivos de su falta de presentación en plazo» -/
theorem silence_only_in_fast_trial : silenceOfSuperior true ≠ silenceOfSuperior false := by decide

/-- Last day for the defence brief: at once, or if he asks for time what the judge gives, within five days.
    [LECRIM art. 800] «En otro caso, presentará inmediatamente su escrito de defensa o formulará ésta oralmente» «Si el acusado solicitara la concesión de un plazo para la presentación de escrito de defensa, el Juez fijará prudencialmente el mismo dentro de los cinco días siguientes» -/
def defenceBy (p : Place) (urgent asksForTime : Bool) (accused : Date) (days : Nat) : Date :=
  if asksForTime then courtDaysExpiry p urgent accused (min days 5) else accused

/-- The trial, and a trial that had to be put off or broken off for good reason: within fifteen days. Reading adopted: days of court.
    [LECRIM art. 800] «hará el señalamiento para la celebración del juicio oral en la fecha más próxima posible y, en cualquier caso, dentro de los quince días siguientes»
    [LECRIM art. 802] «En el caso de que, por motivo justo valorado por el juez o la jueza, no pueda celebrarse el juicio oral en el día señalado, o de que no pueda concluirse en un solo acto, señalará fecha para su celebración o continuación el día más inmediato posible y, en todo caso, dentro de los quince siguientes» -/
def trialBy (p : Place) (urgent : Bool) (fixedOn : Date) : Date := courtDaysExpiry p urgent fixedOn 15

/-- Judgment within three days of the end. [LECRIM art. 802] «La sentencia se dictará dentro de los tres días siguientes a la terminación de la vista, en los términos previstos por el artículo 789.» -/
def judgmentDays : Nat := 3
theorem faster_judgment : judgmentDays < AbbreviatedProcedure.judgmentDays := by decide

/-- A report of Monday 2 March 2026 with the measures of the same day: defence at the latest on 9 March, trial by 23 March. -/
theorem fast_timeline :
    defenceBy .plain true true ⟨2026, 3, 2⟩ 5 = ⟨2026, 3, 9⟩ ∧ trialBy .plain true ⟨2026, 3, 2⟩ = ⟨2026, 3, 23⟩ ∧ accusationBy .plain true true ⟨2026, 3, 2⟩ 4 = ⟨2026, 3, 4⟩ := by decide

/-- Whether a rule speaks for a preliminary hearing before the fast trial. -/
inductive HearingRule where | article800 | article802
  deriving DecidableEq, Repr
def HearingRule.wantsHearing : HearingRule → Bool | .article800 => true | .article802 => false

/-- FINDING: two articles collide since 3 April 2025, in cases opened since then (`AbbreviatedProcedure.preliminaryStage`). Art. 800.6 sends the trial court, once the defence brief is in, to art. 785.1, which is now the preliminary hearing (before, the ruling on the evidence); art. 802.1, of the same reform, takes that hearing out of the fast trial. Reading adopted: art. 802.1, the later and special rule, prevails, and there is no hearing; who then rules on the evidence proposed, and when, no article says any more.
    [LECRIM art. 800] «el órgano enjuiciador procederá conforme a lo previsto en el apartado 1 del artículo 785, salvo en lo previsto para el señalamiento y las citaciones que ya se hubieran practicado»
    [LECRIM art. 802] «El juicio oral se desarrollará en los términos previstos para el enjuiciamiento del procedimiento abreviado, salvo en lo que se refiere a la audiencia preliminar previa del artículo 785.» -/
theorem hearing_wanted_and_excluded : HearingRule.article800.wantsHearing ≠ HearingRule.article802.wantsHearing := by decide
def preliminaryHearingHeld : Bool := HearingRule.article802.wantsHearing

/-! ## Judgment by acceptance before the court on duty -/

/-- All conditions for the judge on duty to give the judgment with a third less.
    [LECRIM art. 801] «el acusado podrá prestar su conformidad ante el juzgado de guardia y dictar éste sentencia de conformidad, cuando concurran los siguientes requisitos: 1.º Que no se hubiera constituido acusación particular y el Ministerio Fiscal hubiera solicitado la apertura del juicio oral y, así acordada por el juez de guardia, aquél hubiera presentado en el acto escrito de acusación. 2.º Que los hechos objeto de acusación hayan sido calificados como delito castigado con pena de hasta tres años de prisión, con pena de multa cualquiera que sea su cuantía o con otra pena de distinta naturaleza cuya duración no exceda de 10 años. 3.º Que, tratándose de pena privativa de libertad, la pena solicitada o la suma de las penas solicitadas no supere, reducida en un tercio, los dos años de prisión.»
    With a private accuser he accepts in the defence brief, and the gravest accusation: «Si hubiere acusador particular en la causa, el acusado podrá, en su escrito de defensa, prestar su conformidad con la más grave de las acusaciones según lo previsto en los apartados anteriores.» -/
structure Acceptance where
  privateAccuser : Bool
  /-- With a private accuser: accepted in the defence brief, and the gravest accusation. -/
  inDefenceBriefGravest : Bool
  prosecutorAccusedAtOnce : Bool
  /-- Longest prison and longest other penalty of the law for the offence; a fine is never counted. -/
  statutoryPrison : Nat
  statutoryOther : Nat
  asked : List Nat
  freeAndInformed : Finding
  deriving DecidableEq, Repr

def Acceptance.withDiscount (a : Acceptance) : Prop :=
  (if a.privateAccuser then a.inDefenceBriefGravest = true else a.prosecutorAccusedAtOnce = true)
  ∧ Procedure.dutyCourtPlea a.statutoryPrison a.statutoryOther a.asked ∧ a.freeAndInformed.isEstablished = true
instance (a : Acceptance) : Decidable a.withDiscount := by unfold Acceptance.withDiscount; infer_instance

/-- Prison to serve or to suspend after the acceptance. [LECRIM art. 801] «impondrá la pena solicitada reducida en un tercio, aun cuando suponga la imposición de una pena inferior al límite mínimo previsto en el Código Penal» -/
def Acceptance.imposed (a : Acceptance) : List Nat := a.asked.map Procedure.reducedByThird

/-- Three years asked for one offence become two; for two offences of eighteen months each, one year each; for two of two years each this way is closed. -/
theorem acceptance_cases :
    (⟨false, false, true, years 3, 0, [years 3], .established⟩ : Acceptance).withDiscount ∧ (⟨false, false, true, years 3, 0, [years 3], .established⟩ : Acceptance).imposed = [years 2]
    ∧ (⟨false, false, true, years 3, 0, [months 18, months 18], .established⟩ : Acceptance).withDiscount
    ∧ ¬ (⟨false, false, true, years 3, 0, [years 2, years 2], .established⟩ : Acceptance).withDiscount
    ∧ ¬ (⟨true, false, true, years 3, 0, [years 1], .established⟩ : Acceptance).withDiscount := by decide

/-- No offence that carries more than three years gets the third less, however little is asked. -/
theorem no_discount_above_three_years (a : Acceptance) (h : years 3 < a.statutoryPrison) : ¬ a.withDiscount := by
  intro k; exact absurd k.2.1.1 (Nat.not_le.mpr h)

/-! ## Appeal after a fast trial -/

/-- Last day to appeal, and for the others to answer: five days each. The days are those of `AbbreviatedProcedure.fastSteps`; who was absent is treated there (`absentAnnulmentBy`). Reading adopted here and in `lightAppealBy`: August does not count.
    [LECRIM art. 803] «Frente a la sentencia dictada por el Juzgado de lo Penal podrá interponerse recurso de apelación» «La tramitación y resolución de estos recursos de apelación tendrán carácter preferente.» «Respecto de las sentencias dictadas en ausencia del acusado se estará a lo dispuesto en el artículo 793.» -/
def appealBy (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified AbbreviatedProcedure.fastSteps.appeal
theorem appeal_example : appealBy .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 9⟩ := by decide

/-! ## Light offences: immediate trial -/

inductive LightOffence where
  | injury | illTreatment | flagrantTheft | theftNotFlagrant | threats | coercion | insults | other
  deriving DecidableEq, Repr

/-- Those for which the police call all at once before the court on duty.
    [LECRIM art. 962] «Cuando la Policía Judicial tenga noticia de un hecho que presente los caracteres de delito leve de lesiones o maltrato de obra, de hurto flagrante, de amenazas, de coacciones o de injurias, cuyo enjuiciamiento corresponda al Juzgado de Instrucción al que se debe entregar el atestado o a otro del mismo partido judicial, procederá de forma inmediata a citar ante el Juzgado de Guardia a los ofendidos y perjudicados, al denunciante, al denunciado y a los testigos» -/
def LightOffence.calledAtOnce : LightOffence → Bool
  | .theftNotFlagrant | .other => false
  | _ => true

/-- Whether the trial is held at once. Reading adopted: indispensable evidence that cannot be taken bars it; the text only has the court take it into account. [LECRIM art. 963] «Acordará la inmediata celebración del juicio en el caso de que hayan comparecido las personas citadas o de que, aun no habiendo comparecido alguna de ellas, el juzgado reputare innecesaria su presencia. Asimismo, para acordar la inmediata celebración del juicio, el Juzgado de guardia tendrá en cuenta si ha de resultar imposible la práctica de algún medio de prueba que se considere imprescindible.» «será necesario que el asunto le corresponda al Juzgado de guardia en virtud de las normas de competencia y de reparto»
    For the other light offences also: [LECRIM art. 964] «si, estando identificado el denunciado, fuere posible citar a todas las personas que deban ser convocadas para que comparezcan mientras dure el servicio de guardia y concurran el resto de requisitos exigidos por el artículo 963» -/
def trialAtOnce (allCameOrNotNeeded indispensableEvidenceMissing competent : Bool) : Bool := allCameOrNotNeeded && !indispensableEvidenceMissing && competent

/-- Otherwise the nearest working day set aside for it, within seven days; a trial put off or broken off for good reason, again within seven. Reading adopted: days of court.
    [LECRIM art. 965] «para el día hábil más próximo posible dentro de los predeterminados a tal fin, y en cualquier caso en un plazo no superior a siete días»
    [LECRIM art. 968] «el Secretario judicial señalará para su celebración o continuación el día más inmediato posible y, en todo caso, dentro de los siete siguientes, haciéndolo saber a los interesados» -/
def lightTrialBy (p : Place) (from_ : Date) : Date := courtDaysExpiry p false from_ 7
theorem light_trial_example : lightTrialBy .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 11⟩ := by decide

/-- Fine for parties, witnesses and experts who stay away without good cause, in cents. [LECRIM art. 967] «Cuando los citados como partes, los testigos y los peritos no comparezcan ni aleguen justa causa para dejar de hacerlo, podrán ser sancionados con una multa de 200 a 2.000 euros.» -/
def absenceFineOk (cents : Nat) : Prop := 20000 ≤ cents ∧ cents ≤ 200000
instance (n : Nat) : Decidable (absenceFineOk n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The accused who lives outside the district need not come and can write; anyone else who stays away without cause is tried in absence if he was properly summoned, unless the judge needs to hear him.
    [LECRIM art. 970] «Si el denunciado reside fuera de la demarcación del Juzgado, no tendrá obligación de concurrir al acto del juicio, y podrá dirigir al Juez escrito alegando lo que estime conveniente en su defensa, así como apoderar a abogado o procurador que presente en aquel acto las alegaciones y las pruebas de descargo que tuviere.»
    [LECRIM art. 971] «La ausencia injustificada del acusado no suspenderá la celebración ni la resolución del juicio, siempre que conste habérsele citado con las formalidades prescritas en esta Ley, a no ser que el Juez, de oficio o a instancia de parte, crea necesaria la declaración de aquél.» -/
def mustAttend (livesInDistrict : Bool) : Bool := livesInDistrict
def lightTrialInAbsence (properlySummoned judgeNeedsHim : Bool) : Bool := properlySummoned && !judgeNeedsHim

/-- Here absence has no ceiling by the penalty, unlike in the abbreviated procedure (`Procedure.trialInAbsence`); the penalties are light by definition. Without a proper summons there is no trial in absence. -/
theorem no_summons_no_trial (n : Bool) : lightTrialInAbsence false n = false := by simp [lightTrialInAbsence]

/-- Who accuses. If the prosecutor may stay away, the word of the complainant at the trial is the accusation, though he names neither offence nor penalty.
    [LECRIM art. 969] «El fiscal asistirá a los juicios por delito leve siempre que a ellos sea citado. Sin embargo, el Fiscal General del Estado impartirá instrucciones sobre los supuestos en los que, en atención al interés público, los fiscales podrían dejar de asistir al juicio» «cuando la persecución del delito leve exija la denuncia del ofendido o perjudicado. En estos casos, la declaración del denunciante en el juicio afirmando los hechos denunciados tendrá valor de acusación, aunque no los califique ni señale pena.» -/
def accusationThere (prosecutorAccuses otherAccuser onlyOnComplaint prosecutorExcused complainantAffirms : Bool) : Bool :=
  prosecutorAccuses || otherAccuser || (onlyOnComplaint && prosecutorExcused && complainantAffirms)

/-- For an offence that the state pursues of its own motion the word of the complainant is not enough. -/
theorem complainant_not_enough (e c : Bool) : accusationThere false false false e c = false := by simp [accusationThere]

/-- Judgment at the end of the trial, or within three days. [LECRIM art. 973] «El Juez, en el acto de finalizar el juicio, y a no ser posible dentro de los tres días siguientes, dictará sentencia» It is final at once if all renounce: [LECRIM art. 975] «Si las partes, conocido el fallo, expresan su decisión de no recurrir, el Juez, en el mismo acto, declarará la firmeza de la sentencia.» -/
def lightJudgmentDays : Nat := 3
def finalAtOnce (allPartiesRenounce : Bool) : Bool := allPartiesRenounce

/-- Last day to appeal, for parties and for offended persons who were not there. No appeal lies against the second judgment. [LECRIM art. 976] «La sentencia es apelable en el plazo de los cinco días siguientes al de su notificación.» [LECRIM art. 977] «Contra la sentencia que se dicte en segunda instancia no habrá lugar a recurso alguno.» -/
def lightAppealBy (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified AbbreviatedProcedure.lightSteps.appeal

/-- Days after which art. 974 lets the judgment be enforced if nobody has appealed, and those of the appeal. -/
def enforcementAfterDays : Nat := 1
/-- FINDING: art. 974 has the judgment enforced after the term of the third paragraph of art. 212, which is one day, while art. 976 gives five days to appeal: read to the letter a judgment is enforced while the appeal is open. The time for those offended or harmed who were not at the trial is waited for in any case, so the letter bites where there are none. Reading adopted: art. 976, the special rule, gives the term, and nothing is enforced before `lightAppealBy`.
    [LECRIM art. 974] «La sentencia se llevará a efecto inmediatamente transcurrido el término fijado en el párrafo tercero del artículo 212, si no hubiere apelado ninguna de las partes y hubiere transcurrido, también, el plazo de impugnación para los ofendidos y perjudicados no comparecidos en el juicio»
    [LECRIM art. 212] «Se exceptúa el recurso de apelación contra la sentencia dictada en juicio sobre faltas. Para este recurso, el término será el primer día siguiente al en que se hubiere practicado la última notificación.» -/
theorem enforced_while_appeal_open : enforcementAfterDays < AbbreviatedProcedure.lightSteps.appeal := by decide

end SpanishLaw.Criminal.FastTrials
