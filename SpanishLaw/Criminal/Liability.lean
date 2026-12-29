import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.Punishment

/-!
# Who answers for an offence, and what lowers or raises the penalty

Law in time, intent and negligence, mistake, attempt, participation, age, exemptions, and circumstances of the general part.

COVERS LO:1995:10 1-31, 61-65, 67-68
LEFT OUT LO:1995:10 3, 4, 6: execution of penalties, duties of the court towards the Government, security measures
LEFT OUT LO:1995:10 9: relation to special criminal laws; the modules on those laws state their own rules
LEFT OUT LO:1995:10 13: classes of offences are in Criminal/Punishment
LEFT OUT LO:1995:10 14: mistake about a fact that only aggravates or qualifies
LEFT OUT LO:1995:10 20: what counts as an unlawful attack on goods or on the home
LEFT OUT LO:1995:10 27: only names the two groups of arts. 28 and 29
LEFT OUT LO:1995:10 24: lists of officials beyond the general definition
LEFT OUT LO:1995:10 31-bis, 31-ter, 31-quater, 31-quinquies: in Criminal/CorporateLiability
LEFT OUT LO:1995:10 66-bis: in Criminal/CorporateLiability
-/

namespace SpanishLaw.Criminal.Liability

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Law in time -/

/-- [LO:1995:10 art. 7] «los delitos se consideran cometidos en el momento en que el sujeto ejecuta la acción u omite el acto que estaba obligado a realizar» -/
structure TimedAct where
  actOrOmission : Date
  result : Date
  deriving DecidableEq, Repr

@[inherit_doc TimedAct] def TimedAct.committed (a : TimedAct) : Date := a.actOrOmission

/-- [LO:1995:10 art. 1] «No será castigada ninguna acción ni omisión que no esté prevista como delito por ley anterior a su perpetración.»
    [LO:1995:10 art. 2] «No será castigado ningún delito con pena que no se halle prevista por ley anterior a su perpetración.» -/
def lawWasBefore (inForceFrom : Date) (a : TimedAct) : Prop := inForceFrom ≤ a.committed
instance (d : Date) (a : TimedAct) : Decidable (lawWasBefore d a) := inferInstanceAs (Decidable (_ ≤ _))

/-- Whether a law that came into force after the act governs it.
    [LO:1995:10 art. 2] «No obstante, tendrán efecto retroactivo aquellas leyes penales que favorezcan al reo, aunque al entrar en vigor hubiera recaído sentencia firme y el
    sujeto estuviese cumpliendo condena.» «Los hechos cometidos bajo la vigencia de una Ley temporal serán juzgados, sin embargo, conforme a ella, salvo que se disponga expresamente lo
    contrario.» -/
def laterLawApplies (favoursAccused : Finding) (oldLawTemporary expresslyExtended : Bool) : Prop :=
  favoursAccused.isEstablished = true ∧ (oldLawTemporary = true → expresslyExtended = true)
instance (f : Finding) (a b : Bool) : Decidable (laterLawApplies f a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- A harsher law that comes between the act and its result does not reach the act. -/
theorem harsher_law_between_act_and_result (a : TimedAct) (d : Date) (h : a.actOrOmission < d) : ¬ lawWasBefore d a :=
  fun k => absurd (show d.toEpochDays ≤ a.actOrOmission.toEpochDays from k) (by
    have : a.actOrOmission.toEpochDays < d.toEpochDays := h
    omega)

/-! ## Intent, negligence and mistake -/

/-- [LO:1995:10 art. 5] «No hay pena sin dolo o imprudencia.» -/
inductive Mind where | neither | negligence | intent
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 10] «Son delitos las acciones y omisiones dolosas o imprudentes penadas por la ley.»
    [LO:1995:10 art. 12] «Las acciones u omisiones imprudentes sólo se castigarán cuando expresamente lo disponga la Ley.» -/
def Mind.punishable (m : Mind) (negligencePunishedExpressly : Bool) : Prop :=
  match m with
  | .neither => False
  | .negligence => negligencePunishedExpressly = true
  | .intent => True
instance (m : Mind) (b : Bool) : Decidable (m.punishable b) := by unfold Mind.punishable; split <;> infer_instance

/-- A mistake: about a fact of the offence, or about its being unlawful. -/
inductive Mistake where | none | aboutFact (avoidable : Bool) | aboutUnlawfulness (avoidable : Bool)
  deriving DecidableEq, Repr

/-- What is left of an intentional offence after a mistake: the state of mind to judge, and by how many degrees the penalty may go down.
    [LO:1995:10 art. 14] «El error invencible sobre un hecho constitutivo de la infracción penal excluye la responsabilidad criminal. Si el error, atendidas las circunstancias del hecho y
    las personales del autor, fuera vencible, la infracción será castigada, en su caso, como imprudente.» «El error invencible sobre la ilicitud del hecho constitutivo de la infracción penal
    excluye la responsabilidad criminal. Si el error fuera vencible, se aplicará la pena inferior en uno o dos grados.» -/
def afterMistake : Mistake → Mind × List Nat
  | .none => (.intent, [0])
  | .aboutFact true => (.negligence, [0])
  | .aboutFact false => (.neither, [0])
  | .aboutUnlawfulness true => (.intent, [1, 2])
  | .aboutUnlawfulness false => (.neither, [0])

/-- A careless mistake about a fact goes free wherever the law does not punish negligence: signing a false statement in the avoidable belief that it is
    true is no fraud and no intentional forgery. A careless mistake about the law is always punished. -/
theorem avoidable_mistakes_differ :
    ¬ (afterMistake (.aboutFact true)).1.punishable false ∧ (afterMistake (.aboutUnlawfulness true)).1.punishable false := by decide

/-- [LO:1995:10 art. 11] «Los delitos que consistan en la producción de un resultado sólo se entenderán cometidos por omisión cuando la no evitación del mismo, al infringir un especial deber
    jurídico del autor, equivalga, según el sentido del texto de la ley, a su causación.» «Cuando exista una específica obligación legal o contractual de actuar. b) Cuando el omitente haya creado una ocasión de riesgo para el bien jurídicamente protegido mediante una acción u omisión precedente.» -/
def omissionCounts (specialDuty equivalentToCausing : Finding) : Prop :=
  specialDuty.isEstablished = true ∧ equivalentToCausing.isEstablished = true
instance (a b : Finding) : Decidable (omissionCounts a b) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Stages -/

/-- Conspiracy: [LO:1995:10 art. 17] «cuando dos o más personas se conciertan para la ejecución de un delito y resuelven ejecutarlo» proposal: «cuando el que ha resuelto cometer un delito invita a otra u otras
    personas a participar en él» provocation: [LO:1995:10 art. 18] «cuando directamente se incita por medio de la imprenta, la radiodifusión o cualquier otro medio de eficacia
    semejante» attempt: [LO:1995:10 art. 16] «practicando todos o parte de los actos que objetivamente deberían producir el resultado, y sin embargo éste no se produce por causas independientes
    de la voluntad del autor» -/
inductive Stage where | conspiracy | proposal | provocation | attempt | consummated
  deriving DecidableEq, Repr

/-- Whether the stage is punished. `special`: the law punishes this preparatory act for this offence expressly. `withdrew`: voluntary withdrawal.
    [LO:1995:10 art. 15] «Son punibles el delito consumado y la tentativa de delito.»
    [LO:1995:10 art. 16] «Quedará exento de responsabilidad penal por el delito intentado quien evite voluntariamente la consumación del delito, bien desistiendo de la ejecución ya iniciada, bien
    impidiendo la producción del resultado, sin perjuicio de la responsabilidad en que pudiera haber incurrido por los actos ejecutados, si éstos fueren ya constitutivos de otro delito. 3. Cuando en
    un hecho intervengan varios sujetos, quedarán exentos de responsabilidad penal aquél o aquéllos que desistan de la ejecución ya iniciada, e impidan o intenten impedir, seria, firme y decididamente, la
    consumación, sin perjuicio de la responsabilidad en que pudieran haber incurrido por los actos ejecutados»
    [LO:1995:10 art. 17] «La conspiración y la proposición para delinquir sólo se castigarán en los casos especialmente previstos en la ley.»
    [LO:1995:10 art. 18] «La provocación se castigará exclusivamente en los casos en que la Ley así lo prevea.» -/
def Stage.punished (s : Stage) (special withdrew : Bool) : Prop :=
  match s with
  | .consummated => True
  | .attempt => withdrew = false
  | _ => special = true
instance (s : Stage) (a b : Bool) : Decidable (s.punished a b) := by unfold Stage.punished; split <;> infer_instance

/-- An agreement to commit an offence is by itself no offence, unless the law says so for that offence; it is unlawful all the same in civil law. -/
theorem mere_agreement_is_not_punished (w : Bool) : ¬ Stage.conspiracy.punished false w := by cases w <;> decide

/-! ## Participation -/

/-- [LO:1995:10 art. 28] «Son autores quienes realizan el hecho por sí solos, conjuntamente o por medio de otro del que se sirven como instrumento. También serán considerados autores: a) Los que inducen directamente
    a otro u otros a ejecutarlo. b) Los que cooperan a su ejecución con un acto sin el cual no se habría efectuado.»
    [LO:1995:10 art. 29] «Son cómplices los que, no hallándose comprendidos en el artículo anterior, cooperan a la ejecución del hecho con actos anteriores o simultáneos.» -/
inductive Role where | perpetrator | inducer | necessaryCooperator | accomplice
  deriving DecidableEq, Repr

def Role.isAuthor : Role → Bool | .accomplice => false | _ => true

/-- Provocation that was followed by the offence. [LO:1995:10 art. 18] «Si a la provocación hubiese seguido la perpetración del delito, se castigará como inducción.» -/
def provocateurRole (offenceFollowed : Bool) : Option Role := if offenceFollowed then some .inducer else none

/-- The numbers of degrees by which the frame of the law goes down for stage and role; `outsider`: an inducer or cooperator without the personal quality that
    the offence asks of its author.
    [LO:1995:10 art. 61] «Cuando la Ley establece una pena, se entiende que la impone a los autores de la infracción consumada.»
    [LO:1995:10 art. 62] «A los autores de tentativa de delito se les impondrá la pena inferior en uno o dos grados a la señalada por la Ley para el delito consumado, en la extensión que se estime adecuada»
    [LO:1995:10 art. 63] «A los cómplices de un delito consumado o intentado se les impondrá la pena inferior en grado a la fijada por la Ley para los autores del mismo delito.»
    [LO:1995:10 art. 64] «Las reglas anteriores no serán de aplicación en los casos en que la tentativa y la complicidad se hallen especialmente penadas por la Ley.»
    [LO:1995:10 art. 65] «Cuando en el inductor o en el cooperador necesario no concurran las condiciones, cualidades o relaciones personales que fundamentan la culpabilidad del autor, los jueces o tribunales
    podrán imponer la pena inferior en grado» -/
def degreesDown (attempted : Bool) (role : Role) (outsider speciallyPunished : Bool) : List Nat :=
  let stage := if attempted && !speciallyPunished then [1, 2] else [0]
  let part := match role with
    | .accomplice => if speciallyPunished then [0] else [1]
    | .inducer | .necessaryCooperator => if outsider then [0, 1] else [0]
    | .perpetrator => [0]
  stage.flatMap fun a => part.map (a + ·)

/-- An accomplice of a completed offence and the author of an attempt can meet in the same frame, but the accomplice of an attempt is always lower. -/
theorem accomplice_of_attempt_lower :
    ∀ d ∈ degreesDown true .accomplice false false, 2 ≤ d ∧ d ≤ 3 := by decide

/-- The one who has the offence committed is punished as the one who commits it. -/
theorem inducer_equals_perpetrator (a s : Bool) : degreesDown a .inducer false s = degreesDown a .perpetrator false s := by
  cases a <;> cases s <;> decide

/-- Who acts for another answers in person, though only the other has the quality that the offence asks for (debtor, employer, taxpayer).
    [LO:1995:10 art. 31] «El que actúe como administrador de hecho o de derecho de una persona jurídica, o en nombre o representación legal o voluntaria de otro, responderá personalmente, aunque no concurran
    en él las condiciones, cualidades o relaciones que la correspondiente figura de delito requiera para poder ser sujeto activo del mismo, si tales circunstancias se dan en la entidad o persona en
    cuyo nombre o representación obre.» -/
def hasRequiredQuality (own administratorOrRepresentative principalHasIt : Bool) : Bool := own || (administratorOrRepresentative && principalHasIt)

/-- The order of those who answer for a printed or broadcast offence; complices and helpers do not answer.
    [LO:1995:10 art. 30] «no responderán criminalmente ni los cómplices ni quienes los hubieren favorecido personal o realmente» «Los que realmente hayan redactado el texto o producido el signo de que se trate, y
    quienes les hayan inducido a realizarlo. 2.º Los directores de la publicación o programa en que se difunda. 3.º Los directores de la empresa editora, emisora o difusora. 4.º Los directores de la empresa
    grabadora, reproductora o impresora.» «no pueda perseguirse a ninguna de las personas comprendidas en alguno de los números del apartado anterior, se dirigirá el procedimiento contra las mencionadas en el
    número inmediatamente posterior» The list says for each number whether somebody of it can be prosecuted; the answer is the number that answers. -/
def mediaCascade (prosecutable : List Bool) : Option Nat := prosecutable.findIdx? id

/-- Only one level answers: while an author of the text can be prosecuted the director never is. -/
theorem director_answers_only_for_absent_author (rest : List Bool) : mediaCascade (true :: rest) = some 0 := rfl

/-! ## Age and exemptions -/

/-- Which law judges a person of this age at the time of the act. [LO:1995:10 art. 19] «Los menores de dieciocho años no serán responsables criminalmente con arreglo a este Código. Cuando un menor de dicha edad cometa
    un hecho delictivo podrá ser responsable con arreglo a lo dispuesto en la ley que regule la responsabilidad penal del menor.» -/
def underThisCode (birth : Date) (a : TimedAct) : Prop := 18 ≤ completedAgeYears birth a.committed
instance (b : Date) (a : TimedAct) : Decidable (underThisCode b a) := inferInstanceAs (Decidable (_ ≤ _))

/-- The grounds of exemption with their requirements. Each is used only where its cause is there: a disorder, an intoxication or an abstinence syndrome, an altered perception, an evil to be avoided, a fear. The findings then say
    whether it is as strong and as free of fault as the law asks; `full` stands too for the abstinence that prevents understanding.
    [LO:1995:10 art. 20] «a causa de cualquier anomalía o alteración psíquica, no pueda comprender la ilicitud del hecho o actuar conforme a esa comprensión» «se halle en estado de intoxicación plena por el consumo de
    bebidas alcohólicas, drogas tóxicas, estupefacientes, sustancias psicotrópicas u otras que produzcan efectos análogos, siempre que no haya sido buscado con el propósito de cometerla o no se hubiese previsto o debido
    prever su comisión» «desde el nacimiento o desde la infancia, tenga alterada gravemente la conciencia de la realidad» «El que obre en defensa de la persona o derechos propios o ajenos, siempre que concurran los
    requisitos siguientes: Primero. Agresión ilegítima.» «Segundo. Necesidad racional del medio empleado para impedirla o repelerla. Tercero. Falta de provocación suficiente por parte del defensor.» «Primero. Que el mal
    causado no sea mayor que el que se trate de evitar. Segundo. Que la situación de necesidad no haya sido provocada intencionadamente por el sujeto. Tercero. Que el necesitado no tenga, por su oficio o cargo, obligación
    de sacrificarse.» «El que obre impulsado por miedo insuperable. 7.º El que obre en cumplimiento de un deber o en el ejercicio legítimo de un derecho, oficio o cargo.» -/
inductive Exemption where
  | mentalDisorder (cannotUnderstandOrAct notSelfProvoked : Finding)
  | intoxication (full notSoughtOrForeseen : Finding)
  | alteredPerception (sinceChildhood graveAlteration : Finding)
  | selfDefence (unlawfulAttack rationalMeans noSufficientProvocation : Finding)
  | necessity (harmNotGreater notIntentionallyCaused noDutyOfSacrifice : Finding)
  | insuperableFear (f : Finding)
  | dutyOrRight (legitimate : Finding)
  deriving DecidableEq, Repr

def Exemption.requirements : Exemption → List Finding
  | .mentalDisorder a b | .intoxication a b | .alteredPerception a b => [a, b]
  | .selfDefence a b c | .necessity a b c => [a, b, c]
  | .insuperableFear f | .dutyOrRight f => [f]

/-- All requirements are met: no liability. -/
def Exemption.complete (e : Exemption) : Prop := ∀ f ∈ e.requirements, f.isEstablished = true
instance (e : Exemption) : Decidable e.complete := inferInstanceAs (Decidable (∀ f ∈ e.requirements, _))

/-- Without an unlawful attack there is nothing to defend against. For the other grounds the cause is presupposed. -/
def Exemption.causeThere : Exemption → Bool | .selfDefence attack _ _ => attack.isEstablished | _ => true

/-- Some but not all: a mitigating circumstance with a rule of its own.
    [LO:1995:10 art. 21] «Las causas expresadas en el capítulo anterior, cuando no concurrieren todos los requisitos necesarios para eximir de responsabilidad en sus respectivos casos.»
    Reading adopted: the cause itself must be there, for a defence the attack, and at least one requirement, since the penalty follows those that are missing or present: [LO:1995:10 art. 68] «impondrán la pena inferior en uno o dos grados a la señalada por la ley, atendidos
    el número y la entidad de los requisitos que falten o concurran, y las circunstancias personales de su autor, sin perjuicio de la aplicación del artículo 66 del presente Código» -/
def Exemption.incomplete (e : Exemption) : Prop := ¬ e.complete ∧ e.causeThere = true ∧ ∃ f ∈ e.requirements, f.isEstablished = true
instance (e : Exemption) : Decidable e.incomplete := inferInstanceAs (Decidable (_ ∧ _))

/-- Whoever strikes where nobody attacked did not act in defence, however little he provoked the other. -/
theorem no_attack_no_incomplete_defence (a b : Finding) : ¬ (Exemption.selfDefence .denied a b).incomplete := by
  intro h; have := h.2.1; simp [Exemption.causeThere, Finding.isEstablished] at this

/-- The frames open for an incomplete exemption before art. 66 is applied. -/
def incompleteFrames (r : Range) : List Range := [lower r, lowerBy 2 r]

/-- Self-defence with too strong a means lowers the penalty without excluding it. Fear that could be overcome has a single requirement, so it is
    never an incomplete exemption under this reading. -/
theorem excessive_defence :
    (Exemption.selfDefence .established .denied .established).incomplete ∧ ¬ (Exemption.selfDefence .established .denied .established).complete
    ∧ ¬ (Exemption.insuperableFear .denied).incomplete := by decide

/-- For homicide the two frames together run from two and a half years to a day under ten. -/
theorem incomplete_defence_homicide : incompleteFrames (.ofYears 10 15) = [⟨years 5, years 10 - 1⟩, ⟨months 30, years 5 - 1⟩] := by decide

/-! ## Circumstances -/

/-- [LO:1995:10 art. 21] «La de actuar el culpable a causa de su grave adicción a las sustancias mencionadas en el número 2.º del artículo anterior. 3.ª La de obrar por causas o estímulos tan poderosos que hayan producido
    arrebato, obcecación u otro estado pasional de entidad semejante. 4.ª La de haber procedido el culpable, antes de conocer que el procedimiento judicial se dirige contra él, a confesar la infracción a las
    autoridades. 5.ª La de haber procedido el culpable a reparar el daño ocasionado a la víctima, o disminuir sus efectos, en cualquier momento del procedimiento y con anterioridad a la celebración del acto del juicio oral.
    6.ª La dilación extraordinaria e indebida en la tramitación del procedimiento, siempre que no sea atribuible al propio inculpado y que no guarde proporción con la complejidad de la causa. 7.ª Cualquier otra circunstancia de
    análoga significación que las anteriores.» -/
inductive Mitigating where
  | graveAddiction | passion
  | confession (on knewOfProceedings : Date)
  | reparation (on oralTrial : Date)
  | undueDelay (extraordinary notAttributable disproportionate : Finding)
  | analogous (f : Finding)
  deriving DecidableEq, Repr

/-- Whether a mitigating circumstance of the list is in time and complete. -/
def Mitigating.counts : Mitigating → Prop
  | .graveAddiction | .passion => True
  | .confession on knew => on < knew
  | .reparation on trial => on < trial
  | .undueDelay a b c => a.isEstablished = true ∧ b.isEstablished = true ∧ c.isEstablished = true
  | .analogous f => f.isEstablished = true
instance (m : Mitigating) : Decidable m.counts := by unfold Mitigating.counts; split <;> infer_instance

/-- The same repentance has two last days: a confession counts only before the offender knows of the proceedings, repair of the harm until the trial. -/
theorem confession_ends_before_reparation :
    ¬ (Mitigating.confession ⟨2026, 5, 4⟩ ⟨2026, 3, 2⟩).counts ∧ (Mitigating.reparation ⟨2026, 5, 4⟩ ⟨2026, 9, 15⟩).counts := by decide

/-- The other aggravating circumstances; recidivism has a definition of its own below.
    [LO:1995:10 art. 22] «Ejecutar el hecho con alevosía.» «Ejecutar el hecho mediante disfraz, con abuso de superioridad o aprovechando las circunstancias de lugar, tiempo o auxilio de otras personas que debiliten la defensa del
    ofendido o faciliten la impunidad del delincuente. 3.ª Ejecutar el hecho mediante precio, recompensa o promesa. 4.ª Cometer el delito por motivos racistas, antisemitas, antigitanos u otra clase de discriminación» «con
    independencia de que tales condiciones o circunstancias concurran efectivamente en la persona sobre la que recaiga la conducta» «Aumentar deliberada e inhumanamente el sufrimiento de la víctima» «Obrar con abuso de confianza.
    7.ª Prevalerse del carácter público que tenga el culpable.» -/
inductive Aggravating where
  | treachery | disguiseOrSuperiority | priceOrPromise | discriminatoryMotive | cruelty | abuseOfTrust | abuseOfPublicOffice | recidivism
  deriving DecidableEq, Repr

/-- Whether a circumstance raises or lowers the penalty of this participant.
    [LO:1995:10 art. 65] «Las circunstancias agravantes o atenuantes que consistan en cualquier causa de naturaleza personal agravarán o atenuarán la responsabilidad sólo de aquéllos en quienes concurran. 2. Las que consistan en
    la ejecución material del hecho o en los medios empleados para realizarla, servirán únicamente para agravar o atenuar la responsabilidad de los que hayan tenido conocimiento de ellas en el momento de la acción o de su
    cooperación para el delito.»
    [LO:1995:10 art. 67] «Las reglas del artículo anterior no se aplicarán a las circunstancias agravantes o atenuantes que la Ley haya tenido en cuenta al describir o sancionar una infracción, ni a las que sean de tal manera inherentes al delito que sin la concurrencia de ellas no podría cometerse» -/
def reachesParticipant (personal inThisPerson knewIt inherentInOffence : Bool) : Bool :=
  !inherentInOffence && (if personal then inThisPerson else knewIt)

/-- Kinship can go either way; the court decides which. [LO:1995:10 art. 23] «Es circunstancia que puede atenuar o agravar la responsabilidad, según la naturaleza, los motivos y los efectos del delito, ser o haber sido el
    agraviado cónyuge o persona que esté o haya estado ligada de forma estable por análoga relación de afectividad, o ser ascendiente, descendiente o hermano por naturaleza o adopción del ofensor o de su cónyuge o
    conviviente.» -/
inductive KinshipEffect where | none | mitigates | aggravates
  deriving DecidableEq, Repr

/-- An earlier final conviction. -/
structure PriorConviction where
  final : Date
  sameTitleOfCode : Bool
  sameNature : Finding
  lightOffence : Bool
  /-- Cancelled, or ripe for cancellation under Spanish law; see `Criminal/Extinction`. -/
  cancelledOrShouldBe : Bool
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 22] «Hay reincidencia cuando, al delinquir, el culpable haya sido condenado ejecutoriamente por un delito comprendido en el mismo título de este código, siempre que sea de la misma naturaleza. A los efectos de
    este número no se computarán los antecedentes penales cancelados o que debieran serlo, ni los que correspondan a delitos leves, salvo lo dispuesto para los tipos agravados por multirreincidencia de delitos leves. Las
    condenas firmes de jueces o tribunales impuestas en otros Estados de la Unión Europea producirán los efectos de reincidencia salvo que el antecedente penal haya sido cancelado o pudiera serlo con arreglo al Derecho
    español.» -/
def PriorConviction.counts (p : PriorConviction) (newOffence : Date) : Prop :=
  p.final ≤ newOffence ∧ p.sameTitleOfCode = true ∧ p.sameNature.isEstablished = true ∧ p.lightOffence = false ∧ p.cancelledOrShouldBe = false
instance (p : PriorConviction) (d : Date) : Decidable (p.counts d) := inferInstanceAs (Decidable (_ ∧ _))

def recidivist (ps : List PriorConviction) (d : Date) : Prop := ∃ p ∈ ps, p.counts d
instance (ps : List PriorConviction) (d : Date) : Decidable (recidivist ps d) := inferInstanceAs (Decidable (∃ p ∈ ps, _))

/-- Three such convictions open the higher degree.
    [LO:1995:10 art. 66] «hubiera sido condenado ejecutoriamente, al menos, por tres delitos comprendidos en el mismo título de este Código, siempre que sean de la misma naturaleza, podrán aplicar la pena superior en grado a la prevista por la
    ley para el delito de que se trate» «salvo lo dispuesto para los tipos agravados por multirreincidencia de delitos leves» -/
def qualifiedRecidivist (ps : List PriorConviction) (d : Date) : Prop := 3 ≤ ps.countP (fun p => decide (p.counts d))
instance (ps : List PriorConviction) (d : Date) : Decidable (qualifiedRecidivist ps d) := inferInstanceAs (Decidable (_ ≤ _))

theorem recidivist_of_qualified (ps : List PriorConviction) (d : Date) (h : qualifiedRecidivist ps d) : recidivist ps d := by
  have hp : 0 < ps.countP (fun p => decide (p.counts d)) := by unfold qualifiedRecidivist at h; omega
  obtain ⟨p, hm, hd⟩ := List.countP_pos_iff.mp hp
  exact ⟨p, hm, by simpa using hd⟩

/-- No number of convictions for light offences makes a recidivist in general. The special types of repeated light theft and fraud are in `Criminal/EconomicOffences`. -/
theorem light_offences_never_count (ps : List PriorConviction) (d : Date) (h : ∀ p ∈ ps, p.lightOffence = true) : ¬ recidivist ps d := by
  intro ⟨p, hm, hc⟩; have := h p hm; have := hc.2.2.2.1; simp_all

/-! ## Several provisions for one act, and defined words -/

/-- How two provisions that fit the same act relate; not for concurrence of offences.
    [LO:1995:10 art. 8] «y no comprendidos en los artículos 73 a 77» «El precepto especial se aplicará con preferencia al general. 2.ª El precepto subsidiario se aplicará sólo en defecto del principal, ya se declare expresamente dicha
    subsidiariedad, ya sea ésta tácitamente deducible. 3.ª El precepto penal más amplio o complejo absorberá a los que castiguen las infracciones consumidas en aquél. 4.ª En defecto de los criterios anteriores, el precepto penal más
    grave excluirá los que castiguen el hecho con pena menor.» -/
inductive Relation where | firstSpecial | firstPrincipal | firstAbsorbs | secondWins | unrelated
  deriving DecidableEq, Repr

/-- `true`: the first provision is applied. Severity decides only at the end. -/
def firstApplies (r : Relation) (firstMax secondMax : Nat) : Bool :=
  match r with
  | .firstSpecial | .firstPrincipal | .firstAbsorbs => true
  | .secondWins => false
  | .unrelated => secondMax ≤ firstMax

/-- A special provision wins although it is milder. -/
theorem special_wins_though_milder : firstApplies .firstSpecial (months 6) (years 6) = true ∧ firstApplies .unrelated (months 6) (years 6) = false := by decide

/-- [LO:1995:10 art. 26] «se considera documento todo soporte material que exprese o incorpore datos, hechos o narraciones con eficacia probatoria o cualquier otro tipo de relevancia jurídica» -/
def isDocument (materialSupport statesFacts : Bool) (evidentiaryOrLegalRelevance : Finding) : Prop :=
  materialSupport = true ∧ statesFacts = true ∧ evidentiaryOrLegalRelevance.isEstablished = true
instance (a b : Bool) (f : Finding) : Decidable (isDocument a b f) := inferInstanceAs (Decidable (_ ∧ _))

/-- [LO:1995:10 art. 25] «tenga o no judicialmente modificada su capacidad de obrar, requiera de asistencia o apoyo para el ejercicio de su capacidad jurídica y para la toma de decisiones respecto de su persona, de sus derechos o
    intereses a causa de sus deficiencias intelectuales o mentales de carácter permanente» A court measure is not needed, so `_courtMeasure` changes nothing. -/
def needsSpecialProtection (needsSupport permanentMentalDeficiency : Finding) (_courtMeasure : Bool) : Prop :=
  needsSupport.isEstablished = true ∧ permanentMentalDeficiency.isEstablished = true
instance (a b : Finding) (c : Bool) : Decidable (needsSpecialProtection a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- [LO:1995:10 art. 24] «Se considerará funcionario público todo el que por disposición inmediata de la Ley o por elección o por nombramiento de autoridad competente participe en el ejercicio de funciones públicas.» -/
def isPublicOfficial (byLaw elected appointed sharesInPublicFunctions : Bool) : Bool :=
  (byLaw || elected || appointed) && sharesInPublicFunctions

/-- All answers a court needs for one participant put together: the frames of the penalty after stage, role and an incomplete exemption. -/
def participantFrames (r : Range) (attempted : Bool) (role : Role) (outsider speciallyPunished incompleteExemption : Bool) : List Range :=
  (degreesDown attempted role outsider speciallyPunished).flatMap fun d =>
    if incompleteExemption then [lowerBy (d + 1) r, lowerBy (d + 2) r] else [lowerBy d r]

theorem lowerBy_hi_le (n : Nat) (r : Range) (h : r.lo ≤ r.hi) : (lowerBy n r).hi ≤ r.hi := by
  induction n generalizing r with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have : (lower r).lo ≤ (lower r).hi ∨ r.lo ≤ 1 := by simp only [lower]; omega
    rcases this with k | k
    · exact Nat.le_trans (ih _ k) (by simp only [lower]; omega)
    · have z : ∀ m s, Range.lo s ≤ 1 → (lowerBy (m + 1) s).hi = 0 := by
        intro m; induction m with
        | zero => intro s hs; simp only [lowerBy, lower]; omega
        | succ m im => intro s hs; exact im (lower s) (by simp only [lower]; omega)
      rw [z n r k]; exact Nat.zero_le _

/-- None of these rules can raise a penalty above the frame of the law. -/
theorem participation_never_raises (r : Range) (h : r.lo ≤ r.hi) (a : Bool) (role : Role) (o s i : Bool) :
    ∀ f ∈ participantFrames r a role o s i, f.hi ≤ r.hi := by
  intro f hf
  simp only [participantFrames, List.mem_flatMap] at hf
  obtain ⟨d, _, hd⟩ := hf
  split at hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact lowerBy_hi_le _ r h
  · simp only [List.mem_singleton] at hd; subst hd; exact lowerBy_hi_le _ r h

end SpanishLaw.Criminal.Liability
