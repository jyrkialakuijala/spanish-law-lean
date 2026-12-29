import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Administrative sanctions: legality, proportionality, limitation, concurrence, procedure, reductions

When the administration may punish, by which rule, until when, and with which reductions for who admits or pays. The common procedure is in
`Public/AdministrativeProcedure.lean`. Tax, social, traffic and foreigners' sanctions have rules of their own.

COVERS L:2015:40 25-31
COVERS L:2015:39 62-64, 85, 89-90
COVERS L:1985:7 139-141
LEFT OUT L:2015:40 28: laws that make a person answer for not preventing the infringement of a dependant, or pay the fine of another
LEFT OUT L:2015:40 31: a sanction already imposed by a body of the European Union, which only weighs in the measure of the new one
LEFT OUT L:2015:39 62: contents of the report by a citizen and duty to give reasons for not opening a procedure
LEFT OUT L:2015:39 64: the statement of charges when the facts cannot yet be classified
LEFT OUT L:2015:39 90: damage to the administration, fixed in a separate procedure
LEFT OUT L:1985:7 140: list of the very serious infringements of ordinances
-/

namespace SpanishLaw.Public.SanctioningProcedure

open SpanishLaw.Core

/-! ## Scope and legality -/

/-- On what footing the person stands towards the administration.
    [L:2015:40 art. 25] «Las disposiciones de este Capítulo serán extensivas al ejercicio por las Administraciones Públicas de su potestad disciplinaria respecto del personal a su servicio» «Las disposiciones de
    este capítulo no serán de aplicación al ejercicio por las Administraciones Públicas de la potestad sancionadora respecto de quienes estén vinculados a ellas por relaciones
    reguladas por la legislación de contratos del sector público o por la legislación patrimonial de las Administraciones Públicas.» -/
inductive Relation where
  | citizen | staff | publicContract | publicPropertyLaw
  deriving DecidableEq, Repr

/-- Whether these principles govern. Penalties under a public contract are outside. -/
def Relation.governed : Relation → Bool
  | .citizen | .staff => true
  | .publicContract | .publicPropertyLaw => false

/-- What creates the infringement. -/
inductive Source where
  | statute
  | regulationAlone
  /-- A regulation that only specifies an infringement of a statute. -/
  | regulationSpecifying
  | analogy
  /-- An ordinance of a municipality on local relations or the use of its services and spaces; `sectorLaw`: a special law regulates the matter. -/
  | localOrdinance (sectorLaw : Bool)
  deriving DecidableEq, Repr

/-- Whether an infringement can rest on the source.
    [L:2015:40 art. 27] «Sólo constituyen infracciones administrativas las vulneraciones del ordenamiento jurídico previstas como tales infracciones por una Ley, sin perjuicio de lo dispuesto para la
    Administración Local en el Título XI de la Ley 7/1985, de 2 de abril.» «Las disposiciones reglamentarias de desarrollo podrán introducir especificaciones o graduaciones» «sin
    constituir nuevas infracciones o sanciones, ni alterar la naturaleza o límites de las que la Ley contempla» «no serán susceptibles de aplicación analógica»
    [L:1985:7 art. 139] «los entes locales podrán, en defecto de normativa sectorial específica, establecer los tipos de las infracciones e imponer sanciones por el incumplimiento de deberes, prohibiciones o
    limitaciones contenidos en las correspondientes ordenanzas»
    [L:2015:40 art. 25] «se ejercerá cuando haya sido expresamente reconocida por una norma con rango de Ley» -/
def Source.suffices : Source → Bool
  | .statute | .regulationSpecifying => true
  | .regulationAlone | .analogy => false
  | .localOrdinance sectorLaw => !sectorLaw

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Highest fine under a local ordinance, unless a law says otherwise. [L:1985:7 art. 141] «Salvo previsión legal distinta, las multas por infracción de Ordenanzas locales deberán respetar las siguientes cuantías:
    Infracciones muy graves: hasta 3.000 euros. Infracciones graves: hasta 1.500 euros. Infracciones leves: hasta 750 euros.» -/
def ordinanceMaximum (g : Gravity) (statute : Option NatCents) : NatCents :=
  statute.getD <| match g with
    | .verySerious => euros 3000
    | .serious => euros 1500
    | .minor => euros 750

/-- Whether a kind of sanction is possible at all. [L:2015:40 art. 29] «Las sanciones administrativas, sean o no de naturaleza pecuniaria, en ningún caso podrán implicar, directa o subsidiariamente, privación de libertad.» -/
def sanctionPossible (deprivesOfLiberty : Bool) : Bool := !deprivesOfLiberty

/-- Whether somebody can be punished. [L:2015:40 art. 28] «que resulten responsables de los mismos a título de dolo o culpa» An entity without personality can be punished only
    «cuando una Ley les reconozca capacidad de obrar». -/
def punishable (f : Fault) (person capacityByStatute : Bool) : Bool := f != .none && (person || capacityByStatute)

/-- No fault, no sanction. -/
theorem no_sanction_without_fault (p c : Bool) : punishable .none p c = false := rfl

/-- The fine that applies when the rule changed after the fact, `sentenceServed`: nothing of the sanction is left to serve.
    [L:2015:40 art. 26] «Serán de aplicación las disposiciones sancionadoras vigentes en el momento de producirse los hechos que constituyan infracción administrativa. 2. Las disposiciones sancionadoras producirán efecto
    retroactivo en cuanto favorezcan al presunto infractor o al infractor, tanto en lo referido a la tipificación de la infracción como a la sanción y a sus plazos de prescripción, incluso respecto de las
    sanciones pendientes de cumplimiento al entrar en vigor la nueva disposición.» `0` stands for a fact that is no infringement. -/
def applicableFine (atTheTime later : NatCents) (sentenceServed : Bool) : NatCents := if sentenceServed then atTheTime else min atTheTime later

/-- A later rule never makes the fine higher. -/
theorem later_rule_never_harms (a b : NatCents) (s : Bool) : applicableFine a b s ≤ a := by
  cases s
  · exact Nat.min_le_left a b
  · exact Nat.le_refl a

/-! ## Measure -/

/-- Earlier infringement that counts as repetition. [L:2015:40 art. 29] «La reincidencia, por comisión en el término de un año de más de una infracción de la misma naturaleza cuando así haya sido declarado por resolución firme en
    vía administrativa.» `first`, `second`: the days on which they were committed. -/
def recidivism (sameNature finalInAdministration : Bool) (first second : Date) : Bool :=
  sameNature && finalInAdministration && decide (first ≤ second) && decide (second ≤ first.addYears 1)

/-- Fine for several infringements of which one necessarily brings the others: only that of the gravest. [L:2015:40 art. 29] «Cuando de la comisión de una infracción derive necesariamente la comisión de otra u
    otras, se deberá imponer únicamente la sanción correspondiente a la infracción más grave cometida.» Reading adopted: the gravest is the one with the highest fine. -/
def fineForSeveral (necessarilyLinked : Bool) (fines : List NatCents) : NatCents := if necessarilyLinked then fines.foldr max 0 else fines.sum

theorem linked_never_dearer (l : List NatCents) : fineForSeveral true l ≤ fineForSeveral false l := by
  show l.foldr max 0 ≤ l.sum
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.foldr_cons, List.sum_cons]
    exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans ih (Nat.le_add_left _ _)⟩

/-- Whether many acts are one continuing infringement. [L:2015:40 art. 29] «la realización de una pluralidad de acciones u omisiones que infrinjan el mismo o semejantes preceptos administrativos, en ejecución de un plan preconcebido o
    aprovechando idéntica ocasión» -/
def continuing (severalActs sameOrSimilarRule onePlanOrOccasion : Bool) : Bool := severalActs && sameOrSimilarRule && onePlanOrOccasion

/-- Whether a second sanction is barred. [L:2015:40 art. 31] «No podrán sancionarse los hechos que lo hayan sido penal o administrativamente, en los casos en que se aprecie identidad del sujeto, hecho y fundamento.» -/
def barredBySanction (alreadyPunished sameSubject sameFact sameGround : Bool) : Bool := alreadyPunished && sameSubject && sameFact && sameGround

/-- A company and its director, punished for one fact, are two subjects: the bar does not reach the second. -/
theorem other_subject_not_barred (a f g : Bool) : barredBySanction a false f g = false := by cases a <;> rfl

/-- Who answers for a duty that several have together. [L:2015:40 art. 28] «responderán de forma solidaria de las infracciones que, en su caso, se cometan y de las sanciones que se impongan. No obstante, cuando la sanción sea
    pecuniaria y sea posible se individualizará en la resolución en función del grado de participación de cada responsable.» -/
def jointAndSeveral (statutoryDutyOfSeveral pecuniary divisible : Bool) : Bool := statutoryDutyOfSeveral && !(pecuniary && divisible)

/-! ## Limitation -/

/-- Time after which the infringement can no longer be prosecuted. `own`: the time set by the law of the matter.
    [L:2015:40 art. 30] «Las infracciones y sanciones prescribirán según lo dispuesto en las leyes que las establezcan. Si éstas no fijan plazos de prescripción, las infracciones muy graves prescribirán a los tres años, las graves a los dos
    años y las leves a los seis meses» -/
def Gravity.infringementSpan (g : Gravity) (own : Option Span) : Span :=
  own.getD <| match g with
    | .verySerious => .years 3
    | .serious => .years 2
    | .minor => .months 6

/-- Time after which the sanction can no longer be enforced. [L:2015:40 art. 30] «las sanciones impuestas por faltas muy graves prescribirán a los tres años, las impuestas por faltas graves a los dos años y las impuestas por faltas leves al
    año» -/
def Gravity.sanctionSpan (g : Gravity) (own : Option Span) : Span :=
  own.getD <| match g with
    | .verySerious => .years 3
    | .serious => .years 2
    | .minor => .years 1

/-- Only for minor infringements the two times differ: six months to open, a year to enforce. -/
theorem spans_differ_only_for_minor (g : Gravity) : Gravity.infringementSpan g none = Gravity.sanctionSpan g none ↔ g ≠ .minor := by
  cases g <;> decide

/-- What happened to a running limitation. -/
structure Course where
  /-- For an infringement the day it was committed, or the end of a continuing or permanent one; for a sanction the day from which it was enforceable or the time to attack it had passed. -/
  start : Date
  /-- The person learned of the opening of the procedure (of sanction or of enforcement) and it has not lapsed. -/
  interrupted : Option Date
  /-- First day of a standstill through no fault of the person that lasted longer than a month; a shorter one is entered as `none`. -/
  standstill : Option Date
  deriving DecidableEq, Repr

/-- Last day before limitation, seen from now; `none`: it does not run. After a standstill of more than a month it starts anew; reading adopted: from the end of that month.
    [L:2015:40 art. 30] «El plazo de prescripción de las infracciones comenzará a contarse desde el día en que la infracción se hubiera cometido. En el caso de infracciones continuadas o permanentes, el plazo comenzará a correr desde que finalizó la
    conducta infractora. Interrumpirá la prescripción la iniciación, con conocimiento del interesado, de un procedimiento administrativo de naturaleza sancionadora, reiniciándose el plazo de
    prescripción si el expediente sancionador estuviera paralizado durante más de un mes por causa no imputable al presunto responsable.»
    [L:2015:39 art. 95] «los procedimientos caducados no interrumpirán el plazo de prescripción» -/
def Course.lastDay (c : Course) (s : Span) : Option Date :=
  match c.interrupted with
  | none => some (civilExpiry c.start s)
  | some i => if civilExpiry c.start s < i then some (civilExpiry c.start s)
    else match c.standstill with
      | none => none
      | some h => some (civilExpiry (h.addMonths 1) s)

def Course.limited (c : Course) (s : Span) (today : Date) : Bool :=
  match c.lastDay s with
  | none => false
  | some l => decide (l < today)

/-- A procedure opened after the time does not revive the infringement. -/
theorem opening_too_late (c : Course) (s : Span) (i t : Date) (h : c.interrupted = some i) (k : civilExpiry c.start s < i) (l : i ≤ t) :
    c.limited s t = true := by
  have : civilExpiry c.start s < t := Date.lt_of_lt_of_le k l
  simp [Course.limited, Course.lastDay, h, k, this]

/-- A minor infringement of 10 January 2026: the agreement to open signed on 8 July but notified on 14 July is too late, for only the knowledge of the person interrupts. -/
theorem knowledge_counts : Course.limited ⟨⟨2026, 1, 10⟩, some ⟨2026, 7, 14⟩, none⟩ (Gravity.infringementSpan .minor none) ⟨2026, 7, 14⟩ = true ∧
    Course.limited ⟨⟨2026, 1, 10⟩, some ⟨2026, 7, 8⟩, none⟩ (Gravity.infringementSpan .minor none) ⟨2026, 7, 14⟩ = false := by decide

/-- Day after which the limitation of a sanction runs. `appealTimeEnd`: end of the time to attack it; `appealFiled`: a hierarchical appeal was filed on that day and got no answer: three months of art. 122.
    [L:2015:40 art. 30] «El plazo de prescripción de las sanciones comenzará a contarse desde el día siguiente a aquel en que sea ejecutable la resolución por la que se impone la sanción o haya transcurrido el plazo para recurrirla.» «En el caso de
    desestimación presunta del recurso de alzada interpuesto contra la resolución por la que se impone la sanción, el plazo de prescripción de la sanción comenzará a contarse desde el día siguiente a aquel
    en que finalice el plazo legalmente previsto para la resolución de dicho recurso.» -/
def sanctionRunsAfter (p : Place) (appealTimeEnd : Date) (appealFiled : Option Date) : Date :=
  match appealFiled with
  | none => appealTimeEnd
  | some f => adminExpiry p f (.months 3)

/-! ## Procedure -/

/-- What must be right for a sanction. [L:2015:39 art. 63] «se iniciarán siempre de oficio por acuerdo del órgano competente y establecerán la debida separación entre la fase instructora y la sancionadora, que se encomendará a órganos distintos» «En ningún caso se
    podrá imponer una sanción sin que se haya tramitado el oportuno procedimiento. 3. No se podrán iniciar nuevos procedimientos de carácter sancionador por hechos o conductas tipificadas como infracciones en cuya
    comisión el infractor persista de forma continuada, en tanto no haya recaído una primera resolución sancionadora, con carácter ejecutivo.» -/
structure Conduct where
  procedureFollowed : Bool
  openedByCompetentBody : Bool
  investigatorIsNotDecider : Bool
  /-- An earlier procedure on the same continuing conduct has no enforceable decision yet. -/
  earlierStillOpen : Bool
  proposalNotified : Bool
  deriving DecidableEq, Repr

/-- `openingAsProposal`: the person made no statement in time, and the opening agreement held a precise view of the liability.
    [L:2015:39 art. 64] «en caso de no efectuar alegaciones en el plazo previsto sobre el contenido del acuerdo de iniciación, éste podrá ser considerado propuesta de resolución cuando contenga un pronunciamiento preciso acerca de la
    responsabilidad imputada»
    [L:2015:39 art. 89] «el órgano instructor formulará una propuesta de resolución que deberá ser notificada a los interesados» -/
def Conduct.regular (c : Conduct) (openingAsProposal : Bool) : Bool :=
  c.procedureFollowed && c.openedByCompetentBody && c.investigatorIsNotDecider && !c.earlierStillOpen && (c.proposalNotified || openingAsProposal)

theorem one_body_cannot_do_both (c : Conduct) (o : Bool) (h : c.investigatorIsNotDecider = false) : c.regular o = false := by simp [Conduct.regular, h]

/-- What the agreement to open must say. [L:2015:39 art. 64] «a) Identificación de la persona o personas presuntamente responsables. b) Los hechos que motivan la incoación del procedimiento, su posible calificación y las sanciones que pudieran corresponder, sin
    perjuicio de lo que resulte de la instrucción. c) Identificación del instructor y, en su caso, Secretario del procedimiento, con expresa indicación del régimen de recusación de los mismos. d) Órgano competente para la
    resolución del procedimiento y norma que le atribuya tal competencia, indicando la posibilidad de que el presunto responsable pueda reconocer voluntariamente su responsabilidad, con los efectos previstos en
    el artículo 85. e) Medidas de carácter provisional que se hayan acordado por el órgano competente para iniciar el procedimiento sancionador, sin perjuicio de las que se puedan adoptar durante el mismo de conformidad
    con el artículo 56. f) Indicación del derecho a formular alegaciones y a la audiencia en el procedimiento y de los plazos para su ejercicio» -/
structure Opening where
  persons : Bool
  factsAndSanctions : Bool
  investigator : Bool
  deciderAndReductions : Bool
  /-- Names the provisional measures; also true if none were taken. -/
  measures : Bool
  rightToBeHeard : Bool
  deriving DecidableEq, Repr

def Opening.complete (o : Opening) : Bool :=
  o.persons && o.factsAndSanctions && o.investigator && o.deciderAndReductions && o.measures && o.rightToBeHeard

/-- Whether the final decision may go beyond the proposal. `newHearing`: the person had fifteen working days on the graver view.
    [L:2015:39 art. 90] «En la resolución no se podrán aceptar hechos distintos de los determinados en el curso del procedimiento, con independencia de su diferente valoración jurídica. No obstante, cuando el órgano competente para resolver considere que la
    infracción o la sanción revisten mayor gravedad que la determinada en la propuesta de resolución, se notificará al inculpado para que aporte cuantas alegaciones estime convenientes en el plazo de quince días.» -/
def decisionWithin (newFacts graver newHearing : Bool) : Bool := !newFacts && (!graver || newHearing)

/-- New facts cannot be cured by a hearing at the end. -/
theorem new_facts_never (g h : Bool) : decisionWithin true g h = false := by cases g <;> cases h <;> rfl

/-- Whether the sanction can be enforced. [L:2015:39 art. 90] «será ejecutiva cuando no quepa contra ella ningún recurso ordinario en vía administrativa» «Cuando la resolución sea ejecutiva, se podrá suspender cautelarmente, si el interesado manifiesta a la Administración su
    intención de interponer recurso contencioso-administrativo contra la resolución firme en vía administrativa.» -/
def enforceable (ordinaryAppealPossible suspendedForCourt : Bool) : Bool := !ordinaryAppealPossible && !suspendedForCourt

/-- Grounds on which the investigator closes the file without a proposal.
    [L:2015:39 art. 89] «a) La inexistencia de los hechos que pudieran constituir la infracción. b) Cuando los hechos no resulten acreditados. c) Cuando los hechos probados no constituyan, de modo manifiesto, infracción administrativa. d) Cuando no exista o no
    se haya podido identificar a la persona o personas responsables o bien aparezcan exentos de responsabilidad. e) Cuando se concluyera, en cualquier momento, que ha prescrito la infracción.» -/
inductive Closure where
  | noFacts | notProved | noInfringement | nobodyResponsible | limited
  deriving DecidableEq, Repr

/-! ## Reductions and leniency -/

/-- What the person did before the decision. -/
structure Early where
  admits : Bool
  pays : Bool
  /-- Gave up every action or appeal within the administration against the sanction. -/
  waivesAdministrativeAppeals : Bool
  deriving DecidableEq, Repr

/-- Rate of the reduction in basis points of the fine proposed. `rate`: the rate of each reduction, 20 % unless a regulation gives more.
    [L:2015:39 art. 85] «En ambos casos, cuando la sanción tenga únicamente carácter pecuniario, el órgano competente para resolver el procedimiento aplicará reducciones de, al menos, el 20 % sobre el importe de la sanción propuesta, siendo éstos acumulables entre sí. Las
    citadas reducciones, deberán estar determinadas en la notificación de iniciación del procedimiento y su efectividad estará condicionada al desistimiento o renuncia de cualquier acción o recurso en vía administrativa contra la
    sanción. El porcentaje de reducción previsto en este apartado podrá ser incrementado reglamentariamente.»
    Reading adopted: accumulated means added, both on the proposed amount. -/
def reductionBps (onlyPecuniary : Bool) (rate : BasisPoints) (e : Early) : BasisPoints :=
  if onlyPecuniary && e.waivesAdministrativeAppeals then
    min 10000 ((if e.admits then rate else 0) + (if e.pays then rate else 0))
  else 0

/-- What is left to pay. Cents are cut in favour of the person, since the reduction is a minimum. -/
def reducedFine (proposed : NatCents) (bps : BasisPoints) : NatCents := applyBpsFloor proposed (10000 - bps)

/-- Lowest lawful rate. -/
def legalRate : BasisPoints := 2000

/-- Admission and payment of a fine of 1,000 € leave 600 €, one of the two 800 €. -/
theorem thousand_euro_case :
    reducedFine (euros 1000) (reductionBps true legalRate ⟨true, true, true⟩) = euros 600 ∧
    reducedFine (euros 1000) (reductionBps true legalRate ⟨false, true, true⟩) = euros 800 ∧
    reducedFine (euros 1000) (reductionBps true legalRate ⟨true, true, false⟩) = euros 1000 := by decide

/-- A reduction never raises the fine. -/
theorem reduced_never_more (a : NatCents) (b : BasisPoints) : reducedFine a b ≤ a := applyBpsFloor_le_self a (Nat.sub_le _ _)

/-- Whether the rate offered for each reduction is lawful. `byRegulation`: a higher rate set by regulation; one below 20 % changes nothing. `none`: the offer is higher than the rate that the law or the
    regulation gives. [L:2015:39 art. 85] «reducciones de, al menos, el 20 %» speaks for its lawfulness, «podrá ser incrementado reglamentariamente» against it, and the article does not decide. -/
def offeredRateLawful (rate : BasisPoints) (byRegulation : Option BasisPoints) : Option Bool :=
  let due := max legalRate (byRegulation.getD legalRate)
  if rate < due then some false else if rate = due then some true else none

theorem offered_rates : offeredRateLawful 1500 none = some false ∧ offeredRateLawful 1500 (some 1000) = some false ∧ offeredRateLawful 2000 none = some true ∧
    offeredRateLawful 3000 none = none ∧ offeredRateLawful 3000 (some 3000) = some true := by decide

/-- What voluntary payment before the decision does. [L:2015:39 art. 85] «el pago voluntario por el presunto responsable, en cualquier momento anterior a la resolución, implicará la terminación del procedimiento, salvo en lo relativo a la reposición de la situación alterada o a la
    determinación de la indemnización por los daños y perjuicios causados por la comisión de la infracción»
    [L:2015:40 art. 28] «serán compatibles con la exigencia al infractor de la reposición de la situación alterada por el mismo a su estado originario, así como con la indemnización por los daños y perjuicios causados»
    `otherSanctionExcluded`: a sanction that is not a fine was possible and it is shown that it is out of place. -/
def paymentEnds (onlyPecuniary otherSanctionExcluded beforeDecision : Bool) : Bool := (onlyPecuniary || otherSanctionExcluded) && beforeDecision

/-- An accomplice who reports first. -/
structure Leniency where
  tookPart : Bool
  otherOffenders : Bool
  first : Bool
  authorityHadEnough : Bool
  repairs : Bool
  /-- Gives evidence of significant added value. -/
  addsEvidence : Bool
  stops : Bool
  destroyedEvidence : Bool
  deriving DecidableEq, Repr

inductive Relief where
  | exempt | reduced | none
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 62] «Cuando el denunciante haya participado en la comisión de una infracción de esta naturaleza y existan otros infractores, el órgano competente para resolver el procedimiento deberá eximir al denunciante del pago de la multa que le correspondería u
    otro tipo de sanción de carácter no pecuniario, cuando sea el primero en aportar elementos de prueba que permitan iniciar el procedimiento o comprobar la infracción, siempre y cuando en el momento de aportarse aquellos no se
    disponga de elementos suficientes para ordenar la misma y se repare el perjuicio causado. Asimismo, el órgano competente para resolver deberá reducir el importe del pago de la multa» «cuando no cumpliéndose
    alguna de las condiciones anteriores, el denunciante facilite elementos de prueba que aporten un valor añadido significativo» «En ambos casos será necesario que el denunciante cese en la participación de la infracción y no haya
    destruido elementos de prueba relacionados con el objeto de la denuncia.» «una infracción de esta naturaleza» are those that harm the property of the administration, by the paragraph before. Whether
    the paragraph reaches further is a reading not taken here. -/
def Leniency.relief (l : Leniency) (harmsPublicProperty : Bool) : Relief :=
  if !(harmsPublicProperty && l.tookPart && l.otherOffenders && l.stops && !l.destroyedEvidence) then .none
  else if l.first && !l.authorityHadEnough && l.repairs then .exempt
  else if l.addsEvidence then .reduced
  else .none

/-- Who goes on with the infringement gets nothing, though first to report it. -/
theorem no_relief_for_who_goes_on (l : Leniency) (b : Bool) (h : l.stops = false) : l.relief b = .none := by simp [Leniency.relief, h]

end SpanishLaw.Public.SanctioningProcedure
