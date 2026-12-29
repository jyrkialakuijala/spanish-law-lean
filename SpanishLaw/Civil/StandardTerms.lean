import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Standard terms (*condiciones generales de la contratación*)

What standard terms are, when they become part of a contract, when they are void, what is left of the contract, and the actions of single persons and of
associations. Between businesses the Act has no test of unfairness; that test is only for consumers.

COVERS L:1998:7 1-24
LEFT OUT L:1998:7 11, 22, 23: the register, its entries and the duties of notaries; only the compulsory deposit is modelled
LEFT OUT L:1998:7 21: publication of the judgment at the cost of the defendant, for the court to decide
LEFT OUT L:1998:7 3: foreign law and consumers, which the consumer law governs; `applies` has the rule for other adherents, treaties apart
LEFT OUT L:1998:7 24: fines under consumer law follow that law; only the frame is modelled
The unfair terms in contracts with consumers themselves belong to the consumer law (RDLEG 1/2007).
-/

namespace SpanishLaw.Civil.StandardTerms

open SpanishLaw.Core

/-! ## What the Act covers -/

/-- [L:1998:7 art. 1] «Son condiciones generales de la contratación las cláusulas predispuestas cuya incorporación al contrato sea impuesta por una de las partes, con independencia de la autoría
    material de las mismas, de su apariencia externa, de su extensión y de cualesquiera otras circunstancias, habiendo sido redactadas con la finalidad de ser incorporadas a una pluralidad
    de contratos.» -/
structure Clause where
  predisposed : Bool
  imposedByOneParty : Bool
  writtenForManyContracts : Bool
  deriving DecidableEq, Repr

def Clause.isStandardTerm (c : Clause) : Bool := c.predisposed && c.imposedByOneParty && c.writtenForManyContracts

/-- [L:1998:7 art. 1] «El hecho de que ciertos elementos de una cláusula o que una o varias cláusulas aisladas se hayan negociado individualmente no excluirá la aplicación de esta Ley al resto del
    contrato si la apreciación global lleva a la conclusión de que se trata de un contrato de adhesión.» -/
def restStillCovered (someNegotiated : Bool) (contractOfAdhesion : Finding) : Option Bool :=
  if someNegotiated then contractOfAdhesion.decide true false else some true

inductive ContractKind where
  | ordinary
  | administrative | employment | companyFormation | familyRelations | succession
  deriving DecidableEq, Repr

inductive GoverningLaw where
  | spanish
  /-- Foreign law: whether the adherent declared his will in Spain and has his habitual residence there. -/
  | foreign (declaredInSpain residesInSpain : Bool)
  deriving DecidableEq, Repr

structure Setting where
  kind : ContractKind
  /-- The party who imposes the terms acts in his profession or business, public or private. -/
  predisponentProfessional : Bool
  /-- The terms reflect an international convention to which Spain is a party, or a general norm that is compulsory for the parties. -/
  fixedByConventionOrNorm : Bool
  law : GoverningLaw
  deriving DecidableEq, Repr

/-- [L:1998:7 art. 2] «La presente Ley será de aplicación a los contratos que contengan condiciones generales celebrados entre un profesional -predisponente- y cualquier persona física o jurídica
    -adherente.» «El adherente podrá ser también un profesional, sin necesidad de que actúe en el marco de su actividad.»
    [L:1998:7 art. 3] «se aplicará a las cláusulas de condiciones generales que formen parte de contratos sujetos a la legislación española. También se aplicará a los contratos sometidos a legislación
    extranjera cuando el adherente haya emitido su declaración negocial en territorio español y tenga en éste su residencia habitual, sin perjuicio de lo establecido en los tratados o convenios
    internacionales.»
    [L:1998:7 art. 4] «La presente Ley no se aplicará a los contratos administrativos, a los contratos de trabajo, a los de constitución de sociedades, a los que regulan relaciones familiares y a los
    contratos sucesorios. Tampoco será de aplicación esta Ley a las condiciones generales que reflejen las disposiciones o los principios de los Convenios internacionales en que el Reino de España
    sea parte, ni las que vengan reguladas específicamente por una disposición legal o administrativa de carácter general y que sean de aplicación obligatoria para los contratantes.» -/
def applies (s : Setting) : Bool :=
  s.kind == .ordinary && s.predisponentProfessional && !s.fixedByConventionOrNorm &&
    (match s.law with
      | .spanish => true
      | .foreign declared resides => declared && resides)

/-- The profession of the adherent has no place in the test: a business that signs the terms of another is covered like anybody else. An employment contract never is. -/
theorem employment_contract_not_covered (s : Setting) (h : s.kind = .employment) : applies s = false := by
  simp [applies, h]

/-! ## Incorporation -/

/-- How the contract is made. -/
inductive Channel where
  | written (signedByAll refersToTerms : Bool)
  /-- Need not be in writing and the predisponent gives a receipt. `effectivelyKnowable`: the terms were announced in a visible place where the business is done, inserted in the documents, or could in
      another way really be known when the contract was made. -/
  | receiptOnly (effectivelyKnowable : Bool)
  deriving DecidableEq, Repr

/-- How the terms are drafted, as assessed. -/
structure Drafting where
  illegible : Bool
  ambiguousOrObscure : Bool
  incomprehensible : Bool
  /-- For incomprehensible terms: expressly accepted in writing and in line with the special rules on transparency of the sector. -/
  expresslyAcceptedAndCompliant : Bool
  deriving DecidableEq, Repr

structure Incorporation where
  channel : Channel
  adherentAccepted : Bool
  toldOfTheTerms : Bool
  copyGiven : Bool
  /-- The adherent had a real opportunity to know the terms completely when he contracted. -/
  realOpportunity : Bool
  drafting : Drafting
  deriving DecidableEq, Repr

/-- [L:1998:7 art. 5] «Las condiciones generales pasarán a formar parte del contrato cuando se acepte por el adherente su incorporación al mismo y sea firmado por todos los contratantes. Todo contrato
    deberá hacer referencia a las condiciones generales incorporadas. No podrá entenderse que ha habido aceptación de la incorporación de las condiciones generales al contrato cuando el
    predisponente no haya informado expresamente al adherente acerca de su existencia y no le haya facilitado un ejemplar de las mismas.» «Cuando el contrato no deba formalizarse por escrito y el
    predisponente entregue un resguardo justificativo de la contraprestación recibida, bastará con que el predisponente anuncie las condiciones generales en un lugar visible dentro del lugar en el que
    se celebra el negocio, que las inserte en la documentación del contrato que acompaña su celebración; o que, de cualquier otra forma, garantice al adherente una posibilidad efectiva de conocer su
    existencia y contenido en el momento de la celebración.»
    Reading adopted: information and copy are both needed; read literally, «no haya informado […] y no le haya facilitado» would ask that both be missing. -/
def Incorporation.byProcedure (i : Incorporation) : Bool :=
  match i.channel with
  | .written signed refers => signed && refers && i.adherentAccepted && i.toldOfTheTerms && i.copyGiven
  | .receiptOnly knowable => knowable

/-- [L:1998:7 art. 7] «b) Las que sean ilegibles, ambiguas, oscuras e incomprensibles, salvo, en cuanto a estas últimas, que hubieren sido expresamente aceptadas por escrito por el adherente y se ajusten a
    la normativa específica que discipline en su ámbito la necesaria transparencia de las cláusulas contenidas en el contrato.» Reading adopted: each of the four defects is enough, and «estas últimas»
    are the incomprehensible ones only. -/
def Drafting.passes (d : Drafting) : Bool :=
  !d.illegible && !d.ambiguousOrObscure && (!d.incomprehensible || d.expresslyAcceptedAndCompliant)

/-- [L:1998:7 art. 7] «No quedarán incorporadas al contrato las siguientes condiciones generales: a) Las que el adherente no haya tenido oportunidad real de conocer de manera completa al tiempo de la
    celebración del contrato o cuando no hayan sido firmadas, cuando sea necesario, en los términos resultantes del artículo 5.» -/
def Incorporation.incorporated (i : Incorporation) : Bool := i.byProcedure && i.realOpportunity && i.drafting.passes

/-- A signature does not help terms that the adherent could not know, and knowledge does not help a written contract that is not signed. -/
theorem signature_and_knowledge (i : Incorporation) :
    (i.realOpportunity = false → i.incorporated = false) ∧
    (∀ r, i.channel = .written false r → i.incorporated = false) := by
  refine ⟨fun h => by simp [Incorporation.incorporated, h], fun r h => ?_⟩
  simp [Incorporation.incorporated, Incorporation.byProcedure, h]

/-- An express acceptance cures only what cannot be understood: illegible or ambiguous terms stay out even if signed one by one. -/
theorem acceptance_does_not_cure_illegible (d : Drafting) (h : d.illegible = true ∨ d.ambiguousOrObscure = true) : d.passes = false := by
  rcases h with h | h <;> simp [Drafting.passes, h]

/-! ## Interpretation -/

inductive Prevails where
  | general | particular
  deriving DecidableEq, Repr

/-- [L:1998:7 art. 6] «Cuando exista contradicción entre las condiciones generales y las condiciones particulares específicamente previstas para ese contrato, prevalecerán éstas sobre aquéllas, salvo que las
    condiciones generales resulten más beneficiosas para el adherente que las condiciones particulares.» -/
def conflict (generalBetterForAdherent : Bool) : Prevails := if generalBetterForAdherent then .general else .particular

/-- Whether an obscure term is read in favour of the adherent. [L:1998:7 art. 6] «Las dudas en la interpretación de las condiciones generales oscuras se resolverán a favor del adherente. En los contratos con
    consumidores esta norma de interpretación sólo será aplicable cuando se ejerciten acciones individuales.» The rest follows the Civil Code: «Sin perjuicio de lo establecido en el presente artículo, y en lo no
    previsto en el mismo, serán de aplicación las disposiciones del Código Civil sobre la interpretación de los contratos.» -/
def doubtFavoursAdherent (consumer collectiveAction : Bool) : Bool := !(consumer && collectiveAction)

/-- The consumer is not worse off for it: in a collective action the obscure term is attacked as it stands, instead of being saved by a kind reading. A business adherent keeps the rule in both. -/
theorem doubt_rule (c a : Bool) : doubtFavoursAdherent c a = false ↔ c = true ∧ a = true := by cases c <;> cases a <;> decide

/-! ## Nullity -/

inductive TermFate where
  | notIncorporated | void
  /-- The norm that is violated provides another effect. -/
  | otherEffect
  | valid
  deriving DecidableEq, Repr

structure TermFacts where
  incorporation : Incorporation
  adherentIsConsumer : Bool
  /-- Contradicts the Act or another mandatory or prohibitive norm to the detriment of the adherent. -/
  againstMandatoryNorm : Bool
  normHasOwnEffect : Bool
  /-- Unfair within the consumer law. -/
  unfair : Finding
  /-- Not transparent, to the detriment of the adherent. -/
  notTransparent : Finding
  deriving DecidableEq, Repr

/-- Fate of a standard term; `none` while a finding that matters is open. Towards a consumer unfairness makes the term void even where the norm that it breaks has a milder effect of its own.
    [L:1998:7 art. 8] «Serán nulas de pleno derecho las condiciones generales que contradigan en perjuicio del adherente lo dispuesto en esta Ley o en cualquier otra norma imperativa o prohibitiva, salvo que en ellas se
    establezca un efecto distinto para el caso de contravención.» «En particular, serán nulas las condiciones generales que sean abusivas, cuando el contrato se haya celebrado con un consumidor»
    [L:1998:7 art. 5] «La redacción de las cláusulas generales deberá ajustarse a los criterios de transparencia, claridad, concreción y sencillez. Las condiciones incorporadas de modo no transparente en los
    contratos en perjuicio de los consumidores serán nulas de pleno derecho.» -/
def fate (t : TermFacts) : Option TermFate :=
  if !t.incorporation.incorporated then some .notIncorporated
  else if t.againstMandatoryNorm && !t.normHasOwnEffect then some .void
  else if t.adherentIsConsumer && (t.unfair == .established || t.notTransparent == .established) then some .void
  else if t.adherentIsConsumer && !(t.unfair == .denied && t.notTransparent == .denied) then none
  else some (if t.againstMandatoryNorm then .otherEffect else .valid)

/-- The milder effect of a broken norm does not save an unfair term from nullity when the other party is a consumer. -/
theorem unfair_term_is_void_despite_milder_norm (t : TermFacts) (i : t.incorporation.incorporated = true) (c : t.adherentIsConsumer = true) (u : t.unfair = .established) :
    fate t = some .void := by simp [fate, i, c, u]

/-- Between businesses unfairness is no ground of nullity under this Act, however one-sided the term: the finding does not even enter. Late payment has a test of its own (`LatePayment`). -/
theorem unfairness_does_not_help_a_business (t : TermFacts) (h : t.adherentIsConsumer = false) (f g : Finding) :
    fate { t with unfair := f, notTransparent := g } = fate t := by
  simp [fate, h]

/-- An incorporated term that breaks a mandatory norm with no effect of its own is void for a business and for a consumer alike. -/
theorem mandatory_norm_protects_everybody (t : TermFacts) (i : t.incorporation.incorporated = true) (a : t.againstMandatoryNorm = true) (n : t.normHasOwnEffect = false) :
    fate t = some .void := by simp [fate, i, a, n]

/-- Whether an act cited by this Act still stands on a day. The consumer law of 1984, to which arts. 3, 8 and 16 send, was repealed with effect from 1 December 2007:
    [RDLEG:2007:1 art. dd-unica] «Se derogan las siguientes disposiciones» «La Ley 26/1984, de 19 de julio, General para la Defensa de los Consumidores y Usuarios.» -/
def consumerLaw1984InForce (on : Date) : Bool := decide (on < ⟨2007, 12, 1⟩)

/-- FINDING: the definition of the unfair term is a dead reference. [L:1998:7 art. 8] «entendiendo por tales en todo caso las definidas en el artículo 10 bis y disposición adicional primera de la Ley 26/1984, de 19 de
    julio, General para la Defensa de los Consumidores y Usuarios» names an act that has not been in force since 2007, and arts. 3 and 16 do the same; the Act was amended in 2010 and 2019 without repairing them. The
    definition now stands in the consumer code of 2007. -/
theorem unfair_term_reference_is_dead : consumerLaw1984InForce ⟨2007, 11, 30⟩ = true ∧ consumerLaw1984InForce ⟨2019, 6, 16⟩ = false := by decide

/-! ## What is left of the contract -/

inductive Remainder where
  /-- The contract goes on and the gap is filled by good faith, usage and law. -/
  | standsWithoutTerm
  | wholeContractVoid
  deriving DecidableEq, Repr

/-- [L:1998:7 art. 10] «La no incorporación al contrato de las cláusulas de las condiciones generales o la declaración de nulidad de las mismas no determinará la ineficacia total del contrato, si éste puede
    subsistir sin tales cláusulas, extremo sobre el que deberá pronunciarse la sentencia.» «se integrará con arreglo a lo dispuesto por el artículo 1258 del Código Civil»
    [L:1998:7 art. 9] «declarará la nulidad del propio contrato cuando la nulidad de aquellas o su no incorporación afectara a uno de los elementos esenciales del mismo en los términos del artículo 1261 del Código
    Civil» The individual action follows «las reglas generales reguladoras de la nulidad contractual». -/
def remainder (canSubsist touchesEssentialElement : Bool) : Remainder :=
  if canSubsist && !touchesEssentialElement then .standsWithoutTerm else .wholeContractVoid

/-! ## Collective actions -/

inductive Collective where
  | cessation     -- cesación
  | retraction    -- retractación
  | declaratory   -- declarativa
  deriving DecidableEq, Repr

/-- What the defendant did. -/
inductive Conduct where
  | usesVoidTerms
  /-- Publicly recommends terms held void, or says publicly that he means to use them; whether some predisponent ever really used them. -/
  | recommendsVoidTerms (everUsed : Bool)
  | usesValidTerms
  deriving DecidableEq, Repr

/-- Against whom each action lies. [L:1998:7 art. 12] «podrán interponerse, respectivamente, acciones de cesación y retractación» «La acción declarativa se dirigirá a obtener una sentencia que reconozca una cláusula como
    condición general de la contratación y ordene su inscripción»
    [L:1998:7 art. 17] «La acción de cesación procederá contra cualquier profesional que utilice condiciones generales que se reputen nulas.» «La acción de retractación procederá contra cualquier profesional que recomiende
    públicamente la utilización de determinadas condiciones generales que se consideren nulas o manifieste de la misma manera su voluntad de utilizarlas en el tráfico, siempre que en alguna ocasión hayan sido
    efectivamente utilizadas por algún predisponente.» «La acción declarativa procederá contra cualquier profesional que utilice las condiciones generales.» -/
def liesAgainst : Collective → Conduct → Bool
  | .cessation, .usesVoidTerms => true
  | .retraction, .recommendsVoidTerms everUsed => everUsed
  | .declaratory, .usesVoidTerms | .declaratory, .usesValidTerms => true
  | _, _ => false

/-- A model contract that nobody has used yet can be recommended without fear of any of the three actions. -/
theorem unused_model_is_out_of_reach (a : Collective) : liesAgainst a (.recommendsVoidTerms false) = false := by cases a <;> rfl

inductive Plaintiff where
  | businessOrProfessionalOrFarmersAssociation | chamberOfCommerce
  | consumerAssociation (meetsConsumerLaw : Bool)
  | publicConsumerBody | professionalCollege | publicProsecutor
  | listedEuropeanEntity
  | singleAdherent
  deriving DecidableEq, Repr

/-- [L:1998:7 art. 16] «Las asociaciones o corporaciones de empresarios, profesionales y agricultores que estatutariamente tengan encomendada la defensa de los intereses de sus miembros.» «Las asociaciones de
    consumidores y usuarios que reúnan los requisitos establecidos» «El Ministerio Fiscal.» «sin perjuicio de examinar si la finalidad de la misma y los intereses afectados legitiman el ejercicio de la acción» -/
def mayBringCollective : Plaintiff → Bool
  | .consumerAssociation ok => ok
  | .singleAdherent => false
  | _ => true

/-! ## Time limits of the collective actions -/

/-- What happened to the terms. -/
structure TermHistory where
  /-- Deposit in the general register, for terms that have really been used. -/
  depositedAndUsed : Option Date
  /-- Final judgment in an individual action that held the terms void or not incorporated, later than the deposit. -/
  laterIndividualJudgment : Option Date
  deriving DecidableEq, Repr

/-- Last day of the action; `none`: no limit.
    [L:1998:7 art. 19] «Las acciones colectivas de cesación y retractación son, con carácter general, imprescriptibles. 2. No obstante, si las condiciones generales se hubieran depositado en el Registro General de Condiciones
    Generales de la Contratación, dichas acciones prescribirán a los cinco años, computados a partir del día en que se hubiera practicado dicho depósito y siempre y cuando dichas condiciones generales hayan sido objeto de
    utilización efectiva. 3. Tales acciones podrán ser ejercitadas en todo caso durante los cinco años siguientes a la declaración judicial firme de nulidad o no incorporación que pueda dictarse con posterioridad como
    consecuencia de la acción individual. 4. La acción declarativa es imprescriptible.» -/
def collectiveLastDay (a : Collective) (h : TermHistory) : Option Date :=
  match a with
  | .declaratory => none
  | _ => match h.depositedAndUsed with
    | none => none
    | some d => match h.laterIndividualJudgment with
      | none => some (civilExpiry d (.years 5))
      | some j => some (Date.max (civilExpiry d (.years 5)) (civilExpiry j (.years 5)))

/-- A judgment won by one adherent can only prolong the time of the associations. -/
theorem individual_judgment_reopens (a : Collective) (d j e : Date) (h : collectiveLastDay a ⟨some d, none⟩ = some e) :
    ∃ f, collectiveLastDay a ⟨some d, some j⟩ = some f ∧ e ≤ f ∧ civilExpiry j (.years 5) ≤ f := by
  cases a <;> simp only [collectiveLastDay, Option.some.injEq, reduceCtorEq] at h
  all_goals exact ⟨_, rfl, h ▸ Date.le_max_left _ _, Date.le_max_right _ _⟩

/-- FINDING: who deposits his terms gains a time bar that who hides them never has. Terms on the register can no longer be attacked by the associations after five years, although they are still used in new contracts; undeposited
    terms can be attacked for ever. For mortgage loans, whose forms must be deposited before they are marketed ([L:1998:7 art. 11] «deberán depositarse obligatoriamente por el prestamista en el Registro antes de empezar su
    comercialización»), the bar comes with the duty. -/
theorem deposit_buys_a_time_bar :
    collectiveLastDay .cessation ⟨none, none⟩ = none ∧ collectiveLastDay .cessation ⟨some ⟨2020, 1, 15⟩, none⟩ = some ⟨2025, 1, 15⟩ := by decide

/-- Days for the voluntary opinion of the registrar before a collective action. [L:1998:7 art. 13] «podrán las partes someter la cuestión ante el Registrador de Condiciones Generales en el plazo de quince días hábiles»
    «El dictamen del Registrador no será vinculante.» -/
def registrarWorkingDays : Nat := 15

/-! ## Deposit and fine -/

/-- Whether terms must be deposited. `imposedByGovernment`: for a sector, by regulation.
    No court has annulled any part of art. 11: the note of the BOE only repeats its wording before 2019, which spoke of terms that a court had declared void.
    [L:1998:7 art. 11] «Los formularios de los préstamos y créditos hipotecarios comprendidos en el ámbito de aplicación de la Ley 5/2019, reguladora de los contratos de crédito inmobiliario, deberán depositarse
    obligatoriamente por el prestamista» «el Gobierno, a propuesta conjunta del Ministerio de Justicia y del Departamento ministerial correspondiente, podrá imponer la inscripción obligatoria en el Registro» -/
def depositCompulsory (realEstateLoanForm imposedByGovernment : Bool) : Bool := realEstateLoanForm || imposedByGovernment

/-- The frame of the fine for each contract: from once to twice its amount.
    [L:1998:7 art. 24] «La falta de inscripción de las condiciones generales de la contratación en el Registro regulado en el capítulo III cuando sea obligatoria o la persistencia en la utilización o recomendación de condiciones
    generales respecto de las que ha prosperado una acción de cesación o retractación, será sancionada con multa del tanto al duplo de la cuantía de cada contrato» -/
def fineFrame (compulsoryAndMissing persistsAfterJudgment : Bool) (contractAmount : NatCents) : Option (NatCents × NatCents) :=
  if compulsoryAndMissing || persistsAfterJudgment then some (contractAmount, 2 * contractAmount) else none

theorem fine_is_never_below_the_contract (m p : Bool) (a lo hi : Nat) (h : fineFrame m p a = some (lo, hi)) : a ≤ lo ∧ lo ≤ hi := by
  unfold fineFrame at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, by omega⟩
  · simp at h

end SpanishLaw.Civil.StandardTerms
