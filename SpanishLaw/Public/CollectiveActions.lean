import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Collective actions and injunctions of consumers

Who can sue for a group of consumers, how the others are called into the case, whom the judgment serves, and the action to make a trader stop (*acción de cesación*), also against general terms.

COVERS L:2000:1 11, 15, 221, 519
COVERS RDLEG:2007:1 53-56
COVERS L:1998:7 12, 16, 17, 19
LEFT OUT L:2000:1 6: other parties to a case
LEFT OUT L:2000:1 11: how a court looks at an entity on the European list
LEFT OUT L:2000:1 519: costs and appeal on the extension
LEFT OUT RDLEG:2007:1 54, 55: entities of other member states and actions abroad
LEFT OUT L:1998:7 16: consumer act that the article names
LEFT OUT L:1998:7 17: who can be sued with whom
-/

namespace SpanishLaw.Public.CollectiveActions

open SpanishLaw.Core

/-! ## Standing -/

/-- Who sues. A group of those affected must hold together the majority of them.
    [L:2000:1 art. 6] «Los grupos de consumidores o usuarios afectados por un hecho dañoso cuando los individuos que lo compongan estén determinados o sean fácilmente determinables. Para demandar en juicio será necesario que el grupo se constituya con la mayoría de los afectados.» -/
inductive Claimant where
  | injuredPerson
  | association (representativeByLaw : Bool)
  /-- Entity set up by law to protect consumers. -/
  | protectingEntity
  | group (members affected : Nat)
  | publicProsecutor
  /-- Entity on the European list. -/
  | qualifiedEntity
  /-- State, regional or local body for consumers. -/
  | consumerAuthority
  | traderAssociation
  deriving DecidableEq, Repr

/-- What is defended.
    [L:2000:1 art. 11] «Sin perjuicio de la legitimación individual de los perjudicados» «un grupo de consumidores o usuarios cuyos componentes estén perfectamente determinados o sean fácilmente determinables» «una pluralidad de consumidores o usuarios indeterminada o de difícil determinación» -/
inductive Interest where
  | own
  /-- Those harmed are known or easy to find. -/
  | collective
  /-- They cannot be told, or only with difficulty. -/
  | diffuse
  deriving DecidableEq, Repr

/-- Standing for a claim that is not an injunction.
    [L:2000:1 art. 11] «corresponde a las asociaciones de consumidores y usuarios, a las entidades legalmente constituidas que tengan por objeto la defensa o protección de éstos, así como a los propios grupos de afectados» «corresponderá exclusivamente a las asociaciones de consumidores y usuarios que, conforme a la Ley, sean representativas» «El Ministerio Fiscal
    estará legitimado para ejercitar cualquier acción en defensa de los intereses de los consumidores y usuarios.» -/
def standing : Interest → Claimant → Bool
  | .own, .injuredPerson => true
  | _, .publicProsecutor => true
  | .own, .association _ => true
  | .collective, .association _ | .collective, .protectingEntity => true
  | .collective, .group m n => decide (n < 2 * m)
  | .diffuse, .association r => r
  | _, _ => false

/-- An association that can sue for a group it can name cannot sue for one it cannot, unless it is representative. -/
theorem diffuse_is_stricter (r : Bool) : standing .collective (.association r) = true ∧ standing .diffuse (.association r) = r := by cases r <;> decide

/-- Half of those affected are not a majority. -/
theorem half_is_not_enough : standing .collective (.group 50 100) = false ∧ standing .collective (.group 51 100) = true := by decide

/-- FINDING: the article reserves diffuse interests to representative associations with the word *exclusivamente*, and a later paragraph gives the public prosecutor any action for consumers. The paragraph was added in 2014 and the word was left. -/
theorem not_so_exclusive : ∃ c : Claimant, standing .diffuse c = true ∧ ∀ r, c ≠ .association r := ⟨.publicProsecutor, rfl, by intro r; simp⟩

/-- Standing for an injunction under the consumer act on unfair terms, contracts away from business premises, distance sales, guarantees and package travel, and under the act on general terms.
    [RDLEG:2007:1 art. 54] «El Instituto Nacional del Consumo y los órganos o entidades correspondientes de las comunidades autónomas y de las corporaciones locales competentes en materia de defensa de los consumidores y usuarios.» «Las asociaciones de consumidores y usuarios que reúnan los requisitos establecidos en esta norma» «El Ministerio Fiscal.»
    [L:1998:7 art. 16] «Las asociaciones o corporaciones de empresarios, profesionales y agricultores que estatutariamente tengan encomendada la defensa de los intereses de sus miembros.» «Las Cámaras de Comercio, Industria y Navegación.» «Los colegios profesionales legalmente constituidos.» -/
def injunctionStanding (underGeneralTermsAct : Bool) : Claimant → Bool
  | .association meets => meets
  | .publicProsecutor | .qualifiedEntity | .consumerAuthority => true
  | .traderAssociation => underGeneralTermsAct
  | _ => false

/-- Injunction against any other breach of the consumer act: standing goes by the kind of interest, as in the procedure act, and the authorities and the prosecutor have it as well. The entity on the European list has it from the procedure act itself.
    [RDLEG:2007:1 art. 54] «La legitimación para el ejercicio de la acción de cesación frente al resto de conductas de empresarios contrarias a la presente norma que lesionen intereses colectivos o intereses difusos de los consumidores y usuarios, se regirá por lo dispuesto en el artículo 11, apartados 2 y 3» «Asimismo, estarán legitimados para el ejercicio de esta acción»
    [L:2000:1 art. 11] «estarán legitimadas para el ejercicio de la acción de cesación para la defensa de los intereses colectivos y de los intereses difusos» -/
def otherInjunctionStanding (i : Interest) (c : Claimant) : Bool :=
  decide (i ≠ .own) && (decide (c = .consumerAuthority ∨ c = .qualifiedEntity) || standing i c)

/-- A majority of those affected cannot ask that an unfair term be stopped, but can ask it of another breach of the same act. -/
theorem group_and_injunction : injunctionStanding false (.group 51 100) = false ∧ otherInjunctionStanding .collective (.group 51 100) = true ∧ otherInjunctionStanding .diffuse (.group 51 100) = false := by decide

/-- The single consumer is not on either list: his way is to have the term declared void in his own contract. -/
theorem single_consumer_has_no_injunction (g : Bool) (i : Interest) : injunctionStanding g .injuredPerson = false ∧ otherInjunctionStanding i .injuredPerson = false := by cases g <;> cases i <;> decide

/-! ## The others -/

/-- What the call to those harmed does to the case.
    [L:2000:1 art. 15] «se llamará al proceso a quienes tengan la condición de perjudicados» «el demandante o demandantes deberán haber comunicado previamente su propósito de presentación de la demanda a todos los interesados. En este caso, tras el llamamiento, el consumidor o usuario podrá intervenir en el proceso en cualquier momento, pero sólo podrá realizar los actos
    procesales que no hubieran precluido.» «el llamamiento suspenderá el curso del proceso por un plazo que no excederá de dos meses» «no admitiéndose la personación individual de consumidores o usuarios en un momento posterior, sin perjuicio de que éstos puedan hacer valer sus derechos o intereses conforme a lo dispuesto en los artículos 221 y 519» «Quedan exceptuados de
    lo dispuesto en los apartados anteriores los procesos iniciados mediante el ejercicio de una acción de cesación» -/
structure Call where
  needed : Bool
  noticeBeforeClaim : Bool
  /-- Most months of stay. -/
  stayMonths : Nat
  joinLater : Bool
  deriving DecidableEq, Repr

def call (i : Interest) (injunction : Bool) : Call :=
  if injunction then ⟨false, false, 0, false⟩ else match i with
    | .own => ⟨false, false, 0, false⟩
    | .collective => ⟨true, true, 0, true⟩
    | .diffuse => ⟨true, false, 2, false⟩

/-- Whoever comes late to a case on diffuse interests is shut out of it, not out of its fruits. -/
theorem late_consumer : (call .diffuse false).joinLater = false ∧ (call .collective false).joinLater = true := by decide

/-- Who can enforce the judgment. The public prosecutor can do it for all of them: [L:2000:1 art. 519] «El Ministerio Fiscal podrá instar la ejecución de la sentencia en beneficio de los consumidores y usuarios afectados.» [L:2000:1 art. 221] «la sentencia estimatoria determinará individualmente los consumidores y usuarios que, conforme a las leyes sobre su protección, han de entenderse beneficiados por la condena» «Cuando la determinación individual no sea posible, la sentencia establecerá los datos, características y requisitos necesarios»
    «Sin perjuicio de lo dispuesto en los artículos anteriores»
    [L:2000:1 art. 519] «dictará auto en el que resolverá si, según los datos, características y requisitos establecidos en la sentencia, reconoce a los solicitantes como beneficiarios de la condena. Con testimonio de este auto, los sujetos reconocidos podrán instar la ejecución.» -/
inductive Beneficiary where
  | namedInJudgment
  | recognisedByOrder
  | meetsFeaturesNotYetRecognised
  | none
  deriving DecidableEq, Repr

def canEnforce : Beneficiary → Bool
  | .namedInJudgment | .recognisedByOrder => true
  | _ => false

/-- Extending a judgment on general terms won by another consumer in one of the individual cases of art. 250.1.14: the same position, the same trader, no question of transparency or consent to be judged, terms that are the same in substance, a court with territorial competence.
    [L:2000:1 art. 519] «los efectos de una sentencia que reconozca una situación jurídica individualizada y que, de haberse dictado en primera instancia, hubiera adquirido firmeza tras haber sido recurrida ante la Audiencia Provincial, podrán extenderse a otras» «Que los interesados se encuentren en idéntica situación jurídica que los favorecidos por el fallo.» «Que se
    trate del mismo demandado, o quien le sucediera en su posición.» «Que no sea preciso realizar un control de transparencia de la cláusula ni valorar la existencia de vicios en el consentimiento del contratante.» «Que las condiciones generales de contratación tengan identidad sustancial con las conocidas en la sentencia cuyos efectos se pretenden extender.» «Que el
    órgano jurisdiccional sentenciador o competente para la ejecución de la sentencia cuyos efectos se pretende extender fuera también competente» «Esta solicitud deberá formularse en el plazo máximo de un año desde la firmeza de la sentencia» «Sin perjuicio de que se pueda optar por acudir a un procedimiento declarativo» -/
structure Extension where
  finalSince : Date
  /-- Final only after an appeal to the provincial court, or given by it. -/
  confirmedOnAppeal : Bool
  samePosition : Finding
  sameDefendant : Bool
  transparencyOrConsentAtIssue : Bool
  sameTerms : Finding
  courtCompetent : Bool
  asked : Date
  deriving DecidableEq, Repr

def Extension.granted (e : Extension) : Option Bool :=
  if !e.confirmedOnAppeal || !e.sameDefendant || e.transparencyOrConsentAtIssue || !e.courtCompetent || decide (e.finalSince.addYears 1 < e.asked) then some false
  else if e.samePosition = .denied ∨ e.sameTerms = .denied then some false
  else if e.samePosition = .established ∧ e.sameTerms = .established then some true else none

/-- A judgment that became final because nobody appealed can be used by its winner alone. -/
theorem unappealed_judgment_is_not_extended (e : Extension) (h : e.confirmedOnAppeal = false) : e.granted = some false := by simp [Extension.granted, h]

/-- Silence of the trader for ten court days counts as consent. [L:2000:1 art. 519] «se dará traslado por diez días a la parte condenada» «Si no se respondiere en plazo, se entenderá que muestra conformidad con la solicitud.» -/
def traderConsents (p : Place) (served : Date) (answered : Option Date) : Bool := match answered with
  | some d => decide (courtDaysExpiry p false served 10 < d)
  | none => true

/-! ## Injunction -/

/-- Whether an injunction can still be asked when the conduct has ended. [RDLEG:2007:1 art. 53] «La acción de cesación se dirige a obtener una sentencia que condene al demandado a cesar en la conducta y a prohibir su reiteración futura. Asimismo, la acción podrá ejercerse para prohibir la realización de una conducta cuando esta haya finalizado al tiempo de ejercitar la acción, si
    existen indicios suficientes que hagan temer su reiteración de modo inmediato.» -/
def injunctionLies (goesOn : Bool) (fearOfRepetition : Finding) : Option Bool := if goesOn then some true else fearOfRepetition.decide true false

/-- What can be joined to it. The act on general terms names only the last two; the consumer act opens all of them to any injunction, and speaks of general terms too. So for a claim under the act on general terms alone the first three stay without an answer. [RDLEG:2007:1 art. 53] «podrá acumularse siempre que se solicite la de nulidad y anulabilidad, la de incumplimiento de obligaciones, la de resolución o rescisión contractual y la de restitución de cantidades» [L:1998:7 art. 12] «la de devolución de cantidades que se hubiesen cobrado en virtud de las condiciones a que afecte la sentencia y la de
    indemnización de daños y perjuicios» -/
inductive Joined where
  | nullity
  | breach
  | termination
  | repayment
  | damages
  deriving DecidableEq, Repr

def joinable (onlyUnderGeneralTermsAct : Bool) : Joined → Option Bool
  | .repayment | .damages => some true
  | _ => if onlyUnderGeneralTermsAct then none else some true

/-- Last day of the action against general terms; `none` is without limit. Terms deposited in the register bring a limit of five years, as long as they are in use, but the action revives for five years after each final judgment in a single case.
    [RDLEG:2007:1 art. 56] «Las acciones de cesación previstas en este título son imprescriptibles, sin perjuicio de lo dispuesto en el artículo 19, apartado 2 de la Ley 7/1998»
    [L:1998:7 art. 19] «No obstante, si las condiciones generales se hubieran depositado en el Registro General de Condiciones Generales de la Contratación, dichas acciones prescribirán a los cinco años, computados a partir del día en que se hubiera practicado dicho depósito y siempre y cuando dichas condiciones generales hayan sido objeto de utilización efectiva.» «Tales
    acciones podrán ser ejercitadas en todo caso durante los cinco años siguientes a la declaración judicial firme de nulidad o no incorporación que pueda dictarse con posterioridad como consecuencia de la acción individual.» The action to have a term declared a general term never lapses: «La acción declarativa es imprescriptible.» -/
def injunctionUntil (deposited : Option Date) (used : Bool) (laterJudgment : Option Date) : Option Date :=
  match deposited, used with
  | some d, true => some (match laterJudgment with
    | some j => Date.max (d.addYears 5) (j.addYears 5)
    | none => d.addYears 5)
  | _, _ => none

theorem revival (d j : Date) : injunctionUntil (some d) true (some j) = some (Date.max (d.addYears 5) (j.addYears 5)) := rfl
theorem without_deposit_for_ever (u : Bool) (j : Option Date) : injunctionUntil none u j = none := by cases u <;> rfl

/-- Publication of the judgment or a correcting statement, at the cost of the trader. [L:2000:1 art. 221] «el Tribunal, si lo estima procedente, y con cargo al demandado, podrá acordar la publicación total o parcial de la sentencia o, cuando los efectos de la infracción puedan mantenerse a lo largo del tiempo, una declaración rectificadora» -/
def correctingStatement (effectsLast : Bool) : Bool := effectsLast

/-- Whether the action to withdraw a recommendation lies. [L:1998:7 art. 17] «procederá contra cualquier profesional que recomiende públicamente la utilización de determinadas condiciones generales que se consideren nulas o manifieste de la misma manera su voluntad de utilizarlas en el tráfico, siempre que en alguna ocasión hayan sido efectivamente utilizadas por algún predisponente» -/
def retractionLies (recommendedInPublic everUsed : Bool) : Bool := recommendedInPublic && everUsed

/-- FINDING: an injunction can be asked against the recommendation of an unfair term under the consumer act, whether or not the term was ever used; under the act on general terms the recommendation is attacked with the other action, and only if somebody has used the term.
    [RDLEG:2007:1 art. 53] «también se considera conducta contraria a esta norma en materia de cláusulas abusivas la recomendación de utilización de cláusulas abusivas» -/
theorem unused_term_two_answers : retractionLies true false = false ∧ injunctionLies true .unassessed = some true := by decide

end SpanishLaw.Public.CollectiveActions
