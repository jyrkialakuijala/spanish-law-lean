import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Unfair competition

Ley 3/1991: which conduct in the market is unfair (*desleal*), towards competitors and towards consumers, who may sue for what, and until when.

COVERS L:1991:3 2-35
COVERS L:1991:3 38-39
COVERS RDLEG:2007:1 56
LEFT OUT L:1991:3 4: the act once had two articles 4; the one on effects in the Spanish market was repealed, only the general clause is in force
LEFT OUT L:1991:3 4: practices aimed at vulnerable groups are judged by the average member of the group
LEFT OUT L:1991:3 5: goods of the same name but different composition in several Member States
LEFT OUT L:1991:3 8: signs by which harassment, coercion and undue influence are recognized
LEFT OUT L:1991:3 13: trade secrets, see `TradeSecrets.lean`
LEFT OUT L:1991:3 19: relation of the two groups of practices to the consumer code
LEFT OUT L:1991:3 28, 29: conduct that is a crime; objection to calls
LEFT OUT L:1991:3 32: publication of the judgment
LEFT OUT L:1991:3 37: how codes of conduct are made
LEFT OUT RDLEG:2007:1 56: general conditions entered in the register
LEFT OUT L:1991:3 33: standing of foreign bodies
LEFT OUT L:1991:3 34: damages and enrichment for acts of workers and helpers, which follow civil law
-/

namespace SpanishLaw.Business.UnfairCompetition

open SpanishLaw.Core

/-- The act needs a market conduct with a competitive aim, not that the two sides compete. [L:1991:3 art. 2] «siempre que se realicen en el mercado y con fines concurrenciales» «Se presume la finalidad concurrencial del acto cuando, por las circunstancias en que se realice, se revele objetivamente idóneo para promover o asegurar la difusión en el mercado de las prestaciones propias o de un tercero.»
    [L:1991:3 art. 3] «no podrá supeditarse a la existencia de una relación de competencia entre el sujeto activo y el sujeto pasivo» -/
def governed (inMarket competitiveAimProved fitToPromoteSales presumptionRebutted : Bool) (_competitors : Bool) : Bool := inMarket && (competitiveAimProved || (fitToPromoteSales && !presumptionRebutted))

private def allMet (fs : List Finding) : Option Bool :=
  if fs.any (· = .denied) then some false else if fs.all (·.isEstablished) then some true else none

/-! ## Acts towards the market -/

/-- The general clause. [L:1991:3 art. 4] «Se reputa desleal todo comportamiento que resulte objetivamente contrario a las exigencias de la buena fe.» Towards consumers it needs conduct against professional diligence that can distort their decisions: «que distorsione o pueda distorsionar de manera significativa el comportamiento económico del consumidor medio» -/
def generalClause (towardsConsumers : Bool) (againstGoodFaith againstDiligence distorts : Finding) : Option Bool :=
  if towardsConsumers then allMet [againstDiligence, distorts] else againstGoodFaith.decide true false

/-- Deception by statement or by silence. [L:1991:3 art. 5] «cualquier conducta que contenga información falsa o información que, aun siendo veraz, por su contenido o presentación induzca o pueda inducir a error a los destinatarios, siendo susceptible de alterar su comportamiento económico, siempre que incida sobre alguno de los siguientes aspectos» [L:1991:3 art. 7] «la omisión u ocultación de la información necesaria para que el destinatario adopte o pueda adoptar una decisión
    relativa a su comportamiento económico con el debido conocimiento de causa» -/
def misleading (falseOrMisleading onListedAspect canAlterDecision : Finding) : Option Bool := allMet [falseOrMisleading, onListedAspect, canAlterDecision]
def misleadingOmission (informationNecessary omittedOrUnclear : Finding) : Option Bool := allMet [informationNecessary, omittedOrUnclear]

/-- Breach of a code of conduct to which the trader says he is bound. [L:1991:3 art. 5] «siempre que el compromiso sea firme y pueda ser verificado, y, en su contexto fáctico, esta conducta sea susceptible de distorsionar de manera significativa el comportamiento económico de sus destinatarios» -/
def codeBreachUnfair (claimsToBeBound commitmentBroken firmAndVerifiable : Bool) (canDistort : Finding) : Option Bool :=
  if claimsToBeBound && commitmentBroken && firmAndVerifiable then canDistort.decide true false else some false

/-- Aggressive conduct, towards anybody. [L:1991:3 art. 8] «sea susceptible de mermar de manera significativa, mediante acoso, coacción, incluido el uso de la fuerza, o influencia indebida, la libertad de elección o conducta del destinatario» «la utilización de una posición de poder en relación con el destinatario de la práctica para ejercer presión, incluso sin usar fuerza física ni amenazar con su uso» -/
def aggressive (harassmentCoercionOrUndueInfluence impairsFreedom canAffectDecision : Finding) : Option Bool := allMet [harassmentCoercionOrUndueInfluence, impairsFreedom, canAffectDecision]

/-- True statements can deceive too. -/
theorem true_but_misleading : misleading .established .established .established = some true := by decide

/-- Confusion with another's business or goods; the risk that consumers think of a connection is enough. [L:1991:3 art. 6] «El riesgo de asociación por parte de los consumidores respecto de la procedencia de la prestación es suficiente para fundamentar la deslealtad de una práctica.» -/
def confusion (riskOfConfusion riskOfAssociation : Bool) : Bool := riskOfConfusion || riskOfAssociation

/-- Running down another. [L:1991:3 art. 9] «sean aptas para menoscabar su crédito en el mercado, a no ser que sean exactas, verdaderas y pertinentes» «no se estiman pertinentes las manifestaciones que tengan por objeto la nacionalidad, las creencias o ideología, la vida privada o cualesquiera otras circunstancias estrictamente personales del afectado» -/
def denigration (harmsCredit exact true_ pertinent personalMatter : Bool) : Bool := harmsCredit && !(exact && true_ && pertinent && !personalMatter)

/-- The truth about the private life of a competitor is still unfair. -/
theorem truth_about_private_life : denigration true true true true true = true := rfl

/-- Comparative advertising. [L:1991:3 art. 10] «estará permitida si cumple los siguientes requisitos» «la misma finalidad o satisfacer las mismas necesidades» «de modo objetivo entre una o más características esenciales, pertinentes, verificables y representativas de los bienes o servicios, entre las cuales podrá incluirse el precio» «No podrán presentarse bienes o servicios como imitaciones o réplicas de otros a los que se aplique una marca o nombre comercial protegido.» With a protected designation of origin only
    goods of the same designation can be compared. -/
structure Comparison where
  samePurpose : Bool
  objectiveAndVerifiable : Bool
  protectedDesignation : Bool
  sameDesignation : Bool
  presentsAsImitation : Bool
  misleadsDenigratesOrExploits : Bool
  deriving DecidableEq, Repr

def Comparison.allowed (c : Comparison) : Bool :=
  c.samePurpose && c.objectiveAndVerifiable && (!c.protectedDesignation || c.sameDesignation) && !c.presentsAsImitation && !c.misleadsDenigratesOrExploits

/-- Imitation is free, with exceptions. [L:1991:3 art. 11] «La imitación de prestaciones e iniciativas empresariales o profesionales ajenas es libre, salvo que estén amparadas por un derecho de exclusiva reconocido por la ley.» «No obstante, la imitación de prestaciones de un tercero se reputará desleal cuando resulte idónea para generar la asociación por parte de los consumidores respecto a la prestación o comporte un aprovechamiento indebido de la reputación o el esfuerzo ajeno.» «La inevitabilidad de los indicados riesgos de asociación o
    de aprovechamiento de la reputación ajena excluye la deslealtad de la práctica.» Systematic imitation to keep a competitor out is unfair as well: «exceda de lo que, según las circunstancias, pueda reputarse una respuesta natural del mercado» Exclusive rights are protected by their own acts. -/
def imitationUnfair (association exploitsReputationOrEffort unavoidable systematicToBlock : Bool) : Bool := ((association || exploitsReputationOrEffort) && !unavoidable) || systematicToBlock

theorem copying_alone_is_free : imitationUnfair false false false false = false := rfl

/-- Undue advantage from the reputation of another. The use of his signs, or of a false designation of origin, with an honest addition is named as a case of it. [L:1991:3 art. 12] «Se considera desleal el aprovechamiento indebido, en beneficio propio o ajeno, de las ventajas de la reputación industrial, comercial o profesional adquirida por otro en el mercado.» «el empleo de signos distintivos ajenos o de denominaciones de origen falsas acompañados de la indicación acerca de la verdadera procedencia del producto o de expresiones tales como «modelos», «sistema», «tipo», «clase» y similares»
    Whether another use of a sign is undue, such as naming the goods for which a spare part is made, is left to the assessment. -/
def exploitsReputation (undueAdvantage : Finding) (signForOwnGoodsWithTrueOriginOrLikeWords : Bool) : Option Bool :=
  if signForOwnGoodsWithTrueOriginOrLikeWords then some true else undueAdvantage.decide true false

/-- "Type X, made by us" is still unfair: the honest addition does not save it. -/
theorem honest_addition_no_defence (f : Finding) : exploitsReputation f true = some true := rfl

/-- Winning over workers, suppliers or customers of a competitor. -/
inductive Inducement where
  /-- To break the basic duties of a contract. -/
  | toBreach
  /-- To end the contract in the regular way, or taking advantage of a breach by another. -/
  | toRegularEnd (knownBreachOrContract aimsAtSecrets deceitOrEliminationOrLike : Bool)
  deriving DecidableEq, Repr

/-- [L:1991:3 art. 14] «Se considera desleal la inducción a trabajadores, proveedores, clientes y demás obligados, a infringir los deberes contractuales básicos que han contraído con los competidores.» «sólo se reputará desleal cuando, siendo conocida, tenga por objeto la difusión o explotación de un secreto industrial o empresarial o vaya acompañada de circunstancias tales como el engaño, la intención de eliminar a un competidor del mercado u otras análogas» -/
def Inducement.unfair : Inducement → Bool
  | .toBreach => true
  | .toRegularEnd known secrets bad => known && (secrets || bad)

/-- Hiring away staff who give proper notice is allowed. -/
theorem poaching_allowed (k : Bool) : (Inducement.toRegularEnd k false false).unfair = false := by cases k <;> rfl

/-- Breaking the law. [L:1991:3 art. 15] «Se considera desleal prevalerse en el mercado de una ventaja competitiva adquirida mediante la infracción de las leyes. La ventaja ha de ser significativa.» «la simple infracción de normas jurídicas que tengan por objeto la regulación de la actividad concurrencial» «el incumplimiento reiterado de las normas de lucha contra la morosidad en las operaciones comerciales» Employing foreigners without a permit is unfair too. -/
def breachOfLaw (significantAdvantage ruleOnCompetition foreignersWithoutPermit repeatedLatePayment : Bool) : Bool := significantAdvantage || ruleOnCompetition || foreignersWithoutPermit || repeatedLatePayment

/-- Economic dependence. [L:1991:3 art. 16] «la explotación por parte de una empresa de la situación de dependencia económica en que puedan encontrarse sus empresas clientes o proveedores que no dispongan de alternativa equivalente para el ejercicio de su actividad» «Esta situación se presumirá cuando un proveedor, además de los descuentos o condiciones habituales, deba conceder a su cliente de forma regular otras ventajas adicionales que no se conceden a compradores similares.» -/
def exploitsDependence (noEquivalentAlternative regularExtraAdvantages exploited contraryProved : Bool) : Bool :=
  (noEquivalentAlternative || (regularExtraAdvantages && !contraryProved)) && exploited

/-- Breaking off an established business relation, also in part. `noticeGiven`: day of a written and precise notice.
    [L:1991:3 art. 16] «La ruptura, aunque sea de forma parcial, de una relación comercial establecida sin que haya existido preaviso escrito y preciso con una antelación mínima de seis meses, salvo que se deba a incumplimientos graves de las condiciones pactadas o en caso de fuerza mayor.»
    Reading adopted: the case stands by itself (*Tendrá asimismo la consideración de desleal*), dependence is not asked for. -/
def ruptureUnfair (noticeGiven : Option Date) (broken : Date) (seriousBreach forceMajeure : Bool) : Bool :=
  !seriousBreach && !forceMajeure && (match noticeGiven with | some n => decide (broken < civilExpiry n (.months 6)) | none => true)

theorem rupture_examples :
    ruptureUnfair (some ⟨2026, 1, 10⟩) ⟨2026, 7, 10⟩ false false = false ∧ ruptureUnfair (some ⟨2026, 1, 10⟩) ⟨2026, 7, 9⟩ false false = true ∧ ruptureUnfair none ⟨2026, 7, 10⟩ true false = false := by decide

/-- Terms got out of the other side under threat of breaking off, beyond the supply contract. [L:1991:3 art. 16] «La obtención, bajo la amenaza de ruptura de las relaciones comerciales, de precios, condiciones de pago, modalidades de venta, pago de cargos adicionales y otras condiciones de cooperación comercial no recogidas en el contrato de suministro que se tenga pactado.» -/
def extortedTermsUnfair (obtained underThreatOfRupture inSupplyContract : Bool) : Bool := obtained && underThreatOfRupture && !inSupplyContract

/-- Selling below cost. [L:1991:3 art. 17] «Salvo disposición contraria de las leyes o de los reglamentos, la fijación de precios es libre.» «No obstante, la venta realizada bajo coste, o bajo precio de adquisición, se reputará desleal en los siguientes casos» The retail act adds a fourth case for shops, false information on the price, see `Retail.lean`. -/
def belowCostUnfair (belowCost : Bool) (misleadsOnOtherPrices discreditsAnother eliminatesCompetitor : Finding) : Option Bool :=
  if !belowCost then some false
  else if misleadsOnOtherPrices.isEstablished || discreditsAnother.isEstablished || eliminatesCompetitor.isEstablished then some true
  else if [misleadsOnOtherPrices, discreditsAnother, eliminatesCompetitor].all (· = .denied) then some false else none

/-- Discrimination between consumers. [L:1991:3 art. 16] «El tratamiento discriminatorio del consumidor en materia de precios y demás condiciones de venta se reputará desleal, a no ser que medie causa justificada.» -/
def priceDiscriminationUnfair (treatedDifferently justified : Bool) : Bool := treatedDifferently && !justified

/-! ## Practices towards consumers that are always unfair -/

/-- The black list of arts. 21 to 31. Each is described so that it is the forbidden practice itself. -/
inductive BlackListed where
  | falseSealOrCode | baitWithoutStock | baitAndSwitch | falseClosingDown | prizeNotGiven
  /-- Impression that a prize is won, though there is none or it costs money. -/
  | falseImpressionOfPrize
  /-- "Free" though something must be paid beyond the unavoidable cost of answering, collecting or delivery. -/
  | falselyFree
  | falseLegality | helpsToWinGames | falseCure | afterSalesLanguageUndisclosed | falseAfterSalesAbroad
  | falseDangerToSafety | falseMarketInformation
  | falselyLimitedTime | pyramidScheme | confusionWithOtherMaker
  /-- Paid promotion in media or social networks not marked as advertising. -/
  | hiddenAdvertising
  | paidSearchRankingUndisclosed
  /-- Rights given by law shown as a special feature of the offer. -/
  | legalRightsAsFeature
  | invoiceForUnorderedGoods | traderPosingAsConsumer | ticketsByBots | reviewsNotChecked | falseReviews
  /-- Offer personalised by automated decision without telling the parameters; on the list since 28 December 2025. -/
  | personalisedOfferUndisclosed
  | cannotLeavePremises | ignoresRequestToLeaveHome | persistentUnwantedCalls | appealToChildren | paymentForUnsolicitedGoods | jobInDanger
  /-- Insurer who asks for needless documents or systematically does not answer. -/
  | insurerObstructs
  /-- Unasked visits or trips against the restrictions made under art. 19.7 of the consumer code. -/
  | unlawfulVisitsOrTrips
  deriving DecidableEq, Repr

inductive Kind where
  | misleading | aggressive
  deriving DecidableEq, Repr

/-- [L:1991:3 art. 19] «Las prácticas comerciales reguladas en los artículos 21 a 31, ambos inclusive, son en todo caso y en cualquier circunstancia, prácticas comerciales desleales con los consumidores.»
    [L:1991:3 art. 22] «si el consumidor o usuario tiene que abonar dinero por cualquier concepto distinto del coste inevitable de la respuesta a la práctica comercial y la recogida del producto o del pago por la entrega de éste» [L:1991:3 art. 23] «que el bien o servicio sólo estará disponible durante un período de tiempo muy limitado» [L:1991:3 art. 24] «una compensación derivada fundamentalmente de la entrada de otros consumidores o usuarios en el plan» [L:1991:3 art. 25] «para inducir de manera deliberada al
    consumidor o usuario a creer que el bien o servicio procede de este empresario o profesional» [L:1991:3 art. 26] «pagando el empresario o profesional por dicha promoción, sin que quede claramente especificado en el contenido» [L:1991:3 art. 27] «sin tomar medidas razonables y proporcionadas para comprobar que dichas reseñas pertenezcan a tales consumidores y usuarios» «sin informar sobre los parámetros utilizados para tal personalización» [L:1991:3 art. 21] «La exhibición de un sello de confianza o de calidad o de un
    distintivo equivalente, sin haber obtenido la necesaria autorización» [L:1991:3 art. 28] «que no puede abandonar el establecimiento» [L:1991:3 art. 29] «ignorando sus peticiones para que el empresario o profesional abandone su casa» «salvo en las circunstancias y en la medida en que esté justificado legalmente para hacer cumplir una obligación contractual» [L:1991:3 art. 30] «una exhortación directa a los niños» [L:1991:3 art. 22] «Crear la impresión falsa, incluso mediante el uso de prácticas agresivas, de que el consumidor o usuario ya ha ganado, ganará o conseguirá un premio» [L:1991:3 art. 23] «Alegar que los bienes o servicios pueden facilitar la obtención de premios en juegos de azar.» [L:1991:3 art. 31] «con el fin de disuadirlo de ejercer sus derechos» «que no hayan sido solicitados por el consumidor o usuario, salvo cuando el bien o servicio en cuestión sea un bien o
    servicio de sustitución» [L:1991:3 art. 8] «mediante acoso, coacción, incluido el uso de la fuerza, o influencia indebida» -/
def BlackListed.kind : BlackListed → Kind
  | .cannotLeavePremises | .ignoresRequestToLeaveHome | .persistentUnwantedCalls | .appealToChildren | .paymentForUnsolicitedGoods | .jobInDanger | .insurerObstructs | .unlawfulVisitsOrTrips => .aggressive
  | _ => .misleading

/-- Whether a practice is unfair to consumers: the black list needs no proof that anybody was influenced. `otherGrounds`: the assessments of deception, omission, aggression and confusion (arts. 5, 7, 8 and 20). [L:1991:3 art. 18] «La publicidad considerada ilícita por la Ley General de Publicidad, se reputará desleal.» [L:1991:3 art. 20] «creen confusión, incluido el riesgo de asociación» -/
def unfairToConsumers (listed : Option BlackListed) (otherGrounds : List (Option Bool)) (againstDiligence distorts : Finding) : Option Bool :=
  let grounds := generalClause true .unassessed againstDiligence distorts :: otherGrounds
  if listed.isSome || grounds.any (· = some true) then some true
  else if grounds.all (· = some false) then some false else none

theorem listed_needs_no_effect (b : BlackListed) (g : List (Option Bool)) : unfairToConsumers (some b) g .denied .denied = some true := rfl

/-- What passes the general clause can still deceive. -/
theorem other_ground : unfairToConsumers none [misleading .established .established .established] .denied .denied = some true ∧ unfairToConsumers none [some false, none] .denied .denied = none := by decide

/-! ## Actions -/

inductive Action where
  | declaration | cessation | removal | rectification | damages | unjustEnrichment
  deriving DecidableEq, Repr

inductive Claimant where
  /-- Takes part in the market and is directly harmed or threatened in his economic interests. -/
  | harmedParticipant
  /-- Against unlawful advertising anybody affected, or with a legitimate interest, has the same actions. -/
  | affectedByUnlawfulAdvertising
  /-- Association or professional body, when the interests of its members are affected. -/
  | tradeAssociation
  /-- Consumer authority or association, for the general interest of consumers. -/
  | consumerBody
  | publicProsecutor
  /-- Holder of an exclusive right or a like position. -/
  | holderOfPosition
  deriving DecidableEq, Repr

/-- Who may bring which action. [L:1991:3 art. 33] «está legitimada para el ejercicio de las acciones previstas en el artículo 32.1, 1.ª a 5.ª» «La acción de enriquecimiento injusto sólo podrá ser ejercitada por el titular de la posición jurídica violada.» «Las acciones contempladas en el artículo 32.1, 1.ª a 4.ª, podrán ejercitarse además por las asociaciones» «cuando resulten afectados los intereses de sus miembros» «Frente a la publicidad ilícita está legitimada para el ejercicio de las acciones previstas en el artículo 32.1, 1.ª a 5.ª, cualquier persona física o jurídica que resulte afectada» «El Ministerio Fiscal podrá ejercitar la acción de cesación» Groups of injured persons can claim damages under the act on civil procedure; the holder is taken to be harmed as well. -/
def Claimant.may : Claimant → Action → Bool
  | .harmedParticipant, a | .affectedByUnlawfulAdvertising, a => decide (a ≠ .unjustEnrichment)
  | .holderOfPosition, _ => true
  | .publicProsecutor, a => decide (a = .cessation)
  | .tradeAssociation, a | .consumerBody, a => decide (a ≠ .damages ∧ a ≠ .unjustEnrichment)

/-- What the action needs besides the unfair act. [L:1991:3 art. 32] «Acción de resarcimiento de los daños y perjuicios ocasionados por la conducta desleal, si ha intervenido dolo o culpa del agente.» «sólo procederá cuando la conducta desleal lesione una posición jurídica amparada por un derecho de exclusiva u otra de análogo contenido económico» [L:1991:3 art. 34] «contra cualquier persona que haya realizado u ordenado la conducta desleal o haya cooperado a su realización. No obstante, la acción de enriquecimiento injusto sólo podrá dirigirse contra el
    beneficiario del enriquecimiento.» -/
def Action.lies (a : Action) (fault : Fault) (exclusivePosition defendantEnriched : Bool) : Bool :=
  match a with
  | .damages => decide (fault ≠ .none)
  | .unjustEnrichment => exclusivePosition && defendantEnriched
  | _ => true

/-- An unfair act without fault can be stopped, but gives no damages. -/
theorem without_fault : Action.lies .cessation .none false false = true ∧ Action.lies .damages .none false false = false := by decide

/-- Whether an action over what workers or helpers did in their functions is brought against the principal. `none`: damages and enrichment follow civil law. [L:1991:3 art. 34] «las acciones previstas en el artículo 32.1, 1.ª a 4.ª, deberán dirigirse contra el principal» -/
def Action.againstPrincipal : Action → Option Bool
  | .damages | .unjustEnrichment => none
  | _ => some true

/-- Last day to sue, for the actions of the harmed. `couldAct`: day on which the action could be brought and he knew who did it, `none` if not yet; `finished`: day on which the conduct ended, `none` while it goes on.
    [L:1991:3 art. 35] «prescriben por el transcurso de un año desde el momento en que pudieron ejercitarse y el legitimado tuvo conocimiento de la persona que realizó el acto de competencia desleal; y, en cualquier caso, por el transcurso de tres años desde el momento de la finalización de la conducta» Not for the actions in the general interest of consumers, see `generalInterestNeverLapses`. The text does not say that the year begins again while the conduct goes on; a court may find so: then give the later day. -/
def claimUntil (couldAct finished : Option Date) : Option Date :=
  let year := couldAct.map (civilExpiry · (.years 1))
  let outer := finished.map (civilExpiry · (.years 3))
  match year, outer with
  | some a, some b => some (if a ≤ b then a else b)
  | some a, none => some a
  | none, b => b

theorem claim_examples :
    claimUntil (some ⟨2026, 2, 1⟩) (some ⟨2025, 12, 1⟩) = some ⟨2027, 2, 1⟩ ∧ claimUntil (some ⟨2028, 11, 1⟩) (some ⟨2025, 12, 1⟩) = some ⟨2028, 12, 1⟩ ∧ claimUntil none none = none := by decide

/-- Actions for the general interest of consumers: the action to stop the conduct never lapses; for the others the consumer code, to which the act refers, states no term: `none`. [L:1991:3 art. 35] «se rige por lo dispuesto en el artículo 56 del texto refundido» [RDLEG:2007:1 art. 56] «Las acciones de cesación previstas en este título son imprescriptibles» -/
def generalInterestNeverLapses (a : Action) : Option Bool := if a = .cessation then some true else none

/-- Whether the control body of a code of conduct must be asked first: only for cessation or rectification, against one who has publicly adhered, and only if the claim rests on a breach of the code; in other cases against adherents it is optional. [L:1991:3 art. 39] «Cuando la acción se fundamente en las causas previstas en el artículo 5.2, se instará, con carácter previo al ejercicio de las acciones previstas en el artículo 32.1, 2.ª y 4.ª, ante el órgano de control del código de conducta» «la acción previa ante el órgano de control prevista en el apartado anterior será potestativa» The same holds against those responsible for a code that recommends unfair conduct: [L:1991:3 art. 38] «deberá instarse del responsable de dicho código la cesación o rectificación» -/
def priorRequestNeeded (a : Action) (restsOnCodeBreach defendantAdheresPublicly againstOwnerOfCode : Bool) : Bool :=
  decide (a = .cessation ∨ a = .rectification) && ((restsOnCodeBreach && defendantAdheresPublicly) || againstOwnerOfCode)

theorem damages_need_no_prior_request (r d o : Bool) : priorRequestNeeded .damages r d o = false := by simp [priorRequestNeeded]

/-- Last day on which the one who asked is barred from the court; after it the way is open if there is no answer or a bad one. [L:1991:3 art. 39] «en el plazo de 15 días desde la presentación de la solicitud» [L:1991:3 art. 38] «plazo durante el cual, quien haya iniciado este procedimiento previo, no podrá ejercitar la correspondiente acción judicial» Reading adopted: days of the calendar, since the body is private. -/
def courtOpenAfter (asked : Date) : Date := civilExpiry asked (.days 15)

end SpanishLaw.Business.UnfairCompetition
