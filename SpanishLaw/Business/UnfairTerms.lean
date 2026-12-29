import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Unfair terms in contracts with consumers, and general conditions

When a clause that the consumer did not negotiate is unfair (*cláusula abusiva*): the form of the text, the general test, each clause of the lists in arts.
85 to 90, and what becomes of the contract. At the end the general conditions (*condiciones generales de la contratación*) of Ley 7/1998, which protect every
party that accepts them, a business too.

COVERS RDLEG:2007:1 80-91
COVERS L:1998:7 1-2
COVERS L:1998:7 4-8
COVERS L:1998:7 10
LEFT OUT RDLEG:2007:1 81: sending the conditions to the authorities; approval of the conditions of public undertakings
LEFT OUT RDLEG:2007:1 84: notaries and registrars refuse clauses declared void in a registered judgment
LEFT OUT L:1998:7 6: the rules of the Civil Code on interpretation apply to the rest
-/

namespace SpanishLaw.Business.UnfairTerms

open SpanishLaw.Core

/-! ## The text of the contract -/

/-- How a clause is printed and presented; lengths in micrometres. -/
structure Print where
  letterHeight : Nat
  lineSpacing : Nat
  poorContrast : Bool
  /-- It refers to a document that was not supplied before or at the conclusion, or that the contract does not name. -/
  refersToMissingText : Bool
  deriving DecidableEq, Repr

/-- The limits that can be measured. That the wording is clear and simple is assessed besides.
    [RDLEG:2007:1 art. 80] «En ningún caso se entenderá cumplido este requisito si el tamaño de la letra del contrato fuese inferior a los 2.5 milímetros, el
    espacio entre líneas fuese inferior a los 1.15 milímetros o el insuficiente contraste con el fondo hiciese dificultosa la lectura.» «sin reenvíos a textos o
    documentos que no se faciliten previa o simultáneamente a la conclusión del contrato, y a los que, en todo caso, deberá hacerse referencia expresa en el
    documento contractual» -/
def Print.meetsForm (p : Print) : Bool :=
  decide (2500 ≤ p.letterHeight ∧ 1150 ≤ p.lineSpacing) && !p.poorContrast && !p.refersToMissingText

theorem print_example : Print.meetsForm ⟨2500, 1150, false, false⟩ = true ∧ Print.meetsForm ⟨2400, 1500, false, false⟩ = false := by decide

/-- Whether a doubt about the sense is resolved for the consumer. [RDLEG:2007:1 art. 80] «Cuando se ejerciten acciones individuales, en caso de duda sobre el
    sentido de una cláusula prevalecerá la interpretación más favorable al consumidor.» For other actions the article gives no such rule: `none`. -/
def doubtFavoursConsumer (individualAction : Bool) : Option Bool := if individualAction then some true else none

/-! ## The general test -/

/-- [RDLEG:2007:1 art. 82] «Se considerarán cláusulas abusivas todas aquellas estipulaciones no negociadas individualmente y todas aquéllas prácticas no consentidas
    expresamente que, en contra de las exigencias de la buena fe causen, en perjuicio del consumidor y usuario, un desequilibrio importante de los derechos y
    obligaciones de las partes que se deriven del contrato.» `negotiationProved`: «El empresario que afirme que una determinada cláusula ha sido negociada
    individualmente, asumirá la carga de la prueba.» -/
def generalTest (negotiationProved : Bool) (againstGoodFaith imbalance : Finding) : Option Bool :=
  if negotiationProved then some false
  else match againstGoodFaith, imbalance with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- The verdict on a clause: first what the lists say (`some true`: unfair in any case; `some false`: the list does not catch it; `none`: something must still be
    assessed), then the general test.
    [RDLEG:2007:1 art. 82] «No obstante lo previsto en los apartados precedentes, en todo caso son abusivas las cláusulas que, conforme a lo dispuesto en los
    artículos 85 a 90, ambos inclusive»
    Reading adopted: a listed clause is unfair even if the business proves that it was negotiated («No obstante», «en todo caso»). -/
def unfair (listed general : Option Bool) : Option Bool :=
  if listed = some true ∨ general = some true then some true
  else if listed = some false then general else none

/-- Being let through by the lists is no certificate: the general test still decides. -/
theorem lists_are_not_exhaustive (g : Option Bool) : unfair (some false) g = g := by
  cases g with
  | none => rfl
  | some b => cases b <;> rfl

/-- For a listed clause neither proof of negotiation nor good faith helps. -/
theorem listed_is_enough (g : Option Bool) : unfair (some true) g = some true := by simp [unfair]

/-! ## Art. 85: the contract at the will of the business -/

inductive ByWill where
  | periodToAcceptOrPerform (tooLongOrVague : Finding)
  | automaticRenewal (deadlineLeavesRealChance : Finding)
  | interpretsAlone
  | changesAlone (validReasonsInContract : Bool)
  /-- A financial service: rate or charges that the business changes without notice. -/
  | financialRate (legalIndexAndMethodDescribed validReason informsAtOnce consumerMayLeaveFree : Bool)
  /-- A financial service of indefinite duration: other conditions. -/
  | financialChange (validReasonsInContract reasonableNotice consumerMayLeave : Bool)
  | endsFixedTermEarly (consumerHasSameRight onlyForBreachOrGraveCause : Bool)
  /-- A financial service: the business ends it alone and without notice. -/
  | endsFinancialServiceAtOnce (validReason informsAtOnce : Bool)
  | endsIndefiniteContract (reasonableNotice onlyForBreachOrGraveCause : Bool)
  | boundThoughBusinessInBreach
  | damagesForBreach (disproportionatelyHigh : Finding)
  | conditionInHandsOfBusiness (consumerFirmlyBound : Bool)
  | deliveryDateOnlyIndicative
  /-- Nor bound by what its agents promised, or only if certain formalities are kept. -/
  | notBoundByOwnAgents
  | priceSetAtDeliveryOrRaised (followsLegalIndexDescribed objectiveReasons consumerMayLeaveIfMuchHigher : Bool)
  | decidesItselfOnConformity
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 85] «Las cláusulas que vinculen cualquier aspecto del contrato a la voluntad del empresario serán abusivas y, en todo caso, las siguientes»
    1. «un plazo excesivamente largo o insuficientemente determinado para aceptar o rechazar una oferta contractual o satisfacer la prestación debida»
    2. «fijando una fecha límite que no permita de manera efectiva al consumidor y usuario manifestar su voluntad de no prorrogarlo»
    3. «facultades de interpretación o modificación unilateral del contrato, salvo, en este último caso, que concurran motivos válidos especificados en el contrato»;
    for financial services «sin perjuicio de las cláusulas por las que el empresario se reserve la facultad de modificar sin previo aviso el tipo de interés», «cuando aquéllos se encuentren adaptados a un índice, siempre que se trate de índices legales y se describa el modo de variación del tipo, o en
    otros casos de razón válida, a condición de que el empresario esté obligado a informar de ello en el más breve plazo a los otros contratantes y éstos puedan
    resolver inmediatamente el contrato sin penalización alguna», «por los motivos válidos expresados en él, siempre que el empresario esté obligado a informar al
    consumidor y usuario con antelación razonable y éste tenga la facultad de resolver el contrato», «o, en su caso, rescindir unilateralmente, sin previo aviso en el supuesto de razón válida, a condición de que el empresario informe de ello
    inmediatamente a los demás contratantes»
    4. «Las cláusulas que autoricen al empresario a resolver anticipadamente un contrato de duración determinada, si al consumidor y usuario no se le reconoce la misma
    facultad, o las que le faculten a resolver los contratos de duración indefinida en un plazo desproporcionadamente breve o sin previa notificación con antelación
    razonable. Lo previsto en este párrafo no afecta a las cláusulas en las que se prevea la resolución del contrato por incumplimiento o por motivos graves, ajenos a la
    voluntad de las partes, que alteren las circunstancias que motivaron la celebración del contrato.»
    5. «la vinculación incondicionada del consumidor y usuario al contrato aún cuando el empresario no hubiera cumplido con sus obligaciones»
    6. «la imposición de una indemnización desproporcionadamente alta, al consumidor y usuario que no cumpla sus obligaciones»
    7. «la supeditación a una condición cuya realización dependa únicamente de la voluntad del empresario para el cumplimiento de las prestaciones, cuando al consumidor y
    usuario se le haya exigido un compromiso firme»
    8. «fechas de entrega meramente indicativas condicionadas a la voluntad del empresario»
    9. «la exclusión o limitación de la obligación del empresario de respetar los acuerdos o compromisos adquiridos por sus mandatarios o representantes o supeditar sus compromisos al cumplimiento de determinadas formalidades»
    10. «sin que en ambos casos existan razones objetivas y sin reconocer al consumidor y usuario el derecho a resolver el contrato si el precio final resulta muy superior
    al inicialmente estipulado. Lo establecido en el párrafo anterior se entenderá sin perjuicio de la adaptación de precios a un índice, siempre que tales índices sean
    legales y que en el contrato se describa explícitamente el modo de variación del precio.»
    11. «la concesión al empresario del derecho a determinar si el bien o servicio se ajusta a lo estipulado en el contrato»
    Reading adopted for 10: the list catches the clause that lacks both the reasons and the right to leave; if only one is missing the opening sentence of the article may
    still catch it, so the answer stays open. -/
def ByWill.listed : ByWill → Option Bool
  | .periodToAcceptOrPerform f => f.decide true false
  | .automaticRenewal f => f.decide false true
  | .changesAlone valid => some !valid
  | .financialRate index valid informs leave => some !(index || (valid && informs && leave))
  | .financialChange valid notice leave => some !(valid && notice && leave)
  | .endsFixedTermEarly same cause => some !(same || cause)
  | .endsFinancialServiceAtOnce valid informs => some !(valid && informs)
  | .endsIndefiniteContract notice cause => some !(notice || cause)
  | .damagesForBreach f => f.decide true false
  | .conditionInHandsOfBusiness firm => if firm then some true else none
  | .priceSetAtDeliveryOrRaised index reasons leave =>
      if index || (reasons && leave) then some false else if !reasons && !leave then some true else none
  | .interpretsAlone | .boundThoughBusinessInBreach | .deliveryDateOnlyIndicative | .notBoundByOwnAgents | .decidesItselfOnConformity => some true

/-- A legal index needs no exit; a mere valid reason without a free exit is not enough to move the rate without notice. -/
theorem index_or_exit (v i l : Bool) :
    (ByWill.financialRate true v i l).listed = some false ∧ (ByWill.financialRate false true true false).listed = some true := by
  simp [ByWill.listed]

/-- "We may change the conditions at any time" is unfair; the same power for reasons named in the contract is not on the list. -/
theorem change_clause : (ByWill.changesAlone false).listed = some true ∧ (ByWill.changesAlone true).listed = some false := by decide

/-! ## Art. 86: rights taken away -/

inductive RightsLimited where
  | remediesForBreach (inadequate : Finding)
  /-- The rules on conformity are changed for the worse, or damages for lack of conformity limited. -/
  | conformityRulesWorsened
  | liabilityForDamageDeathOrInjury
  | releasedByAssignment (consumerConsents mayImpairGuarantees : Bool)
  | setOffRetentionOrDeposit
  | resolutionForBreach
  | waiverOfReceipt
  | anyOtherWaiver
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 86] «En cualquier caso serán abusivas las cláusulas que limiten o priven al consumidor y usuario de los derechos reconocidos por normas dispositivas o
    imperativas» 1. «La exclusión o limitación de forma inadecuada de los derechos legales del consumidor y usuario por incumplimiento total o parcial o cumplimiento
    defectuoso del empresario. En particular las cláusulas que modifiquen, en perjuicio del consumidor y usuario, las normas legales sobre conformidad con el contrato de los bienes o servicios puestos a su disposición o limiten el derecho del consumidor y usuario a la indemnización por los daños y perjuicios ocasionados por dicha falta de conformidad»
    2. «La exclusión o limitación de la responsabilidad del empresario en el cumplimiento del contrato, por los daños o por la muerte o por las lesiones causadas al consumidor y
    usuario por una acción u omisión de aquél.» 3. «La liberación de responsabilidad del empresario por cesión del contrato a tercero, sin consentimiento del deudor, si puede
    engendrar merma de las garantías de éste.» 4. «La privación o restricción al consumidor y usuario de las facultades de compensación de créditos, retención o
    consignación.» 5. «La limitación o exclusión de la facultad del consumidor y usuario de resolver el contrato por incumplimiento del empresario.» 6. «La imposición de renuncias
    a la entrega de documento acreditativo de la operación.» 7. «La imposición de cualquier otra renuncia o limitación de los derechos del consumidor y usuario.» -/
def RightsLimited.listed : RightsLimited → Option Bool
  | .remediesForBreach f => f.decide true false
  | .releasedByAssignment consents impair => some (!consents && impair)
  | _ => some true

/-! ## Art. 87: no reciprocity -/

inductive OneSided where
  | mustPerformThoughBusinessDidNot
  /-- The business keeps what was paid if the consumer steps back. -/
  | keepsPaymentsOnWithdrawal (paysTheSameIfItStepsBack : Bool)
  | endsAtDiscretion (consumerMayToo : Bool)
  | keepsPaymentsForWhatItWillNotPerform
  | roundsUpOrChargesUnused
  /-- The cost of starting a service is billed apart. -/
  | startCostApart (inseparableInTheSector fitsServiceRendered : Bool)
  | onerousObstacleToRights
  | excessiveDuration
  | exitHindered
  | otherFormalitiesToLeaveThanToEnter
  | compensationBeyondDamage
  | enforcesPenaltyItself
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 87] «Son abusivas las cláusulas que determinen la falta de reciprocidad en el contrato, contraria a la buena fe, en perjuicio del consumidor y usuario»
    1. «La imposición de obligaciones al consumidor y usuario para el cumplimiento de todos sus deberes y contraprestaciones, aun cuando el empresario no hubiere cumplido los
    suyos.» 2. «La retención de cantidades abonadas por el consumidor y usuario por renuncia, sin contemplar la indemnización por una cantidad equivalente si renuncia el
    empresario.» 3. «La autorización al empresario para resolver el contrato discrecionalmente, si al consumidor y usuario no se le reconoce la misma facultad.»
    4. «La posibilidad de que el empresario se quede con las cantidades abonadas en concepto de prestaciones aún no efectuadas cuando sea él mismo quien resuelva el contrato.»
    5. «Las estipulaciones que prevean el redondeo al alza en el tiempo consumido o en el precio de los bienes o servicios o cualquier otra estipulación que prevea el cobro por
    productos o servicios no efectivamente usados o consumidos de manera efectiva. En aquellos sectores en los que el inicio del servicio conlleve indisolublemente unido un
    coste para las empresas o los profesionales no repercutido en el precio, no se considerará abusiva la facturación por separado de tales costes, cuando se adecuen al servicio
    efectivamente prestado.» 6. «la imposición de plazos de duración excesiva» «la imposición de formalidades distintas de las previstas para contratar o la pérdida de las
    cantidades abonadas por adelantado, el abono de cantidades por servicios no prestados efectivamente, la atribución al empresario de la facultad de ejecución unilateral de las
    cláusulas penales que se hubieran fijado contractualmente o la fijación de indemnizaciones que no se correspondan con los daños efectivamente causados» -/
def OneSided.listed : OneSided → Option Bool
  | .keepsPaymentsOnWithdrawal same => some !same
  | .endsAtDiscretion too => some !too
  | .startCostApart inseparable fits => some !(inseparable && fits)
  | _ => some true

/-- A deposit lost by the consumer who steps back is saved only by an equal sum from the business that steps back. -/
theorem deposit_needs_a_mirror :
    (OneSided.keepsPaymentsOnWithdrawal false).listed = some true ∧ (OneSided.keepsPaymentsOnWithdrawal true).listed = some false := by decide

/-! ## Art. 88: security and proof -/

inductive SecurityOrProof where
  /-- `financialWithinRules`: agreed by a financial institution within its own rules. -/
  | security (financialWithinRules : Bool) (disproportionate : Finding)
  | burdenShifted (belongsToOtherParty : Bool)
  | burdenOnDistanceFinancialDuties
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 88] «La imposición de garantías desproporcionadas al riesgo asumido. Se presumirá que no existe desproporción en los contratos de financiación o de garantías
    pactadas por entidades financieras que se ajusten a su normativa específica.» «La imposición de la carga de la prueba en perjuicio del consumidor y usuario en los casos en que
    debería corresponder a la otra parte contratante.» «La imposición al consumidor de la carga de la prueba sobre el incumplimiento, total o parcial, del empresario proveedor a
    distancia de servicios financieros» Reading adopted: the presumption can be rebutted. -/
def SecurityOrProof.listed : SecurityOrProof → Option Bool
  | .security within f => if within && f = .unassessed then some false else f.decide true false
  | .burdenShifted other => some other
  | .burdenOnDistanceFinancialDuties => some true

/-! ## Art. 89: conclusion and performance -/

inductive Performance where
  | fictitiousDeclaration | acceptsClausesNeverSeen | errorsOfTheBusiness
  | costsThatTheLawPutsOnBusiness
  | housingTitleCosts | housingMortgageSubrogation | housingTaxesOfTheBusiness 
  /-- Costs of connecting the dwelling to the general supplies. -/
  | housingSupplyConnections (mustBeHandedOverHabitable : Bool)
  | unrequestedAccessories
  /-- A surcharge for accessory services, financing, deferral or penalty. -/
  | surcharge (additionalService separatelyAcceptable clearlyStated : Bool)
  | refusesAndSendsToCourt
  | overdraft (annualRate legalInterest : BasisPoints)
  | waivesChoiceOfNotary
  deriving DecidableEq, Repr

/-- Highest yearly rate (*tasa anual equivalente*) of a consumer's overdraft, in tenths of a basis point. [L:2011:16 art. 20] «una tasa anual equivalente superior a 2,5 veces el
    interés legal del dinero» The act is repealed from 25 January 2027, but this article stays until a regulation comes (see `Civil/Interest.lean`). -/
def overdraftCap (legalInterest : BasisPoints) : Nat := 25 * legalInterest

/-- [RDLEG:2007:1 art. 89] «En todo caso tienen la consideración de cláusulas abusivas»
    1. «Las declaraciones de recepción o conformidad sobre hechos ficticios, y las declaraciones de adhesión del consumidor y usuario a cláusulas de las cuales no ha tenido la
    oportunidad de tomar conocimiento real antes de la celebración del contrato.» 2. «La transmisión al consumidor y usuario de las consecuencias económicas de errores administrativos
    o de gestión que no le sean imputables.» 3. «La imposición al consumidor de los gastos de documentación y tramitación que por ley corresponda al empresario.» For dwellings: «los
    gastos derivados de la preparación de la titulación que por su naturaleza correspondan al empresario» «La estipulación que obligue al consumidor a subrogarse en la hipoteca del
    empresario o imponga penalizaciones en los supuestos de no subrogación.» «el pago de tributos en los que el sujeto pasivo es el empresario» «los gastos derivados del
    establecimiento de los accesos a los suministros generales de la vivienda, cuando ésta deba ser entregada en condiciones de habitabilidad»
    4. «La imposición al consumidor y usuario de bienes y servicios complementarios o accesorios no solicitados.» 5. «Los incrementos de precio por servicios accesorios,
    financiación, aplazamientos, recargos, indemnización o penalizaciones que no correspondan a prestaciones adicionales susceptibles de ser aceptados o rechazados en cada caso
    expresados con la debida claridad o separación.» 6. «La negativa expresa al cumplimiento de las obligaciones o prestaciones propias del empresario, con reenvío automático a
    procedimientos administrativos o judiciales de reclamación.» 7. «La imposición de condiciones de crédito que para los descubiertos en cuenta corriente superen los límites que se
    contienen en el artículo 19.4 de la Ley 7/1995, de 23 de marzo, de Crédito al Consumo.» 8. «La previsión de pactos de renuncia o transacción respecto al derecho del consumidor y
    usuario a la elección de fedatario competente»
    Reading adopted for 7: the limit in force today, `overdraftCap`, stands for the one of the repealed act. -/
def Performance.listed : Performance → Option Bool
  | .surcharge additional separate clear => some !(additional && separate && clear)
  | .housingSupplyConnections habitable => some habitable
  | .overdraft rate legal => some (decide (overdraftCap legal < 10 * rate))
  | _ => some true

/-- FINDING: number 7 of art. 89 still points to art. 19.4 of Ley 7/1995, an act no longer in force; by the letter the reference is dead. With the limit that art. 20 of Ley 16/2011
    sets today the number has an edge again: at a legal interest of 3.25 % an overdraft at 8.13 % is caught and one at 8.12 % is not. -/
theorem overdraft_edge : (Performance.overdraft 813 325).listed = some true ∧ (Performance.overdraft 812 325).listed = some false := by decide

/-! ## Art. 90: court, arbitration, foreign law -/

inductive Arbitration where
  | consumerArbitration | sectorBodyCreatedByLaw | other
  deriving DecidableEq, Repr

inductive Forum where
  | consumersHome | placeOfPerformance | whereTheImmovableIs | other
  deriving DecidableEq, Repr

inductive Dispute where
  | arbitration (a : Arbitration)
  | court (f : Forum)
  /-- The chosen law is that of the place where the consumer declared his will; that of the place where the business directs its activity. -/
  | law (ofConsumersDeclaration ofBusinessActivity : Bool)
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 90] 1. «La sumisión a arbitrajes distintos del arbitraje de consumo, salvo que se trate de órganos de arbitraje institucionales creados por normas legales para un
    sector o un supuesto específico.» 2. «La previsión de pactos de sumisión expresa a Juez o Tribunal distinto del que corresponda al domicilio del consumidor y usuario, al lugar del
    cumplimiento de la obligación o aquél en que se encuentre el bien si éste fuera inmueble.» 3. «La sumisión del contrato a un Derecho extranjero con respecto al lugar donde el
    consumidor y usuario emita su declaración negocial o donde el empresario desarrolle la actividad dirigida a la promoción de contratos de igual o similar naturaleza.»
    Where the law is foreign to only one of the two places the "or" leaves the answer open. -/
def Dispute.listed : Dispute → Option Bool
  | .arbitration a => some (decide (a = .other))
  | .court f => some (decide (f = .other))
  | .law c b => if c && b then some false else if c || b then none else some true

/-- "The courts of the seat of the company" stand only where that court is also one of the three that the law allows. -/
theorem seat_of_the_company : (Dispute.court .other).listed = some true ∧ (Dispute.court .consumersHome).listed = some false := by decide

/-! ## Securities, instruments, currencies -/

inductive Subject where
  | unilateralChange | endOfIndefiniteContract | priceIncrease | other
  deriving DecidableEq, Repr

/-- Whether the list applies. [RDLEG:2007:1 art. 91] «Las cláusulas abusivas referidas a la modificación unilateral de los contratos, a la resolución anticipada de los contratos de
    duración indefinida y al incremento del precio de bienes y servicios, no se aplicarán a los contratos relativos a valores, con independencia de su forma de representación,
    instrumentos financieros y otros bienes y servicios cuyo precio esté vinculado a una cotización, índice bursátil, o un tipo del mercado financiero que el empresario no controle, ni
    a los contratos de compraventa de divisas, cheques de viaje o giros postales internacionales en divisas.» -/
def listApplies (marketPricedOrCurrency : Bool) (s : Subject) : Bool := !marketPricedOrCurrency || decide (s = .other)

/-- An arbitration or liability clause stays under control even in a contract on securities. -/
theorem securities_keep_the_rest (m : Bool) : listApplies m .other = true := by cases m <;> decide

/-! ## Effect -/

inductive Effect where
  | untouched
  /-- The clause falls, the rest binds in the same terms. -/
  | clauseFalls
  | contractCannotStand
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 83] «Las cláusulas abusivas serán nulas de pleno derecho y se tendrán por no puestas.» «el cual, no obstante, seguirá siendo obligatorio para las partes en los
    mismos términos, siempre que pueda subsistir sin dichas cláusulas. Las condiciones incorporadas de modo no transparente en los contratos en perjuicio de los consumidores serán
    nulas de pleno derecho.» A foreign law chosen for the contract does not take this away where the contract is closely linked with the European Economic Area, see `EuropeanLink` in `Consumers.lean`. -/
def effect (unfairClause opaqueToHisHarm canStandWithout : Bool) : Effect :=
  if unfairClause || opaqueToHisHarm then (if canStandWithout then .clauseFalls else .contractCannotStand) else .untouched

/-- A sum claimed under a clause. An unfair clause counts as not written; the article gives no power to reduce it. -/
def owedUnderClause (agreed : NatCents) (unfairClause : Bool) : NatCents := if unfairClause then 0 else agreed

theorem no_reduction (agreed : NatCents) (u : Bool) : owedUnderClause agreed u = 0 ∨ owedUnderClause agreed u = agreed := by
  cases u <;> simp [owedUnderClause]

/-! ## General conditions of contracting -/

/-- A condition in a contract made in writing. -/
structure Condition where
  /-- Drafted for many contracts and imposed by a party that acts in its trade or profession. -/
  general : Bool
  /-- Administrative contract, employment, formation of a company, family or succession. -/
  excludedContract : Bool
  /-- It reflects an international convention to which Spain is a party, or a general legal rule that is compulsory for the parties. -/
  fixedByConventionOrNorm : Bool
  informedAndCopyGiven : Bool
  signedWhereNeeded : Bool
  /-- He had a real chance to know it completely when he contracted. -/
  realOpportunity : Bool
  /-- Illegible, ambiguous or obscure. -/
  illegibleOrObscure : Bool
  incomprehensible : Bool
  /-- Expressly accepted in writing and in line with the rules on transparency of its sector. -/
  acceptedInWritingUnderRules : Bool
  deriving DecidableEq, Repr

/-- [L:1998:7 art. 1] «Son condiciones generales de la contratación las cláusulas predispuestas cuya incorporación al contrato sea impuesta por una de las partes» «habiendo sido redactadas
    con la finalidad de ser incorporadas a una pluralidad de contratos» [L:1998:7 art. 2] «El adherente podrá ser también un profesional, sin necesidad de que actúe en el marco de su
    actividad.» [L:1998:7 art. 4] «La presente Ley no se aplicará a los contratos administrativos, a los contratos de trabajo, a los de constitución de sociedades, a los que regulan
    relaciones familiares y a los contratos sucesorios.» «Tampoco será de aplicación esta Ley a las condiciones generales que reflejen las disposiciones o los principios de los Convenios internacionales en que el Reino de España sea parte» -/
def Condition.governed (c : Condition) : Bool := c.general && !c.excludedContract && !c.fixedByConventionOrNorm

/-- Whether the condition becomes part of the contract; `none` where this act does not govern. [L:1998:7 art. 5] «No podrá entenderse que ha habido aceptación de la incorporación de las
    condiciones generales al contrato cuando el predisponente no haya informado expresamente al adherente acerca de su existencia y no le haya facilitado un ejemplar de las mismas.»
    [L:1998:7 art. 7] «Las que el adherente no haya tenido oportunidad real de conocer de manera completa al tiempo de la celebración del contrato o cuando no hayan sido firmadas, cuando sea
    necesario» «Las que sean ilegibles, ambiguas, oscuras e incomprensibles, salvo, en cuanto a estas últimas, que hubieren sido expresamente aceptadas por escrito por el adherente y se ajusten
    a la normativa específica» Reading adopted: only the incomprehensible ones can be saved. Not modelled: contracts that need no writing, for which a notice in a visible place is enough. -/
def Condition.incorporated (c : Condition) : Option Bool :=
  if c.governed then
    some (c.informedAndCopyGiven && c.signedWhereNeeded && c.realOpportunity && !c.illegibleOrObscure && (!c.incomprehensible || c.acceptedInWritingUnderRules))
  else none

/-- A signature does not save a condition that cannot be read. -/
theorem illegible_never_enters (c : Condition) (h : c.illegibleOrObscure = true) : c.incorporated ≠ some true := by
  unfold Condition.incorporated; split <;> simp [h]

/-- [L:1998:7 art. 8] «Serán nulas de pleno derecho las condiciones generales que contradigan en perjuicio del adherente lo dispuesto en esta Ley o en cualquier otra norma imperativa o
    prohibitiva, salvo que en ellas se establezca un efecto distinto para el caso de contravención» «En particular, serán nulas las condiciones generales que sean abusivas, cuando el contrato se haya celebrado con un consumidor»
    [L:1998:7 art. 5] «Las condiciones incorporadas de modo no transparente en los contratos en perjuicio de los consumidores serán nulas de pleno derecho.»
    [L:1998:7 art. 10] «no determinará la ineficacia total del contrato, si éste puede subsistir sin tales cláusulas»
    `ruleHasOwnEffect`: the infringed rule itself provides another effect. `false` says only that this act does not void the condition. The same rule with open questions is in `Civil/StandardTerms.lean`. -/
def conditionVoid (againstMandatoryRule ruleHasOwnEffect unfairClause opaqueToHisHarm withConsumer : Bool) : Bool :=
  (againstMandatoryRule && !ruleHasOwnEffect) || ((unfairClause || opaqueToHisHarm) && withConsumer)

/-- The lists of unfair clauses do not by themselves void a condition between businesses; a breach of a mandatory rule without an effect of its own does. -/
theorem between_businesses (u o : Bool) : conditionVoid false false u o false = false ∧ conditionVoid true false u o false = true ∧ conditionVoid true true u o false = false := by simp [conditionVoid]

/-- Whether the particular condition prevails over a general one that contradicts it. [L:1998:7 art. 6] «prevalecerán éstas sobre aquéllas, salvo que las condiciones generales resulten más
    beneficiosas para el adherente que las condiciones particulares» -/
def particularPrevails (generalBetterForAdherent : Bool) : Bool := !generalBetterForAdherent

end SpanishLaw.Business.UnfairTerms
