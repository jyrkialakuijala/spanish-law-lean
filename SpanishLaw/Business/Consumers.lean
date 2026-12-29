import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Consumers: who is one, rights that cannot be waived, information, conclusion and end of the contract, delivery, fines

General rules of the consumer code (*texto refundido de la Ley General para la Defensa de los Consumidores y Usuarios*). Unfair terms are in
`UnfairTerms.lean`, distance and off-premises contracts with the right of withdrawal in `DistanceContracts.lean`, lack of conformity in
`Warranty.lean`, complaints in `CustomerService.lean`. In Books III and IV (defective products, package travel) other persons are protected than
the consumer defined here.

COVERS RDLEG:2007:1 1-4
COVERS RDLEG:2007:1 10
COVERS RDLEG:2007:1 19-20
COVERS RDLEG:2007:1 47-49
COVERS RDLEG:2007:1 52
COVERS RDLEG:2007:1 60-67
COVERS RDLEG:2007:1 da-unica
LEFT OUT RDLEG:2007:1 1: purpose of the act
LEFT OUT RDLEG:2007:1 3: the law of a sector may define vulnerability in its own way
LEFT OUT RDLEG:2007:1 19: relation to other acts on commercial practices; only the interest on refunds is modelled
LEFT OUT RDLEG:2007:1 20, 20-bis: information in offers beyond price and reviews; proof of an unfair practice by a final decision
LEFT OUT RDLEG:2007:1 47, 48, 49, 52: infringements of health and safety rules, compensation of circumstances, publication, suspension of the procedure; ceiling of 4 per cent of the turnover in coordinated actions under European rules
LEFT OUT RDLEG:2007:1 60: information that the law of a sector asks besides
LEFT OUT RDLEG:2007:1 63: contracts that must be made by public deed are not free of charge
LEFT OUT RDLEG:2007:1 64: documents on new buildings, by reference to other acts
LEFT OUT RDLEG:2007:1 65: gaps of the contract are filled in good faith in favour of the consumer; no rule that computes
LEFT OUT RDLEG:2007:1 66-bis: what counts as supply of digital content; the effects of leaving a digital contract are in Warranty.lean
LEFT OUT RDLEG:2007:1 66-quater: supply of water or energy by a new supplier without a request; the fine besides
LEFT OUT RDLEG:2007:1 67: which law governs the contract, by reference to European regulations; only what a chosen foreign law cannot take away is modelled
-/

namespace SpanishLaw.Business.Consumers

open SpanishLaw.Core

/-! ## Who is a consumer -/

/-- A party to the contract. -/
inductive Party where
  /-- A human being, and whether the purpose lies outside his trade, business, craft or profession. -/
  | natural (outsideTrade : Bool)
  /-- A legal person or an entity without personality. -/
  | organization (nonProfit outsideTrade : Bool)
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 3] «son consumidores o usuarios las personas físicas que actúen con un propósito ajeno a su actividad comercial, empresarial,
    oficio o profesión. Son también consumidores a efectos de esta norma las personas jurídicas y las entidades sin personalidad jurídica que
    actúen sin ánimo de lucro en un ámbito ajeno a una actividad comercial o empresarial.» The definition stands «sin perjuicio de lo dispuesto
    expresamente en sus libros tercero y cuarto». Not modelled: a purpose that is partly private and partly professional, on which the text is silent. -/
def Party.isConsumer : Party → Bool
  | .natural outside => outside
  | .organization nonProfit outside => nonProfit && outside

/-- [RDLEG:2007:1 art. 4] «se considera empresario a toda persona física o jurídica, ya sea privada o pública, que actúe directamente o a través de otra
    persona en su nombre o siguiendo sus instrucciones, con un propósito relacionado con su actividad comercial, empresarial, oficio o profesión»
    Reading adopted: an entity without personality that trades is treated as a business too, though the article names only natural and legal persons. -/
def Party.isBusiness : Party → Bool
  | .natural outside => !outside
  | .organization _ outside => !outside

/-- Whether the consumer code governs. [RDLEG:2007:1 art. 2] «Está norma será de aplicación a las relaciones entre consumidores o usuarios y
    empresarios.» -/
def governed (buyer seller : Party) : Bool := buyer.isConsumer && seller.isBusiness

/-- Nobody is both in the same contract, but an organization that seeks profit outside a trade is neither. -/
theorem never_both (p : Party) : ¬ (p.isConsumer = true ∧ p.isBusiness = true) := by
  cases p with
  | natural o => cases o <;> decide
  | organization n o => cases n <;> cases o <;> decide

theorem neither : (Party.organization false true).isConsumer = false ∧ (Party.organization false true).isBusiness = false := by decide

/-- Between two consumers and between two businesses the code does not apply. -/
theorem no_code_among_equals (a b : Party) :
    (a.isBusiness = true → governed a b = false) ∧ (b.isConsumer = true → governed a b = false) := by
  have ha := never_both a; have hb := never_both b
  unfold governed
  constructor <;> intro h <;> simp_all

/-- Vulnerable consumer, for one concrete relation; whether the special situation exists is assessed, not computed.
    [RDLEG:2007:1 art. 3] «tienen la consideración de personas consumidoras vulnerables respecto de relaciones concretas de consumo, aquellas personas
    físicas que, de forma individual o colectiva, por sus características, necesidades o circunstancias personales, económicas, educativas o sociales,
    se encuentran, aunque sea territorial, sectorial o temporalmente, en una especial situación de subordinación, indefensión o desprotección que les
    impide el ejercicio de sus derechos como personas consumidoras en condiciones de igualdad» Only a natural person who is a consumer in that relation can be one. -/
def vulnerable (p : Party) (specialSituation : Finding) : Option Bool :=
  match p with
  | .natural true => specialSituation.decide true false
  | _ => some false

/-- A waiver made in advance is void, whatever the consumer signs. [RDLEG:2007:1 art. 10] «La renuncia previa a los derechos que esta norma reconoce a los
    consumidores y usuarios es nula, siendo, asimismo, nulos los actos realizados en fraude de ley de conformidad con lo previsto en el artículo 6 del
    Código Civil.» The article says nothing of a right given up after it has arisen: `none`. -/
def waiverVoid (inAdvance : Bool) : Option Bool := if inAdvance then some true else none

/-! ## Information before the contract and extra payments -/

/-- The items a) to k) of art. 60.2. -/
inductive Item where
  | characteristics | identity | totalPrice | paymentAndDelivery | legalGuarantee | durationAndLockIn | language | withdrawal
  | digitalFunction | digitalCompatibility | complaints
  deriving DecidableEq, Repr

def Item.all : List Item := [.characteristics, .identity, .totalPrice, .paymentAndDelivery, .legalGuarantee, .durationAndLockIn, .language, .withdrawal,
  .digitalFunction, .digitalCompatibility, .complaints]

/-- What decides whether an item applies to a contract. -/
structure Offer where
  /-- The contract can be made in another language than the one in which the information was given. -/
  otherLanguage : Bool
  /-- A right of withdrawal belongs to the consumer. -/
  withdrawalRight : Bool
  /-- Goods with digital elements, digital content or digital service. -/
  digital : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 60] «Antes de que el consumidor y usuario quede vinculado por un contrato y oferta correspondiente, el empresario deberá facilitarle de
    forma clara, comprensible y accesible, la información relevante, veraz y suficiente sobre las características
    principales del contrato, en particular sobre sus condiciones jurídicas y económicas.» «El precio total, incluidos todos los impuestos y tasas.»
    «Además, de manera expresa, deberá indicarse la existencia de compromisos de permanencia o vinculación de uso exclusivo de los servicios de un
    determinado prestador así como las penalizaciones en caso de baja en la prestación del servicio.» «La lengua o lenguas en las que podrá formalizarse el
    contrato, cuando no sea aquella en la que se le ha ofrecido la información previa a la contratación.» «La existencia del derecho de desistimiento que pueda
    corresponder al consumidor y usuario, el plazo y la forma de ejercitarlo.» -/
def Item.due (o : Offer) : Item → Bool
  | .language => o.otherLanguage
  | .withdrawal => o.withdrawalRight
  | .digitalFunction | .digitalCompatibility => o.digital
  | _ => true

/-- How the information was given. That something is manifest from the context does not replace it: the article has no such exception. -/
structure Given where
  item : Item → Bool
  inSpanish : Bool
  /-- A party asked for another language that is official in the place where the contract is made. -/
  otherOfficialLanguageAsked : Bool
  inThatLanguageToo : Bool
  freeOfCharge : Bool

/-- [RDLEG:2007:1 art. 60] «La información precontractual debe facilitarse al consumidor y usuario de forma gratuita y al menos en castellano y en su caso, a
    petición de cualquiera de las partes, deberá redactarse también en cualquiera de las otras lenguas oficiales en el lugar de celebración del contrato.» The business has to
    prove it: «La carga de la prueba en relación con el cumplimiento de los requisitos de información establecidos en este artículo incumbirá al empresario.» -/
def Given.complete (g : Given) (o : Offer) : Bool :=
  g.inSpanish && (!g.otherOfficialLanguageAsked || g.inThatLanguageToo) && g.freeOfCharge && Item.all.all (fun i => !i.due o || g.item i)

/-- One missing item that is due makes the information incomplete. -/
theorem missing_item (g : Given) (o : Offer) (i : Item) (hd : i.due o = true) (hg : g.item i = false) : g.complete o = false := by
  have hm : i ∈ Item.all := by cases i <;> decide
  have : Item.all.all (fun i => !i.due o || g.item i) = false := by
    rw [List.all_eq_false]; exact ⟨i, hm, by simp [hd, hg]⟩
  simp [Given.complete, this]

/-- Spanish alone is not enough once a party has asked for the other official language of the place. -/
theorem language_on_request (g : Given) (o : Offer) (ha : g.otherOfficialLanguageAsked = true) (hn : g.inThatLanguageToo = false) :
    g.complete o = false := by simp [Given.complete, ha, hn]

/-- Consent of the consumer to a payment besides the price. -/
inductive ExtraConsent where
  | express | preselected | none
  deriving DecidableEq, Repr

/-- What he can claim back. [RDLEG:2007:1 art. 60-bis] «el empresario deberá obtener su consentimiento expreso para todo pago adicional a la remuneración acordada para la
    obligación contractual principal del empresario» «Si el empresario no ha obtenido el consentimiento expreso del consumidor y usuario, pero lo ha
    deducido utilizando opciones por defecto que éste debe rechazar para evitar el pago adicional, el consumidor y usuario tendrá derecho al reembolso
    de dicho pago.» Reading adopted: without any consent the payment is not owed either. -/
def extraRefund (c : ExtraConsent) (paid : NatCents) : NatCents := if c = .express then 0 else paid

/-- Highest charge for a means of payment. [RDLEG:2007:1 art. 60-ter] «Los empresarios no podrán facturar a los consumidores y usuarios, por el uso de
    determinados medios de pago, cargos que superen el coste soportado por el empresario por el uso de tales medios.» -/
def paymentChargeAllowed (charge costToBusiness : NatCents) : Bool := decide (charge ≤ costToBusiness)

/-- The value to the consumer of a performance promised in the advertising and in the contract: he can ask for the better one.
    [RDLEG:2007:1 art. 61] «El contenido de la oferta, promoción o publicidad, las prestaciones propias de cada bien o servicio, las condiciones jurídicas o económicas
    y garantías ofrecidas serán exigibles por los consumidores y usuarios, aún cuando no figuren expresamente en el contrato celebrado»
    «No obstante lo dispuesto en el apartado anterior, si el contrato celebrado contuviese cláusulas más beneficiosas, estas prevalecerán sobre el contenido
    de la oferta, promoción o publicidad.» -/
def enforceable (advertised contract : Nat) : Nat := max advertised contract

/-- A clause in the contract never takes away what was advertised. -/
theorem advertising_is_a_floor (advertised contract : Nat) : advertised ≤ enforceable advertised contract := Nat.le_max_left _ _

/-- Whether a price stated in an offer meets the rule on the final price. [RDLEG:2007:1 art. 20] «El precio final completo, incluidos los impuestos, desglosando, en su caso, el
    importe de los incrementos o descuentos que sean de aplicación a la oferta y los gastos adicionales, incluidos los potenciales gastos de gestión, que se
    repercutan al consumidor o usuario.» If it cannot be fixed exactly, the basis of calculation is stated instead. -/
def offerPriceOk (canBeFixed statesFinalPrice breaksDownExtras statesBasis : Bool) : Bool :=
  if canBeFixed then statesFinalPrice && breaksDownExtras else statesBasis

/-- Whether a review by a consumer may be shown, by its date. [RDLEG:2007:1 art. 20] «las reseñas emitidas deberán referirse a productos o servicios adquiridos o utilizados en los
    treinta días naturales anteriores a la fecha de la reseña» -/
def reviewInTime (acquiredOrUsed review : Date) : Bool := decide (acquiredOrUsed ≤ review ∧ review ≤ civilExpiry acquiredOrUsed (.days 30))

/-! ## Prices in an emergency -/

/-- The maximum price in an emergency declared as art. 20 ter says, in cents: `highest` and `average` are the prices offered in the thirty days before.
    [RDLEG:2007:1 art. 20-ter] «se entenderá por incremento del precio final cualquier precio superior al del precio máximo al que se haya ofertado el bien o servicio, o aquellos
    bienes o servicios de naturaleza análoga, durante los treinta días previos a la situación sobrevenida» «Excepcionalmente, en caso de que el precio máximo ofertado sea
    superior en un cincuenta por ciento al precio medio ofertado en los treinta días previos» «el precio de referencia, de acuerdo con lo previsto en el párrafo
    anterior, será dicho precio medio incrementado en un cincuenta por ciento»
    An increase of costs that can be proved is added: «sin perjuicio de los incrementos de precio que deriven de un aumento acreditable de los costes para la puesta en el mercado de
    dicho bien o servicio». Not modelled: seasonal and regulated prices, and increases needed to bring new goods or services to the market. The rule holds only after the declaration of a zone gravely affected by an emergency or under
    a decision of the Council of Ministers (*Acuerdo de Consejo de Ministros*). -/
def emergencyCap (highest average provenCostIncrease : NatCents) : NatCents := min highest (average * 3 / 2) + provenCostIncrease

/-- What is refunded. [RDLEG:2007:1 art. 20-ter] «dará derecho al consumidor o usuario a la devolución automática de cualquier cantidad cobrada en exceso sobre el precio máximo aplicable, sin
    perjuicio del régimen sancionador que resulte de aplicación» -/
def emergencyRefund (charged cap : NatCents) : NatCents := charged - cap

/-- Raising the price on a single day before the emergency does not lift the cap above one and a half times the average. -/
theorem spike_does_not_help (highest average : NatCents) : emergencyCap highest average 0 ≤ average * 3 / 2 := by
  simp only [emergencyCap, Nat.add_zero]; exact Nat.min_le_right _ _

theorem emergency_example : emergencyCap (euros 90) (euros 50) 0 = euros 75 ∧ emergencyRefund (euros 100) (emergencyCap (euros 60) (euros 50) 0) = euros 40 := by decide

/-! ## Conclusion of the contract -/

/-- Whether the consent to be called still stands on the day of the call. [RDLEG:2007:1 art. 62] «En cualquier caso, se entenderá que no existe consentimiento para la realización de la
    llamada que da lugar a la contratación si este no ha sido obtenido o renovado de forma expresa en los dos años anteriores a la comunicación.» -/
def callConsentStands (lastExpressConsent : Option Date) (call : Date) : Bool :=
  match lastExpressConsent with
  | none => false
  | some d => decide (d ≤ call ∧ call ≤ civilExpiry d (.years 2))

/-- What an unlawful call does to the contract that it produced. -/
inductive CallEffect where
  /-- This rule does not touch the contract; it may fail for other reasons. -/
  | untouched
  | void
  /-- The loan stands with this rate, in basis points. -/
  | loanAt (rate : BasisPoints)
  deriving DecidableEq, Repr

/-- For contracts concluded by telephone. The text says that the lack of will is presumed, and that the contract becomes void. `paidOutLoan`: a loan of a financial institution already concluded and paid out, with its agreed rate.
    [RDLEG:2007:1 art. 62] «Se presumirá que no existe voluntad de contratar, deviniendo nulo el contrato, en aquellos contratos suscritos vía telefónica con incumplimiento de lo previsto en la
    normativa relativa a llamadas no solicitadas.» «Como excepción a lo previsto en el párrafo anterior, en la contratación de préstamos o créditos con entidades financieras en los que se
    haya perfeccionado el contrato y entregado las sumas prestadas, el incumplimiento de lo previsto en la normativa relativa a llamadas no solicitadas supondrá la aplicación al contrato de
    los intereses legales del dinero. Si el interés pactado fuese inferior al legal, se mantendrán los intereses pactados.» -/
def callEffect (rulesOnCallsKept : Bool) (paidOutLoan : Option BasisPoints) (legalRate : BasisPoints) : CallEffect :=
  if rulesOnCallsKept then .untouched
  else match paidOutLoan with
    | none => .void
    | some agreed => .loanAt (min agreed legalRate)

/-- The borrower who was called unlawfully never pays more than he agreed. -/
theorem called_borrower_never_worse (agreed legal r : BasisPoints) (h : callEffect false (some agreed) legal = .loanAt r) : r ≤ agreed ∧ r ≤ legal := by
  simp only [callEffect] at h
  cases h
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem consent_example :
    callConsentStands (some ⟨2024, 12, 29⟩) ⟨2026, 12, 29⟩ = true ∧ callConsentStands (some ⟨2024, 12, 28⟩) ⟨2026, 12, 29⟩ = false ∧
    callConsentStands none ⟨2026, 12, 29⟩ = false := by decide

/-- Whether the invoice is in order: on paper unless the consumer expressly agreed to an electronic one, and without a charge for the paper.
    [RDLEG:2007:1 art. 63] «En los contratos con consumidores y usuarios se entregará recibo justificante, copia o documento acreditativo con las condiciones esenciales de la operación, incluidas las
    condiciones generales de la contratación» «la expedición de la factura electrónica estará condicionada a que el empresario haya obtenido previamente el consentimiento expreso del
    consumidor» «El derecho del consumidor y usuario a recibir la factura en papel no podrá quedar condicionado al pago de cantidad económica alguna.» -/
def invoiceOk (onPaper expressConsentToElectronic : Bool) (chargeForPaper : NatCents) : Bool :=
  (onPaper || expressConsentToElectronic) && decide (chargeForPaper = 0)

/-- [RDLEG:2007:1 art. 66] «no se podrá hacer obligatoria la comparecencia personal del consumidor y usuario para realizar cobros, pagos o trámites similares» -/
def mayRequirePresence (forPaymentOrFormality : Bool) : Option Bool := if forPaymentOrFormality then some false else none

/-- What the consumer owes for goods or services he did not ask for: nothing, and his silence is no consent.
    [RDLEG:2007:1 art. 66-quater] «el consumidor y usuario receptor no estará obligado a su devolución o custodia, ni podrá reclamársele pago alguno por parte del empresario que envió el bien o suministró el
    servicio no solicitado. En tal caso, la falta de respuesta del consumidor y usuario a dicho envío, suministro o prestación de servicios no solicitados no se considerará
    consentimiento.» -/
def owedForSending (requested : Bool) (price : NatCents) : NatCents := if requested then price else 0

/-! ## Ending a continuing contract, permanence -/

/-- A clause on how a consumer ends a contract of services or supplies that runs over time. -/
structure ExitClause where
  /-- The way to end it is at hand as the way in which it was concluded. -/
  sameFormAsConclusion : Bool
  losesPrepayments : Bool
  paysForUnusedService : Bool
  businessEnforcesPenaltyItself : Bool
  /-- Compensation that does not correspond to the damage really caused. -/
  compensationBeyondDamage : Bool
  excessiveDuration : Finding
  /-- The contract describes the procedure. -/
  procedureDescribed : Bool
  /-- Any other limit that shuts out or hinders the right to leave, or a burden out of proportion. -/
  otherObstacle : Finding
  deriving DecidableEq, Repr

/-- Whether the clause is allowed; `none` while the length of the contract or another obstacle has not been assessed.
    [RDLEG:2007:1 art. 62] «se prohíben las cláusulas que establezcan plazos de duración excesiva o limitaciones que excluyan u obstaculicen el derecho del consumidor y usuario a poner fin al contrato»
    «El consumidor y usuario podrá ejercer su derecho a poner fin al contrato en la misma forma en que lo celebró, sin ningún tipo de sanción o de cargas onerosas o desproporcionadas,
    tales como la pérdida de las cantidades abonadas por adelantado, el abono de cantidades por servicios no prestados efectivamente, la ejecución unilateral de las cláusulas penales que se
    hubieran fijado contractualmente o la fijación de indemnizaciones que no se correspondan con los daños efectivamente causados.» «deberán contemplar expresamente el
    procedimiento a través del cual el consumidor y usuario puede ejercer su derecho a poner fin al contrato» -/
def ExitClause.allowed (c : ExitClause) : Option Bool :=
  if !c.sameFormAsConclusion || c.losesPrepayments || c.paysForUnusedService || c.businessEnforcesPenaltyItself || c.compensationBeyondDamage || !c.procedureDescribed then some false
  else match c.excessiveDuration, c.otherObstacle with
    | .established, _ | _, .established => some false
    | .denied, .denied => some true
    | _, _ => none

/-- Whoever concludes on the web and must end by registered letter meets a prohibited clause, however short the contract. -/
theorem other_form_is_prohibited (c : ExitClause) (h : c.sameFormAsConclusion = false) : c.allowed = some false := by simp [ExitClause.allowed, h]

/-- Penalty for leaving before the end of a promised stay (*compromiso de permanencia*): `full` for the whole stay of `total` days, of which `left` are not kept.
    [RDLEG:2007:1 art. 62] «En caso de que el usuario incumpla el compromiso de permanencia adquirido con la empresa, la penalización por baja o cese prematuro de la relación contractual, será proporcional al
    número de días no efectivos del compromiso de permanencia acordado.» Rounded down to a cent. -/
def permanencePenalty (full : NatCents) (total left : Nat) : NatCents := full * min left total / total

/-- The whole penalty is owed only if nobody stayed a day, nothing at the end, and each day kept can only lower it. -/
theorem penalty_melts (full : NatCents) (total a b : Nat) (ht : 0 < total) (h : a ≤ b) :
    permanencePenalty full total 0 = 0 ∧ permanencePenalty full total total = full ∧ permanencePenalty full total a ≤ permanencePenalty full total b := by
  refine ⟨by simp [permanencePenalty], by simp [permanencePenalty, Nat.mul_div_cancel _ ht], ?_⟩
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- A penalty that stays the same until the last day is above the lawful one as soon as a day was kept (up to the rounding of a cent). -/
theorem flat_penalty_too_high (full : NatCents) (total left : Nat) (hl : left < total) (hf : 0 < full) : permanencePenalty full total left < full := by
  unfold permanencePenalty
  rw [Nat.min_eq_left (Nat.le_of_lt hl)]
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.mul_lt_mul_of_pos_left hl hf)

/-- 200 euros for 365 days, left after 265: 100 days are missing. -/
theorem penalty_example : permanencePenalty (euros 200) 365 100 = 5479 := by decide

/-! ## Delivery and risk -/

/-- Last day of delivery of goods. [RDLEG:2007:1 art. 66-bis] «Salvo que las partes acuerden otra cosa, el empresario entregará los bienes mediante la transmisión de su posesión material o control al consumidor
    o usuario, sin ninguna demora indebida y en un plazo máximo de 30 días naturales a partir de la celebración del contrato» -/
def deliveryDue (contract : Date) (agreed : Option Date) : Date := agreed.getD (civilExpiry contract (.days 30))

/-- What happened after the last day of delivery. -/
structure Delay where
  /-- The consumer set a further reasonable period, and it has run out without delivery. -/
  furtherPeriodExpired : Bool
  /-- The business refused, or it is plain that it will not supply. -/
  refused : Bool
  /-- Delivery on a fixed day or before was essential; for goods, agreed before the contract was concluded. -/
  essentialDate : Bool
  deriving DecidableEq, Repr

/-- Whether the consumer may leave the contract. [RDLEG:2007:1 art. 66-bis] «Si el empresario no cumple su obligación de entrega, el consumidor o usuario lo emplazará para que cumpla en un plazo adicional
    adecuado a las circunstancias.» «Si el empresario continúa sin cumplir con la entrega o suministro, el consumidor o usuario tendrá derecho a resolver el contrato.»
    «No obstante lo anterior, el consumidor o usuario tendrá derecho a resolver el contrato en el momento en el que se dé alguna de las siguientes situaciones» «El empresario haya
    rechazado entregar los bienes» «para el consumidor o usuario es esencial que la entrega o el suministro se produzca en una fecha determinada o anterior a esta»
    It does not hold for contracts excluded from the rules on conformity, save those of letter a): «Este artículo no será aplicable a los contratos excluidos del ámbito del Título IV
    de este Libro que aparecen relacionados en el apartado 2 del artículo 114, a excepción de los señalados en su apartado a).» -/
def mayLeaveForDelay (due today : Date) (delivered : Bool) (d : Delay) : Bool :=
  !delivered && (d.refused || (decide (due < today) && (d.essentialDate || d.furtherPeriodExpired)))

/-- A late delivery alone does not end the contract: first a further period. -/
theorem lateness_alone_is_not_enough (due today : Date) : mayLeaveForDelay due today false ⟨false, false, false⟩ = false := by simp [mayLeaveForDelay]

/-- Who carries the goods. -/
inductive Carrier where
  | offeredByBusiness | chosenOutsideOffer | orderedByConsumer
  deriving DecidableEq, Repr

/-- Whether a loss falls on the consumer. [RDLEG:2007:1 art. 66-ter] «el riesgo de pérdida o deterioro de éstos se transmitirá al consumidor y usuario cuando él o un tercero por él indicado, distinto del
    transportista, haya adquirido su posesión material. No obstante, en caso de que sea el consumidor y usuario el que encargue el transporte de los bienes o el transportista elegido no
    estuviera entre los propuestos por el empresario, el riesgo se transmitirá al consumidor y usuario con la entrega de los bienes al transportista, sin perjuicio de sus derechos frente a
    éste.» -/
def riskOnConsumer (c : Carrier) (handedToCarrier inConsumersHands : Bool) : Bool :=
  match c with
  | .offeredByBusiness => inConsumersHands
  | _ => handedToCarrier || inConsumersHands

/-- A parcel lost in the post is the loss of the business if the carrier was one of those it proposed. -/
theorem lost_parcel : riskOnConsumer .offeredByBusiness true false = false ∧ riskOnConsumer .orderedByConsumer true false = true := by decide

/-! ## Health of the consumer -/

/-- Terms that shut out a person for health. [RDLEG:2007:1 art. da-unica] «Serán nulas aquellas cláusulas, estipulaciones, condiciones o pactos que excluyan a una de las partes por tener VIH/SIDA u otras condiciones de
    salud.» «Serán nulas aquellas cláusulas, estipulaciones, condiciones o pactos que excluyan a una de las partes por haber padecido cáncer antes de la fecha de suscripción del contrato o negocio jurídico,
    una vez que hayan transcurrido cinco años desde la finalización del tratamiento radical sin recaída posterior.» A waiver of this is void too.
    Reading adopted: on the day on which the five years are completed they have not yet passed. The Government can change the period by decree. -/
def cancerFiveYearsPassed (endOfTreatment signing : Date) (relapse : Bool) : Bool := !relapse && decide (civilExpiry endOfTreatment (.years 5) < signing)

/-- Whether the business is forbidden to ask about a past cancer. [RDLEG:2007:1 art. da-unica] «no se podrá solicitar a la persona consumidora información oncológica una vez que hayan transcurrido cinco años desde la finalización del tratamiento radical sin
    recaída posterior». Before that the provision neither forbids nor allows it: `none`. -/
def askingAboutCancerForbidden (endOfTreatment signing : Date) (relapse : Bool) : Option Bool := if cancerFiveYearsPassed endOfTreatment signing relapse then some true else none

/-- Why a clause shuts a person out. -/
inductive HealthGround where
  | hivOrOtherHealthCondition
  | pastCancer (endOfTreatment : Date) (relapse : Bool)
  deriving DecidableEq, Repr

/-- Whether the exclusion is void. Within the five years, or after a relapse, paragraph 2 does not void it; whether a past cancer is then one of the other conditions of health of paragraph 1 the text does not say: `none`. -/
def HealthGround.exclusionVoid (g : HealthGround) (signing : Date) : Option Bool :=
  match g with
  | .hivOrOtherHealthCondition => some true
  | .pastCancer e r => if cancerFiveYearsPassed e signing r then some true else none

theorem cancer_example :
    (HealthGround.pastCancer ⟨2021, 12, 28⟩ false).exclusionVoid ⟨2026, 12, 29⟩ = some true ∧ (HealthGround.pastCancer ⟨2021, 12, 29⟩ false).exclusionVoid ⟨2026, 12, 29⟩ = none ∧
    HealthGround.hivOrOtherHealthCondition.exclusionVoid ⟨2026, 12, 29⟩ = some true := by decide

/-! ## A chosen foreign law -/

/-- Links of the contract with the European Economic Area that art. 67 names. -/
structure EuropeanLink where
  /-- The business is active in a member state, or directs its activity there, and the contract falls within that activity. -/
  businessActiveThere : Bool
  /-- The contract is about an immovable that lies in a member state. -/
  immovableThere : Bool
  /-- The goods are to be used, the right exercised or the performance made there, the contract was concluded there at least in part, or a party is a citizen of a member state. -/
  useConclusionOrCitizen : Bool
  deriving DecidableEq, Repr

/-- Whether the rules on unfair terms (arts. 82 to 91) hold whatever law the parties chose. [RDLEG:2007:1 art. 67] «serán aplicables a los consumidores y usuarios, cualquiera que sea la ley elegida por las partes para regir el contrato, cuando éste mantenga una estrecha relación con el territorio de un Estado miembro del
    Espacio Económico Europeo» The links are examples («en particular»), so without one of them the answer stays open: `none`. -/
def EuropeanLink.unfairTermsRulesHold (l : EuropeanLink) : Option Bool := if l.businessActiveThere || l.immovableThere then some true else none

/-- The same for the rules on conformity (arts. 114 to 126). [RDLEG:2007:1 art. 67] «cuando el bien haya de utilizarse, ejercitarse el derecho o realizarse la prestación en alguno de los Estados miembros de la Unión Europea, o el contrato se hubiera celebrado total o parcialmente en cualquiera de ellos, o una de las partes
    sea ciudadano de un Estado miembro» -/
def EuropeanLink.conformityRulesHold (l : EuropeanLink) : Option Bool := if l.useConclusionOrCitizen then some true else none

/-! ## Interest on sums that the business must give back -/

/-- When the special interest is owed. -/
structure RefundCase where
  /-- The clause means the same as one already held unfair by the Supreme Court, by a final judgment entered in the register or by the Court of Justice of the Union. -/
  clauseAlreadyVoid : Bool
  businessSoughtSolution : Bool
  /-- The refund is missing for a justified cause or one that is not the fault of the business. -/
  justified : Bool
  deriving DecidableEq, Repr

def RefundCase.specialInterest (c : RefundCase) : Bool := c.clauseAlreadyVoid && !c.businessSoughtSolution && !c.justified

/-- The yearly rate in hundredths of a basis point (1 000 000 is 100 %), `legal` being the legal interest in basis points.
    [RDLEG:2007:1 art. 19] «un interés anual igual al del interés legal del dinero vigente en el momento en que se devengue, incrementado en el 50 por 100» «No obstante, transcurridos dos años desde la condena
    a la restitución de cantidades, el interés anual no podrá ser inferior al 20 por 100.» It runs from the payment: «Será término inicial del cómputo de dichos intereses la fecha del abono por los
    consumidores y usuarios de las cantidades que deban ser restituidas por el empresario.» «No habrá lugar a la indemnización por mora del empresario cuando la falta de restitución
    debida por el empresario a los consumidores y usuarios esté fundada en una causa justificada o que no le fuere imputable.» The article has this wording since 3 April 2025. -/
def refundRate (legal : BasisPoints) (condemned day : Date) : Nat :=
  if civilExpiry condemned (.years 2) < day then max (legal * 150) 200000 else legal * 150

/-- The rate never falls after two years; with a legal interest of 3.25 % it jumps from 4.875 % to 20 %. -/
theorem refund_rate_rises (legal : BasisPoints) (c day : Date) : legal * 150 ≤ refundRate legal c day := by
  unfold refundRate; split
  · exact Nat.le_max_left _ _
  · exact Nat.le_refl _

theorem refund_rate_example : refundRate 325 ⟨2024, 5, 10⟩ ⟨2026, 5, 10⟩ = 48750 ∧ refundRate 325 ⟨2024, 5, 10⟩ ⟨2026, 5, 11⟩ = 200000 := by decide

/-! ## Fines -/

inductive Gravity where
  | light | serious | verySerious
  deriving DecidableEq, Repr

/-- Some of the infringements of art. 47. -/
inductive Infringement where
  | priceRules | unrequestedGoods | informationOrLabelling | hinderedInspection | unfairTerms | hinderedExit | unfairPractice | refusedCash | customerService | offPremises
  | distanceTermsOrWithdrawal | afterSalesOrGuarantee | discriminationOfVulnerable
  deriving DecidableEq, Repr

/-- The starting point, before the circumstances that raise or lower it.
    [RDLEG:2007:1 art. 48] «Las infracciones de los apartados f), g), i), k), m), n), ñ), p), q) y t) del artículo 47 se calificarán como leves, salvo que tengan la consideración de graves»
    «Las infracciones de los apartados d), e), h), j), l) o), r) y s) se calificarán como graves, salvo que tengan la consideración de muy graves»
    [RDLEG:2007:1 art. 47] «La introducción o existencia de cláusulas abusivas en los contratos, así como la no remoción de sus efectos» «La negativa a aceptar el pago en efectivo como medio de pago dentro
    de los límites establecidos por la normativa tributaria» «la negativa u obstrucción al ejercicio del derecho de desistimiento» -/
def Infringement.start : Infringement → Gravity
  | .unrequestedGoods | .unfairTerms | .offPremises | .distanceTermsOrWithdrawal | .afterSalesOrGuarantee | .discriminationOfVulnerable => .serious
  | _ => .light

/-- Aggravating circumstances raise it by one grade, a diligent repair before the procedure lowers it by one. [RDLEG:2007:1 art. 48] «serán calificadas respectivamente como graves o muy graves si concurriere alguna
    de las siguientes circunstancias» «se considerarán respectivamente como leve o grave si antes de iniciarse el procedimiento sancionador el responsable corrigiera diligentemente las irregularidades en que
    consista la infracción siempre que no haya causado perjuicios directos» The lowering is shut out for continued infringements, habitual practice and risks to health; the fine is then taken from the highest part of the range. -/
def Gravity.raised : Gravity → Gravity
  | .light => .serious
  | _ => .verySerious

def Gravity.lowered : Gravity → Gravity
  | .verySerious => .serious
  | _ => .light

/-- Lowest and highest fine; the highest can reach the given multiple of the illicit gain.
    [RDLEG:2007:1 art. 49] «Infracciones leves: entre 150 y 10.000 euros, pudiéndose sobrepasar esas cantidades hasta alcanzar entre dos y cuatro veces el beneficio ilícito obtenido.» «Infracciones graves: entre
    10.001 y 100.000 euros pudiéndose sobrepasar esas cantidades hasta alcanzar entre cuatro y seis veces el beneficio ilícito obtenido.» «Infracciones muy graves: ente 100.001 y 1.000.000 de euros,
    pudiéndose sobrepasar esas cantidades hasta alcanzar entre seis y ocho veces el beneficio ilícito obtenido.» If the fine would be out of proportion to the means of the business the range of a lower grade
    can be used: «No obstante, cuando la aplicación de los rangos indicados anteriormente conlleve la imposición de una sanción desproporcionada en relación con la capacidad económica del infractor se podrá
    utilizar el rango asignado a la calificación de un menor nivel de gravedad» -/
def fineRange (g : Gravity) (illicitGain : NatCents) : NatCents × NatCents :=
  match g with
  | .light => (euros 150, max (euros 10000) (4 * illicitGain))
  | .serious => (euros 10001, max (euros 100000) (6 * illicitGain))
  | .verySerious => (euros 100001, max (euros 1000000) (8 * illicitGain))

/-- A graver grade never has a lower ceiling, whatever the gain. -/
theorem ceilings_rise (gain : NatCents) (g : Gravity) : (fineRange g gain).2 ≤ (fineRange g.raised gain).2 := by
  cases g <;> simp only [fineRange, Gravity.raised, euros] <;> unfold NatCents at * <;> omega

/-- The test of art. 49.1 by its letter: the infringement must not pay better than not complying with the rules that it infringes.
    [RDLEG:2007:1 art. 49] «La imposición de sanciones deberá garantizar, en cualquier circunstancia, que la comisión de una infracción no resulte más beneficiosa para la parte infractora que el incumplimiento
    de las normas infringidas.» -/
def sanctionTestLiteral (gainFromInfringing gainFromNotComplying : Int) : Prop := gainFromInfringing ≤ gainFromNotComplying

/-- FINDING: the sentence that should make sanctions bite compares the infringement with itself: to infringe a rule is not to comply with it, so both gains are the same number and
    the test is passed even without any fine. The sense needs the word compliance where the text says non-compliance. -/
theorem literal_test_is_empty (gain : Int) : sanctionTestLiteral gain gain := Int.le_refl _

/-- Years after which the infringement can no longer be punished. [RDLEG:2007:1 art. 52] «Las infracciones muy graves prescribirán a los cinco años, las graves a los tres años y las leves al año.» The time starts when
    the infringement shows: «no comenzará a computar hasta que esta se manifieste o exteriorice» -/
def Gravity.limitationYears : Gravity → Nat
  | .light => 1
  | .serious => 3
  | .verySerious => 5

/-- The clause on how the consumer may leave: hindering him is a light infringement, writing the same obstacle into the contract as an unfair term a serious one. -/
theorem same_obstacle_two_grades : Infringement.hinderedExit.start = .light ∧ Infringement.unfairTerms.start = .serious := by decide

end SpanishLaw.Business.Consumers
