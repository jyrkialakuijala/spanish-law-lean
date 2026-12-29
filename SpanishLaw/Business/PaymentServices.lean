import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days
import SpanishLaw.Core.OpenTexture

/-!
# Payment services: cards, transfers, direct debits

Who bears a payment that was not authorised, how soon it must be reported and given back, refunds of direct debits, time of execution, revocation, wrong account numbers, fees, and changes of the framework contract.
Paper cheques and bills are not payment services (`Business/BillsAndCheques`); accounts are in `Business/BankAccounts`; value dates, changes of rates, payment institutions and electronic money in `Business/PaymentAccounts`.

COVERS RDL:2018:19 1-4, 28, 30, 32-36, 40-46, 48-55, 57-60, 62, 64, 68-69
LEFT OUT RDL:2018:19 2: which rules of the title on information hold for other currencies and countries; no discrimination of users
LEFT OUT RDL:2018:19 1, 5-27, 29, 31, 37-39, 47, 56, 61, 63, 65-67: licence and supervision, information in detail, relations between providers, blocked sums for cards, data, security reports
LEFT OUT RDL:2018:19 3, 4, 32, 34, 35, 40, 42, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 60, 68, 69: definitions and exclusions beyond those used, initiation services, special agreements of detail, value dates (in `PaymentAccounts`), proof by the provider
LEFT OUT RDL:2018:19 46: the last exceptions are repeated for fraud, which `Loss.payerBears` puts first
LEFT OUT RDL:2018:19 33, 41, 43, 58, 59, 62: form of the proposal, interest and exchange rates (in `PaymentAccounts`), data beyond the identifier
-/

namespace SpanishLaw.Business.PaymentServices

open SpanishLaw.Core

/-! ## Users and scope -/

inductive User where
  | consumer
  /-- Fewer than ten persons and a turnover or balance of no more than two million euros at the conclusion of the contract; natural persons with a business too. -/
  | microenterprise
  | other
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 3] «Consumidor: una persona física que, en los contratos de servicios de pago objeto de este real decreto-ley, actúa con fines ajenos a su actividad económica, comercial o profesional.» «ocupa a menos de diez personas y cuyo volumen de negocios anual o cuyo balance general anual no supera los dos millones de euros» -/
def classify (naturalPerson privatePurpose : Bool) (workers : Nat) (turnover balance : NatCents) : User :=
  if naturalPerson && privatePurpose then .consumer
  else if workers < 10 ∧ (turnover ≤ euros 2000000 ∨ balance ≤ euros 2000000) then .microenterprise
  else .other

inductive Means where
  | card | transfer | directDebit | onlinePayment
  | cashHandedOver
  | paperCheque | paperBill
  /-- Vouchers and cards that work only in the shops of the issuer, a limited network or for a very limited range. -/
  | limitedNetwork
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 1] «Ejecución de adeudos domiciliados» «Ejecución de operaciones de pago mediante tarjeta de pago o dispositivo similar.» «Ejecución de transferencias, incluidas las órdenes permanentes.»
    [RDL:2018:19 art. 4] «las operaciones de pago efectuadas exclusivamente en efectivo y directamente del ordenante al beneficiario, sin intervención de ningún intermediario» «Cheques en papel regulados por el Convenio de Ginebra» «Efectos en papel con arreglo al Convenio de Ginebra» «los servicios basados en instrumentos de pago específicos que solo se pueden utilizar de forma limitada» -/
def Means.covered : Means → Bool
  | .card | .transfer | .directDebit | .onlinePayment => true
  | .cashHandedOver | .paperCheque | .paperBill | .limitedNetwork => false

/-- Where the providers of payer and payee are; one at least is in Spain. -/
inductive Providers where
  /-- All in Spain or another state of the Union, or there is only one. -/
  | inUnion
  | oneOutsideUnion
  deriving DecidableEq, Repr

/-- Rules of title III, by article and paragraph, that do not hold for the Spanish part of a payment because of the currency or the place of a provider.
    [RDL:2018:19 art. 2] «cuando al menos uno de los proveedores de servicios de pago que intervengan en la operación de pago esté situado en España y el otro esté situado en la Unión Europea» «y el título III, salvo los artículos 53 a 57.»
    «cualquiera que sea la moneda en la que se efectúe» «en las que alguno de los proveedores de servicios de pago esté situado fuera de la Unión Europea» «y el título III, salvo el artículo 35.2, 35.3 y los artículos 48, 49 y 53, el artículo 55.1, y los artículos 60 y 63.» -/
def Providers.notApplied (w : Providers) (currencyOfMemberState : Bool) (article paragraph : Nat) : Bool :=
  match w with
  | .inUnion => !currencyOfMemberState && decide (53 ≤ article ∧ article ≤ 57)
  | .oneOutsideUnion => [48, 49, 53, 60, 63].contains article || (article == 35 && (paragraph == 2 || paragraph == 3)) || (article == 55 && paragraph == 1)

/-- With a provider outside the Union the rules on payments that were not authorised (43 to 46) still hold, those on refunds of debits and on wrong execution do not. -/
theorem outside_union (c : Bool) :
    Providers.oneOutsideUnion.notApplied c 45 1 = false ∧ Providers.oneOutsideUnion.notApplied c 46 1 = false ∧
    Providers.oneOutsideUnion.notApplied c 48 1 = true ∧ Providers.oneOutsideUnion.notApplied c 60 1 = true := by cases c <;> decide

/-- Rules from which a contract can depart, or not. -/
inductive Rule where
  /-- The whole title on information, changes and end of the framework contract (28 to 33). -/
  | informationAndChanges
  /-- Fees only for services asked for, none for information, corrections and prevention (35.1). -/
  | fees
  /-- No surcharge of the payee for a means of payment (35.3). -/
  | surcharge
  /-- Withdrawal of the consent (36.3), liability of initiation services (61). -/
  | withdrawal | initiationService
  /-- Proof (44), liability of the payer (46), refunds (48), revocation (52), liability for execution (60). -/
  | proof | payerLiability | refund | revocation | execution
  /-- Eight weeks and ten days (49), thirteen months (43). -/
  | refundTerm | noticeTerm
  /-- Refund of what was not authorised (45), value date (58). -/
  | refundUnauthorised | valueDate
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 34] «Cuando el usuario de servicios de pago no sea un consumidor ni una microempresa, las partes podrán convenir que no se apliquen, total o parcialmente, los artículos 35.1, 36.3, 44, 46, 48, 52, 60 y 61 del presente título. También podrán convenir las partes que no se aplique total o parcialmente el artículo 49 y un plazo distinto del que se establece en el artículo 43 cuando el usuario de servicios de pago
    no sea un consumidor.» Instruments for small sums (`smallSum`) have exceptions of their own.
    [RDL:2018:19 art. 28] «Cuando el usuario del servicio de pago no sea un consumidor ni microempresa, las partes en las operaciones y contratos mencionados en el apartado anterior podrán acordar que no se aplique, en todo o en parte, este título y sus disposiciones de desarrollo.» -/
def mayDepart (u : User) (r : Rule) : Bool :=
  match r with
  | .informationAndChanges | .fees | .withdrawal | .initiationService | .proof | .payerLiability | .refund | .revocation | .execution => u == .other
  | .refundTerm | .noticeTerm => u != .consumer
  | .refundUnauthorised | .valueDate | .surcharge => false

/-- With a consumer none of this can be agreed away, but for instruments for small sums and for times of execution in other currencies (54). -/
theorem consumer_protected (r : Rule) : mayDepart .consumer r = false := by cases r <;> rfl

/-- Whether an instrument is for small sums only. [RDL:2018:19 art. 34] «solo afecten a operaciones de pago individuales no superiores a 30 euros, o que tengan un límite de gasto de 150 euros o bien permitan almacenar fondos que no exceden en ningún momento la cantidad de 150 euros» «Para las operaciones de pago a nivel nacional, los límites del apartado anterior se elevarán al doble de las cantidades allí indicadas. Para los instrumentos
    de pago en modalidad de prepago los límites serán de 500 euros.» Reading adopted: 500 euros for what is stored on a prepaid instrument. -/
def smallSum (perPayment spendingLimit stored : Option NatCents) (national prepaid : Bool) : Bool :=
  let k := if national then 2 else 1
  let within (x : Option NatCents) (l : NatCents) : Bool := match x with | none => false | some v => decide (v ≤ l)
  within perPayment (k * euros 30) || within spendingLimit (k * euros 150) || within stored (if prepaid then euros 500 else k * euros 150)

/-- What may be agreed with any user, a consumer too, for an instrument for small sums. -/
inductive SmallSumTerm where
  /-- No duty to report the loss, no free means to do so, loss after the notice stays with the user. -/
  | noNoticeOfLoss
  /-- No proof by the provider, no refund of what was not authorised, no limit of 50 euros. -/
  | noProtectionIfUnauthorised
  /-- No message on a refused order. -/
  | silentRefusal
  /-- No revocation after the order was sent. -/
  | noRevocation
  | otherExecutionTime
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 34] «si el instrumento de pago no permite su bloqueo ni impedir futuras utilizaciones» «si el instrumento de pago se utiliza de forma anónima o el proveedor de servicios de pago es incapaz, por otros motivos intrínsecos del propio instrumento de pago, de demostrar que la operación de pago ha sido autorizada» «si la no ejecución resulta evidente en el contexto de que se trate» «el ordenante no pueda revocar la orden de pago una vez que la haya transmitido»
    «se apliquen otros períodos de ejecución.» -/
def SmallSumTerm.allowed (t : SmallSumTerm) (cannotBeBlocked anonymousOrUnprovable refusalEvident : Bool) : Bool :=
  match t with
  | .noNoticeOfLoss => cannotBeBlocked
  | .noProtectionIfUnauthorised => anonymousOrUnprovable
  | .silentRefusal => refusalEvident
  | .noRevocation | .otherExecutionTime => true

/-- The article on which art. 34.4 suspends for electronic money when the provider cannot block the account. -/
def citedForElectronicMoney : List Nat := [445, 456]

/-- FINDING: [RDL:2018:19 art. 34] By paragraph 4 «los artículos 445 y 456 de este Real Decreto-ley» do not apply to electronic money that cannot be blocked. The act has no such articles; its last article is 72. Arts. 45 and 46 on payments that were not authorised must be meant. -/
theorem dead_reference : citedForElectronicMoney.all (fun n => decide (n ≤ 72)) = false := by decide

/-! ## Payments that were not authorised -/

/-- [RDL:2018:19 art. 36] «Las operaciones de pago se considerarán autorizadas cuando el ordenante haya dado el consentimiento para su ejecución. A falta de tal consentimiento la operación de pago se considerará no autorizada.» The form of consent is agreed between payer and provider; it can be withdrawn «pero no después de la irrevocabilidad a que se refiere el artículo 52.» -/
def authorised (consentInAgreedForm withdrawnInTime : Bool) : Bool := consentInAgreedForm && !withdrawnInTime

/-- Whether the user can still have the payment corrected. `learnt`, `told`: when he learnt of it and told the provider. `delayJustified`: he told without undue delay after he learnt.
    [RDL:2018:19 art. 43] «únicamente si el usuario de servicios de pago se lo comunica sin demora injustificada, en cuanto tenga conocimiento de cualquiera de dichas operaciones que sea objeto de reclamación, incluso las cubiertas por el artículo 60, y, en todo caso, dentro de un plazo máximo de trece meses contados desde la fecha del adeudo. Los plazos para la notificación establecidos en el párrafo primero no se aplicarán cuando el proveedor
    de servicios de pago no le haya proporcionado ni puesto a su disposición la información sobre la operación de pago» -/
def noticeInTime (debited told : Date) (withoutUndueDelay : Finding) (providerInformed : Bool) : Option Bool :=
  if !providerInformed then some true
  else if civilExpiry debited (.months 13) < told then some false
  else withoutUndueDelay.decide true false

/-- After thirteen months the claim is gone whatever the user knew, unless he was never informed. -/
theorem thirteen_months (d t : Date) (f : Finding) (h : civilExpiry d (.months 13) < t) :
    noticeInTime d t f true = some false ∧ noticeInTime d t f false = some true := by simp [noticeInTime, h]

/-- What happened with a payment that was not authorised. -/
structure Loss where
  amount : NatCents
  /-- The instrument was lost, stolen or misappropriated by a third person. -/
  lostOrStolen : Bool
  payerFraud : Bool
  /-- The payer broke his duties of art. 41 (care for the credentials, notice without delay) on purpose or by gross negligence. The provider must prove it. -/
  grossBreach : Finding
  /-- The payment was made after the payer had reported the loss. -/
  afterNotice : Bool
  /-- The provider had no means ready for such a notice at all times. -/
  noMeansOfNotice : Bool
  /-- The provider of the payer asked for authentication with two independent elements. -/
  strongAuthentication : Bool
  /-- The payer could not notice the loss before the payment. -/
  undetectable : Bool
  /-- Caused by staff, an agent, a branch or a subcontractor of a provider. -/
  causedByProvider : Bool
  /-- Made at a distance with only the data printed on the instrument, reported without delay. -/
  onlyPrintedData : Bool

/-- The most that the payer bears; the text says “podrá quedar obligado”, so the contract can leave him less.
    [RDL:2018:19 art. 46] «el ordenante podrá quedar obligado a soportar, hasta un máximo de 50 euros, las pérdidas derivadas de operaciones de pago no autorizadas resultantes de la utilización de un instrumento de pago extraviado, sustraído o apropiado indebidamente por un tercero, salvo que: a) al ordenante no le resultara posible detectar la pérdida, la sustracción o la apropiación indebida de un instrumento de pago antes de un pago, salvo cuando el
    propio ordenante haya actuado fraudulentamente, o b) la pérdida se debiera a la acción o inacción de empleados o de cualquier agente, sucursal o entidad de un proveedor de servicios de pago al que se hayan externalizado actividades.» «El ordenante soportará todas las pérdidas derivadas de operaciones de pago no autorizadas si el ordenante ha incurrido en tales pérdidas por haber actuado de manera fraudulenta o por haber incumplido, deliberadamente o por
    negligencia grave, una o varias de las obligaciones que establece el artículo 41.» «En todo caso, el ordenante quedará exento de toda responsabilidad en caso de sustracción, extravío o apropiación indebida de un instrumento de pago cuando las operaciones se hayan efectuado de forma no presencial utilizando únicamente los datos de pago impresos en el propio instrumento, siempre que no se haya producido fraude o negligencia grave por su parte»
    «Si el proveedor de servicios de pago del ordenante no exige autenticación reforzada de cliente, el ordenante solo soportará las posibles consecuencias económicas en caso de haber actuado de forma fraudulenta.» «Salvo en caso de actuación fraudulenta, el ordenante no soportará consecuencia económica alguna por la utilización, con posterioridad a la notificación a que se refiere el artículo 41.b), de un instrumento de pago extraviado o sustraído.»
    «Si el proveedor de servicios de pago no tiene disponibles medios adecuados para que pueda notificarse en todo momento el extravío o la sustracción de un instrumento de pago» he is not liable either, except for fraud.
    [RDL:2018:19 art. 44] «Corresponderá al proveedor de servicios de pago, incluido, en su caso, el proveedor de servicios de iniciación de pagos, probar que el usuario del servicio de pago cometió fraude o negligencia grave.» So an open question counts for the payer. -/
def Loss.payerBears (l : Loss) : NatCents :=
  if l.payerFraud then l.amount
  else if l.afterNotice || l.noMeansOfNotice || !l.strongAuthentication then 0
  else if l.grossBreach == .established then l.amount
  else if !l.lostOrStolen || l.undetectable || l.causedByProvider || l.onlyPrintedData then 0
  else min l.amount (euros 50)

/-- Without fraud and gross negligence never more than 50 euros. -/
theorem at_most_fifty (l : Loss) (hf : l.payerFraud = false) (hg : l.grossBreach ≠ .established) : l.payerBears ≤ euros 50 := by
  have hg' : (l.grossBreach == .established) = false := by cases h : l.grossBreach <;> simp_all
  simp only [Loss.payerBears, hf, hg']
  repeat (first | split | exact Nat.zero_le _ | exact Nat.min_le_right _ _ | contradiction)

/-- Without strong authentication not even gross negligence harms the payer. -/
theorem no_strong_authentication (l : Loss) (hf : l.payerFraud = false) (h : l.strongAuthentication = false) : l.payerBears = 0 := by
  simp [Loss.payerBears, hf, h]

/-- After the notice he bears nothing. -/
theorem nothing_after_notice (l : Loss) (hf : l.payerFraud = false) (h : l.afterNotice = true) : l.payerBears = 0 := by
  simp [Loss.payerBears, hf, h]

/-- What the provider gives back. [RDL:2018:19 art. 45] «el proveedor de servicios de pago del ordenante devolverá a éste el importe de la operación no autorizada» and brings the account back to its state before. -/
def Loss.refund (l : Loss) : NatCents := l.amount - l.payerBears

/-- Data taken by deceit from a payer who was not grossly negligent: no lost instrument, so he bears nothing. A card stolen from a bag and used with the number that was kept apart: 50 euros. -/
example :
    (Loss.mk (euros 3000) false false .denied false false true false false false).payerBears = 0 ∧
    (Loss.mk (euros 3000) true false .denied false false true false false false).payerBears = euros 50 ∧
    (Loss.mk (euros 3000) true false .established false false true false false false).payerBears = euros 3000 := by decide

/-- Last day for the refund. [RDL:2018:19 art. 45] «de inmediato y, en cualquier caso, a más tardar al final del día hábil siguiente a aquel en el que haya observado o se le haya notificado la operación, salvo cuando el proveedor de servicios de pago del ordenante tenga motivos razonables para sospechar la existencia de fraude y comunique dichos motivos por escrito al Banco de España»
    [RDL:2018:19 art. 3] «Día hábil: día de apertura comercial, a los efectos necesarios para la ejecución de una operación de pago, de los proveedores»: the days closed at the place besides weekends and national holidays are in `p`. -/
def refundBy (p : Place) (told : Date) (fraudReportedToBank : Bool) : Option Date :=
  if fraudReportedToBank then none else some (adminDaysExpiry p told 1)

/-- Duties of the user: [RDL:2018:19 art. 41] «tomará todas las medidas razonables a fin de proteger sus credenciales de seguridad personalizadas» «lo notificará al proveedor de servicios de pago o a la entidad que este designe, sin demora indebida en cuanto tenga conocimiento de ello.»
    Of the issuer: [RDL:2018:19 art. 42] «Se abstendrá de enviar instrumentos de pago que no hayan sido solicitados, salvo en caso de que deba sustituirse un instrumento de pago ya entregado» «El proveedor de servicios de pago soportará los riesgos derivados del envío de un instrumento de pago al usuario» -/
def maySendCard (requested replacesOld : Bool) : Bool := requested || replacesOld

/-- Whether the record of the card is enough proof of consent or gross negligence. [RDL:2018:19 art. 44] «no bastará, necesariamente, para demostrar que la operación de pago fue autorizada por el ordenante, ni que éste ha actuado de manera fraudulenta o incumplido deliberadamente o por negligencia grave» The provider must show that the payment «fue autenticada, registrada con exactitud y contabilizada, y que no se vio afectada por un fallo técnico» -/
def providerProved (authenticated recorded noTechnicalFault moreThanTheRecord : Bool) : Bool :=
  authenticated && recorded && noTechnicalFault && moreThanTheRecord

/-- Strong authentication is due: [RDL:2018:19 art. 68] «acceda a su cuenta de pago en línea; b) inicie una operación de pago electrónico; c) realice por un canal remoto cualquier acción que pueda entrañar un riesgo de fraude en el pago u otros abusos.» with the exceptions of the European technical standard.
    [RDL:2018:19 art. 3] «basada en la utilización de dos o más elementos categorizados como conocimiento (algo que solo conoce el usuario), posesión (algo que solo posee el usuario) e inherencia (algo que es el usuario)» -/
def isStrong (knowledge possession inherence independent : Bool) : Bool :=
  independent && ((knowledge && possession) || (knowledge && inherence) || (possession && inherence))

/-- Blocking of a card: [RDL:2018:19 art. 40] «Siempre que se haya acordado en el contrato marco, el proveedor de servicios de pago podrá reservarse el derecho de bloquear el instrumento de pago por razones objetivamente justificadas relacionadas con la seguridad del instrumento de pago, la sospecha de una utilización no autorizada o fraudulenta del mismo o, en caso de que esté asociado a una línea de crédito, un aumento significativo del riesgo de que el ordenante pueda ser incapaz»
    of paying. -/
def mayBlock (agreed securityOrFraud creditLine insolvencyRisk : Bool) : Bool := agreed && (securityOrFraud || (creditLine && insolvencyRisk))

/-! ## Refund of authorised payments that the payee started -/

/-- Whether the payer gets back an authorised payment that the payee started. `sepaDebit`: a direct debit in euros under the European regulation named there. `excluded`: agreed in the framework contract, consent given to his own provider, and information on the payment four weeks before.
    [RDL:2018:19 art. 48] «que la autorización no especificase, en el momento en que se dio, el importe exacto de la operación de pago; b) que el importe supere el que el ordenante podía esperar razonablemente teniendo en cuenta las anteriores pautas de gasto, las condiciones del contrato marco y las circunstancias pertinentes al caso.» «el ordenante tendrá un derecho incondicional de devolución dentro de los plazos establecidos en el artículo 49.»
    «En todo caso, el ordenante y el proveedor de servicios de pago podrán convenir en el contrato marco que aquél no tenga derecho de reembolso»
    [RDL:2018:19 art. 49] «durante un plazo de ocho semanas contadas a partir de la fecha de adeudo de los fondos en su cuenta.» -/
def mayAskRefund (sepaDebit exactAmountUnknown : Bool) (moreThanExpected : Finding) (excluded : Bool) (debited asked : Date) : Option Bool :=
  if excluded || (Span.days 56).lastDay debited < asked then some false
  else if sepaDebit then some true
  else if !exactAmountUnknown then some false
  else moreThanExpected.decide true false

/-- Answer to the request: [RDL:2018:19 art. 49] «En el plazo de diez días hábiles desde la recepción de una solicitud de devolución, el proveedor de servicios de pago deberá devolver el importe íntegro de la operación de pago o bien comunicar al ordenante las razones objetivas que justifican su denegación» -/
def refundAnswerBy (p : Place) (asked : Date) : Date := adminDaysExpiry p asked 10

/-- A direct debit of 2 March 2026: given back without a reason until 27 April; if it was never authorised, until 2 April 2027. -/
theorem direct_debit_example :
    mayAskRefund true false .denied false ⟨2026, 3, 2⟩ ⟨2026, 4, 27⟩ = some true ∧ mayAskRefund true false .denied false ⟨2026, 3, 2⟩ ⟨2026, 4, 28⟩ = some false ∧
    noticeInTime ⟨2026, 3, 2⟩ ⟨2027, 4, 2⟩ .established true = some true ∧ noticeInTime ⟨2026, 3, 2⟩ ⟨2027, 4, 3⟩ .established true = some false := by decide

/-! ## Execution -/

/-- Day on which an order counts as received; `afterCutoff`: after the hour that the provider set near the end of the day.
    [RDL:2018:19 art. 50] «Si el momento de la recepción no es un día hábil para el proveedor de servicios de pago del ordenante, la orden de pago se considerará recibida el siguiente día hábil.» «una hora límite próxima al final del día hábil a partir de la cual cualquier orden de pago que se reciba se considerará recibida el siguiente día hábil.»
    An agreed later day counts instead. -/
def receivedOn (p : Place) (sent : Date) (afterCutoff : Bool) (agreedDay : Option Date) : Date :=
  match agreedDay with
  | some d => rollForward p.adminDay searchDays d
  | none => if afterCutoff then adminDaysExpiry p sent 1 else rollForward p.adminDay searchDays sent

/-- Day until whose end the money must be with the provider of the payee, for payments in euros. [RDL:2018:19 art. 55] «como máximo al final del día hábil siguiente. No obstante, el plazo señalado podrá prolongarse en un día hábil para las operaciones de pago iniciadas en papel.» Other currencies: a contract can go up to four working days within the Union,
    [RDL:2018:19 art. 54] «dicho plazo no excederá de cuatro días hábiles a contar desde el momento de la recepción de la orden de pago.» -/
def executedBy (p : Place) (received : Date) (onPaper : Bool) : Date := adminDaysExpiry p received (if onPaper then 2 else 1)

/-- An order of a Friday evening after the hour counts as of Monday and arrives on Tuesday. -/
example : receivedOn .plain ⟨2026, 3, 6⟩ true none = ⟨2026, 3, 9⟩ ∧ executedBy .plain ⟨2026, 3, 9⟩ false = ⟨2026, 3, 10⟩ := by decide

/-- Cash paid in: [RDL:2018:19 art. 57] «podrá disponer del importe ingresado desde el mismo momento en que tenga lugar la recepción de los fondos.» for consumers and very small enterprises. With others «se podrá establecer que se disponga del importe ingresado como máximo al día hábil siguiente»: `agreedLater`. The payee can use a transfer at once: [RDL:2018:19 art. 58] «inmediatamente después de que dicho importe haya sido abonado en la cuenta del proveedor de servicios de pago del beneficiario» -/
def cashAvailable (p : Place) (u : User) (agreedLater : Bool) (paidIn : Date) : Date :=
  if u == .other && agreedLater then adminDaysExpiry p paidIn 1 else paidIn

inductive Order where
  /-- Given by the payer himself for execution now. -/
  | direct
  /-- For an agreed later day. -/
  | dated (day : Date)
  | directDebit (day : Date)
  /-- Through an initiation service or with a card to the payee. -/
  | throughPayee
  deriving DecidableEq, Repr

/-- Whether the payer can still revoke the order alone. [RDL:2018:19 art. 52] «El usuario de servicios de pago no podrá revocar una orden de pago después de ser recibida por el proveedor de servicios de pago del ordenante, salvo que se especifique otra cosa en el presente artículo.» «el ordenante no revocará la orden de pago una vez haya dado al proveedor de servicios de iniciación de pagos su consentimiento para iniciar la operación de pago o una vez haya dado su
    consentimiento para que se ejecute la operación de pago al beneficiario.» «el ordenante podrá revocar una orden de pago a más tardar al final del día hábil anterior al día convenido para el adeudo de los fondos en la cuenta del ordenante.» «aquél podrá revocar la orden de pago a más tardar al final del día hábil anterior al día convenido.» Later only by agreement with the providers, and for debits and orders through the payee with him too. -/
def mayRevoke (p : Place) (o : Order) (received : Bool) (today : Date) : Bool :=
  match o with
  | .direct => !received
  | .throughPayee => false
  | .dated d | .directDebit d => decide (today ≤ rollBackward p.adminDay searchDays (d.addDays (-1)))

/-- A debit of Monday can be stopped until Friday. -/
example : mayRevoke .plain (.directDebit ⟨2026, 3, 9⟩) true ⟨2026, 3, 6⟩ = true ∧ mayRevoke .plain (.directDebit ⟨2026, 3, 9⟩) true ⟨2026, 3, 7⟩ = false := by decide

/-- A provider must carry out an order that meets the contract: [RDL:2018:19 art. 51] «éste no podrá negarse a ejecutar una orden de pago autorizada» «salvo que lo prohíba una disposición normativa.» A refusal must be told with its reasons «salvo que otra norma prohíba tal notificación.» -/
def mustExecute (contractConditionsMet forbiddenByLaw : Bool) : Bool := contractConditionsMet && !forbiddenByLaw

inductive Outcome where
  /-- Full amount given back or made good, with charges and interest. -/
  | providerLiable
  /-- The provider only helps to get the money back and gives information for a claim. -/
  | helpOnly
  | noLiability
  deriving DecidableEq, Repr

/-- Payment not executed, badly or late. `wrongIdentifier`: the user gave a wrong account number (even with the right name).
    [RDL:2018:19 art. 60] «el proveedor de servicios de pago del ordenante será responsable frente al ordenante de la correcta ejecución de la operación de pago, a menos que el proveedor de servicios de pago del ordenante pueda demostrar» that the provider of the payee received the money in time; then that one is liable to the payee.
    [RDL:2018:19 art. 59] «Si el identificador único facilitado por el usuario de servicios de pago es incorrecto, el proveedor no será responsable, con arreglo al artículo 60, de la no ejecución o de la ejecución defectuosa de la operación de pago. No obstante, el proveedor de servicios de pago del ordenante se esforzará razonablemente por recuperar los fondos de la operación de pago.» «el proveedor de servicios de pago únicamente será responsable, a los efectos de su
    correcta realización, de la ejecución de operaciones de pago de acuerdo con el identificador único»
    [RDL:2018:19 art. 62] «será responsable frente a su respectivo usuario de todos los gastos que ocasionen»
    [RDL:2018:19 art. 64] «no se aplicará en caso de circunstancias excepcionales e imprevisibles fuera del control de la parte que invoca acogerse a estas circunstancias, cuyas consecuencias hubieran sido inevitables a pesar de todos los esfuerzos en sentido contrario» -/
def badExecution (wrongIdentifier unforeseeable moneyArrivedInTime : Bool) : Outcome :=
  if wrongIdentifier then .helpOnly else if unforeseeable || moneyArrivedInTime then .noLiability else .providerLiable

/-! ## Contract and fees

The rules of this part can be agreed otherwise only with a user who is neither a consumer nor a very small enterprise: `mayDepart`, `Rule.informationAndChanges` and `Rule.fees`. -/

/-- Whether a proposed change binds the user from `effective`. `silenceCounts`: agreed that silence is consent, and highlighted. [RDL:2018:19 art. 33] «con una antelación no inferior a dos meses respecto de la fecha en que entre en vigor la modificación propuesta.» «No obstante, se podrán aplicar de manera inmediata todas aquellas modificaciones que, inequívocamente, resulten más favorables para los usuarios» «Cuando se haya convenido así, el proveedor de
    servicios de pago informará al usuario de servicios de pago de que cabe considerar que ha aceptado la modificación de las condiciones de que se trate en caso de no comunicar al proveedor de servicios de pago su no aceptación con anterioridad a la fecha propuesta de entrada en vigor.» The user can then end the contract free of charge. Interest and exchange rates tied to a reference can change at once if so agreed. -/
def changeBinds (proposed effective : Date) (moreFavourable accepted rejected silenceCounts : Bool) : Bool :=
  moreFavourable || (decide (civilExpiry proposed (.months 2) ≤ effective) && !rejected && (accepted || silenceCounts))

/-- Whether an account contract can be ended by the user on the spot. [RDL:2018:19 art. 32] «El usuario del servicio de pago podrá resolver el contrato marco en cualquier momento, sin necesidad de preaviso alguno.» done «antes de transcurridas 24 horas» «no se aplicará lo previsto en el apartado 1 si el usuario tuviera contratado con el proveedor de servicios de pagos otro producto o servicio financiero para cuya gestión sea necesario mantener abierta una cuenta de pago» -/
def userMayEnd (needsAccountForOtherProduct : Bool) : Bool := !needsAccountForOtherProduct

/-- Fee for the end of the contract: [RDL:2018:19 art. 32] «La resolución de un contrato marco será gratuita para el usuario de servicios de pago a no ser que el contrato haya estado en vigor durante menos de seis meses.» -/
def endingFree (concluded ended : Date) : Bool := decide (civilExpiry concluded (.months 6) ≤ ended)

/-- End by the provider: [RDL:2018:19 art. 32] «De acordarse así en el contrato marco, el proveedor de servicios de pago podrá resolver un contrato marco celebrado por un período indefinido si avisa con una antelación mínima de dos meses.» For basic accounts see `BankAccounts.mayEndBasic`. -/
def providerMayEnd (agreed indefinite : Bool) (notice end_ : Date) : Bool := agreed && indefinite && decide (civilExpiry notice (.months 2) ≤ end_)

inductive Charge where
  /-- For a service that the client asked for or expressly accepted and that was rendered. -/
  | serviceRendered
  | serviceNotRequested
  /-- For information that the law requires, a correction, or a notice. -/
  | legalInformation
  /-- Withdrawal at the counter. -/
  | counterWithdrawal (over65orDisabled33 : Bool)
  /-- A surcharge of the shop for paying with a card. -/
  | surchargeByPayee
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 35] «Sólo podrán percibirse comisiones o repercutirse gastos por servicios solicitados en firme o aceptados expresamente por un cliente y siempre que respondan a servicios efectivamente prestados o gastos habidos.» «no podrán establecer comisiones para la prestación del servicio de retirada de efectivo en ventanilla cuando se trate de personas mayores de sesenta y cinco años o con discapacidad reconocida igual o superior al 33 por ciento.»
    «Los beneficiarios de las operaciones de pago no podrán exigir al ordenante el pago de gastos o cuotas adicionales por la utilización de cualesquiera instrumentos de pago.»
    [RDL:2018:19 art. 30] «no podrá cobrar al usuario del servicio de pago por el suministro de la información» The contract can set fees for an objectively justified refusal, a late revocation and the search for money sent to a wrong number. -/
def Charge.allowed : Charge → Bool
  | .serviceRendered => true
  | .serviceNotRequested | .legalInformation | .surchargeByPayee => false
  | .counterWithdrawal protected_ => !protected_

/-- Each pays his own provider: [RDL:2018:19 art. 35] «el beneficiario pagará los gastos cobrados por su proveedor de servicios de pago y el ordenante abonará los gastos cobrados por su proveedor de servicios de pago.» and the amount arrives whole: [RDL:2018:19 art. 53] «deberán transferir la totalidad del importe de la operación de pago absteniéndose de deducir gasto alguno del importe transferido.» unless the payee agreed that his own provider deducts its fee. -/
def arrives (amount payeeFee : NatCents) (payeeAgreed : Bool) : NatCents := if payeeAgreed then amount - payeeFee else amount

/-- Answer to a complaint: [RDL:2018:19 art. 69] «a más tardar quince días hábiles después de la recepción de la reclamación.» «En cualquier caso, el plazo para la recepción de la respuesta definitiva no excederá de un mes.» -/
def complaintAnsweredBy (p : Place) (received : Date) (exceptional : Bool) : Date :=
  if exceptional then civilExpiry received (.months 1) else adminDaysExpiry p received 15

end SpanishLaw.Business.PaymentServices
