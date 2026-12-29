import SpanishLaw.Core.Money
import SpanishLaw.Core.Days

/-!
# Financial services sold at a distance

Ley 22/2007: withdrawal from contracts on banking, credit, investment, insurance and pensions concluded with consumers only by means of distance communication, and services nobody asked for. The act is repealed from 25 January 2027; the consumer code then has rules of its own on this.

COVERS L:2007:22 2-6
COVERS L:2007:22 9-11, 13-14, 17
LEFT OUT L:2007:22 2, 3: providers abroad and the choice of a foreign law
LEFT OUT L:2007:22 4: which services are financial, by reference to other acts; first of a series of operations
LEFT OUT L:2007:22 6: proof on a durable medium
LEFT OUT L:2007:22 9: change of the means of communication; information after the contract at the consumer's request
LEFT OUT L:2007:22 10: detailed list of market-dependent products; form of the notice
-/

namespace SpanishLaw.Business.DistanceFinancialServices

open SpanishLaw.Core

/-- A contract that is to be tested. -/
structure Deal where
  financialService : Bool
  /-- Negotiated and concluded only by telephone, internet, fax and the like. -/
  onlyAtDistance : Bool
  /-- Natural person acting outside a business or profession. -/
  naturalPersonConsumer : Bool
  /-- An operation under an earlier initial service agreement. -/
  underInitialAgreement : Bool
  deriving DecidableEq, Repr

/-- [L:2007:22 art. 4] «cuando utilice exclusivamente técnicas de comunicación a distancia, incluida la propia celebración del contrato» «las disposiciones de la presente Ley solamente se aplicarán al acuerdo inicial» [L:2007:22 art. 5] «se consideran como consumidores las personas físicas que, en los contratos a distancia, actúan con un propósito ajeno a su actividad
    empresarial o profesional» [L:2007:22 art. 2] «cualesquiera otras que presten servicios financieros» -/
def Deal.governed (d : Deal) : Bool := d.financialService && d.onlyAtDistance && d.naturalPersonConsumer && !d.underInitialAgreement

/-- A signature in the branch takes the contract out of the act. -/
theorem one_meeting_is_enough_to_leave (d : Deal) (h : d.onlyAtDistance = false) : d.governed = false := by simp [Deal.governed, h]

/-- [L:2007:22 art. 3] «La renuncia a los derechos reconocidos por esta Ley a los consumidores es nula» -/
def waiverValid : Bool := false

/-! ## Withdrawal -/

inductive Service where
  | lifeInsurance
  /-- Its price follows markets that the provider does not control: currencies, securities, funds, futures, contracts tied to indices, prices or market interest rates, and contracts joined to one of these so that each depends on the other. -/
  | marketDependent
  /-- The policy holder bears the investment risk, or the guaranteed yield depends on assigned investments. -/
  | investmentInsurance
  /-- Travel, baggage and similar insurance of less than a month, or insurance whose effects end within the period. -/
  | shortInsurance
  /-- Insurance taken out to fulfil a duty to insure. -/
  | mandatoryInsurance
  | pensionPlan
  /-- Assured provident plan (*plan de previsión asegurado*). -/
  | assuredProvidentPlan
  /-- Credit to acquire, keep or improve land or buildings, or secured on them. -/
  | realEstateCredit
  | other
  deriving DecidableEq, Repr

/-- Whether there is a right to withdraw. `fullyPerformedAtRequest`: wholly carried out by both at the express request of the consumer before he withdrew. `beforeNotary`: his declaration was made before a notary who attested that his rights to information were kept.
    [L:2007:22 art. 10] «El derecho de desistimiento no se aplicará a los contratos relativos a» «servicios financieros cuyo precio dependa de fluctuaciones de los mercados financieros que el proveedor no pueda controlar» «los de viaje, equipaje o seguros similares de una duración inferior a un mes» «los que den cumplimiento a una obligación de aseguramiento del tomador» «contratos que se hayan
    ejecutado en su totalidad por ambas partes a petición expresa del consumidor antes de que éste ejerza su derecho de desistimiento» «créditos garantizados ya sea por una hipoteca sobre un bien inmueble o por un derecho sobre un inmueble» «los planes de pensiones» -/
def mayWithdraw (s : Service) (fullyPerformedAtRequest beforeNotary : Bool) : Bool :=
  (match s with | .lifeInsurance | .other => true | _ => false) && !fullyPerformedAtRequest && !beforeNotary

/-- Motor insurance bought by telephone cannot be undone under this act, because the owner had to insure. -/
theorem motor_insurance (f n : Bool) : mayWithdraw .mandatoryInsurance f n = false := by cases f <;> cases n <;> rfl

/-- Last day. `concluded`: day of the contract; for life insurance the day on which he was told that it is concluded. `termsReceived`: day on which he had the terms and the information, `none` if never: then the period has not even begun.
    [L:2007:22 art. 10] «El consumidor dispondrá de un plazo de catorce días naturales para desistir del contrato a distancia, sin indicación de los motivos y sin penalización alguna. El mencionado plazo será de treinta días naturales en el caso de contratos relacionados con seguros de vida.» «salvo en relación con los seguros de vida, en cuyo caso el plazo comenzará cuando se informe al
    consumidor de que el contrato ha sido celebrado» «No obstante, si el consumidor no hubiera recibido las condiciones contractuales y la información contractual indicada en el artículo 7.1, el plazo para ejercer el derecho de desistimiento comenzará a contar el día en que reciba la citada información.» -/
def withdrawalEnds (life : Bool) (concluded : Date) (termsReceived : Option Date) : Option Date :=
  termsReceived.map fun t => civilExpiry (if t ≤ concluded then concluded else t) (.days (if life then 30 else 14))

theorem withdrawal_examples :
    withdrawalEnds false ⟨2026, 12, 1⟩ (some ⟨2026, 11, 25⟩) = some ⟨2026, 12, 15⟩ ∧ withdrawalEnds false ⟨2026, 12, 1⟩ (some ⟨2026, 12, 10⟩) = some ⟨2026, 12, 24⟩ ∧
    withdrawalEnds true ⟨2026, 12, 1⟩ (some ⟨2026, 11, 25⟩) = some ⟨2026, 12, 31⟩ := by decide

/-- FINDING: Ley 22/2007 sets no end for a consumer who never got the terms, while the consumer code ends the right for other distance contracts a year after the first period. The gap rests on a reading: art. 68.3 of the code sends rights of withdrawal without rules of their own
    to its general title, whose art. 71 has twelve months; here the act is taken to have its own rule, that the period has not begun. The rules from 25 January 2027 close the gap, see `newWithdrawalEnds`. -/
theorem no_end_without_terms (life : Bool) (concluded : Date) : withdrawalEnds life concluded none = none := rfl

/-- Last day under the consumer code for contracts concluded from 25 January 2027; `none`: no end. `told`: he was told of the right of withdrawal. Life insurance has no longer period any more.
    [RDLEG:2007:1@2027-01-25 art. 108-ter] «El consumidor dispondrá de un plazo de catorce días naturales para desistir del contrato a distancia» «el plazo de desistimiento expirará en cualquier caso doce meses y catorce días después de la celebración del contrato a distancia. Esta disposición no se aplicará si el consumidor no ha sido
    informado de su derecho de desistimiento»
    Reading adopted: terms that come late open fourteen days, but never beyond the long end; if he was not told of the right there is no end until the terms come. -/
def newWithdrawalEnds (concluded : Date) (termsReceived : Option Date) (told : Bool) : Option Date :=
  let last := civilExpiry (civilExpiry concluded (.months 12)) (.days 14)
  match termsReceived with
  | some t => let e := civilExpiry (if t ≤ concluded then concluded else t) (.days 14); if told && decide (last < e) then some last else some e
  | none => if told then some last else none

theorem new_withdrawal_examples :
    newWithdrawalEnds ⟨2027, 2, 1⟩ (some ⟨2027, 2, 1⟩) true = some ⟨2027, 2, 15⟩ ∧ newWithdrawalEnds ⟨2027, 2, 1⟩ none true = some ⟨2028, 2, 15⟩ ∧ newWithdrawalEnds ⟨2027, 2, 1⟩ none false = none := by decide

/-- Letters of the new list of information that matter for the payment after a withdrawal. -/
inductive Letter where
  | o | p
  deriving DecidableEq, Repr

/-- Whether the letter is about the sum to be paid after a withdrawal. [RDLEG:2007:1@2027-01-25 art. 108-bis] «incluida información relativa al importe que el consumidor pueda tener que abonar» is letter o); letter p) is «La duración contractual mínima del contrato a distancia» -/
def Letter.onSumOwed : Letter → Bool
  | .o => true
  | .p => false

/-- FINDING: the coming rule on payment points to the wrong letter. [RDLEG:2007:1@2027-01-25 art. 108-quater] «Si no demuestra que le ha facilitado la información sobre el importe adeudado conforme al artículo 108 bis.1, letra p)»: that letter is about the shortest duration of the contract; the sum owed is in letter o). -/
theorem wrong_letter_in_108_quater : Letter.p.onSumOwed = false ∧ Letter.o.onSumOwed = true := by decide

/-! ## Settlement -/

/-- Whether another financial contract made at a distance ends with this one. [L:2007:22 art. 10] «se le haya vinculado otro contrato a distancia de servicios financieros prestados por el mismo proveedor o por un tercero, previo acuerdo con el proveedor, dicho contrato adicional también quedará resuelto, sin penalización alguna» -/
def attachedContractEnds (sameProvider thirdPersonByAgreement : Bool) : Bool := sameProvider || thirdPersonByAgreement

/-- Whether arts. 10 and 11 give way to a right of withdrawal in another act, such as that on consumer credit. [L:2007:22 art. 10] «no serán de aplicación a los contratos resueltos como consecuencia del ejercicio del derecho de desistimiento reconocido en otra norma» -/
def givesWay (endedUnderAnotherAct : Bool) : Bool := endedUnderAnotherAct

/-- The most that he pays for the service received until then; the provider may agree to less.
    [L:2007:22 art. 11] «El importe que el consumidor deba pagar no rebasará el importe proporcional de la parte ya prestada del servicio comparada con la cobertura total del contrato, ni será en ningún caso de tal magnitud que equivalga a una penalización.» «El proveedor no podrá exigir pago alguno al consumidor en cualquiera de las siguientes situaciones» «Si no demuestra que le ha
    facilitado la información exigida en el artículo 7.1.3), a).» «Si inicia la ejecución del contrato, sin haberlo solicitado el consumidor, antes de que expire el periodo de desistimiento.» [L:2007:22 art. 17] «Corresponderá al proveedor la carga de la prueba» -/
def owed (price : NatCents) (days whole : Nat) (informationProved startedAtRequest : Bool) : NatCents :=
  if informationProved && startedAtRequest then price * min days whole / whole else 0

theorem owed_examples : owed (euros 365) 10 365 true true = euros 10 ∧ owed (euros 365) 10 365 false true = 0 := by decide

/-- Last day for both sides to give back what they received. [L:2007:22 art. 11] «dentro de un plazo máximo de treinta días naturales, cualquier cantidad que haya percibido de éste con arreglo a lo establecido en el contrato a distancia, salvo el importe mencionado en el apartado 1» «en el plazo máximo de treinta días naturales, a contar desde la notificación del desistimiento» -/
def settlementDue (notice : Date) : Date := civilExpiry notice (.days 30)

/-- What may follow if the information before the contract was missing; it is for the court. [L:2007:22 art. 9] «podrá dar lugar a la nulidad de los contratos, de acuerdo con lo previsto en la legislación española» -/
def mayBeVoid (informationMissing : Bool) : Bool := informationMissing

/-- Paper copies during the contract: [L:2007:22 art. 9] «En cualquier momento de la relación contractual, el consumidor tendrá derecho, si así lo solicita, a obtener las condiciones contractuales en soporte de papel.» -/
def paperOnRequest (asked : Bool) : Bool := asked

/-! ## Services and calls nobody asked for -/

/-- What a service that was not asked for obliges to: only what was really used. A renewal provided for in the contract, on the same terms, is not such a service.
    [L:2007:22 art. 13] «el consumidor quedará eximido de toda obligación, sin que la falta de respuesta pueda considerase como consentimiento» «No obstante, si el consumidor hiciera uso efectivo del servicio financiero no solicitado deberá satisfacer el importe de la parte realmente utilizada o disfrutada» «cuando la renovación al vencimiento del contrato esté expresamente
    prevista en el contrato inicialmente suscrito a falta de denuncia por una de las partes y siempre que no se modifiquen las condiciones contractuales inicialmente pactadas» -/
def owedForUnsolicited (usedPart : NatCents) (_silence : Bool) : NatCents := usedPart

def renewalNeedsRequest (providedInContract sameTerms : Bool) : Bool := !(providedInContract && sameTerms)

/-- [L:2007:22 art. 14] «Será necesario el consentimiento previo del consumidor para que un proveedor pueda utilizar como técnica de comunicación a distancia sistemas automáticos de llamada sin intervención humana o mensajes de fax.» -/
def automaticCallAllowed (priorConsent : Bool) : Bool := priorConsent

end SpanishLaw.Business.DistanceFinancialServices
