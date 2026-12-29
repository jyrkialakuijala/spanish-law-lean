import SpanishLaw.Core.Money

/-!
# Court fees

Who pays the state fee for going to court (*tasa judicial*), for what, and how much of it is left after the Constitutional Court annulled the amounts for appeals, for the administrative and labour courts and the variable part.

COVERS L:2012:10 1-8
LEFT OUT L:2012:10 1: fees of the autonomous communities
LEFT OUT L:2012:10 3, 6: several claims in one
LEFT OUT L:2012:10 5: moment at which the fee is due
LEFT OUT L:2012:10 7: fines under appeal in the administrative courts, where the fee was annulled
LEFT OUT L:2012:10 8: self-assessment and notices to the tax agency
-/

namespace SpanishLaw.Public.CourtFees

open SpanishLaw.Core

local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents] at *); omega))

/-- [L:2012:10 art. 4] «están, en todo caso, exentos de esta tasa» «Las personas físicas.» «Las personas jurídicas a las que se les haya reconocido el derecho a la asistencia jurídica gratuita» «El Ministerio Fiscal.» «La Administración General del Estado, las de las Comunidades Autónomas, las Entidades locales y los organismos públicos dependientes de todas ellas.» «Las Cortes Generales y las
    Asambleas Legislativas» -/
inductive Payer where
  | naturalPerson
  | legalPerson (hasLegalAid : Bool)
  | prosecutor
  | administrationOrParliament
  deriving DecidableEq, Repr

def Payer.exempt : Payer → Bool
  | .legalPerson aid => aid
  | _ => true

/-- Acts that set the fee off in the civil courts. [L:2012:10 art. 2] «La interposición de la demanda en toda clase de procesos declarativos y de ejecución de títulos ejecutivos extrajudiciales en el orden jurisdiccional civil, la formulación de reconvención y la petición inicial del proceso monitorio y del proceso monitorio europeo.» «La solicitud de concurso necesario y la demanda incidental en
    procesos concursales.» «La oposición a la ejecución de títulos judiciales.» -/
inductive Act where
  /-- Oral trial or trial on a bill of exchange, by claim or counterclaim; `onMoney` when it claims an amount in an oral trial. -/
  | oralOrBill (onMoney : Bool)
  | ordinary (feePaidInPaymentOrder : NatCents)
  | paymentOrder
  | incidentInInsolvency
  | enforcementOfOtherTitle
  /-- Enforcement of a decision of a consumer arbitration board. -/
  | enforcementOfConsumerAward
  | oppositionToEnforcementOfJudgment
  | insolvencyAskedByCreditor
  | insolvencyAskedByDebtor
  | appealOrCassation
  | administrativeOrLabourCourt
  /-- Procedure for the protection of fundamental rights. -/
  | fundamentalRights
  /-- Judicial division of an estate, nobody objecting. -/
  | divisionWithoutObjection
  /-- Objection to the division, or a dispute on what belongs to the estate: whoever objects pays as for an oral trial. -/
  | objectionInDivision
  /-- By the administrators, for the mass, with leave of the court. -/
  | forTheMassOfTheInsolvency
  deriving DecidableEq, Repr

/-- Fixed amounts that are left. The brackets of the published table mark those annulled: all for appeal and cassation and all outside the civil courts. The variable part of paragraph 2 was annulled whole.
    [L:2012:10 art. 7] «será exigible la cantidad fija que, en función de cada clase de proceso, se determina en la siguiente tabla» «Cuando después de la oposición del deudor en un monitorio se siga un proceso ordinario se descontará de la tasa la cantidad ya abonada en el proceso monitorio.» «Sin perjuicio de su modificación en la forma prevista en el artículo 8» -/
def fixed : Act → NatCents
  | .oralOrBill _ | .objectionInDivision => euros 150
  | .ordinary paid => euros 300 - paid
  | .paymentOrder | .incidentInInsolvency => euros 100
  | .enforcementOfOtherTitle | .oppositionToEnforcementOfJudgment | .insolvencyAskedByCreditor => euros 200
  | _ => 0

/-- Small claims for money are free, unless they rest on a deed or another title that could be enforced at once.
    [L:2012:10 art. 4] «La presentación de petición inicial del procedimiento monitorio y la demanda de juicio verbal en reclamación de cantidad cuando la cuantía de las mismas no supere dos mil euros. No se aplicará esta exención cuando en estos procedimientos la pretensión ejercitada se funde en un documento que tenga el carácter de título ejecutivo extrajudicial» «La solicitud de concurso voluntario
    por el deudor.» «La interposición de la demanda de ejecución de laudos dictados por las Juntas Arbitrales de Consumo.» «Los procedimientos de división judicial de patrimonios, salvo en los supuestos en que se formule oposición o se suscite controversia sobre la inclusión o exclusión de bienes, devengando la tasa por el juicio verbal» «procedimientos especialmente establecidos para la protección de los derechos fundamentales» «Las acciones que, en interés de la masa del concurso y previa autorización del
    Juez de lo Mercantil, se interpongan por los administradores concursales.» -/
def smallClaimFree (a : Act) (amount : NatCents) (onEnforceableTitle : Bool) : Bool :=
  (match a with
    | .paymentOrder | .oralOrBill true => true
    | _ => false) && decide (amount ≤ euros 2000) && !onEnforceableTitle

def fee (p : Payer) (a : Act) (amount : NatCents) (onEnforceableTitle : Bool) : NatCents :=
  if p.exempt || smallClaimFree a amount onEnforceableTitle then 0 else fixed a

theorem people_pay_nothing (a : Act) (x : NatCents) (t : Bool) : fee .naturalPerson a x t = 0 := by simp [fee, Payer.exempt]

theorem company_examples :
    fee (.legalPerson false) .paymentOrder (euros 2000) false = 0 ∧ fee (.legalPerson false) .paymentOrder (euros 2001) false = euros 100 ∧
    fee (.legalPerson false) .paymentOrder (euros 500) true = euros 100 ∧ fee (.legalPerson false) (.ordinary (euros 100)) (euros 50000) false = euros 200 := by decide

/-- FINDING: the act still names appeals, cassation and the administrative and labour courts among the acts that set the fee off, but the amounts for them were annulled in 2016. The duty stands in the text and is nil.
    [L:2012:10 art. 2] «La interposición de recursos de apelación contra sentencias y de casación en el orden civil y contencioso-administrativo.» «La interposición de recursos de suplicación y de casación en el orden social.» -/
theorem empty_duty (p : Payer) (x : NatCents) (t : Bool) : fee p .appealOrCassation x t = 0 ∧ fee p .administrativeOrLabourCourt x t = 0 := by
  constructor <;> simp [fee, fixed]

/-- FINDING: claims without a value are taken to be worth 18.000 € for the fee. The value served only the variable part, which is void, and the small claims, which such a claim is not. The rule has nothing left to act on.
    [L:2012:10 art. 6] «se valorarán en dieciocho mil euros de cuantía a los solos efectos de establecer la base imponible de esta tasa» -/
theorem value_no_longer_counts (p : Payer) (a : Act) (x y : NatCents) (t : Bool) (hx : euros 2000 < x) (hy : euros 2000 < y) : fee p a x t = fee p a y t := by
  have a1 : decide (x ≤ euros 2000) = false := by simp only [decide_eq_false_iff_not, NatCents] at *; omega
  have a2 : decide (y ≤ euros 2000) = false := by simp only [decide_eq_false_iff_not, NatCents] at *; omega
  simp [fee, smallClaimFree, a1, a2]

/-- Refund: 60 % when the defendant gives in wholly, the administration grants all that was asked or a settlement ends the case, once the decision that ends it is final; 20 % when cases are joined. No interest. [L:2012:10 art. 8] «Se efectuará una devolución del 60 por ciento del importe de la cuota de la tasa» «tenga lugar el allanamiento total o se alcance un acuerdo que ponga fin al litigio» «tendrán derecho a la devolución del 20 por ciento del importe de la cuota de la tasa cuando se acuerde
    una acumulación de procesos» -/
inductive Refund where
  | none
  | settledOrConceded
  | joined
  deriving DecidableEq, Repr

def Refund.amount (paid : NatCents) : Refund → NatCents
  | .none => 0
  | .settledOrConceded => applyBpsFloor paid 6000
  | .joined => applyBpsFloor paid 2000

/-- Without proof of payment the clerk gives ten days; then the act is lost. `due`: what `fee` gives; reading: where nothing is due nothing can be missing. [L:2012:10 art. 8] «en el plazo de diez días, no dando curso al escrito hasta que tal omisión fuese subsanada» «dará lugar a la preclusión del acto procesal» «No obstante, no tendrán que presentar autoliquidación los sujetos a los que se refiere el apartado 2 del artículo 4.» -/
def actLost (due : NatCents) (paid curedInTenDays : Bool) : Bool := decide (0 < due) && !paid && !curedInTenDays

theorem refund_example : Refund.settledOrConceded.amount (euros 300) = euros 180 := by decide

end SpanishLaw.Public.CourtFees
