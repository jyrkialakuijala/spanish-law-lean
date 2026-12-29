import SpanishLaw.Business.InvestmentFunds

/-!
# Investment funds: mergers, agents of the manager, simple approval of related transactions

When funds and investment companies may merge, who must allow it, what the holders are told and when, how long they can leave, what the merger costs them; who may sell units for a manager as an agent (*agente* or *apoderado*) and what he may not do; and related transactions that are repeated or small.
Fees, transfers between funds, the right to leave after other changes and related transactions in general are in `Business/InvestmentFunds`; approval by the board and the control body in `Business/StaffDealingAndFundReports`.

COVERS L:2003:35 26, 40, 43, 67
COVERS RD:2012:1082 36-37, 40-42, 44-46, 95-97
COVERS BOE-A-2009-20499 norma-3
LEFT OUT L:2003:35 26: the course of the merger of companies under company law; the act still names Ley 3/2009, which Real Decreto-ley 5/2023 repealed
LEFT OUT L:2003:35 12: the right to leave after other changes, in `Business/InvestmentFunds`
LEFT OUT L:2003:35 40, 43: other activities of managers and the other conditions of their licence, in `Business/InvestmentFunds`
LEFT OUT L:2003:35 67: which persons and transactions are related, in `Business/InvestmentFunds`
LEFT OUT RD:2012:1082 14: registration of changes and how the holders are told of them, in `Business/InvestmentFunds`
LEFT OUT RD:2012:1082 37: papers for the commission, exchange with authorities of other member states
LEFT OUT RD:2012:1082 38, 39, 43: mergers in which only the receiving fund is Spanish, contents of the project and of the information
LEFT OUT RD:2012:1082 42: language, and papers for those who buy units while the merger runs
LEFT OUT RD:2012:1082 45: law of another member state on the dates of a cross-border merger
LEFT OUT RD:2012:1082 95: branches
LEFT OUT RD:2012:1082 96, 97: capital of agents that are companies, for which the decree points to the rules on agents of investment firms (now Real Decreto 813/2023 art. 16)
LEFT OUT BOE-A-2009-20499 norma-3: the other policies of internal organisation
-/

namespace SpanishLaw.Business.FundMergersAndAgents

open SpanishLaw.Core
open SpanishLaw.Business.InvestmentFunds (relatedTransactionLawful)

/-! ## Mergers -/

/-- Kinds of merger. In the first two the merged funds end at once, without liquidation. -/
inductive Merger where
  /-- Into a fund that exists. -/
  | absorption
  /-- Into a new fund. -/
  | newFund
  /-- Only the net assets go over; the merged fund lives on until its debts are paid. -/
  | netAssetsOnly
  deriving DecidableEq, Repr

/-- [RD:2012:1082 art. 46] «La IIC fusionada se extinguirá al entrar en vigor la fusión.» «La IIC fusionada seguirá existiendo hasta que se haya despachado el pasivo.» -/
def Merger.mergedFundEndsAtOnce : Merger → Bool
  | .netAssetsOnly => false
  | _ => true

/-- How far the merger reaches beyond Spain. -/
inductive Reach where
  /-- With a fund of another member state. -/
  | crossBorder
  /-- Among Spanish funds, one of which was notified for sale in another member state. -/
  | spanishPassported
  /-- Among Spanish funds none of which was notified. -/
  | domestic
  deriving DecidableEq, Repr

/-- Whether such a merger is open to them at all. `sameClass`: both are of the same class (financial or not). Fund and company may merge with each other. `cash`: what a holder gets in money, against the net asset value of his units in the merged fund.
    [L:2003:35 art. 26] «Las IIC únicamente podrán fusionarse cuando pertenezcan a la misma clase.»
    [RD:2012:1082 art. 36] «una compensación en efectivo que no supere el 10 por ciento del valor liquidativo de sus participaciones o acciones en la IIC fusionada» For a transfer of net assets only no payment in cash is foreseen. -/
def mergerOpen (k : Merger) (sameClass : Bool) (cash value : NatCents) : Bool := sameClass && match k with
  | .netAssetsOnly => cash == 0
  | _ => decide (10 * cash ≤ value)

/-- The securities commission must allow the merger first when a merged fund is Spanish; the holders of a fund do not vote, the shareholders of a company do, after the commission.
    [RD:2012:1082 art. 37] «Las operaciones de fusión estarán sujetas a la autorización previa de la CNMV cuando al menos una de las IIC fusionadas haya sido autorizada en España.»
    [L:2003:35 art. 26] «el procedimiento de fusión se iniciará previo acuerdo de la sociedad gestora o, en su caso, de las sociedades gestoras» «La fusión habrá de ser acordada necesariamente por la junta general de cada una de las sociedades que participen en ella, una vez que la Comisión Nacional del Mercado de Valores autorice la fusión.» -/
structure Approval where
  agreedByManagers : Bool
  commissionOn : Option Date
  /-- For each investment company: the day of the vote of its general meeting in favour; `none`: no such vote. -/
  companyVotes : List (Option Date)
  deriving DecidableEq, Repr

def Approval.complete (a : Approval) : Bool :=
  a.agreedByManagers && match a.commissionOn with
    | none => false
    | some c => a.companyVotes.all fun v => match v with | some d => decide (c ≤ d) | none => false

/-- A fund that merges needs no vote of its holders; a company whose shareholders voted before the commission had decided must vote again. -/
theorem who_votes :
    (Approval.mk true (some ⟨2026, 3, 2⟩) []).complete = true ∧ (Approval.mk true (some ⟨2026, 3, 2⟩) [some ⟨2026, 2, 20⟩]).complete = false ∧ (Approval.mk true (some ⟨2026, 3, 2⟩) [none]).complete = false ∧
    (Approval.mk true (some ⟨2026, 3, 2⟩) [some ⟨2026, 4, 10⟩]).complete = true := by decide

/-- The commission asks for what is missing within ten working days, and decides within twenty from the complete file. What its silence means this article does not say.
    [RD:2012:1082 art. 37] «solicitará información adicional en un plazo de diez días hábiles a partir de la recepción de la información» «en un plazo de veinte días hábiles a partir de la presentación del expediente completo con arreglo al apartado 3, de si se ha autorizado o no la operación de fusión» -/
def missingPapersAskedBy (p : Place) (filed : Date) : Date := adminDaysExpiry p filed 10
def commissionDecidesBy (p : Place) (complete : Date) : Date := adminDaysExpiry p complete 20

/-- Check of the project by the depositaries, and validation of the exchange ratio by a depositary or an independent auditor, are apart papers unless the merger is domestic: there the signature of the depositary under the project is enough.
    [RD:2012:1082 art. 40] «En las fusiones de IIC recogidas en el artículo 37.1 c) esta comprobación se entenderá realizada con la firma del depositario del proyecto de fusión.»
    [RD:2012:1082 art. 41] «En las fusiones de IIC recogidas en el artículo 37.1 c), esta validación se entenderá realizada con la firma del depositario del proyecto de fusión.» -/
def separateValidationNeeded (r : Reach) : Bool := r != .domestic

/-- Whether costs of advice, court or administration of the merger may be put on this fund. `holder`: on its holders. `noManager`: the fund is a company that has named no manager; `allCompanies`: all that take part are investment companies.
    [RD:2012:1082 art. 37] «Ni las IIC (excepto las IIC que no hayan designado una sociedad de gestión) que participen en la fusión, ni sus partícipes, podrán soportar coste judicial, de asesoría o administrativo alguno relativo a la preparación y la realización de la fusión. Esta limitación no será de aplicación para las fusiones recogidas en la letra c) del apartado 1 en las que las IIC involucradas tengan forma de sociedad de inversión.» -/
def mergerCostAllowed (r : Reach) (allCompanies noManager holder : Bool) : Bool := (r == .domestic && allCompanies) || (noManager && !holder)

/-- A merger of two Spanish funds never costs them or their holders a cent of its papers. -/
theorem funds_never_pay (r : Reach) (holder : Bool) : mergerCostAllowed r false false holder = false := by cases r <;> cases holder <;> rfl

/-! ### What the holders are told, and how long they can leave -/

/-- The day `n` working days before `d`. -/
def workingDaysBefore (p : Place) (n : Nat) (d : Date) : Date :=
  match n with
  | 0 => d
  | n + 1 => workingDaysBefore p n (rollBackward p.adminDay searchDays (d.addDays (-1)))

/-- Last day to ask for the money back, or for a transfer; `ratioDay`: the day fixed for the exchange ratio, which is the day before the deed.
    [RD:2012:1082 art. 44] «Ese derecho será efectivo a partir del momento en que se informe a los partícipes o accionistas de las IIC involucradas de la fusión prevista, de conformidad con el artículo 42, y se extinguirá cinco días hábiles antes de la fecha fijada para el cálculo de la ecuación de canje» Reading adopted: the fifth working day before is the last on which it can be used. -/
def leaveUntil (p : Place) (ratioDay : Date) : Date := workingDaysBefore p 5 ratioDay

/-- The holders get the information only once the merger is allowed, on paper or another durable medium, and at least thirty calendar days before the last day to leave.
    [RD:2012:1082 art. 42] «solo se facilitará a los partícipes o accionistas de las IIC participantes en la fusión una vez que la CNMV, y, si procede, otras autoridades competentes de otro Estado Miembro en el que se halle establecida alguna IIC fusionada, hayan autorizado la fusión prevista» «Dicha información se facilitará al menos 30 días naturales antes de la última fecha para solicitar la recompra o el reembolso o, si procede, la conversión, sin gasto adicional» «en papel o en otro soporte duradero» -/
def informedInTime (p : Place) (authorised informed ratioDay : Date) : Bool := decide (authorised ≤ informed) && decide (informed.addDays 30 ≤ leaveUntil p ratioDay)

/-- Whether funds may carry out the merger on `deed`. `announced`: the last of the announcements (the state gazette, and two national newspapers or the web page of the manager for a month); `informed`: the letter to the holders.
    [L:2003:35 art. 26] «deberá ser objeto de publicación en el Boletín Oficial del Estado y en dos periódicos de ámbito nacional o en la página web de sus respectivas gestoras o de entidades de sus respectivos grupos, durante el plazo mínimo de un mes» «Transcurridos al menos cuarenta días desde la fecha de los anuncios o desde la remisión de la notificación individualizada, si ésta fuera posterior, la sociedad gestora o, en su caso, las sociedades gestoras, y el depositario o, en su caso, los depositarios, de los fondos ejecutarán la fusión mediante el otorgamiento del correspondiente documento contractual y su inscripción en el correspondiente registro de la CNMV. La ecuación de canje se determinará sobre la base de los valores liquidativos y número de participaciones en circulación al cierre del día anterior al del otorgamiento de la escritura»
    The forty days are of the act, the thirty before the last day to leave of the decree; both must be kept. The forty must have passed, so that the deed can come on the day after the fortieth. -/
def fundsMayMergeOn (p : Place) (authorised announced informed deed : Date) : Bool :=
  decide ((Date.max announced informed).addDays 40 < deed) && informedInTime p authorised informed (deed.addDays (-1))

/-- Allowed on 1 March 2027, announced and told on Monday 8 March: the forty days of the act end on Saturday 17 April, but a deed on Monday 19 April would leave the holders of a place without other holidays only until Monday 12 April, thirty-five days: enough. A letter of Thursday 18 March would not do for that day. -/
theorem merger_calendar :
    leaveUntil .plain ⟨2027, 4, 18⟩ = ⟨2027, 4, 12⟩ ∧ fundsMayMergeOn .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 8⟩ ⟨2027, 3, 8⟩ ⟨2027, 4, 19⟩ = true ∧
    fundsMayMergeOn .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 8⟩ ⟨2027, 3, 8⟩ ⟨2027, 4, 16⟩ = false ∧ fundsMayMergeOn .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 8⟩ ⟨2027, 3, 18⟩ ⟨2027, 4, 19⟩ = false := by
  set_option maxRecDepth 8000 in decide

/-- Told on 5 March 2027, announced on Wednesday 10 March: the fortieth day is Monday 19 April, the deed can come on Tuesday. -/
theorem forty_days_must_have_passed :
    fundsMayMergeOn .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 10⟩ ⟨2027, 3, 5⟩ ⟨2027, 4, 19⟩ = false ∧ fundsMayMergeOn .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 10⟩ ⟨2027, 3, 5⟩ ⟨2027, 4, 20⟩ = true := by
  set_option maxRecDepth 8000 in decide

/-- What a holder can do while the merger runs. -/
inductive WayOut where
  /-- Money back. -/
  | redemption
  /-- To a fund with a like investment policy of the same manager or one tied to it, where possible. -/
  | likeFundOfSameHouse
  /-- To any other fund. -/
  | anyOtherFund
  deriving DecidableEq, Repr

/-- [RD:2012:1082 art. 44] «En las fusiones de IIC recogidas en la letra c) del apartado 1 del artículo 37 tendrán además la posibilidad de traspasar sus acciones o participaciones a cualquier otra IIC.»
    The right belongs to the holders of all funds that take part, the receiving one included. «Sin perjuicio de lo dispuesto en el apartado anterior, la CNMV podrá exigir o permitir la suspensión temporal de la suscripción, la recompra o el reembolso». The ordinary transfer of `InvestmentFunds` stays open at its ordinary cost. -/
def WayOut.free (w : WayOut) (r : Reach) : Bool := w != .anyOtherFund || r == .domestic

/-- What may be taken from the holder who leaves. Two texts, two answers. -/
inductive ExitCost where
  | none
  /-- What the fund keeps back for the cost of selling its investments. -/
  | disinvestmentOnly
  deriving DecidableEq, Repr

/-- By the act, for a fund whose exit costs something: [L:2003:35 art. 12] «siempre que exista comisión de reembolso o gastos o descuentos asociados al mismo, los partícipes tendrán derecho de separación, sin deducción de comisión ni gasto alguno, a salvo de lo que se establezca a este respecto en casos particulares» -/
def exitCostByAct : ExitCost := .none

/-- By the decree on mergers: [RD:2012:1082 art. 44] «sin más gastos que los que las IIC retengan para cubrir los costes de desinversión» -/
def exitCostByMergerRule : ExitCost := .disinvestmentOnly

/-- FINDING: on what a holder pays who leaves because of a merger the texts part. The act gives the right without any deduction, with a word for particular cases; the decree lets the fund keep the cost of selling its investments; and the information that the same decree prescribes must speak of a right [RD:2012:1082 art. 42] «sin comisión o gasto alguno, según lo previsto en el artículo 44.1», which is not what that article says. Its general article on changes, which names the merger too, sides with the act: [RD:2012:1082 art. 14] «sin deducción de comisión de reembolso ni gasto alguno». No refund fee in any of them. -/
theorem exit_from_a_merger_two_answers : exitCostByAct ≠ exitCostByMergerRule := by decide

/-- A merger that has taken effect stays. [RD:2012:1082 art. 45] «Una vez que la fusión sea efectiva no podrá declararse nula.» The heading of the article speaks of cross-border mergers only; reading adopted: the sentence, which makes no difference, holds for all. What remains to a holder who was not told is not said there: damages by the general rules are not excluded. -/
def mayBeDeclaredVoid (effective : Bool) : Bool := !effective

/-- Exchange: new units for `units` of a merged fund, by the values of one unit at the close of the day before the deed (in ten-thousandths of a unit, rounded down; rounding is not in the text). -/
def newUnits (units valueMerged valueReceiving : Nat) : Nat := units * valueMerged / valueReceiving

/-- 1 000 units worth 12 euros each become 600 units worth 20 euros. -/
theorem exchange_example : newUnits (1000 * 10000) 1200 2000 = 600 * 10000 := by decide

/-! ## Agents of the manager -/

/-- Somebody who sells units of funds for a manager. -/
structure Agent where
  /-- Has a contract of work with the manager or its group: then he is staff, not an agent. -/
  employee : Bool
  /-- Power of attorney before a notary, which names territory, funds, kind of clients and how orders are carried out. -/
  notarialPower : Bool
  inCommercialRegister : Bool
  commissionTold : Bool
  /-- The manager checked, before the appointment, his capacity, training, organisation and means, and for a company its finances. -/
  checkedBefore : Bool
  /-- Good repute, and knowledge and experience. -/
  fit : Bool
  /-- `none`: a natural person. `some n`: a company with a board of `n`. -/
  board : Option Nat
  /-- For a company: its object lets it act as agent, and it has the least capital. -/
  objectAndCapitalFit : Bool
  /-- Acts for other managers too, outside the group. -/
  forOtherManagers : Bool
  deriving DecidableEq, Repr

/-- Whether he may act as agent. The manager itself must first have filed its declaration of this activity with the commission.
    [L:2003:35 art. 40] «Esta actividad adicional podrá ser realizada directamente o mediante agentes o apoderados en las condiciones que reglamentariamente se determinen»
    [RD:2012:1082 art. 96] «aquellos que no se encuentren vinculados mediante relación laboral a la sociedad o a entidades de su grupo» «Estas relaciones deberán formalizarse mediante el otorgamiento de un poder notarial que deberá especificar el ámbito territorial de actuación, sociedades y fondos de inversión incluidos, tipo de clientela y forma de ejecución» «Un agente o apoderado solamente podrá representar a una SGIIC o a varias pertenecientes a un mismo grupo» «quedará condicionada a la compatibilidad de dicha actividad con su objeto social» «deberán contar con un capital mínimo»
    [RD:2012:1082 art. 97] «La formalización de los apoderamientos, su inscripción en el Registro Mercantil y la comunicación a la CNMV serán requisitos previos para la actuación de los apoderados.» «Las SGIIC condicionarán el nombramiento de los agentes y apoderados a la comprobación satisfactoria de los aspectos mencionados en este párrafo.»
    [L:2003:35 art. 43] «Que cuente con un consejo de administración formado por no menos de tres miembros.» «requisitos de honorabilidad»
    [RD:2012:1082 art. 95] «el agente cumple los requisitos de idoneidad y honorabilidad previstos en el artículo 43.1.h)» -/
def Agent.mayAct (a : Agent) : Bool :=
  !a.employee && a.notarialPower && a.inCommercialRegister && a.commissionTold && a.checkedBefore && a.fit && !a.forOtherManagers &&
    (match a.board with | none => true | some n => decide (3 ≤ n) && a.objectAndCapitalFit)

/-- Acts of an agent. -/
inductive AgentAct where
  | presentFund | passOrderOn
  /-- Takes a cheque or another paper made out by name to the fund, or hands the client one made out to him. -/
  | nominativePaper
  /-- Takes cash, or lets the money pass through his own account, be it for an hour. -/
  | clientsMoney
  /-- Keeps units of clients in his name. -/
  | clientsUnits
  | appointSubagent
  /-- Gives the client advice or credit in a contract of his own on the matters of the manager. -/
  | ownContractWithClient
  /-- Does business without saying for whom he acts. -/
  | hideRole
  deriving DecidableEq, Repr

/-- [RD:2012:1082 art. 97] «Toda entrega de fondos deberá realizarse directamente entre la SGIIC y el inversor, sin que los fondos puedan estar ni tan siquiera de manera transitoria en poder o en cuenta del apoderado o del agente. Se exceptúa la recepción o entrega de fondos mediante efectos nominativos, bien a favor de la IIC, bien a favor del inversor, según corresponda.» «En ningún caso, las acciones o participaciones de los accionistas o partícipes podrán, ni siquiera transitoriamente, estar en poder o en depósito de los agentes o apoderados»
    [RD:2012:1082 art. 96] «no podrán actuar por medio de subagentes ni establecer relaciones jurídicas que les vinculen personalmente con los clientes en materias relacionadas con el ámbito de actuación de la SGIIC» «deberán poner de manifiesto en todas las relaciones que mantengan con la clientela de forma inequívoca su condición de representantes de la SGIIC» -/
def AgentAct.allowed : AgentAct → Bool
  | .presentFund | .passOrderOn | .nominativePaper => true
  | _ => false

/-- Whether the manager answers to the investor for harm by the agent. `withinPower`: in the field of the representation given.
    [RD:2012:1082 art. 96] «La SGIIC será responsable ante los accionistas o partícipes de los perjuicios que pudieran derivarse de la actuación de sus agentes o apoderados en el ámbito de la representación otorgada.»
    Reading adopted: an agent who does what is forbidden to him in the sale of the funds named in his power, as when he takes cash, still acts in its field; for business outside it `none`: this article says nothing, and the general law on appearances and fault decides. -/
def managerLiable (withinPower : Bool) : Option Bool := if withinPower then some true else none

/-- The manager keeps policies to control its agents. [BOE-A-2009-20499 art. norma-3] «Políticas y procedimientos que permitan controlar las actividades y relaciones con los agentes y apoderados en cumplimiento con las normas que sean de aplicación.» -/
def managerControlsAgents : Bool := true

/-- An agent with a power who begins before the commission was told may not act; one who works for a competitor neither; cash never, a cheque made out to the fund yes. -/
theorem agent_examples :
    (Agent.mk false true true false true true none false false).mayAct = false ∧ (Agent.mk false true true true true true none false true).mayAct = false ∧ (Agent.mk false true true true true true none false false).mayAct = true ∧
    (Agent.mk false true true true true true (some 2) true false).mayAct = false ∧ AgentAct.clientsMoney.allowed = false ∧ AgentAct.nominativePaper.allowed = true := by decide

/-! ## Related transactions: simple approval -/

/-- How a related transaction was cleared. -/
inductive Clearance where
  /-- Confirmed one by one by the independent unit. -/
  | full
  /-- By the simplified system. -/
  | simplified
  /-- By the general meeting of a company that runs itself, expressly and before the transaction. -/
  | generalMeeting
  | none
  deriving DecidableEq, Repr

/-- Facts that open the simplified system. -/
structure SimplifiedCase where
  /-- The formal internal procedure of the manager provides for it. -/
  inProcedure : Bool
  repetitive : Bool
  /-- Of little weight. No text puts a number on it. -/
  small : Bool
  deriving DecidableEq, Repr

/-- [L:2003:35 art. 67] «El procedimiento podrá prever sistemas simplificados de aprobación para operaciones vinculadas repetitivas o de escasa relevancia.» One of the two traits is enough. -/
def SimplifiedCase.open_ (c : SimplifiedCase) : Bool := c.inProcedure && (c.repetitive || c.small)

/-- Whether the related transaction is lawful with the clearance that it had. The simplified way takes the place of the confirmation one by one; the substance (only in the interest of the fund, at market terms or better), the mention in the prospectus and the reports, and the report to the board each quarter stay.
    [L:2003:35 art. 67] «Los requisitos anteriores serán exigibles a las sociedades de inversión cuando no hubieran delegado la gestión de sus activos en otra entidad que los cumpla. No serán exigibles los requisitos señalados en los párrafos a) y c) del anterior apartado 3 cuando la junta general de accionistas autorice expresamente y con carácter previo a su realización, operaciones vinculadas de las previstas en este artículo.» `selfManaged`: a company that has not given its assets to a manager.
    [BOE-A-2009-20499 art. norma-3] «deberán garantizar la existencia de un registro regularmente actualizado de aquellas operaciones y actividades en las que haya surgido o pueda surgir un conflicto de interés»
    With people in office and of significant volume the board must approve too, whatever the way (`StaffDealingAndFundReports`): for that approval no simple form is foreseen.
    Reading adopted: with the leave of the general meeting only the disclosure (letter b) is still asked, since letter a) holds the interest and the market terms as well. -/
def relatedLawful (clearance : Clearance) (c : SimplifiedCase) (selfManaged exclusiveInterest marketTermsOrBetter disclosed boardToldQuarterly : Bool) : Bool :=
  match clearance with
  | .full => relatedTransactionLawful exclusiveInterest marketTermsOrBetter true disclosed boardToldQuarterly
  | .simplified => c.open_ && relatedTransactionLawful exclusiveInterest marketTermsOrBetter true disclosed boardToldQuarterly
  | .generalMeeting => selfManaged && disclosed
  | .none => false

/-- The simple way never lets through what the full one would stop. -/
theorem simple_is_not_looser (c : SimplifiedCase) (s e m d b : Bool) (h : relatedLawful .simplified c s e m d b = true) : relatedLawful .full c s e m d b = true := by
  simp only [relatedLawful, Bool.and_eq_true] at h ⊢; exact h.2

/-- The daily placing of cash with the depositary bank, repeated and foreseen in the procedure: lawful by the simple way at market rates, not below them. Without a word in the procedure it is not open. -/
theorem daily_cash_example :
    relatedLawful .simplified ⟨true, true, false⟩ false true true true true = true ∧ relatedLawful .simplified ⟨true, true, false⟩ false true false true true = false ∧
    relatedLawful .simplified ⟨false, true, true⟩ false true true true true = false ∧ relatedLawful .simplified ⟨true, false, false⟩ false true true true true = false := by decide

end SpanishLaw.Business.FundMergersAndAgents
