import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Commercial agency

Ley 12/1992 on the contract of agency (*contrato de agencia*): who is an agent, commission, clause against competition, notice, compensation for clientele (*indemnización por clientela*) and damages, limitation. The rules bind unless they say otherwise.

COVERS L:1992:12 1-7, 9-31
COVERS L:1992:12 da-1, da-2
LEFT OUT L:1992:12 1, 3: agents on official or regulated securities markets; kinds of agency with a law of their own
LEFT OUT L:1992:12 4: other claims follow the Commercial Code
LEFT OUT L:1992:12 8: acknowledgment and deposit of the goods sold
LEFT OUT L:1992:12 9, 10: single duties of agent and principal
LEFT OUT L:1992:12 11: pay by custom of the place when nothing was agreed
LEFT OUT L:1992:12 13: how a commission is shared between two agents
LEFT OUT L:1992:12 15: contents of the statement; inspection of the books
LEFT OUT L:1992:12 27: heirs of the principal
-/

namespace SpanishLaw.Business.Agency

open SpanishLaw.Core

/-! ## Who is an agent -/

structure Relation where
  /-- He promotes, or promotes and concludes, business for another, for pay. -/
  promotesForAnother : Bool
  lasting : Bool
  /-- He can organize his work and time by his own criteria. -/
  organizesHimself : Bool
  /-- He cannot, but the presumption of dependence is rebutted by other proof. -/
  independenceProvedAnyway : Bool
  employmentContract : Bool
  /-- He bears the risk of the business as his own trader. -/
  tradesOnOwnAccount : Bool
  deriving DecidableEq, Repr

/-- [L:1992:12 art. 1] «se obliga frente a otra de manera continuada o estable a cambio de una remuneración, a promover actos u operaciones de comercio por cuenta ajena, o a promoverlos y concluirlos por cuenta y en nombre ajenos, como intermediario independiente, sin asumir, salvo pacto en contrario, el riesgo y ventura de tales operaciones» [L:1992:12 art. 2] «Se presumirá que existe dependencia cuando quien se dedique a promover actos u operaciones de
    comercio por cuenta ajena, o a promoverlos y concluirlos por cuenta y en nombre ajenos, no pueda organizar su actividad profesional ni el tiempo dedicado a la misma conforme a sus propios criterios.» This is a presumption, so proof against it is an input. A distributor who buys and resells is no agent. -/
def Relation.isAgency (r : Relation) : Bool := r.promotesForAnother && r.lasting && (r.organizesHimself || r.independenceProvedAnyway) && !r.employmentContract && !r.tradesOnOwnAccount

/-- What a clause can be about. -/
inductive Clause where
  /-- The agent bears the risk of the deals. -/
  | risk
  /-- He works for this principal only. -/
  | noOtherPrincipals
  /-- Earlier statement or payment of commissions; later. -/
  | earlierPayment | laterPayment
  | refundOfExpenses
  /-- Longer or shorter notice; an end on another day than the last of the month. -/
  | longerNotice | shorterNotice | otherDayOfEnd
  | noClienteleCompensation | noDamages | otherLimitation | otherCourt
  deriving DecidableEq, Repr

/-- Whether a clause can depart from the act on that point; each has conditions of its own below. [L:1992:12 art. 3] «cuyos preceptos tienen carácter imperativo a no ser que en ellos se disponga expresamente otra cosa» «En defecto de ley que les sea expresamente aplicable» The agent cannot waive the compensation for clientele beforehand: no article allows it. -/
def Clause.allowed : Clause → Bool
  | .risk | .noOtherPrincipals | .earlierPayment | .refundOfExpenses | .longerNotice | .otherDayOfEnd => true
  | .laterPayment | .shorterNotice | .noClienteleCompensation | .noDamages | .otherLimitation | .otherCourt => false

theorem clientele_cannot_be_excluded : Clause.noClienteleCompensation.allowed = false ∧ Clause.laterPayment.allowed = false := by decide

/-- Whether a deal that the agent concludes in the name of the principal is within his powers: to promote is always, to conclude only if granted. [L:1992:12 art. 6] «sólo podrá concluirlos en nombre del empresario cuando tenga atribuida esta facultad» -/
def mayConclude (powerGranted : Bool) : Bool := powerGranted

/-- Work for others, or on his own account. Competing goods always need consent; others are free unless agreed otherwise. [L:1992:12 art. 7] «Salvo pacto en contrario, el agente puede desarrollar su actividad profesional por cuenta de varios empresarios.» «En todo caso, necesitará el consentimiento del empresario con quien haya celebrado un contrato de agencia para ejercer por su propia cuenta o por cuenta de otro empresario una actividad profesional relacionada con bienes o servicios que sean de igual o análoga naturaleza y concurrentes o competitivos» -/
def mayAlsoWorkOn (competingGoods consent otherPrincipalsExcluded : Bool) : Bool := consent || (!competingGoods && !otherPrincipalsExcluded)

/-- A silent contract does not allow competing goods. -/
theorem competing_goods_need_consent : mayAlsoWorkOn true false false = false ∧ mayAlsoWorkOn false false false = true := by decide

/-- Sub-agents need leave. [L:1992:12 art. 5] «La actuación por medio de subagentes requerirá autorización expresa del empresario.» Writing is not needed for the contract, but each side can ask for it: [L:1992:12 art. 22] «Cada una de las partes podrá exigir de la otra, en cualquier momento, la formalización por escrito del contrato de agencia» -/
def subagentAllowed (expressLeave : Bool) : Bool := expressLeave

/-- Bearing the risk of the deals. [L:1992:12 art. 19] «será nulo si no consta por escrito y con expresión de la comisión a percibir» Expenses are his own: [L:1992:12 art. 18] «Salvo pacto en contrario, el agente no tendrá derecho al reembolso de los gastos» -/
def delCredereValid (inWriting statesCommission : Bool) : Bool := inWriting && statesCommission
def expensesOwed (agreed : Bool) (expenses : NatCents) : NatCents := if agreed then expenses else 0

/-! ## Commission -/

/-- A deal between the principal and a customer. -/
structure Deal where
  concluded : Date
  /-- Concluded by the agent's work. -/
  byAgentsWork : Bool
  /-- With a customer whom he had won before for deals of a similar kind. -/
  customerWonBefore : Bool
  /-- The customer belongs to the area or group for which he has exclusivity. -/
  inExclusiveArea : Bool
  /-- Order received before the end of the contract. -/
  orderReceived : Date
  /-- Due mainly to his work during the contract. -/
  mainlyHisWork : Bool
  /-- The commission belongs to an earlier agent, and it is not equitable to share it between the two. -/
  belongsToEarlierAgent : Bool
  /-- Not carried out for reasons that the principal proves not to be his. -/
  failedWithoutPrincipalsFault : Bool
  deriving DecidableEq, Repr

private def Deal.duringRule (d : Deal) : Bool := d.byAgentsWork || d.customerWonBefore || d.inExclusiveArea

/-- Whether the commission is owed. `ended`: last day of the contract, `none` while it goes on.
    [L:1992:12 art. 12] «Que el acto u operación de comercio se hayan concluido como consecuencia de la intervención profesional del agente.» «aunque el acto u operación no hayan sido promovidos ni concluidos por el agente» [L:1992:12 art. 13] «siempre que se hubieran concluido dentro de los tres meses siguientes a partir de la extinción de dicho contrato» «Que el empresario o el agente hayan recibido el encargo o pedido antes de la extinción del contrato de agencia,
    siempre que el agente hubiera tenido derecho a percibir la comisión de haberse concluido el acto u operación de comercio durante la vigencia del contrato.» «si dicha comisión correspondiera a un agente anterior, salvo que, en atención a las circunstancias concurrentes, fuese equitativo distribuir la comisión entre ambos agentes» The order received before the end thus counts only if the deal would have earned him the commission during the contract. [L:1992:12 art. 17] «El agente perderá el derecho a la comisión si el empresario prueba que el acto u operaciones concluidas por intermediación de
    aquél entre éste y el tercero no han sido ejecutados por circunstancias no imputables al empresario.» -/
def Deal.commission (d : Deal) (ended : Option Date) : Bool :=
  !d.failedWithoutPrincipalsFault &&
    match ended with
    | none => d.duringRule && !d.belongsToEarlierAgent
    | some e =>
      if d.concluded ≤ e then d.duringRule && !d.belongsToEarlierAgent
      else (d.mainlyHisWork && decide (d.concluded ≤ civilExpiry e (.months 3))) || (decide (d.orderReceived ≤ e) && d.duringRule && !d.belongsToEarlierAgent)

/-- With an exclusive area he earns on deals he never heard of. -/
theorem exclusivity_earns (d : Deal) (h : d.inExclusiveArea = true) (k : d.belongsToEarlierAgent = false) (f : d.failedWithoutPrincipalsFault = false) : d.commission none = true := by
  simp [Deal.commission, Deal.duringRule, h, k, f]

/-- After the end on 30 June: a deal due to his work counts until 30 September, later only if the order had come before the end. -/
theorem after_the_end :
    let d : Deal := ⟨⟨2026, 9, 30⟩, true, false, false, ⟨2026, 9, 30⟩, true, false, false⟩
    d.commission (some ⟨2026, 6, 30⟩) = true ∧ ({ d with concluded := ⟨2026, 10, 1⟩ } : Deal).commission (some ⟨2026, 6, 30⟩) = false ∧
    ({ d with concluded := ⟨2026, 10, 1⟩, orderReceived := ⟨2026, 6, 15⟩ } : Deal).commission (some ⟨2026, 6, 30⟩) = true ∧
    ({ d with concluded := ⟨2026, 10, 1⟩, orderReceived := ⟨2026, 6, 15⟩, belongsToEarlierAgent := true } : Deal).commission (some ⟨2026, 6, 30⟩) = false := by decide

/-- Last day of payment, and of the statement of commissions: the end of the month after the calendar quarter in which the commission was earned; a shorter time can be agreed.
    [L:1992:12 art. 16] «La comisión se pagará no más tarde del último día del mes siguiente al trimestre natural en el que se hubiere devengado, salvo que se hubiere pactado pagarla en un plazo inferior.» [L:1992:12 art. 15] «el último día del mes siguiente al trimestre natural en que se hubieran devengado, en defecto de pacto que establezca un plazo inferior» It is earned [L:1992:12 art. 14] «en el momento en que el empresario hubiera ejecutado o hubiera
    debido ejecutar el acto u operación de comercio, o éstos hubieran sido ejecutados total o parcialmente por el tercero» -/
def paymentDue (earned : Date) : Date :=
  if earned.month ≤ 3 then ⟨earned.year, 4, 30⟩ else if earned.month ≤ 6 then ⟨earned.year, 7, 31⟩ else if earned.month ≤ 9 then ⟨earned.year, 10, 31⟩ else ⟨earned.year + 1, 1, 31⟩

theorem payment_examples : paymentDue ⟨2026, 2, 10⟩ = ⟨2026, 4, 30⟩ ∧ paymentDue ⟨2026, 11, 5⟩ = ⟨2027, 1, 31⟩ := by decide

/-- Last day to accept or refuse a deal that he passed on. [L:1992:12 art. 10] «Dentro del plazo de quince días, el empresario deberá comunicar al agente la aceptación o el rechazo de la operación comunicada.» -/
def acceptanceDue (passedOn : Date) : Date := civilExpiry passedOn (.days 15)

/-- Any part of his pay that varies with volume or value is commission. [L:1992:12 art. 11] «Se reputa comisión cualquier elemento de la remuneración que sea variable según el volumen o el valor de los actos u operaciones promovidos» -/
def isCommission (variesWithVolumeOrValue : Bool) : Bool := variesWithVolumeOrValue

/-! ## Clause against competition -/

/-- Months for which it can hold. `agreedTerm`: term in months for which the contract was made, `none` for an indefinite one.
    [L:1992:12 art. 20] «no podrá tener una duración superior a dos años a contar desde la extinción del contrato de agencia. Si el contrato de agencia se hubiere pactado por un tiempo menor, el pacto de limitación de la competencia no podrá tener una duración superior a un año.» Reading adopted: a smaller time is one below two years. -/
def competitionCeiling (agreedTerm : Option Nat) : Nat := match agreedTerm with | some t => if t < 24 then 12 else 24 | none => 24

/-- [L:1992:12 art. 21] «que deberá formalizarse por escrito para su validez, sólo podrá extenderse a la zona geográfica o a ésta y al grupo de personas confiados al agente y sólo podrá afectar a la clase de bienes o de servicios objeto de los actos u operaciones promovidos o concluidos por el agente» -/
def competitionClauseValid (inWriting withinHisAreaAndGroup sameGoods : Bool) (months : Nat) (agreedTerm : Option Nat) : Bool :=
  inWriting && withinHisAreaAndGroup && sameGoods && decide (months ≤ competitionCeiling agreedTerm)

theorem competition_examples : competitionClauseValid true true true 24 none = true ∧ competitionClauseValid true true true 24 (some 18) = false ∧ competitionClauseValid false true true 12 none = false := by decide

/-! ## End of the contract -/

/-- A fixed term that both go on performing becomes indefinite. [L:1992:12 art. 24] «No obstante lo dispuesto en el número anterior, los contratos de agencia por tiempo determinado que continúen siendo ejecutados por ambas partes después de transcurrido el plazo inicialmente previsto, se considerarán transformados en contratos de duración indefinida.» Without an agreed term it is indefinite: [L:1992:12 art. 23] «se entenderá que el contrato ha sido
    pactado por tiempo indefinido» -/
def indefinite (termAgreed continuedAfterTerm : Bool) : Bool := !termAgreed || continuedAfterTerm

/-- Months of notice for an indefinite contract (a fixed term runs out without one) that has run for so many whole months; the fixed term that came before counts too.
    [L:1992:12 art. 25] «El plazo de preaviso será de un mes para cada año de vigencia del contrato, con un máximo de seis meses. Si el contrato de agencia hubiera estado vigente por tiempo inferior a un año, el plazo de preaviso será de un mes.» «se computará la duración que hubiera tenido el contrato por tiempo determinado, añadiendo a la misma el tiempo transcurrido desde que se produjo la transformación» Reading adopted: only full years count. -/
def noticeMonths (monthsInForce : Nat) : Nat := if monthsInForce < 12 then 1 else min 6 (monthsInForce / 12)

/-- Never less than one month, never more than six. -/
theorem notice_bounds (m : Nat) : 1 ≤ noticeMonths m ∧ noticeMonths m ≤ 6 := by unfold noticeMonths; split <;> omega

/-- Whether agreed terms are valid: only longer ones, and the agent's not shorter than the principal's. [L:1992:12 art. 25] «Las partes podrán pactar mayores plazos de preaviso, sin que el plazo para el preaviso del agente pueda ser inferior, en ningún caso, al establecido para el preaviso del empresario.» -/
def agreedNoticeValid (agent principal monthsInForce : Nat) : Bool := decide (noticeMonths monthsInForce ≤ agent ∧ noticeMonths monthsInForce ≤ principal ∧ principal ≤ agent)

/-- FINDING: the protection runs against the weaker side. The text forbids that the agent's notice be shorter than that of the principal, not the other way round: the agent can be bound to a year while the principal keeps to a month. -/
theorem agent_can_be_bound_longer : agreedNoticeValid 12 1 6 = true ∧ agreedNoticeValid 1 12 6 = false := by decide

/-- Last day of the contract after a notice: the end of the month in which the notice runs out, unless agreed otherwise. [L:1992:12 art. 25] «Salvo pacto en contrario el final del plazo de preaviso coincidirá con el último día del mes.» -/
def endAfterNotice (notified : Date) (months : Nat) : Date := let e := civilExpiry notified (.months months); ⟨e.year, e.month, daysInMonth e.year e.month⟩
/-- Whether a notice is one. [L:1992:12 art. 25] «se extinguirá por la denuncia unilateral de cualquiera de las partes mediante preaviso por escrito» -/
def noticeGiven (indefiniteContract inWriting : Bool) : Bool := indefiniteContract && inWriting

/-- Contract of three years and eight months, notice on 10 March 2026: it ends on 30 June. -/
theorem notice_example : noticeMonths 44 = 3 ∧ endAfterNotice ⟨2026, 3, 10⟩ 3 = ⟨2026, 6, 30⟩ := by decide

/-- Ending without notice. [L:1992:12 art. 26] «Cuando la otra parte hubiere incumplido, total o parcialmente, las obligaciones legal o contractualmente establecidas.» «Cuando la otra parte hubiere sido declarada en concurso.» «se entenderá que el contrato finaliza a la recepción de la notificación escrita en la que conste la voluntad de darlo por extinguido y la causa de la extinción» -/
def atOnce (otherBreached otherInsolvent writtenWithCause : Bool) : Bool := (otherBreached || otherInsolvent) && writtenWithCause

/-- The death of the agent ends it, that of the principal does not. [L:1992:12 art. 27] «No se extinguirá por muerte o declaración de fallecimiento del empresario, aunque puedan denunciarlo sus sucesores en la empresa con el preaviso que proceda.» -/
def endsByDeath (ofAgent : Bool) : Bool := ofAgent

/-! ## Compensation for clientele and damages -/

inductive Ending where
  | termRanOut
  /-- Ended by the principal; for breach by the agent or not. -/
  | byPrincipal (agentBreached : Bool)
  /-- Ended by the agent; for a reason attributable to the principal, or age, invalidity or illness that made it unreasonable to go on. -/
  | byAgent (principalsFault ageOrIllness : Bool)
  | deathOfAgent
  /-- He passed the contract on to another with leave of the principal. -/
  | assigned
  deriving DecidableEq, Repr

/-- [L:1992:12 art. 30] «El agente no tendrá derecho a la indemnización por clientela o de daños y perjuicios» «Cuando el empresario hubiese extinguido el contrato por causa de incumplimiento de las obligaciones legal o contractualmente establecidas a cargo del agente.» «Cuando el agente hubiese denunciado el contrato, salvo que la denuncia tuviera como causa circunstancias imputables al empresario, o se fundara en la edad, la invalidez o la enfermedad del agente y no
    pudiera exigírsele razonablemente la continuidad de sus actividades.» -/
def Ending.excludes : Ending → Bool
  | .termRanOut | .deathOfAgent => false
  | .byPrincipal breached => breached
  | .byAgent fault age => !(fault || age)
  | .assigned => true

/-- Whether compensation for clientele is owed; `none` while a question is open.
    [L:1992:12 art. 28] «Cuando se extinga el contrato de agencia, sea por tiempo determinado o indefinido, el agente que hubiese aportado nuevos clientes al empresario o incrementado sensiblemente las operaciones con la clientela preexistente, tendrá derecho a una indemnización si su actividad anterior puede continuar produciendo ventajas sustanciales al empresario y resulta equitativamente procedente» «existe también en el caso de que el contrato se extinga por muerte» -/
def clienteleOwed (e : Ending) (newCustomersOrMarkedIncrease lastingAdvantage equitable : Finding) : Option Bool :=
  if e.excludes then some false
  else match newCustomersOrMarkedIncrease, lastingAdvantage, equitable with
    | .denied, _, _ | _, .denied, _ | _, _, .denied => some false
    | .established, .established, .established => some true
    | _, _, _ => none

/-- The mere end of a fixed term gives it too; resignation without cause never does. -/
theorem end_of_term_and_resignation (a b c : Finding) :
    clienteleOwed .termRanOut .established .established .established = some true ∧ clienteleOwed (.byAgent false false) a b c = some false := ⟨rfl, rfl⟩

/-- Highest amount: the yearly average of all pay received in the last five years, or in the whole time if shorter. `pay`: received in that time; `months`: its length in months, at most 60.
    [L:1992:12 art. 28] «La indemnización no podrá exceder, en ningún caso, del importe medio anual de las remuneraciones percibidas por el agente durante los últimos cinco años o, durante todo el período de duración del contrato, si éste fuese inferior.» Fixed pay counts as well as commission. Reading adopted: for a contract of less than a year the average is brought up to a full year, since the text asks for a yearly one. -/
def clienteleCeiling (pay : NatCents) (months : Nat) : NatCents := pay * 12 / months

def clientele (assessed pay : NatCents) (months : Nat) : NatCents := min assessed (clienteleCeiling pay months)

/-- 180,000 euros in five years give at most 36,000; 30,000 in the only half year give 60,000. -/
theorem ceiling_examples : clienteleCeiling (euros 180000) 60 = euros 36000 ∧ clienteleCeiling (euros 30000) 6 = euros 60000 := by decide

theorem clientele_never_above (a p : NatCents) (m : Nat) : clientele a p m ≤ clienteleCeiling p m := Nat.min_le_right _ _

/-- Damages besides: only for investments not yet written off that he made on the principal's instructions, when the principal ends an indefinite contract, even with notice.
    [L:1992:12 art. 29] «Sin perjuicio de la indemnización por clientela, el empresario que denuncie unilateralmente el contrato de agencia de duración indefinida, vendrá obligado a indemnizar los daños y perjuicios que, en su caso, la extinción anticipada haya causado al agente, siempre que la misma no permita la amortización de los gastos que el agente, instruido por el empresario, haya realizado para la ejecución del contrato.»
    Reading adopted: the notice that was not kept is damage under the general law, not under this article; the damage is at most the expenses not written off. -/
def investmentDamages (e : Ending) (indefinite : Bool) (notWrittenOff : NatCents) (instructedByPrincipal : Bool) : NatCents :=
  if e = .byPrincipal false ∧ indefinite = true ∧ instructedByPrincipal = true then notWrittenOff else 0

/-- Last day to claim either. [L:1992:12 art. 31] «prescribirá al año a contar desde la extinción del contrato» -/
def claimUntil (ended : Date) : Date := civilExpiry ended (.years 1)

theorem claim_example : claimUntil ⟨2026, 6, 30⟩ = ⟨2027, 6, 30⟩ := by decide

/-- The court is that of the agent's domicile, whatever was agreed. [L:1992:12 art. da-2] «corresponderá al Juez del domicilio del agente, siendo nulo cualquier pacto en contrario» -/
def court {α : Type} (agentsDomicile : α) (_agreed : Option α) : α := agentsDomicile

/-! ## Distribution of motor vehicles -/

/-- Whether the additional provision on dealers in cars and industrial vehicles has effect on a day. It was added by Ley 2/2011 (additional provision 16), in force on 6 March 2011, until a law on distribution contracts is approved: [L:1992:12 art. da-1] «Hasta la aprobación de una Ley reguladora de los contratos de distribución, el régimen jurídico del contrato de agencia previsto en la presente Ley se aplicará a los contratos de distribución de vehículos automóviles e industriales»
    The final provision 4 of Ley 7/2011 of 11 April 2011 (reported by the BOE in a note to the article; that act is not among the texts) suspends its application and effects until the law on commercial distribution contracts comes into force. The suspension is dated here by the wording that the BOE gives, 13 April 2011. `law`: days on which that law was approved and came into force, `none` while there is none (the BOE's index shows none). -/
def vehicleRulesApply (day : Date) (law : Option (Date × Date)) : Bool :=
  let approved := match law with | none => false | some (a, _) => decide (a ≤ day)
  let suspensionOver := match law with | none => false | some (_, f) => decide (f ≤ day)
  decide (⟨2011, 3, 6⟩ ≤ day) && !approved && (decide (day < ⟨2011, 4, 13⟩) || suspensionOver)

/-- FINDING: a rule that can never come back. By its own words it holds only until the law on distribution is approved, and the suspension lasts until that same law is in force: when the suspension ends, the rule has ended too. It had effect for five weeks of 2011; since then the act gives a dealer who buys and resells at his own risk nothing of his own. -/
theorem vehicle_rules_never_again (day : Date) (law : Option (Date × Date)) (later : ∀ a f, law = some (a, f) → a ≤ f) (h : ⟨2011, 4, 13⟩ ≤ day) : vehicleRulesApply day law = false := by
  have h0 : ¬ day < ⟨2011, 4, 13⟩ := Int.not_lt.mpr h
  match law with
  | none => simp [vehicleRulesApply, h0]
  | some (a, f) =>
    have haf : a ≤ f := later a f rfl
    by_cases hf : f ≤ day
    · have ha : a ≤ day := Int.le_trans haf hf
      simp [vehicleRulesApply, ha]
    · simp [vehicleRulesApply, h0, hf]

theorem vehicle_rules_dates : vehicleRulesApply ⟨2011, 4, 1⟩ none = true ∧ vehicleRulesApply ⟨2026, 12, 29⟩ none = false := by decide

/-- What the suspended provision would give the dealer at the end of the contract, whatever the cause: the investments not written off, but only those listed one by one with their time of writing off; for clientele at least (not at most, as for an agent) the yearly average of the sales; the severance pay of his staff; and the stock taken back at its price.
    [L:1992:12 art. da-1] «que figuren expresamente relacionadas, de forma individualizada, en el contrato o sus modificaciones, y únicamente en el caso de que se establezca para cada una de ellas el período en el que se considere que quedarán amortizadas» «Una indemnización por clientela que en ningún caso podrá ser inferior al importe medio anual de las ventas efectuadas por el proveedor al distribuidor durante los últimos cinco años de vigencia del contrato» «Las indemnizaciones del personal laboral del que haya tenido que prescindir el distribuidor por la extinción del contrato.»
    Its other rules: no clause that lets the supplier alone change the essential content, return of stock after sixty days where a minimum purchase was imposed, no refusal of an assignee who undertakes in writing to keep the organization, and the court of the dealer; damages for breach come besides («sin perjuicio del derecho de indemnización»). [L:1992:12 art. da-1] «Será nulo todo pacto en contrario por el que el proveedor se reserve la facultad de modificar unilateralmente el contenido esencial de estos contratos» «una vez transcurran sesenta días desde su adquisición» «si la empresa cesionaria se compromete por escrito a mantener la organización, estructura y recursos» «corresponderá al Juez del domicilio del distribuidor, siendo nulo cualquier pacto en sentido distinto» -/
def dealerAtLeast (listedNotWrittenOff salesInTheTime : NatCents) (months : Nat) (severancePaid stockAtPrice : NatCents) : NatCents :=
  listedNotWrittenOff + salesInTheTime * 12 / months + severancePaid + stockAtPrice

theorem dealer_example : dealerAtLeast (euros 40000) (euros 5000000) 60 0 (euros 200000) = euros 1240000 := by decide

end SpanishLaw.Business.Agency
