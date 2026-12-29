import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# Telephone and internet contracts: duration, leaving, changes, terminal equipment, number, failures, non-payment, sales calls

Ley 11/2022 (*General de Telecomunicaciones*) and the *carta de derechos del usuario*, Real Decreto 899/2009, which the act keeps in force where it does not contradict it: [L:2022:11 art. dt-1] «continuarán vigentes en lo que no se opongan a esta ley, hasta que se apruebe su normativa de desarrollo».
Withdrawal within fourteen days and unfair terms are in the consumer modules.

COVERS L:2022:11 33, 64-67, 70-71, 109, 113, dt-1
COVERS RD:2004:2296 44
COVERS RD:2009:899 5-7, 9, 15-16, 19-20, 23-24, 26-27
LEFT OUT L:2022:11 64: very small providers of messaging and free wireless access
LEFT OUT L:2022:11 65: rights that wait for a decree, languages
LEFT OUT RD:2004:2296 44: registers of numbers, relations between operators
LEFT OUT L:2022:11 66: traffic and location data, directories
LEFT OUT L:2022:11 70: technical course of the change
LEFT OUT L:2022:11 71: waiver by small firms, treated as for the other rights
LEFT OUT L:2022:11 109: fines measured by turnover, directors, seizure
LEFT OUT L:2022:11 113: continued infringements
LEFT OUT RD:2009:899 5: formalities, which are in the consumer code
LEFT OUT RD:2009:899 6: amounts of the deposit, set by order
LEFT OUT RD:2009:899 15: subscribers of less than three months, prepaid cards
LEFT OUT RD:2009:899 16: damage claimed besides
LEFT OUT RD:2009:899 26: exemption of small operators
LEFT OUT RD:2009:899 27: arbitration of the communities
-/

namespace SpanishLaw.Public.Telecommunications

open SpanishLaw.Core

/-- Who is on the other side. Small firms and associations have the consumer's rights on information, duration and packages unless they gave them up expressly.
    [L:2022:11 art. 67] «a menos que hayan acordado expresamente renunciar a la totalidad o parte de la información contenida en dichos apartados» «a menos que estas hayan acordado explícitamente renunciar a la misma» -/
inductive Client where
  | consumer
  | smallFirmOrAssociation (waivedExpressly : Bool)
  | largeFirm
  deriving DecidableEq, Repr

def Client.protected : Client → Bool
  | .consumer => true
  | .smallFirmOrAssociation w => !w
  | .largeFirm => false

/-! ## Conclusion -/

/-- The summary comes before the contract. If that was technically impossible, the contract takes effect only with the consent given after the summary was received. `none`: no summary though it was possible, a breach for which the article names no consequence.
    [L:2022:11 art. 67] «Los operadores deberán remitir, antes de la celebración del contrato, el contrato resumido de forma gratuita a los consumidores, incluso cuando se trate de contratos a distancia. Cuando por razones técnicas objetivas sea imposible facilitar el contrato resumido en el momento, se facilitará posteriormente sin demora indebida y el contrato será efectivo cuando el consumidor haya dado su consentimiento tras haber recibido el contrato resumido.» -/
def effective (summaryBefore technicallyImpossible summaryLater consentAfterSummary : Bool) : Option Bool :=
  if summaryBefore then some consentAfterSummary
  else if technicallyImpossible then some (summaryLater && consentAfterSummary)
  else none

/-- What was said in the information is part of the contract. [L:2022:11 art. 67] «forma parte integrante del contrato y no se alterará a menos que las partes contratantes dispongan expresamente lo contrario» -/
def bindingPrice (informed contract : Nat) (expresslyChanged : Bool) : Nat := if expresslyChanged then contract else informed

/-- Calls with offers. [L:2022:11 art. 66] «a no recibir llamadas automáticas sin intervención humana o mensajes de fax, con fines de comunicación comercial sin haber prestado su consentimiento previo para ello» «a no recibir llamadas no deseadas con fines de comunicación comercial, salvo que exista consentimiento previo del propio usuario para recibir este tipo de comunicaciones comerciales o salvo que la comunicación pueda ampararse en otra base de legitimación» -/
def salesCallAllowed (automatic consent : Bool) (otherLegalBasis : Finding) : Option Bool :=
  if consent then some true else if automatic then some false else otherLegalBasis.decide true false

/-! ## Duration and leaving -/

/-- Longest first term in months. A separate contract on instalments for laying the physical connection is not counted; it cannot hold routers.
    [L:2022:11 art. 67] «no tendrán un período de vigencia superior a veinticuatro meses» «El presente apartado no se aplicará a la duración de un contrato a plazos cuando el consumidor haya acordado en un contrato aparte efectuar pagos a plazos exclusivamente para el despliegue de una conexión física» «no incluirá terminales, como encaminadores o módems» -/
def termAllowed (c : Client) (months : Nat) (separateForPhysicalConnection : Bool) : Bool := !c.protected || separateForPhysicalConnection || decide (months ≤ 24)

theorem no_thirty_six_months : termAllowed .consumer 36 false = false ∧ termAllowed .consumer 24 false = true := by decide

/-- Why the customer leaves. -/
inductive Ground where
  /-- Of his own will. -/
  | will
  /-- On notice of a change of conditions that was not only for his good, purely administrative, or imposed by law. -/
  | adverseChange
  /-- Lasting gap between the performance promised and given. `internetOrMessaging`: internet access or a service without numbers, which the rule leaves out. `recognised`: the decision on his complaint grants the right to leave. -/
  | badService (internetOrMessaging : Bool) (recognised : Finding)
  deriving DecidableEq, Repr

/-- True: he owes nothing for leaving but the equipment. `none`: this act does not say (large firms after the first term; bad internet access, for which the general rules on breach are left). Before the end of the first term leaving at will may cost the agreed penalty; after the automatic extension it is free, with a month's notice at most.
    [L:2022:11 art. 67] «tras dicha prórroga, los usuarios finales tienen el derecho de rescindirlo en cualquier momento con un preaviso máximo de un mes sin contraer ningún coste excepto el de la recepción del servicio durante el período de preaviso»
    «Los usuarios finales tienen el derecho de rescindir sus contratos sin contraer ningún coste adicional cuando el operador de los servicios de comunicaciones electrónicas disponibles al público les anuncie que propone introducir cambios en las condiciones contractuales, a menos que los cambios propuestos sean exclusivamente en beneficio del usuario final o sean de una naturaleza estrictamente administrativa y no tengan efectos negativos sobre los usuarios finales o vengan impuestos normativamente.» «Cualquier discrepancia significativa, ya sea continuada o frecuentemente recurrente, entre el rendimiento real de un servicio de comunicaciones electrónicas distinto del servicio de acceso a internet y distinto de un servicio de comunicaciones interpersonales independiente de la numeración» «se podrá reconocer el derecho a rescindir el contrato sin coste alguno» -/
def freeToLeave (c : Client) (g : Ground) (afterFirstTerm : Bool) : Option Bool :=
  if afterFirstTerm && c.protected then some true
  else match g with
    | .adverseChange => some true
    | .will => if afterFirstTerm then none else some false
    | .badService internet recognised => if internet then none else recognised.decide true false

/-- The act extends the contract "for the same period", but only the operator is held by it. -/
theorem extension_never_binds (g : Ground) : freeToLeave .consumer g true = some true := rfl

/-- An adverse change frees every customer, also the large firm and also within the first term. Transmission services for machines are not meant: there only consumers, micro and small firms and non-profit bodies have the right: [L:2022:11 art. 67] «En lo relativo a servicios de transmisión empleados para servicios máquina a máquina, los derechos a que se refieren los apartados 8 y 10 sólo deberán beneficiar a los usuarios finales que sean consumidores, microempresas o pequeñas empresas u organizaciones sin ánimo de lucro.» -/
theorem change_frees_all (c : Client) (after : Bool) : freeToLeave c .adverseChange after = some true := by unfold freeToLeave; split <;> rfl

/-- Notice of a change: a month before, on a durable medium, for a reason that the contract names; the customer has a month to leave.
    [L:2022:11 art. 67] «Los operadores comunicarán a los usuarios finales, al menos con un mes de antelación, cualquier cambio de las condiciones contractuales» «El derecho de rescindir el contrato podrá ejercerse en el plazo de un mes a partir de la comunicación» «únicamente podrán modificarse unilateralmente las condiciones de un contrato de servicios de comunicaciones electrónicas disponibles al público por los motivos válidos expresados en él»
    [RD:2009:899 art. 9] «sólo podrán ser modificados por los motivos válidos expresamente previstos en el contrato» -/
def changeEffective (reasonInContract durableMedium toldOfRightToLeave : Bool) (told inForce : Date) : Bool :=
  reasonInContract && durableMedium && toldOfRightToLeave && decide (civilExpiry told (.months 1) ≤ inForce)

def mayLeaveUntil (told : Date) : Date := civilExpiry told (.months 1)

theorem change_example : changeEffective true true true ⟨2026, 11, 20⟩ ⟨2026, 12, 20⟩ = true ∧ changeEffective true true true ⟨2026, 11, 20⟩ ⟨2026, 12, 19⟩ = false ∧ mayLeaveUntil ⟨2026, 11, 20⟩ = ⟨2026, 12, 20⟩ := by decide

/-- Subsidised handset, when the contract may be ended early: only if he keeps it, and at most the smaller of its value for the time left and the fees left. The lock to one network is then taken off free of charge.
    [L:2022:11 art. 67] «el usuario final no deberá abonar ninguna compensación excepto por el equipo terminal subvencionado que conserve» «la compensación debida no excederá de su valor prorrateado en el momento de la finalización del contrato o la parte restante de la tasa de servicio hasta el final del contrato, si esa cantidad fuera inferior» «será eliminada, de forma gratuita, por el operador» -/
def handset (keeps : Bool) (value termMonths monthsLeft monthlyFee : Nat) : Nat :=
  if keeps then min (value * monthsLeft / termMonths) (monthlyFee * monthsLeft) else 0

theorem handset_example : handset true 48000 24 6 3000 = 12000 ∧ handset true 48000 24 6 1500 = 9000 ∧ handset false 48000 24 6 3000 = 0 := by decide

theorem handset_not_above_fees (k : Bool) (v t m f : Nat) : handset k v t m f ≤ f * m := by unfold handset; split; exact Nat.min_le_right _ _; omega

/-- The operator must stop the service and the bill two working days after the notice. [RD:2009:899 art. 7] «comunicándolo previamente al operador con una antelación mínima de dos días hábiles al momento en que ha de surtir efectos» «El operador se abstendrá de facturar y cobrar cualquier cantidad que se haya podido devengar, por causa no imputable al usuario final, con posterioridad al plazo de dos días» `days` working days since the notice, `perDay` cents. -/
def billedAfterNotice (days perDay : Nat) : Nat := min days 2 * perDay

/-! ### Length of the notice -/

/-- Notices of article 67 and of the regulation. -/
inductive Notice where
  /-- By the operator, of a change of the conditions: at least. -/
  | changeByOperator
  /-- By the customer who leaves after the automatic extension: at most. -/
  | leavingAfterExtension
  /-- By the subscriber who ends the contract at will, under the regulation: at least. -/
  | leavingByRegulation
  deriving DecidableEq, Repr

inductive Bound where
  | atLeast | atMost
  deriving DecidableEq, Repr

/-- Day on which a notice given on `told` has run its length.
    [L:2022:11 art. 67] «Los operadores comunicarán a los usuarios finales, al menos con un mes de antelación, cualquier cambio de las condiciones contractuales» «con un preaviso máximo de un mes» [RD:2009:899 art. 7] «con una antelación mínima de dos días hábiles al momento en que ha de surtir efectos» -/
def Notice.runsUntil (n : Notice) (p : Place) (told : Date) : Date :=
  match n with
  | .changeByOperator | .leavingAfterExtension => civilExpiry told (.months 1)
  | .leavingByRegulation => adminDaysExpiry p told 2

def Notice.bound : Notice → Bound
  | .leavingAfterExtension => .atMost
  | _ => .atLeast

/-- Earliest day on which the service ends for one who leaves after the extension. `clause`: end of the notice that the contract asks for, if any; what goes beyond a month is cut. Reading adopted: without a clause the two working days of the regulation; it stays in force where it does not contradict the act, and the act sets a ceiling and no length. -/
def serviceEnds (p : Place) (told : Date) (clause : Option Date) : Date :=
  match clause with
  | none => Notice.leavingByRegulation.runsUntil p told
  | some c => if c ≤ Notice.leavingAfterExtension.runsUntil p told then c else Notice.leavingAfterExtension.runsUntil p told

/-- Told on Tuesday 1 December 2026: without a clause the service ends on Thursday 3; a clause of three months holds him until 1 January, not until March. -/
theorem notice_examples :
    serviceEnds .plain ⟨2026, 12, 1⟩ none = ⟨2026, 12, 3⟩ ∧ serviceEnds .plain ⟨2026, 12, 1⟩ (some ⟨2027, 3, 1⟩) = ⟨2027, 1, 1⟩ := by decide

/-- No clause keeps the customer longer than a month. -/
theorem no_clause_beyond_a_month (p : Place) (told c : Date) (h : ¬ c ≤ civilExpiry told (.months 1)) :
    serviceEnds p told (some c) = civilExpiry told (.months 1) := by
  simp [serviceEnds, Notice.runsUntil, h]

/-- FINDING: act and regulation do not fit: the act of 2022 lets the operator ask for up to a month, the regulation of 2009, still in force where it does not contradict the act, gives the subscriber the right to leave on two working days. Neither says which holds for a clause between the two. -/
theorem two_lengths_of_notice :
    Notice.leavingByRegulation.runsUntil .plain ⟨2026, 12, 1⟩ = ⟨2026, 12, 3⟩ ∧ Notice.leavingAfterExtension.runsUntil .plain ⟨2026, 12, 1⟩ = ⟨2027, 1, 1⟩ := by decide

/-- Before the extension the operator tells the customer that the commitment ends, how to leave, and its best tariffs; the best tariffs also once a year. The article names no number of days and no consequence. [L:2022:11 art. 67] «Con anterioridad a dicha prórroga automática, los operadores informarán a los usuarios finales de manera notoria y oportuna y en un soporte duradero de la finalización de los compromisos contractuales y los medios para rescindir el contrato» «al menos una vez al año» -/
def informedBeforeExtension (told termEnd : Date) (durableMedium meansToLeave bestTariffs : Bool) : Bool :=
  decide (told < termEnd) && durableMedium && meansToLeave && bestTariffs

/-- Packages: a right to end one part ends the whole; an additional service or handset does not begin the term anew without express consent then.
    [L:2022:11 art. 71] «el consumidor tiene derecho a rescindir el contrato íntegro respecto a todos los elementos del paquete de servicios» «no prolongará el período original del contrato al que se han añadido dichos servicios o equipos terminales, a menos que el consumidor acepte expresamente lo contrario en el momento de contratar los servicios adicionales y los equipos terminales» -/
def termEndsAfterAddition (originalEnd newEnd : Date) (expressAcceptance : Bool) : Date := if expressAcceptance then newEnd else originalEnd

/-! ## Changing the operator -/

/-- The number can be kept, also within a month after the end of the contract, without a fee; the contract with the old operator ends by itself.
    [L:2022:11 art. 70] «conservará el derecho a cambiar su número al nuevo operador durante, al menos, un mes después de la fecha de rescisión, a menos que el usuario final renuncie a ese derecho» «no se podrá transferir a los usuarios finales en contra de su voluntad o sin su consentimiento explícito» «El contrato del usuario final con el operador donante se rescindirá de forma automática con la finalización del proceso de cambio.» [L:2022:11 art. 33] «No se podrán imponer cuotas directas a los usuarios finales por la conservación del número.» -/
def numberKept (contractEnded asked : Date) (waived : Bool) : Bool := !waived && decide (asked ≤ civilExpiry contractEnded (.months 1))

/-- Is the number moved in time? On the agreed day or the next working day; the older regulation gives two working days from the day after the request, which is left (reading adopted) where no day was agreed.
    [L:2022:11 art. 70] «se les activará dicho número en el plazo de un día hábil desde la fecha acordada con el usuario final» [RD:2004:2296 art. 44] «La conservación del número se efectuará en el plazo de 2 días hábiles contados desde el siguiente a la recepción de la solicitud de baja con conservación de número.» -/
def movedInTime (dayAgreed : Bool) (workingDays : Nat) : Bool := decide (workingDays ≤ if dayAgreed then 1 else 2)

/-- Working days without service in the change: one at most. Compensation for delay is left to a decree. [L:2022:11 art. 70] «la pérdida de servicio durante el proceso de cambio y conservación no excederá de un día hábil» «dará derecho a los abonados a una compensación en los términos que se establezcan mediante real decreto» -/
def lateChange (workingDaysWithout : Nat) : Bool := decide (1 < workingDaysWithout)

/-! ## Failures of the service -/

/-- Telephone: the greater of the average bill and five monthly fees, each for the time without service; in *force majeure* only the fee. `outage` and `month` in the same unit; cents.
    [RD:2009:899 art. 15] «al menos, igual a la mayor de las dos siguientes» «El promedio del importe facturado por todos los servicios interrumpidos durante los tres meses anteriores a la interrupción, prorrateado por el tiempo que haya durado la interrupción.» «Cinco veces la cuota mensual de abono o equivalente vigente en el momento de la interrupción, prorrateado por el tiempo de duración de ésta.»
    «En interrupciones por causas de fuerza mayor, el operador se limitará a compensar automáticamente al abonado con la devolución del importe de la cuota de abono» -/
def telephoneFailure (averageBill monthlyFee outage month : Nat) (forceMajeure : Bool) : Nat :=
  if forceMajeure then monthlyFee * outage / month else max (averageBill * outage / month) (5 * monthlyFee * outage / month)

theorem telephone_example : telephoneFailure 4000 2000 3 30 false = 1000 ∧ telephoneFailure 4000 2000 3 30 true = 200 := by decide

/-- Internet: only the fee for the time without service, paid without being asked if the failure is longer than six hours between 8 and 22.
    [RD:2009:899 art. 16] «el operador deberá compensar al abonado con la devolución del importe de la cuota de abono y otras cuotas fijas, prorrateadas por el tiempo que hubiera durado la interrupción» «sea superior a seis horas en horario de 8 a 22» «se considerará que el precio correspondiente al servicio de acceso a Internet es del 50 por ciento del precio total» -/
def internetFailure (monthlyFee outage month : Nat) : Nat := monthlyFee * outage / month

def paidUnasked (daytimeHours : Nat) : Bool := decide (6 < daytimeHours)

/-- A day without telephone is worth at least five times a day without internet at the same fee. -/
theorem internet_is_cheap (f o m : Nat) (b : Nat) : internetFailure f o m ≤ telephoneFailure b f o m false := by
  simp only [internetFailure, telephoneFailure]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  exact Nat.div_le_div_right (Nat.mul_le_mul_right o (by omega))

/-- None of it is due if the customer caused the failure by fraud, by debt or by equipment without conformity. [RD:2009:899 art. 15] «No será de aplicación lo dispuesto en el apartado anterior cuando la interrupción temporal esté motivada por alguna de las causas siguientes» «en especial en caso de fraude o mora en el pago» [RD:2009:899 art. 16] «No será de aplicación lo dispuesto en el apartado anterior» «Incumplimiento grave por los abonados de las condiciones contractuales.» -/
def compensated (causedByCustomer : Bool) (amount : Nat) : Nat := if causedByCustomer then 0 else amount

/-! ## Non-payment -/

inductive Measure where
  | nothing | suspension | endOfContract
  deriving DecidableEq, Repr

/-- Times from the day on which the bill was presented; warning is always needed, and the operator has to prove it. The decree speaks of the fixed telephone line; since 28 December 2025 the act names the same times for every service, and a complaint does not stop them.
    [L:2022:11 art. 65] «no impedirá que, en caso de retraso en el pago total o parcial por el usuario durante un período superior a un mes desde la presentación a éste del documento de cargo correspondiente a la facturación del servicio de comunicaciones electrónicas, el operador pueda acordar, previo aviso al usuario, su suspensión temporal» «no impedirá que, en caso de retraso en el pago total o parcial del servicio por un período superior a tres meses o la suspensión temporal, en dos ocasiones, del contrato por mora en el pago de los servicios correspondientes, el operador pueda acordar, previo aviso al usuario, la interrupción definitiva del servicio»
    [RD:2009:899 art. 19] «El retraso en el pago total o parcial por el abonado durante un período superior a un mes desde la presentación a éste del documento de cargo» «previo aviso al abonado» «éste deberá ser mantenido para todas las llamadas entrantes, excepto las de cobro revertido, y las llamadas salientes de urgencias»
    [RD:2009:899 art. 20] «por un período superior a tres meses o la suspensión temporal, en dos ocasiones» -/
def forDebt (presented today : Date) (warned : Bool) (earlierSuspensions : Nat) : Measure :=
  if !warned then .nothing
  else if decide (civilExpiry presented (.months 3) < today) || decide (2 ≤ earlierSuspensions) then .endOfContract
  else if civilExpiry presented (.months 1) < today then .suspension
  else .nothing

theorem no_warning_no_cut (a b : Date) (n : Nat) : forDebt a b false n = .nothing := by simp [forDebt]

theorem debt_example : forDebt ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ true 0 = .nothing ∧ forDebt ⟨2026, 9, 1⟩ ⟨2026, 10, 2⟩ true 0 = .suspension ∧ forDebt ⟨2026, 9, 1⟩ ⟨2026, 12, 2⟩ true 0 = .endOfContract := by decide

/-- What is not paid takes with it only its own service: debt for premium services or for goods on the same bill does not cut the telephone.
    [RD:2009:899 art. 19] «sólo dará lugar a la suspensión de tales servicios» [RD:2009:899 art. 23] «no podrá ser suspendido en el mismo, sin perjuicio de la deuda que pueda subsistir por el importe impagado en otros conceptos» «facultará al usuario final a considerar que la totalidad de la factura se libra por servicios que no tienen la consideración de comunicaciones electrónicas» -/
inductive Unpaid where
  | telephone | internet | premiumService | goodsOrOther
  deriving DecidableEq, Repr

def Unpaid.cutsTelephone : Unpaid → Bool
  | .telephone => true
  | _ => false

/-- Premium and international calls can be blocked on request; after ten days the operator bears their cost. [RD:2009:899 art. 24] «como máximo en el plazo de 10 días desde la recepción de la comunicación del abonado» «serán de cargo del operador los costes derivados del servicio cuya desconexión se solicita» -/
def premiumCallOnCustomer (blockAsked : Option Date) (call : Date) : Bool :=
  match blockAsked with
  | none => true
  | some d => decide (call ≤ d.addDays 10)

/-- Deposit for a fixed line: only for past debts, repeated delay, public telephones, premium services, or fraud by leave of the ministry. [RD:2009:899 art. 6] «únicamente podrán exigir a los abonados a dicho servicio la constitución de un depósito de garantía» «hubieran dejado impagados uno o varios recibos, en tanto subsista la morosidad» -/
def depositAllowed (debtOrRepeatedDelay publicTelephone premiumProvider authorised : Bool) : Bool := debtOrRepeatedDelay || publicTelephone || premiumProvider || authorised

/-- Free suspension at the wish of the customer: one to three months, 90 days a year, at half the fee. [RD:2009:899 art. 19] «no será menor de un mes ni superior a tres meses» «se deducirá de la cuota de abono la mitad del importe proporcional» -/
def feeWhileSuspended (fee : Nat) : Nat := fee - fee / 2

/-- Complaints: reference number, free service, answer of the State office in six months. [RD:2009:899 art. 26] «El servicio de atención al cliente del operador, de carácter gratuito» «el operador estará obligado a comunicar al abonado el número de referencia» [RD:2009:899 art. 27] «El plazo para resolver y notificar la resolución será de seis meses.» -/
def decisionBy (filed : Date) : Date := adminExpiry .plain filed (.months 6)

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Highest fine in euros where the ministry punishes, and years of limitation. [L:2022:11 art. 109] «multa por importe de hasta veinte millones de euros» «multa por importe de hasta dos millones de euros» «multa por importe de hasta 100.000 euros» [L:2022:11 art. 113] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves al año.» -/
def Gravity.fineAndYears : Gravity → Nat × Nat
  | .minor => (100000, 1)
  | .serious => (2000000, 2)
  | .verySerious => (20000000, 3)

end SpanishLaw.Public.Telecommunications
