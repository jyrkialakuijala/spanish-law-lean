import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Insolvency

/-!
# Leasing, factoring and credit for small businesses

Financial leasing (*arrendamiento financiero*) and the way to recover the goods, assignment of business claims to a bank (*factoring*), the notice a bank owes a small business before it cuts its credit, finance establishments, securitisation funds and national crowdfunding platforms.
Assignment of claims in general is in `Civil/Claims`, sale by instalments in `Civil/InstalmentSale`.

COVERS L:2014:10 da-3
COVERS L:1998:28 1, da-1
COVERS L:2014:27 106
COVERS LEC 250
COVERS RDLEG:2020:1 150
COVERS L:1999:1 da-3
COVERS L:2015:5 1-4, 6, 15, 17, 20, 55
LEFT OUT L:2014:10 da-3: side activities of the lessor
LEFT OUT L:1998:28 da-1: address for demands, section of the register, repealed insolvency proceedings
LEFT OUT L:2014:27 106: assets under construction, loss of the asset, other minimum terms set by regulation
LEFT OUT LEC 250: every claim but the one on leased goods
LEFT OUT L:2015:5 1, 2, 6, 15, 17, 20: list of the information, templates, hybrid establishments, issue of securities, approval by the CNMV
LEFT OUT L:2015:5 5, 7-14, 16, 18, 19, 21-54, 56, 94: licence and supervision, managers of the funds, harmonised platforms (governed by the regulation of the Union), changes of other acts
-/

namespace SpanishLaw.Business.Leasing

open SpanishLaw.Core

/-! ## Financial leasing -/

inductive Goods where
  | movable
  /-- Real estate and industrial establishments. -/
  | immovable
  deriving DecidableEq, Repr

structure Contract where
  goods : Goods
  onlyObjectIsUse : Bool
  /-- Acquired by the lessor for this purpose as the user specified. -/
  boughtToUsersOrder : Bool
  /-- Leased again after the first user did not acquire the goods. -/
  secondUser : Bool
  periodicPayments : Bool
  /-- Only for the farm, fishing, industrial, commercial, craft, service or professional activity of the user. -/
  onlyForBusiness : Bool
  optionToBuyAtEnd : Bool
  deriving DecidableEq, Repr

/-- [L:2014:10 art. da-3] «aquellos contratos que tengan por objeto exclusivo la cesión del uso de bienes muebles o inmuebles, adquiridos para dicha finalidad según las especificaciones del futuro usuario, a cambio de una contraprestación consistente en el abono periódico de cuotas. Los bienes objeto de cesión habrán de quedar afectados por el usuario únicamente a sus explotaciones agrícolas, pesqueras, industriales, comerciales, artesanales, de servicios o profesionales. El contrato de arrendamiento financiero incluirá necesariamente una opción de compra, a su término, en favor del usuario.» «el arrendador podrá cederlo a un nuevo usuario, sin que el principio establecido en el párrafo anterior se considere vulnerado» -/
def Contract.isFinancialLease (c : Contract) : Bool :=
  c.onlyObjectIsUse && (c.boughtToUsersOrder || c.secondUser) && c.periodicPayments && c.onlyForBusiness && c.optionToBuyAtEnd

/-- A car for private use, or one without an option to buy (*renting*), is no financial lease, whatever the contract is called. -/
theorem private_car_or_no_option (c : Contract) (h : c.onlyForBusiness = false ∨ c.optionToBuyAtEnd = false) :
    c.isFinancialLease = false := by
  rcases h with h | h <;> simp [Contract.isFinancialLease, h]

/-! ### Corporate tax -/

inductive Lessor where
  | bank | financeEstablishment | otherCompany
  deriving DecidableEq, Repr

/-- Do the special tax rules reach the contract? `years` is its duration.
[L:2014:27 art. 106] «los contratos de arrendamiento financiero en los que el arrendador sea una entidad de crédito o un establecimiento financiero de crédito» «una duración mínima de 2 años cuando tengan por objeto bienes muebles y de 10 años cuando tengan por objeto bienes inmuebles o establecimientos industriales» «deberá permanecer igual o tener carácter creciente a lo largo del período contractual» -/
def taxRules (c : Contract) (l : Lessor) (years : Nat) (recoveryPartsNeverFall partsShownApart : Bool) : Bool :=
  c.isFinancialLease && l != .otherCompany && recoveryPartsNeverFall && partsShownApart &&
    decide ((match c.goods with | .movable => 2 | .immovable => 10) ≤ years)

/-- What the lessee deducts in a year for the recovery of the cost; `rate` is the linear depreciation of the official tables in basis points.
[L:2014:27 art. 106] «salvo en el caso de que el contrato tenga por objeto terrenos, solares y otros activos no amortizables» «no podrá ser superior al resultado de aplicar al coste del bien el duplo del coeficiente de amortización lineal según tablas de amortización oficialmente aprobadas que corresponda al citado bien. El exceso será deducible en los períodos impositivos sucesivos, respetando igual límite.» «se tomará el duplo del coeficiente de amortización lineal según tablas de amortización oficialmente aprobadas multiplicado por 1,5»

`smallCompany`: taxed under chapter XI of title VII. The interest is always deductible and not counted here. -/
def deductible (depreciable smallCompany : Bool) (recovery cost : NatCents) (rate : Nat) : NatCents :=
  if !depreciable then 0 else min recovery (cost * (if smallCompany then 3 * rate else 2 * rate) / 10000)

/-- A machine of 100,000 euros at 12 %, with 40,000 paid towards its cost in the year: 24,000 now, or 36,000 for a small company, the rest later. -/
theorem machine_example :
    deductible true false (euros 40000) (euros 100000) 1200 = euros 24000 ∧
    deductible true true (euros 40000) (euros 100000) 1200 = euros 36000 ∧
    deductible false true (euros 40000) (euros 100000) 1200 = 0 := by decide

/-! ### Default of the lessee -/

/-- How the lease was put down. -/
structure Form where
  /-- A public deed or a policy intervened by a notary (article 517.2, 4 and 5 of the procedure act). -/
  enforceableDocument : Bool
  registered : Bool
  officialModel : Bool
  /-- Tangible movables that are not used up and can be identified, by a serial number or otherwise. -/
  identifiableMovable : Bool
  deriving DecidableEq, Repr

/-- Execution on the whole property of the debtor without a lawsuit first.
[L:1998:28 art. da-1] «Únicamente constituirán título suficiente para fundar la acción ejecutiva sobre el patrimonio del deudor los contratos de arrendamiento financiero que consten en alguno de los documentos a que se refieren los números 4.º y 5.º del apartado segundo del artículo 517 de la Ley de Enjuiciamiento Civil.» -/
def Form.directExecution (f : Form) : Bool := f.enforceableDocument

/-- The special way to get the goods back, as the act on instalment sales opens it. It serves the lease of movables without an option to buy too (paragraph 7). Reading adopted: like the rest of that act it is only for its goods, not for land and buildings.
[L:1998:28 art. 1] «bienes muebles corporales no consumibles e identificables»
[L:1998:28 art. da-1] «En caso de incumplimiento de un contrato de arrendamiento financiero que conste en alguno de los documentos a que se refieren los números 4.º y 5.º del apartado segundo del artículo 517 de la Ley de Enjuiciamiento Civil o que se haya inscrito en el Registro de Venta a Plazos de Bienes Muebles y formalizado en el modelo oficial establecido al efecto, el arrendador, podrá pretender la recuperación del bien» «Lo previsto en los apartados 2, 3, 4 y 5 será de aplicación a los contratos de arrendamiento de bienes muebles.» -/
def Form.specialRecovery (f : Form) : Bool := f.identifiableMovable && (f.enforceableDocument || (f.registered && f.officialModel))

/-- The summary oral trial that this way leads to, as the procedure act opens it.
[LEC art. 250] «sobre el incumplimiento de un contrato de arrendamiento financiero, de arrendamiento de bienes muebles, o de un contrato de venta a plazos con reserva de dominio, siempre que estén inscritos en el Registro de Venta a Plazos de Bienes Muebles y formalizados en el modelo oficial establecido al efecto» -/
def Form.summaryTrial (f : Form) : Bool := f.identifiableMovable && f.registered && f.officialModel

/-- FINDING: a lease in a notarial document that is not registered may use the special recovery of the act on instalment sales, whose court step is the action of article 250.1, 11 of the procedure act; that article is only for leases that are registered and on the official form. The lessor is sent to a door that stays closed. -/
theorem sent_to_a_closed_door :
    ∃ f : Form, f.specialRecovery = true ∧ f.summaryTrial = false := ⟨⟨true, false, false, true⟩, by decide⟩

/-- The gap is exactly the notarial document without register or form. -/
theorem closed_door_iff (f : Form) :
    (f.specialRecovery = true ∧ f.summaryTrial = false) ↔
      (f.identifiableMovable = true ∧ f.enforceableDocument = true ∧ (f.registered = false ∨ f.officialModel = false)) := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Last day for the lessee to pay or hand over the goods after the demand through a notary or other *fedatario público*.
[L:1998:28 art. da-1] «dentro de los tres días hábiles siguientes a aquél en que sea requerido, deberá pagar la cantidad exigida o entregar la posesión de los bienes al arrendador financiero» -/
def payOrReturnBy (p : Place) (demanded : Date) : Date := countDays p.adminDay searchDays 3 demanded

theorem demand_before_long_weekend : payOrReturnBy Place.plain ⟨2026, 4, 30⟩ = ⟨2026, 5, 6⟩ := by decide

/-- [L:1998:28 art. da-1] «La interposición de recurso contra la resolución judicial no suspenderá, en ningún caso, la recuperación y entrega del bien.» -/
def appealStopsHandover : Bool := false

/-! ### Insolvency of the lessee -/

/-- Is the lessor held up like a creditor with a mortgage? Then `Insolvency.SecuredAsset.mayStart` says from when he can act; his claim has a special privilege on the goods (`CreditorsRanking`).
[RDLEG:2020:1 art. 150] «Lo establecido en los artículos anteriores será de aplicación a las siguientes acciones» «A las acciones tendentes a recuperar los bienes cedidos en arrendamiento financiero mediante contratos inscritos en los Registros de la propiedad o de bienes muebles o formalizados en documento que lleve aparejada ejecución.» -/
def Form.recoveryHeldUp (f : Form) : Bool := f.registered || f.enforceableDocument

/-- FINDING: by the words of article 150 the wait during insolvency falls only on leases that are registered or in an enforceable document. The recovery of goods under a plain private contract is not named, so the lessor who took less care is not held up by this article. -/
theorem careless_lessor_not_held_up (f : Form) (h : f.registered = false) (k : f.enforceableDocument = false) :
    f.recoveryHeldUp = false ∧ f.specialRecovery = false := by simp [Form.recoveryHeldUp, Form.specialRecovery, h, k]

/-- [L:1998:28 art. da-1] «En los supuestos de quiebra o concurso de acreedores, los bienes cedidos en arrendamiento financiero no se incluirán en la masa, debiéndose poner a disposición del arrendador financiero, previo reconocimiento judicial, de su derecho.» -/
def goodsHandedOverByActOf1998 (rightRecognisedByCourt : Bool) : Bool := rightRecognisedByCourt

/-- FINDING: the act of 1998 still says that leased goods are outside the estate and are put at the lessor's disposal; the insolvency act of 2020 stops their recovery for a year when the business needs them. The code of insolvency is the later one and repeals what is contrary to it, but the older words remain in print. -/
theorem two_answers_for_needed_machine :
    let machine : Insolvency.SecuredAsset := ⟨⟨2026, 3, 2⟩, false, none, none, false, false⟩
    goodsHandedOverByActOf1998 true = true ∧ (Form.mk true true true true).recoveryHeldUp = true ∧
    machine.mayStart ⟨2026, 10, 1⟩ = false ∧ machine.mayStart ⟨2027, 3, 3⟩ = true := by decide

/-! ## Assignment of business claims -/

/-- A contract by which a business assigns its claims, present and future. -/
structure Assignment where
  assignorIsBusiness : Bool
  claimsFromItsBusiness : Bool
  /-- The assignee is a credit institution or a securitisation fund. -/
  toBankOrFund : Bool
  contract : Date
  /-- The contract names the future debtors. -/
  futureDebtorsNamed : Bool
  /-- Pays the assignor the claim less the cost of the service, at once or later. -/
  assigneePays : Bool
  /-- No clause puts the insolvency of the debtors on the assignee (*con recurso*). -/
  withRecourse : Bool
  /-- All or part of the claim was paid to the assignor before it fell due. -/
  paidBeforeDue : Bool

/-- `arose`: the day on which the claim arose. Read conjunctively: all conditions of the first paragraph; the third is met in either of its ways.
[L:1999:1 art. da-3] «Que el cedente sea un empresario y los créditos cedidos procedan de su actividad empresarial.» «Que el cesionario sea una entidad de crédito o un Fondo de titulización.» «existan ya en la fecha del contrato de cesión, o nazcan de la actividad empresarial que el cedente lleve a cabo en el plazo máximo de un año a contar desde dicha fecha, o que conste en el contrato de cesión la identidad de los futuros deudores» «Que el cesionario pague al cedente, al contado o a plazo, el importe de los créditos cedidos con la deducción del coste del servicio prestado.» «en el caso de que no se pacte que el cesionario responda frente al cedente de la solvencia del deudor cedido, se acredite que dicho cesionario ha abonado al cedente, en todo o en parte, el importe del crédito cedido antes de su vencimiento» -/
def Assignment.covered (a : Assignment) (arose : Date) : Bool :=
  a.assignorIsBusiness && a.claimsFromItsBusiness && a.toBankOrFund && a.assigneePays &&
  (decide (arose ≤ civilExpiry a.contract (.years 1)) || a.futureDebtorsNamed) && (!a.withRecourse || a.paidBeforeDue)

/-- Day from which third parties must accept the assignment. For a covered one, the date of the contract once certain, also for claims that arise later; for others the act is silent and the general rules hold (`none`).
[L:1999:1 art. da-3] «tendrán eficacia frente a terceros desde la fecha de celebración del contrato de cesión a que se refiere el número anterior siempre que se justifique la certeza de la fecha» -/
def Assignment.effectiveFrom (a : Assignment) (arose : Date) (dateProved : Bool) : Option Date :=
  if a.covered arose && dateProved then some a.contract else none

private def factoring : Assignment := ⟨true, true, true, ⟨2025, 5, 10⟩, false, true, true, true⟩

/-- An invoice eleven months younger than the contract follows it back to its date; one of fourteen months only if its debtor was named. -/
theorem future_invoices :
    factoring.effectiveFrom ⟨2026, 4, 10⟩ true = some ⟨2025, 5, 10⟩ ∧ factoring.effectiveFrom ⟨2026, 7, 10⟩ true = none ∧
    { factoring with futureDebtorsNamed := true }.effectiveFrom ⟨2026, 7, 10⟩ true = some ⟨2025, 5, 10⟩ := by decide

/-- The debtor of an assigned invoice paid the assignee, and is later declared insolvent.

Can the payment be attacked at all, under the further conditions of `Avoidance`? The two cases stand side by side in the text. The assignment itself has no such shelter (paragraph 3).
[L:1999:1 art. da-3] «Los pagos realizados por el deudor cedido al cesionario no estarán sujetos a la rescisión prevista en el artículo 71.1» «podrá ejercitarse la acción rescisoria cuando se hayan efectuado pagos cuyo vencimiento fuera posterior al concurso o cuando quien la ejercite pruebe que el cedente o cesionario conocían el estado de insolvencia del deudor cedido en la fecha de pago por el cesionario al cedente» -/
def paymentAttackable (dueAfterInsolvency assignorOrAssigneeKnewInsolvency : Bool) : Bool :=
  dueAfterInsolvency || assignorOrAssigneeKnewInsolvency

inductive Repayer where
  | assignor | assignee
  deriving DecidableEq, Repr

/-- [L:1999:1 art. da-3] «Dicha revocación no afectará al cesionario sino cuando se haya pactado así expresamente.» -/
def repays (agreedOnAssignee : Bool) : Repayer := if agreedOnAssignee then .assignee else .assignor

/-! ## Notice before a bank cuts the credit of a small business -/

/-- What the bank intends for the whole flow of finance to the client. -/
inductive Plan where
  | endOrNotProlong
  /-- Total in euro cents before and after, over three months of renewals. -/
  | reduce (before after : NatCents)
  deriving DecidableEq, Repr

/-- [L:2015:5 art. 1] «su intención de no prorrogar o extinguir el flujo de financiación que vengan concediendo a una pyme o de disminuirlo en una cuantía igual o superior al 35 por ciento» «el importe global de financiación sea inferior en al menos un 35 por ciento con respecto al existente en el momento en el que se debía notificar el preaviso» -/
def Plan.serious : Plan → Bool
  | .endOrNotProlong => true
  | .reduce before after => decide (100 * after ≤ 65 * before)

inductive Circumstance where
  | none
  /-- The whole flow, prolongations included, lasts three months at most. -/
  | shortFinance
  | insolvencyDeclared
  /-- Talks on a refinancing agreement or an extrajudicial payment agreement of the act of 2003. -/
  | refinancingTalks
  | bankTerminatedForBreach
  | byAgreement
  /-- Ended under the act on money laundering. -/
  | moneyLaundering
  /-- Unexpected and significant decline of the client, or of the debtors of claims that he assigned if these carry a substantial part of the finance, in the three months after the day on which notice was due, objectively shown and told in writing. -/
  | suddenDecline
  deriving DecidableEq, Repr

/-- Must a bank give notice to this small or medium business? The self-employed are included. Who is small or medium follows from the recommendation of the Commission, an input here.
[L:2015:5 art. 1] «Cuando el plazo de duración máximo del flujo de financiación, incluidas las posibles prórrogas de los contratos que lo componen, sea igual o inferior a tres meses.» «Cuando la pyme sea declarada judicialmente en concurso de acreedores, cuando se hayan iniciado negociaciones para alcanzar un acuerdo de refinanciación de los previstos en el artículo 71 bis y en la disposición adicional cuarta o un acuerdo extrajudicial de pagos de los previstos en el título X de la Ley 22/2003» «Cuando la entidad de crédito haya resuelto el contrato por incumplimiento de la pyme de sus obligaciones.» «de común acuerdo» «Cuando la entidad de crédito justifique en razones objetivas que las condiciones financieras de la pyme» «han empeorado de manera sobrevenida y significativa durante los tres meses posteriores a la fecha en la que se debería haber realizado la notificación» -/
def noticeNeeded (smallOrMedium : Bool) (p : Plan) (c : Circumstance) : Option Bool :=
  if !smallOrMedium || !p.serious then some false
  else match c with
    | .none => some true
    | .refinancingTalks => Option.none
    | _ => some false

/-- FINDING: the exception for negotiations still names refinancing and extrajudicial payment agreements of the insolvency act of 2003, which is repealed, and the present insolvency act has neither; the reference clause of 2020 sends to the corresponding rules, and today these are restructuring plans. Whether talks on such a plan free the bank from notice is not said, and the code gives no answer. -/
theorem talks_undecided : noticeNeeded true .endOrNotProlong .refinancingTalks = none := by decide

/-- A cut from 100,000 to 65,000 euros is enough, one to 65,001 is not. -/
theorem thirty_five_percent :
    noticeNeeded true (.reduce (euros 100000) (euros 65000)) .none = some true ∧
    noticeNeeded true (.reduce (euros 100000) (euros 65001)) .none = some false := by decide

/-- [L:2015:5 art. 1] «con una antelación mínima de tres meses» «se computará atendiendo a la fecha de vencimiento del contrato de crédito de mayor cuantía de los que componen el flujo de financiación» -/
def noticeInTime (received maturityOfLargest : Date) : Bool := decide (received.addMonths 3 ≤ maturityOfLargest)

/-- A smaller contract that ends sooner does not count: only the largest sets the day. -/
theorem notice_example :
    noticeInTime ⟨2026, 6, 30⟩ ⟨2026, 9, 30⟩ = true ∧ noticeInTime ⟨2026, 7, 1⟩ ⟨2026, 9, 30⟩ = false := by decide

/-- Last day for the free report on the client's credit history after the notice.
[L:2015:5 art. 2] «Dentro de los diez días hábiles a contar desde el siguiente a la notificación prevista en el artículo anterior, la entidad de crédito proporcionará gratuitamente a la pyme un documento denominado «Información Financiera-PYME»» -/
def reportAfterNotice (p : Place) (notice : Date) : Date := adminDaysExpiry p notice 10

/-- The same report on the client's own request, at any time and without reasons.
[L:2015:5 art. 2] «en el plazo de quince días hábiles, a contar desde el día siguiente al de la solicitud» -/
def reportOnRequest (p : Place) (asked : Date) : Date := adminDaysExpiry p asked 15

/-- Highest price of the report. [L:2015:5 art. 2] «en ningún caso, superará el coste de la elaboración y puesta a disposición» -/
def reportPrice (afterNotice : Bool) (cost : NatCents) : NatCents := if afterNotice then 0 else cost

/-- [L:2015:5 art. 3] «Los derechos reconocidos en este capítulo son irrenunciables.» -/
def waiverValid : Bool := false

inductive Infraction where
  | minor | serious
  deriving DecidableEq, Repr

/-- The consequence in the act is a sanction by the Bank of Spain; it says nothing on damages or on the validity of the cut.
[L:2015:5 art. 4] «tendrá la consideración de infracción grave» «y de infracción leve cuando el incumplimiento sea ocasional o aislado» -/
def noNotice (occasional : Bool) : Infraction := if occasional then .minor else .serious

/-! ## Finance establishments -/

/-- *Establecimiento financiero de crédito*, authorised by the ministry, from 25 January 2027 by the Bank of Spain: loans, factoring, leasing, guarantees, reverse mortgages. No deposits.
[L:2015:5 art. 6] «La concesión de préstamos y créditos, incluyendo crédito al consumo, crédito hipotecario y financiación de transacciones comerciales.» «El «factoring», con o sin recurso» «Los establecimientos financieros de crédito no podrán captar fondos reembolsables del público.» -/
inductive Activity where
  | loans | factoring | leasing | guarantees | reverseMortgages | deposits
  deriving DecidableEq, Repr

def establishmentMay : Activity → Bool
  | .deposits => false
  | _ => true

/-! ## Securitisation funds and crowdfunding -/

/-- Which estate answers to a creditor of one compartment of a fund? [L:2015:5 art. 15] «patrimonios separados, carentes de personalidad jurídica» «Los acreedores de un compartimento sólo podrán hacer efectivos sus créditos contra el patrimonio de dicho compartimento.» -/
def answers (creditorOf estateOf : Nat) : Bool := creditorOf == estateOf

/-- A closed fund may still take in assets and debts within the volume its deed allows; the deed cannot give more time than this.
[L:2015:5 art. 20] «un plazo máximo de cuatro meses desde la constitución durante el cual se podrán incorporar activos y pasivos hasta un volumen máximo» -/
def closedFundOpenUntil (created : Date) : Date := civilExpiry created (.months 4)

/-- Must the transferor have audited accounts of its last two years? The CNMV can dispense a new company.
[L:2015:5 art. 17] «cuentas auditadas de los dos últimos ejercicios» «vayan dirigidos únicamente a inversores cualificados» «El garante o deudor de los activos objeto de transmisión sea el Estado, una Comunidad Autónoma, una Administración Local o un organismo internacional del que España sea miembro.» -/
def auditedAccountsNeeded (tradedOnMarket onlyQualifiedInvestors publicDebtorOrGuarantor : Bool) : Bool :=
  !(!tradedOnMarket && onlyQualifiedInvestors) && !publicDebtorOrGuarantor

inductive Platform where
  /-- Governed by the regulation (EU) 2020/1503. -/
  | harmonised
  /-- National regime, entered in a register of its own. -/
  | national
  deriving DecidableEq, Repr

/-- `offer`: size of the offers it brokers. A national platform does nothing else than these.
[L:2015:5 art. 55] «que su promotor es un consumidor» «que todas las ofertas de financiación participativa intermediadas fueron por un importe superior a 5 millones de euros» -/
def platformFor (promoterIsConsumer : Bool) (offer : NatCents) : Platform :=
  if promoterIsConsumer ∨ euros 5000000 < offer then .national else .harmonised

/-- [L:2015:5 art. 55] «No podrán prestar servicios de financiación participativa de forma transfronteriza» -/
def Platform.acrossBorders : Platform → Bool
  | .harmonised => true
  | .national => false

end SpanishLaw.Business.Leasing
