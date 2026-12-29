import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days

/-!
# Own dealing of staff, sharing out of orders, and what a fund investor is sent

Personal transactions of directors and employees of investment firms, managers of funds and of pension funds; how a manager shares a common order among its clients; related transactions; confirmation of a subscription or
redemption, periodic reports and the yearly statement of position. Orders of clients of an investment firm are in `Business/OrderExecution`, its own statements in `Business/ClientInformation`.

COVERS L:2023:6 176
COVERS RD:2023:813 5, 22, 83
COVERS BOE-A-2014-3559 norma-quinta
COVERS L:2003:35 17, 18, 67
COVERS RD:2012:1082 4, 106, 142, 143, 145, 150
COVERS BOE-A-2009-20499 norma-3, norma-5, norma-5-bis
COVERS BOE-A-2008-16091 norma-2, norma-4, norma-5, norma-6, norma-7
COVERS RD:2004:304 80-bis, 85-bis
LEFT OUT L:2023:6 176: the other matters of organisation, partly in `Business/ConflictsAndControl` and `Business/ProductGovernance`
LEFT OUT RD:2023:813 5: what national advisers may do, their capital and insurance
LEFT OUT RD:2023:813 22: the other articles that bind banks (`Business/ClientClassification`)
LEFT OUT BOE-A-2014-3559 norma-quinta: the other tasks of the compliance unit
LEFT OUT L:2003:35 17: contents of prospectus and reports, registration
LEFT OUT L:2003:35 67: repeated or small transactions by a simplified procedure, leave by the general meeting of a company
LEFT OUT RD:2012:1082 4, 106, 145: certificates and net asset value, organisation and audit, list of related transactions
LEFT OUT BOE-A-2009-20499 norma-3, norma-5: the other policies of the manager
LEFT OUT BOE-A-2008-16091 norma-2, norma-6: expense ratio, related transactions in the report, electronic filing
LEFT OUT RD:2004:304 80-bis, 85-bis: segregation of tasks, reconstruction of transactions, penalties
What a person concerned may buy, when he must report it and to whom is only in articles 28 and 29 of Delegated Regulation (EU) 2017/565 and in the code of each firm: not in the texts.
-/

namespace SpanishLaw.Business.StaffDealingAndFundReports

open SpanishLaw.Core

/-! ## Own dealing of staff -/

inductive Firm where
  /-- Investment firm. -/
  | investmentFirm
  /-- National advice firm (*empresa de asesoramiento financiero nacional*). -/
  | nationalAdviser (legalPerson : Bool)
  /-- Bank that gives investment services. -/
  | bankWithInvestmentServices
  /-- Manager of investment funds (*SGIIC*), or an investment company that runs itself. -/
  | fundManager
  /-- Depositary or distributor of funds. -/
  | fundDepositaryOrDistributor
  /-- Manager of pension funds. -/
  | pensionManager
  | pensionDepositaryOrDistributor
  deriving DecidableEq, Repr

/-- Whether a Spanish text wants rules of the firm on the personal transactions of its people. `none`: no text read here says it for this firm itself.
[L:2023:6 art. 176] «Las empresas de servicios de inversión, así como las empresas de asesoramiento financiero nacionales que sean personas jurídicas» «así como las normas pertinentes aplicables a las operaciones personales de dichas personas»
[RD:2023:813 art. 83] «cumplan las obligaciones que les impone la Ley 6/2023, de 17 de marzo, así como las normas pertinentes aplicables a las operaciones personales de dichas personas recogidas en los artículos 28 y 29 del citado Reglamento Delegado (UE) 2017/565 de la Comisión»
[RD:2012:1082 art. 142] «Las SGIIC, las entidades depositarias, las IIC que revistan la forma de sociedad y cuya gestión no esté encomendada a una SGIIC, las entidades diferentes de una SGIIC que gestionen los activos de una IIC y las entidades comercializadoras deberán elaborar un reglamento interno de conducta» «Deberán contener, de modo expreso, el régimen de operaciones personales de los consejeros, empleados y apoderados o agentes de la empresa»
[RD:2004:304 art. 80-bis] «Deberá contar con normas que regulen las transacciones personales de sus empleados y las inversiones en instrumentos financieros que realicen por cuenta propia.»
Banks: article 176 names investment firms and advisers, but the decree carries it, and its own article 83, over to banks that give investment services: [RD:2023:813 art. 22] «Los siguientes preceptos serán de aplicación a las entidades de crédito cuando presten uno o varios servicios o realicen una o varias actividades de inversión»
An adviser who is a natural person: the act names only legal persons, but leaves the others to the decree, and the decree binds all national advice firms, a word that takes in both.
[L:2023:6 art. 176] «se establecerán los requisitos de organización interna exigibles a las empresas de asesoramiento financiero nacionales que sean personas físicas.» [RD:2023:813 art. 83] «Las empresas de servicios de inversión y empresas de asesoramiento financiero nacional establecerán políticas y procedimientos adecuados y suficientes» [RD:2023:813 art. 5] «Estas personas físicas y jurídicas se denominarán empresas de asesoramiento financiero nacional.»
The depositary and the distributor of pension plans need a code, but no text orders this content. -/
def rulesOnStaffDealing : Firm → Option Bool
  | .investmentFirm | .nationalAdviser _ | .bankWithInvestmentServices | .fundManager | .fundDepositaryOrDistributor | .pensionManager => some true
  | .pensionDepositaryOrDistributor => none

/-- Whom the rules must reach at least. -/
inductive Person where
  | director | seniorManager | employee | agentOrAttorney
  /-- Husband, wife, child, company of one of these. -/
  | closePerson
  deriving DecidableEq, Repr

/-- `none`: the Spanish text does not name them. For pension managers only employees are named, for national advisers, whom the circular leaves out, senior management, employees and agents: [RD:2023:813 art. 83] «incluidos su personal de alta dirección, personal empleado y agentes vinculados». The rules on funds do not name senior managers by themselves, but they are employees or attorneys, READING. [BOE-A-2014-3559 art. norma-quinta] «de consejeros, directivos, empleados y apoderados o agentes de las entidades, establecido en su reglamento interno de conducta» [BOE-A-2009-20499 art. norma-5] «El régimen de operaciones personales de consejeros, directivos, empleados y apoderados o agentes de la SGIIC o sociedad de inversión establecido en su reglamento interno de conducta.» -/
def reached (f : Firm) (p : Person) : Option Bool :=
  match rulesOnStaffDealing f, p with
  | none, _ => none
  | some _, .closePerson => none
  | some _, .employee => some true
  | some _, q => match f, q with
    | .pensionManager, _ | .nationalAdviser _, .director => none
    | _, _ => some true

/-- Who checks that the code is kept: the compliance unit, for investment firms, banks that give such services, fund managers, and national advisers; the circulars do not name the last, but the decree wants the same function of them: [RD:2023:813 art. 83] «A estos efectos, las citadas entidades deberán establecer y mantener una función permanente y efectiva de verificación del cumplimiento que actúe con independencia» [BOE-A-2014-3559 art. norma-quinta] «El régimen de operaciones personales» -/
def complianceChecks : Firm → Option Bool
  | .investmentFirm | .nationalAdviser _ | .bankWithInvestmentServices | .fundManager => some true
  | _ => none

/-- When the code of a firm of the fund business may begin to apply: only after it was sent to the commission, which may recommend; if it finds a breach of the law, the firm must change it. No leave is needed. [RD:2012:1082 art. 142] «deberán remitirse a la CNMV previamente a su aplicación, la cual podrá efectuar recomendaciones.» «que deberán realizar las modificaciones necesarias que aseguren su cumplimiento.» -/
def codeMayApply (sentBefore faultNotified corrected : Bool) : Bool := sentBefore && (!faultNotified || corrected)

/-- Whether a breach of the code can be punished by the authority. In the fund business only so far as the clause broken carries out the rules on conduct; for pension funds the text has no such limit. For investment firms and banks the articles read here do not say: `none`. [RD:2012:1082 art. 142] «en cuanto su contenido sea desarrollo de las disposiciones a que se refiere el artículo 134, podrán dar lugar a la imposición de las correspondientes sanciones administrativas» `developsTheAct`: the clause broken carries out those rules. [RD:2004:304 art. 85-bis] «El incumplimiento de lo previsto en los reglamentos internos de conducta podrá dar lugar a la imposición de las correspondientes sanciones administrativas» -/
def codeBreachPunishable (f : Firm) (developsTheAct : Bool) : Option Bool :=
  match f with
  | .fundManager | .fundDepositaryOrDistributor => some developsTheAct
  | .pensionManager | .pensionDepositaryOrDistributor => some true
  | _ => none

/-- FINDING: a clause that a manager added on its own, beyond the rules on conduct, can cost it an administrative penalty if it manages pension funds, not if it manages investment funds. -/
theorem stricter_clause_punished_only_for_pensions :
    codeBreachPunishable .pensionManager false = some true ∧ codeBreachPunishable .fundManager false = some false := ⟨rfl, rfl⟩

/-! ## Sharing out a common order -/

/-- How a manager placed an order for several funds or clients. -/
structure CommonOrder where
  /-- Who gets what was decided before the order went to the broker. -/
  decidedBeforeSending : Bool
  /-- Criteria objective and set beforehand. -/
  presetCriteria : Bool
  fair : Bool
  /-- Papers show it: objective, verifiable, not to be tampered with. -/
  provable : Bool
  deriving DecidableEq, Repr

/-- Managers of funds and of pension funds. It is not enough that the split was fair; it must have been fixed before the result was known, and be provable.
[RD:2012:1082 art. 143] «deberán permitir acreditar que las decisiones de inversión a favor de una determinada institución de inversión colectiva, o cliente, se adoptan con carácter previo a la transmisión de la orden al intermediario.» «debe disponer de criterios, objetivos y preestablecidos, para la distribución o desglose de operaciones que afecten a varias IIC, o clientes, que garanticen la equidad y no discriminación entre ellos.»
[BOE-A-2009-20499 art. norma-3] «sin el conocimiento previo del resultado de la operación.» «En todo caso, el cumplimiento de estos requisitos deberá quedar acreditado documentalmente, de manera objetiva, verificable y no manipulable.»
[RD:2004:304 art. 85-bis] «deberá disponer de criterios, objetivos y preestablecidos, para la distribución o desglose de operaciones que afecten a varios fondos de pensiones o clientes» -/
def CommonOrder.lawful (o : CommonOrder) : Bool := o.decidedBeforeSending && o.presetCriteria && o.fair && o.provable

/-! ## Related transactions -/

/-- A transaction of the manager with its own directors or managers, or a fund's with the group. -/
structure RelatedTransaction where
  onlyInInterestOfFund : Bool
  atMarketOrBetter : Bool
  confirmedByIndependentUnit : Bool
  /-- With people who hold office in the manager, and of significant volume. -/
  withOfficersAndSignificant : Bool
  /-- Directors in all, those who abstain as parties, votes in favour. -/
  directors : Nat
  abstaining : Nat
  inFavour : Nat
  clearOnAgenda : Bool
  secretVote : Bool
  deriving DecidableEq, Repr

/-- [L:2003:35 art. 67] «se realiza en interés exclusivo de la IIC y a precios o en condiciones iguales o mejores que los de mercado.» «deberá ser adoptada por una unidad independiente de la sociedad gestora.»
[RD:2012:1082 art. 145] «El asunto deberá incluirse en el orden del día con la debida claridad.» «deberá abstenerse de participar en la votación.» «La votación será secreta.» «por mayoría de dos tercios del total de consejeros, excluyendo del cómputo a los consejeros que, en su caso, se abstengan» The two thirds are of all directors but the parties, not of those present. -/
def RelatedTransaction.lawful (t : RelatedTransaction) : Bool :=
  t.onlyInInterestOfFund && t.atMarketOrBetter && t.confirmedByIndependentUnit &&
    (!t.withOfficersAndSignificant || (t.clearOnAgenda && t.secretVote && decide (0 < t.inFavour) && decide (2 * (t.directors - t.abstaining) ≤ 3 * t.inFavour)))

/-- Who holds the control of related transactions, since 25 December 2026: one of senior management at least, unless an independent committee of the board has it. [BOE-A-2009-20499 art. norma-5-bis] «al menos un miembro de la alta dirección que asuma su titularidad y la responsabilidad de las funciones de control de estas operaciones, a no ser que dichas funciones recaigan en una comisión independiente creada en el seno del consejo de administración» -/
def controlBodyInOrder (seniorManagerInCharge independentBoardCommittee : Bool) : Bool := seniorManagerInCharge || independentBoardCommittee

/-! ## What the investor in a fund is sent -/

/-- Last day for the confirmation of a subscription or redemption: the first working day after it was carried out, or after the third party confirmed it to the manager. READING: working days as in administrative procedure. `none`: nothing is owed, for a third party sends at once a confirmation with the same content. A confirmation under the general rules for investment firms does as well: [RD:2012:1082 art. 150] «Sin perjuicio de lo previsto en los párrafos anteriores, la confirmación realizada conforme al artículo 68 del Real Decreto 217/2008 basta para cumplir la obligación prevista en el primer párrafo.»
[RD:2012:1082 art. 150] «se lo notificarán a este en un soporte duradero a más tardar el primer día hábil siguiente a dicha ejecución o, si es un tercero quien envía la confirmación de esta a la sociedad de gestión o a la IIC, a más tardar el primer día hábil siguiente a la recepción de dicha confirmación.» «no se aplicará cuando la notificación fuera a contener la misma información que la confirmación que deba ser enviada sin demora al partícipe o accionista por un tercero.» -/
def confirmationBy (p : Place) (executed : Date) (confirmedByThird : Option Date) (thirdSendsTheSame : Bool) : Option Date :=
  if thirdSendsTheSame then none else some (adminDaysExpiry p (confirmedByThird.getD executed) 1)

/-- For a savings plan: each order, or the data at least each half-year. `monthsBetween`: between two notices. [RD:2012:1082 art. 150] «o facilitará a aquel con una periodicidad al menos semestral los datos señalados en el apartado anterior.» -/
def periodicOrdersNoticeEnough (eachOrder : Bool) (monthsBetween : Nat) : Bool := eachOrder || decide (monthsBetween ≤ 6)

/-- The costs are told in one sum; the breakdown if the investor asks. [RD:2012:1082 art. 150] «La suma total de las comisiones y gastos cobrados, con su desglose por partidas si el inversor así lo solicita.» -/
def costsToldRightly (total asked breakdown : Bool) : Bool := total && (!asked || breakdown)

inductive Report where
  /-- First half-year. -/
  | halfYear
  /-- First part of the annual report: the second half-year. -/
  | annualFirstPart
  /-- Accounts, management report and audit. -/
  | annualSecondPart
  /-- First or third quarter: only if the prospectus promises it. -/
  | quarterly
  /-- *Estado de posición*: what the investor holds at the end of the year. -/
  | position
  deriving DecidableEq, Repr

/-- What the investor said about his mail. -/
structure Wishes where
  /-- Gave up the half-yearly and annual reports, in a separate signed paper, after he had received the first. -/
  waived : Bool
  /-- Asked for the quarterly report in a separate signed paper. -/
  askedQuarterly : Bool
  /-- Agreed on a durable medium to electronic sending. -/
  agreedElectronic : Bool
  /-- Gave no data for it, or wrote that he prefers paper. -/
  noDataOrPrefersPaper : Bool
  professional : Bool
  deriving DecidableEq, Repr

/-- Whether the report is sent to him. A waiver of the two main reports takes the quarterly with it, and can be taken back. The waiver speaks of the reports, not of the statement of position.
[L:2003:35 art. 18] «salvo renuncia expresa del partícipe o accionista, los informes anual y semestral deberán serle remitidos por medios telemáticos, salvo que no facilite los datos necesarios para ello o manifieste por escrito su preferencia por recibirlos físicamente, en cuyo caso se le remitirán versiones en papel, siempre de modo gratuito.»
[BOE-A-2008-16091 art. norma-4] «podrá renunciar al envío del informe anual y semestral en documento escrito separado y debidamente firmado, tras la recepción de la primera información periódica. Tal renuncia tendrá el carácter de revocable.» «La renuncia al informe semestral y anual supondrá, en su caso, la renuncia a los informes trimestrales.»
[L:2003:35 art. 17] «deberán indicar en cada folleto si van a proporcionar información trimestral de forma voluntaria.» -/
def Report.sent (r : Report) (w : Wishes) (prospectusPromisesQuarterly : Bool) : Bool :=
  match r with
  | .position => true
  | .quarterly => prospectusPromisesQuarterly && w.askedQuarterly && !w.waived
  | _ => !w.waived

/-- Last day for sending, from the end of the period. [BOE-A-2008-16091 art. norma-4] «en el plazo de un mes a contar del cierre del período de referencia» «La segunda parte del informe anual se remitirá al partícipe o socio dentro de los cinco primeros meses de cada ejercicio.» [BOE-A-2008-16091 art. norma-7] «El envío deberá realizarse en el plazo máximo de un mes a partir de las fechas de referencia establecidas en el artículo 4.3» [RD:2012:1082 art. 4] «al final del ejercicio, un estado de su posición en el fondo.» READING: the five months are those of the year after the one reported. -/
def Report.sendBy (r : Report) (periodEnd : Date) : Date :=
  match r with
  | .annualSecondPart => ⟨periodEnd.year + 1, 5, 31⟩
  | _ => civilExpiry periodEnd (.months 1)

/-- Who sends the statement of position: the manager, or the distributor if the register of the manager does not show the investors by name. The circular names instead the depositary that distributes. [RD:2012:1082 art. 4] «La SGIIC, o el comercializador de las participaciones, en el caso de que en el registro de la sociedad gestora las participaciones no figuren a nombre de los partícipes» [BOE-A-2008-16091 art. norma-7] «La sociedad gestora o el depositario de IIC, cuando este último sea comercializador» -/
inductive Sender where
  | manager | distributor
  deriving DecidableEq, Repr
def positionSender (investorNamedInRegister : Bool) : Sender := if investorNamedInRegister then .manager else .distributor

/-- Whether it goes by electronic means under the act and its regulation: always, but for a small investor who gave no data or prefers paper. [RD:2012:1082 art. 4] «Dicho estado deberá ser remitido por medios telemáticos excepto cuando aquellos inversores que no sean considerados clientes profesionales» The exception for the reports in article 18.2 does not leave the professionals out; the general rule of 18.3 does: [L:2003:35 art. 18] «excepto cuando aquellos inversores que no sean considerados clientes profesionales» -/
def electronicByAct (r : Report) (w : Wishes) : Bool :=
  !w.noDataOrPrefersPaper || (r == .position && w.professional)

/-- And under the circular: only with his agreement. His own orders on the reports go by electronic mail with a receipt within one day, or on the website of the manager, without a receipt: [BOE-A-2008-16091 art. norma-4] «No obstante, la gestora podrá prever que los trámites anteriores se lleven a cabo desde su página web, mediante sistemas cifrados.» [BOE-A-2008-16091 art. norma-4] «Podrá realizarse por vía telemática, siempre que conste la conformidad del inversor a dicho sistema de transmisión en un soporte duradero.» [BOE-A-2008-16091 art. norma-7] «Dicha remisión se podrá realizar por cualquier medio telemático, siempre que conste la conformidad del inversor» -/
def electronicByCircular (w : Wishes) : Bool := w.agreedElectronic

/-- How long the orders of the investor on his reports are kept: five years, or until he leaves the fund. The text gives the two as alternatives. [BOE-A-2008-16091 art. norma-4] «durante un período de cinco años desde que la orden es recibida, o hasta que el socio o partícipe pierda tal condición.» READING: the earlier of the two is enough. -/
def wishesKeptUntil (received : Date) (left : Option Date) : Date :=
  let five := civilExpiry received (.years 5)
  match left with
  | some l => if l < five then l else five
  | none => five

/-- For a further purchase of the same fund the papers before subscription are not owed again; the proof that they were given lies on the manager or distributor. [BOE-A-2008-16091 art. norma-5] «sólo será exigible con respecto a la primera suscripción.» «deberán acreditar el cumplimiento de las obligaciones de información» -/
def papersBeforePurchaseOwed (firstPurchase : Bool) : Bool := firstPurchase

/-! ## Theorems -/

/-- FINDING: act and circular disagree on the mail of an investor who said nothing. For the act and the decree electronic sending is the rule and paper the exception; the circular, amended as late as 25 December 2026, still wants his recorded agreement. Of the two the act has the higher rank. -/
theorem silent_investor (r : Report) : let w := Wishes.mk false false false false false
    electronicByAct r w = true ∧ electronicByCircular w = false := by cases r <;> decide

/-- An adviser who works alone needs a policy on his own purchases and a function that checks it, no less than an advice company. -/
theorem lone_adviser_too (company : Bool) : rulesOnStaffDealing (.nationalAdviser company) = some true ∧ complianceChecks (.nationalAdviser company) = some true := ⟨rfl, rfl⟩

/-- A fair split decided after the price was known is unlawful, however fair. -/
theorem late_allocation (o : CommonOrder) (h : o.decidedBeforeSending = false) : o.lawful = false := by simp [CommonOrder.lawful, h]

/-- The statement of position comes to an investor who waived everything; the quarterly report does not. -/
theorem waiver_reaches (w : Wishes) (q : Bool) (h : w.waived = true) : Report.sent .position w q = true ∧ Report.sent .quarterly w q = false := by
  simp [Report.sent, h]

/-- No Spanish text names the husband or wife of the employee. -/
theorem close_persons_unnamed (f : Firm) : reached f .closePerson = none := by cases f <;> rfl

/-! ## Worked cases -/

/-- Nine directors, one a party who abstains, six votes for: six of eight are over two thirds; five are not. -/
example : (RelatedTransaction.mk true true true true 9 1 6 true true).lawful = true ∧ (RelatedTransaction.mk true true true true 9 1 5 true true).lawful = false := by decide

/-- Redemption carried out on Wednesday 30 December 2026: confirmed by Thursday 31. On Thursday 31: by Monday 4 January 2027. -/
example : confirmationBy .plain ⟨2026, 12, 30⟩ none false = some ⟨2026, 12, 31⟩ ∧ confirmationBy .plain ⟨2026, 12, 31⟩ none false = some ⟨2027, 1, 4⟩ := by decide

/-- Statement of position for 2026: by 31 January 2027; accounts: by the end of May. -/
example : Report.sendBy .position ⟨2026, 12, 31⟩ = ⟨2027, 1, 31⟩ ∧ Report.sendBy .annualSecondPart ⟨2026, 12, 31⟩ = ⟨2027, 5, 31⟩ := by decide

end SpanishLaw.Business.StaffDealingAndFundReports
