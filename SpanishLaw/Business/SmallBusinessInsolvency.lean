import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Insolvency
import SpanishLaw.Business.Restructuring

/-!
# Special proceedings for very small businesses

Book three of the Insolvency Act (*microempresas*): fewer than ten workers and a small turnover or small debts. The debtor keeps the management; the proceedings go on (*continuación*) with a plan or end in liquidation.
Books one and two apply where book three is silent (art. 689): ranks in `Business/CreditorsRanking`, avoidance in `Business/Avoidance`, discharge in `Business/DebtRelief`, blame in `Business/InsolvencyLiability`.

COVERS RDLEG:2020:1 685, 686, 688, 690, 691, 693, 694, 694-bis, 697, 698, 699, 701, 703-705, 708, 711-713, 716
COVERS RDLEG:2020:1 691-bis, 691-ter, 691-quinquies, 698-bis, 698-quater, 699-bis, 699-ter, 699-quater
LEFT OUT RDLEG:2020:1 687, 689, 691-quater, 692, 697-bis, 697-ter, 702, 706, 707, 709, 710, 714, 717-720: court procedure, contents of papers, mediation, sale of the business
LEFT OUT RDLEG:2020:1 685: which assets belong to the estate
LEFT OUT RDLEG:2020:1 686: when knowledge is presumed
LEFT OUT RDLEG:2020:1 693, 697, 698-bis, 711, 712, 713: procedure of the conversion, of the homologation and of the suspension, other ways to turn claims into money, choice and pay of the administrator
LEFT OUT RDLEG:2020:1 694: set-off in a current account against avoidance
LEFT OUT RDLEG:2020:1 698: claims that no plan touches are those of `Restructuring.Claim.canBeAffected` and `publicClaimAllows`; the vote of the tax agency
LEFT OUT RDLEG:2020:1 699-bis: procedure and precautionary measures
LEFT OUT RDLEG:2020:1 708: electronic platform, assets that cannot be sold in time
LEFT OUT RDLEG:2020:1 704: how the expert is chosen and paid
-/

namespace SpanishLaw.Business.SmallBusinessInsolvency

open SpanishLaw.Core
open SpanishLaw.Business.Insolvency (State)

/-! ## Who -/

/-- The figures of the year before the application; for a member of a group, those of the group. -/
structure Figures where
  /-- Average number of workers of the last year times one hundred. -/
  workersHundredths : Nat
  /-- Hours worked by all are no more than those of fewer than ten full-time workers. -/
  hoursBelowTen : Bool
  /-- By the last closed accounts. -/
  turnover : NatCents
  liabilities : NatCents

/-- [RDLEG:2020:1 art. 685] «Haber empleado durante el año anterior a la solicitud una media de menos de diez trabajadores. Este requisito se entenderá cumplido cuando el número de horas de trabajo realizadas por el conjunto de la plantilla sea igual o inferior al que habría correspondido a menos de diez trabajadores a tiempo completo.»
    «Tener un volumen de negocio anual inferior a setecientos mil euros o un pasivo inferior a trescientos cincuenta mil euros según las últimas cuentas cerradas en el ejercicio anterior a la presentación de la solicitud. 2. Si la entidad formase parte de un grupo, los criterios fijados en el apartado anterior se computarán en base
    consolidada.» Natural persons with a business or profession are included, consumers are not. -/
def isMicroenterprise (carriesOnBusiness : Bool) (b : Figures) : Bool :=
  carriesOnBusiness && (decide (b.workersHundredths < 1000) || b.hoursBelowTen) &&
    (decide (b.turnover < euros 700000) || decide (b.liabilities < euros 350000))

/-- One of the two sums is enough: a business with debts of millions and little turnover is still a very small one. -/
theorem debts_do_not_exclude (l : NatCents) : isMicroenterprise true ⟨300, false, euros 650000, l⟩ = true := by
  have h : decide (euros 650000 < euros 700000) = true := by decide
  have k : decide (300 < 1000) = true := by decide
  simp only [isMicroenterprise, h, k, Bool.true_or, Bool.and_self]

inductive Kind where
  | continuation
  | liquidationAsGoingConcern
  | liquidation
  deriving DecidableEq, Repr

/-- Which proceedings can be opened. [RDLEG:2020:1 art. 686] «El procedimiento especial será aplicable a aquellas microempresas que se encuentren en probabilidad de insolvencia, en estado de insolvencia inminente o en insolvencia actual.» «El procedimiento especial de liquidación sin transmisión de la empresa en funcionamiento regulado en este libro
    requerirá la existencia de insolvencia actual o inminente, si lo solicita el deudor, o actual, si lo solicitan legitimados distintos del deudor.» «Si al menos el ochenta y cinco por ciento de los créditos correspondiesen a acreedores públicos, el procedimiento especial solo podrá tramitarse como procedimiento de liquidación.»
    [RDLEG:2020:1 art. 691-ter] «Los acreedores o los socios personalmente responsables de las deudas del deudor que se encuentre en estado de insolvencia actual podrán solicitar la apertura» -/
def mayOpen (k : Kind) (byDebtor : Bool) (s : State) (publicClaims allClaims : NatCents) : Bool :=
  (if byDebtor then s != .solvent else s == .current) &&
    match k with
    | .continuation => decide (100 * publicClaims < 85 * allClaims)
    | .liquidationAsGoingConcern => true
    | .liquidation => s == .imminent || s == .current

/-! ## When the debtor must file -/

/-- [RDLEG:2020:1 art. 686] «El deudor tendrá el deber legal de solicitar la apertura del procedimiento especial dentro de los dos meses siguientes a la fecha en que hubiere conocido o debido conocer el estado de insolvencia actual.» -/
def mustFileBy (knewOrShouldHave : Date) : Date := civilExpiry knewOrShouldHave (.months 2)

/-- After a notice of negotiations. [RDLEG:2020:1 art. 690] «Los efectos de la comunicación de apertura de negociaciones no podrán prorrogarse.» «Transcurridos los tres meses del periodo de negociaciones, el deudor que se encuentre en situación de insolvencia actual deberá solicitar la apertura del procedimiento especial dentro de los cinco días
    hábiles siguientes.» Public creditors are never stopped, except at the sale of necessary assets, as in `Restructuring.enforcement`. -/
def mustFileAfterNotice (p : Place) (notice : Date) (s : State) : Option Date :=
  if s == .current then some (courtDaysExpiry p false (civilExpiry notice (.months 3)) 5) else none

/-- A small business has five working days where a larger one has a month. -/
theorem shorter_than_book_two :
    mustFileAfterNotice .plain ⟨2026, 1, 15⟩ .current = some ⟨2026, 4, 22⟩ ∧
    Restructuring.mustFileAfterNotice ⟨⟨2026, 1, 15⟩, none⟩ false .current = some ⟨2026, 5, 15⟩ := by decide

/-- Whether the reductions and delays of a plan touch the claims for taxes and social security, apart from what `Claim.canBeAffected` keeps out. `threeMonths` is the day on which three months without payment of taxes, contributions or wages were complete.
    [RDLEG:2020:1 art. 691] «El deudor deberá solicitar la apertura de este procedimiento especial en el plazo de un mes, una vez transcurridos los tres meses de incumplimiento en el pago a que se refiere el artículo 2.4.5.º.» «De no solicitarse el procedimiento en el plazo anterior, las quitas y esperas que resulten de la aprobación del plan de
    continuación no afectarán a los créditos tributarios y de seguridad social.»
    [RDLEG:2020:1 art. 691-bis] «El deudor comunicará en el plazo de setenta y dos horas a la Tesorería General de la Seguridad Social y a la Agencia Estatal de Administración Tributaria la presentación de solicitud de apertura de procedimiento especial de continuación sobre el que conste su condición de acreedora.» «El incumplimiento de la obligación de
    comunicación» «excluirá a los créditos de seguridad social y de la Agencia Tributaria de las quitas y esperas» -/
def planReachesPublicClaims (threeMonths : Option Date) (filed : Date) (toldWithin72Hours : Bool) : Bool :=
  toldWithin72Hours && match threeMonths with
    | none => true
    | some d => decide (filed ≤ civilExpiry d (.months 1))

/-- Answer of the debtor to the application of a creditor: [RDLEG:2020:1 art. 691-quinquies] «en el plazo de cinco días hábiles desde la notificación» «La falta de actuación por el deudor debidamente notificado se entenderá como aceptación de la solicitud.» Solvency can be alleged, «En este supuesto, el deudor podrá solicitar una ampliación de plazo por otros
    cinco días hábiles.» but not «si la solicitud presentada por el acreedor se fundara en la existencia de un título por el cual se hubiera despachado ejecución o apremio sin que del embargo hubieran resultado bienes libres conocidos bastantes para el pago» or general attachments, or three months without paying taxes, contributions or wages. -/
def answerBy (p : Place) (notified : Date) (extended : Bool) : Date := courtDaysExpiry p false notified (if extended then 10 else 5)

/-! ## False papers -/

/-- Whether a total was seriously inaccurate. [RDLEG:2020:1 art. 688] «Se entenderá que se incurre en inexactitud grave cuando el importe total de un ejercicio, del pasivo o el del activo o el de los ingresos o el de los gastos fuese realmente superior o inferior al veinte por ciento del consignado en el formulario, siempre que suponga un importe de al menos 10.000 euros.»
    Reading adopted: the true total differs from the stated one by more than a fifth of the stated one, and by at least 10 000 euros. Then «El procedimiento especial se calificará como culpable, en todo caso». -/
def seriouslyInaccurate (stated real : NatCents) : Bool :=
  let gap := (stated - real) + (real - stated)
  decide (stated < 5 * gap) && decide (euros 10000 ≤ gap)

/-- The words of art. 688 taken by the letter: the true total is above or below twenty per cent of the stated one. -/
def inaccurateByTheLetter (stated real : NatCents) : Bool := decide (5 * real ≠ stated) && decide (euros 10000 ≤ real)

/-- FINDING: by its letter art. 688 calls a correct form seriously inaccurate, since the true amount is then a hundred per cent of the stated one and so above twenty per cent of it; the deviation of twenty per cent that is surely meant is not what the text says. This rests on taking the ten thousand euros as the amount itself. -/
theorem correct_form_inaccurate_by_letter : inaccurateByTheLetter (euros 100000) (euros 100000) = true ∧ seriouslyInaccurate (euros 100000) (euros 100000) = false := by decide

theorem correct_form_is_accurate (x : NatCents) : seriouslyInaccurate x x = false := by
  simp [seriouslyInaccurate, NatCents]

/-! ## Effects -/

/-- What the debtor can do alone. [RDLEG:2020:1 art. 694] «el deudor mantendrá las facultades de administración y disposición sobre su patrimonio, aunque solo podrá realizar aquellos actos de disposición que tengan por objeto la continuación de la actividad empresarial o profesional, siempre que se ajusten a las condiciones normales de mercado.» -/
def debtorMayDispose (forTheBusiness marketTerms limitedByJudge : Bool) : Bool := forTheBusiness && marketTerms && !limitedByJudge

inductive Creditor where
  | ordinary
  | secured
  /-- With a public claim that is privileged, or a contribution of the kinds that no plan touches. -/
  | privilegedPublic
  /-- With another claim that the plan does not touch. -/
  | untouched
  deriving DecidableEq, Repr

/-- Whether enforcement stops when the proceedings open; `requested`: the debtor asked for it on assets the business needs, and no more than three months have gone. `transferPossible`: there is a
    reasonable possibility to pass the business or a unit on as a going concern.
    [RDLEG:2020:1 art. 694] «La apertura del procedimiento especial supondrá la paralización de las ejecuciones judiciales o extrajudiciales sobre los bienes y derechos del deudor, con independencia de si la ejecución se había ya iniciado» «La suspensión de las ejecuciones no afectará a los créditos con garantía real, sin perjuicio de que el deudor lo solicite de acuerdo
    con los supuestos que así lo permitan en este libro tercero. Tampoco se suspenderán las ejecuciones de los créditos que no se vean afectados por el plan de continuación.»
    [RDLEG:2020:1 art. 701] «el deudor podrá solicitar la suspensión de las ejecuciones judiciales o extrajudiciales sobre los bienes y derechos necesarios para la actividad empresarial o profesional que deriven del incumplimiento de un crédito con garantía real o de un crédito público» «por un máximo de tres meses desde el decreto en que se tenga por efectuada la solicitud.»
    [RDLEG:2020:1 art. 712] In a liquidation only against secured creditors, «en tanto exista una posibilidad objetiva razonable de que la empresa o las unidades productivas puedan transmitirse en funcionamiento», and after a failed plan the three months go on and «podrá prolongarse por un mes
    adicional» -/
def enforcementStops (k : Kind) (c : Creditor) (requested transferPossible : Bool) : Bool :=
  match c with
  | .ordinary => true
  | .secured => requested && (k == .continuation || transferPossible)
  | .privilegedPublic => requested && k == .continuation
  | .untouched => false

/-- Tax claims with privilege can be stopped for a plan, but not in a liquidation. -/
theorem public_enforcement_goes_on_in_liquidation (t : Bool) :
    enforcementStops .liquidation .privilegedPublic true t = false ∧ enforcementStops .continuation .privilegedPublic true t = true := by
  cases t <;> decide

/-- Whether a clause that ends the contract because of the proceedings works for the other party. `transferPossible`: the business can still be passed on as a going concern.
    [RDLEG:2020:1 art. 694-bis] «se tendrán por no puestas las cláusulas contractuales que prevean la suspensión, modificación, resolución o terminación anticipada del contrato por el mero motivo de: 1.º La presentación de la solicitud de apertura o su admisión a trámite.» «ni serán válidas las cláusulas que permitan la resolución anticipada en caso de liquidación, en tanto exista
    la posibilidad de transmisión de la empresa en funcionamiento y no se haya producido un incumplimiento del contrato, posterior o anterior al inicio del procedimiento especial de liquidación.» Reading adopted: where the last rule does not reach, a clause for the case of liquidation is valid. -/
def terminationClauseWorks (k : Kind) (breach transferPossible : Bool) : Bool :=
  k != .continuation && (breach || !transferPossible)

/-- Conversion of a continuation into a liquidation at the request of creditors. [RDLEG:2020:1 art. 693] «Los acreedores cuyos créditos representen más de la mitad del pasivo podrán, en cualquier momento, solicitar la conversión del procedimiento de continuación en uno de liquidación sin necesidad de justificación adicional, siempre que el deudor se encuentre en insolvencia actual.»
    «Los acreedores cuyos créditos representen un veinticinco por ciento del pasivo podrán, en cualquier momento, solicitar la conversión de un procedimiento de continuación en uno de liquidación cuando, objetivamente, no exista la posibilidad de continuación de la actividad en el corto y medio plazo.» -/
def mayConvert (asking all : NatCents) (s : State) (canGoOn : Bool) : Bool :=
  s == .current && (decide (all < 2 * asking) || (decide (all ≤ 4 * asking) && !canGoOn))

/-! ## The plan -/

/-- Last day for a plan that did not come with the application. [RDLEG:2020:1 art. 697] «en los diez días hábiles siguientes a la declaración de apertura del procedimiento especial.» Without a plan the proceedings turn into a liquidation, unless the debtor is not in current insolvency. -/
def planBy (p : Place) (opened : Date) : Date := courtDaysExpiry p false opened 10

structure ClassVote where
  total : NatCents
  inFavour : NatCents
  /-- Claims of those who did not vote. -/
  silent : NatCents
  secured : Bool
  /-- With special or general privilege. -/
  privileged : Bool
  inTheMoney : Bool

/-- [RDLEG:2020:1 art. 698] «En caso de que un acreedor no vote, se entenderá que ha votado a favor del plan de continuación.» «El plan se considerará aprobado por una clase de créditos afectados si hubiera votado a favor la mayoría del pasivo correspondiente a esa clase. En el caso de que la clase estuviera formada por créditos con garantía real, el plan de continuación se considerará
    aprobado si hubiera votado a favor dos tercios del importe del pasivo correspondiente a esta clase.» The tax agency also counts as in favour of a reduction of its ordinary claims by up to fifteen per cent, unless it says otherwise. -/
def ClassVote.approves (c : ClassVote) : Bool :=
  if c.secured then decide (2 * c.total ≤ 3 * (c.inFavour + c.silent)) else decide (c.total < 2 * (c.inFavour + c.silent))

/-- [RDLEG:2020:1 art. 698] «El plan se considerará aprobado cuando haya sido aprobado por todas las clases de créditos o al menos por: 1.º Una mayoría simple de las clases, siempre que al menos una de ellas sea una clase de créditos con privilegio especial o general; o, en su defecto, por 2.º Una clase que, de acuerdo con la clasificación de créditos del concurso de acreedores, pueda
    razonablemente presumirse que hubiese recibido algún pago tras una valoración del deudor como empresa en funcionamiento.» «el deudor y, en su caso, los socios de la sociedad deudora que sean legalmente responsables de las deudas sociales, deberán dar su consentimiento al plan propuesto por los acreedores.» Measures that touch rights of other members need them too. -/
def planApproved (cs : List ClassVote) (debtorAndMembersConsent : Bool) : Bool :=
  let yes := cs.filter (·.approves)
  debtorAndMembersConsent && !cs.isEmpty &&
    (decide (yes.length = cs.length) || (decide (cs.length < 2 * yes.length) && yes.any (·.privileged)) || yes.any (·.inTheMoney))

/-- A class in which nobody votes accepts the plan. -/
theorem silence_accepts (t : NatCents) (s p m : Bool) (h : 0 < t) : (ClassVote.mk t 0 t s p m).approves = true := by
  cases s <;> simp only [ClassVote.approves, NatCents, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at * <;> omega

/-- The same vote does not suffice in book two, where the silent count against the plan. -/
theorem silence_rejects_in_book_two : (Restructuring.ClassVote.mk 100 0 false false false).approves = False := by
  simp [Restructuring.ClassVote.approves]

/-- Whether a court must homologate expressly; otherwise the plan counts as homologated when nobody asks within ten working days. [RDLEG:2020:1 art. 698-bis] «el plan se considerará tácitamente homologado.» «La homologación tácita no será posible cuando la aprobación del plan se haya conseguido con una mayoría del pasivo cuyo voto se ha considerado positivo por ausencia de voto» «Esta homologación expresa
    será obligatoria cuando se incluyan créditos de los acreedores públicos en el plan.» -/
def expressHomologationNeeded (wonBySilence publicClaimsInPlan askedFor : Bool) : Bool := wonBySilence || publicClaimsInPlan || askedFor

/-- What the judge examines when he is asked. -/
structure Homologation where
  viability : Finding
  /-- Procedure and majorities. -/
  approvedInForm : Bool
  equalWithinClasses : Bool
  /-- As in `Restructuring.passesBestInterest`. -/
  bestInterest : Bool
  /-- A class voted against; whether the plan is then fair and equitable to it. -/
  dissentingClass : Option Finding
  /-- New financing in the plan; whether it is needed and does no unjustified harm. -/
  newFinancing : Option Finding
  /-- Rules on public creditors kept, and taxes and contributions that arose after the application paid. -/
  publicDebtsInOrder : Bool

/-- Whether the plan is homologated; `none`: the judge has still to assess an open condition.
    [RDLEG:2020:1 art. 698-bis] «El juez procederá a homologar el plan siempre que se cumplan cumulativamente los siguientes requisitos» «Que los créditos dentro de la misma clase sean tratados de forma paritaria.» «Que el plan supere la prueba del interés superior de los acreedores, de acuerdo con las reglas del
    libro segundo.» «en el caso de que el plan no haya sido aprobado por una clase de acreedores, el plan sea justo y equitativo. Como regla general se entenderá que el plan es justo y equitativo cuando la clase de acreedores que haya votado en contra reciba un trato más favorable que cualquier clase de rango
    inferior, el plan sea imprescindible para asegurar la viabilidad de la empresa y los créditos de los acreedores afectados no se vean perjudicados injustificadamente.» «el deudor se encuentre al corriente en el pago de las deudas tributarias y de seguridad social devengadas que hayan surgido con posterioridad a la
    solicitud de apertura» -/
def Homologation.granted (h : Homologation) : Option Bool :=
  let open_ := [h.viability, h.dissentingClass.getD .established, h.newFinancing.getD .established]
  if !(h.approvedInForm && h.equalWithinClasses && h.bestInterest && h.publicDebtsInOrder) || open_.contains .denied then some false
  else if open_.contains .unassessed then none else some true

/-- New unpaid contributions bar the homologation, whatever the creditors voted. -/
theorem new_public_debt_bars (h : Homologation) (k : h.publicDebtsInOrder = false) : h.granted = some false := by
  simp [Homologation.granted, k]

/-- What the plan can do to a public claim. [RDLEG:2020:1 art. 698] «ni en el supuesto de los créditos públicos, la parte que deba calificarse como privilegiada.» «Tampoco podrá suponer quitas ni esperas respecto de los porcentajes de las cuotas de la seguridad social cuyo abono corresponda a la empresa por contingencias comunes y por contingencias profesionales» Unlike in book two
    (`Restructuring.publicClaimAllows`) a reduction of the rest is possible. -/
def publicClaimAllows (privileged protectedContribution : Bool) (c : Restructuring.Change) : Bool :=
  !privileged && !protectedContribution && (c == .laterDate || c == .reduction)

theorem public_reduction_only_here :
    publicClaimAllows false false .reduction = true ∧ Restructuring.publicClaimAllows .reduction = false := by decide

/-- [RDLEG:2020:1 art. 698-quater] «dentro de los quince días siguientes a la publicación del auto en el Registro público concursal, por los titulares de créditos afectados que hayan votado en contra del plan y por los acreedores públicos.» -/
def mayChallenge (p : Place) (votedAgainst publicCreditor : Bool) (published today : Date) : Bool :=
  (votedAgainst || publicCreditor) && decide (today ≤ courtDaysExpiry p false published 15)

/-- [RDLEG:2020:1 art. 699-ter] «Cualquier acreedor que estime incumplido el plan de continuación en relación con su crédito podrá solicitar la declaración de incumplimiento durante el plazo de dos meses desde que se produjo.» -/
def breachClaimedBy (breach : Date) : Date := civilExpiry breach (.months 2)

/-- [RDLEG:2020:1 art. 699] «cuando, pasados treinta días naturales del plazo del último pago previsto, ningún acreedor hubiera solicitado la declaración de incumplimiento.» -/
def fulfilledAfter (lastPayment : Date) : Date := lastPayment.addDays 30

/-- FINDING: a creditor has two months to have the breach of the last instalment declared, but the plan counts as fulfilled after thirty days without such a request. The second month of his term cannot help him for the last payment if the judge closes the proceedings in time. -/
theorem fulfilled_before_breach_time_ends : fulfilledAfter ⟨2026, 6, 1⟩ < breachClaimedBy ⟨2026, 6, 2⟩ := by decide

/-- Whether a failed plan leads to liquidation. [RDLEG:2020:1 art. 699-bis] «La falta de aprobación, el rechazo de la homologación por el juez, la estimación de la impugnación de la homologación o el incumplimiento del plan de continuación determinarán la apertura del procedimiento especial de liquidación, siempre que el deudor se encuentre en insolvencia actual.»
    [RDLEG:2020:1 art. 699-quater] «También determinará la apertura del procedimiento especial de liquidación, en todo caso, que el deudor no se encuentre al corriente en el cumplimiento de las obligaciones tributarias o frente a la Seguridad Social impuestas por las disposiciones vigentes, siempre que su devengo sea posterior al auto de apertura del procedimiento especial.» -/
def goesToLiquidation (planFailed : Bool) (s : State) (newPublicDebtUnpaid : Bool) : Bool := (planFailed && s == .current) || newPublicDebtUnpaid

/-! ## Shares of the creditors -/

inductive Request where
  /-- Limits to the powers of the debtor; an expert who supervises him; an administrator in the liquidation; an expert for avoidance actions. -/
  | limitPowers | supervisingExpert | administrator
  /-- An administrator when the business stands still. -/
  | administratorIdle
  /-- An expert who replaces the debtor. -/
  | replacingExpert
  /-- Opening of the short classification. -/
  | classification
  deriving DecidableEq, Repr

/-- Per cent of the liabilities that must ask. [RDLEG:2020:1 art. 703] «El acreedor o acreedores cuyos créditos representen al menos el veinte por ciento del pasivo total podrán solicitar al juzgado la limitación de las facultades de administración y disposición del deudor que se encuentre en situación de insolvencia actual.»
    [RDLEG:2020:1 art. 704] «acreedores cuyos créditos representen al menos el cuarenta por ciento del pasivo total podrán solicitar el nombramiento de un experto en la reestructuración con funciones de sustitución»
    [RDLEG:2020:1 art. 713] «El porcentaje anterior quedará reducido al diez por ciento en caso de paralización de la actividad empresarial o profesional del deudor.»
    [RDLEG:2020:1 art. 716] «Dentro de los sesenta días naturales siguientes a la apertura de la liquidación, la administración concursal, en caso de que haya sido nombrada, acreedores que representen al menos el diez por ciento del pasivo y los socios personalmente responsables de las deudas podrán solicitar la apertura de la calificación abreviada» With seriously inaccurate or false papers any
    creditor can. The judge can also appoint an administrator of his own motion or for one creditor, for the reasons of art. 713. -/
def Request.percent : Request → Nat
  | .limitPowers | .supervisingExpert | .administrator => 20
  | .administratorIdle | .classification => 10
  | .replacingExpert => 40

/-- Whether creditors with these claims can ask. Limits to the powers and a replacing expert need the current insolvency of the debtor. -/
def Request.open_ (r : Request) (s : State) (asking all : NatCents) : Bool :=
  decide (r.percent * all ≤ 100 * asking) && ((r != .limitPowers && r != .replacingExpert) || s == .current)

/-- What the debtor can ask for himself, without any share of the claims: [RDLEG:2020:1 art. 704] «el deudor o acreedores cuyos créditos representen al menos el veinte por ciento del pasivo total podrán solicitar el nombramiento de un experto en la reestructuración con funciones de intervención»
    [RDLEG:2020:1 art. 713] «el deudor o los acreedores cuyos créditos representen al menos el veinte por ciento del pasivo total podrán solicitar el nombramiento de un administrador concursal» -/
def Request.openToDebtor (r : Request) : Bool := r == .supervisingExpert || r == .administrator || r == .administratorIdle

/-- Whether the expert is refused. [RDLEG:2020:1 art. 704] «será rechazada si se oponen acreedores que representen la mayoría del pasivo, salvo que el nombramiento sea necesario a efectos de realizar las valoraciones previstas o entablar acciones rescisorias o de responsabilidad» -/
def expertRefused (opposing all : NatCents) (neededForValuationOrActions : Bool) : Bool := decide (all < 2 * opposing) && !neededForValuationOrActions

/-- Last day to ask for the short classification. -/
def classificationBy (liquidationOpened : Date) : Date := liquidationOpened.addDays 60

/-- Longest liquidation, from its start: [RDLEG:2020:1 art. 708] «La ejecución de las operaciones de liquidación previstas en el plan no podrá durar más de tres meses, prorrogables a petición del deudor o de la administración concursal por un mes adicional.»
    [RDLEG:2020:1 art. 711] Claims against third persons also «un plazo máximo de tres meses desde la apertura de la liquidación». -/
def liquidationEnds (started : Date) (extended : Bool) : Date := civilExpiry started (.months (if extended then 4 else 3))

/-- [RDLEG:2020:1 art. 705] The creditor who asked for the liquidation has «el privilegio concedido en el libro primero al acreedor instante del concurso de acreedores.» -/
def applicantHasPrivilege (askedForLiquidation : Bool) : Bool := askedForLiquidation

end SpanishLaw.Business.SmallBusinessInsolvency
