import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.CreditorsRanking

/-!
# Avoidance of acts to the detriment of creditors

The claw-back of the Insolvency Act (*acciones rescisorias concursales*) and the action of the Civil Code against fraud on creditors (*acción pauliana*), which
stands beside it. Financial collateral and netting agreements have their own rule: `Business/FinancialGuarantees`.

COVERS RDLEG:2020:1 226-238, 405, 667-668
COVERS CC 643, 1111, 1290-1295, 1297-1299
LEFT OUT CC 1290: principle only
LEFT OUT CC 1291: contracts of guardians and representatives of absent persons, and on things in litigation
LEFT OUT CC 1293: only the numbers 1 and 2 of art. 1291 know rescission for loss
LEFT OUT CC 1299: start of the time for minors, persons with support measures and absent persons
LEFT OUT RDLEG:2020:1 234: course of the incidental proceedings (*incidente concursal*)
-/

namespace SpanishLaw.Business.Avoidance

open SpanishLaw.Core
open SpanishLaw.Business.CreditorsRanking (Class)

/-! ## The period -/

/-- A notice of negotiations before the insolvency. -/
structure Notice where
  given : Date
  /-- Last day of its effects, extension included. -/
  effectsEnd : Date
  /-- A restructuring plan was approved and homologated. -/
  planHomologated : Bool

/-- Whether an act of day `acted` falls into the suspect period.
    [RDLEG:2020:1 art. 226] «Son rescindibles los actos perjudiciales para la masa activa realizados por el deudor dentro de los dos años anteriores a la fecha de la solicitud de
    declaración de concurso, así como los realizados desde esa fecha a la de la declaración, aunque no hubiere existido intención fraudulenta.» «dentro de los dos años anteriores a la
    fecha de la comunicación de la existencia de negociaciones con los acreedores o la intención de iniciarlas, para alcanzar un plan de reestructuración, así como los realizados
    desde esa fecha a la de la declaración de concurso» «Que no se hubiera aprobado un plan de reestructuración o que, aun aprobado, no hubiera sido homologado por el juez.» «Que el
    concurso se declare dentro del año siguiente a la finalización de los efectos de esa comunicación o de la prórroga que hubiera sido concedida.» -/
def inPeriod (acted applied declared : Date) (notice : Option Notice) : Bool :=
  decide (acted ≤ declared) &&
    (decide (applied ≤ (Span.years 2).lastDay acted) ||
      match notice with
      | none => false
      | some n => !n.planHomologated && decide (n.given ≤ (Span.years 2).lastDay acted) &&
          decide (declared ≤ (Span.years 1).lastDay n.effectsEnd))

/-- A notice only ever lengthens the period. -/
theorem notice_never_shortens (a b d : Date) (n : Option Notice) (h : inPeriod a b d none = true) : inPeriod a b d n = true := by
  simp only [inPeriod, Bool.or_false, Bool.and_eq_true] at *
  exact ⟨h.1, by simp [h.2]⟩

/-- An act of March 2023, an application of June 2025: out of reach, unless a notice of February 2025 failed. -/
theorem notice_reaches_back :
    inPeriod ⟨2023, 3, 1⟩ ⟨2025, 6, 2⟩ ⟨2025, 6, 20⟩ none = false ∧
    inPeriod ⟨2023, 3, 1⟩ ⟨2025, 6, 2⟩ ⟨2025, 6, 20⟩ (some ⟨⟨2025, 2, 10⟩, ⟨2025, 5, 10⟩, false⟩) = true := by decide

/-! ## Detriment -/

inductive Act where
  /-- Disposal without consideration. -/
  | gift
  /-- *Liberalidad de uso*: a present that custom makes. -/
  | customaryGift
  /-- Payment or other discharge of a debt due only after the declaration. -/
  | earlyPayment (secured : Bool)
  /-- Payment of a debt that was due. -/
  | duePayment
  /-- Disposal for consideration in favour of a person specially related to the debtor (`CreditorsRanking.relatedToCompany`, `relatedToPerson`). -/
  | dealWithRelated
  | dealWithStranger
  /-- Security *in rem* for a debt that existed already, or for the new one that replaces it. -/
  | securityForOldDebt
  /-- Security given together with new credit. -/
  | securityForNewDebt
  deriving DecidableEq, Repr

inductive Detriment where
  /-- No proof to the contrary. -/
  | conclusive
  /-- The other party must prove that there was none. -/
  | presumed
  /-- Who sues must prove it. -/
  | toProve
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 227] «El perjuicio patrimonial se presume, sin admitir prueba en contrario, cuando se trate de actos de disposición a título gratuito, salvo las liberalidades de
    uso, y de pagos u otros actos de extinción de obligaciones cuyo vencimiento fuere posterior a la declaración del concurso, excepto si contasen con garantía real.»
    [RDLEG:2020:1 art. 228] «Salvo prueba en contrario, el perjuicio patrimonial se presume cuando se trate de los siguientes actos: 1.º Los actos de disposición a título oneroso
    realizados a favor de alguna de las personas especialmente relacionadas con el concursado. 2.º Los actos de constitución de garantías reales a favor de obligaciones preexistentes o
    de las nuevas contraídas en sustitución de aquellas. 3.º Los pagos u otros actos de extinción de obligaciones cuyo vencimiento fuere posterior a la declaración del concurso si
    contasen con garantía real.»
    [RDLEG:2020:1 art. 229] «el perjuicio patrimonial para la masa activa deberá ser probado por quien ejercite la acción rescisoria.» -/
def Act.detriment : Act → Detriment
  | .gift | .earlyPayment false => .conclusive
  | .earlyPayment true | .dealWithRelated | .securityForOldDebt => .presumed
  | .customaryGift | .duePayment | .dealWithStranger | .securityForNewDebt => .toProve

/-- Whether detriment stands, given what was proven for and against it. -/
def Detriment.stands (d : Detriment) (proven disproven : Bool) : Bool :=
  match d with
  | .conclusive => true
  | .presumed => !disproven
  | .toProve => proven

/-! ## Acts out of reach -/

inductive Shield where
  | nothing
  /-- Ordinary acts of the business or profession in normal conditions. -/
  | ordinaryBusiness
  /-- Security for public claims, and acknowledgment or payment of them to regularise or lessen criminal liability. -/
  | publicClaims
  /-- Security for the wage guarantee fund. -/
  | wageGuaranteeFund
  /-- Under the special acts on payment, clearing and settlement systems and derivatives. -/
  | settlementSystems
  /-- Resolution measures of banks and investment firms. -/
  | bankResolution
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 230] «En ningún caso podrán ser objeto de rescisión: 1.º Los actos ordinarios de la actividad profesional o empresarial del deudor que hubieran sido realizados en
    condiciones normales. 2.º Los actos de constitución de garantías de cualquier clase a favor de créditos públicos, así como los actos de reconocimiento y pago de estos créditos tendentes
    a lograr la regularización o atenuación de la responsabilidad del concursado prevista en la legislación penal. 3.º Los actos de constitución de garantías a favor del Fondo de Garantía
    Salarial. 4.º Los actos comprendidos en el ámbito de leyes especiales reguladoras de los sistemas de pagos y compensación y liquidación de valores e instrumentos derivados.» -/
def Shield.excludes (s : Shield) : Bool := s != .nothing

/-- What a homologated restructuring plan does for an act in a later insolvency. -/
structure PlanCover where
  /-- Claims bound by the plan, without those of related persons if one of them financed. -/
  affected : NatCents
  totalDebts : NatCents
  /-- Financing by a person specially related to the debtor. -/
  relatedLender : Bool
  /-- Act needed at once for the negotiation and named in the plan, act needed for its execution, interim or new financing. -/
  coveredAct : Bool

inductive PlanEffect where
  /-- Only fraud on the creditors, which must be proven, opens the way. -/
  | onlyFraud
  /-- Avoidable, but no rebuttable presumption helps who sues. -/
  | noPresumption
  | ordinaryRules
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 667] «si los créditos afectados por un plan de reestructuración anterior que hubiera sido homologado representasen al menos el cincuenta y uno por ciento del pasivo
    total, no serán rescindibles, salvo prueba de que se realizaron en fraude de acreedores» «representasen una proporción inferior a la prevista en el apartado 1, la financiación interina,
    la nueva financiación y los actos, operaciones o negocios mencionados en ese apartado serán rescindibles conforme a lo establecido en el libro primero de esta ley, sin que sean de
    aplicación las presunciones relativas de perjuicio para la masa activa.»
    [RDLEG:2020:1 art. 668] «solo gozarán de la protección prevista en el apartado 1 del artículo anterior si los créditos afectados, excluidos los créditos de que fueran titulares esas
    personas, representen más del sesenta por ciento del pasivo total.» «Si no concurriese esa mayoría, la financiación interina o la nueva financiación otorgadas por personas especialmente
    relacionadas con el deudor quedarán sometidas a las normas sobre acciones concursales de rescisión contenidas en el libro primero de esta ley.» -/
def PlanCover.effect (p : PlanCover) : PlanEffect :=
  if !p.coveredAct then .ordinaryRules
  else if p.relatedLender then (if 60 * p.totalDebts < 100 * p.affected then .onlyFraud else .ordinaryRules)
  else if 51 * p.totalDebts ≤ 100 * p.affected then .onlyFraud else .noPresumption

/-- The case as a whole. -/
structure Case where
  acted : Date
  applied : Date
  declared : Date
  notice : Option Notice
  act : Act
  shield : Shield
  plan : Option PlanCover
  detrimentProven : Bool
  detrimentDisproven : Bool
  fraudProven : Bool

/-- Whether the act is rescinded. Intent of the debtor is not needed. -/
def Case.rescinded (c : Case) : Bool :=
  inPeriod c.acted c.applied c.declared c.notice && !c.shield.excludes &&
    match (c.plan.map PlanCover.effect).getD .ordinaryRules with
    | .onlyFraud => c.fraudProven && c.act.detriment.stands c.detrimentProven c.detrimentDisproven
    | .noPresumption => (if c.act.detriment = .presumed then Detriment.toProve else c.act.detriment).stands c.detrimentProven c.detrimentDisproven
    | .ordinaryRules => c.act.detriment.stands c.detrimentProven c.detrimentDisproven

/-- Ordinary business in normal conditions is safe whatever it cost the estate. -/
theorem ordinary_business_is_safe (c : Case) (h : c.shield = .ordinaryBusiness) : c.rescinded = false := by
  simp [Case.rescinded, h, Shield.excludes]

theorem gifts_always_fall (c : Case) (h : c.act = .gift) (p : inPeriod c.acted c.applied c.declared c.notice = true)
    (s : c.shield = .nothing) (n : c.plan = none) : c.rescinded = true := by
  simp [Case.rescinded, h, p, s, n, Shield.excludes, Act.detriment, Detriment.stands]

/-- A payment ahead of time, sorted by what `Act.detriment` asks: was the debt due only after the declaration? -/
def earlyOrDue (due declared : Date) (secured : Bool) : Act := if declared < due then .earlyPayment secured else .duePayment

/-- FINDING: a payment made before it was due is judged by the day on which the insolvency happens to be declared. A debt due in July and paid in March is detrimental beyond any proof if the
    insolvency is declared in June, and must be shown to be detrimental if it is declared in August, although debtor, creditor and payment are the same. -/
theorem same_payment_two_burdens :
    (earlyOrDue ⟨2026, 7, 1⟩ ⟨2026, 6, 15⟩ false).detriment = .conclusive ∧
    (earlyOrDue ⟨2026, 7, 1⟩ ⟨2026, 8, 15⟩ false).detriment = .toProve := by decide

/-! ## Who sues -/

/-- Whether a creditor may sue himself. [RDLEG:2020:1 art. 231] «corresponderá a la administración concursal.»
    [RDLEG:2020:1 art. 232] «Los acreedores que hayan instado por escrito de la administración concursal el ejercicio de alguna acción rescisoria, identificando el acto concreto que se trate de
    rescindir y el fundamento de la rescisión, estarán legitimados para ejercitarla si la administración concursal no lo hiciere dentro de los dos meses siguientes al requerimiento.» He sues at
    his own cost and is paid back «hasta el límite de lo obtenido como consecuencia de rescisión.» -/
def creditorMaySue (writtenRequest : Option Date) (namedActAndGround administratorSued : Bool) (today : Date) : Bool :=
  match writtenRequest with
  | none => false
  | some r => namedActAndGround && !administratorSued && decide (civilExpiry r (.months 2) < today)

def costsRefunded (costs obtained : NatCents) : NatCents := min costs obtained

/-- The administrator keeps his action after the two months and beside a creditor's. [RDLEG:2020:1 art. 232] «El transcurso de este plazo no impedirá a la administración concursal el ejercicio de la acción de rescisión de ese acto, haya sido o no ejercitada la acción por los acreedores. Si ya hubiera sido ejercitada por los acreedores, el juez del concurso procederá de oficio a la acumulación de los procedimientos.» -/
inductive Plaintiff where
  | administrator
  | creditor (writtenRequest : Option Date) (namedActAndGround administratorSued : Bool)
  /-- The debtor, or the other party to the act. -/
  | partyToTheAct
  deriving DecidableEq, Repr

def Plaintiff.maySue (p : Plaintiff) (today : Date) : Bool :=
  match p with
  | .administrator => true
  | .creditor w n a => creditorMaySue w n a today
  | .partyToTheAct => false

/-- What a creditor wins goes to the estate: he sues [RDLEG:2020:1 art. 232] «a su costa en interés del concurso», and his costs come back only once the judgment is final and if it upholds the claim at least in part. -/
def creditorRefund (upheldAtLeastInPart judgmentFinal : Bool) (costs obtained : NatCents) : NatCents := if upheldAtLeastInPart && judgmentFinal then costsRefunded costs obtained else 0

/-- He never gets more back than the estate gained. -/
theorem refund_within_gain (u f : Bool) (c o : NatCents) : creditorRefund u f c o ≤ o := by
  unfold creditorRefund costsRefunded
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-! ## Who is sued, and goods passed on -/

inductive Defendant where
  | debtor
  /-- All who were parties to the act. -/
  | partiesToTheAct
  /-- Who has the thing now. -/
  | laterAcquirer
  deriving DecidableEq, Repr

/-- Against whom the claim must go. `attacksAcquirer`: the plaintiff wants to overturn the presumed good faith of the later acquirer, or his protection by the rules on movables or by the register.
    [RDLEG:2020:1 art. 233] «Las demandas de rescisión deberán dirigirse contra el concursado y contra quienes hayan sido parte en el acto impugnado. 2. Si el bien o el derecho que se pretenda reintegrar hubiera sido transmitido a un tercero, la demanda también deberá dirigirse contra este cuando el actor pretenda desvirtuar la presunción de buena fe del adquirente o atacar la irreivindicabilidad de que goce o la protección derivada de la publicidad registral.» -/
def defendants (passedOn attacksAcquirer : Bool) : List Defendant :=
  if passedOn && attacksAcquirer then [.debtor, .partiesToTheAct, .laterAcquirer] else [.debtor, .partiesToTheAct]

/-- The debtor and the parties to the act are always among the defendants. -/
theorem debtor_always_sued (p a : Bool) : Defendant.debtor ∈ defendants p a ∧ Defendant.partiesToTheAct ∈ defendants p a := by cases p <;> cases a <;> decide

/-- What a later acquirer has on his side. -/
structure LaterAcquirer where
  sued : Bool
  /-- As the judgment finds; good faith is presumed. -/
  goodFaith : Bool
  /-- *Irreivindicabilidad*: the thing cannot be claimed from him. -/
  cannotBeReclaimed : Bool
  protectedByRegister : Bool
  deriving DecidableEq, Repr

inductive Restitution where
  | theThing
  /-- From the party to the act: the value when the goods left, with legal interest; see `valueOwed`. -/
  | valueFromTheParty
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 235] «Si los bienes y derechos salidos del patrimonio del deudor no pudieran reintegrarse a la masa activa por pertenecer a tercero no demandado o que, conforme a la sentencia, hubiera procedido de buena fe o gozase de irreivindicabilidad o de protección registral, se condenará a quien hubiera sido parte en el acto rescindido a entregar el valor que tuvieran cuando salieron del patrimonio del deudor concursado, más el interés legal.» `none`: still with the other party. -/
def restitution : Option LaterAcquirer → Restitution
  | none => .theThing
  | some a => if a.sued && !a.goodFaith && !a.cannotBeReclaimed && !a.protectedByRegister then .theThing else .valueFromTheParty

/-- An acquirer who was left out of the claim keeps the thing, even in bad faith; the party to the act then pays its value. -/
theorem unsued_acquirer_keeps (a : LaterAcquirer) (h : a.sued = false) : restitution (some a) = .valueFromTheParty := by simp [restitution, h]

/-- Appeal. [RDLEG:2020:1 art. 237] «Quienes hubieran sido parte en el incidente de rescisión podrán interponer contra la sentencia recurso de apelación. La tramitación y la resolución del recurso tendrán carácter preferente.» The claim itself goes [RDLEG:2020:1 art. 234] «por el cauce del incidente concursal», and other actions against acts of the debtor follow the same rules: [RDLEG:2020:1 art. 238] «se ejercitarán ante el juez del concurso siendo de aplicación las mismas normas de legitimación, procedimiento y apelación establecidas para las acciones rescisorias concursales» So a creditor who has the action of the Civil Code, too, must first ask the administrator. -/
def creditorNeedsRequest (insolvencyDeclared : Bool) : Bool := insolvencyDeclared

/-! ## Effects -/

/-- What the other party has for what he gave. [RDLEG:2020:1 art. 235] «Si el acto objeto de impugnación fuera un contrato con obligaciones recíprocas, la sentencia condenará a la restitución de las
    prestaciones objeto de aquel que ya se hubieran realizado, con sus frutos e intereses.» «Si se tratase de un acto unilateral, la sentencia, si procediera, condenará a la restitución a la masa activa de
    la prestación objeto de aquel y ordenará la inclusión en la lista de acreedores del crédito que corresponda.»
    [RDLEG:2020:1 art. 236] «tendrá la consideración de crédito contra la masa, que habrá de satisfacerse simultáneamente a la reintegración de los bienes y derechos objeto del acto rescindido.» «El crédito
    que, en su caso, resulte a favor del demandado como consecuencia de la rescisión de un acto unilateral tendrá la consideración de crédito concursal con la clasificación que le corresponda.» «Si la
    sentencia hubiera apreciado mala fe en el demandado, el crédito a la prestación tendrá la consideración de crédito subordinado. Igual clasificación tendrá el crédito a favor del acreedor de mala fe en
    caso de rescisión del acto unilateral.» `own`: the class that the claim behind a unilateral act has by its nature. -/
def counterclaim (bilateral badFaith : Bool) (own : Class) : Class :=
  if badFaith then .subordinated 6 else if bilateral then .estate else own

/-- Bad faith costs the other party of a contract his whole rank: from the front of the queue to behind the ordinary creditors. -/
theorem bad_faith_costs_rank (own : Class) : (counterclaim true false own).place < Class.ordinary.place ∧
    Class.ordinary.place < (counterclaim true true own).place := by
  simp [counterclaim, Class.place]

/-- What is owed if the thing cannot come back because a third person holds it safely.
    [RDLEG:2020:1 art. 235] «se condenará a quien hubiera sido parte en el acto rescindido a entregar el valor que tuvieran cuando salieron del patrimonio del deudor concursado, más el interés legal.» «Si la
    sentencia apreciase mala fe en quien contrató con el deudor, se le condenará, además, a indemnizar la totalidad de los daños y perjuicios causados a la masa activa.» -/
def valueOwed (valueWhenItLeft legalInterest damages : NatCents) (badFaith : Bool) : NatCents :=
  valueWhenItLeft + legalInterest + if badFaith then damages else 0

/-- Money that the other party of the act pays, besides giving back the thing if it can come back. The damages for bad faith are not tied to the case in which only the value can be had: [RDLEG:2020:1 art. 235] «Si la sentencia apreciase mala fe en quien contrató con el deudor, se le condenará, además, a indemnizar la totalidad de los daños y perjuicios causados a la masa activa.» -/
def moneyOwed (r : Restitution) (valueWhenItLeft legalInterest damages : NatCents) (badFaith : Bool) : NatCents :=
  match r with
  | .theThing => if badFaith then damages else 0
  | .valueFromTheParty => valueOwed valueWhenItLeft legalInterest damages badFaith

/-- To give the thing back does not settle the damage done in bad faith. -/
theorem return_does_not_settle_damage (v i d : NatCents) : moneyOwed .theThing v i d true = d ∧ moneyOwed .theThing v i d false = 0 := ⟨rfl, rfl⟩

/-- FINDING: the party who sold on pays the value that the goods had when they left the debtor, not what he got for them. Machines worth 80 000 euros then and sold on for 110 000 cost him 80 000 and interest, and in good faith he keeps the difference; sold on for 30 000 they cost him 80 000 as well. -/
theorem resale_price_does_not_count (value interest resold : NatCents) (h : value + interest < resold) :
    valueOwed value interest 0 false < resold := by simpa [valueOwed] using h

/-- Acts while a composition was being performed. [RDLEG:2020:1 art. 405] «No obstante lo establecido en el artículo anterior, desde que alcance firmeza la declaración de incumplimiento serán anulables los actos realizados durante el periodo de cumplimiento del convenio que supongan contravención del propio convenio o
    alteración de la igualdad de trato de los acreedores que se encuentren en igualdad de circunstancias.» The two years are then counted back from «la solicitud de declaración de incumplimiento del
    convenio o, en caso de imposibilidad de cumplimiento, de la solicitud de apertura de la fase de liquidación de la masa activa». -/
def annullableUnderComposition (breachFinal againstComposition unequalTreatment : Bool) : Bool :=
  breachFinal && (againstComposition || unequalTreatment)

/-! ## Fraud on creditors under the Civil Code -/

/-- An act challenged under the Civil Code. -/
structure CivilCase where
  gratuitous : Bool
  /-- A judgment against the debtor in any instance, or an order of attachment, came before the disposal. -/
  afterJudgmentOrAttachment : Bool
  /-- A donor who kept enough to pay his earlier debts. -/
  keptEnough : Bool
  /-- The creditors cannot collect in another way. -/
  noOtherRemedy : Bool
  fraudProven : Bool
  /-- The thing is lawfully with a third person who was not in bad faith. -/
  withGoodFaithThird : Bool

/-- When the Code presumes fraud. [CC art. 1297] «Se presumen celebrados en fraude de acreedores todos aquellos contratos por virtud de los cuales el deudor enajenare bienes a título gratuito. También se presumen
    fraudulentas las enajenaciones a título oneroso, hechas por aquellas personas contra las cuales se hubiese pronunciado antes sentencia condenatoria en cualquier instancia o expedido mandamiento de
    embargo de bienes.»
    [CC art. 643] «Se presumirá siempre hecha la donación en fraude de los acreedores cuando al hacerla no se haya reservado el donante bienes bastantes para pagar las deudas anteriores a ella.» -/
def CivilCase.fraudPresumed (c : CivilCase) : Bool := c.gratuitous || c.afterJudgmentOrAttachment

/-- The presumption of fraud in article 643 of the Code, for gifts alone. -/
def donationPresumedBy643 (c : CivilCase) : Bool := c.gratuitous && !c.keptEnough

/-- FINDING: the Code presumes fraud for every disposal without consideration, and for gifts once more under a condition that the first rule does not need. For a donor who kept enough the two articles disagree:
    art. 1297 presumes the fraud, art. 643 only where he did not keep enough. -/
theorem two_presumptions_disagree :
    ∃ c : CivilCase, c.gratuitous = true ∧ c.fraudPresumed = true ∧ donationPresumedBy643 c = false :=
  ⟨⟨true, false, true, true, false, false⟩, rfl, rfl, rfl⟩

/-- Whether the contract is rescinded for fraud, if the action is still in time. The presumption can be rebutted or not: the articles do not say; `rebutted` is an input.
    [CC art. 1291] «Los celebrados en fraude de acreedores, cuando éstos no puedan de otro modo cobrar lo que se les deba.»
    [CC art. 1111] «Los acreedores, después de haber perseguido los bienes de que esté en posesión el deudor para realizar cuanto se les debe» «pueden también impugnar los actos que el deudor haya realizado en fraude
    de su derecho.» The rights of the debtor they can use themselves, «exceptuando los que sean inherentes a su persona».
    [CC art. 1294] «no podrá ejercitarse sino cuando el perjudicado carezca de todo otro recurso legal para obtener la reparación del perjuicio.»
    [CC art. 1295] «Tampoco tendrá lugar la rescisión cuando las cosas, objeto del contrato, se hallaren legalmente en poder de terceras personas que no hubiesen procedido de mala fe.» -/
def CivilCase.rescinded (c : CivilCase) (rebutted : Bool) : Bool :=
  (c.fraudProven || (c.fraudPresumed && !rebutted)) && c.noOtherRemedy && !c.withGoodFaithThird

/-- The action of the Code is the last resort, that of the Insolvency Act is not. -/
theorem civil_action_is_subsidiary (c : CivilCase) (r : Bool) (h : c.noOtherRemedy = false) : c.rescinded r = false := by
  simp [CivilCase.rescinded, h]

/-- Damages of the buyer in bad faith who cannot give the thing back. [CC art. 1298] «deberá indemnizar a éstos de los daños y perjuicios que la enajenación les hubiese ocasionado, siempre que por cualquier causa le fuera
    imposible devolverlas.» -/
def buyerOwesDamages (badFaith cannotReturn : Bool) : Bool := badFaith && cannotReturn

/-- Payments made in insolvency before they could be demanded. [CC art. 1292] «Son también rescindibles los pagos hechos en estado de insolvencia por cuenta de obligaciones a cuyo cumplimiento no podía ser compelido el deudor al
    tiempo de hacerlos.» -/
def earlyPaymentRescindable (insolventThen couldBeCompelled : Bool) : Bool := insolventThen && !couldBeCompelled

/-- [CC art. 1299] «La acción para pedir la rescisión dura cuatro años.» From which day the article does not say; `from_` is an input. -/
def civilActionUntil (from_ : Date) : Date := civilExpiry from_ (.years 4)

/-- After the declaration both ways are open. [RDLEG:2020:1 art. 238] «Declarado el concurso, también podrán impugnarse mediante el ejercicio de cualesquiera otras acciones que procedan conforme al derecho general los actos del deudor
    anteriores a la fecha de la declaración.» A sale at an undervalue three years before the application escapes the claw-back and not the action of the Code. -/
theorem civil_action_reaches_further :
    inPeriod ⟨2023, 2, 1⟩ ⟨2026, 2, 1⟩ ⟨2026, 3, 1⟩ none = false ∧ (⟨2026, 3, 1⟩ : Date) ≤ civilActionUntil ⟨2023, 2, 1⟩ := by decide

end SpanishLaw.Business.Avoidance
