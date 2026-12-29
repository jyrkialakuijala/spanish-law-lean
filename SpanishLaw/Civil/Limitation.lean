import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.Sources

/-!
# Limitation: until when a claim can be enforced

How many years an action lives, from which day they are counted, what interrupts them and for whom, the shortening of the general term in 2015, the
standstill of 2020, and what the parties can waive. Ownership by long possession is in `AcquisitionByPossession`.

COVERS CC 1930-1939, 1961-1975
COVERS L:2015:42 dt-5
COVERS CCOM 942-944
COVERS L:2000:1 518
COVERS L:2015:15 143
COVERS LO:2025:1 7
COVERS RD:2020:463 da-4
COVERS RD:2020:537 10
LEFT OUT CC 1930, 1931, 1936, 1961: what limitation is, and which persons and things it touches
LEFT OUT CC 1962: the exceptions for things lost, stolen or sold in public, which follow art. 464
LEFT OUT LO:1982:1 9: remedies for intrusions on honour and privacy, interim measures and damages
LEFT OUT CC 1970: old forms of ground rent
LEFT OUT LO:2025:1 7: interim measures, costs, and proceedings with an expert or a court clerk
Special acts and regional civil law have terms of their own; ask through `lastDayUnder`. The caller must know whether a term is one of limitation (*prescripción*) or a
fatal one (*caducidad*): the Code uses both and names them seldom.
-/

namespace SpanishLaw.Civil.Limitation

open SpanishLaw.Core

/-! ## How many years -/

inductive Action where
  /-- Personal action without a term of its own: loan, price between merchants of one trade, damages for breach of contract. -/
  | personal
  | mortgage
  | realOnImmovable | realOnMovable
  /-- Partition among heirs, division of a common thing, boundary between neighbours. -/
  | partitionOrBoundary
  | maintenance | rent
  /-- Any other payment that falls due every year or more often. -/
  | periodicPayment
  /-- Fees of judges, lawyers, registrars, notaries, experts, agents. -/
  | legalProfession
  /-- Medicines; fees of teachers for their teaching or for the exercise of their profession, art or trade. -/
  | pharmacistOrTeacher
  /-- Craftsmen, servants, day labourers. The labour acts have shorter terms of their own for employees. -/
  | wages
  /-- Board and lodging; goods sold by a merchant to one who is none or is of another trade. -/
  | innOrGoods
  | possession
  | defamation
  /-- Fault or negligence without contract (art. 1902). -/
  | tort
  /-- An act of its own governs, as for claims on honour, privacy and one's own image: [LO:1982:1 art. 9] «caducarán transcurridos cuatro años desde que el legitimado pudo ejercitarlas». -/
  | specialAct
  deriving DecidableEq, Repr

inductive Length where
  | years (n : Nat)
  | never
  | elsewhere
  deriving DecidableEq, Repr

/-- [CC art. 1964] «1. La acción hipotecaria prescribe a los veinte años. 2. Las acciones personales que no tengan plazo especial prescriben a los cinco años desde que pueda exigirse el cumplimiento de la obligación. En las obligaciones continuadas de hacer o no hacer, el plazo comenzará cada vez que se incumplan.»
    [CC art. 1962] «Las acciones reales sobre bienes muebles prescriben a los seis años de perdida la posesión, salvo que el poseedor haya ganado por menos término el dominio, conforme al artículo 1.955»
    [CC art. 1963] «Las acciones reales sobre bienes inmuebles prescriben a los treinta años. Entiéndese esta disposición sin perjuicio de lo establecido para la adquisición del dominio o derechos reales por prescripción.»
    [CC art. 1965] «No prescribe entre coherederos, condueños o propietarios de fincas colindantes la acción para pedir la partición de la herencia, la división de la cosa común o el deslinde de las propiedades contiguas.»
    [CC art. 1966] «Por el transcurso de cinco años prescriben las acciones para exigir el cumplimiento de las obligaciones siguientes: 1.ª La de pagar pensiones alimenticias. 2.ª La de satisfacer el precio de los arriendos, sean éstos de fincas rústicas o de fincas urbanas. 3.ª La de cualesquiera otros pagos que deben hacerse por años o en plazos más breves.»
    [CC art. 1967] «Por el transcurso de tres años prescriben las acciones para el cumplimiento de las obligaciones siguientes: 1.ª La de pagar a los Jueces, Abogados, Registradores, Notarios, Escribanos, peritos, agentes y curiales sus honorarios y derechos» «2.ª La de satisfacer a los Farmacéuticos las medicinas que suministraron; a los Profesores y Maestros sus honorarios y estipendios por la
    enseñanza que dieron, o por el ejercicio de su profesión, arte u oficio. 3.ª La de pagar a los menestrales, criados y jornaleros el importe de sus servicios» «4.ª La de abonar a los posaderos la comida y habitación, y a los mercaderes el precio de los géneros vendidos a otros que no lo sean, o que siéndolo se dediquen a distinto tráfico.»
    [CC art. 1968] «Prescriben por el transcurso de un año: 1.º La acción para recobrar o retener la posesión. 2.º La acción para exigir la responsabilidad civil por injuria o calumnia y por las obligaciones derivadas de la culpa o negligencia de que se trata en el artículo 1.902, desde que lo supo el agraviado.»
    [CC art. 1938] «Las disposiciones del presente título se entienden sin perjuicio de lo que en este Código o en leyes especiales se establezca respecto a determinados casos de prescripción.»
    Commercial claims without a term in the Code of Commerce follow the same list: [CCOM art. 943] «se regirán por las disposiciones del derecho común» -/
def Action.length : Action → Length
  | .personal | .maintenance | .rent | .periodicPayment => .years 5
  | .mortgage => .years 20
  | .realOnImmovable => .years 30
  | .realOnMovable => .years 6
  | .partitionOrBoundary => .never
  | .legalProfession | .pharmacistOrTeacher | .wages | .innOrGoods => .years 3
  | .possession | .defamation | .tort => .years 1
  | .specialAct => .elsewhere

/-- FINDING: a secured claim can lose its claim and keep its security. The personal action for a loan dies after five years, the action on the hypothec for it after twenty; the reform of 2015 cut the first and left the second. What the hypothec then still secures the articles do not say. -/
theorem mortgage_outlives_the_debt : Action.length .personal = .years 5 ∧ Action.length .mortgage = .years 20 := ⟨rfl, rfl⟩

/-- The same damage: five years if a contract was broken, one if there was none. -/
theorem contract_or_not : Action.length .personal = .years 5 ∧ Action.length .tort = .years 1 := ⟨rfl, rfl⟩

/-! ## From which day -/

/-- Which numbers of art. 1967 its last paragraph means. -/
inductive Reading1967 where
  | firstThree | lastThree
  deriving DecidableEq, Repr

/-- Whether the years are counted from the end of the services rather than from the day on which the claim could be brought.
    [CC art. 1967] «El tiempo para la prescripción de las acciones a que se refieren los tres párrafos anteriores se contará desde que dejaron de prestarse los respectivos servicios.» -/
def fromEndOfServices (r : Reading1967) : Action → Bool
  | .legalProfession => r == .firstThree
  | .pharmacistOrTeacher | .wages => true
  | .innOrGoods => r == .lastThree
  | _ => false

/-- FINDING: art. 1967 has four numbers and speaks of "the three preceding paragraphs". Counted back from that sentence, which is what the words say, the fees of lawyers and notaries are left out and fall under art. 1969; but then the goods of merchants are in, who render no
    "respective services", and this speaks for counting from the first number, which leaves innkeepers and merchants out. For two groups the first day depends on the reading. -/
theorem three_or_four (a : Action) : fromEndOfServices .firstThree a = fromEndOfServices .lastThree a ↔ a ≠ .legalProfession ∧ a ≠ .innOrGoods := by
  cases a <;> decide

/-- Days that can matter for the start; the caller fills in what applies. -/
structure Facts where
  /-- First day on which the action could be brought; for a duty to do or not to do that lasts, the day of the breach at hand; for a real action on a movable, the day on which possession was lost (art. 1962). -/
  exercisable : Date
  servicesEnded : Option Date
  /-- The injured person knew of the damage, or of the defamation. -/
  known : Option Date
  /-- Capital with interest or an annuity: last payment of interest. -/
  lastInterestPaid : Option Date
  /-- The claim was decided by a judgment that became final on this day. -/
  judgmentFinal : Option Date
  deriving DecidableEq, Repr

/-- Start of the three years of art. 1967 under each reading: the end of the services or, by the general rule of art. 1969, the day on which the claim could be brought. -/
def startByReading (r : Reading1967) (a : Action) (f : Facts) : Option Date := if fromEndOfServices r a then f.servicesEnded else some f.exercisable

/-- The day from which the years are counted; `none` if the text leaves it open or a fact is missing.
    [CC art. 1969] «El tiempo para la prescripción de toda clase de acciones, cuando no haya disposición especial que otra cosa determine, se contará desde el día en que pudieron ejercitarse.»
    [CC art. 1970] «El tiempo para la prescripción de las acciones que tienen por objeto reclamar el cumplimiento de obligaciones de capital, con interés o renta, corre desde el último pago de la renta o del interés.» Reading adopted: not earlier than the day on which the capital can be claimed.
    [CC art. 1971] «El tiempo de la prescripción de las acciones para exigir el cumplimiento de obligaciones declaradas por sentencia comienza desde que la sentencia quedó firme.» -/
def startDay (a : Action) (f : Facts) : Option Date :=
  match f.judgmentFinal with
  | some j => some j
  | none =>
    match a with
    | .tort | .defamation => f.known
    | .pharmacistOrTeacher | .wages => f.servicesEnded
    | .legalProfession | .innOrGoods => if startByReading .firstThree a f = startByReading .lastThree a f then startByReading .lastThree a f else none
    | .personal => some (match f.lastInterestPaid with | some p => Date.max p f.exercisable | none => f.exercisable)
    | _ => some f.exercisable

/-- Where the readings of art. 1967 part, the days that are safe under both: up to the first a claim is alive in any case, after the second it is barred in any case. -/
def lastDaysByReading (a : Action) (f : Facts) : Option (Date × Date) :=
  match startByReading .firstThree a f, startByReading .lastThree a f with
  | some x, some y => some (civilExpiry (Date.min x y) (.years 3), civilExpiry (Date.max x y) (.years 3))
  | _, _ => none

/-- A lawyer who ended his work on 1 March 2023 and could ask for his fee only from 1 June: alive until 1 March 2026, barred after 1 June 2026, open between them. If the fee can be asked for when the work ends, the readings agree. -/
theorem lawyers_fee_example :
    startDay .legalProfession ⟨⟨2023, 6, 1⟩, some ⟨2023, 3, 1⟩, none, none, none⟩ = none ∧
    lastDaysByReading .legalProfession ⟨⟨2023, 6, 1⟩, some ⟨2023, 3, 1⟩, none, none, none⟩ = some (⟨2026, 3, 1⟩, ⟨2026, 6, 1⟩) ∧
    startDay .legalProfession ⟨⟨2023, 3, 1⟩, some ⟨2023, 3, 1⟩, none, none, none⟩ = some ⟨2023, 3, 1⟩ := by decide

/-- Claims for accounts have two days. [CC art. 1972] «El término de la prescripción de las acciones para exigir rendición de cuentas corre desde el día en que cesaron en sus cargos los que debían rendirlas. El correspondiente a la acción por el resultado de las cuentas, desde la fecha en que fue éste reconocido por conformidad de las partes interesadas.» -/
def accountsStart (forTheResult : Bool) (officeEnded resultAgreed : Date) : Date := if forTheResult then resultAgreed else officeEnded

/-! ## The reform of 2015 -/

/-- First day of the five years of art. 1964. -/
def reform : Date := ⟨2015, 10, 7⟩

/-- Last day of a personal action without a term of its own. `oldYears`: the general term before the reform; the texts used here no longer show it, so it must be given.
    [L:2015:42 art. dt-5] «El tiempo de prescripción de las acciones personales que no tengan señalado término especial de prescripción, nacidas antes de la fecha de entrada en vigor de esta Ley, se regirá por lo dispuesto en el artículo 1939 del Código Civil.»
    [CC art. 1939] «La prescripción comenzada antes de la publicación de este Código se regirá por las leyes anteriores al mismo; pero si desde que fuere puesto en observancia transcurriese todo el tiempo en él exigido para la prescripción, surtirá ésta su efecto, aunque por dichas leyes anteriores se requiriese mayor lapso de tiempo.» -/
def personalLastDay (oldYears : Nat) (start : Date) : Date :=
  if reform ≤ start then civilExpiry start (.years 5)
  else Date.min (civilExpiry start (.years oldYears)) (civilExpiry reform (.years 5))

/-- Whatever the old term was, no old claim outlives the 7 October 2020 but for interruption and the standstill of that year. -/
theorem old_claims_end_together (oldYears : Nat) (s : Date) (h : ¬ reform ≤ s) : personalLastDay oldYears s ≤ ⟨2020, 10, 7⟩ := by
  unfold personalLastDay
  rw [ite_eq_right h]
  have e : civilExpiry reform (.years 5) = ⟨2020, 10, 7⟩ := by decide
  rw [e]
  exact Date.min_le_right _ _

/-- With an old term of fifteen years: a claim of 2003 ends by the old law, one of 2008 by the new. -/
theorem transition_examples :
    personalLastDay 15 ⟨2003, 5, 1⟩ = ⟨2018, 5, 1⟩ ∧ personalLastDay 15 ⟨2008, 5, 1⟩ = ⟨2020, 10, 7⟩ ∧ personalLastDay 15 ⟨2021, 5, 1⟩ = ⟨2026, 5, 1⟩ := by decide

/-! ## The standstill of 2020 -/

def standstillFrom : Date := ⟨2020, 3, 14⟩
def standstillLifted : Date := ⟨2020, 6, 4⟩

/-- Days to add to a term that would end on `last`.
    [RD:2020:463 art. da-4] «Los plazos de prescripción y caducidad de cualesquiera acciones y derechos quedarán suspendidos durante el plazo de vigencia del estado de alarma y, en su caso, de las prórrogas que se adoptaren.» [RD:2020:463 art. df-3] «entrará en vigor en el momento de su publicación»
    [RD:2020:537 art. 10] «Con efectos desde el 4 de junio de 2020, se alzará la suspensión de los plazos de prescripción y caducidad de derechos y acciones.»
    Reading adopted: a term suspended goes on with what was left of it, so that the days of standstill are added at the end. -/
def standstillDays (start last : Date) : Int :=
  if last < standstillFrom ∨ standstillLifted ≤ start then 0
  else (Date.max start standstillFrom).daysBetween standstillLifted

def withStandstill (start last : Date) : Date := last.addDays (standstillDays start last)

/-- Eighty-two days: the old personal claims ended on 28 December 2020. -/
theorem standstill_examples :
    standstillDays ⟨2008, 5, 1⟩ ⟨2020, 10, 7⟩ = 82 ∧ withStandstill ⟨2008, 5, 1⟩ (personalLastDay 15 ⟨2008, 5, 1⟩) = ⟨2020, 12, 28⟩ ∧
    withStandstill ⟨2020, 6, 4⟩ ⟨2021, 6, 4⟩ = ⟨2021, 6, 4⟩ ∧ withStandstill ⟨2019, 1, 1⟩ ⟨2020, 3, 13⟩ = ⟨2020, 3, 13⟩ := by decide

/-! ## The last day -/

/-- Last day of an action whose years start on `start`, without interruption, the standstill of 2020 included. -/
def lastDayFrom (a : Action) (oldYears : Nat) (start : Date) : Option Date :=
  match a, a.length with
  | .personal, _ => some (withStandstill start (personalLastDay oldYears start))
  | _, .years n => some (withStandstill start (civilExpiry start (.years n)))
  | _, _ => none

/-- Last day to ask for the enforcement of a final judgment, whatever the term of the claim was before it, the standstill of 2020 included. It is a fatal term: no letter interrupts it.
    [L:2000:1 art. 518] «La acción ejecutiva fundada en sentencia, en resolución del tribunal o del Letrado de la Administración de Justicia que apruebe una transacción judicial o un acuerdo alcanzado en el proceso, en resolución arbitral o en acuerdo de mediación caducará si no se interpone la correspondiente demanda ejecutiva dentro de los
    cinco años siguientes a la firmeza de la sentencia o resolución.» -/
def enforceJudgmentBy (final : Date) : Date := withStandstill final (civilExpiry final (.years 5))

/-- Last day of a claim. With a final judgment it is the day of `enforceJudgmentBy`, in every region, since procedure is common; without one, the answer of the common civil law. -/
def lastDayUnder (l : CivilLaw) (a : Action) (oldYears : Nat) (f : Facts) : Option Date :=
  match f.judgmentFinal with
  | some j => some (enforceJudgmentBy j)
  | none => ((startDay a f).bind (lastDayFrom a oldYears)).bind l.answer

/-- A traffic victim who learns of the damage on 10 March 2025 has until 10 March 2026; the unpaid seller of the car has until 2030; a claim to divide a common house has no last day. -/
theorem last_day_examples :
    lastDayUnder .common .tort 15 ⟨⟨2025, 3, 1⟩, none, some ⟨2025, 3, 10⟩, none, none⟩ = some ⟨2026, 3, 10⟩ ∧
    lastDayUnder .common .personal 15 ⟨⟨2025, 3, 1⟩, none, none, none, none⟩ = some ⟨2030, 3, 1⟩ ∧
    lastDayUnder .common .partitionOrBoundary 15 ⟨⟨2025, 3, 1⟩, none, none, none, none⟩ = none := by decide

/-- Once in a final judgment, a claim for tort counts from that day, not from the accident. -/
theorem judgment_gives_a_new_start (a : Action) (f : Facts) (j : Date) (h : f.judgmentFinal = some j) : startDay a f = some j := by simp [startDay, h]

/-- And it has five years, not the one of the claim for tort. -/
theorem judgment_gives_five_years :
    lastDayUnder .common .tort 15 ⟨⟨2024, 3, 1⟩, none, some ⟨2024, 3, 1⟩, none, some ⟨2026, 5, 4⟩⟩ = some ⟨2031, 5, 4⟩ := by decide

/-! ## Interruption -/

/-- Last day after a series of interruptions, in order of time. `f` gives the last day of a count from its start. An interruption after the last day comes too late.
    The day of an interruption that lasts (a lawsuit) is given by the caller: the Civil Code does not say whether time runs again while the suit is pending.
    Reading adopted: after an interruption the whole time runs anew. The Civil Code only says that limitation is interrupted; the Code of Commerce says what follows:
    [CCOM art. 944] «Empezará a contarse nuevamente el término de la prescripción en caso de reconocimiento de las obligaciones, desde el día en que se haga» -/
def afterInterruptions (f : Date → Date) : Date → List Date → Date
  | s, [] => f s
  | s, i :: is => if s ≤ i ∧ i ≤ f s then afterInterruptions f i is else afterInterruptions f s is

/-- No interruption, useful or late, ever makes a claim end sooner. -/
theorem interruption_never_shortens (f : Date → Date) (mono : ∀ a b, Real a → Real b → a ≤ b → f a ≤ f b) :
    ∀ (is : List Date) (s : Date), Real s → (∀ i ∈ is, Real i) → f s ≤ afterInterruptions f s is := by
  intro is
  induction is with
  | nil => intro s _ _; exact Date.le_refl _
  | cons i is ih =>
      intro s hs hi
      have ri : Real i := hi i (by simp)
      have rest : ∀ j ∈ is, Real j := fun j hj => hi j (by simp [hj])
      unfold afterInterruptions
      split
      · next h => exact Date.le_trans (mono s i hs ri h.1) (ih i ri rest)
      · exact ih s hs rest

/-- The theorem holds for every term in years. -/
theorem interruption_never_shortens_years (n : Nat) (s : Date) (is : List Date) (hs : Real s) (hi : ∀ i ∈ is, Real i) :
    civilExpiry s (.years n) ≤ afterInterruptions (fun d => civilExpiry d (.years n)) s is :=
  interruption_never_shortens _ (fun a b ha hb h => addMonths_mono_start a b ha hb h (12 * n)) is s hs hi

/-- A letter one day too late revives nothing. -/
theorem late_letter (f : Date → Date) (s i : Date) (h : f s < i) : afterInterruptions f s [i] = f s := by
  have : ¬ i ≤ f s := Int.not_le.mpr h
  simp [afterInterruptions, this]

/-- One letter a year keeps a claim for tort alive; the fourth letter came late. -/
theorem yearly_letters :
    afterInterruptions (fun d => civilExpiry d (.years 1)) ⟨2021, 3, 1⟩ [⟨2022, 2, 20⟩, ⟨2023, 2, 20⟩] = ⟨2024, 2, 20⟩ ∧
    afterInterruptions (fun d => civilExpiry d (.years 1)) ⟨2021, 3, 1⟩ [⟨2022, 2, 20⟩, ⟨2023, 2, 20⟩, ⟨2024, 2, 21⟩] = ⟨2024, 2, 20⟩ := by decide

inductive Means where
  /-- `failed`: withdrawn, lapsed by standstill of the proceedings, or dismissed. -/
  | lawsuit (failed : Bool)
  | extrajudicialClaim
  /-- By the debtor, express or by any act. -/
  | acknowledgement
  | renewedDocument
  /-- Application for conciliation before a court clerk or justice of the peace; `admitted`: it was admitted afterwards. -/
  | conciliation (admitted : Bool)
  deriving DecidableEq, Repr

inductive Law where
  | civil
  /-- Actions from commercial contracts. -/
  | commercial
  deriving DecidableEq, Repr

/-- Whether it interrupts; `none` where the text does not settle it.
    [CC art. 1973] «La prescripción de las acciones se interrumpe por su ejercicio ante los Tribunales, por reclamación extrajudicial del acreedor y por cualquier acto de reconocimiento de la deuda por el deudor.»
    [CCOM art. 944] «La prescripción se interrumpirá por la demanda u otro cualquier género de interpelación judicial hecha al deudor; por el reconocimiento de las obligaciones, o por la renovación del documento en que se funde el derecho del acreedor. Se considerará la prescripción como no interrumpida por la interpelación judicial, si el actor desistiese de ella, o
    caducara la instancia, o fuese desestimada su demanda.» A failed suit under the Civil Code: art. 1973 does not say (art. 1946 does so for possession only).
    [L:2015:15 art. 143] «La presentación con ulterior admisión de la solicitud de conciliación interrumpirá la prescripción, tanto adquisitiva como extintiva, en los términos y con los efectos establecidos en la ley, desde el momento de su presentación.» «El plazo para la prescripción volverá a computarse desde que recaiga decreto del Secretario
    judicial o auto del Juez de Paz poniendo término al expediente.» An application that was not admitted: `none`. -/
def interrupts : Law → Means → Option Bool
  | _, .conciliation admitted => if admitted then some true else none
  | .civil, .lawsuit failed => if failed then none else some true
  | .civil, _ => some true
  | .commercial, .lawsuit failed => some !failed
  | .commercial, .extrajudicialClaim => none
  | .commercial, _ => some true

/-- FINDING: whether a registered letter interrupts limitation depends on whether the debt is commercial. Art. 944 of the Code of Commerce lists what interrupts and leaves the letter out; art. 1973 of the Civil Code names it. Art. 943 refers to the common law for the length of the terms only, so the answer is left open here. Since April 2025 a request to negotiate
    is the safe way, since that act speaks of all actions (`negotiationRestart`). -/
theorem letter_between_merchants : interrupts .civil .extrajudicialClaim = some true ∧ interrupts .commercial .extrajudicialClaim = none := ⟨rfl, rfl⟩

/-- Renewal with a later day of payment. [CCOM art. 944] «en el de su renovación, desde la fecha del nuevo título; y si en él se hubiere prorrogado el plazo del cumplimiento de la obligación, desde que éste hubiere vencido» -/
def restartAfterRenewal (newTitle : Date) (extendedTo : Option Date) : Date := extendedTo.getD newTitle

/-- Terms in the Code of Commerce itself. [CCOM art. 942] «Los términos fijados en este Código para el ejercicio de las acciones procedentes de los contratos mercantiles serán fatales, sin que contra ellos se dé restitución.» -/
def restitutionAgainstCommercialTerm : Bool := false

/-! ### For and against whom -/

inductive Codebtor where
  | jointAndSeveral
  /-- Heir of the debtor, in any kind of debt. -/
  | heir
  /-- Debt divided among the debtors, and the creditor claimed only the share of the one. -/
  | separateShare
  | surety
  deriving DecidableEq, Repr

/-- Whether an interruption against one debtor counts against another; it presupposes that the event interrupts at all (`interrupts`). Art. 1974 names for the divided debt only the claim of the one share, so the effect of an acknowledgement or a renewed document by one debtor on the others is `none`.
    A surety bound jointly and severally: art. 1822 sends him to the rules on joint and several debts, and the text does not say whether art. 1974 then takes the place of art. 1975; `.surety` answers for the simple one.
    [CC art. 1974] «La interrupción de la prescripción de acciones en las obligaciones solidarias aprovecha o perjudica por igual a todos los acreedores y deudores. Esta disposición rige igualmente respecto a los herederos del deudor en toda clase de obligaciones. En las obligaciones mancomunadas, cuando el acreedor no reclame de uno de los deudores más que la parte que le corresponda, no se
    interrumpe por ello la prescripción respecto a los otros codeudores.»
    [CC art. 1975] «La interrupción de la prescripción contra el deudor principal por reclamación judicial de la deuda, surte efecto también contra su fiador; pero no perjudicará a éste la que se produzca por reclamaciones extrajudiciales del acreedor o reconocimientos privados del deudor.» An acknowledgement in a public deed is not named: `none`. -/
def reaches (c : Codebtor) (m : Means) (privateAcknowledgement : Bool) : Option Bool :=
  match c, m with
  | .jointAndSeveral, _ | .heir, _ => some true
  | .separateShare, .lawsuit _ | .separateShare, .extrajudicialClaim | .separateShare, .conciliation _ => some false
  | .separateShare, .acknowledgement | .separateShare, .renewedDocument => none
  | .surety, .lawsuit _ => some true
  | .surety, .extrajudicialClaim => some false
  | .surety, .acknowledgement => if privateAcknowledgement then some false else none
  | .surety, .renewedDocument | .surety, .conciliation _ => none

/-- A creditor who only writes to the debtor each year keeps the debtor and loses the surety. -/
theorem surety_needs_a_lawsuit (b : Bool) : reaches .surety .extrajudicialClaim b = some false ∧ reaches .surety (.lawsuit false) b = some true ∧ reaches .jointAndSeveral .extrajudicialClaim b = some true := ⟨rfl, rfl, rfl⟩

/-- What one of several owners has gained by the lapse of time. [CC art. 1933] «La prescripción ganada por un copropietario o comunero aprovecha a los demás.» -/
def gainOfOneHelpsCoOwners : Bool := true

/-! ### Negotiation before the lawsuit, from 3 April 2025 -/

structure Negotiation where
  /-- The attempt to send the request, on record, to home, workplace or the electronic address used before. -/
  attempted : Date
  /-- Received by the other party on this day; `none` if it never was. -/
  received : Option Date
  /-- Within thirty natural days there was a first meeting or an answer in writing. -/
  metOrAnswered : Bool
  /-- The talks ended without agreement; `none` while they last. -/
  ended : Option Date
  deriving DecidableEq, Repr

/-- End of the thirty days for a reaction. -/
def Negotiation.reactionEnds (n : Negotiation) : Date := (n.received.getD n.attempted).addDays 30

/-- The day from which the time counts anew (limitation) or goes on (fatal term); `none` while the talks last. For talks between the parties or their lawyers; mediation and conciliation have fifteen days in place of thirty.
    [LO:2025:1 art. 7] «La solicitud de una de las partes dirigida a la otra para iniciar un procedimiento de negociación a través de un medio adecuado de solución de controversias, en la que se defina adecuadamente el objeto de la negociación, interrumpirá la prescripción o suspenderá la caducidad de acciones desde la fecha en la que conste el intento de comunicación de dicha solicitud a la otra parte»
    «La interrupción o la suspensión se prolongará hasta la fecha de la firma del acuerdo o de la terminación del proceso de negociación sin acuerdo. El cómputo de los plazos se reiniciará o reanudará respectivamente en el caso de que no se mantenga la primera reunión dirigida a alcanzar un acuerdo o no se obtenga respuesta por escrito en el plazo de treinta días naturales a contar desde la fecha de recepción de la
    solicitud de negociación por la parte a la que se dirige, o desde la fecha del intento de comunicación, si dicha recepción no se produce.» `ended` is given by the caller; the act (art. 10) lets the talks end without agreement also by a concrete offer unanswered for thirty days, by three months from the first meeting, and by a written notice that they are over. -/
def negotiationRestart (n : Negotiation) : Option Date := if n.metOrAnswered then n.ended else some n.reactionEnds

/-- Last day of a claim after a request sent in time. -/
def lastDayAfterNegotiation (f : Date → Date) (start : Date) (n : Negotiation) : Option Date :=
  if n.attempted ≤ f start then (negotiationRestart n).map f else some (f start)

/-- Last day of a fatal term (*caducidad*) after the same request: only the days of the talks are added. -/
def fatalTermAfterNegotiation (last : Date) (n : Negotiation) : Option Date :=
  if n.attempted ≤ last then (negotiationRestart n).map fun r => last.addDays (n.attempted.daysBetween r) else some last

/-- Last day to sue so that the attempt still opens the way to the court. [LO:2025:1 art. 7] «las partes deberán formular la demanda dentro del plazo de un año a contar, respectivamente, desde la fecha de recepción de la solicitud de negociación por la parte a la que se haya dirigido la misma o, en su caso, desde la fecha de terminación del proceso de negociación sin acuerdo, para que pueda entenderse cumplido el
    requisito de procedibilidad» -/
def sueBy (n : Negotiation) : Option Date :=
  (if n.metOrAnswered then n.ended else n.received).map fun d => civilExpiry d (.years 1)

/-- A claim for tort with last day 10 March 2026; request on 2 March, received on 4 March, no reaction: it lives until 3 April 2027. A fatal term with the same last day is saved for 32 days only. But the attempt opens the court until 4 March 2027 alone: a claimant who sues in the last month must negotiate again. -/
theorem negotiation_example :
    let n : Negotiation := ⟨⟨2026, 3, 2⟩, some ⟨2026, 3, 4⟩, false, none⟩
    lastDayAfterNegotiation (fun d => civilExpiry d (.years 1)) ⟨2025, 3, 10⟩ n = some ⟨2027, 4, 3⟩ ∧
    fatalTermAfterNegotiation ⟨2026, 3, 10⟩ n = some ⟨2026, 4, 11⟩ ∧ sueBy n = some ⟨2027, 3, 4⟩ := by decide

/-- FINDING: a request that never reaches the other party interrupts limitation from the day of the attempt, but the year for the lawsuit is counted from a reception that did not happen: for it the text gives no first day. -/
theorem undelivered_request (d : Date) : negotiationRestart ⟨d, none, false, none⟩ = some (d.addDays 30) ∧ sueBy ⟨d, none, false, none⟩ = none := ⟨rfl, rfl⟩

/-! ## Waiver and agreements -/

/-- What an agreement on limitation is about. -/
inductive Pact where
  /-- Given up after the time was complete, expressly or by acts. -/
  | waiverOfCompleted
  /-- Given up beforehand. -/
  | waiverForTheFuture
  | longerTerm | shorterTerm
  deriving DecidableEq, Repr

/-- Whether it binds. [CC art. 1935] «Las personas con capacidad para enajenar pueden renunciar la prescripción ganada pero no el derecho de prescribir para lo sucesivo. Entiéndese tácitamente renunciada la prescripción cuando la renuncia resulta de actos que hacen suponer el abandono del derecho adquirido.» On longer and shorter terms by contract the Code has no article: `none`.
    For a longer term the freedom of contract (art. 1255) speaks for it, and against it that a debtor who accepts it beforehand gives up a part of the right to rely on limitation in the future. A clause by which the claim never lapses is `waiverForTheFuture`, whatever its name. -/
def pactValid (p : Pact) (mayDispose : Bool) : Option Bool :=
  match p with
  | .waiverOfCompleted => some mayDispose
  | .waiverForTheFuture => some false
  | .longerTerm | .shorterTerm => none

/-- Who can still rely on limitation after the debtor waived it. [CC art. 1937] «Los acreedores, y cualquiera otra persona interesada en hacer valer la prescripción, podrán utilizarla a pesar de la renuncia expresa o tácita del deudor o propietario.» -/
inductive Relying where
  | theWaivingDebtor | hisCreditor | otherInterestedPerson
  deriving DecidableEq, Repr

def mayRelyDespiteWaiver : Relying → Bool
  | .theWaivingDebtor => false
  | .hisCreditor | .otherInterestedPerson => true

/-- Limitation spares nobody, but the one who could not manage his property has a claim against his representative.
    [CC art. 1932] «Los derechos y acciones se extinguen por la prescripción en perjuicio de toda clase de personas, inclusas las jurídicas, en los términos prevenidos por la ley. Queda siempre a salvo, a las personas impedidas de administrar sus bienes, el derecho para reclamar contra sus representantes legítimos cuya negligencia hubiese sido causa de la prescripción.»
    [CC art. 1934] «La prescripción produce sus efectos jurídicos a favor y en contra de la herencia antes de haber sido aceptada y durante el tiempo concedido para hacer inventario y para deliberar.» -/
def claimAgainstRepresentative (couldNotManage : Bool) (representativeNegligent : Finding) : Option Bool :=
  if couldNotManage then representativeNegligent.decide true false else some false

end SpanishLaw.Civil.Limitation
