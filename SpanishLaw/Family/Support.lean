import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Support between relatives

Civil Code, artt. 142-153, with the prescription of arrears and, for contrast, the contract of support (artt. 1791-1797). The rules of the
Code hold where no regional civil law has its own: ask through `CivilLaw.answer`.

COVERS CC 142-153
COVERS CC 1791-1797
LEFT OUT CC 1796, 1797: consequences of the termination of the contract and securities for it
LEFT OUT CC 1966: only the pensions of support
-/

namespace SpanishLaw.Family.Support

open SpanishLaw.Core

/-! ## Who owes what to whom -/

/-- The tie of the person in need to the person asked. -/
inductive Tie where
  | spouse
  /-- The person asked is a descendant, so many degrees down. -/
  | descendant (degree : Nat)
  /-- The person asked is an ascendant, so many degrees up. -/
  | ascendant (degree : Nat)
  /-- Brother or sister through both parents. -/
  | fullSibling
  /-- Brother or sister through one parent only. -/
  | halfSibling
  /-- Anybody else: uncle, cousin, in-law, unmarried partner. -/
  | other
  deriving DecidableEq, Repr

/-- What is owed. -/
inductive Extent where
  /-- All that is indispensable, education included. -/
  | full
  /-- Only what life requires, and what is needed for education. -/
  | necessaries
  deriving DecidableEq, Repr

/-- [CC art. 142] «Se entiende por alimentos todo lo que es indispensable para el sustento, habitación, vestido y asistencia médica. Los alimentos
    comprenden también la educación e instrucción del alimentista mientras sea menor de edad y aun después cuando no haya terminado su formación por
    causa que no le sea imputable. Entre los alimentos se incluirán los gastos de embarazo y parto, en cuanto no estén cubiertos de otro modo.»
    [CC art. 143] «Están obligados recíprocamente a darse alimentos en toda la extensión que señala el artículo precedente: 1.° Los cónyuges. 2.° Los
    ascendientes y descendientes. Los hermanos sólo se deben los auxilios necesarios para la vida, cuando los necesiten por cualquier causa que no
    sea imputable al alimentista, y se extenderán en su caso a los que precisen para su educación.» -/
def owed (t : Tie) (needThroughOwnFault : Bool) : Option Extent :=
  match t with
  | .spouse | .descendant _ | .ascendant _ => some .full
  | .fullSibling | .halfSibling => if needThroughOwnFault then none else some .necessaries
  | .other => none

/-- The same tie seen from the other side. -/
def Tie.reverse : Tie → Tie
  | .descendant n => .ascendant n
  | .ascendant n => .descendant n
  | t => t

/-- The duty is mutual. -/
theorem owed_reciprocal (t : Tie) (f : Bool) : owed t.reverse f = owed t f := by cases t <;> rfl

/-- Whether education is still part of the support. -/
def educationIncluded (minor trainingUnfinished unfinishedThroughOwnFault : Bool) : Bool :=
  minor || (trainingUnfinished && !unfinishedThroughOwnFault)

/-! ## The order -/

/-- Place in the order in which the persons bound are asked; the lower comes first. The degrees go below one another within a class.
    [CC art. 144] «La reclamación de alimentos cuando proceda y sean dos o más los obligados a prestarlos se hará por el orden siguiente: 1.° Al
    cónyuge. 2.° A los descendientes de grado más próximo. 3.° A los ascendientes, también de grado más próximo. 4.° A los hermanos, pero estando
    obligados en último lugar los que sólo sean uterinos o consanguíneos.»
    Not modelled: the finer order among descendants and ascendants. «Entre los descendientes y ascendientes se regulará la gradación por el orden en que
    sean llamados a la sucesión legítima de la persona que tenga derecho a los alimentos.» -/
def Tie.place : Tie → Nat × Nat
  | .spouse => (0, 0)
  | .descendant n => (1, n)
  | .ascendant n => (2, n)
  | .fullSibling => (3, 0)
  | .halfSibling => (3, 1)
  | .other => (4, 0)

/-- `a` is asked before `b`. -/
def Tie.before (a b : Tie) : Bool :=
  decide (a.place.1 < b.place.1) || (decide (a.place.1 = b.place.1) && decide (a.place.2 < b.place.2))

/-- A great-grandchild is asked before a parent, a grandparent before a sibling: the class goes before the degree. -/
theorem class_before_degree (m n : Nat) :
    Tie.before (.descendant m) (.ascendant n) = true ∧ Tie.before (.ascendant n) .fullSibling = true ∧
    Tie.before .spouse (.descendant n) = true := by simp [Tie.before, Tie.place]

theorem order_strict (a b : Tie) (h : a.before b = true) : b.before a = false := by
  simp only [Tie.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Bool.and_eq_false_iff] at *
  omega

/-- Two persons who ask the same debtor, who cannot pay both: whether the first goes before the second. The ties are those of the claimant seen from
    the debtor's side: a child of the debtor is `.descendant 1`.
    [CC art. 145] «Cuando dos o más alimentistas reclamaren a la vez alimentos de una misma persona obligada legalmente a darlos, y ésta no tuviere
    fortuna bastante para atender a todos, se guardará el orden establecido en el artículo anterior, a no ser que los alimentistas concurrentes fuesen
    el cónyuge y un hijo sujeto a la patria potestad, en cuyo caso éste será preferido a aquél.» -/
def claimantBefore (a : Tie) (aUnderAuthority : Bool) (b : Tie) (bUnderAuthority : Bool) : Bool :=
  if a == .descendant 1 && aUnderAuthority && b == .spouse then true
  else if a == .spouse && b == .descendant 1 && bUnderAuthority then false
  else a.before b

/-- FINDING: the preference over the spouse is tied to parental authority. On the day on which the child comes of age or is emancipated, however needy, it
    falls behind the spouse. -/
theorem child_falls_behind_at_majority :
    claimantBefore (.descendant 1) true .spouse false = true ∧ claimantBefore (.descendant 1) false .spouse false = false ∧
    claimantBefore .spouse false (.descendant 1) false = true := by decide

/-! ## How much, and who pays what -/

/-- The part of one of several persons bound in the same place.
    [CC art. 145] «Cuando recaiga sobre dos o más personas la obligación de dar alimentos, se repartirá entre ellas el pago de la pensión en cantidad
    proporcional a su caudal respectivo. Sin embargo, en caso de urgente necesidad y por circunstancias especiales, podrá el Juez obligar a una sola
    de ellas a que los preste provisionalmente, sin perjuicio de su derecho a reclamar de los demás obligados la parte que les corresponda.»
    Whole cents, rounded down: the article says nothing on rounding. -/
def part (pension total means : Nat) : Nat := pension * means / total

def parts (pension : NatCents) (means : List NatCents) : List NatCents := means.map (part pension means.sum)

private theorem parts_aux (p total : Nat) (ht : 0 < total) (ms : List Nat) :
    ((ms.map (part p total)).sum) * total ≤ ms.sum * p ∧ ms.sum * p ≤ ((ms.map (part p total)).sum + ms.length) * total := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
      obtain ⟨lo, hi⟩ := ih
      have h1 := Nat.div_mul_le_self (p * m) total
      have h2 := Nat.lt_div_mul_add (a := p * m) ht
      have h3 : p * m = m * p := Nat.mul_comm ..
      have e : part p total m = p * m / total := rfl
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, e]
      rw [Nat.add_mul] at hi
      constructor <;> omega

/-- The parts never exceed the pension, and what rounding leaves is at most one cent for each debtor. -/
theorem parts_add_up (p : NatCents) (ms : List NatCents) (h : 0 < ms.sum) :
    (parts p ms).sum ≤ p ∧ p ≤ (parts p ms).sum + ms.length := by
  obtain ⟨lo, hi⟩ := parts_aux p ms.sum h ms
  exact ⟨Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm p]; exact lo) h, Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm p]; exact hi) h⟩

/-- The richer never pays less; one without means pays nothing. -/
theorem part_mono (p t a b : NatCents) (h : a ≤ b) : part p t a ≤ part p t b := Nat.div_le_div_right (Nat.mul_le_mul_left p h)
theorem no_means_no_part (p t : NatCents) : part p t 0 = 0 := by simp [part]

/-- 600 euros a month among children with 1000, 2000 and 3000 euros. -/
theorem parts_example : parts (euros 600) [euros 1000, euros 2000, euros 3000] = [euros 100, euros 200, euros 300] := by decide

/-- Whether an amount fixed before is to be changed.
    [CC art. 146] «La cuantía de los alimentos será proporcionada al caudal o medios de quien los da y a las necesidades de quien los recibe.»
    [CC art. 147] «se reducirán o aumentarán proporcionalmente según el aumento o disminución que sufran las necesidades del alimentista y la fortuna del que
    hubiere de satisfacerlos» The amount itself is for the court. -/
def adjustable (needsChanged meansChanged : Bool) : Bool := needsChanged || meansChanged

/-! ## From when, how, and how long -/

/-- First day for which support is paid.
    [CC art. 148] «La obligación de dar alimentos será exigible desde que los necesitare, para subsistir, la persona que tenga derecho a percibirlos, pero no se
    abonarán sino desde la fecha en que se interponga la demanda. Se verificará el pago por meses anticipados, y, cuando fallezca el alimentista,
    sus herederos no estarán obligados a devolver lo que éste hubiese recibido anticipadamente.» -/
def payableFrom (needSince claimFiled : Date) : Date := Date.max needSince claimFiled

/-- Months of need before the claim are lost, however many. -/
theorem nothing_before_claim (n c : Date) : c ≤ payableFrom n c := Date.le_max_right _ _

/-- Keeping the person in one's own home instead of paying.
    [CC art. 149] «El obligado a prestar alimentos podrá, a su elección, satisfacerlos, o pagando la pensión que se fije, o recibiendo y manteniendo en su propia casa
    al que tiene derecho a ellos. Esta elección no será posible en cuanto contradiga la situación de convivencia determinada para el alimentista por las
    normas aplicables o por resolución judicial. También podrá ser rechazada cuando concurra justa causa o perjudique el interés del alimentista menor
    de edad.» -/
def mayKeepAtHome (contradictsOrderedResidence : Bool) (justCauseAgainst harmsMinor : Finding) : Option Bool :=
  if contradictsOrderedResidence || justCauseAgainst == .established || harmsMinor == .established then some false
  else if justCauseAgainst == .unassessed || harmsMinor == .unassessed then none
  else some true

/-- Events that end the duty.
    [CC art. 150] «La obligación de suministrar alimentos cesa con la muerte del obligado, aunque los prestase en cumplimiento de una sentencia firme.»
    [CC art. 152] «Cesará también la obligación de dar alimentos: 1.º Por muerte del alimentista. 2.º Cuando la fortuna del obligado a darlos se hubiere reducido
    hasta el punto de no poder satisfacerlos sin desatender sus propias necesidades y las de su familia. 3.º Cuando el alimentista pueda ejercer un
    oficio, profesión o industria, o haya adquirido un destino o mejorado de fortuna, de suerte que no le sea necesaria la pensión alimenticia para su
    subsistencia. 4.º Cuando el alimentista, sea o no heredero forzoso, hubiese cometido alguna falta de las que dan lugar a la desheredación. 5.º Cuando el
    alimentista sea descendiente del obligado a dar alimentos, y la necesidad de aquél provenga de mala conducta o de falta de aplicación al trabajo,
    mientras subsista esta causa.» -/
inductive End where
  | debtorDies
  | creditorDies
  | debtorCannotAfford
  | creditorCanEarn
  | faultForDisinheritance
  /-- Bad conduct or want of application; the flag says whether the creditor descends from the debtor. -/
  | badConduct (creditorIsDescendant : Bool)
  deriving DecidableEq, Repr

def End.endsLegalSupport : End → Bool
  | .badConduct d => d
  | _ => true

/-- Support promised by contract against the transfer of property.
    [CC art. 1791] «Por el contrato de alimentos una de las partes se obliga a proporcionar vivienda, manutención y asistencia de todo tipo a una persona durante su
    vida, a cambio de la transmisión de un capital en cualquier clase de bienes y derechos.»
    [CC art. 1792] «De producirse la muerte del obligado a prestar los alimentos o de concurrir cualquier circunstancia grave que impida la pacífica convivencia de
    las partes, cualquiera de ellas podrá pedir que la prestación de alimentos convenida se pague mediante la pensión actualizable»
    [CC art. 1794] «La obligación de dar alimentos no cesará por las causas a que se refiere el artículo 152, salvo la prevista en su apartado primero.» -/
def End.endsContractSupport : End → Bool
  | .creditorDies => true
  | _ => false

/-- The death of the person supported is the only event that ends both; the contract outlives the debtor, his ruin and the other's misconduct. -/
theorem contract_outlasts_law (e : End) :
    (e.endsLegalSupport = true ∧ e.endsContractSupport = true) ↔ e = .creditorDies := by
  cases e with
  | badConduct d => cases d <;> decide
  | _ => decide

/-- Whether the amount follows the means of the parties. [CC art. 1793] «La extensión y calidad de la prestación de alimentos serán las que resulten del contrato y, a
    falta de pacto en contrario, no dependerá de las vicisitudes del caudal y necesidades del obligado ni de las del caudal de quien los recibe.»
    [CC art. 1795] «para optar entre exigir el cumplimiento, incluyendo el abono de los devengados con anterioridad a la demanda, o la resolución del contrato» «sin
    perjuicio de lo dispuesto en el artículo 1792» From which day arrears are owed: by contract from the breach, by law only from the claim. -/
def arrearsFrom (byContract : Bool) (due claimFiled : Date) : Date := if byContract then due else payableFrom due claimFiled

theorem contract_arrears_not_later (d c : Date) : arrearsFrom true d c ≤ arrearsFrom false d c := Date.le_max_left _ _

/-! ## What cannot be given up -/

/-- What an agreement does with the right. -/
inductive Dealing where
  | waive
  | transfer
  | setOff
  deriving DecidableEq, Repr

inductive Claim where
  /-- The right to support, and what falls due from now on. -/
  | future
  /-- Pensions already due and not paid. -/
  | arrears
  deriving DecidableEq, Repr

/-- Whether the dealing is allowed.
    [CC art. 151] «No es renunciable ni transmisible a un tercero el derecho a los alimentos. Tampoco pueden compensarse con lo que el alimentista deba al que ha de
    prestarlos. Pero podrán compensarse y renunciarse las pensiones alimenticias atrasadas, y transmitirse a título oneroso o gratuito el derecho a
    demandarlas.»
    [CC art. 153] «Las disposiciones que preceden son aplicables a los demás casos en que por este Código, por testamento o por pacto se tenga derecho a alimentos, salvo
    lo pactado, lo ordenado por el testador o lo dispuesto por la ley para el caso especial de que se trate.» So support that rests on a will or an agreement
    alone follows these words first; `own` is what they say. A compromise on future support is void too: art. 1814, in `Civil/Settlement`.
    For support owed under a gratuitous title another article shuts out set-off without a word on arrears: [CC art. 1200] «Tampoco podrá oponerse al acreedor por alimentos debidos por
    título gratuito.» Reading adopted: art. 151, special for pensions in arrears, goes first. -/
def allowed (_ : Dealing) : Claim → Bool
  | .future => false
  | .arrears => true

def allowedByPact (own : Option Bool) (d : Dealing) (c : Claim) : Bool := own.getD (allowed d c)

/-- No waiver, assignment or set-off reaches support that is not yet due; all three reach arrears. -/
theorem future_untouchable (d : Dealing) (c : Claim) : allowed d c = true ↔ c = .arrears := by cases c <;> simp [allowed]

/-- Amount left of pensions after a waiver of everything: the arrears fall, the future stays. -/
def afterGeneralWaiver (arrears future : NatCents) : NatCents :=
  (if allowed .waive .arrears then 0 else arrears) + (if allowed .waive .future then 0 else future)

theorem general_waiver_keeps_future (a f : NatCents) : afterGeneralWaiver a f = f := by simp [afterGeneralWaiver, allowed]

/-- Last day of the action for a pension that fell due on `due`.
    [CC art. 1966] «Por el transcurso de cinco años prescriben las acciones para exigir el cumplimiento de las obligaciones siguientes: 1.ª La de pagar pensiones
    alimenticias.»
    [CC art. 1969] «El tiempo para la prescripción de toda clase de acciones, cuando no haya disposición especial que otra cosa determine, se contará desde el día
    en que pudieron ejercitarse.» Interruption is not modelled here. -/
def arrearsPrescribe (due : Date) : Date := civilExpiry due (.years 5)

/-- Each pension has its own term: an older one is never prescribed later. -/
theorem older_first (a b : Date) (ha : Real a) (hb : Real b) (h : a ≤ b) : arrearsPrescribe a ≤ arrearsPrescribe b :=
  addMonths_mono_start a b ha hb h _

end SpanishLaw.Family.Support
