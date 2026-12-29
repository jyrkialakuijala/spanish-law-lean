import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Breach: default, damages, chance events, penalty clauses, resolution

From when a debtor is in default, for what he answers and how far, which exclusions of liability are void, what a penalty clause replaces, and how a
contract with reciprocal obligations is resolved. Interest on money is in `Interest`.

COVERS CC 1094-1112, 1124, 1152-1155
COVERS CCOM 56, 61-63
LEFT OUT CC 1108, 1109: see `Interest`
LEFT OUT CC 1095, 1097: fruits and accessories of the thing owed; no condition or amount
LEFT OUT CC 1106: no more than that the articles after it limit the damages
LEFT OUT CC 1124: the rights of third acquirers under the Mortgage Act; an input
-/

namespace SpanishLaw.Civil.Breach

open SpanishLaw.Core

/-! ## Default (*mora*) -/

inductive Trade where
  | civil | commercial
  deriving DecidableEq, Repr

/-- When a commercial debt without a term can be claimed. Not for a commercial loan without a day, which has a rule of its own (thirty days after a demand through a notary: `Loan.commercialDueFrom`).
    [CCOM art. 62] «Las obligaciones que no tuvieren término prefijado por las partes o por las disposiciones de este Código, serán exigibles a los diez días después de contraídas, si sólo produjeren acción ordinaria, y al día inmediato, si llevaren
    aparejada ejecución.»
    [CCOM art. 61] «No se reconocerán términos de gracia, cortesía u otros, que bajo cualquier denominación, difieran el cumplimiento de las obligaciones mercantiles, sino los que las partes hubieren prefijado en el contrato, o se apoyaren en una
    disposición terminante de Derecho.» -/
def commercialDueWithoutTerm (contracted : Date) (enforceableTitle : Bool) : Date := contracted.addDays (if enforceableTitle then 1 else 10)

/-- What matters for the default of a debtor. Payments between businesses, and between them and the administration, have a law of their own that needs no notice (`LatePayment`). -/
structure DefaultFacts where
  trade : Trade
  /-- Last day for performance, fixed by the contract or by law. -/
  dueDay : Option Date
  /-- The obligation or the law says that the debtor is in default without notice, or the time was decisive for the obligation (art. 1100, 1.º and 2.º). The day itself goes into `dueDay`; without a day this has no effect. -/
  noNoticeNeeded : Bool
  /-- Demand in court or out of it, in any form. -/
  demanded : Option Date
  /-- Demand in court, or protest notified through a judge, notary or other public official. -/
  formalDemand : Option Date
  /-- In reciprocal obligations: the creditor has not performed and is not ready to perform duly what falls to him. -/
  creditorWithholds : Bool
  deriving DecidableEq, Repr

/-- First day of default, `none` while there is none. Reading adopted: a demand made before the debt is due counts from the day after it.
    [CC art. 1100] «Incurren en mora los obligados a entregar o a hacer alguna cosa desde que el acreedor les exija judicial o extrajudicialmente el cumplimiento de su obligación. No será, sin embargo, necesaria la intimación del acreedor para que la mora exista:
    1.º Cuando la obligación o la ley lo declaren así expresamente. 2.º Cuando de su naturaleza y circunstancias resulte que la designación de la época en que había de entregarse la cosa o hacerse el servicio, fue motivo determinante para establecer la obligación.
    En las obligaciones recíprocas ninguno de los obligados incurre en mora si el otro no cumple o no se allana a cumplir debidamente lo que le incumbe.»
    [CCOM art. 63] «1.º En los contratos que tuvieren día señalado para su cumplimiento, por voluntad de las partes o por la Ley, al día siguiente de su vencimiento. 2.º En los que no lo tengan, desde el día en que el acreedor interpelare judicialmente al deudor, o le
    intimare la protesta de daños y perjuicios hecha contra él ante un Juez, Notario u otro oficial público autorizado para admitirla.» Reading adopted: the rule on reciprocal obligations holds for commercial contracts too, through [CCOM art. 50] «se regirán, en todo lo que no
    se halle expresamente establecido en este Código o en las Leyes especiales, por las reglas generales del Derecho común». Another reading: [CC art. 1100] «Desde que uno de los obligados cumple su obligación, empieza la mora para el otro.» would make the
    demand needless in every reciprocal contract; not adopted, since it would take the first paragraph away from them. -/
def defaultFrom (f : DefaultFacts) : Option Date :=
  if f.creditorWithholds then none
  else match f.trade, f.dueDay with
    | .commercial, some d => some (d.addDays 1)
    | .commercial, none => f.formalDemand
    | .civil, some d =>
        if f.noNoticeNeeded then some (d.addDays 1)
        else f.demanded.map (fun x => Date.max x (d.addDays 1))
    | .civil, none => f.demanded

/-- The other party's own breach protects the debtor in every case. -/
theorem no_default_while_creditor_withholds (f : DefaultFacts) (h : f.creditorWithholds = true) : defaultFrom f = none := by simp [defaultFrom, h]

/-- The same contract with the same day of payment and no reminder: between merchants the default begins by itself, under the Civil Code never. -/
theorem merchant_needs_no_reminder (d : Date) (g : Option Date) :
    defaultFrom ⟨.commercial, some d, false, none, g, false⟩ = some (d.addDays 1) ∧ defaultFrom ⟨.civil, some d, false, none, g, false⟩ = none := ⟨rfl, rfl⟩

/-- Without a day it is the reverse: a letter is enough under the Civil Code and not under the Code of Commerce. -/
theorem merchant_letter_is_not_enough (x : Date) :
    defaultFrom ⟨.civil, none, false, some x, none, false⟩ = some x ∧ defaultFrom ⟨.commercial, none, false, some x, none, false⟩ = none := ⟨rfl, rfl⟩

theorem default_example :
    defaultFrom ⟨.commercial, some ⟨2026, 6, 30⟩, false, none, none, false⟩ = some ⟨2026, 7, 1⟩ ∧
    defaultFrom ⟨.civil, some ⟨2026, 6, 30⟩, false, some ⟨2026, 8, 3⟩, none, false⟩ = some ⟨2026, 8, 3⟩ := by decide

/-! ## Making the debtor perform -/

inductive Duty where
  | giveSpecificThing | giveByKind | do_ | notToDo
  deriving DecidableEq, Repr

inductive Remedy where
  /-- The debtor is forced to hand over the thing. -/
  | compelDelivery
  | performedAtHisCost
  /-- What was done wrongly or against the prohibition is undone at his cost. -/
  | undoneAtHisCost
  deriving DecidableEq, Repr

/-- `badlyDone`: done against the terms of the obligation.
    [CC art. 1096] «Cuando lo que deba entregarse sea una cosa determinada, el acreedor, independientemente del derecho que le otorga el artículo 1.101, puede compeler al deudor a que realice la entrega. Si la cosa fuere indeterminada o genérica, podrá pedir que se cumpla la
    obligación a expensas del deudor.»
    [CC art. 1098] «Si el obligado a hacer alguna cosa no la hiciere, se mandará ejecutar a su costa. Esto mismo se observará si la hiciere contraviniendo al tenor de la obligación. Además podrá decretarse que se deshaga lo mal hecho.»
    [CC art. 1099] «Lo dispuesto en el párrafo segundo del artículo anterior se observará también cuando la obligación consista en no hacer y el deudor ejecutare lo que le había sido prohibido.» -/
def remedies (d : Duty) (badlyDone : Bool) : List Remedy :=
  match d with
  | .giveSpecificThing => [.compelDelivery]
  | .giveByKind => [.performedAtHisCost]
  | .do_ => if badlyDone then [.performedAtHisCost, .undoneAtHisCost] else [.performedAtHisCost]
  | .notToDo => [.undoneAtHisCost]

/-! ## Liability -/

/-- Care owed. [CC art. 1094] «El obligado a dar alguna cosa lo está también a conservarla con la diligencia propia de un buen padre de familia.»
    [CC art. 1104] «La culpa o negligencia del deudor consiste en la omisión de aquella diligencia que exija la naturaleza de la obligación y corresponda a las circunstancias de las personas, del tiempo y del lugar. Cuando la obligación no exprese la diligencia que ha de
    prestarse en su cumplimiento, se exigirá la que correspondería a un buen padre de familia.» -/
inductive Care where
  | asStated | goodHouseholder
  deriving DecidableEq, Repr

def careOwed (statedInObligation : Bool) : Care := if statedInObligation then .asStated else .goodHouseholder

/-- Why performance failed. -/
structure Failure where
  fault : Fault
  /-- An event that could not be foreseen, or foreseen could not be avoided. -/
  chanceEvent : Bool
  /-- Then the debtor answers for chance all the same: the law or the obligation says so, he was in default, or he had promised the same thing to several. -/
  bearsChance : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1101] «Quedan sujetos a la indemnización de los daños y perjuicios causados los que en el cumplimiento de sus obligaciones incurrieren en dolo, negligencia o morosidad, y los que de cualquier modo contravinieren al tenor de aquéllas.»
    [CC art. 1105] «Fuera de los casos expresamente mencionados en la ley, y de los en que así lo declare la obligación, nadie responderá de aquellos sucesos que no hubieran podido preverse, o que, previstos, fueran inevitables.»
    [CC art. 1096] «Si el obligado se constituye en mora, o se halla comprometido a entregar una misma cosa a dos o más personas diversas, serán de su cuenta los casos fortuitos hasta que se realice la entrega.»
    Reading adopted: a contravention without fault and without a chance event makes liable, by the last words of art. 1101. -/
def liable (f : Failure) : Bool := f.fault != .none || !f.chanceEvent || f.bearsChance

/-- Pure chance is the only excuse, and the debtor in default has lost it. -/
theorem excuse_iff (f : Failure) : liable f = false ↔ f.fault = .none ∧ f.chanceEvent = true ∧ f.bearsChance = false := by
  obtain ⟨a, b, c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

/-- A clause that gives up the action for liability before or after. It asks how far the general rules strike it down; consumer law and special laws can go further.
    [CC art. 1102] «La responsabilidad procedente del dolo es exigible en todas las obligaciones. La renuncia de la acción para hacerla efectiva es nula.»
    [CC art. 1103] «La responsabilidad que proceda de negligencia es igualmente exigible en el cumplimiento de toda clase de obligaciones; pero podrá moderarse por los Tribunales según los casos.» -/
def waiverVoid (f : Fault) : Bool := f == .intent

/-- Whether a court may lower the damages. -/
def courtMayModerate (f : Fault) : Bool := f == .slight || f == .gross

/-- The two rules exclude each other: what cannot be waived cannot be moderated. The text draws the line at intent and does not name gross negligence, so a waiver for it is not void by art. 1102. -/
theorem waiver_and_moderation (f : Fault) : ¬ (waiverVoid f = true ∧ courtMayModerate f = true) := by cases f <;> decide

theorem gross_negligence_waiver : waiverVoid .gross = false ∧ waiverVoid .intent = true := by decide

/-- One item of loss. -/
structure Loss where
  suffered : NatCents
  /-- Gain that the creditor failed to make. -/
  gainMissed : NatCents
  /-- Foreseen or foreseeable when the obligation was made. -/
  foreseeable : Bool
  /-- Necessary consequence of the non-performance. -/
  necessary : Bool
  /-- Known to derive from the non-performance. -/
  derives : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1106] «La indemnización de daños y perjuicios comprende, no sólo el valor de la pérdida que haya sufrido, sino también el de la ganancia que haya dejado de obtener el acreedor» -/
def Loss.value (l : Loss) : NatCents := l.suffered + l.gainMissed

/-- [CC art. 1107] «Los daños y perjuicios de que responde el deudor de buena fe son los previstos o que se hayan podido prever al tiempo de constituirse la obligación y que sean consecuencia necesaria de su falta de cumplimiento. En caso de dolo responderá el deudor de todos los que
    conocidamente se deriven de la falta de cumplimiento de la obligación.» -/
def Loss.counts (l : Loss) (f : Fault) : Bool := l.derives && (f == .intent || (l.foreseeable && l.necessary))

def damages (f : Fault) : List Loss → NatCents
  | [] => 0
  | l :: ls => (if l.counts f then l.value else 0) + damages f ls

/-- Intent never costs less, whatever the losses. -/
theorem intent_never_cheaper (f : Fault) (ls : List Loss) : damages f ls ≤ damages .intent ls := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
      refine Nat.add_le_add ?_ ih
      by_cases h : l.counts f = true
      · have : l.counts .intent = true := by
          simp only [Loss.counts, Bool.and_eq_true] at h ⊢; exact ⟨h.1, by simp⟩
        simp [h, this]
      · simp [h]

/-- A late machine: 2 000 euros of repairs and 5 000 of lost sales that anybody could foresee, and 40 000 from a contract of which the seller knew nothing. -/
theorem foreseeability_example :
    let ls := [⟨euros 2000, euros 5000, true, true, true⟩, ⟨0, euros 40000, false, true, true⟩]
    damages .slight ls = euros 7000 ∧ damages .intent ls = euros 47000 := by decide

/-! ## Receipts, claims of the debtor, assignment -/

/-- What a receipt without reservation ends. [CC art. 1110] «El recibo del capital por el acreedor, sin reserva alguna respecto a los intereses, extingue la obligación del deudor en cuanto a éstos. El recibo del último plazo de un débito, cuando el acreedor tampoco hiciere reservas, extinguirá la
    obligación en cuanto a los plazos anteriores.» -/
inductive Receipt where
  | capital | lastInstalment
  deriving DecidableEq, Repr

inductive Ended where
  | interest | earlierInstalments
  deriving DecidableEq, Repr

def receiptEnds (r : Receipt) (reservation : Bool) : Option Ended :=
  if reservation then none else match r with
    | .capital => some .interest
    | .lastInstalment => some .earlierInstalments

/-- What creditors can do once the goods of the debtor are used up. [CC art. 1111] «Los acreedores, después de haber perseguido los bienes de que esté en posesión el deudor para realizar cuanto se les debe, pueden ejercitar todos los derechos y acciones de éste con el mismo fin, exceptuando los que
    sean inherentes a su persona; pueden también impugnar los actos que el deudor haya realizado en fraude de su derecho.» -/
def creditorMayExercise (goodsPursuedFirst inherentToPerson : Bool) : Bool := goodsPursuedFirst && !inherentToPerson

/-- [CC art. 1112] «Todos los derechos adquiridos en virtud de una obligación son transmisibles con sujeción a las leyes, si no se hubiese pactado lo contrario.» -/
def rightTransferable (forbiddenByLaw agreedOtherwise : Bool) : Bool := !forbiddenByLaw && !agreedOtherwise

/-! ## Resolution -/

inductive Choice where
  | performance | resolution
  deriving DecidableEq, Repr

structure ResolutionFacts where
  reciprocal : Bool
  /-- The other party did not do what fell to him; how serious a breach must be is for the court. -/
  breach : Finding
  chosenBefore : Option Choice
  performanceImpossible : Bool
  /-- Just grounds for which the court sets a further term. -/
  groundsForTerm : Finding
  /-- Sale of an immovable for unpaid price: the buyer has been called upon in court or by a notary to resolve. `none` for any other contract. -/
  immovableSaleDemand : Option Bool
  deriving DecidableEq, Repr

/-- Whether the resolution is granted now, `none` while an assessment is missing.
    [CC art. 1124] «La facultad de resolver las obligaciones se entiende implícita en las recíprocas, para el caso de que uno de los obligados no cumpliere lo que le incumbe. El perjudicado podrá escoger entre exigir el cumplimiento o la resolución de la obligación, con el resarcimiento de daños y abono de
    intereses en ambos casos. También podrá pedir la resolución, aun después de haber optado por el cumplimiento, cuando éste resultare imposible. El Tribunal decretará la resolución que se reclame, a no haber causas justificadas que le autoricen para señalar plazo.»
    For land and buildings: [CC art. 1504] «el comprador podrá pagar, aun después de expirado el término, ínterin no haya sido requerido judicialmente o por acta notarial. Hecho el requerimiento, el Juez no podrá concederle nuevo término.»
    A clause of the contract on resolution is governed by art. 1255 and is not this rule. -/
def resolution (r : ResolutionFacts) : Option Bool :=
  if !r.reciprocal || (r.chosenBefore == some .performance && !r.performanceImpossible) || r.immovableSaleDemand == some false then some false
  else match r.breach with
    | .denied => some false
    | .unassessed => none
    | .established =>
        if r.immovableSaleDemand == some true then some true
        else r.groundsForTerm.decide false true

/-- Who chose performance is bound by the choice until performance becomes impossible; the other way round the text gives no return. -/
theorem choice_binds (r : ResolutionFacts) (h : r.chosenBefore = some .performance) (p : r.performanceImpossible = false) : resolution r = some false := by
  simp [resolution, h, p]

/-- For a sold flat a letter by e-mail resolves nothing, however long the price is overdue; after the notarial demand no judge can give more time. -/
theorem immovable_sale (b g : Finding) (c : Option Choice) :
    resolution ⟨true, b, c, false, g, some false⟩ = some false ∧ resolution ⟨true, .established, none, false, g, some true⟩ = some true := by
  constructor
  · simp [resolution]
  · simp [resolution]

/-- Damages come with either choice. -/
def damagesWith (_c : Choice) (loss : NatCents) : NatCents := loss

/-- Third persons who hold the thing. [CC art. 1124] «Esto se entiende sin perjuicio de los derechos de terceros adquirentes, con arreglo a los artículos 1.295 y 1.298 y a las disposiciones de la Ley Hipotecaria.» -/
def thingComesBack (heldByThirdInGoodFaith : Bool) : Bool := !heldByThirdInGoodFaith

/-! ## Penalty clauses -/

structure Penalty where
  amount : NatCents
  /-- Agreed that damages are due besides the penalty. -/
  damagesBesides : Bool
  /-- Expressly reserved: the debtor may pay instead of performing. -/
  debtorMayBuyOut : Bool
  /-- Clearly granted: the creditor may ask for performance and penalty together. -/
  cumulativeWithPerformance : Bool
  deriving DecidableEq, Repr

/-- What is owed for a breach that caused `loss` when the penalty is due.
    [CC art. 1152] «En las obligaciones con cláusula penal, la pena sustituirá a la indemnización de daños y el abono de intereses en caso de falta de cumplimiento, si otra cosa no se hubiere pactado. Sólo podrá hacerse efectiva la pena cuando ésta fuere exigible conforme a las disposiciones del presente
    Código.» -/
def owedForBreach (p : Penalty) (loss : NatCents) : NatCents := if p.damagesBesides then p.amount + loss else p.amount

/-- Without other agreement the penalty is owed whole even if nobody lost anything, and nothing more even if the loss is greater. -/
theorem penalty_replaces_damages (p : Penalty) (h : p.damagesBesides = false) (a b : NatCents) : owedForBreach p a = owedForBreach p b := by simp [owedForBreach, h]

/-- What the parties can do with the penalty.
    [CC art. 1153] «El deudor no podrá eximirse de cumplir la obligación pagando la pena, sino en el caso de que expresamente le hubiese sido reservado este derecho. Tampoco el acreedor podrá exigir conjuntamente el cumplimiento de la obligación y la satisfacción de la pena, sin que esta facultad le haya sido
    claramente otorgada.»
    [CCOM art. 56] «la parte perjudicada podrá exigir el cumplimiento del contrato por los medios de derecho o la pena prescrita; pero utilizando una de estas dos acciones quedará extinguida la otra, a no mediar pacto en contrario» -/
def creditorMayAskBoth (p : Penalty) : Bool := p.cumulativeWithPerformance
def debtorMayPayInstead (p : Penalty) : Bool := p.debtorMayBuyOut

/-- Whether the creditor who has already taken one road can still take the other. In a commercial contract the first claim ends the second; the Civil Code forbids only to ask for both together and does not speak of one after the other: `none`. -/
def mayStillSwitch (t : Trade) (p : Penalty) : Option Bool :=
  if p.cumulativeWithPerformance then some true
  else match t with
    | .commercial => some false
    | .civil => none

theorem merchant_chooses_once (a : NatCents) (d b : Bool) :
    mayStillSwitch .commercial ⟨a, d, b, false⟩ = some false ∧ mayStillSwitch .civil ⟨a, d, b, false⟩ = none := ⟨rfl, rfl⟩

inductive Performed where
  | nothing | inPartOrIrregularly | whole
  deriving DecidableEq, Repr

/-- Whether the judge has to lower the penalty by equity. [CC art. 1154] «El Juez modificará equitativamente la pena cuando la obligación principal hubiera sido en parte o irregularmente cumplida por el deudor.» -/
def judgeLowersPenalty : Performed → Bool
  | .inPartOrIrregularly => true
  | _ => false

/-- FINDING: art. 1154 asks what the debtor did, not how large the penalty is. A moderate penalty is lowered for who performed in part; for a total breach the article gives no power at all, even over a penalty of many times the loss. -/
theorem excessive_penalty_for_total_breach (p : Penalty) (loss : NatCents) (h : p.damagesBesides = false) :
    judgeLowersPenalty .nothing = false ∧ owedForBreach p loss = p.amount := ⟨rfl, by simp [owedForBreach, h]⟩

/-- [CC art. 1155] «La nulidad de la cláusula penal no lleva consigo la de la obligación principal. La nulidad de la obligación principal lleva consigo la de la cláusula penal.» First component: the principal obligation; second: the penalty clause. -/
def validity (principalValid clauseValid : Bool) : Bool × Bool := (principalValid, principalValid && clauseValid)

theorem void_penalty_leaves_the_debt : validity true false = (true, false) ∧ ∀ c, validity false c = (false, false) := ⟨rfl, fun _ => rfl⟩

end SpanishLaw.Civil.Breach
