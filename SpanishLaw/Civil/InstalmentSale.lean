import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms

/-!
# Sale of movables by instalments

Ley 28/1998: which sales it governs, written form and contents with what follows from an omission, withdrawal, early payment, default
of the buyer and the settlement after it, entry in the register, demand before enforcement. A contract that is also a consumer credit is
governed by the act on consumer credit (today Ley 16/2011, from 25 January 2027 the Real Decreto-ley 44/2026); this act then only fills gaps.

COVERS L:1998:28 1-16
LEFT OUT L:1998:28 4: kinds of loan that finance the sale
LEFT OUT L:1998:28 7: the items whose omission has no effect of its own are not listed
LEFT OUT L:1998:28 11: power of the court to set new terms for just cause; assessed by the court
LEFT OUT L:1998:28 13: advertising
LEFT OUT L:1998:28 15: presumptions of the register and its effect on attachments
LEFT OUT L:1998:28 16: certificate of the balance, auction, rank of the creditor, possessor other than the buyer
-/

namespace SpanishLaw.Civil.InstalmentSale

open SpanishLaw.Core

/-! ## Scope -/

structure Contract where
  /-- A corporeal movable that is not consumed by use and can be told by its serial number or a distinctive mark. -/
  identifiableMovable : Bool
  concluded : Date
  /-- Day on which the last part of the price is due. -/
  lastPayment : Date
  /-- Bought to be sold again to the public. -/
  forResale : Bool
  /-- Occasional and without intent of profit. -/
  occasionalNonProfit : Bool
  /-- Secured by a mortgage or a pledge without transfer on the thing. -/
  chattelMortgage : Bool
  /-- *Arrendamiento financiero*. -/
  financialLease : Bool
  /-- Below the amount that a regulation may set. -/
  belowRegulatoryAmount : Bool
  deriving DecidableEq, Repr

/-- [L:1998:28 art. 1] «contratos de venta a plazos de bienes muebles corporales no consumibles e identificables, de los contratos de préstamo
    destinados a facilitar su adquisición»
    [L:1998:28 art. 3] «ésta se obliga a pagar por ella un precio cierto de forma total o parcialmente aplazada en tiempo superior a tres meses desde la
    perfección del mismo. También se entenderán comprendidos en esta Ley los actos o contratos, cualquiera que sea su forma jurídica o la
    denominación que las partes les asignen, mediante las cuales las partes se propongan conseguir los mismos fines económicos que con la
    venta a plazos.»
    [L:1998:28 art. 5] «1. Las compraventas a plazos de bienes muebles que, con o sin ulterior transformación o manipulación, se destinen a la reventa al
    público y los préstamos cuya finalidad sea financiar tales operaciones. 2. Las ventas y préstamos ocasionales efectuados sin finalidad de
    lucro. 3. Los préstamos y ventas garantizados con hipoteca o prenda sin desplazamiento sobre los bienes objeto del contrato. 4. Aquellos
    contratos de venta a plazos o préstamos para su financiación cuya cuantía sea inferior a la que se determine reglamentariamente. 5. Los
    contratos de arrendamiento financiero.» -/
def Contract.governed (c : Contract) : Bool :=
  c.identifiableMovable && decide (c.concluded.addMonths 3 < c.lastPayment) &&
    !(c.forResale || c.occasionalNonProfit || c.chattelMortgage || c.financialLease || c.belowRegulatoryAmount)

/-- Three months to the day are not enough. -/
theorem three_months_exactly_fall_outside (c : Contract) (h : c.lastPayment = c.concluded.addMonths 3) : c.governed = false := by
  have : ¬ c.concluded.addMonths 3 < c.concluded.addMonths 3 := by
    intro x
    have y : (c.concluded.addMonths 3).toEpochDays < (c.concluded.addMonths 3).toEpochDays := x
    omega
  simp [Contract.governed, h, this]

inductive Act where
  | instalmentSaleAct
  | consumerCreditAct
  deriving DecidableEq, Repr

/-- The act that is asked first. [L:1998:28 art. 2] «Los contratos sujetos a esta Ley que también se encuentren incluidos en el ámbito de aplicación de la Ley
    de Contratos de Crédito al Consumo se regirán por los preceptos de esta última. La presente Ley se aplicará con carácter supletorio a los
    contratos a que se refiere el párrafo anterior.» -/
def firstAct (alsoConsumerCredit : Bool) : Act := if alsoConsumerCredit then .consumerCreditAct else .instalmentSaleAct

/-- The parties cannot depart from the act. [L:1998:28 art. 14] «Se tendrán por no puestos los pactos, cláusulas y condiciones de los contratos regulados en la
    presente Ley que fuesen contrarios a sus preceptos o se dirijan a eludir su cumplimiento.» -/
def clauseStands (contraryToAct : Bool) : Bool := !contraryToAct

/-! ## Form and contents -/

/-- [L:1998:28 art. 6] «Para la validez de los contratos sometidos a la presente Ley será preciso que consten por escrito.» «La eficacia de los contratos de
    venta a plazos en los que se establezca expresamente que la operación incluye la obtención de un crédito de financiación quedará condicionada a
    la efectiva obtención de este crédito.» -/
def binding (inWriting dependsOnCredit creditObtained : Bool) : Bool := inWriting && (!dependsOnCredit || creditObtained)

/-- Clauses that art. 6 strikes out. [L:1998:28 art. 6] «Será nulo el pacto incluido en el contrato por el que se obligue al comprador a un pago al contado o a
    otras fórmulas de pago para el caso de que no se obtenga el crédito de financiación previsto. Se tendrán por no puestas las cláusulas en las que
    el vendedor exija que el crédito para su financiación únicamente pueda ser otorgado por un determinado concedente.» -/
inductive CreditClause where
  | payAnotherWayIfNoCredit | onlyThisLender | other
  deriving DecidableEq, Repr

def CreditClause.stands : CreditClause → Bool
  | .other => true
  | _ => false

/-- What the contract fails to state. -/
inductive Omission where
  /-- Cash price, first payment, part deferred, capital of the loan (number 4), or the table of payments (number 5). -/
  | priceOrPayments
  /-- The interest rate or the annual percentage rate (numbers 6 and 7). -/
  | interestRate
  /-- The list of the elements of the total cost (number 8). Then no security can be asked of the buyer or renewed either. -/
  | costList
  /-- Any other item. -/
  | other
  deriving DecidableEq, Repr

/-- What the buyer still owes besides the cash price. -/
inductive Extra where
  | nothing
  | legalInterest
  /-- All that was agreed, except costs that are not in the contract. -/
  | agreedWithoutHiddenCosts
  | asAgreed
  deriving DecidableEq, Repr

/-- The effect of an omission that the buyer did not cause. `courtReduces`: he proved a harm and the court reduced his duty.
    [L:1998:28 art. 8] «La omisión de alguna de las circunstancias imperativas señaladas en los números4y5delartículo anterior, que no fuere imputable a la
    voluntad del comprador o prestatario, reducirá la obligación de éstos a pagar exclusivamente el importe del precio al contado o el nominal del
    crédito, con derecho a satisfacerlo en los plazos convenidos, exento de todo recargo por cualquier concepto.» «La omisión de las
    circunstancias señaladas en los números6y7delartículo anterior reducirá la obligación del comprador a abonar el interés legal en los plazos
    convenidos.» «no será exigible al comprador el abono de los gastos no citados en el contrato, ni la constitución o renovación de garantía
    alguna» If the items 6 to 8 are stated wrongly, the court grades these effects: [L:1998:28 art. 8] «En el caso de que los contenidos a que se refieren los dos
    apartados anteriores sean inexactos, se modularán, en función del perjuicio que debido a tal inexactitud sufra el comprador, las consecuencias previstas
    para su omisión.» If the dates of payment are missing or wrong, he pays at the end only: [L:1998:28 art. 8] «En el caso de omisión o inexactitud de los plazos,
    dicho pago no podrá ser exigido al comprador antes de la finalización del contrato.» [L:1998:28 art. 8] «La omisión o expresión inexacta de las demás circunstancias del artículo anterior podrá reducir la obligación del comprador a pagar
    exclusivamente el importe del precio al contado o, en su caso, del nominal del préstamo. Esta reducción deberá ser acordada por el Juez si
    el comprador justifica que ha sido perjudicado.» -/
def effectOf (o : Omission) (courtReduces : Bool) : Extra :=
  match o with
  | .priceOrPayments => .nothing
  | .interestRate => .legalInterest
  | .costList => .agreedWithoutHiddenCosts
  | .other => if courtReduces then .nothing else .asAgreed

/-! ## Withdrawal and early payment -/

structure Withdrawal where
  /-- The buyer is a consumer; the article gives the right to nobody else. -/
  consumer : Bool
  /-- Used only to look at it or try it. -/
  onlyTried : Bool
  /-- Given back within the term, in place, form and state as received and free of cost for the seller. -/
  returnedInTime : Bool
  /-- Agreed compensation for depreciation paid, if one was agreed. -/
  compensationPaid : Bool
  /-- Loan of the financier repaid as agreed, if there was one. -/
  loanRepaid : Bool
  noticeWithProof : Bool
  noticeOn : Date
  deriving DecidableEq, Repr

/-- Whether the withdrawal is good. `motorVehicle`: one that can be registered (*matriculación*). `working`: which days are working days, for the act does not say.
    [L:1998:28 art. 9] «El consumidor podrá desistir del contrato dentro de los siete días hábiles siguientes a la entrega del bien, comunicándolo mediante
    carta certificada u otro medio fehaciente al vendedor y, en su caso, al financiador, siempre que se cumplan todos los requisitos
    siguientes: a) No haber usado del bien vendido más que a efectos de simple examen o prueba. b) Devolverlo, dentro del plazo señalado
    anteriormente, en el lugar, forma y estado en que lo recibió y libre de todo gasto para el vendedor.»
    «Este derecho será irrenunciable» «En caso de adquisición de vehículos de motor susceptibles de matriculación podrá excluirse mediante pacto el derecho
    de desistimiento» -/
def Withdrawal.good (w : Withdrawal) (working : Date → Bool) (delivery : Date) (motorVehicle excludedByPact : Bool) : Bool :=
  w.consumer && !(motorVehicle && excludedByPact) && w.onlyTried && w.returnedInTime && w.compensationPaid && w.loanRepaid && w.noticeWithProof &&
    decide (w.noticeOn ≤ countDays working 80 7 delivery)

/-- A clause that excludes the withdrawal matters only for motor vehicles. -/
theorem exclusion_only_for_vehicles (w : Withdrawal) (f : Date → Bool) (d : Date) :
    w.good f d false true = w.good f d false false := by simp [Withdrawal.good]

/-- The most that can be agreed for depreciation. [L:1998:28 art. 9] «Dicha indemnización no podrá ser superior a la quinta parte del precio de venta al
    contado.» -/
def maxDepreciation (cashPrice : NatCents) : NatCents := cashPrice / 5

/-- The most that can be charged for paying early; `repaid`: the part of the deferred price or of the capital that is paid ahead of time. [L:1998:28 art. 9] «no podrá exceder del 1,5 por 100 del precio aplazado o del capital reembolsado
    anticipadamente en los contratos con tipo de interés variable y del 3 por 100 en los contratos con tipo de interés fijo»
    «No obstante, en cualquier momento de vigencia del contrato, el comprador podrá pagar anticipadamente, de forma total o parcial, el precio pendiente de
    pago o reembolsar anticipadamente el préstamo obtenido» Nothing is due if nothing was agreed, and «sin que en ningún caso puedan exigírsele intereses no devengados». -/
def earlyPaymentCharge (agreed : Option NatCents) (repaid : NatCents) (fixedRate : Bool) : NatCents :=
  match agreed with
  | none => 0
  | some a => min a (applyBpsFloor repaid (if fixedRate then 300 else 150))

theorem early_payment_capped (a : Option NatCents) (r : NatCents) (f : Bool) : earlyPaymentCharge a r f ≤ applyBpsFloor r 300 := by
  unfold earlyPaymentCharge
  cases a with
  | none => exact Nat.zero_le _
  | some x =>
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    cases f
    · exact applyBpsFloor_mono_rate r (by decide)
    · exact Nat.le_refl _

/-- Whether a part payment ahead of time must be accepted. [L:1998:28 art. 9] «Salvo pacto, los pagos parciales anticipados no podrán ser inferiores al 20 por 100 del
    precio.» -/
def partialPaymentAccepted (agreedMinimum : Option NatCents) (price payment : NatCents) : Prop :=
  match agreedMinimum with
  | some m => m ≤ payment
  | none => price ≤ 5 * payment

/-! ## Default of the buyer -/

/-- Whether the seller may ask for all the instalments or for the end of the contract. `missed`: instalments not paid; `lastMissed`: one of them
    is the last. [L:1998:28 art. 10] «Si el comprador demora el pago de dos plazos o del último de ellos, el vendedor, sin perjuicio de lo que dispone el
    artículo siguiente, podrá optar entre exigir el pago de todos los plazos pendientes de abono o la resolución del contrato.»
    The financier can only ask for the instalments: «La falta de pago de dos plazos o del último de ellos dará derecho al tercero que hubiere financiado la
    adquisición en los términos del artículo 4 para exigir el abono de la totalidad de los plazos que estuvieren pendientes, sin perjuicio de los
    derechos que le correspondan como cesionario del vendedor» -/
def sellerMayAct (missed : Nat) (lastMissed : Bool) : Bool := decide (2 ≤ missed) || lastMissed

/-- A clause that lets the seller act after one missed instalment is struck out by art. 14. -/
theorem one_instalment_is_not_enough : sellerMayAct 1 false = false ∧ sellerMayAct 1 true = true ∧ clauseStands true = false := by decide

structure Account where
  cashPrice : NatCents
  /-- First payment, 0 if there was none. -/
  down : NatCents
  /-- Instalments that fell due before the end of the contract. -/
  matured : NatCents
  /-- Instalments that the buyer paid. -/
  paid : NatCents
  /-- Compensation for deterioration of the thing. -/
  deterioration : NatCents
  deriving DecidableEq, Repr

/-- The seller's sum for the loss of commercial value. [L:1998:28 art. 10] «A una cantidad igual al desembolso inicial, si existiera, por la depreciación comercial del
    objeto. Cuando no exista el desembolso inicial, o éste sea superior a la quinta parte del precio de venta al contado, la deducción se reducirá a
    esta última.» -/
def Account.depreciation (a : Account) : NatCents :=
  if a.down = 0 ∨ a.cashPrice / 5 < a.down then a.cashPrice / 5 else a.down

/-- What the seller may keep after the end of the contract. [L:1998:28 art. 10] «Al 10 por 100 de los plazos vencidos en concepto de indemnización por la tenencia de las
    cosas por el comprador.» «Por el deterioro de la cosa vendida, si lo hubiere, podrá exigir el vendedor, además, la indemnización que en derecho
    proceda.» -/
def Account.kept (a : Account) : NatCents := a.matured / 10 + a.depreciation + a.deterioration

/-- What goes back to the buyer with the thing returned; below zero he owes it.
    [L:1998:28 art. 10] «las partes deberán restituirse recíprocamente las prestaciones realizadas» -/
def Account.backToBuyer (a : Account) : Int := (a.down : Int) + a.paid - a.kept

/-- The depreciation never exceeds one fifth of the cash price. -/
theorem depreciation_capped (a : Account) : a.depreciation ≤ a.cashPrice / 5 := by
  unfold Account.depreciation
  split
  · exact Nat.le_refl _
  · next h => exact Nat.le_of_not_lt (fun x => h (Or.inr x))

/-- FINDING: a cliff at a first payment of nothing. Without a first payment the seller deducts one fifth of the cash price, with one of a cent only
    that cent. This rests on the letter: the text gives the fifth for want of a first payment and as a ceiling above it, and nothing in between. -/
theorem first_cent_saves_a_fifth (p m q d : NatCents) (h : 1 ≤ p / 5) :
    (⟨p, 0, m, q, d⟩ : Account).depreciation = p / 5 ∧ (⟨p, 1, m, q, d⟩ : Account).depreciation = 1 := by
  have : ¬ p / 5 < 1 := Nat.not_lt.mpr h
  simp [Account.depreciation, this]

/-- A car of 20 000 euros without a first payment, ten instalments of 400 due and eight paid: the buyer still owes 1200 euros. With a first
    payment of 100 euros he would get 2 800 back, the 100 being kept. -/
theorem settlement_example :
    (⟨euros 20000, 0, euros 4000, euros 3200, 0⟩ : Account).backToBuyer = -(euros 1200 : Int) ∧
    (⟨euros 20000, euros 100, euros 4000, euros 3200, 0⟩ : Account).backToBuyer = (euros 2800 : Int) := by decide

/-! ## Register and demand -/

/-- Whether a reserved title or a ban on disposal counts against others. [L:1998:28 art. 15] «Para que sean oponibles frente a terceros las reservas de dominio o las
    prohibiciones de disponer que se inserten en los contratos sujetos a la presente Ley, será necesaria su inscripción en el Registro» -/
def reservedTitleAgainstOthers (agreed registered : Bool) : Bool := agreed && registered

/-- Last day to pay or to hand over the thing after the demand by a notary, before enforcement on the thing itself. That way is open only for a
    registered contract on the official form. [L:1998:28 art. 16] «El deudor, dentro de los tres días hábiles siguientes a aquel en que sea requerido, deberá pagar
    la cantidad exigida o entregar la posesión de los bienes al acreedor»
    «En caso de incumplimiento de un contrato inscrito en el Registro de Venta a Plazos de Bienes Muebles y formalizado en el modelo oficial establecido al
    efecto, el acreedor podrá dirigirse directa y exclusivamente contra los bienes adquiridos a plazos» -/
def demandEnds (working : Date → Bool) (demanded : Date) (registered officialForm : Bool) : Option Date :=
  if registered && officialForm then some (countDays working 60 3 demanded) else none

/-- Demanded on Thursday 30 April 2026, before a holiday and a weekend: the three working days end on Wednesday 6 May. -/
theorem demand_example : demandEnds Place.plain.adminDay ⟨2026, 4, 30⟩ true true = some ⟨2026, 5, 6⟩ := by decide

end SpanishLaw.Civil.InstalmentSale
