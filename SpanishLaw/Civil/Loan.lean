import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Loan for use and loan of money

Use of a thing for nothing (*comodato*), loan of money and of other fungible things (*préstamo, mutuo*), and the commercial loan. Usury and the legal rate of interest are in `Interest.lean`, credit to consumers and mortgage credit in their own modules:
their rules come before these.

COVERS CC 1740-1757, 1109, 1110
COVERS CCOM 311-324
LEFT OUT CC 1754: fungible things and metal, value of the currency
LEFT OUT CC 1757: pawnshops, which have regulations of their own
LEFT OUT CC 1109: savings banks
LEFT OUT CCOM 312: loans of securities and of goods
LEFT OUT CCOM 316: loans of securities and of goods
LEFT OUT CCOM 320, 321: contents of the document on pledged securities
-/

namespace SpanishLaw.Civil.Loan

open SpanishLaw.Core

/-! ## Which contract -/

inductive Kind where
  | loanForUse | loanOfMoneyOrFungible
  /-- Use against pay: not a loan for use but a hire. -/
  | notALoanForUse
  deriving DecidableEq, Repr

/-- [CC art. 1740] «Por el contrato de préstamo, una de las partes entrega a la otra, o alguna cosa no fungible para que use de ella por cierto tiempo y se la devuelva, en cuyo caso se llama comodato, o dinero u otra cosa fungible, con condición de devolver
    otro tanto de la misma especie y calidad, en cuyo caso conserva simplemente el nombre de préstamo. El comodato es esencialmente gratuito. El simple préstamo puede ser gratuito o con pacto de pagar interés.»
    [CC art. 1741] «si interviene algún emolumento que haya de pagar el que adquiere el uso, la convención deja de ser comodato» -/
def classify (fungible payForUse : Bool) : Kind :=
  if fungible then .loanOfMoneyOrFungible else if payForUse then .notALoanForUse else .loanForUse

/-- Who owns the thing during the loan: a borrower of money owns it, a borrower of a car does not. [CC art. 1753] «El que recibe en préstamo dinero u otra cosa fungible, adquiere su propiedad, y está obligado a devolver al acreedor otro tanto de la misma especie y
    calidad.» [CC art. 1741] «El comodante conserva la propiedad de la cosa prestada. El comodatario adquiere el uso de ella, pero no los frutos» -/
def borrowerOwns : Kind → Bool
  | .loanOfMoneyOrFungible => true
  | _ => false

/-! ## Loan for use -/

/-- How a lent thing was lost or damaged. -/
structure Mishap where
  /-- For a thing lost in his hands fault is presumed: [CC art. 1183] «Siempre que la cosa se hubiese perdido en poder del deudor, se presumirá que la pérdida ocurrió por su culpa y no por
      caso fortuito, salvo prueba en contrario, y sin perjuicio de lo dispuesto en el artículo 1.096.» So it is `false` for a loss only if he proves it. A debtor in delay answers for
      chance too (art. 1096). -/
  borrowerAtFault : Bool
  /-- Only the ordinary use wore it. -/
  wearOnly : Bool
  /-- He used it for something else than what it was lent for. -/
  otherUse : Bool
  /-- He kept it longer than agreed. -/
  keptTooLong : Bool
  /-- The thing was lost, not only damaged. -/
  lost : Bool
  /-- It was handed over with a valuation. -/
  valued : Bool
  /-- The contract expressly frees him from that. -/
  expresslyExempt : Bool
  deriving DecidableEq, Repr

/-- Whether the borrower pays. [CC art. 1744] «Si el comodatario destina la cosa a un uso distinto de aquel para que se prestó, o la conserva en su poder por más tiempo del convenido, será responsable de su pérdida, aunque ésta sobrevenga por caso fortuito.»
    [CC art. 1745] «Si la cosa prestada se entregó con tasación y se pierde, aunque sea por caso fortuito, responderá el comodatario del precio, a no haber pacto en que expresamente se le exima de responsabilidad.»
    [CC art. 1746] «El comodatario no responde de los deterioros que sobrevengan a la cosa prestada por el solo efecto del uso y sin culpa suya.» -/
def Mishap.borrowerPays (m : Mishap) : Bool :=
  m.borrowerAtFault || (m.lost && (m.otherUse || m.keptTooLong || (m.valued && !m.expresslyExempt)))

/-- Writing the value of the thing into the paper moves the risk of chance to the borrower. -/
theorem valuation_moves_the_risk :
    (⟨false, false, false, false, true, false, false⟩ : Mishap).borrowerPays = false ∧ (⟨false, false, false, false, true, true, false⟩ : Mishap).borrowerPays = true := by decide

theorem wear_is_the_lenders (v e : Bool) : (⟨false, true, false, false, false, v, e⟩ : Mishap).borrowerPays = false := by cases v <;> cases e <;> rfl

/-- Who bears an expense on the lent thing. [CC art. 1743] «El comodatario está obligado a satisfacer los gastos ordinarios que sean de necesidad para el uso y conservación de la cosa prestada.»
    [CC art. 1751] «El comodante debe abonar los gastos extraordinarios causados durante el contrato para la conservación de la cosa prestada, siempre que el comodatario lo ponga en su conocimiento antes de hacerlos, salvo cuando fueren tan urgentes que no pueda
    esperarse el resultado del aviso sin peligro.» -/
def lenderBearsExpense (extraordinary toldBefore tooUrgentToWait : Bool) : Bool := extraordinary && (toldBefore || tooUrgentToWait)

/-- The borrower can never hold the thing back, not even for expenses that the lender owes him. [CC art. 1747] «El comodatario no puede retener la cosa prestada a pretexto de lo que el comodante le deba, aunque sea por razón de expensas.» -/
def mayRetain (_owed : NatCents) : Bool := false

/-- When the lender may ask for the thing. `useEnds`: day on which the agreed time or use ends; `none`: neither time nor use was agreed, and custom does not say it.
    [CC art. 1749] «El comodante no puede reclamar la cosa prestada sino después de concluido el uso para que la prestó. Sin embargo, si antes de estos plazos tuviere el comodante urgente necesidad de ella, podrá reclamar la restitución.»
    [CC art. 1750] «Si no se pactó la duración del comodato ni el uso a que había de destinarse la cosa prestada, y éste no resulta determinado por la costumbre de la tierra, puede el comodante reclamarla a su voluntad. En caso de duda, incumbe la prueba al
    comodatario.» -/
def mayReclaim (useEnds : Option Date) (urgentNeed : Bool) (on : Date) : Bool :=
  match useEnds with
  | none => true
  | some d => urgentNeed || decide (d < on)

/-- A house lent without a word on time or use can be asked back tomorrow; lent for the studies of a son, only when they end or in urgent need. -/
theorem house_lent (d on : Date) (h : ¬ d < on) : mayReclaim none false on = true ∧ mayReclaim (some d) false on = false ∧ mayReclaim (some d) true on = true := by
  simp [mayReclaim, h]

/-- After the death of the borrower his heirs keep the use, unless the loan was made with him in mind. [CC art. 1742] «Las obligaciones y derechos que nacen del comodato pasan a los herederos de ambos contrayentes, a no ser que el préstamo se haya hecho en contemplación
    a la persona del comodatario, en cuyo caso los herederos de éste no tienen derecho a continuar en el uso de la cosa prestada.» -/
def heirsKeepUse (madeForThePerson : Bool) : Bool := !madeForThePerson

/-- Several borrowers of one thing answer for the whole each, without a clause on it: [CC art. 1748] «Todos los comodatarios a quienes se presta conjuntamente una cosa responden solidariamente de ella, al tenor de lo dispuesto en esta sección.»
    The lender answers for defects that he knew and kept to himself: [CC art. 1752] «El comodante que, conociendo los vicios de la cosa prestada, no los hubiere hecho saber al comodatario, responderá a éste de los daños que por aquella causa hubiese sufrido.» -/
def lenderAnswersForDefect (knew told : Bool) : Bool := knew && !told

/-! ## Loan of money -/

/-- Whether the loan is commercial: both conditions together. [CCOM art. 311] «Se reputará mercantil el préstamo concurriendo las circunstancias siguientes: 1.ª Si alguno de los contratantes fuere comerciante. 2.ª Si las cosas prestadas se destinaren a actos de
    comercio.» A loan secured on listed securities in a certified document is always commercial: [CCOM art. 320] «se reputará siempre mercantil» -/
def isCommercial (oneIsMerchant forCommerce onListedSecurities : Bool) : Bool := onListedSecurities || (oneIsMerchant && forCommerce)

/-- A bank that lends for a wedding makes no commercial loan by these words. -/
theorem wedding_loan_is_civil : isCommercial true false false = false := by decide

inductive InterestClause where
  | none | oral | written
  deriving DecidableEq, Repr

/-- Whether agreed interest is owed. [CC art. 1755] «No se deberán intereses sino cuando expresamente se hubiesen pactado.»
    [CCOM art. 314] «Los préstamos no devengarán interés si no se hubiere pactado por escrito.» -/
def owesInterest (commercial : Bool) : InterestClause → Bool
  | .none => false
  | .oral => !commercial
  | .written => true

/-- FINDING: the merchant is held to more form than his neighbour: an oral promise of interest binds between friends and not in commerce. This rests on
    the letter: art. 1755 asks for an express agreement, art. 314 of the commercial code for a written one. -/
theorem oral_interest_binds_friends_only : owesInterest false .oral = true ∧ owesInterest true .oral = false := ⟨rfl, rfl⟩

/-- Whether interest that was paid without being due can be had back or set against the capital. [CC art. 1756] «El prestatario que ha pagado intereses sin estar estipulados, no puede reclamarlos ni imputarlos al capital.»
    The commercial code has no such rule. Its art. 50 sends to the general law where it is silent, so the same answer is read there. The article speaks of interest that was not agreed;
    what was paid on a void clause, for usury or unfairness to a consumer, follows other rules. -/
def unagreedInterestReturns : Bool := false

/-- FINDING: who promised no interest owes none, and yet loses it if he pays it, though art. 1895 gives back what was paid by mistake and not owed. This rests on the letter of art. 1756, which does
    not ask whether he paid by mistake. -/
theorem paid_is_paid (c : Bool) : owesInterest c .none = false ∧ unagreedInterestReturns = false := ⟨rfl, rfl⟩

/-- First day on which the capital can be asked for in a commercial loan. `due`: agreed day; without one, thirty days must pass after a demand through a notary.
    [CCOM art. 313] «En los préstamos por tiempo indeterminado o sin plazo marcado de vencimiento, no podrá exigirse al deudor el pago sino pasados treinta días, a contar desde la fecha del requerimiento notarial que se le hubiere hecho.»
    For a civil loan without a day the general rule holds that a court fixes the term, which is in `Obligations.lean`. -/
def commercialDueFrom (due notarialDemand : Option Date) : Option Date :=
  match due with
  | some d => some d
  | none => notarialDemand.map fun n => (civilExpiry n (.days 30)).addDays 1

/-- A letter, however registered, does not start the thirty days. -/
theorem no_notary_no_term : commercialDueFrom none none = none ∧ commercialDueFrom none (some ⟨2026, 3, 2⟩) = some ⟨2026, 4, 2⟩ := by decide

/-- First day of late interest in a commercial loan: no reminder is needed. [CCOM art. 316] «Los deudores que demoren el pago de sus deudas después de vencidas deberán satisfacer desde el día siguiente al del vencimiento el interés pactado para este caso o, en su
    defecto, el legal.» -/
def lateInterestFrom (due : Date) : Date := due.addDays 1

/-- Rate of the late interest in a commercial loan: agreed for the case, else the legal one. -/
def lateRate (agreedForDelay : Option BasisPoints) (legal : BasisPoints) : BasisPoints := agreedForDelay.getD legal

/-- The interest agreed for the time of the loan is not of itself the interest for delay: without a clause on delay the legal rate holds, even if the loan was dearer. -/
theorem legal_rate_without_clause (l : BasisPoints) : lateRate none l = l := rfl

/-- Whether interest that is due bears interest; mortgage and consumer credit have rules of their own, which come first. In a civil debt from the day of the claim in court, by law; in commerce only by agreement to add it to the capital, and not after a suit.
    [CC art. 1109] «Los intereses vencidos devengan el interés legal desde que son judicialmente reclamados, aunque la obligación haya guardado silencio sobre este punto. En los negocios comerciales se estará a lo que dispone el Código de Comercio.»
    [CCOM art. 317] «Los intereses vencidos y no pagados no devengarán intereses. Los contratantes podrán, sin embargo, capitalizar los intereses líquidos y no satisfechos, que, como aumento de capital devengarán nuevos réditos.»
    [CCOM art. 319] «Interpuesta una demanda, no podrá hacerse la acumulación de interés al capital para exigir mayores réditos.»
    Reading adopted: the parties to a civil loan can agree on it too, for the Civil Code does not forbid it. -/
def interestOnInterest (commercial agreedToCapitalize claimedInCourt : Bool) : Bool :=
  if commercial then agreedToCapitalize && !claimedInCourt else claimedInCourt || agreedToCapitalize

/-- FINDING: a suit works in opposite directions: it starts interest on interest in a civil debt and stops it in a commercial one. -/
theorem suit_works_both_ways :
    interestOnInterest false false false = false ∧ interestOnInterest false false true = true ∧ interestOnInterest true true false = true ∧
    interestOnInterest true true true = false := by decide

/-- A payment on account, set against interest first. [CCOM art. 318] «Las entregas a cuenta, cuando no resulte expresa su aplicación, se imputarán en primer término al pago de intereses por orden de vencimientos, y después al del capital.»
    Result: interest and capital still owed. What exceeds the debt is not in the result. -/
def applyPayment (interest capital paid : NatCents) : NatCents × NatCents := (interest - paid, capital - (paid - interest))

/-- As long as interest is open, the capital does not fall by a cent. -/
theorem capital_waits (i c p : NatCents) (h : p ≤ i) : (applyPayment i c p).2 = c := by
  unfold applyPayment; unfold NatCents at *; simp only; omega

/-- Nothing is lost: what is still owed and what was paid make up the debt, if not more was paid than owed. -/
theorem payment_conserves (i c p : NatCents) (h : p ≤ i + c) : (applyPayment i c p).1 + (applyPayment i c p).2 + p = i + c := by
  unfold applyPayment; unfold NatCents at *; simp only; omega

/-- Interest still owed after the creditor has given a receipt for the capital. [CCOM art. 318] «El recibo del capital por el acreedor, sin reservarse expresamente el derecho a los intereses pactados o debidos, extinguirá la obligación del deudor respecto a los mismos.»
    The same in the Civil Code: [CC art. 1110] «El recibo del capital por el acreedor, sin reserva alguna respecto a los intereses, extingue la obligación del deudor en cuanto a éstos.» -/
def interestAfterReceipt (interest : NatCents) (reserved : Bool) : NatCents := if reserved then interest else 0

theorem silent_receipt_costs_the_interest (i : NatCents) : interestAfterReceipt i false = 0 := rfl

/-- Limit of the agreed rate: the Code sets none. [CCOM art. 315] «Podrá pactarse el interés del préstamo, sin tasa ni limitación de ninguna especie. Se reputará interés toda prestación pactada a favor del acreedor.» The act on usury is a later and special law; see
    `Interest.lean`. All that the creditor gets counts as interest, by whatever name. -/
def totalInterest (interest fees otherAdvantages : NatCents) : NatCents := interest + fees + otherAdvantages

theorem fees_are_interest (i f a : NatCents) : f ≤ totalInterest i f a := by
  unfold totalInterest; unfold NatCents at *; omega

/-! ## Loan on listed securities -/

/-- Last day on which the lender can use the quick sale through the market. [CCOM art. 322] «El acreedor pignoraticio sólo podrá hacer uso del procedimiento ejecutivo especial regulado en este artículo durante los tres días hábiles siguientes al vencimiento del préstamo.»
    He need not ask the debtor first: [CCOM art. 322] «Vencido el plazo del préstamo, el acreedor, salvo pacto en contrario y sin necesidad de requerir al deudor, estará autorizado para pedir la enajenación de los valores dados en garantía» Afterwards the ordinary ways are left.
    Reading adopted: Saturdays are not working days here; the article does not say which days are. -/
def quickSaleUntil (p : Place) (due : Date) : Date := adminDaysExpiry p due 3

/-- A loan due on Thursday 5 March 2026 leaves until Tuesday. -/
theorem quick_sale_example : quickSaleUntil .plain ⟨2026, 3, 5⟩ = ⟨2026, 3, 10⟩ := by decide

/-- Whether an owner who lost the securities can take them from the lender. [CCOM art. 324] «Los valores pignorados conforme a lo que se establece en los artículos anteriores no estarán sujetos a reivindicación mientras no sea reembolsado el prestador, sin perjuicio de los
    derechos y acciones del titular desposeído contra las personas responsables según las Leyes» -/
def ownerMayTakeBack (lenderRepaid : Bool) : Bool := lenderRepaid

/-- Highest article of the present Civil Procedure Act (Ley 1/2000). -/
def lastArticleOfProcedureAct : Nat := 827

/-- FINDING: for overdrafts art. 323 asks for a paper of the old procedure act: [CCOM art. 323] «acompañada del documento fehaciente a que se refiere el artículo 1.435 de la Ley de Enjuiciamiento Civil» The act in force since 2001 has no such article. -/
theorem stale_reference : lastArticleOfProcedureAct < 1435 := by decide

end SpanishLaw.Civil.Loan
