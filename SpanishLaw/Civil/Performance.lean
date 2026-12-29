import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Payment and the other ways in which a debt ends

Payment, cash, imputation, deposit with the court or a notary, loss of the thing, remission, merger, set-off, novation and subrogation.
Conditions, terms and several debtors are in `Obligations`, default in `Breach`.

COVERS CC 1156-1213
COVERS L:2012:7 7
LEFT OUT CC 1170: payment in the currency agreed
LEFT OUT CC 1175: how the cession is agreed among several creditors (title on concurrence of claims and insolvency law)
LEFT OUT CC 1186: claims against third persons after the loss
LEFT OUT CC 1187: reduction of a remission that takes from the legitimate portion, as with gifts
LEFT OUT CC 1199: cost of transport or exchange when debts payable in different places are set off
LEFT OUT CC 1210: exceptions for the part that ends by merger
LEFT OUT RDLEG:2020:1 153: private international law
LEFT OUT L:2012:7 7: procedure, reduction and limitation of the fine
-/

namespace SpanishLaw.Civil.Performance

open SpanishLaw.Core

/-- [CC art. 1156] «Las obligaciones se extinguen: Por el pago o cumplimiento. Por la pérdida de la cosa debida. Por la condonación de la deuda. Por la confusión de los derechos de acreedor y deudor. Por la
    compensación. Por la novación.» -/
inductive Extinction where
  | performance | lossOfThing | remission | merger | setOff | novation
  deriving DecidableEq, Repr

/-! ## Payment -/

/-- [CC art. 1157] «No se entenderá pagada una deuda sino cuando completamente se hubiese entregado la cosa o hecho la prestación en que la obligación consistía.» -/
def isPaid (owed delivered : NatCents) : Bool := decide (owed ≤ delivered)

/-- Whether the creditor must take a part. `liquidPartOnly`: the part offered is the liquid part of a debt that is partly illiquid.
    [CC art. 1169] «A menos que el contrato expresamente lo autorice, no podrá compelerse al acreedor a recibir parcialmente las prestaciones en que consista la obligación. Sin embargo, cuando la deuda tuviere una parte líquida y otra
    ilíquida, podrá exigir el acreedor y hacer el deudor el pago de la primera sin esperar a que se liquide la segunda.» -/
def mustAcceptPart (contractAllows liquidPartOnly : Bool) : Bool := contractAllows || liquidPartOnly

/-- What is offered instead of what is owed. [CC art. 1166] «El deudor de una cosa no puede obligar a su acreedor a que reciba otra diferente, aun cuando fuere de igual o mayor valor que la debida. Tampoco en las obligaciones de hacer
    podrá ser sustituido un hecho por otro contra la voluntad del acreedor.» The values are inputs without effect. -/
def mustAcceptAnother (creditorAgrees : Bool) (_valueOwed _valueOffered : NatCents) : Bool := creditorAgrees

inductive Quality where
  | inferior | middling | superior
  deriving DecidableEq, Repr

/-- Quality of a thing owed only by its kind. [CC art. 1167] «el acreedor no podrá exigirla de la calidad superior, ni el deudor entregarla de la inferior» -/
def qualityMayBeDelivered : Quality → Bool
  | .inferior => false
  | _ => true

def qualityMayBeDemanded : Quality → Bool
  | .superior => false
  | _ => true

/-- Only the middle quality suits both. -/
theorem middle_quality (q : Quality) : qualityMayBeDelivered q = true ∧ qualityMayBeDemanded q = true ↔ q = .middling := by cases q <;> decide

/-! ### Payment by another -/

inductive PayersPosition where
  /-- Express or tacit approval of the debtor. -/
  | withApproval
  | withoutKnowledge
  /-- He knew and stayed silent, and this was held to be no tacit approval. -/
  | knownNotOpposed
  | againstExpressWill
  deriving DecidableEq, Repr

/-- What a third person who paid gets from the debtor; `useful`: what the payment was worth to the debtor.
    [CC art. 1158] «Puede hacer el pago cualquier persona, tenga o no interés en el cumplimiento de la obligación, ya lo conozca y lo apruebe, o ya lo ignore el deudor. El que pagare por cuenta de otro podrá reclamar del deudor lo que
    hubiese pagado, a no haberlo hecho contra su expresa voluntad. En este caso sólo podrá repetir del deudor aquello en que le hubiera sido útil el pago.» -/
def recoursePaid (p : PayersPosition) (paid useful : NatCents) : NatCents :=
  match p with
  | .againstExpressWill => min paid useful
  | _ => paid

/-- Paying against the debtor's will never pays. -/
theorem unwanted_payment (p : PayersPosition) (paid useful : Nat) : recoursePaid .againstExpressWill paid useful ≤ recoursePaid p paid useful := by
  cases p <;> first | exact Nat.le_refl _ | exact Nat.min_le_left paid useful

/-- Whether the creditor may refuse a third person. [CC art. 1161] «En las obligaciones de hacer el acreedor no podrá ser compelido a recibir la prestación o el servicio de un tercero, cuando la calidad y circunstancias de la persona del
    deudor se hubiesen tenido en cuenta al establecer la obligación.» -/
def mayRefuseThirdPerson (toDo chosenForHisPerson : Bool) : Bool := toDo && chosenForHisPerson

/-- Whether the payer steps into the rights of the creditor.
    [CC art. 1159] «El que pague en nombre del deudor, ignorándolo éste, no podrá compeler al acreedor a subrogarle en sus derechos.»
    [CC art. 1209] «La subrogación de un tercero en los derechos del acreedor no puede presumirse fuera de los casos expresamente mencionados en este Código. En los demás será preciso establecerla con claridad para que produzca efecto.»
    [CC art. 1210] «Se presumirá que hay subrogación:» «1.º Cuando un acreedor pague a otro acreedor preferente. 2.º Cuando un tercero, no interesado en la obligación, pague con aprobación expresa o tácita del deudor. 3.º Cuando pague el que tenga interés en el cumplimiento de la
    obligación» -/
inductive Payer where
  | creditorPayingPreferred
  | uninterested (p : PayersPosition)
  | interested
  deriving DecidableEq, Repr

/-- Presumed in the three cases of art. 1210, so that the answer holds until the contrary is proved; in the others only if it was clearly agreed. -/
def subrogated (p : Payer) (clearlyAgreed : Bool) : Bool :=
  clearlyAgreed || (match p with
    | .creditorPayingPreferred | .interested => true
    | .uninterested .withApproval => true
    | .uninterested _ => false)

/-- A friend who pays without telling the debtor gets his money back but not the hypothec; with the debtor's approval he gets both. -/
theorem friend_who_pays (paid useful : NatCents) :
    subrogated (.uninterested .withoutKnowledge) false = false ∧ subrogated (.uninterested .withApproval) false = true ∧
    recoursePaid .withoutKnowledge paid useful = paid := ⟨rfl, rfl, rfl⟩

/-- Lender whose money pays the debt: subrogated without the consent of the creditor. [CC art. 1211] «El deudor podrá hacer la subrogación sin consentimiento del acreedor, cuando para pagar la deuda haya tomado prestado el dinero por escritura
    pública, haciendo constar su propósito en ella, y expresando en la carta de pago la procedencia de la cantidad pagada.»
    [CC art. 1212] «La subrogación transfiere al subrogado el crédito con los derechos a él anexos, ya contra el deudor, ya contra los terceros, sean fiadores o poseedores de las hipotecas.» -/
def debtorMaySubrogateLender (loanInPublicDeed purposeStated originInReceipt : Bool) : Bool := loanInPublicDeed && purposeStated && originInReceipt

/-- Who goes first on what is left after a partial payment by another. [CC art. 1213] «El acreedor, a quien se hubiere hecho un pago parcial, puede ejercitar su derecho por el resto con preferencia al que se hubiere subrogado en su lugar a
    virtud del pago parcial del mismo crédito.» First component: the old creditor; second: the subrogated payer. -/
def shareAfterPartialPayment (available rest subrogatedPart : NatCents) : NatCents × NatCents :=
  let first := min available rest
  (first, min (available - first) subrogatedPart)

theorem old_creditor_first (a r s : Nat) (h : a ≤ r) : shareAfterPartialPayment a r s = (a, 0) := by
  simp [shareAfterPartialPayment, Nat.min_eq_left h]

/-! ### To whom -/

inductive Payee where
  | creditorOrAuthorised
  /-- Incapable of receiving; `useful`: what turned to his use. A person with support measures who acts without them counts here only if the payer knew of them or took an unfair advantage. -/
  | minorOrUnsupported (useful : NatCents)
  /-- A third person; `useful`: what turned to the use of the creditor. -/
  | thirdPerson (useful : NatCents)
  | apparentCreditor (payerInGoodFaith : Bool)
  /-- After a court ordered the debt to be withheld. -/
  | creditorAfterAttachment
  deriving DecidableEq, Repr

/-- How much of a payment of `paid` frees the debtor.
    [CC art. 1162] «El pago deberá hacerse a la persona en cuyo favor estuviese constituida la obligación, o a otra autorizada para recibirla en su nombre.»
    [CC art. 1163] «El pago hecho a una persona menor de edad será válido en cuanto se hubiere convertido en su utilidad.» «en caso de que el deudor o la persona que realice el pago conociera de la existencia de medidas de apoyo» «También será
    válido el pago hecho a un tercero en cuanto se hubiere convertido en utilidad del acreedor.»
    [CC art. 1164] «El pago hecho de buena fe al que estuviere en posesión del crédito, liberará al deudor.»
    [CC art. 1165] «No será válido el pago hecho al acreedor por el deudor después de habérsele ordenado judicialmente la retención de la deuda.» -/
def frees (p : Payee) (paid : NatCents) : NatCents :=
  match p with
  | .creditorOrAuthorised => paid
  | .minorOrUnsupported u | .thirdPerson u => min paid u
  | .apparentCreditor good => if good then paid else 0
  | .creditorAfterAttachment => 0

/-- No payee makes a payment worth more than was paid; and paying the creditor himself after the order of the court frees from nothing. -/
theorem frees_le (p : Payee) (paid : Nat) : frees p paid ≤ paid := by
  cases p <;> simp only [frees] <;> first | exact Nat.le_refl _ | exact Nat.min_le_left _ _ | exact Nat.zero_le _ | (split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)

/-- Payment by who cannot dispose of the thing. [CC art. 1160] «En las obligaciones de dar no será válido el pago hecho por quien no tenga la libre disposición de la cosa debida y capacidad para enajenarla. Sin embargo, si el pago hubiere
    consistido en una cantidad de dinero o cosa fungible, no habrá repetición contra el acreedor que la hubiese gastado o consumido de buena fe.» -/
def payerCanReclaim (mayDispose moneyOrFungible spentInGoodFaith : Bool) : Bool := !mayDispose && !(moneyOrFungible && spentInGoodFaith)

/-! ### Where, how, at whose cost -/

inductive PlaceOfPayment where
  | asAgreed | whereTheThingWas | debtorsHome
  deriving DecidableEq, Repr

/-- [CC art. 1171] «El pago deberá ejecutarse en el lugar que hubiese designado la obligación. No habiéndose expresado y tratándose de entregar una cosa determinada, deberá hacerse el pago donde ésta existía en el momento de constituirse la
    obligación. En cualquier otro caso, el lugar del pago será el del domicilio del deudor.» -/
def placeOfPayment (agreed specificThing : Bool) : PlaceOfPayment :=
  if agreed then .asAgreed else if specificThing then .whereTheThingWas else .debtorsHome

/-- Money without an agreed place is fetched, not brought. -/
theorem money_is_fetched : placeOfPayment false false = .debtorsHome := rfl

/-- The debtor bears the costs out of court. [CC art. 1168] «Los gastos extrajudiciales que ocasione el pago serán de cuenta del deudor.» -/
def owedWithCosts (debt outOfCourtCosts : NatCents) : NatCents := debt + outOfCourtCosts

/-- A cheque or bill given for the debt. [CC art. 1170] «La entrega de pagarés a la orden, o letras de cambio u otros documentos mercantiles, sólo producirá los efectos del pago cuando hubiesen sido realizados, o cuando por culpa del acreedor se
    hubiesen perjudicado. Entre tanto la acción derivada de la obligación primitiva quedará en suspenso.» -/
inductive Paper where
  | outstanding | honoured | dishonoured | prejudicedByCreditor
  deriving DecidableEq, Repr

inductive OldDebt where
  | extinguished | suspended | claimable
  deriving DecidableEq, Repr

def afterPaper : Paper → OldDebt
  | .outstanding => .suspended
  | .honoured | .prejudicedByCreditor => .extinguished
  | .dishonoured => .claimable

/-- Limit from which cash is forbidden, `none` where the limit does not apply.
    [L:2012:7 art. 7] «No podrán pagarse en efectivo las operaciones, en las que alguna de las partes intervinientes actúe en calidad de empresario o profesional, con un importe igual o superior a 1.000 euros o su contravalor en moneda extranjera. No
    obstante, el citado importe será de 10.000 euros o su contravalor en moneda extranjera cuando el pagador sea una persona física que justifique que no tiene su domicilio fiscal en España y no actúe en calidad de empresario o profesional.»
    «Esta limitación no resultará aplicable a los pagos e ingresos realizados en entidades de crédito» -/
structure CashOperation where
  /-- One of the parties acts in his business or profession. -/
  businessInvolved : Bool
  /-- The payer is a natural person who proves that his tax domicile is not in Spain and does not act in business. -/
  payerIsPrivateNonResident : Bool
  /-- Paid at or into a credit institution, or another supervised payment or exchange business that the article names. -/
  atCreditInstitution : Bool
  /-- All the parts of the operation together. [L:2012:7 art. 7] «se sumarán los importes de todas las operaciones o pagos en que se haya podido fraccionar la entrega de bienes o la prestación de servicios» -/
  total : NatCents
  deriving DecidableEq, Repr

def cashLimit (o : CashOperation) : Option NatCents :=
  if !o.businessInvolved || o.atCreditInstitution then none
  else some (if o.payerIsPrivateNonResident then euros 10000 else euros 1000)

def cashForbidden (o : CashOperation) : Bool :=
  match cashLimit o with
  | none => false
  | some l => decide (l ≤ o.total)

/-- [L:2012:7 art. 7] «Tanto el pagador como el receptor responderán de forma solidaria de la infracción que se cometa y de la sanción que se imponga.» «multa pecuniaria proporcional del 25 por ciento» of what was paid in cash. -/
def cashFine (paidInCash : NatCents) : NatCents := applyBpsFloor paidInCash 2500

/-- A thousand euros is already too much, 999.99 is not, and splitting the price does not help. -/
theorem cash_threshold :
    cashForbidden ⟨true, false, false, euros 1000⟩ = true ∧ cashForbidden ⟨true, false, false, euros 1000 - 1⟩ = false ∧
    cashForbidden ⟨true, false, false, euros 600 + euros 600⟩ = true ∧ cashForbidden ⟨false, false, false, euros 5000⟩ = false ∧
    cashFine (euros 1200) = euros 300 := by decide

/-! ## Imputation -/

/-- What a payment does to one debt with interest: interest paid, capital paid, money left.
    [CC art. 1173] «Si la deuda produce interés, no podrá estimarse hecho el pago por cuenta del capital mientras no estén cubiertos los intereses.» -/
def interestFirst (payment interest capital : NatCents) : NatCents × NatCents × NatCents :=
  let i := min payment interest
  let c := min (payment - i) capital
  (i, c, payment - i - c)

/-- Nothing gets lost, and the capital is touched only when the interest is covered. -/
theorem interest_first (p i c : Nat) :
    (interestFirst p i c).1 + (interestFirst p i c).2.1 + (interestFirst p i c).2.2 = p ∧
    (0 < (interestFirst p i c).2.1 → (interestFirst p i c).1 = i) := by
  simp only [interestFirst]; dsimp only [NatCents] at *; omega

/-- A payment of 1 000 euros on a debt of 10 000 with 300 of interest due lowers the capital by 700. -/
theorem interest_first_example : interestFirst (euros 1000) (euros 300) (euros 10000) = (euros 300, euros 700, 0) := by decide

structure Debt where
  amount : NatCents
  due : Bool
  /-- How heavy the debt is for the debtor (interest, security, penalty): the greater the heavier. An assessment. -/
  weight : Nat
  deriving DecidableEq, Repr

/-- To what a payment goes among several debts of the same kind to one creditor. -/
inductive Imputation where
  | toDebt (i : Nat)
  /-- To the debts at these positions, in proportion. -/
  | proRata (is : List Nat)
  /-- No debt is due and nobody said anything: the text gives no rule. -/
  | open_
  deriving DecidableEq, Repr

/-- `byDebtor`: his statement when paying; `receiptAccepted`: the imputation in a receipt that he took, unless a ground makes it invalid.
    [CC art. 1172] «El que tuviere varias deudas de una misma especie en favor de un solo acreedor, podrá declarar, al tiempo de hacer el pago, a cuál de ellas debe aplicarse. Si aceptare del acreedor un recibo en que se hiciese la aplicación del pago, no
    podrá reclamar contra ésta, a menos que hubiera mediado causa que invalide el contrato.»
    [CC art. 1174] «Cuando no pueda imputarse el pago según las reglas anteriores, se estimará satisfecha la deuda más onerosa al deudor entre las que estén vencidas. Si éstas fueren de igual naturaleza y gravamen, el pago se imputará a todas a prorrata.»
    What the statement of the debtor covers is limited by arts. 1169 and 1173. -/
def imputation (byDebtor receiptAccepted : Option Nat) (debts : List Debt) : Imputation :=
  match byDebtor, receiptAccepted with
  | some i, _ => .toDebt i
  | none, some i => .toDebt i
  | none, none =>
    let due := (List.range debts.length).filter (fun i => (debts[i]?.map Debt.due).getD false)
    let w := fun i => (debts[i]?.map Debt.weight).getD 0
    let heaviest := due.foldl (fun m i => max m (w i)) 0
    match due.filter (fun i => w i == heaviest) with
    | [] => .open_
    | [i] => .toDebt i
    | is => .proRata is

/-- The word of the debtor at the time of payment beats everything else. -/
theorem debtor_speaks_first (i : Nat) (r : Option Nat) (ds : List Debt) : imputation (some i) r ds = .toDebt i := rfl

/-- Three debts, the heaviest not yet due: the payment goes to the heavier of the two that are; if they weigh the same, to both. -/
theorem imputation_example :
    imputation none none [⟨euros 500, true, 1⟩, ⟨euros 900, false, 9⟩, ⟨euros 700, true, 4⟩] = .toDebt 2 ∧
    imputation none none [⟨euros 500, true, 4⟩, ⟨euros 900, false, 9⟩, ⟨euros 700, true, 4⟩] = .proRata [0, 2] ∧
    imputation none none [⟨euros 900, false, 9⟩] = .open_ := by decide

/-! ## Deposit (*consignación*) -/

inductive WhyDeposit where
  /-- The creditor refuses without reason the payment offered, the receipt or the cancellation of the security. `offered`: payment was offered before. -/
  | refusal (offered : Bool)
  | creditorAbsentOrUnable | severalClaimants | creditorUnknown | titleLost
  /-- Performance is made more burdensome by causes not imputable to the debtor. -/
  | burdensome
  deriving DecidableEq, Repr

/-- Whether the deposit frees the debtor. `announced`: before the deposit, to the persons concerned; `conforming`: it meets the rules on payment (whole, in time, the thing owed); `accepted`: by the creditor or declared good by the court, before which the debtor can
    still take it back.
    [CC art. 1176] «Si el acreedor a quien se hiciere el ofrecimiento de pago conforme a las disposiciones que regulan éste, se negare, de manera expresa o de hecho, sin razón a admitirlo, a otorgar el documento justificativo de haberse efectuado o a la
    cancelación de la garantía, si la hubiere, el deudor quedará libre de responsabilidad mediante la consignación de la cosa debida. La consignación por sí sola producirá el mismo efecto cuando se haga estando el acreedor ausente en el lugar en donde el
    pago deba realizarse, o cuando esté impedido para recibirlo en el momento en que deba hacerse, y cuando varias personas pretendan tener derecho a cobrar, sea el acreedor desconocido, o se haya extraviado el título que lleve incorporada la obligación.»
    [CC art. 1177] «deberá ser previamente anunciada a las personas interesadas en el cumplimiento de la obligación. La consignación será ineficaz si no se ajusta estrictamente a las disposiciones que regulan el pago.»
    [CC art. 1178] «poniendo las cosas debidas a disposición del Juzgado o del Notario»
    [CC art. 1180] «La aceptación de la consignación por el acreedor o la declaración judicial de que está bien hecha, extinguirá la obligación» -/
def depositFrees (w : WhyDeposit) (announced conforming accepted : Bool) : Bool :=
  (match w with
    | .refusal offered => offered
    | _ => true) && announced && conforming && accepted

/-- An unannounced deposit is worth nothing even when the creditor cannot be found, and the text has no exception for an unknown creditor. -/
theorem announcement_always_needed (w : WhyDeposit) (c a : Bool) : depositFrees w false c a = false := by cases w <;> simp [depositFrees]

/-- [CC art. 1179] «Los gastos de la consignación, cuando fuere procedente, serán de cuenta del acreedor.» -/
def creditorBearsDepositCosts (justified : Bool) : Bool := justified

/-- What a withdrawal of the deposit does. -/
structure Withdrawal where
  allowed : Bool
  creditorLosesPreferenceOnThing : Bool
  coDebtorsAndSuretiesFreed : Bool
  deriving DecidableEq, Repr

/-- `accepted`: by the creditor or declared good by the court; `authorised`: the creditor lets the debtor take the deposit back. A withdrawal before the acceptance and without authorisation leaves the debt as it was, sureties included.
    [CC art. 1180] «Mientras tanto, el deudor podrá retirar la cosa o cantidad consignada, dejando subsistente la obligación.»
    [CC art. 1181] «Si, hecha la consignación, el acreedor autorizase al deudor para retirarla, perderá toda preferencia que tuviere sobre la cosa. Los codeudores y fiadores quedarán libres.» -/
def withdrawal (accepted authorised : Bool) : Withdrawal := ⟨!accepted || authorised, authorised, authorised⟩

/-- A creditor who is kind to his debtor frees the surety. -/
theorem kindness_frees_the_surety (a : Bool) : (withdrawal a true).coDebtorsAndSuretiesFreed = true ∧ withdrawal false false = ⟨true, false, false⟩ ∧ (withdrawal true false).allowed = false := ⟨rfl, rfl, rfl⟩

/-! ## Cession of goods to the creditors -/

/-- How much of the debts ends when the debtor cedes his goods in payment; `net`: what the goods bring after costs; `agreed`: what the parties agreed that the cession frees from, if anything. For the housing loan with a hypothec there are rules of their own.
    [CC art. 1175] «El deudor puede ceder sus bienes a los acreedores en pago de sus deudas. Esta cesión, salvo pacto en contrario, sólo libera a aquél de responsabilidad por el importe líquido de los bienes cedidos.» -/
def freedByCession (debts net : NatCents) (agreed : Option NatCents) : NatCents := min debts (agreed.getD net)

/-- Who hands over everything and says nothing more still owes the rest. -/
theorem cession_example : freedByCession (euros 100000) (euros 60000) none = euros 60000 ∧ freedByCession (euros 100000) (euros 60000) (some (euros 100000)) = euros 100000 := by decide

/-! ## Loss and impossibility -/

/-- What is owed. -/
inductive Owed where
  | specificThing | byKind
  /-- Something to be done, which became impossible in law or in fact. -/
  | service
  deriving DecidableEq, Repr


structure Loss where
  owed : Owed
  faultOfDebtor : Bool
  debtorInDefault : Bool
  /-- The same thing promised to two or more persons (art. 1096). -/
  promisedToSeveral : Bool
  /-- The thing is owed because of a crime. -/
  fromCrime : Bool
  /-- The debtor offered the thing and the one entitled refused it without reason. -/
  offeredAndRefused : Bool
  deriving DecidableEq, Repr

/-- Whether the debtor is freed. [CC art. 1182] «Quedará extinguida la obligación que consista en entregar una cosa determinada cuando ésta se perdiere o destruyere sin culpa del deudor y antes de haberse éste constituido en mora.»
    [CC art. 1096] «Si el obligado se constituye en mora, o se halla comprometido a entregar una misma cosa a dos o más personas diversas, serán de su cuenta los casos fortuitos hasta que se realice la entrega.»
    [CC art. 1183] «Siempre que la cosa se hubiese perdido en poder del deudor, se presumirá que la pérdida ocurrió por su culpa y no por caso fortuito, salvo prueba en contrario, y sin perjuicio de lo dispuesto en el artículo 1.096.»: so `faultOfDebtor` is
    true until he proves otherwise.
    [CC art. 1184] «También quedará liberado el deudor en las obligaciones de hacer cuando la prestación resultare legal o físicamente imposible.» With fault or default of the debtor art. 1184 does not repeat the conditions of art. 1182: `none`.
    [CC art. 1185] «Cuando la deuda de cosa cierta y determinada procediere de delito o falta, no se eximirá al deudor del pago de su precio, cualquiera que hubiese sido el motivo de la pérdida, a menos que, ofrecida por él la cosa al que la debía recibir, éste se hubiese sin razón negado a aceptarla.» -/
def lossFrees (l : Loss) : Option Bool :=
  match l.owed with
  | .byKind => some false
  | .service => if l.faultOfDebtor || l.debtorInDefault then none else some true
  | .specificThing => some (!l.faultOfDebtor && !l.debtorInDefault && !l.promisedToSeveral && (!l.fromCrime || l.offeredAndRefused))

/-- Money and things owed by kind do not perish: no accident frees the debtor. -/
theorem kind_does_not_perish (f d p c o : Bool) : lossFrees ⟨.byKind, f, d, p, c, o⟩ = some false := rfl

/-- The thief whose loot burns without his fault still owes its price; the borrower does not. -/
theorem loot_is_owed_in_any_case (f d p : Bool) :
    lossFrees ⟨.specificThing, f, d, p, true, false⟩ = some false ∧ lossFrees ⟨.specificThing, false, false, false, false, false⟩ = some true := by simp [lossFrees]

/-! ## Remission and merger -/

/-- [CC art. 1187] «La condonación podrá hacerse expresa o tácitamente.» «La condonación expresa deberá, además, ajustarse a las formas de la donación.»
    [CC art. 1188] «La entrega del documento privado justificativo de un crédito, hecha voluntariamente por el acreedor al deudor, implica la renuncia de la acción que el primero tenía contra el segundo.»
    [CC art. 1189] «Siempre que el documento privado de donde resulte la deuda se hallare en poder del deudor, se presumirá que el acreedor lo entregó voluntariamente, a no ser que se pruebe lo contrario.» -/
inductive Remission where
  | express (inFormOfGift : Bool)
  | privateTitleWithDebtor (provedNotVoluntary : Bool)
  deriving DecidableEq, Repr

def Remission.effective : Remission → Bool
  | .express form => form
  | .privateTitleWithDebtor proved => !proved

/-- FINDING: the solemn way of forgiving a debt is weaker than the silent one. A creditor who says it in words needs the form of a gift, and without it the debt stands; if he hands over the paper, or it is merely found with the debtor, no form is asked and the debt
    is presumed forgiven. -/
theorem silence_forgives_more_easily : (Remission.express false).effective = false ∧ (Remission.privateTitleWithDebtor false).effective = true := by decide

/-- Which debts end. [CC art. 1190] «La condonación de la deuda principal extinguirá las obligaciones accesorias; pero la de éstas dejará subsistente la primera.»
    [CC art. 1191] «Se presumirá remitida la obligación accesoria de prenda cuando la cosa pignorada, después de entregada al acreedor, se hallare en poder del deudor.»
    [CC art. 1193] «La confusión que recae en la persona del deudor o del acreedor principal, aprovecha a los fiadores. La que se realiza en cualquiera de éstos no extingue la obligación.» -/
inductive Tier where
  | principal | accessory
  deriving DecidableEq, Repr

/-- Whether the debt of tier `t` ends when that of tier `forgiven` is forgiven or merged. -/
def endsWith (forgiven t : Tier) : Bool := forgiven == .principal || t == .accessory

theorem accessory_follows : endsWith .principal .accessory = true ∧ endsWith .accessory .principal = false := by decide

/-- Merger. [CC art. 1192] «Quedará extinguida la obligación desde que se reúnan en una misma persona los conceptos de acreedor y de deudor. Se exceptúa el caso en que esta confusión tenga lugar en virtud de título de herencia, si ésta hubiese sido aceptada a beneficio de
    inventario.»
    [CC art. 1194] «La confusión no extingue la deuda mancomunada sino en la porción correspondiente al acreedor o deudor en quien concurran los dos conceptos.» `part`: the whole debt, or the part of the person concerned if the debt is divided. -/
def mergerExtinguishes (byInheritance benefitOfInventory : Bool) (part : NatCents) : NatCents := if byInheritance && benefitOfInventory then 0 else part

/-! ## Set-off (*compensación*) -/

/-- [CC art. 1195] «Tendrá lugar la compensación cuando dos personas, por derecho propio, sean recíprocamente acreedoras y deudoras la una de la otra.»
    [CC art. 1196] «1.º Que cada uno de los obligados lo esté principalmente, y sea a la vez acreedor principal del otro. 2.º Que ambas deudas consistan en una cantidad de dinero, o, siendo fungibles las cosas debidas, sean de la misma especie y también de la
    misma calidad, si ésta se hubiese designado. 3.º Que las dos deudas estén vencidas. 4.º Que sean líquidas y exigibles. 5.º Que sobre ninguna de ellas haya retención o contienda promovida por terceras personas y notificada oportunamente al deudor.» -/
structure SetOffFacts where
  eachPrincipalOfOther : Bool
  moneyOrSameFungible : Bool
  bothDue : Bool
  bothLiquidAndClaimable : Bool
  withheldOrDisputedByThird : Bool
  /-- [CC art. 1200] «La compensación no procederá cuando alguna de las deudas proviniere de depósito o de las obligaciones del depositario o comodatario. Tampoco podrá oponerse al acreedor por alimentos debidos por título gratuito.» -/
  fromDepositOrLoanForUse : Bool
  againstGratuitousMaintenance : Bool
  /-- A special law forbids it, as for the debts of a bankrupt. -/
  forbiddenBySpecialLaw : Bool
  deriving DecidableEq, Repr

def SetOffFacts.allowed (s : SetOffFacts) : Bool :=
  s.eachPrincipalOfOther && s.moneyOrSameFungible && s.bothDue && s.bothLiquidAndClaimable && !s.withheldOrDisputedByThird &&
    !s.fromDepositOrLoanForUse && !s.againstGratuitousMaintenance && !s.forbiddenBySpecialLaw

/-- What is left of the two debts. [CC art. 1202] «El efecto de la compensación es extinguir una y otra deuda en la cantidad concurrente, aunque no tengan conocimiento de ella los acreedores y deudores.» -/
def setOff (a b : NatCents) : NatCents × NatCents := (a - min a b, b - min a b)

/-- The difference between the debts stays the same, and at most one of them survives. -/
theorem set_off_balance (a b : Nat) : ((setOff a b).1 : Int) - (setOff a b).2 = a - b ∧ ((setOff a b).1 = 0 ∨ (setOff a b).2 = 0) := by
  simp only [setOff]; dsimp only [NatCents] at *; omega

/-- The keeper of a thing cannot pay himself with it, whatever the owner owes him. -/
theorem no_set_off_against_deposit (s : SetOffFacts) (h : s.fromDepositOrLoanForUse = true) : s.allowed = false := by simp [SetOffFacts.allowed, h]

inductive Obliged where
  | principalDebtor | surety
  deriving DecidableEq, Repr

/-- Whether `who`, asked to pay, can set off what the creditor owes to `owner`.
    [CC art. 1197] «No obstante lo dispuesto en el artículo anterior, el fiador podrá oponer la compensación respecto de lo que el acreedor debiere a su deudor principal.» The other direction stays under art. 1196, 1.º. -/
def mayUseClaimOf (who owner : Obliged) : Bool := who == owner || (who == .surety && owner == .principalDebtor)

theorem only_the_surety_borrows_a_claim :
    mayUseClaimOf .surety .principalDebtor = true ∧ mayUseClaimOf .principalDebtor .surety = false := by decide

/-- Set-off during insolvency proceedings. `requisitesBefore`: they were met before the declaration; `sameRelation`: both debts come from the same legal relation.
    [RDLEG:2020:1 art. 153] «La compensación cuyos requisitos hubieran existido antes de la declaración de concurso producirá plenos efectos» «Declarado el concurso, no procederá la compensación de los créditos y deudas del concursado a excepción de aquellos que procedan de la
    misma relación jurídica.» -/
def setOffInInsolvency (requisitesBefore sameRelation : Bool) : Bool := requisitesBefore || sameRelation

/-- How the debtor took the assignment of the claim against him. -/
inductive AssignmentNotice where
  | consented
  | notifiedNotConsented (assigned : Date)
  /-- `known`: when he learnt of it, `none` while he has not. -/
  | withoutKnowledge (known : Option Date)
  deriving DecidableEq, Repr

/-- Whether a claim against the old creditor that arose on `arose` can be set off against the new one. Under the act on consumer credit the borrower keeps his set-off even if he consented: `Claims.maySetOffConsumerCredit`.
    [CC art. 1198] «El deudor que hubiere consentido en la cesión de derechos hecha por un acreedor a favor de un tercero, no podrá oponer al cesionario la compensación que le correspondería contra el cedente. Si el acreedor le hizo saber la cesión y el deudor no la consintió, puede
    oponer la compensación de las deudas anteriores a ella, pero no la de las posteriores. Si la cesión se realiza sin conocimiento del deudor, podrá éste oponer la compensación de los créditos anteriores a ella y de los posteriores hasta que hubiese tenido conocimiento de la cesión.» -/
def setOffAgainstAssignee (n : AssignmentNotice) (arose : Date) : Bool :=
  match n with
  | .consented => false
  | .notifiedNotConsented a => decide (arose < a)
  | .withoutKnowledge none => true
  | .withoutKnowledge (some k) => decide (arose < k)

/-- Consent costs the debtor every defence of set-off, even for claims older than the assignment: he does better to stay silent. -/
theorem consent_is_dangerous (a arose : Date) (h : arose < a) :
    setOffAgainstAssignee .consented arose = false ∧ setOffAgainstAssignee (.notifiedNotConsented a) arose = true := by simp [setOffAgainstAssignee, h]

/-- Several debts that could be set off follow the order of imputation: [CC art. 1201] «se observará en el orden de la compensación lo dispuesto respecto a la imputación de pagos». -/
def setOffOrder (ds : List Debt) : Imputation := imputation none none ds

/-! ## Novation -/

/-- [CC art. 1203] «Las obligaciones pueden modificarse: 1.º Variando su objeto o sus condiciones principales. 2.º Sustituyendo la persona del deudor. 3.º Subrogando a un tercero en los derechos del acreedor.»
    [CC art. 1204] «Para que una obligación quede extinguida por otra que la sustituya, es preciso que así se declare terminantemente, o que la antigua y la nueva sean de todo punto incompatibles.» -/
def oldDebtExtinguished (expresslyDeclared whollyIncompatible : Bool) : Bool := expresslyDeclared || whollyIncompatible

/-- A new term for payment, without more, leaves the old debt and its securities in place. -/
theorem prolongation_does_not_extinguish : oldDebtExtinguished false false = false := rfl

/-- [CC art. 1205] «puede hacerse sin el conocimiento de éste, pero no sin el consentimiento del acreedor» -/
def newDebtorReplacesOld (creditorConsents _oldDebtorKnows : Bool) : Bool := creditorConsents

/-- Whether the creditor can go back to the old debtor when the new one cannot pay.
    [CC art. 1206] «La insolvencia del nuevo deudor, que hubiese sido aceptado por el acreedor, no hará revivir la acción de éste contra el deudor primitivo, salvo que dicha insolvencia hubiese sido anterior y pública o conocida del deudor al delegar su deuda.» Reading adopted: the
    insolvency came before the delegation, and besides it was public or known to the old debtor. -/
def oldDebtorRevives (insolventBefore publicThen knownToOldDebtor : Bool) : Bool := insolventBefore && (publicThen || knownToOldDebtor)

theorem later_insolvency_is_the_creditors_risk (p k : Bool) : oldDebtorRevives false p k = false := rfl

/-- What becomes of securities and other accessories. [CC art. 1207] «Cuando la obligación principal se extinga por efecto de la novación, sólo podrán subsistir las obligaciones accesorias en cuanto aprovechen a terceros que no hubiesen prestado su consentimiento.» -/
def accessorySurvives (principalExtinguished benefitsThirdWhoDidNotConsent : Bool) : Bool := !principalExtinguished || benefitsThirdWhoDidNotConsent

/-- [CC art. 1208] «La novación es nula si lo fuere también la obligación primitiva, salvo que la causa de nulidad sólo pueda ser invocada por el deudor, o que la ratificación convalide los actos nulos en su origen.» -/
def novationValid (oldVoid onlyDebtorMayInvoke ratified : Bool) : Bool := !oldVoid || onlyDebtorMayInvoke || ratified

end SpanishLaw.Civil.Performance
