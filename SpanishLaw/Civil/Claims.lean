import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Assignment of claims and change of debtor

Payment to the old creditor, effect against others, accessory rights, warranty of the assignor and how long it lasts, set-off against the
new creditor, sale of an inheritance, the debtor's right to buy off a litigated claim, new debtor in place of the old one.
From 25 January 2027 the Real Decreto-ley 44/2026 replaces the act on consumer credit cited here (its art. 47 keeps the defences
against the new creditor) and adds duties of those who buy doubtful loans of banks.

COVERS CC 1526-1536
COVERS CC 1112, 1198, 1205, 1206
COVERS CCOM 347, 348
COVERS LH 149-151
COVERS L:2011:16 31
LEFT OUT L:2011:16 4: other kinds of credit to which only parts of the act apply
LEFT OUT LH 150: mortgages for bearer or endorsable securities pass with the security
-/

namespace SpanishLaw.Civil.Claims

open SpanishLaw.Core

/-! ## Transfer and payment -/

/-- Whether the claim can be assigned. The debtor need not consent.
    [CC art. 1112] «Todos los derechos adquiridos en virtud de una obligación son transmisibles con sujeción a las leyes, si no se hubiese
    pactado lo contrario.» -/
def assignable (excludedByPact forbiddenByLaw : Bool) : Bool := !excludedByPact && !forbiddenByLaw

inductive Nature where
  | civil
  /-- Commercial claims neither endorsable nor to bearer. -/
  | commercial
  deriving DecidableEq, Repr

/-- What the debtor has learnt: the day on which he was notified and the day on which he knew by whatever way. -/
structure Notice where
  notified : Option Date
  knew : Option Date
  deriving DecidableEq, Repr

/-- Whether a payment made to the old creditor on `paidOn` frees the debtor.
    [CC art. 1527] «El deudor que antes de tener conocimiento de la cesión satisfaga al acreedor quedará libre de la obligación.»
    [CCOM art. 347] «se podrán transferir por el acreedor sin necesidad del consentimiento del deudor, bastando poner en su conocimiento la
    transferencia. El deudor quedará obligado para con el nuevo acreedor en virtud de la notificación, y desde que tenga lugar no se reputará
    pago legítimo sino el que se hiciere a éste.»
    Reading adopted: knowledge got otherwise binds the civil debtor, for the commercial one the article asks for the notification. -/
def frees (n : Nature) (k : Notice) (paidOn : Date) : Bool :=
  match n with
  | .civil => !(k.knew.any (fun d => decide (d ≤ paidOn)) || k.notified.any (fun d => decide (d ≤ paidOn)))
  | .commercial => !k.notified.any (fun d => decide (d ≤ paidOn))

/-- What frees a civil debtor frees a commercial one; not the other way round, if he had heard of the assignment. -/
theorem commercial_debtor_is_safer (k : Notice) (p : Date) (h : frees .civil k p = true) : frees .commercial k p = true := by
  simp only [frees, Bool.not_eq_true', Bool.or_eq_false_iff] at *
  exact h.2

theorem hearsay_example :
    let k : Notice := ⟨none, some ⟨2026, 3, 2⟩⟩
    frees .civil k ⟨2026, 3, 5⟩ = false ∧ frees .commercial k ⟨2026, 3, 5⟩ = true := by decide

/-- Day from which the assignment counts against others than the parties. `certain`: the day on which the private document was put in a public
    register or handed to an official, or one who signed died; for a public deed its date. `registered`: entry in the land register.
    [CC art. 1526] «no surtirá efecto contra tercero sino desde que su fecha deba tenerse por cierta en conformidad a los artículos 1.218 y
    1.227. Si se refiere a un inmueble, desde la fecha de su inscripción en el Registro.»
    [CC art. 1227] «La fecha de un documento privado no se contará respecto de terceros sino desde el día en que hubiese sido incorporado o inscrito
    en un registro público, desde la muerte de cualquiera de los que lo firmaron, o desde el día en que se entregase a un funcionario
    público por razón de su oficio.» -/
def countsAgainstOthers (onLand : Bool) (certain registered : Option Date) : Option Date := if onLand then registered else certain

/-- Rights that pass with the claim; whether the mortgage counts for the new creditor without the entry is read from "must" in art. 149. [CC art. 1528] «La venta o cesión de un crédito comprende la de todos los derechos accesorios, como la fianza,
    hipoteca, prenda o privilegio.» For the mortgage a form is needed: [LH art. 149] «La cesión de la titularidad de la hipoteca que garantice un
    crédito o préstamo deberá hacerse en escritura pública e inscribirse en el Registro de la Propiedad. El deudor no quedará obligado por
    dicho contrato a más que lo estuviere por el suyo.» -/
inductive Accessory where
  | surety | pledge | priority
  | mortgage (publicDeed registered : Bool)
  deriving DecidableEq, Repr

def Accessory.passes : Accessory → Bool
  | .mortgage d r => d && r
  | _ => true

/-- [LH art. 151] «Si en los casos en que deba hacerse, se omite dar conocimiento al deudor de la cesión del crédito hipotecario, será el cedente
    responsable de los perjuicios que pueda sufrir el cesionario por consecuencia de esta falta.» -/
def assignorPaysForSilence (noticeWasDue noticeGiven : Bool) (loss : NatCents) : NatCents := if noticeWasDue && !noticeGiven then loss else 0

/-! ## Set-off against the new creditor -/

/-- How the debtor stood to the assignment. -/
inductive Attitude where
  | consented
  /-- The creditor told him on this day and he did not consent. -/
  | told (assigned : Date)
  /-- Made without his knowledge; the day on which he learnt of it, if he has. -/
  | unaware (learnt : Option Date)
  deriving DecidableEq, Repr

/-- Whether the debtor can set off against the assignee a claim against the assignor that arose on `counter`.
    [CC art. 1198] «El deudor que hubiere consentido en la cesión de derechos hecha por un acreedor a favor de un tercero, no podrá oponer al
    cesionario la compensación que le correspondería contra el cedente. Si el acreedor le hizo saber la cesión y el deudor no la consintió,
    puede oponer la compensación de las deudas anteriores a ella, pero no la de las posteriores. Si la cesión se realiza sin conocimiento del
    deudor, podrá éste oponer la compensación de los créditos anteriores a ella y de los posteriores hasta que hubiese tenido
    conocimiento de la cesión.» The other conditions of set-off are not modelled.
    Reading adopted: a counterclaim of the very day of the assignment, or of the knowledge, comes too late. -/
def maySetOff (a : Attitude) (counter : Date) : Bool :=
  match a with
  | .consented => false
  | .told d => decide (counter < d)
  | .unaware none => true
  | .unaware (some l) => decide (counter < l)

/-- The same for a consumer credit. `outside`: the credit is excluded from the act (mortgage on land, purchase of land, less than 200 euros, no interest and
    charges, and the rest of its art. 3) or is one of those of art. 4 to which art. 31 does not apply (tacit overdraft or excess, deferral after default).
    [L:2011:16 art. 31] «el consumidor tendrá derecho a oponer contra el tercero las mismas excepciones y defensas que le hubieren correspondido contra el
    acreedor originario, incluida la compensación.» «Se informará al consumidor de la cesión indicada en el apartado anterior, excepto cuando el
    prestamista original, de acuerdo con el nuevo titular, siga prestando los servicios relativos al crédito al consumidor.»
    Large credits are outside: [L:2011:16 art. 4] «En los contratos de crédito cuyo importe total sea superior a 75.000 euros sólo serán aplicables los
    artículos 1 a 11, 14, 15 y 32 a 36.» For these, and for those outside, the general rule holds. `total`: total amount of the credit.
    Reading adopted: the right has no condition, so consent does not take it away. -/
def maySetOffConsumerCredit (outside : Bool) (total : NatCents) (a : Attitude) (counter : Date) : Bool :=
  if outside = true ∨ euros 75000 < total then maySetOff a counter else true

/-- To consent costs the debtor his set-off; the borrower of a consumer credit keeps it whatever he signed, up to 75 000 euros. -/
theorem consent_costs_the_set_off (c : Date) (total : NatCents) :
    maySetOff .consented c = false ∧ maySetOffConsumerCredit true total .consented c = false ∧
      (maySetOffConsumerCredit false total .consented c = true ↔ total ≤ euros 75000) := by
  refine ⟨rfl, by simp [maySetOffConsumerCredit, maySetOff], ?_⟩
  unfold maySetOffConsumerCredit
  by_cases h : euros 75000 < total
  · simp [h, maySetOff]
  · simp [h]; exact Nat.le_of_not_lt h

/-- Silence towards the debtor never makes his set-off smaller: if he learnt of the assignment later than it was made, he can set off all that
    he could have if told at once. -/
theorem silence_helps_the_debtor (assigned learnt counter : Date) (h : assigned ≤ learnt) (k : maySetOff (.told assigned) counter = true) :
    maySetOff (.unaware (some learnt)) counter = true := by
  simp only [maySetOff, decide_eq_true_eq] at *
  exact Date.lt_of_lt_of_le k h

/-! ## What the assignor answers for -/

structure Assignment where
  nature : Nature
  /-- Sold as a doubtful claim. -/
  soldAsDoubtful : Bool
  badFaith : Bool
  /-- He promised that the debtor can pay. -/
  solvencyPromised : Bool
  /-- The debtor was insolvent before, and publicly so. -/
  earlierPublicInsolvency : Bool
  deriving DecidableEq, Repr

inductive Failure where
  | claimDidNotExist
  | debtorInsolvent
  deriving DecidableEq, Repr

/-- [CC art. 1529] «El vendedor de buena fe responderá de la existencia y legitimidad del crédito al tiempo de la venta, a no ser que se haya vendido como
    dudoso; pero no de la solvencia del deudor, a menos de haberse estipulado expresamente, o de que la insolvencia fuese anterior y pública.»
    «El vendedor de mala fe responderá siempre del pago de todos los gastos y de los daños y perjuicios.»
    [CCOM art. 348] «El cedente responderá de la legitimidad del crédito y de la personalidad con que hizo la cesión; pero no de la solvencia del
    deudor, a no mediar pacto expreso que así lo declare.»
    Readings adopted: in a commercial assignment the pact is the only way to answer for solvency, since the article says so without the exception of
    the Civil Code; and one in bad faith answers in both, by the Civil Code. -/
def Assignment.answers (a : Assignment) (f : Failure) : Bool :=
  a.badFaith || match f with
    | .claimDidNotExist => match a.nature with
        | .civil => !a.soldAsDoubtful
        | .commercial => true
    | .debtorInsolvent => a.solvencyPromised || (decide (a.nature = .civil) && a.earlierPublicInsolvency)

/-- What he pays. `costs`: those of the contract and other lawful payments for the sale. [CC art. 1529] «Aun en estos casos sólo responderá del precio
    recibido y de los gastos expresados en el número primero del artículo 1.518.» -/
def Assignment.owes (a : Assignment) (f : Failure) (price costs damages : NatCents) : NatCents :=
  if a.answers f then price + costs + (if a.badFaith then damages else 0) else 0

/-- In good faith the assignor never pays more than he got and the costs, however large the claim was. -/
theorem good_faith_is_capped (a : Assignment) (f : Failure) (p c d : NatCents) (h : a.badFaith = false) : a.owes f p c d ≤ p + c := by
  unfold Assignment.owes
  split <;> simp [h]

/-- Known insolvency before the sale is the civil assignor's risk and the commercial assignee's. -/
theorem public_insolvency_parts_the_codes :
    (⟨.civil, false, false, false, true⟩ : Assignment).answers .debtorInsolvent = true ∧
    (⟨.commercial, false, false, false, true⟩ : Assignment).answers .debtorInsolvent = false := by decide

/-- When the claim assigned falls due. -/
inductive Maturity where
  | alreadyDue
  | dueOn (d : Date)
  | perpetualRent
  deriving DecidableEq, Repr

/-- Last day on which an assignor in good faith answers for the solvency he promised, if the parties set no term.
    [CC art. 1530] «durará ésta sólo un año, contado desde la cesión del crédito, si estaba ya vencido el plazo. Si el crédito fuere pagadero en término
    o plazo todavía no vencido, la responsabilidad cesará un año después del vencimiento. Si el crédito consistiere en una renta perpetua, la
    responsabilidad se extinguirá a los diez años, contados desde la fecha de la cesión.» -/
def solvencyEnds (assigned : Date) : Maturity → Date
  | .alreadyDue => civilExpiry assigned (.years 1)
  | .dueOn d => civilExpiry d (.years 1)
  | .perpetualRent => civilExpiry assigned (.years 10)

theorem solvency_examples :
    solvencyEnds ⟨2026, 3, 2⟩ .alreadyDue = ⟨2027, 3, 2⟩ ∧ solvencyEnds ⟨2026, 3, 2⟩ (.dueOn ⟨2029, 6, 30⟩) = ⟨2030, 6, 30⟩ := by decide

/-- A claim that is not yet due never gives a shorter guarantee than one already due. -/
theorem later_maturity_longer_guarantee (a d : Date) (ha : Real a) (hd : Real d) (h : a ≤ d) :
    solvencyEnds a .alreadyDue ≤ solvencyEnds a (.dueOn d) := addMonths_mono_start a d ha hd h 12

/-! ## Inheritance and bundles -/

/-- What the seller of an inheritance pays to the buyer (first) and the buyer to him (second), if nothing else was agreed.
    [CC art. 1531] «El que venda una herencia sin enumerar las cosas de que se compone, sólo estará obligado a responder de su cualidad de heredero.»
    [CC art. 1533] «Si el vendedor se hubiese aprovechado de algunos frutos o hubiese percibido alguna cosa de la herencia que vendiere, deberá abonarlos
    al comprador si no se hubiese pactado lo contrario.»
    [CC art. 1534] «El comprador deberá, por su parte, satisfacer al vendedor todo lo que éste haya pagado por las deudas y cargas de la herencia y por
    los créditos que tenga contra la misma, salvo pacto en contrario.» -/
def inheritanceAccount (fruitsAndThingsTaken debtsPaid ownClaims : NatCents) : NatCents × NatCents := (fruitsAndThingsTaken, debtsPaid + ownClaims)

/-- Whether the seller of a bundle of rights, sold for one sum, answers for the loss of some of them.
    [CC art. 1532] «cumplirá con responder de la legitimidad del todo en general; pero no estará obligado al saneamiento de cada una de las partes de
    que se compongan, salvo en el caso de evicción del todo o de la mayor parte» `lost` of `total`, measured in the same unit.
    Reading adopted: the greater part is more than half; the article does not say by what it is measured. -/
def bundleAnswers (lost total : Nat) : Prop := total < 2 * lost

instance (l t : Nat) : Decidable (bundleAnswers l t) := inferInstanceAs (Decidable (_ < _))

/-! ## Sale of a litigated claim -/

/-- To whom and why the claim was sold. -/
inductive Buyer where
  /-- Co-heir or co-owner of the right. -/
  | coheirOrCoowner
  /-- A creditor, in payment of his claim. -/
  | creditorInPayment
  /-- The possessor of a property subject to the litigated right. -/
  | possessorOfTheProperty
  | other
  deriving DecidableEq, Repr

structure LitigatedSale where
  soldOn : Date
  /-- Day on which the claim before the court was answered (*contestación a la demanda*). -/
  answered : Option Date
  buyer : Buyer
  /-- Day on which the new creditor asked the debtor to pay. -/
  demanded : Option Date
  deriving DecidableEq, Repr

/-- Whether the claim was in litigation when it was sold. [CC art. 1535] «Se tendrá por litigioso un crédito desde que se conteste a la demanda relativa al
    mismo.» Until when it stays so the article does not say: a sale after the final judgment is not modelled. -/
def LitigatedSale.litigated (s : LitigatedSale) : Bool := s.answered.any (fun d => decide (d ≤ s.soldOn))

/-- Whether the debtor can put an end to the claim on day `on` by paying what the buyer gave.
    [CC art. 1535] «Vendiéndose un crédito litigioso, el deudor tendrá derecho a extinguirlo, reembolsando al cesionario el precio que pagó, las costas que se
    le hubiesen ocasionado y los intereses del precio desde el día en que éste fue satisfecho.» «El deudor podrá usar de su derecho dentro de nueve
    días, contados desde que el cesionario le reclame el pago.»
    [CC art. 1536] «Se exceptúan de lo dispuesto en el artículo anterior la cesión o ventas hechas: 1.º A un coheredero o condueño del derecho cedido. 2.º A un
    acreedor en pago de su crédito. 3.º Al poseedor de una finca sujeta al derecho litigioso que se ceda.» -/
def LitigatedSale.mayBuyOff (s : LitigatedSale) (on : Date) : Bool :=
  s.litigated && decide (s.buyer = .other) &&
    match s.demanded with
    | none => true
    | some d => decide (on ≤ civilExpiry d (.days 9))

/-- What the debtor pays; the amount of the claim plays no part. -/
def buyOffSum (pricePaid costs interestOnPrice : NatCents) : NatCents := pricePaid + costs + interestOnPrice

/-- FINDING: a claim that is contested but not yet answered in court can be sold without giving the debtor this right: a sale on the eve of the
    answer escapes, one on the day after does not. This rests on the letter of the definition in art. 1535. -/
theorem sale_before_the_answer_escapes (s : LitigatedSale) (a : Date) (ha : s.answered = some a) (h : s.soldOn < a) (on : Date) :
    s.mayBuyOff on = false := by
  have : ¬ a ≤ s.soldOn := by
    intro c
    have x : s.soldOn.toEpochDays < a.toEpochDays := h
    have y : a.toEpochDays ≤ s.soldOn.toEpochDays := c
    omega
  simp [LitigatedSale.mayBuyOff, LitigatedSale.litigated, ha, this]

/-- The nine days run only from a demand: an assignee who does not ask leaves the right open. -/
theorem no_demand_no_term (s : LitigatedSale) (h1 : s.litigated = true) (h2 : s.buyer = .other) (h3 : s.demanded = none) (on : Date) :
    s.mayBuyOff on = true := by simp [LitigatedSale.mayBuyOff, h1, h2, h3]

theorem buy_off_example :
    let s : LitigatedSale := ⟨⟨2026, 5, 4⟩, some ⟨2026, 4, 1⟩, .other, some ⟨2026, 6, 1⟩⟩
    s.mayBuyOff ⟨2026, 6, 10⟩ = true ∧ s.mayBuyOff ⟨2026, 6, 11⟩ = false := by decide

/-! ## A new debtor -/

/-- [CC art. 1205] «La novación, que consiste en sustituirse un nuevo deudor en lugar del primitivo, puede hacerse sin el conocimiento de éste, pero no sin
    el consentimiento del acreedor.» -/
def debtorReplaced (creditorConsents _oldDebtorKnows : Bool) : Bool := creditorConsents

/-- Whether the creditor can go back to the old debtor when the new one cannot pay.
    [CC art. 1206] «La insolvencia del nuevo deudor, que hubiese sido aceptado por el acreedor, no hará revivir la acción de éste contra el deudor
    primitivo, salvo que dicha insolvencia hubiese sido anterior y pública o conocida del deudor al delegar su deuda.» -/
def oldDebtorAnswers (creditorConsents insolvencyEarlierAndPublic knownToOldDebtor : Bool) : Bool :=
  !creditorConsents || insolvencyEarlierAndPublic || knownToOldDebtor

/-- The creditor can change without the debtor and not the debtor without the creditor. -/
theorem consent_is_asymmetric (k : Bool) : assignable false false = true ∧ debtorReplaced false k = false := ⟨rfl, rfl⟩

end SpanishLaw.Civil.Claims
