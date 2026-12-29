import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms

/-!
# Goods of a dead person in the hands of others: when they may be handed over

What a bank, an insurer, an employer or anybody who holds goods of the deceased may give to the heirs before the inheritance tax is paid, the cheque for the tax, the
partial assessment with its list of goods, what paper proves the heir, and for how much the holder answers.

COVERS L:1987:29 8, 32, 33, 40
COVERS RD:1991:1629 19, 20, 78, 86, 87, 89, 91, 100
COVERS LH 14
LEFT OUT L:1987:29 32: monthly and quarterly lists of courts, registers and notaries, courts that break the rule
LEFT OUT L:1987:29 40: the fine for a taxpayer who withholds data (article 18.2)
LEFT OUT RD:1991:1629 78, 89: the reckoning of the tax itself, the multipliers
LEFT OUT RD:1991:1629 86, 87, 91: where and on what form the return is made, the lists of officials
LEFT OUT RD:1991:1629 100: when the note in the margin is cancelled
Scope: rules of the State. The tax is ceded to the regions, whose offices answer and whose own rules on the return are not modelled. Who inherits, and by which civil law, is an input.
-/

namespace SpanishLaw.Tax.EstateHandover

open SpanishLaw.Core

/-! ## Who is bound, and by what proof he may hand over -/

/-- Who holds something of the deceased. -/
inductive Holder where
  /-- Bank, investment firm or fund manager. -/
  | financialIntermediary
  /-- Insurer of a life insurance. -/
  | insurer
  /-- Employer who owes the last pay, landlord, storekeeper, friend: any other person, private or public. -/
  | anybodyElse
  deriving DecidableEq, Repr

/-- What the heirs can show about the tax. -/
inductive TaxProof where
  | nothing
  /-- The deed or the return was handed in, and the tax is still to be assessed or paid. -/
  | onlyPresented
  | paid
  /-- The assessment or self-assessment for a part of the goods is paid, with the list stamped. `listed`: this thing stands in the list. -/
  | partPaid (listed : Bool)
  | exemptionDeclared
  /-- A self-assessment without tax to pay, sealed by the office. -/
  | sealedWithoutTax
  /-- The tax office allows it. -/
  | authorisedByOffice
  deriving DecidableEq, Repr

/-- Whether the holder may give the things to somebody who is not their holder. Everybody is bound, not only banks. An insurer needs less: the papers handed in are enough.
Two gaps are `none`: whether a return without tax, sealed but not checked, proves an exemption for a bank; and, for an insurer, an exemption without any papers.
[L:1987:29 art. 32] «Los órganos judiciales, intermediarios financieros, asociaciones, fundaciones, sociedades, funcionarios, particulares y cualesquiera otras entidades públicas o privadas no acordarán entregas de bienes a personas distintas de su titular sin que se acredite previamente el pago del impuesto o su exención, a menos que la Administración lo autorice.»
«Las entidades de seguros no podrán efectuar la liquidación y pago de los concertados sobre la vida de una persona a menos que se justifique haber presentado a liquidación la documentación correspondiente o, en su caso, el ingreso de la autoliquidación practicada.»
[RD:1991:1629 art. 78] «La presentación de este escrito acreditará, ante la persona que deba proceder a la entrega o al pago que, fiscalmente, queda autorizada la entrega, el pago o la retirada del dinero o de los bienes depositados.» -/
def mayHandOver : Holder → TaxProof → Option Bool
  | _, .nothing => some false
  | _, .paid => some true
  | _, .partPaid listed => some listed
  | .insurer, .onlyPresented => some true
  | _, .onlyPresented => some false
  | .insurer, .sealedWithoutTax => some true
  | _, .sealedWithoutTax => none
  | .insurer, .exemptionDeclared => none
  | _, .exemptionDeclared => some true
  | .insurer, .authorisedByOffice => none
  | _, .authorisedByOffice => some true

/-- Things that go to their own holder are free of the rule: the ban speaks of persons other than the holder. For the co-holder of a joint account the ban is not written, but whether the share of the deceased may be drawn without the proof is not said: `none`.
[L:1987:29 art. 32] «a personas distintas de su titular» -/
inductive Receiver where
  | heirOrLegatee
  | coHolder (takesOwnShareOnly : Bool)
  deriving DecidableEq, Repr

def banApplies : Receiver → Option Bool
  | .heirOrLegatee => some true
  | .coHolder ownOnly => if ownOnly then some false else none

/-! ## Money that leaves only for the tax -/

/-- A cheque or a sale of securities made before the tax is paid. -/
structure ForTheTax where
  /-- A cheque of the bank itself, not a transfer to the heirs and not cash. -/
  bankCheque : Bool
  /-- Made out to the administration to which the tax is owed (that of the region, as the case may be). -/
  toCreditorAdministration : Bool
  /-- Nothing but the tax on this succession, or on this insurance, is paid by it. -/
  onlyForThisTax : Bool
  /-- No more is drawn or sold than needed. -/
  amount : NatCents
  taxDue : NatCents
  deriving DecidableEq, Repr

/-- Whether the holder keeps free of liability, and of the ban, although the tax is not yet paid. The money may come from deposits, securities sold for it or returned guarantees; the insurer pays on account in the same way; the dealer sells on the order of the heirs.
[L:1987:29 art. 8] «no se considerará entrega de metálico o de valores depositados, ni devolución de garantías, el libramiento de cheques bancarios con cargo a los depósitos, garantías o al resultado de la venta de los valores que sea necesario, que tenga como exclusivo fin el pago del propio Impuesto sobre Sucesiones y Donaciones que grave la transmisión "mortis causa", siempre que el cheque sea expedido a nombre de la Administración acreedora del impuesto.»
«el pago a cuenta de la prestación que tenga como exclusivo fin el pago del propio Impuesto sobre Sucesiones y Donaciones que grave la percepción de dicha prestación» «cuando se limiten a realizar, por orden de los herederos, la venta de los valores necesarios»
[L:1987:29 art. 32] «Se exceptúan de lo dispuesto en los dos números anteriores los supuestos a los que se refiere el número 1 del artículo 8 de esta Ley, en los términos y con las condiciones allí establecidos.» -/
def ForTheTax.free (c : ForTheTax) : Bool :=
  c.bankCheque && c.toCreditorAdministration && c.onlyForThisTax && decide (c.amount ≤ c.taxDue)

/-- Must the bank issue such a cheque when the heirs ask? The article only takes the liability away and says nothing of a duty: `none`. -/
def bankMustIssueCheque (_ : ForTheTax) : Option Bool := none

/-- Whether other uses are open before the tax is paid (funeral bill, debts of the estate, rent). The act names one use only.
[L:1987:29 art. 8] «que tenga como exclusivo fin el pago del propio Impuesto sobre Sucesiones y Donaciones» A payment to a creditor of the deceased is no delivery of goods to the heirs; whether the ban of article 32 on deliveries to persons other than the holder reaches it is not said, so it stays open. -/
inductive OtherUse where
  | cashToHeirs
  | billOfTheFuneralPaidToTheUndertaker
  | debtOfTheDeceasedPaidToTheCreditor
  deriving DecidableEq, Repr

def freeWithoutProof : OtherUse → Option Bool
  | .cashToHeirs => some false
  | _ => none

/-! ## Assessment for a part of the goods -/

/-- The list that goes with the request for a partial assessment, or with a partial self-assessment; two copies. -/
structure GoodsList where
  twoCopies : Bool
  goodsDescribed : Bool
  /-- Value of each. -/
  valued : Bool
  /-- Where they are, and who must pay or hand them over. -/
  placeAndHolder : Bool
  /-- The paper that proves the right of the applicants. -/
  titleOfTheRight : Bool
  deriving DecidableEq, Repr

/-- [RD:1991:1629 art. 78] «un escrito, por duplicado, relacionando los bienes para los que se solicita la liquidación parcial, con expresión de su valor y de la situación en que se encuentren, del nombre de la persona o Entidad que, en su caso, deba proceder al pago o a la entrega de los bienes y del título acreditativo del derecho del solicitante o solicitantes.» -/
def GoodsList.complete (l : GoodsList) : Bool := l.twoCopies && l.goodsDescribed && l.valued && l.placeAndHolder && l.titleOfTheRight

/-- The way to pay for a part. -/
inductive PartWay where
  /-- The office assesses, any interested person may ask. -/
  | officeAssesses
  /-- The heirs reckon it themselves. -/
  | selfAssessment (allTaxpayersAgree : Bool)
  deriving DecidableEq, Repr

/-- Aim of the partial payment. -/
inductive PartAim where
  | lifeInsurance | claimsOfTheDeceased | payDueToTheDeceased
  /-- To withdraw goods, securities or money on deposit. -/
  | withdrawDeposit
  /-- A similar case. -/
  | similar (enoughReasons : Bool)
  | other
  deriving DecidableEq, Repr

/-- Whether the partial way is open. It must be asked for within the time for the return.
[RD:1991:1629 art. 78] «a los solos efectos de cobrar seguros sobre la vida, créditos del causante, haberes devengados y no percibidos por el mismo, o retirar bienes, valores, efectos o dinero que se hallasen en depósito, o bien en otros supuestos análogos en los que, con relación a bienes en distinta situación, existan razones suficientes» «dentro de los plazos establecidos para la presentación de documentos o declaraciones»
[RD:1991:1629 art. 89] «los sujetos pasivos, previa conformidad de todos en caso de ser más de uno, podrán proceder a la práctica de una autoliquidación parcial» «Ingresado el importe de la autoliquidación parcial en la forma establecida en el artículo 87 de este Reglamento»
The self-assessment is bound to a time by that reference, here with the prolongation: [RD:1991:1629 art. 87] «dentro de los plazos establecidos en el artículo 67 de este Reglamento para la presentación de documentos o declaraciones o en el de prórroga del artículo 68» -/
def partWayOpen (w : PartWay) (aim : PartAim) (inTime : Bool) : Bool :=
  (match aim with | .other => false | .similar enough => enough | _ => true) &&
  inTime && (match w with | .officeAssesses => true | .selfAssessment agree => agree)

/-- What the partial tax leaves aside. [RD:1991:1629 art. 78] «aplicando sobre el valor de los bienes a que la solicitud se refiere, sin reducción alguna, la tarifa del Impuesto y el coeficiente multiplicador mínimo» So a child pays on the first euro here, and the sum counts later: [RD:1991:1629 art. 89] «tendrá el carácter de ingreso a cuenta de la liquidación definitiva» -/
def taxedPart (value _reductionsOfTheHeir : NatCents) : NatCents := value

/-- What is still owed after the final reckoning; if the advance was greater the rest is to be given back (`Int` below zero). -/
def finalBalance (finalTax advance : NatCents) : Int := (finalTax : Int) - advance

/-- Must the whole return still follow? [RD:1991:1629 art. 89] «deberán proceder posteriormente a presentar la autoliquidación por la totalidad de los bienes y derechos que hayan adquirido» -/
def fullReturnStillDue (_ : PartWay) : Bool := true

/-! ## Liability of the holder -/

inductive Wrongdoer where
  | bankThatHandedOver
  | insurerThatPaid
  | securitiesDealer
  /-- An official who changed the taxpayer of another tax (car, land) without asking for the proof. -/
  | officialWhoChangedTaxpayer
  /-- An employer, a friend, a company: bound by the ban, and liable only for money and securities on deposit and for guarantees. -/
  | anybodyElse
  deriving DecidableEq, Repr

/-- Whether he answers for the tax, after the heirs. [L:1987:29 art. 8] «Serán subsidiariamente responsables del pago del impuesto» «los intermediarios financieros y las demás entidades o personas que hubieren entregado el metálico y valores depositados o devuelto las garantías constituidas.» «Será también responsable subsidiario el funcionario que autorizase el cambio de sujeto pasivo» [RD:1991:1629 art. 19] «En la transmisión de títulos valores que formen parte de la herencia, los mediadores.»
Where the general tax act makes somebody liable jointly, that rule goes before: [L:1987:29 art. 8] «salvo que resultaren de aplicación las normas sobre responsabilidad solidaria de la Ley General Tributaria»; not modelled. The regulation says the same: [RD:1991:1629 art. 19] «salvo que resultaren de aplicación las normas sobre responsabilidad solidaria de la Ley General Tributaria».
`depositOrGuarantee`: what was handed over was money or securities on deposit, or a guarantee; that makes any holder liable, not only a bank. -/
def liable (w : Wrongdoer) (depositOrGuarantee taxProved free : Bool) : Bool :=
  !taxProved && match w with
    | .bankThatHandedOver | .anybodyElse => depositOrGuarantee && !free
    | .insurerThatPaid | .securitiesDealer => !free
    | .officialWhoChangedTaxpayer => true

/-- Highest amount. `averageBps`: tax of the heir over his net base (*base liquidable*), in per cent with two decimals. `partAssessed`: amount of an authorised partial assessment. Once that is paid nothing is owed by the holder.
[RD:1991:1629 art. 20] «limitada a la porción de Impuesto que corresponda a la adquisición de los bienes que la originen» «el resultado de aplicar al valor comprobado de los bienes el tipo medio efectivo de gravamen» «constituirá el límite de la posible responsabilidad subsidiaria, si fuese menor» «extinguirá la responsabilidad subsidiaria» -/
def liabilityCap (checkedValue : NatCents) (averageBps : Nat) (partAssessed : Option NatCents) (partPaid : Bool) : NatCents :=
  if partPaid then 0
  else let full := applyBpsFloor checkedValue averageBps
    match partAssessed with
    | none => full
    | some p => min full p

/-! ## Who is the heir, and the registers -/

/-- Papers that prove a succession. -/
inductive Title where
  | will | successionContract
  /-- *Acta de notoriedad* of a notary for succession without a will. -/
  | notarialDeclarationOfHeirs
  /-- Declaration in favour of the State. -/
  | administrativeDeclaration
  | europeanCertificate
  /-- The death certificate or the family book alone. -/
  | deathCertificateOnly
  deriving DecidableEq, Repr

/-- For the land register. [LH art. 14] «El título de la sucesión hereditaria, a los efectos del Registro, es el testamento, el contrato sucesorio, el acta de notoriedad para la declaración de herederos abintestato y la declaración administrativa de heredero abintestato a favor del Estado, así como, en su caso, el certificado sucesorio europeo» -/
def Title.proves : Title → Bool
  | .deathCertificateOnly => false
  | _ => true

/-- Whether the paper alone enters the goods in the name of the heir, without a deed that divides them.
[LH art. 14] «deberán determinarse en escritura pública o por sentencia firme los bienes, o parte indivisa de los mismos que correspondan o se adjudiquen a cada titular o heredero» «Cuando se tratare de heredero único, y no exista ningún interesado con derecho a legítima, ni tampoco Comisario o persona autorizada para adjudicar la herencia» -/
def titleAloneEnough (t : Title) (heirs : Nat) (othersWithForcedPortion personWhoAllots : Bool) : Bool :=
  t.proves && heirs == 1 && !othersWithForcedPortion && !personWhoAllots

/-- What a bank may ask to see as proof of the heir. The act on the tax speaks only of the tax and the rules on banks only of a condition once proved, see `BankAccounts.heirMayAsk`; no text read here lists the papers for a bank. A list like that of the land register is thus no rule for it: `none`. -/
def bankMustAccept (_ : Title) : Option Bool := none

/-- Whether an office or register admits the paper. [L:1987:29 art. 33] «no se admitirán ni surtirán efecto en oficinas o registros públicos sin que conste la presentación del documento ante los órganos competentes para su liquidación, salvo lo previsto en la legislación hipotecaria o autorización expresa de la Administración.»
[RD:1991:1629 art. 100] «sin que se justifique el pago de la liquidación correspondiente» «o, en su caso, la declaración de exención o no sujeción, o la presentación de aquél ante los órganos competentes para su liquidación.» «se considerará acreditado el pago» «del correspondiente ejemplar de la autoliquidación debidamente sellada por la oficina competente y constando en ella el pago del tributo o la alegación de no sujeción o de los beneficios fiscales aplicables.» -/
def registerOpen : TaxProof → Bool
  | .nothing => false
  | .partPaid listed => listed
  | _ => true

/-- While the assessment is open the thing stays charged with the tax, and the register says so; after a self-assessment always, paid or not, for the office can still check it. [RD:1991:1629 art. 100] «Cuando se encontrare pendiente de liquidación, provisional o definitiva, el documento o la declaración presentada en la oficina competente y en los casos de autoliquidación» «el bien o derecho transmitido queda afecto al pago de la liquidación o liquidaciones que proceda practicar.» -/
def chargedInRegister (assessmentOpen selfAssessed : Bool) : Bool := assessmentOpen || selfAssessed

/-! ## Theorems -/

/-- FINDING: the same stamped return opens the land register and the coffers of an insurer, but not the account at the bank: article 32.4 wants payment or exemption, article 32.5 and article 33 only that the papers were handed in. -/
theorem presented_is_enough_only_for_some :
    mayHandOver .financialIntermediary .onlyPresented = some false ∧ mayHandOver .insurer .onlyPresented = some true ∧ registerOpen .onlyPresented = true := by decide

/-- FINDING: for the registers a sealed return that claims a tax benefit counts as paid; for a bank no text says so, although many heirs owe nothing after the reductions. They need the leave of the office, or the bank takes the risk. -/
theorem return_without_tax_unsettled_for_banks :
    registerOpen .sealedWithoutTax = true ∧ mayHandOver .financialIntermediary .sealedWithoutTax = none ∧ mayHandOver .financialIntermediary .authorisedByOffice = some true := by decide

/-- FINDING: the ban of article 32.4 binds everybody and article 32.7 sends to article 40 for its penalty, but article 40 names no penalty of its own for it and only refers to the general tax act: [L:1987:29 art. 40] «serán calificadas y sancionadas con arreglo a lo dispuesto en la Ley General Tributaria» [L:1987:29 art. 32] «se sancionará de acuerdo con lo dispuesto en el artículo 40 de esta Ley.»
An employer who pays the last wages to the widow breaks the ban, but is not among the persons who answer for the tax. -/
theorem employer_bound_but_not_liable :
    mayHandOver .anybodyElse .nothing = some false ∧ liable .anybodyElse false false false = false := by decide

/-- FINDING: the regulation repeats the ban without the exception for the cheque, which the act got later; the act prevails. [RD:1991:1629 art. 91] «no acordarán entregas de bienes a personas distintas de su titular sin que se acredite previamente el pago del Impuesto o su exención» A cheque for the tax frees the bank, cash to the heirs for the same tax does not. -/
theorem cheque_not_cash (amount due : NatCents) (h : amount ≤ due) :
    (ForTheTax.mk true true true amount due).free = true ∧ (ForTheTax.mk false true true amount due).free = false := by simp [ForTheTax.free, h]

/-- FINDING: an insurer may pay as soon as the papers are handed in, but its liability for the tax has no such exception: it obeys article 32.5 and still answers under article 8.1 if the heir does not pay. -/
theorem insurer_pays_lawfully_and_answers :
    mayHandOver .insurer .onlyPresented = some true ∧ liable .insurerThatPaid false false false = true := by decide

/-- No partial way after the time, whatever the aim and whoever agrees. -/
theorem late_partial_way (w : PartWay) (a : PartAim) : partWayOpen w a false = false := by simp [partWayOpen]

/-- A cheque to the wrong administration frees nobody, whatever its amount. -/
theorem wrong_administration (c : ForTheTax) (h : c.toCreditorAdministration = false) :
    liable .bankThatHandedOver true false c.free = true := by simp [liable, ForTheTax.free, h]

/-- The partial payment frees the holder for the goods in the list and for no others. -/
theorem only_the_listed_goods (h : Holder) (v a : Nat) (p : Option NatCents) :
    mayHandOver h (.partPaid false) = some false ∧ mayHandOver h (.partPaid true) = some true ∧ liabilityCap v a p true = 0 := by
  cases h <;> simp [mayHandOver, liabilityCap]

/-- The holder never answers for more than the part of the tax that falls on what he gave. -/
theorem cap_below_share (v a : Nat) (p : Option NatCents) (b : Bool) : liabilityCap v a p b ≤ applyBpsFloor v a := by
  unfold liabilityCap
  cases b
  · cases p with
    | none => simp
    | some q => simpa using Nat.min_le_left _ _
  · simp

/-- An heir who draws the deposit by a partial payment is taxed on its whole value even if the reductions would free him in the end. -/
theorem advance_ignores_reductions (value r : NatCents) : taxedPart value r = value ∧ finalBalance 0 value = -(value : Int) := by
  constructor
  · rfl
  · simp [finalBalance]

/-! ## Worked cases -/

/-- A deposit of 40,000 euros given out without proof to an heir with an average rate of 7.65 %: the bank answers for 3,060 euros at most, or for 2,900 if a partial assessment of that sum was made. -/
example : liabilityCap (euros 40000) 765 none false = euros 3060 ∧ liabilityCap (euros 40000) 765 (some (euros 2900)) false = euros 2900 := by decide

/-- Two children, one will: the will proves them, but the flat needs a deed of partition. -/
example : Title.will.proves = true ∧ titleAloneEnough .will 2 false false = false := by decide

end SpanishLaw.Tax.EstateHandover
