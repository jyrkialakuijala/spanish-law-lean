import SpanishLaw.Core.Days
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Inheritance and gift tax

What is taxed and who pays; the groups of kin, the state reductions, scale and multipliers that stand where the region has made no own rule; usufruct; gifts of the last years; which region's rules; time limits.

COVERS L:1987:29 3-9, 11-17, 20-31, 33, 34, 36-39, da-2
COVERS RD:1991:1629 27, 44, 49, 56, 60, 61, 67, 68
COVERS L:2009:22 28, 32
LEFT OUT L:1987:29 2, 10: territory and general principle
LEFT OUT L:1987:29 4: hearing before the assessment
LEFT OUT L:1987:29 8: cheques made out to the treasury (in `Tax/EstateHandover`)
LEFT OUT L:1987:29 9: review of the cadastral reference value
LEFT OUT L:1987:29 11: endorsed securities, transfer tax already paid
LEFT OUT L:1987:29 14: costs of litigation
LEFT OUT L:1987:29 18: checking of values
LEFT OUT L:1987:29 20: historical heritage; terrorism and peace missions; second inheritance of the same goods within ten years; usufruct over a business
LEFT OUT L:1987:29 22: persons who inherit before they are known; group insurance
LEFT OUT L:1987:29 23, 23-bis: tax paid abroad; Ceuta and Melilla
LEFT OUT L:1987:29 25: deeds of foreign notaries
LEFT OUT L:1987:29 26: trusts, substitutions, extinction of a usufruct
LEFT OUT L:1987:29 28: waiver after the tax is time-barred
LEFT OUT L:1987:29 27: goods left to one person by name
LEFT OUT L:1987:29 33: copies that the courts send to the tax office
LEFT OUT L:1987:29 dt-4: life insurance contracts made before the bill of this law was published
LEFT OUT L:1987:29 32, 35, 40: handing over of goods and partial assessments (in `Tax/EstateHandover`), duties of officials, penalties
LEFT OUT L:1987:29 34: other matters that the regions regulate
LEFT OUT L:1987:29 36: payment in works of art
LEFT OUT L:1987:29 38, 39: unknown heirs; pensions from life insurance
LEFT OUT L:1987:29 da-2: goods in several regions given in one deed
LEFT OUT RD:1991:1629 44: gifts of common goods by spouses in different groups
LEFT OUT RD:1991:1629 27, 60, 61: proof against the presumption; gifts of common goods
LEFT OUT RD:1991:1629 67, 68: interest after a refused extension
LEFT OUT L:2009:22 28: residence that cannot be determined by days, and moves made to save tax
LEFT OUT L:2009:22 32: one deed with goods in several regions
-/

namespace SpanishLaw.Tax.InheritanceAndGift

open SpanishLaw.Core

/-! ## What is taxed, and who pays -/

/-- A gain without price. -/
inductive Gain where
  | inheritance
  | gift
  /-- Insurance on a life; whether the policyholder is someone else than the beneficiary. -/
  | lifeInsurance (policyholderIsAnother : Bool)
  deriving DecidableEq, Repr

inductive OwnTax where
  | thisTax | corporateTax | notHere
  deriving DecidableEq, Repr

/-- [L:1987:29 art. 3] «La adquisición de bienes y derechos por herencia, legado o cualquier otro título sucesorio.» «La adquisición de bienes y derechos por donación o cualquier otro negocio jurídico a título gratuito, “intervivos”.»
    «La percepción de cantidades por los beneficiarios de contratos de seguros sobre la vida, cuando el contratante sea persona distinta del beneficiario, salvo los supuestos expresamente regulados» «obtenidos por personas jurídicas, no están sujetos a este impuesto y se someterán al
    Impuesto sobre Sociedades»
    [L:1987:29 art. 5] «Estarán obligados al pago del Impuesto a título de contribuyentes, cuando sean personas físicas» «el donatario o el favorecido por ellas» -/
def taxOn (g : Gain) (receiverIsNatural : Bool) : OwnTax :=
  match g with
  | .lifeInsurance false => .notHere
  | _ => if receiverIsNatural then .thisTax else .corporateTax

/-- The receiver pays, never the giver. A resident pays on goods anywhere, a non-resident on goods in Spain and on policies of Spanish insurers or made in Spain.
    [L:1987:29 art. 6] «con independencia de dónde se encuentren situados los bienes o derechos que integren el incremento de patrimonio gravado»
    [L:1987:29 art. 7] «cualquiera que sea su naturaleza, que estuvieran situados, pudieran ejercitarse o hubieran de cumplirse en territorio español, así como por la percepción de cantidades derivadas de contratos de seguros sobre la vida cuando el contrato haya sido realizado con
    entidades aseguradoras españolas o se haya celebrado en España» -/
def withinReach (receiverResident goodsOrPolicyInSpain : Bool) : Bool := receiverResident || goodsOrPolicyInSpain

/-- Gift presumed from the records: a loss of the one and a matching gain of the spouse, a descendant, an heir or legatee, within the time bar; or a purchase by a parent in the name of a minor child without means of his own.
    [L:1987:29 art. 4] «la disminución del patrimonio de una persona y simultáneamente o con posterioridad, pero siempre dentro del plazo de prescripción del artículo 25, el incremento patrimonial correspondiente en el cónyuge, descendientes, herederos o legatarios»
    «a menos que se pruebe la previa existencia de bienes o medios suficientes del menor para realizarla y su aplicación a este fin» -/
def giftPresumed (lossAndGainOfCloseKin withinTimeBar purchaseForMinorChild childHadMeans : Bool) : Bool :=
  (lossAndGainOfCloseKin && withinTimeBar) || (purchaseForMinorChild && !childHadMeans)

/-- Who answers if the taxpayer does not pay: the bank that hands over deposits, the insurer that pays the policy.
    [L:1987:29 art. 8] «Serán subsidiariamente responsables del pago del impuesto, salvo que resultaren de aplicación las normas sobre responsabilidad solidaria» «los intermediarios financieros y las demás entidades o personas que hubieren entregado el metálico y valores depositados»
    «las entidades de seguros que las verifiquen» -/
def bankAnswers (handedOverDeposits onlyChequeForTheTax : Bool) : Bool := handedOverDeposits && !onlyChequeForTheTax

/-! ## Net value -/

/-- Value of an immovable: the reference value of the cadastre, or the declared one if higher; without a reference value the higher of declared and market value.
    [L:1987:29 art. 9] «su valor será el valor de referencia previsto en la normativa reguladora del catastro inmobiliario, a la fecha de devengo del impuesto. No obstante, si el valor del bien inmueble declarado por los interesados es superior a su valor de referencia, se tomará aquel»
    «Cuando no exista valor de referencia o este no pueda ser certificado por la Dirección General del Catastro, la base imponible, sin perjuicio de la comprobación administrativa, será la mayor de las siguientes magnitudes: el valor declarado por los interesados o el valor de mercado» -/
def immovableValue (reference : Option NatCents) (declared market : NatCents) : NatCents :=
  match reference with
  | some r => max r declared
  | none => max declared market

/-- The real price does not lower the value: a flat worth less than its reference value is taxed on the reference value until the taxpayer contests it. -/
theorem market_value_ignored (r d m m' : NatCents) : immovableValue (some r) d m = immovableValue (some r) d m' := rfl

/-- A debt. -/
structure Debt where
  amount : NatCents
  /-- By a public or an authentic private document, or in another way. -/
  proved : Bool
  /-- Owed to an heir or a legatee of a fraction, or to the spouse, ascendant, descendant or brother or sister of one of them. -/
  owedToHeirsFamily : Bool
  /-- Secured by a real right on the very goods given. -/
  securedOnTheGoods : Bool
  /-- The donee has taken over the duty to pay in provable form. -/
  takenOver : Bool
  deriving DecidableEq, Repr

/-- [L:1987:29 art. 13] «siempre que su existencia se acredite por documento público o por documento privado que reúna los requisitos del artículo 1.227 del Código Civil o se justifique de otro modo la existencia de aquélla, salvo las que lo fuesen a favor de los herederos o de los
    legatarios de parte alícuota y de los cónyuges, ascendientes, descendientes o hermanos de aquéllos aunque renuncien a la herencia» -/
def Debt.reducesInheritance (d : Debt) : Bool := d.proved && !d.owedToHeirsFamily

/-- [L:1987:29 art. 17] «sólo serán deducibles las deudas que estuviesen garantizadas con derechos reales que recaigan sobre los mismos bienes transmitidos, en el caso de que el adquirente haya asumido fehacientemente la obligación de pagar la deuda garantizada»
    A donee who pays it later on his own gets that part of the tax back: «sin perjuicio del derecho del adquirente a la devolución de la porción de la cuota tributaria correspondiente a dicho importe» -/
def Debt.reducesGift (d : Debt) : Bool := d.securedOnTheGoods && d.takenOver

/-- A charge on the goods counts only if it takes from their value, as a rent charge does; a mortgage does not, but the debt behind it may.
    [L:1987:29 art. 12] «ni las que, como las hipotecas y las prendas, no suponen disminución del valor de lo transmitido, sin perjuicio, en su caso, de que las deudas que garanticen puedan ser deducidas»
    [L:1987:29 art. 16] «se deducirán las cargas que reúnan los requisitos establecidos en el artículo 12 de esta Ley» -/
inductive Charge where
  | rentCharge | mortgage | personalDuty
  deriving DecidableEq, Repr

def Charge.deductible : Charge → Bool
  | .rentCharge => true
  | .mortgage | .personalDuty => false

/-- Household goods: three hundredths of the estate, unless a higher value is given, or their lack or a lower value is proved.
    [L:1987:29 art. 15] «se valorará en el tres por ciento del importe del caudal relicto del causante, salvo que los interesados asignen a este ajuar un valor superior o prueben fehacientemente su inexistencia o que su valor es inferior» -/
def householdGoods (estate : NatCents) (declaredHigher provedLower : Option NatCents) : NatCents :=
  let three := applyBpsHalfUp estate 300
  match provedLower, declaredHigher with
  | some v, _ => min v three
  | none, some v => max v three
  | none, none => three

/-- Net estate. Last illness, burial and funeral count against it, the latter two in due proportion.
    [L:1987:29 art. 14] «Los gastos de última enfermedad, entierro y funeral, en cuanto se justifiquen.»
    [L:1987:29 art. 9] «entendiéndose como tal el valor de los bienes y derechos minorado por las cargas y deudas que fueren deducibles» -/
def netEstate (goods household : NatCents) (debts : List Debt) (illnessAndFuneral : NatCents) : NatCents :=
  goods + household - ((debts.filter Debt.reducesInheritance).map Debt.amount).sum - illnessAndFuneral

/-- Goods counted into the estate though no longer there. -/
inductive Addition where
  /-- Belonged to the deceased within the last year. -/
  | ownedBefore
  /-- Bought for a price, the usufruct by the deceased and the bare property by an heir, a legatee, kin up to the third degree or a spouse. -/
  | splitPurchase
  /-- Sold by the deceased with a usufruct or other life right kept. -/
  | soldKeepingUsufruct
  deriving DecidableEq, Repr

/-- [L:1987:29 art. 11] «hasta un año antes de su fallecimiento, salvo prueba fehaciente de que tales bienes fueron transmitidos por aquél y de que se hallan en poder de persona distinta de un heredero, legatario, pariente dentro del tercer grado o cónyuge de cualquiera de ellos o del
    causante» «durante los tres años anteriores al fallecimiento hubieran sido adquiridos a título oneroso en usufructo por el causante y en nuda propiedad por un heredero, legatario, pariente dentro del tercer grado o cónyuge» «durante los cuatro años anteriores a su fallecimiento,
    reservándose el usufructo de los mismos o de otros del adquirente o cualquier otro derecho vitalicio, salvo cuando se trate de seguros de renta vitalicia» -/
def Addition.years : Addition → Nat
  | .ownedBefore => 1
  | .splitPurchase => 3
  | .soldKeepingUsufruct => 4

/-- Whether an act on `act` is caught at a death on `death`. `rebutted`: proof as the law or the regulation asks. -/
def Addition.applies (a : Addition) (act death : Date) (rebutted : Bool) : Bool := decide (death ≤ act.addYears a.years) && !rebutted

/-- FINDING: the regulation of 1991 still reaches back five years for sales with a reserved usufruct and for gifts before the death, where the law, amended later, says four. The law prevails; the regulation has not been brought into line.
    [RD:1991:1629 art. 27] «los bienes y derechos transmitidos por el causante a título oneroso durante los cinco años anteriores a su fallecimiento»
    [RD:1991:1629 art. 61] «las donaciones realizadas en los cinco años anteriores al fallecimiento»
    [L:1987:29 art. 30] «siempre que el plazo que medie entre ésta y aquéllas no exceda de cuatro años» -/
def yearsInRegulation : Nat := 5

def yearsOfGiftsBeforeDeath : Nat := 4

theorem regulation_out_of_date : Addition.soldKeepingUsufruct.years < yearsInRegulation ∧ yearsOfGiftsBeforeDeath < yearsInRegulation := by decide

/-! ## Groups and reductions -/

/-- Kinship of the receiver with the deceased or donor. The text names spouses; it does not speak of unmarried couples. -/
inductive Kin where
  /-- Descendant or adopted child, with the completed years of age. -/
  | descendant (age : Nat)
  | spouse
  | ascendantOrAdopter
  /-- Collateral of the second or third degree: brother, sister, nephew, niece, uncle, aunt. -/
  | collateralUpToThird
  /-- Ascendant or descendant by marriage: parent-in-law, stepchild, son- or daughter-in-law. -/
  | byMarriage
  /-- Cousin, more distant kin or stranger. -/
  | distantOrStranger
  deriving DecidableEq, Repr

inductive Group where
  | I | II | III | IV
  deriving DecidableEq, Repr

/-- [L:1987:29 art. 20] «adquisiciones por descendientes y adoptados menores de veintiún años» «adquisiciones por descendientes y adoptados de veintiuno o más años, cónyuges, ascendientes y adoptantes»
    «adquisiciones por colaterales de segundo y tercer grado, ascendientes y descendientes por afinidad» «en las adquisiciones por colaterales de cuarto grado, grados más distantes y extraños, no habrá lugar a reducción» -/
def Kin.group : Kin → Group
  | .descendant age => if age < 21 then .I else .II
  | .spouse | .ascendantOrAdopter => .II
  | .collateralUpToThird | .byMarriage => .III
  | .distantOrStranger => .IV

/-- State reduction for kinship at death.
    [L:1987:29 art. 20] «15.956,87 euros, más 3.990,72 euros por cada año menos de veintiuno que tenga el causahabiente, sin que la reducción pueda exceder de 47.858,59 euros» «cónyuges, ascendientes y adoptantes, 15.956,87 euros» «7.993,46 euros» -/
def Kin.reduction : Kin → NatCents
  | .descendant age => min (1595687 + 399072 * (21 - age)) 4785859
  | .spouse | .ascendantOrAdopter => 1595687
  | .collateralUpToThird | .byMarriage => 799346
  | .distantOrStranger => 0

/-- [L:1987:29 art. 20] «una reducción de 47.858,59 euros a las personas que tengan la consideración legal de minusválidos, con un grado de discapacidad igual o superior al 33 por 100 e inferior al 65 por 100» «la reducción será de 150.253,03 euros para aquellas personas que, con arreglo a la
    normativa anteriormente citada, acrediten un grado de minusvalía igual o superior al 65 por 100» -/
def disabilityReduction (percent : Nat) : NatCents := if percent < 33 then 0 else if percent < 65 then 4785859 else 15025303

/-- [L:1987:29 art. 20] «se aplicará una reducción del 100 por ciento, con un límite de 9.195,49 euros, a las cantidades percibidas por los beneficiarios de contratos de seguros sobre vida, cuando su parentesco con el contratante fallecido sea de cónyuge, ascendiente, descendiente,
    adoptante o adoptado» «La reducción será única por sujeto pasivo cualquiera que fuese el número de contratos de seguros de vida» -/
def insuranceReduction (k : Kin) (received : NatCents) : NatCents :=
  match k with
  | .descendant _ | .spouse | .ascendantOrAdopter => min received 919549
  | _ => 0

/-- Who may take the main home of the deceased with the reduction. -/
inductive HomeHeir where
  | spouseAscendantOrDescendant
  /-- Collateral with his date of birth and whether he lived with the deceased for the last two years. -/
  | collateral (born : Date) (livedTwoYears : Bool)
  | other
  deriving DecidableEq, Repr

/-- Main home of the deceased: 95 per cent, up to 122,606.47 euros for each heir, if kept ten years or until the heir's death.
    [L:1987:29 art. 20] «siempre que la adquisición se mantenga, durante los diez años siguientes al fallecimiento del causante, salvo que falleciera el adquirente dentro de ese plazo» «con el límite de 122.606,47 euros para cada sujeto pasivo y con el requisito de permanencia señalado
    anteriormente» «siempre que los causahabientes sean cónyuge, ascendientes o descendientes de aquél, o bien pariente colateral mayor de sesenta y cinco años que hubiese convivido con el causante durante los dos años anteriores al fallecimiento»
    «deberá pagarse la parte del impuesto que se hubiese dejado de ingresar como consecuencia de la reducción practicada y los intereses de demora»
    Reading adopted: older than sixty-five is whoever has passed the day of that birthday; the age is not rounded to full years. -/
def homeReduction (h : HomeHeir) (death : Date) (shareOfHome : NatCents) : NatCents :=
  let r := min (applyBpsHalfUp shareOfHome 9500) 12260647
  match h with
  | .spouseAscendantOrDescendant => r
  | .collateral born lived => if born.addYears 65 < death && lived then r else 0
  | .other => 0

/-- A sister of sixty-five and a half who lived with the deceased has the reduction; a sister who turns sixty-five on the day of the death has it not. -/
theorem sister_of_sixty_five :
    homeReduction (.collateral ⟨1961, 1, 10⟩ true) ⟨2026, 7, 10⟩ (euros 100000) = euros 95000 ∧ homeReduction (.collateral ⟨1961, 7, 10⟩ true) ⟨2026, 7, 10⟩ (euros 100000) = 0 := by decide

/-- Whether the goods with the reduction were kept long enough. -/
def keptLongEnough (death : Date) (disposed heirDied : Option Date) : Bool :=
  match disposed with
  | none => true
  | some d => decide (death.addYears 10 ≤ d) || (match heirDied with | some h => decide (h ≤ d) | none => false)

/-- Family business or shares exempt in the wealth tax: 95 per cent of the value, without limit. The spouse and descendants, and ascendants and collaterals up to the third degree only when there are no descendants.
    [L:1987:29 art. 20] «a los que sea de aplicación la exención regulada en el apartado octavo del artículo 4 de la Ley 19/1991» «otra del 95 por 100 del mencionado valor»
    «cuando no existan descendientes o adoptados, la reducción será de aplicación a las adquisiciones por ascendientes, adoptantes y colaterales, hasta el tercer grado» «En todo caso, el cónyuge supérstite tendrá derecho a la reducción del 95 por 100.» -/
def businessReduction (k : Kin) (deceasedHasDescendants : Bool) (value : NatCents) : NatCents :=
  let r := applyBpsHalfUp value 9500
  match k with
  | .descendant _ | .spouse => r
  | .ascendantOrAdopter | .collateralUpToThird => if deceasedHasDescendants then 0 else r
  | .byMarriage | .distantOrStranger => 0

/-- Gift of the business during life: the donor is 65 or unable to work, gives up the management and its pay, and the donee keeps it for ten years.
    [L:1987:29 art. 20] «Que el donante tuviese sesenta y cinco o más años o se encontrase en situación de incapacidad permanente, en grado de absoluta o gran invalidez.» «si el donante viniere ejerciendo funciones de dirección, dejara de ejercer y de percibir remuneraciones por el ejercicio
    de dichas funciones desde el momento de la transmisión» «durante los diez años siguientes a la fecha de la escritura pública de donación, salvo que falleciera dentro de este plazo» -/
def businessGiftReduced (toSpouseOrDescendant exemptInWealthTax : Bool) (donorAge : Nat) (donorIncapable donorStillManages : Bool) : Bool :=
  toSpouseOrDescendant && exemptInWealthTax && (decide (65 ≤ donorAge) || donorIncapable) && !donorStillManages

/-- Any younger descendant has at least the reduction of an older one. -/
theorem younger_gets_more (a b : Nat) (h : a ≤ b) : (Kin.descendant b).reduction ≤ (Kin.descendant a).reduction := by
  simp only [Kin.reduction, NatCents] at *; omega

/-- The highest reduction for age is reached at 13; younger children get no more. -/
theorem age_reduction_ends_at_13 : (Kin.descendant 13).reduction = (Kin.descendant 0).reduction ∧ (Kin.descendant 14).reduction < (Kin.descendant 13).reduction := by decide

/-! ## Scale -/

/-- State scale, in cents.
    [L:1987:29 art. 21] «Si la Comunidad Autónoma no hubiese aprobado la escala a que se refiere el apartado anterior o si aquélla no hubiese asumido competencias normativas en materia de Impuesto sobre Sucesiones y Donaciones o no resultase aplicable a los sujetos pasivos la normativa propia de
    la Comunidad» «0,00 | | 7.993,46 | 7,65» «797.555,08 | 199.291,40 | en adelante | 34,00» -/
def stateScale : ProgressiveSchedule :=
  ⟨765, [⟨799346, 61150, 850⟩, ⟨1598091, 129043, 935⟩, ⟨2396836, 203726, 1020⟩, ⟨3195581, 285198, 1105⟩, ⟨3994326, 373459, 1190⟩, ⟨4793072, 468510, 1275⟩,
    ⟨5591817, 570350, 1360⟩, ⟨6390562, 678979, 1445⟩, ⟨7189307, 794398, 1530⟩, ⟨7988052, 916606, 1615⟩, ⟨11975767, 1560622, 1870⟩, ⟨15963483, 2306325, 2125⟩,
    ⟨23938913, 4001104, 2550⟩, ⟨39877754, 8065508, 2975⟩, ⟨79755508, 19929140, 3400⟩]⟩

/-- The printed amounts are rounded to the cent, so the scale is not exact; it is enough that no bracket starts below the end of the one before. -/
def Rising (lower base rate : Nat) : List TaxBracket → Prop
  | [] => True
  | b :: rest => lower ≤ b.lowerBound ∧ base + ((b.lowerBound - lower) * rate) / 10000 ≤ b.baseTax ∧ Rising b.lowerBound b.baseTax b.marginalRateBps rest

theorem base_le_eval (lower base rate : Nat) (bs : List TaxBracket) (h : Rising lower base rate bs) (x : Nat) : base ≤ evalBracketsAux lower base rate bs x := by
  induction bs generalizing lower base rate with
  | nil => exact Nat.le_add_right _ _
  | cons b rest ih =>
    unfold evalBracketsAux
    obtain ⟨_, h2, h3⟩ := h
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h2) (ih _ _ _ h3)

theorem rising_monotone (lower base rate : Nat) (bs : List TaxBracket) (h : Rising lower base rate bs) {x y : Nat} (hxy : x ≤ y) :
    evalBracketsAux lower base rate bs x ≤ evalBracketsAux lower base rate bs y := by
  have within (l r c a b : Nat) (hab : a ≤ b) : c + ((a - l) * r) / 10000 ≤ c + ((b - l) * r) / 10000 :=
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.sub_le_sub_right hab l))) c
  induction bs generalizing lower base rate with
  | nil => exact within _ _ _ _ _ hxy
  | cons b rest ih =>
    obtain ⟨_, h2, h3⟩ := h
    unfold evalBracketsAux
    by_cases hx : x ≤ b.lowerBound
    · by_cases hy : y ≤ b.lowerBound
      · simp only [hx, hy, ite_true]; exact within _ _ _ _ _ hxy
      · simp only [hx, hy, ite_true, ite_false]
        exact Nat.le_trans (within _ _ _ _ _ hx) (Nat.le_trans h2 (base_le_eval _ _ _ _ h3 y))
    · have hy : ¬ y ≤ b.lowerBound := fun hc => hx (Nat.le_trans hxy hc)
      simp only [hx, hy, ite_false]
      exact ih _ _ _ h3

theorem state_scale_rises {x y : NatCents} (h : x ≤ y) : stateScale.eval x ≤ stateScale.eval y := by
  refine rising_monotone _ _ _ _ ?_ h
  simp [stateScale, Rising]

/-! ## Multipliers by earlier wealth -/

/-- Multiplier in ten-thousandths for one step of the wealth that the receiver had before.
    [L:1987:29 art. 22] «De 0 a 402.678,11 .......................................... | 1,0000 | 1,5882 | 2,0000» «De más de 402.678,11 a 2.007.380,43...... | 1,0500 | 1,6676 | 2,1000» «De más de 2.007.380,43 a 4.020.770,98... | 1,1000 | 1,7471 | 2,2000»
    «Más de 4.020.770,98...................................... | 1,2000 | 1,9059 | 2,4000» -/
def multiplier (g : Group) (step : Fin 4) : Nat :=
  match g, step with
  | .I, 0 | .II, 0 => 10000 | .I, 1 | .II, 1 => 10500 | .I, 2 | .II, 2 => 11000 | .I, 3 | .II, 3 => 12000
  | .III, 0 => 15882 | .III, 1 => 16676 | .III, 2 => 17471 | .III, 3 => 19059
  | .IV, 0 => 20000 | .IV, 1 => 21000 | .IV, 2 => 22000 | .IV, 3 => 24000

/-- Tax by the state multipliers. When a cent more of wealth moves up a step, the extra tax is cut to the wealth above the step.
    [L:1987:29 art. 22] «sea mayor que la que exista entre el importe del patrimonio preexistente tenido en cuenta para la liquidación y el importe máximo del tramo de patrimonio preexistente que motivaría la aplicación del citado coeficiente multiplicador inferior, aquélla se reducirá en el
    importe del exceso» «se excluirá el valor de los bienes y derechos por cuya adquisición se haya satisfecho el impuesto como consecuencia de una donación anterior realizada por el causante» «se incluirá el valor de los bienes y derechos que el cónyuge que hereda perciba como consecuencia de la
    disolución de la sociedad conyugal» -/
def stateTax (g : Group) (wealthBefore scaleTax : NatCents) : NatCents :=
  let at_ (s : Fin 4) : NatCents := scaleTax * multiplier g s / 10000
  if wealthBefore ≤ 40267811 then at_ 0
  else if wealthBefore ≤ 200738043 then min (at_ 1) (at_ 0 + (wealthBefore - 40267811))
  else if wealthBefore ≤ 402077098 then min (at_ 2) (at_ 1 + (wealthBefore - 200738043))
  else min (at_ 3) (at_ 2 + (wealthBefore - 402077098))

/-- One cent above the first step costs at most one cent. -/
theorem no_jump_in_wealth (g : Group) (t : NatCents) : stateTax g 40267812 t ≤ stateTax g 40267811 t + 1 := by
  simp [stateTax]; exact Nat.min_le_right _ _

/-- A stranger pays twice what a child pays on the same scale tax, and the difference in reductions comes on top. -/
theorem stranger_pays_double (t : NatCents) : stateTax .IV 0 t = 2 * stateTax .II 0 t := by
  simp only [stateTax, multiplier, NatCents, Nat.zero_le, ite_true] at *; omega

/-- State tax at death for kinship reduction only: a child of 30, a brother and a friend inherit 100,000 euros each. -/
theorem three_heirs :
    let tax (k : Kin) := stateTax k.group 0 (stateScale.eval (euros 100000 - k.reduction))
    tax (.descendant 30) = 983832 ∧ tax .collateralUpToThird = 1766778 ∧ tax .distantOrStranger = 2483070 := by decide

/-- The kinship reductions are written only for acquisitions at death. For a gift the state law gives none, so a parent's gift of what an heir would inherit free of tax is taxed from the first euro. Where a region has its own rules they may differ.
    [L:1987:29 art. 20] «En las adquisiciones por título de donación o equiparable, si la Comunidad Autónoma no hubiese regulado las reducciones a que se refiere el apartado 1 o no resultase aplicable a los sujetos pasivos la normativa propia de la Comunidad, la base liquidable coincidirá, en todo
    caso, con la imponible, salvo lo dispuesto en los siguientes apartados» -/
def stateKinReduction (g : Gain) (k : Kin) : NatCents :=
  match g with
  | .gift => 0
  | _ => k.reduction

theorem gift_dearer_than_inheritance :
    let tax (g : Gain) := stateTax .II 0 (stateScale.eval (1595687 - stateKinReduction g (.descendant 30)))
    tax .inheritance = 0 ∧ tax .gift = 128838 := by decide

/-! ## The region's own rules -/

/-- What the region that applies has enacted; `none`: nothing, and the state rule stands. -/
structure RegionalRules where
  kinReduction : Option (Kin → NatCents)
  scale : Option ProgressiveSchedule
  /-- Tax from group, earlier wealth and scale tax. -/
  multiplied : Option (Group → NatCents → NatCents → NatCents)
  /-- Rebate on the tax, in basis points; it comes last. -/
  rebate : BasisPoints

/-- [L:1987:29 art. 20] «hayan sido aprobadas por la Comunidad Autónoma» «Estas reducciones se practicarán por el siguiente orden: en primer lugar, las del Estado y, a continuación, las de las Comunidades Autónomas.»
    [L:1987:29 art. 21] «la escala que, conforme a lo previsto en la Ley 21/2001, de 27 de diciembre» «haya sido aprobada por la Comunidad Autónoma»
    [L:1987:29 art. 22] «hayan sido aprobados por la Comunidad Autónoma y del grupo, según el grado de parentesco, señalado en el artículo 20»
    [L:1987:29 art. 23] «Estas deducciones y bonificaciones autonómicas se aplicarán con posterioridad a las reguladas por la normativa del Estado.» -/
def taxAtDeath (r : RegionalRules) (k : Kin) (wealthBefore base otherReductions : NatCents) : NatCents :=
  let red := (r.kinReduction.getD Kin.reduction) k + otherReductions
  let scaleTax := (r.scale.getD stateScale).eval (base - red)
  let t := (r.multiplied.getD stateTax) k.group wealthBefore scaleTax
  t - applyBpsFloor t r.rebate

def noRegionalRules : RegionalRules := ⟨none, none, none, 0⟩

/-- The same child pays 9,838.32 euros under the state rules and 98.39 with a rebate of 99 per cent: the region decides nearly everything. -/
theorem region_decides :
    taxAtDeath noRegionalRules (.descendant 30) 0 (euros 100000) 0 = 983832 ∧ taxAtDeath { noRegionalRules with rebate := 9900 } (.descendant 30) 0 (euros 100000) 0 = 9839 := by decide

/-- Whose regional rules. `R` is a region. -/
structure Case (R : Type) where
  /-- Region in which the deceased had his home for most days of the last five years; `none` if he was not resident in Spain. -/
  deceasedHome : Option R
  /-- The same for the receiver. -/
  receiverHome : Option R
  /-- Region of the immovable that is given, or of the highest value of the estate in Spain. -/
  goodsIn : Option R
  /-- For movables given to a non-resident: where they were for most days of five years. -/
  movablesIn : Option R

/-- [L:2009:22 art. 32] «en el territorio donde el causante tenga su residencia habitual a la fecha del devengo» «En el caso del impuesto que grava las donaciones de bienes inmuebles, cuando éstos radiquen en el territorio de esa Comunidad Autónoma.» «en el territorio donde el donatario tenga su
    residencia habitual a la fecha del devengo» «se aplicará la normativa de la Comunidad Autónoma en la que el causante o donatario hubiere tenido su residencia habitual conforme a lo previsto en el artículo 28.1.1º.b) de esta Ley»
    [L:2009:22 art. 28] «Del período de los cinco años inmediatos anteriores, contados de fecha a fecha, que finalice el día anterior al de devengo, en el Impuesto sobre Sucesiones y Donaciones.»
    [L:1987:29 art. da-2] «si el causante hubiera sido no residente en España, los contribuyentes tendrán derecho a la aplicación de la normativa propia aprobada por la Comunidad Autónoma en donde se encuentre el mayor valor de los bienes y derechos del caudal relicto situados en España. Si no
    hubiera ningún bien o derecho situado en España, se aplicará a cada sujeto pasivo la normativa de la Comunidad Autónoma en que resida» «los contribuyentes no residentes tendrán derecho a la aplicación de la normativa propia aprobada por la Comunidad Autónoma donde radiquen los referidos
    bienes inmuebles» «los contribuyentes residentes en España tendrán derecho a la aplicación de la normativa propia aprobada por la Comunidad Autónoma en la que residan» «donde hayan estado situados los referidos bienes muebles un mayor número de días del período de los cinco años inmediatos
    anteriores» -/
def Case.atDeath {R : Type} (c : Case R) : Option R :=
  match c.deceasedHome, c.goodsIn with
  | some r, _ => some r
  | none, some r => some r
  | none, none => c.receiverHome

def Case.giftOfImmovable {R : Type} (c : Case R) (inSpain : Bool) : Option R := if inSpain then c.goodsIn else c.receiverHome

def Case.giftOfMovables {R : Type} (c : Case R) : Option R := c.receiverHome.or c.movablesIn

/-- The heir's own home decides nothing while the deceased was resident: brothers from three regions pay by one law. For money given the donee's home decides instead. -/
theorem heirs_home_irrelevant {R : Type} (c : Case R) (r : R) (x : Option R) (h : c.deceasedHome = some r) : ({ c with receiverHome := x } : Case R).atDeath = some r := by
  simp [Case.atDeath, h]

/-! ## Several gifts -/

/-- Whether an earlier gift from the same person counts with a later one: three years between gifts, four before an inheritance. Agreements on a future inheritance count alike.
    [L:1987:29 art. 30] «que se otorguen por un mismo donante a un mismo donatario» «todas ellas dentro del plazo de tres años, a contar desde la fecha de cada una, se considerarán como una sola transmisión a los efectos de la liquidación del impuesto» -/
def countsTogether (earlier later : Date) (laterIsInheritance : Bool) : Bool :=
  decide (earlier ≤ later) && decide (later ≤ earlier.addYears (if laterIsInheritance then yearsOfGiftsBeforeDeath else 3))

/-- Scale tax on the later one: the average rate of the sum, on the later base only.
    [L:1987:29 art. 30] «se aplicará, a la base liquidable de la actual adquisición, el tipo medio correspondiente a la base liquidable teórica del total de las adquisiciones acumuladas» -/
def scaleTaxWithEarlier (s : ProgressiveSchedule) (earlier later : NatCents) : NatCents := s.eval (earlier + later) * later / (earlier + later)

/-- Two gifts of 50,000 euros: the second costs 4,948.93 of scale tax if the first is over three years old, and 6,207.67 if not. -/
theorem second_gift :
    stateScale.eval (euros 50000) = 494893 ∧ scaleTaxWithEarlier stateScale (euros 50000) (euros 50000) = 620767 := by decide

/-! ## Usufruct -/

/-- Hundredths of the full value. For life: 70 under twenty years of age, one less for each year more, never under 10. For a time: 2 a year, 70 at most; a time under a year counts as one, other fractions are dropped.
    [L:1987:29 art. 26] «en razón del 2 por 100 por cada período de un año, sin exceder del 70 por 100» «el valor es igual al 70 por 100 del valor total de los bienes cuando el usufructuario cuente menos de veinte años, minorando a medida que aumenta la edad, en la proporción de un 1 por 100 menos por
    cada año más, con el límite mínimo del 10 por 100 del valor total»
    [RD:1991:1629 art. 49] «el usufructo por tiempo inferior a un año se computará en el 2 por 100 del valor de los bienes» -/
def lifeUsufruct (age : Nat) : Nat := max 10 (min 70 (89 - age))
def temporaryUsufruct (wholeYears : Nat) : Nat := min 70 (2 * max 1 wholeYears)

/-- [L:1987:29 art. 26] «El valor del derecho de nuda propiedad se computará por la diferencia entre el valor del usufructo y el valor total de los bienes.» «la nuda propiedad se valorará aplicando, de las reglas anteriores, aquella que le atribuya menor valor»
    «aplicar al 75 por 100 del valor de los bienes sobre los que fueron impuestos las reglas correspondientes a la valoración de los usufructos temporales o vitalicios» -/
def bareProperty (value : NatCents) (usufructPercent : Nat) : NatCents := value - value * usufructPercent / 100
def rightOfUse (value : NatCents) (usufructPercent : Nat) : NatCents := value * 75 / 100 * usufructPercent / 100

theorem usufruct_bounds (age : Nat) : 10 ≤ lifeUsufruct age ∧ lifeUsufruct age ≤ 70 := by unfold lifeUsufruct; omega

theorem parts_make_the_whole (v : NatCents) (age : Nat) : v * lifeUsufruct age / 100 + bareProperty v (lifeUsufruct age) = v := by
  have h1 : v * lifeUsufruct age ≤ v * 100 := Nat.mul_le_mul_left v (Nat.le_trans (usufruct_bounds age).2 (by decide))
  have h2 : v * lifeUsufruct age / 100 ≤ v := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using h1)
  unfold bareProperty
  exact Nat.add_sub_cancel' h2

/-- Widow of 65: 24 per cent; at 79 and above the lowest value. -/
theorem widows : lifeUsufruct 65 = 24 ∧ lifeUsufruct 19 = 70 ∧ lifeUsufruct 20 = 69 ∧ lifeUsufruct 79 = 10 ∧ lifeUsufruct 95 = 10 := by decide

/-! ## Waiver of the inheritance -/

inductive WaiverKind where
  /-- Pure, simple and for nothing: in nobody's favour. -/
  | pure
  /-- For a named person, or for a price. -/
  | forNamedPerson
  deriving DecidableEq, Repr

/-- Who pays what: a pure waiver leaves one tax, on the one who takes the share, with the worse of the two kinships; a waiver for a named person is two transfers.
    [L:1987:29 art. 28] «los beneficiarios de la misma tributarán por la adquisición de la parte repudiada o renunciada» «En cuanto al parentesco con el causante, se tendrá en cuenta el del renunciante o el del que repudia cuando tenga señalado uno superior al que correspondería al beneficiario.»
    «En los demás casos de renuncia en favor de persona determinada, se exigirá el impuesto al renunciante, sin perjuicio de lo que deba liquidarse, además, por la cesión o donación de la parte renunciada.» -/
def taxedTransfers : WaiverKind → Nat
  | .pure => 1
  | .forNamedPerson => 2

def multiplierAfterWaiver (waiving taking : Group) (step : Fin 4) : Nat := max (multiplier waiving step) (multiplier taking step)

/-- A brother who waives for the children of the deceased does them harm: they pay on that share as if they were his group. -/
theorem waiver_brings_worse_kinship (s : Fin 4) : multiplier .II s < multiplierAfterWaiver .III .II s := by
  match s with
  | 0 | 1 | 2 | 3 => decide

/-- Gifts with a counter-performance.
    [L:1987:29 art. 29] «Si existieran recíprocas prestaciones o se impusiera algún gravamen al donatario, tributarán por el mismo concepto solamente por la diferencia.» -/
def baseOfChargedGift (value charge : NatCents) : NatCents := value - charge

/-! ## Partition, and papers not presented -/

/-- However the heirs share the estate, each is taxed on his equal share under the will or the law.
    [L:1987:29 art. 27] «cualesquiera que sean las particiones y adjudicaciones que los interesados hagan, se considerará para los efectos del impuesto como si se hubiesen hecho con estricta igualdad y con arreglo a las normas reguladoras de la sucesión» -/
def taxedShare (due _allotted : NatCents) : NatCents := due

/-- Whether an heir's excess is charged by the rules of the transfer tax: on the values declared, any difference from his title; on the values checked, only an excess of more than half over what he was due, and not if the declared values reached those of the wealth tax.
    [L:1987:29 art. 27] «Se liquidarán excesos de adjudicación, según las normas establecidas en el Impuesto sobre Transmisiones Patrimoniales y Actos Jurídicos Documentados cuando existan diferencias, según el valor declarado, en las adjudicaciones efectuadas a los herederos o legatarios, en relación con el título hereditario»
    [RD:1991:1629 art. 56] «exceda en más del 50 por 100 del valor que le correspondería en virtud de su título, salvo en el supuesto de que los valores declarados, para cada uno de los bienes inventariados, sean iguales o superiores a los que resultarían de la aplicación de las reglas del Impuesto sobre el Patrimonio» -/
def excessCharged (declaredAllotted declaredDue checkedAllotted checkedDue : NatCents) (declaredReachesWealthTaxValues : Bool) : Bool :=
  decide (declaredDue < declaredAllotted) || (decide (3 * checkedDue < 2 * checkedAllotted) && !declaredReachesWealthTaxValues)

/-- An excess that only the check of values brings to light is free up to one half. -/
theorem excess_by_check :
    excessCharged (euros 100000) (euros 100000) (euros 150000) (euros 100000) false = false ∧ excessCharged (euros 100000) (euros 100000) (euros 150001) (euros 100000) false = true := by decide

/-- A deed of inheritance or gift opens no register and has no effect in a public office before it has been presented for the tax.
    [L:1987:29 art. 33] «no se admitirán ni surtirán efecto en oficinas o registros públicos sin que conste la presentación del documento ante los órganos competentes para su liquidación, salvo lo previsto en la legislación hipotecaria o autorización expresa de la Administración» -/
def admittedInPublicOffice (presented mortgageLawAllows expresslyAuthorised : Bool) : Bool := presented || mortgageLawAllows || expresslyAuthorised

/-! ## Time -/

/-- Day on which the tax is born. A condition or term puts it off.
    [L:1987:29 art. 24] «el impuesto se devengará el día del fallecimiento del causante o del asegurado o cuando adquiera firmeza la declaración de fallecimiento del ausente» «No obstante, en las adquisiciones producidas en vida del causante como consecuencia de contratos y pactos sucesorios, el impuesto se devengará el día en que se cause o celebre dicho acuerdo.»
    «se entenderá siempre realizada el día en que dichas limitaciones desaparezcan» -/
def dueDay (event : Date) (conditionEnds : Option Date) : Date := conditionEnds.getD event

/-- Last day to declare: six months from the death, thirty working days from the day after a gift. The six months also run from the death of a usufructuary for who then gets the use, even if the right was split by a gift.
    [RD:1991:1629 art. 67] «en el de seis meses, contados desde el día del fallecimiento del causante o desde aquel en que adquiera firmeza la declaración de fallecimiento» «en el de treinta días hábiles, a contar desde el siguiente a aquel en que se cause el acto o contrato»
    «El mismo plazo será aplicable a las adquisiciones del usufructo pendientes del fallecimiento del usufructuario» -/
def declarationLastDay (p : Place) (g : Gain) (event : Date) : Date :=
  match g with
  | .gift => adminDaysExpiry p event 30
  | _ => adminExpiry p event (.months 6)

theorem deadlines :
    declarationLastDay Place.plain .inheritance ⟨2026, 1, 15⟩ = ⟨2026, 7, 15⟩ ∧ declarationLastDay Place.plain .gift ⟨2026, 1, 15⟩ = ⟨2026, 2, 26⟩ := by decide

/-- Extension by six more months at death: asked within the first five months, granted if a month passes without an answer, with interest for the delay.
    [RD:1991:1629 art. 68] «por un plazo igual al señalado para su presentación» «dentro de los cinco primeros meses del plazo de presentación» «Transcurrido un mes desde la presentación de la solicitud sin que se hubiese notificado acuerdo, se entenderá concedida la prórroga.»
    «llevará aparejada la obligación de satisfacer el interés de demora correspondiente» -/
def extensionInTime (death asked : Date) : Bool := decide (asked ≤ civilExpiry death (.months 5))
def extensionGranted (asked today : Date) (answer : Option Bool) : Bool := answer.getD (decide (civilExpiry asked (.months 1) < today))

/-- Last day after the extension was granted: six months more, from the end of the first six. After it was refused: as many days more as passed from the day after the request to the notice of the refusal.
    [RD:1991:1629 art. 68] «La prórroga concedida comenzará a contarse desde que finalice el plazo de seis meses establecido en el artículo 67.1, a)» «el plazo de presentación se entenderá ampliado en los días transcurridos desde el siguiente al de la presentación de la solicitud hasta el de notificación del acuerdo denegatorio» -/
def lastDayGranted (p : Place) (death : Date) : Date := adminExpiry p (civilExpiry death (.months 6)) (.months 6)
def lastDayRefused (p : Place) (death asked refusalNotified : Date) : Date :=
  rollForward p.adminDay searchDays ((civilExpiry death (.months 6)).addDays (asked.daysBetween refusalNotified))

/-- Asked on 1 June and refused on 21 June: twenty days more than 15 July. -/
theorem refused_extension :
    lastDayRefused Place.plain ⟨2026, 1, 15⟩ ⟨2026, 6, 1⟩ ⟨2026, 6, 21⟩ = ⟨2026, 8, 4⟩ ∧ lastDayGranted Place.plain ⟨2026, 1, 15⟩ = ⟨2027, 1, 15⟩ := by decide

/-- Self-assessment is a duty in fourteen named regions and before the state agency; elsewhere the taxpayer may choose a plain declaration.
    [L:1987:29 art. 31] «vendrán obligados a presentar una declaración tributaria» «No obstante lo anterior, podrán optar por presentar una autoliquidación»
    [L:1987:29 art. 34] «se establece el régimen de autoliquidación del impuesto con carácter obligatorio en las siguientes Comunidades Autónomas»
    [L:1987:29 art. da-2] «vendrán obligados a presentar una autoliquidación» -/
def selfAssessmentDuty (namedRegion stateAgency : Bool) : Bool := namedRegion || stateAgency

/-- Payment may be put off by a year, or split in five yearly parts with security, if the estate has no cash or goods easy to sell; for a family business or the main home of the deceased by five years without interest, and then ten half-yearly parts.
    [L:1987:29 art. 38] «siempre que no exista inventariado efectivo o bienes de fácil realización suficientes para el abono de las cuotas liquidadas y se solicite antes de expirar el plazo reglamentario de pago» «en cinco anualidades como máximo»
    [L:1987:29 art. 39] «durante los cinco años siguientes al día en que termine el plazo para el pago, con obligación de constituir caución suficiente y sin que proceda el abono de intereses durante el período de aplazamiento» «en diez plazos semestrales»
    [L:1987:29 art. 37] «Sin perjuicio de lo dispuesto en los artículos siguientes de esta sección, en el Impuesto sobre Sucesiones y Donaciones serán aplicables las normas sobre aplazamiento y fraccionamiento de pago establecidas en el Reglamento General de Recaudación» -/
def yearsUntilFullyPaid (businessOrMainHome : Bool) : Nat := if businessOrMainHome then 5 + 10 / 2 else 5

end SpanishLaw.Tax.InheritanceAndGift
