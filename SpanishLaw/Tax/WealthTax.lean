import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Tax.InheritanceAndGift

/-!
# Wealth tax and the solidarity tax on great fortunes

The yearly tax on net wealth, its exemptions, values, state scale and joint limit with the income tax; the state tax above three million euros, which was made for two years and stands until a reform. Usufructs are valued as in `InheritanceAndGift`.

COVERS L:1991:19 1, 3-5, 7-10, 12-19, 25, 28-31, 37, da-4
COVERS L:2022:38 3
COVERS RDL:2023:8 da-5
COVERS L:2009:22 31, 47
LEFT OUT L:1991:19 2, 6: regional treaties, representatives of non-residents
LEFT OUT L:1991:19 4: historical heritage and art, pension products beyond the plan, own patents, state debt held by non-residents
LEFT OUT L:1991:19 5: officials abroad
LEFT OUT L:1991:19 8: sale with reserved ownership
LEFT OUT L:1991:19 10: buildings under construction, time shares
LEFT OUT L:1991:19 11: books of an individual business
LEFT OUT L:1991:19 13-19: funds, cooperatives, unpaid capital, annuities, definition of art
LEFT OUT L:1991:19 25: a mortgage beside the price that it secures
LEFT OUT L:1991:19 20-24, 26, 27: references to the transfer tax, other goods at market price, expert valuation
LEFT OUT L:1991:19 31: joint returns of a family, dividends of old companies
LEFT OUT L:1991:19 32-36, 38-40: tax paid abroad, Ceuta and Melilla, form of the return, penalties
LEFT OUT RDL:2023:8 da-5: the levies on energy and banks for 2024
LEFT OUT L:2022:38 2: levy on banks for 2023 and 2024
LEFT OUT L:2022:38 3: joint returns, representatives, Basque Country and Navarre, exceptions to the duty to file
-/

namespace SpanishLaw.Tax.WealthTax

open SpanishLaw.Core SpanishLaw.Tax.InheritanceAndGift

/-! ## Who, and on what -/

/-- Net wealth: goods and rights less charges and debts; never below nothing for the tax. Only natural persons are taxed.
    [L:1991:19 art. 1] «con deducción de las cargas y gravámenes que disminuyan su valor, así como de las deudas y obligaciones personales de las que deba responder» -/
def netWealth (goods debts : NatCents) : NatCents := goods - debts

inductive Reach where
  /-- All net wealth, anywhere. -/
  | worldwide
  /-- Goods and rights in Spain only. -/
  | spanishGoods
  deriving DecidableEq, Repr

/-- [L:1991:19 art. 5] «las personas físicas que tengan su residencia habitual en territorio español, exigiéndose el impuesto por la totalidad de su patrimonio neto con independencia del lugar donde se encuentren situados los bienes» «podrá optar por seguir tributando por obligación personal en España»
    «cualquier otra persona física por los bienes y derechos de que sea titular cuando los mismos estuvieran situados, pudieran ejercitarse o hubieran de cumplirse en territorio español»
    [L:1991:19 art. 29] «El Impuesto se devengará el 31 de diciembre de cada año y afectará al patrimonio del cual sea titular el sujeto pasivo en dicha fecha.» -/
def reach (residentOn31December choseToStayAfterLeaving : Bool) : Reach := if residentOn31December || choseToStayAfterLeaving then .worldwide else .spanishGoods

/-- A non-resident's unlisted shares are goods in Spain when at least half of the company's assets, at market value, are Spanish immovables.
    [L:1991:19 art. 5] «no negociados en mercados organizados, cuyo activo esté constituido en al menos el 50 por ciento, de forma directa o indirecta, por bienes inmuebles situados en territorio español» -/
def unlistedSharesInSpain (spanishImmovables assets : NatCents) : Bool := decide (assets ≤ 2 * spanishImmovables)

/-- Which region's rules. A non-resident may choose those of the region with most of his Spanish wealth.
    [L:2009:22 art. 31] «aquellos sujetos pasivos que tengan su residencia habitual en dicho territorio»
    [L:1991:19 art. da-4] «tendrán derecho a la aplicación de la normativa propia aprobada por la Comunidad Autónoma donde radique el mayor valor de los bienes y derechos de que sean titulares y por los que se exija el impuesto» -/
def region {R : Type} (home mostGoods : Option R) : Option R := home.or mostGoods

/-- Share of each spouse in a thing: half of the common ones unless another share is shown.
    [L:1991:19 art. 7] «se atribuirá por mitad a cada uno de ellos, salvo que se justifique otra cuota de participación» -/
def spouseShare (value : NatCents) (shownBps : Option BasisPoints) : NatCents := applyBpsHalfUp value (shownBps.getD 5000)

/-! ## Values -/

/-- A thing owned. -/
inductive Asset where
  /-- Immovable: cadastral value, value found by the administration for other taxes, price paid. -/
  | immovable (cadastral foundByAdministration price : NatCents)
  /-- Account: balance on 31 December and average of the last quarter, reckoned without the money taken out to buy goods still owned or to pay debts, nor money from a loan of that quarter (which is then no debt either). -/
  | account (balance average : NatCents)
  /-- Listed shares or bonds, not those of collective investment: average of the fourth quarter. -/
  | listed (averagePrice : NatCents)
  /-- Bonds and other loans not listed: nominal value with any premium on repayment. -/
  | loanGiven (nominal premium : NatCents)
  /-- Shares not listed: whether the last balance sheet passed an audit; nominal value, book value, average yearly profit of three years. -/
  | unlisted (audited : Bool) (nominal book averageProfit : NatCents)
  /-- Life insurance: surrender value (`none`: the policyholder may not surrender all of it), the mathematical reserve, and whether it is a temporary cover of death, disability or like risks only. -/
  | lifeInsurance (surrender : Option NatCents) (reserve : NatCents) (temporaryRiskOnly : Bool)
  /-- Jewels, cars, boats, aircraft, art: market value. -/
  | luxury (market : NatCents)
  deriving DecidableEq, Repr

/-- [L:1991:19 art. 10] «Por el mayor valor de los tres siguientes: El valor catastral, el determinado o comprobado por la Administración a efectos de otros tributos o el precio, contraprestación o valor de la adquisición.»
    [L:1991:19 art. 12] «se computarán por el saldo que arrojen en la fecha del devengo del Impuesto, salvo que aquél resultase inferior al saldo medio correspondiente al último trimestre del año, en cuyo caso se aplicará este último»
    «no se computarán los fondos retirados para la adquisición de bienes y derechos que figuren en el patrimonio o para la cancelación o reducción de deudas»
    [L:1991:19 art. 14] «se valorarán por su nominal, incluidas, en su caso, las primas de amortización o reembolso»
    [L:1991:19 art. 15] «se computarán según su valor de negociación media del cuarto trimestre de cada año»
    [L:1991:19 art. 16] «el valor teórico resultante del último balance aprobado, siempre que éste, bien de manera obligatoria o voluntaria, haya sido sometido a revisión y verificación y el informe de auditoría resultara favorable»
    «la valoración se realizará por el mayor valor de los tres siguientes: el valor nominal, el valor teórico resultante del último balance aprobado o el que resulte de capitalizar al tipo del 20 por 100 el promedio de los beneficios de los tres ejercicios sociales cerrados con anterioridad»
    [L:1991:19 art. 17] «Los seguros de vida se computarán por su valor de rescate en el momento del devengo del Impuesto.» «el seguro se computará por el valor de la provisión matemática en la citada fecha en la base imponible del tomador»
    «no se aplicará a los contratos de seguro temporales que únicamente incluyan prestaciones en caso de fallecimiento o invalidez u otras garantías complementarias de riesgo»
    [L:1991:19 art. 18] «se computarán por el valor de mercado en la fecha de devengo del Impuesto» -/
def Asset.value : Asset → NatCents
  | .immovable c f p => max c (max f p)
  | .account b a => max b a
  | .listed a => a
  | .unlisted audited n b profit => if audited then b else max n (max b (5 * profit))
  | .loanGiven n premium => n + premium
  | .lifeInsurance surrender reserve riskOnly => surrender.getD (if riskOnly then 0 else reserve)
  | .luxury m => m

/-- An audit can only lower the value of a stake, never raise it. -/
theorem audit_never_dearer (n b p : NatCents) : (Asset.unlisted true n b p).value ≤ (Asset.unlisted false n b p).value := by
  simp only [Asset.value, ite_true, Bool.false_eq_true, ite_false]
  exact Nat.le_trans (Nat.le_max_left b _) (Nat.le_max_right n _)

/-- A pure risk policy without surrender value counts for nothing, a savings policy without it for its reserve. -/
theorem risk_policy (r : NatCents) : (Asset.lifeInsurance none r true).value = 0 ∧ (Asset.lifeInsurance none r false).value = r := ⟨rfl, rfl⟩

/-- Emptying the account on 30 December saves nothing by itself: the average counts. Only money that went into goods still owned or into paying debts leaves the average. -/
theorem empty_account (a : NatCents) : (Asset.account 0 a).value = a := Nat.zero_max a

/-- FINDING: the value of an immovable never falls below what was paid for it: a house bought dear in a boom stays at its price for ever, while shares follow their quotation. -/
theorem price_is_a_floor (c f p : NatCents) : p ≤ (Asset.immovable c f p).value := Nat.le_trans (Nat.le_max_right f p) (Nat.le_max_right c _)

/-! ## Exemptions and debts -/

/-- Main home, up to 300,000 euros for each owner.
    [L:1991:19 art. 4] «La vivienda habitual del contribuyente, según se define en el artículo 68.1.3.º de la Ley 35/2006» «hasta un importe máximo de 300.000 euros» -/
def homeCounted (value : NatCents) : NatCents := value - euros 300000

/-- Other goods.
    [L:1991:19 art. 4] «El ajuar doméstico, entendiéndose por tal los efectos personales y del hogar, utensilios domésticos y demás bienes muebles de uso particular del sujeto pasivo, excepto los bienes a los que se refieren los artículos 18 y 19 de esta Ley»
    «Los derechos consolidados de los partícipes y los derechos económicos de los beneficiarios en un plan de pensiones.» «La obra propia de los artistas mientras permanezca en el patrimonio del autor.» -/
inductive Personal where
  | householdGoods | jewelsCarsArt | pensionPlan | ownWorkOfArtist
  deriving DecidableEq, Repr

def Personal.exempt : Personal → Bool
  | .jewelsCarsArt => false
  | _ => true

/-- Stake in a company. -/
structure Stake where
  /-- For more than 90 days of the year over half of the assets were securities or not used in a business. -/
  passiveCompany : Bool
  /-- Share in the capital of the owner, and with spouse, ascendants, descendants and kin of the second degree, in basis points. -/
  own : BasisPoints
  family : BasisPoints
  /-- The owner, or one of that family group if they hold together, really manages the company. -/
  managed : Bool
  /-- Pay of that manager for it, and all his earnings from work and business, leaving out the exempt own business. -/
  managerPay : NatCents
  managerEarnings : NatCents
  deriving DecidableEq, Repr

/-- Family company.
    [L:1991:19 art. 4] «no tenga por actividad principal la gestión de un patrimonio mobiliario o inmobiliario» «durante más de 90 días del ejercicio social» «sea al menos del 5 por 100 computado de forma individual, o del 20 por 100 conjuntamente con su cónyuge, ascendientes, descendientes o colaterales de
    segundo grado» «percibiendo por ello una remuneración que represente más del 50 por 100 de la totalidad de los rendimientos empresariales, profesionales y de trabajo personal»
    «deberán de cumplirse al menos en una de las personas del grupo de parentesco, sin perjuicio de que todas ellas tengan derecho a la exención» -/
def Stake.exempt (s : Stake) : Bool :=
  !s.passiveCompany && (decide (500 ≤ s.own) || decide (2000 ≤ s.family)) && s.managed && decide (s.managerEarnings < 2 * s.managerPay)

/-- Only the part of the value that matches the business assets less their debts.
    [L:1991:19 art. 4] «en la parte que corresponda a la proporción existente entre los activos necesarios para el ejercicio de la actividad empresarial o profesional, minorados en el importe de las deudas derivadas de la misma, y el valor del patrimonio neto de la entidad» -/
def Stake.exemptPart (s : Stake) (value businessNet companyNet : NatCents) : NatCents :=
  if s.exempt then min value (value * businessNet / companyNet) else 0

/-- Pay of exactly half does not suffice. -/
theorem half_is_not_enough :
    (⟨false, 500, 0, true, euros 50000, euros 100000⟩ : Stake).exempt = false ∧ (⟨false, 500, 0, true, euros 50001, euros 100001⟩ : Stake).exempt = true := by decide

/-- Own business of a natural person: used in an activity carried on habitually, personally and directly that is his main source of income.
    [L:1991:19 art. 4] «siempre que ésta se ejerza de forma habitual, personal y directa por el sujeto pasivo y constituya su principal fuente de renta» -/
def ownBusinessExempt (personalAndHabitual mainSourceOfIncome : Bool) : Bool := personalAndHabitual && mainSourceOfIncome

inductive Liability where
  | proved
  | unproved
  /-- Sum guaranteed. `mainDebtorFailed`: the creditor went against the main debtor in vain. `solidary`: bound jointly and severally. `calledUpon`: the right was used against the surety. -/
  | surety (solidary mainDebtorFailed calledUpon : Bool)
  /-- Taken up to buy a good that is wholly exempt. -/
  | forExemptGood
  deriving DecidableEq, Repr

/-- [L:1991:19 art. 25] «Las deudas se valorarán por su nominal en la fecha del devengo del impuesto y sólo serán deducibles siempre que estén debidamente justificadas.» «Las cantidades avaladas, hasta que el avalista esté obligado a pagar la deuda, por haberse ejercitado el derecho contra el deudor principal y resultar este fallido. En el caso de obligación solidaria, las cantidades avaladas no podrán deducirse hasta que se ejercite el derecho contra el avalista.»
    «En ningún caso serán objeto de deducción las deudas contraídas para la adquisición de bienes o derechos exentos.»
    [L:1991:19 art. 9] «No obstante lo dispuesto en el apartado anterior, no se deducirán para la determinación del patrimonio neto las cargas y gravámenes que correspondan a los bienes exentos.» «sólo serán deducibles las cargas y gravámenes que afecten a los bienes y derechos que radiquen en territorio español o puedan ejercitarse o hubieran de cumplirse en el mismo, así como las deudas por capitales invertidos en los indicados bienes»
    `onSpanishGoods`: a charge on goods in Spain, or a debt for money invested in them. -/
def Liability.deductible (l : Liability) (r : Reach) (onSpanishGoods : Bool) : Bool :=
  (r == .worldwide || onSpanishGoods) &&
  match l with
  | .proved => true
  | .surety solidary failed called => if solidary then called else failed
  | .unproved | .forExemptGood => false

/-- A non-resident may not set his debts at home against his flat in Spain. -/
theorem foreign_debt_of_a_non_resident (l : Liability) : l.deductible .spanishGoods false = false := by cases l <;> rfl

/-- Deductible part of a debt for a good that is exempt in part only.
    [L:1991:19 art. 25] «Cuando la exención sea parcial, será deducible, en su caso, la parte proporcional de las deudas.» -/
def partlyExemptDebt (debt value counted : NatCents) : NatCents := if value = 0 then 0 else debt * min counted value / value

/-- A main home of 500,000 euros with a loan of 200,000: 200,000 of the home are counted and 80,000 of the loan, so that 120,000 are left. -/
theorem mortgaged_home :
    homeCounted (euros 500000) = euros 200000 ∧ partlyExemptDebt (euros 200000) (euros 500000) (homeCounted (euros 500000)) = euros 80000 := by decide

/-! ## State scale and minimum -/

/-- [L:1991:19 art. 30] «Si la Comunidad Autónoma no hubiese aprobado la escala a que se refiere el apartado anterior, la base liquidable del Impuesto será gravada a los tipos de la siguiente escala»
    «0,00 334,26 835,63 2.506,86 8.523,36 25.904,35 71.362,33 183.670,29» «0,2 0,3 0,5 0,9 1,3 1,7 2,1 3,5» -/
def stateScale : ProgressiveSchedule :=
  ⟨20, [⟨16712945, 33426, 30⟩, ⟨33425288, 83563, 50⟩, ⟨66849975, 250686, 90⟩, ⟨133699951, 852336, 130⟩, ⟨267399901, 2590435, 170⟩, ⟨534799803, 7136233, 210⟩, ⟨1069599606, 18367029, 350⟩]⟩

/-- Rules of the region; `none`: the state rule. Rebate in basis points.
    [L:2009:22 art. 47] «Mínimo exento.» «Tipo de gravamen.» «Deducciones y bonificaciones de la cuota.»
    [L:1991:19 art. 28] «Si la Comunidad Autónoma no hubiese regulado el mínimo exento a que se refiere el apartado anterior, la base imponible se reducirá en 700.000 euros.» «y a los sujetos pasivos sometidos a obligación real de contribuir» -/
structure Regional where
  minimum : Option NatCents
  scale : Option ProgressiveSchedule
  rebate : BasisPoints
  deriving DecidableEq, Repr

def stateMinimum : NatCents := euros 700000
def noRules : Regional := ⟨none, none, 0⟩

def fullTax (r : Regional) (netWealth : NatCents) : NatCents := (r.scale.getD WealthTax.stateScale).eval (netWealth - r.minimum.getD stateMinimum)

theorem scale_rises {x y : NatCents} (h : x ≤ y) : WealthTax.stateScale.eval x ≤ WealthTax.stateScale.eval y := by
  refine rising_monotone _ _ _ _ ?_ h
  simp [WealthTax.stateScale, Rising]

/-- By the state rules more wealth never bears less tax. -/
theorem wealth_tax_rises {x y : NatCents} (h : x ≤ y) : fullTax noRules x ≤ fullTax noRules y := by
  exact scale_rises (Nat.sub_le_sub_right h _)

/-- A couple who own 1,400,000 euros in halves pay nothing; one owner of all pays 2,790.36. -/
theorem couple : fullTax noRules (euros 700000) = 0 ∧ fullTax noRules (euros 1400000) = 279036 := by decide

/-! ## Limit with the income tax -/

/-- The sum of both taxes stays at 60 per cent of the income tax bases, but at least a fifth of this tax is always due. Gains on goods held over a year stay out of base and tax; so does the part of this tax for goods that by nature give no income.
    [L:1991:19 art. 31] «no podrá exceder, para los sujetos pasivos sometidos al impuesto por obligación personal, del 60 por 100 de la suma de las bases imponibles de este último» «se reducirá la cuota del Impuesto sobre el Patrimonio hasta alcanzar el límite indicado, sin que la reducción pueda exceder del 80 por
    100» «adquiridos o de mejoras realizadas en los mismos con más de un año de antelación a la fecha de transmisión»
    «No se tendrá en cuenta la parte del Impuesto sobre el Patrimonio que corresponda a elementos patrimoniales que, por su naturaleza o destino, no sean susceptibles de producir los rendimientos gravados»
    `unproductive`: that part of the tax. `otherTaxes`: income tax, and for the solidarity tax the wealth tax too. -/
def capped (tax unproductive otherTaxes incomeBase : NatCents) (worldwide : Bool) : NatCents :=
  let limit := incomeBase * 60 / 100
  let excess := (tax - unproductive) + otherTaxes - limit
  if worldwide then tax - min excess (tax * 80 / 100) else tax

/-- The cap never raises the tax and always leaves a fifth. -/
theorem capped_bounds (t u o b : NatCents) (w : Bool) : capped t u o b w ≤ t ∧ t ≤ 5 * capped t u o b w := by
  cases w <;> simp only [capped, NatCents, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

/-- FINDING: the 60 per cent is no ceiling: a rich person without income still pays a fifth of the tax, more than all his income. -/
theorem no_income_still_taxed : capped (euros 100000) 0 0 0 true = euros 20000 := by decide

/-- Tax to pay. The region's rebate comes last. -/
def wealthTax (r : Regional) (netWealth unproductive incomeTax incomeBase : NatCents) (worldwide : Bool) : NatCents :=
  let t := capped (fullTax r netWealth) unproductive incomeTax incomeBase worldwide
  t - applyBpsFloor t r.rebate

/-! ## Solidarity tax on great fortunes -/

/-- The two first years were 2022 and 2023, the law being in force since 29 December 2022. A decree-law keeps the tax until a reform; `reformed`: that reform has come. None appears in the text.
    [L:2022:38 art. 3] «Este impuesto será aplicable en los dos primeros ejercicios en los que se devengue a partir de la fecha de su entrada en vigor.»
    [RDL:2023:8 art. da-5] «Se prorroga la aplicación del Impuesto temporal de solidaridad de las grandes fortunas aprobado por la Ley 38/2022, de 27 de diciembre, en tanto no se produzca la revisión de la tributación patrimonial en el contexto de la reforma del sistema de financiación autonómica.» -/
def solidarityInForce (year : Nat) (reformed : Bool) : Bool := decide (2022 ≤ year) && (decide (year ≤ 2023) || !reformed)

/-- FINDING: the tax that calls itself temporary has no last day: it ends with a reform that no text dates. -/
theorem temporary_without_end (y : Nat) (h : 2022 ≤ y) : solidarityInForce y false = true := by simp [solidarityInForce, h]

/-- [L:2022:38 art. 3] «0,00 | 0,00 | 3.000.000,00 | 0,00 // 3.000.000,00 | 0,00 | 2.347.998,03 | 1,7 // 5.347.998,03 | 39.915,97 | 5.347.998,03 | 2,1 // 10.695.996,06 | 152.223,93 | En adelante | 3,5» -/
def solidarityScale : ProgressiveSchedule := ⟨0, [⟨euros 3000000, 0, 170⟩, ⟨534799803, 3991597, 210⟩, ⟨1069599606, 15222393, 350⟩]⟩

/-- Full tax. The minimum of 700,000 euros is fixed: no region can change it.
    [L:2022:38 art. 3] «un patrimonio neto superior a 3.000.000 de euros» «La base imponible se reducirá, en concepto de mínimo exento, en 700.000 euros.» «El impuesto no podrá ser objeto de cesión a las Comunidades Autónomas.» «los bienes y derechos exentos del Impuesto sobre el Patrimonio»
    «los que lo sean del Impuesto sobre el Patrimonio» -/
def solidarityFull (netWealth : NatCents) : NatCents := if netWealth ≤ euros 3000000 then 0 else solidarityScale.eval (netWealth - stateMinimum)

/-- FINDING: the tax is born above 3,000,000 euros of net wealth, but the minimum and the zero step make it nothing up to 3,700,000: between the two the taxable event has no tax. -/
theorem no_tax_below_3700000 (w : NatCents) (h : w ≤ euros 3700000) : solidarityFull w = 0 := by
  unfold solidarityFull
  split
  · rfl
  · have : w - stateMinimum ≤ euros 3000000 := by simp only [stateMinimum, euros, NatCents] at *; omega
    simp [ProgressiveSchedule.eval, solidarityScale, evalBracketsAux, this]

theorem solidarity_example : solidarityFull (euros 3700001) = 1 ∧ solidarityFull (euros 6000000) = 3910000 := by decide

/-- Payment: under the common limit with the other two taxes, then less the wealth tax really paid.
    [L:2022:38 art. 3] «conjuntamente con las cuotas del Impuesto sobre la Renta de las Personas Físicas y del Impuesto sobre el Patrimonio, no podrá exceder» «se reducirá la cuota de este impuesto hasta alcanzar el límite indicado, sin que la reducción pueda exceder del 80 por 100»
    «el sujeto pasivo podrá deducir la cuota del Impuesto sobre el Patrimonio del ejercicio efectivamente satisfecha» -/
def solidarityDue (afterLimit wealthTaxPaid : NatCents) : NatCents := afterLimit - wealthTaxPaid

/-- A region that forgives its wealth tax does not help its richest: what it does not take, the state takes, as long as the wealth tax would be the lower of the two. -/
theorem regional_rebate_goes_to_the_state (solidarity paid : NatCents) (h : paid ≤ solidarity) : paid + solidarityDue solidarity paid = solidarity := Nat.add_sub_cancel' h

/-- Whoever has paid more wealth tax than that gets nothing back. -/
theorem no_refund (solidarity paid : NatCents) (h : solidarity ≤ paid) : solidarityDue solidarity paid = 0 := Nat.sub_eq_zero_of_le h

/-! ## Who must file -/

/-- Return of the wealth tax: tax to pay, or goods worth over 2,000,000 euros before debts.
    [L:1991:19 art. 37] «resulte a ingresar, o cuando, no dándose esta circunstancia, el valor de sus bienes o derechos, determinado de acuerdo con las normas reguladoras del impuesto, resulte superior a 2.000.000 euros» -/
def mustFile (toPay grossValue : NatCents) : Bool := decide (0 < toPay) || decide (euros 2000000 < grossValue)

/-- Of the solidarity tax: only if there is tax to pay.
    [L:2022:38 art. 3] «Están obligados a presentar declaración los sujetos pasivos cuya cuota tributaria, determinada de acuerdo con las normas reguladoras del impuesto y una vez aplicadas las deducciones o bonificaciones que procedieren, resulte a ingresar.» -/
def mustFileSolidarity (toPay : NatCents) : Bool := decide (0 < toPay)

/-- With a full regional rebate there is no tax to pay, but the return is still due above two millions. -/
theorem rebate_does_not_free_from_filing : wealthTax { noRules with rebate := 10000 } (euros 2500000) 0 0 0 false = 0 ∧ mustFile 0 (euros 2500000) = true := by decide

/-- Goods owned a year before are presumed owned still, unless a transfer or loss is proved.
    [L:1991:19 art. 3] «Se presumirá que forman parte del patrimonio los bienes y derechos que hubieran pertenecido al sujeto pasivo en el momento del anterior devengo, salvo prueba de transmisión o pérdida patrimonial.» -/
def presumedOwned (ownedLastYear transferOrLossProved : Bool) : Bool := ownedLastYear && !transferOrLossProved

end SpanishLaw.Tax.WealthTax
