import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Tax.PersonalIncomeTax

/-!
# Savings, gains and losses in the personal income tax

Set-off, gains and losses, losses that wait, the sale of a home, assets bought before 1995, savings plans, annuities, prizes, the exit tax.
The scale is `PersonalIncomeTax.savingsScale`, for the state half of the tax.

COVERS L:2006:35 33, 35-38, 46-49, 95-bis, 95-ter, da-26, da-33, da-65
COVERS RD:2007:439 8, 41, 41-bis, 42
COVERS RDL:2026:29 df-11
LEFT OUT L:2006:35 7: only savings plans, letter ñ
LEFT OUT L:2006:35 25: the kinds of return; premiums and capital reductions; deferred annuities and life insurance; expenses of art. 26
LEFT OUT L:2006:35 34: improvements, computed apart
LEFT OUT L:2006:35 47: the general base; its set-off is in `generalBase`
LEFT OUT L:2006:35 da-66: the account for the reinvestment of what a home sold to a public body brought
LEFT OUT L:2006:35 14: every rule of time but that for a loan not paid back; sales with a deferred price may be taxed as the instalments fall due
LEFT OUT L:2006:35 33: capital reductions; gifts to the entities of art. 68.3, payment in works of art, protected estates of the disabled
LEFT OUT L:2006:35 36: the donee of a family business takes over value and date of the giver
LEFT OUT L:2006:35 37: funds and listed funds, contributions in kind, splits and mergers, insurance money, swaps, annuities, options, business assets
LEFT OUT L:2006:35 46: other cases of the general base
LEFT OUT L:2006:35 dt-9: securities valued by the tax on wealth of 2005; companies and funds investing in immovables or securities, which are not `building` or `listedShare`
LEFT OUT L:2006:35 da-26: which assets the insurance may hold and the change of one contract into another
LEFT OUT L:2006:35 da-33: the return that the winner need not file when tax was withheld; prizes in kind
LEFT OUT L:2006:35 da-65: the reinvestment of what is not exempt
LEFT OUT L:2006:35 95-bis: guarantees, how shares are valued, moves to tax havens
LEFT OUT L:2006:35 95-ter: eligible assets, dividends, a loss on a partial withdrawal, death or departure of the holder
LEFT OUT RD:2007:439 8: differences between securities that do no harm to their homogeneity
LEFT OUT RD:2007:439 41-bis: a home that is not lived in because the employer provides another
LEFT OUT RD:2007:439 42: more time for the sum withheld as tax; terms of the annuity
LEFT OUT RD:2007:439 40: tax depreciation, an input of `Sale`
-/

namespace SpanishLaw.Tax.SavingsIncome

open SpanishLaw.Core
open SpanishLaw.Tax.PersonalIncomeTax (olderThan savingsScaleAbroad)

/-! ## Set-off -/

/-- What remains after one kind of income is set against another. -/
structure SetOff where
  base : NatCents
  /-- Loss of the first kind (returns, or all other income in the general base) that goes to the next four years. -/
  yieldsLoss : NatCents
  gainsLoss : NatCents
  deriving DecidableEq, Repr

/-- Savings base of a year from the net returns and the net gains, each already netted within its kind.
    [L:2006:35 art. 49] «El saldo positivo resultante de integrar y compensar, exclusivamente entre sí, en cada período impositivo, los rendimientos a que se refiere el artículo 46 de esta Ley. Si el resultado de la integración y
    compensación a que se refiere este párrafo arrojase saldo negativo, su importe se compensará con el saldo positivo de las rentas previstas en la letra b) de este apartado, obtenido en el mismo período impositivo, con el límite
    del 25 por ciento de dicho saldo positivo. Si tras dicha compensación quedase saldo negativo, su importe se compensará en los cuatro años siguientes en el mismo orden establecido en los párrafos anteriores.» -/
def savingsBase (yields gains : Int) : SetOff :=
  let used (loss profit : Int) : Nat := min loss.toNat (profit.toNat / 4)
  if 0 ≤ yields then
    if 0 ≤ gains then ⟨yields.toNat + gains.toNat, 0, 0⟩
    else ⟨yields.toNat - used (-gains) yields, 0, (-gains).toNat - used (-gains) yields⟩
  else if 0 ≤ gains then ⟨gains.toNat - used (-yields) gains, (-yields).toNat - used (-yields) gains, 0⟩
  else ⟨0, (-yields).toNat, (-gains).toNat⟩

/-- Nothing is lost in the year: base less the losses carried forward is the sum of both kinds. -/
theorem set_off_conserves (y g : Int) : ((savingsBase y g).base : Int) - (savingsBase y g).yieldsLoss - (savingsBase y g).gainsLoss = y + g := by
  unfold savingsBase
  split <;> split <;> simp only <;> omega

/-- An investor who loses 10,000 euro on shares and earns 10,000 of interest has no income, yet 7,500 euro are taxed; the rest waits. -/
theorem no_income_but_a_base : savingsBase (euros 10000) (-(euros 10000 : Nat)) = ⟨euros 7500, 0, euros 7500⟩ := by decide

/-- The general base: gains that do not come from a transfer, such as prizes and subsidies, are netted apart; only their loss crosses over. `incomes` is work, rent, business and imputed income netted without limit, and may be negative.
    [L:2006:35 art. 48] «El saldo resultante de integrar y compensar entre sí, sin limitación alguna» «su importe se compensará con el saldo positivo de las rentas previstas en el párrafo a) de este artículo, obtenido en el mismo período
    impositivo, con el límite del 25 por ciento de dicho saldo positivo» -/
def generalBase (incomes otherGains : Int) : Int :=
  if 0 ≤ otherGains then incomes + otherGains else incomes - min (-otherGains).toNat (incomes.toNat / 4)

/-- A loss from the savings base never lowers wages, and the other way round: the two bases take no argument from each other. A loss that does not come from a transfer, as a loan never paid back, sits in the general base. -/
theorem bad_loan_against_wage : generalBase (euros 40000) (-(euros 12000 : Nat)) = euros 30000 := by decide

/-- Whether interest from an entity is general instead of savings income: the part for a loan above three times the share of the lender in the own funds.
    [L:2006:35 art. 46] «correspondientes al exceso del importe de los capitales propios cedidos a una entidad vinculada respecto del resultado de multiplicar por tres los fondos propios, en la parte que corresponda a la participación del
    contribuyente, de esta última» «el porcentaje de participación a considerar será el 25 por ciento» -/
def generalInterest (interest loan ownFunds : NatCents) (linked : Bool) (share : Option BasisPoints) : NatCents :=
  if linked && 0 < loan then interest * (loan - 3 * applyBpsFloor ownFunds (share.getD 2500)) / loan else 0

/-- A partner with 50 per cent of a company with own funds of 40,000 euro lends it 100,000 at 5 per cent: interest on 40,000 euro of the loan is taxed by the general scale. -/
theorem loan_to_own_company : generalInterest (euros 5000) (euros 100000) (euros 40000) true (some 5000) = euros 2000 := by decide

/-! ## Gains and losses -/

/-- A sale for a price. -/
structure Sale where
  price : NatCents
  /-- Price that independent parties would have agreed; a lower real price does not count. -/
  marketValue : NatCents
  sellingCosts : NatCents
  bought : NatCents
  /-- Taxes and costs of the purchase and improvements, without interest. -/
  buyingCosts : NatCents
  depreciation : NatCents
  deriving DecidableEq, Repr

/-- [L:2006:35 art. 35] «excluidos los intereses, que hubieran sido satisfechos por el adquirente» «Por importe real del valor de enajenación se tomará el efectivamente satisfecho, siempre que no resulte inferior al normal de mercado, en
    cuyo caso prevalecerá éste.»
    [L:2006:35 art. 34] «la diferencia entre los valores de adquisición y transmisión de los elementos patrimoniales» -/
def Sale.gain (s : Sale) : Int := ((max s.price s.marketValue : Nat) : Int) - s.sellingCosts - (s.bought + s.buyingCosts - s.depreciation : Int)

/-- Selling below the market value to someone does not lower the gain. -/
theorem friendly_price_is_useless (s : Sale) (h : s.price ≤ s.marketValue) : s.gain = ({ s with price := s.marketValue } : Sale).gain := by
  simp only [Sale.gain, Nat.max_eq_right h, Nat.max_self]

/-- Least value of unlisted shares that are sold, unless it is proved that independent parties would have agreed the price. `threeResults` is the sum of the results of the last three closed years, with 0 for a loss of the sum.
    [L:2006:35 art. 37] «Salvo prueba de que el importe efectivamente satisfecho se corresponde con el que habrían convenido partes independientes en condiciones normales de mercado, el valor de transmisión no podrá ser inferior al mayor de los
    dos siguientes» «El que resulte de capitalizar al tipo del 20 por ciento el promedio de los resultados de los tres ejercicios sociales cerrados con anterioridad a la fecha del devengo del Impuesto.» -/
def unlistedSharesValue (price netWorth threeResults : NatCents) (marketPriceProved : Bool) : NatCents :=
  if marketPriceProved then price else max price (max netWorth (threeResults / 3 * 5))

/-- What makes the asset change hands or not. -/
inductive Event where
  | sale
  /-- Division of a thing held in common, dissolution of the community of spouses, a partner leaving a community. -/
  | divisionOfCommonProperty
  /-- Inheritance: the gain of the deceased is never taxed. -/
  | death
  | gift
  /-- Gift of a family business that gives the reduction of art. 20.6 of the tax on gifts; goods that the giver put into the business count only if used in it without a break for the five years before. -/
  | giftOfFamilyBusiness
  /-- Compensation between spouses, set by law or a court, at the end of separation of property, other than the compensatory pension. -/
  | compensationSeparationOfProperty
  deriving DecidableEq, Repr

/-- Amount to enter for an event with the difference `d` of values.
    [L:2006:35 art. 33] «En los supuestos de división de la cosa común.» «En la disolución de la sociedad de gananciales o en la extinción del régimen económico matrimonial de participación.»
    «Con ocasión de transmisiones lucrativas por causa de muerte del contribuyente.» «Con ocasión de las transmisiones lucrativas de empresas o participaciones a las que se refiere el apartado 6 del artículo 20»
    «En la extinción del régimen económico matrimonial de separación de bienes, cuando por imposición legal o resolución judicial se produzcan compensaciones»
    «Las debidas a transmisiones lucrativas por actos ínter vivos o a liberalidades.» -/
def Event.counted : Event → Int → Int
  | .sale, d => d
  | .gift, d => max d 0
  | _, _ => 0

/-- FINDING: to give is worse than to sell or to bequeath. The giver pays on the gain but cannot use a loss; the same asset left by will is taxed for neither. -/
theorem gift_worst (d : Int) : Event.sale.counted d ≤ Event.gift.counted d ∧ Event.death.counted d ≤ Event.gift.counted d := by
  simp only [Event.counted]; omega

/-- Buying value of an heir or donee who sells: that of the tax on inheritance and gift. For a pact of succession with present effects, a sale within five years takes over the older, lower value of the deceased.
    Reading adopted: the time ends five years after the pact, or at the death if that comes first.
    [L:2006:35 art. 36] «tomando por importe real de los valores respectivos aquéllos que resulten de la aplicación de las normas del Impuesto sobre Sucesiones y Donaciones, sin que puedan exceder del valor de mercado»
    «antes del transcurso de cinco años desde la celebración del pacto sucesorio o del fallecimiento del causante, si fuera anterior, los bienes adquiridos, se subrogará en la posición de este, respecto al valor y fecha de adquisición de
    aquellos, cuando este valor fuera inferior al previsto en el párrafo anterior» -/
def valueForHeir (inheritanceTaxValue marketValue valueOfDeceased : NatCents) (pactOfSuccession : Bool) (pact : Date) (death : Option Date) (sale : Date) : NatCents :=
  let v := min inheritanceTaxValue marketValue
  if pactOfSuccession && decide (sale < pact.addYears 5) && (match death with
      | none => true
      | some d => decide (sale < d)) then min v valueOfDeceased else v

/-- A pact of succession no longer wipes out the gain for a quick sale: 20,000 euro of the father, 200,000 at the pact. -/
theorem quick_sale_after_pact :
    valueForHeir (euros 200000) (euros 200000) (euros 20000) true ⟨2022, 3, 1⟩ none ⟨2027, 2, 28⟩ = euros 20000 ∧
    valueForHeir (euros 200000) (euros 200000) (euros 20000) true ⟨2022, 3, 1⟩ none ⟨2027, 3, 1⟩ = euros 200000 ∧
    valueForHeir (euros 200000) (euros 200000) (euros 20000) true ⟨2022, 3, 1⟩ (some ⟨2025, 5, 5⟩) ⟨2025, 6, 1⟩ = euros 200000 := by decide

/-! ## Losses that wait -/

/-- What was sold at a loss. -/
inductive Asset where
  /-- Shares and units listed on a regulated market of the Union. -/
  | listed
  | unlisted
  /-- Bonds and other financial assets whose result is a return of capital. -/
  | bond
  /-- Any other asset; here the same asset must be bought again. -/
  | other
  deriving DecidableEq, Repr

/-- Whether a loss is not counted yet because the seller bought homogeneous securities, or the same asset, on `buy`. Reading adopted: the periods run from date to date and include the last day.
    [L:2006:35 art. 33] «cuando el transmitente vuelva a adquirirlos dentro del año siguiente a la fecha de dicha transmisión» «cuando el contribuyente hubiera adquirido valores homogéneos dentro de los dos meses anteriores o posteriores
    a dichas transmisiones» «cuando el contribuyente hubiera adquirido valores homogéneos en el año anterior o posterior a dichas transmisiones»
    [L:2006:35 art. 25] «cuando el contribuyente hubiera adquirido activos financieros homogéneos dentro de los dos meses anteriores o posteriores a dichas transmisiones»
    [RD:2007:439 art. 8] «sean de igual naturaleza y régimen de transmisión, y atribuyan a sus titulares un contenido sustancialmente similar de derechos y obligaciones» -/
def lossWaits (a : Asset) (sale buy : Date) : Bool :=
  let within (m : Nat) : Bool := decide (sale ≤ buy.addMonths m) && decide (buy ≤ sale.addMonths m)
  match a with
  | .listed | .bond => within 2
  | .unlisted => within 12
  | .other => decide (sale ≤ buy) && decide (buy ≤ sale.addMonths 12)

/-- Loss that counts now, when `left` of the securities bought in the period are still held out of `boughtInPeriod`: the law lets it in as they are sold.
    [L:2006:35 art. 33] «las pérdidas patrimoniales se integrarán a medida que se transmitan los valores o participaciones que permanezcan en el patrimonio del contribuyente» -/
def lossReleased (loss : NatCents) (boughtInPeriod left : Nat) : NatCents := if boughtInPeriod = 0 then loss else loss * (boughtInPeriod - left) / boughtInPeriod

/-- FINDING: the text does not ask how many securities were bought. Who sells 10,000 listed shares at a loss and has bought a single one a month before or after sees the whole loss wait, for it speaks of losses from transfers when
    the taxpayer had acquired homogeneous securities, and gives no proportion. The theorem follows the words. -/
theorem one_share_blocks_all (loss : NatCents) :
    lossWaits .listed ⟨2026, 11, 20⟩ ⟨2027, 1, 10⟩ = true ∧ lossReleased loss 1 1 = 0 ∧ lossReleased loss 1 0 = loss := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [lossReleased]

/-- Two months and a day are enough for listed shares, but not for a company outside the market. -/
theorem windows :
    lossWaits .listed ⟨2026, 5, 10⟩ ⟨2026, 7, 11⟩ = false ∧ lossWaits .unlisted ⟨2026, 5, 10⟩ ⟨2027, 5, 10⟩ = true ∧ lossWaits .other ⟨2026, 5, 10⟩ ⟨2026, 5, 9⟩ = false := by decide

/-- Cost of `n` securities sold: the oldest first. A lot is a number of securities and the price of each.
    [L:2006:35 art. 37] «cuando existan valores homogéneos se considerará que los transmitidos por el contribuyente son aquéllos que adquirió en primer lugar» -/
def firstInCost : List (Nat × NatCents) → Nat → NatCents
  | [], _ => 0
  | (k, p) :: rest, n => min k n * p + firstInCost rest (n - k)

/-- 100 shares at 10 euro, then 100 at 30: a sale of 150 costs 2,500 euro. -/
theorem oldest_first : firstInCost [(100, euros 10), (100, euros 30)] 150 = euros 2500 := by decide

/-- Whether a loan that is not paid back is a loss for the year. [L:2006:35 art. 14] «Que se cumpla el plazo de un año desde el inicio del procedimiento judicial distinto de los de concurso que tenga por objeto la ejecución del crédito
    sin que este haya sido satisfecho.» «adquiera eficacia el convenio en el que se acuerde una quita en el importe del crédito» -/
def loanLossDue (enforcementStarted : Option Date) (writtenOffInInsolvency : Bool) (today : Date) : Bool :=
  writtenOffInInsolvency || match enforcementStarted with
    | none => false
    | some d => decide (d.addYears 1 ≤ today)

/-- Gambling: losses only up to the gains of the same year, and none from the lotteries with a tax of their own.
    [L:2006:35 art. 33] «Las debidas a pérdidas en el juego obtenidas en el período impositivo que excedan de las ganancias obtenidas en el juego en el mismo período.» -/
def gamblingNet (won lost : NatCents) : NatCents := won - lost

/-! ## The main home -/

/-- Residence in a home. -/
structure Home where
  acquired : Date
  movedIn : Date
  /-- Last day as the residence; the day of sale if still lived in. -/
  left : Date
  /-- Death, marriage, separation, transfer, a first or better job or the like required the move, or prevented moving in in time. -/
  excused : Bool
  /-- The sellers left it for a care home or the home of a relative up to the third degree, by age or dependence, being over 65 or severely dependent. -/
  leftForCare : Bool
  /-- Separation or divorce: the other spouse went on living there. -/
  spouseStayed : Bool
  deriving DecidableEq, Repr

/-- Whether what is sold is the main home.
    [RD:2007:439 art. 41-bis] «la edificación que constituya su residencia durante un plazo continuado de, al menos, tres años» «debe ser habitada de manera efectiva y con carácter permanente por el propio contribuyente, en un plazo de doce meses,
    contados a partir de la fecha de adquisición o terminación de las obras» «el plazo de tres años previsto en el apartado anterior se computará desde esta última fecha»
    «hubiera tenido tal consideración hasta cualquier día de los dos años anteriores a la fecha de transmisión»
    «hasta el momento en el que trasladó su residencia a un centro especializado o al domicilio de un familiar hasta el tercer grado»
    «se entenderá cumplido cuando tal situación concurra en el cónyuge que permaneció en la misma»
    Readings adopted: “esta última fecha” is the day of purchase or end of works; and, by the words of paragraph 2, a home first lived in more than twelve months after the purchase, as one that was let before, is
    never a main home for these exemptions, however long the owner lives there. -/
def Home.isMain (h : Home) (sale : Date) : Bool :=
  (h.excused || (decide (h.movedIn ≤ h.acquired.addMonths 12) && decide (h.acquired.addYears 3 ≤ h.left))) && (h.leftForCare || h.spouseStayed || decide (sale ≤ h.left.addYears 2))

/-- Exempt part of the gain on the main home when the money goes into another one. `loan` is the principal still owed of the loan with which the old home was bought. `newHome`: from two years before to two years after the sale.
    [L:2006:35 art. 38] «Cuando el importe reinvertido sea inferior al total de lo percibido en la transmisión, únicamente se excluirá de tributación la parte proporcional de la ganancia patrimonial obtenida que corresponda a la cantidad
    reinvertida.»
    [RD:2007:439 art. 41] «se considerará, exclusivamente a estos efectos, como importe total obtenido el resultante de minorar el valor de transmisión en el principal del préstamo que se encuentre pendiente de amortizar en el momento de la
    transmisión» «en un período no superior a dos años desde la fecha de transmisión de la vivienda habitual» «el precio de una nueva vivienda habitual que se hubiera adquirido en el plazo de los dos años anteriores a la transmisión de
    aquélla» -/
def exemptReinvested (gain price loan reinvested : NatCents) (sale newHome : Date) : NatCents :=
  let obtained := price - loan
  if decide (sale ≤ newHome.addYears 2) && decide (newHome ≤ sale.addYears 2) then
    (if obtained ≤ reinvested then gain else gain * reinvested / obtained)
  else 0

/-- Whether a sum put into the new home came in time. `instalment`: the sale was at a deferred price, and the buyer paid this sum on that day; then it is enough to use it in the same tax period, taken here as the calendar year.
    [RD:2007:439 art. 41] «cuando la venta de la vivienda habitual se hubiese efectuado a plazos o con precio aplazado, siempre que el importe de los plazos se destine a la finalidad indicada dentro del período impositivo en que se vayan percibiendo» -/
def reinvestedInTime (sale used : Date) (instalment : Option Date) : Bool :=
  (decide (sale ≤ used.addYears 2) && decide (used ≤ sale.addYears 2)) || (match instalment with | some d => decide (d ≤ used) && used.year == d.year | none => false)

/-- Whether the return for the year of the sale must state the intention to reinvest. If the plan fails, the gain is taxed in the year of the sale, with a supplementary return and interest.
    [RD:2007:439 art. 41] «Cuando, conforme a lo dispuesto en los párrafos anteriores, la reinversión no se realice en el mismo año de la enajenación» «practicando autoliquidación complementaria, con inclusión de los intereses de demora» -/
def mustStateIntention (sale reinvested : Date) : Bool := decide (sale.year < reinvested.year)

/-- A last instalment that comes four years after the sale is still in time if it goes into the new home that same year. -/
theorem late_instalment : reinvestedInTime ⟨2026, 3, 1⟩ ⟨2030, 6, 1⟩ (some ⟨2030, 3, 1⟩) = true ∧ reinvestedInTime ⟨2026, 3, 1⟩ ⟨2030, 6, 1⟩ none = false := by decide

/-- The exemption never exceeds the gain. -/
theorem exempt_le_gain (g p l r : NatCents) (s n : Date) : exemptReinvested g p l r s n ≤ g := by
  unfold exemptReinvested
  simp only
  split
  · split
    · exact Nat.le_refl _
    · next h =>
      have : r ≤ p - l := Nat.le_of_lt (Nat.lt_of_not_le h)
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (p - l)]; exact Nat.mul_le_mul_left g this)
  · exact Nat.zero_le _

/-- Sold for 300,000 euro with 100,000 of the loan still owed: reinvesting 200,000 exempts the whole gain, 100,000 half of it. -/
theorem loan_is_taken_off :
    exemptReinvested (euros 90000) (euros 300000) (euros 100000) (euros 200000) ⟨2026, 3, 1⟩ ⟨2028, 3, 1⟩ = euros 90000 ∧
    exemptReinvested (euros 90000) (euros 300000) (euros 100000) (euros 100000) ⟨2026, 3, 1⟩ ⟨2026, 9, 1⟩ = euros 45000 ∧
    exemptReinvested (euros 90000) (euros 300000) (euros 100000) (euros 200000) ⟨2026, 3, 1⟩ ⟨2028, 3, 2⟩ = 0 := by decide

/-- Sellers over 65, or severely dependent, pay nothing on their main home and need not reinvest.
    [L:2006:35 art. 33] «Con ocasión de la transmisión de su vivienda habitual por mayores de 65 años o por personas en situación de dependencia severa o de gran dependencia» -/
def homeSaleExempt (isMain : Bool) (born sale : Date) (severelyDependent : Bool) : Bool := isMain && (olderThan 65 born sale || severelyDependent)

/-- One day separates the full exemption from a tax on all of it. -/
theorem wait_for_the_birthday :
    homeSaleExempt true ⟨1961, 6, 15⟩ ⟨2026, 6, 15⟩ false = false ∧ homeSaleExempt true ⟨1961, 6, 15⟩ ⟨2026, 6, 16⟩ false = true := by decide

/-- Home given to the bank, or sold in a mortgage enforcement: exempt if the owner has nothing else to pay the debt with.
    [L:2006:35 art. 33] «contraídas con entidades de crédito o de cualquier otra entidad que, de manera profesional, realice la actividad de concesión de préstamos o créditos hipotecarios»
    «En todo caso será necesario que el propietario de la vivienda habitual no disponga de otros bienes o derechos en cuantía suficiente para satisfacer la totalidad de la deuda y evitar la enajenación de la vivienda.» -/
def homeForDebtExempt (mainHome mortgageOfProfessionalLender hasOtherMeans : Bool) : Bool := mainHome && mortgageOfProfessionalLender && !hasOtherMeans

/-- Exempt part of any gain of a seller over 65 who buys a life annuity. `earlier` is what was put into such annuities before.
    [L:2006:35 art. 38] «por contribuyentes mayores de 65 años, siempre que el importe total obtenido por la transmisión se destine en el plazo de seis meses a constituir una renta vitalicia asegurada a su favor»
    [RD:2007:439 art. 42] «únicamente se considerará reinvertido el importe de la diferencia entre 240.000 euros y el importe de las reinversiones anteriores» -/
def exemptByAnnuity (gain price paidIn earlier : NatCents) (born sale annuity : Date) : NatCents :=
  let counted := min paidIn (euros 240000 - earlier)
  if olderThan 65 born sale && decide (annuity ≤ sale.addMonths 6) then (if price ≤ counted then gain else gain * counted / price) else 0

theorem annuity_cap : exemptByAnnuity (euros 100000) (euros 480000) (euros 480000) 0 ⟨1950, 1, 1⟩ ⟨2026, 5, 1⟩ ⟨2026, 11, 1⟩ = euros 50000 := by decide

/-- Percentage, in hundredths, of the gain that is exempt when an empty home is sold to a public body for social housing from 8 October 2026 to 31 December 2027. Rounded down to two decimals; the law does not say how.
    `justified`: the home stood empty for one of the reasons that the law on local finance accepts.
    [L:2006:35 art. da-65] «siempre que el valor de transmisión total de la vivienda sea inferior a 800.000 euros estará exenta» «siempre que dicho valor de transmisión sea igual o inferior a 200.000 euros»
    «resultante del cociente obtenido de dividir la diferencia entre 800.000 euros y el valor de transmisión y 600.000 euros»
    «constituye requisito ineludible para la aplicación de la exención que la vivienda transmitida haya permanecido desocupada, de forma continuada y sin causa justificada, durante los dos años inmediatamente anteriores a la fecha de la
    transmisión» -/
def emptyHomeExempt (price : NatCents) (toPublicHousingBody emptyTwoYears justified : Bool) (sale : Date) : BasisPoints :=
  if toPublicHousingBody && emptyTwoYears && !justified && decide (⟨2026, 10, 8⟩ ≤ sale) && decide (sale ≤ ⟨2027, 12, 31⟩) then
    min 10000 ((euros 800000 - price) * 10000 / euros 600000)
  else 0

/-- FINDING: only the owner who had no good reason to keep the home empty is rewarded. One whose home stood empty for a reason that the law accepts has no exemption. -/
theorem good_reason_loses (p : NatCents) (d : Date) : emptyHomeExempt p true true true d = 0 := by simp [emptyHomeExempt]

theorem empty_home_scale :
    emptyHomeExempt (euros 200000) true true false ⟨2027, 2, 1⟩ = 10000 ∧ emptyHomeExempt (euros 300000) true true false ⟨2027, 2, 1⟩ = 8333 ∧
    emptyHomeExempt (euros 800000) true true false ⟨2027, 2, 1⟩ = 0 := by decide

/-! ## Assets bought before 31 December 1994 -/

/-- Kind of an old asset, for the yearly percentage. -/
inductive OldAsset where
  | building | listedShare | other
  deriving DecidableEq, Repr

/-- Yearly reduction, and years after which the old part of the gain is not taxed at all.
    [L:2006:35 art. dt-9] «un 11,11 por ciento» «un 25 por ciento» «un 14,28 por ciento» «superior a diez, cinco y ocho años, respectivamente» -/
def OldAsset.rule : OldAsset → BasisPoints × Nat
  | .building => (1111, 10)
  | .listedShare => (2500, 5)
  | .other => (1428, 8)

/-- Years from the purchase to 31 December 1996, rounded up. [L:2006:35 art. dt-9] «el número de años que medie entre la fecha de adquisición del elemento y el 31 de diciembre de 1996, redondeado por exceso» -/
def yearsTo1996 (bought : Date) : Nat :=
  let y := (1996 - bought.year).toNat
  if (⟨1996, 12, 31⟩ : Date) ≤ bought.addYears y then y else y + 1

/-- Reduction of a gain on an asset bought before 31 December 1994 and not used in a business. `soldBefore` is the price of all such assets sold since 1 January 2015. Reading adopted: the whole time of ownership is counted like the first part, with both
    days. At exactly 400,000 euro the letters c), d) and e) name neither side; the formula of d) gives there what c) gives below.
    [L:2006:35 art. dt-9] «la parte de la ganancia patrimonial que proporcionalmente corresponda al número de días transcurridos entre la fecha de adquisición y el 19 de enero de 2006, ambos inclusive, respecto del número total de días que hubiera
    permanecido en el patrimonio del contribuyente» «por cada año de permanencia de los señalados en la letra a) anterior que exceda de dos»
    «que proporcionalmente corresponda a la parte del valor de transmisión que sumado a la cuantía de la letra b) anterior no supere 400.000 euros» -/
def oldGainReduction (a : OldAsset) (gain price soldBefore : NatCents) (bought sold : Date) : NatCents :=
  if bought < ⟨1994, 12, 31⟩ then
    let before := ((⟨2006, 1, 19⟩ : Date).toEpochDays - bought.toEpochDays + 1).toNat
    let total := (sold.toEpochDays - bought.toEpochDays + 1).toNat
    let old := gain * before / total
    let covered := if price = 0 then 0 else old * min price (euros 400000 - soldBefore) / price
    let y := yearsTo1996 bought
    if a.rule.2 < y then covered else min covered (applyBpsFloor covered (a.rule.1 * (y - 2)))
  else 0

/-- For an asset bought on 31 December 1994 or later there is no reduction. -/
theorem reduction_needs_old_purchase (a : OldAsset) (g p s : NatCents) (b d : Date) (h : ⟨1994, 12, 31⟩ ≤ b) : oldGainReduction a g p s b d = 0 := by
  have : ¬ b < ⟨1994, 12, 31⟩ := by intro k; exact absurd h (Int.not_le.mpr k)
  simp [oldGainReduction, this]

/-- After 400,000 euro of old assets sold since 2015 nothing is left. -/
theorem allowance_used_up (a : OldAsset) (g p s : NatCents) (b d : Date) (h : euros 400000 ≤ s) : oldGainReduction a g p s b d = 0 := by
  have : euros 400000 - s = 0 := Nat.sub_eq_zero_of_le h
  unfold oldGainReduction
  simp only [this, Nat.min_zero, Nat.mul_zero, Nat.zero_div, applyBpsFloor, Nat.zero_mul, Nat.min_zero, ite_self]

theorem years_round_up : yearsTo1996 ⟨1986, 12, 31⟩ = 10 ∧ yearsTo1996 ⟨1986, 12, 30⟩ = 11 ∧ yearsTo1996 ⟨1994, 6, 1⟩ = 3 := by decide

/-! ## Savings plans and annuities -/

/-- A long-term savings plan. -/
structure LongTermPlan where
  opened : Date
  /-- Highest payment of a year. -/
  paidInAYear : NatCents
  /-- The new insurance called *SIALPFE*, with twice the limit and no guarantee. -/
  financeEurope : Bool
  /-- Guaranteed share of the payments at the end, in basis points. -/
  guarantee : BasisPoints
  /-- Taken out whole, in one sum. -/
  takenWhole : Bool
  otherPlanAtTheSameTime : Bool
  deriving DecidableEq, Repr

/-- Whether the returns are exempt when the money is taken on `day`.
    [L:2006:35 art. 7] «siempre que el contribuyente no efectúe disposición alguna del capital resultante del Plan antes de finalizar el plazo de cinco años desde su apertura»
    [L:2006:35 art. da-26] «Un contribuyente sólo podrá ser titular de forma simultánea de un Plan de Ahorro a Largo Plazo.» «no podrán ser superiores a 5.000 euros anuales» «no podrán ser superiores a 10.000 euros anuales»
    «al menos, un capital equivalente al 85 por ciento de la suma de las primas satisfechas» «no siendo posible que el contribuyente realice disposiciones parciales» -/
def LongTermPlan.exempt (p : LongTermPlan) (day : Date) : Bool :=
  decide (p.opened.addYears 5 ≤ day) && decide (p.paidInAYear ≤ if p.financeEurope then euros 10000 else euros 5000) &&
  (p.financeEurope || decide (8500 ≤ p.guarantee)) && p.takenWhole && !p.otherPlanAtTheSameTime

/-- The two new products of the decree-law of October 2026. -/
inductive FinanceEuropeProduct where
  | savingsAndInvestmentAccount
  | longTermInsurance
  deriving DecidableEq, Repr

/-- Whether the product may be offered and contracted on `day`. The articles on its tax are in force since 8 October 2026, but the product itself waits for a ministerial order on the information to be given: one order for the account, another for the insurance. `orderInForce` is the day on which that order enters into force; `none`: there is none yet. The consolidated acts show no such order.
    [RDL:2026:29 art. df-11] «Este real decreto-ley entrará en vigor el día siguiente al de su publicación en el “Boletín Oficial del Estado”, salvo que alguna de sus disposiciones establezca otra cosa.» «No obstante lo previsto en el apartado 1: a) La Cuenta de Ahorro e Inversión Financia Europa no podrá ser objeto de comercialización ni de contratación hasta la entrada en vigor de la orden ministerial que instrumente el cumplimiento de las obligaciones derivadas de las disposiciones reglamentarias a las que se refiere el
    artículo 95 ter.10 de la Ley 35/2006» «Los Seguros Individuales de Ahorro a Largo Plazo Financia Europa no podrán ser objeto de comercialización ni de contratación hasta la entrada en vigor de la orden ministerial que instrumente el cumplimiento de las obligaciones de información específicas de estos
    seguros» -/
def mayBeContracted (_ : FinanceEuropeProduct) (orderInForce : Option Date) (day : Date) : Bool :=
  match orderInForce with
  | some o => decide (o ≤ day)
  | none => false

/-- Without the order nobody can have such an account or insurance, so the tax rules below have nothing to apply to. -/
theorem no_order_no_product (p : FinanceEuropeProduct) (day : Date) : mayBeContracted p none day = false := rfl

/-- The account may be moved to another provider only after a third order, and shares of funds enter it only once they are in the register of eligible funds; until the register works the account may hold the other eligible assets.
    [RDL:2026:29 art. df-11] «Hasta la puesta en funcionamiento del Registro de IIC Elegibles, las entidades proveedoras y las entidades aseguradoras podrán comercializar la Cuenta Ahorro e Inversión Financia Europa y el Seguro Individual de Ahorro a Largo Plazo Financia Europa, respectivamente, con los activos
    elegibles distintos de las participaciones o acciones de IIC, que únicamente podrán incluirse una vez hayan sido inscritas en dicho Registro.» «No podrán efectuarse movilizaciones de Cuentas de Ahorro e Inversión Financia Europa entre entidades proveedoras hasta la entrada en vigor de la orden ministerial
    prevista en el artículo 347 de la Ley 6/2023» -/
def accountMayMove (transferOrder : Option Date) (day : Date) : Bool := mayBeContracted .savingsAndInvestmentAccount transferOrder day

/-- An insurance of this kind lawfully opened cannot give exempt returns before five years from the order. -/
theorem no_exempt_insurance_before (p : LongTermPlan) (o day : Date) (hc : mayBeContracted .longTermInsurance (some o) p.opened = true) (he : p.exempt day = true) :
    o ≤ p.opened ∧ p.opened.addYears 5 ≤ day := by
  simp only [mayBeContracted, decide_eq_true_eq] at hc
  simp only [LongTermPlan.exempt, Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨hc, he.1.1.1.1⟩

/-- Gain and exempt part when money leaves the savings and investment account *Financia Europa*, once such accounts may be contracted (`mayBeContracted`). The whole of the sum is taken as paid in more than five years before; `usedBefore` is what was exempt in full in earlier years.
    [L:2006:35 art. 95-ter] «El 100 por ciento de dicha ganancia patrimonial, hasta alcanzar una cuantía máxima total de 10.000 euros por contribuyente en aplicación de este régimen.» «El 20 por ciento de la parte restante de la ganancia
    patrimonial» «no podrá exceder de 150.000 euros» «aplicando al importe dispuesto la proporción que represente la diferencia, positiva o negativa, entre el valor liquidativo de la cuenta en la fecha de la disposición y las aportaciones
    pendientes de recuperación respecto de dicho valor liquidativo» -/
def accountTaxedGain (taken value paidInLeft usedBefore : NatCents) : NatCents :=
  let gain := if value = 0 then 0 else taken * (value - paidInLeft) / value
  let free := min gain (euros 10000 - usedBefore)
  let rest := gain - free
  rest - applyBpsFloor rest 2000

/-- 100,000 euro paid in, worth 150,000 after six years, all taken: 10,000 euro free, then a fifth of 40,000. Splitting the withdrawal in two years brings no second free sum. -/
theorem account_example :
    accountTaxedGain (euros 150000) (euros 150000) (euros 100000) 0 = euros 32000 ∧
    accountTaxedGain (euros 75000) (euros 150000) (euros 100000) 0 + accountTaxedGain (euros 75000) (euros 75000) (euros 50000) (euros 10000) = euros 32000 := by decide

/-- Taxed share of each payment of a life annuity bought at once, by the age on the day of the contract; it stays the same for life. The brackets “entre … y …” are read in completed years, “más de 70” as the time after the birthday.
    [L:2006:35 art. 25] «40 por ciento, cuando el perceptor tenga menos de 40 años. 35 por ciento, cuando el perceptor tenga entre 40 y 49 años. 28 por ciento, cuando el perceptor tenga entre 50 y 59 años. 24 por ciento, cuando el
    perceptor tenga entre 60 y 65 años. 20 por ciento, cuando el perceptor tenga entre 66 y 69 años. 8 por ciento, cuando el perceptor tenga más de 70 años.» -/
def annuityShare (born day : Date) : Option BasisPoints :=
  let reached (n : Nat) : Bool := decide (born.addYears n ≤ day)
  if olderThan 70 born day then some 800
  else if reached 70 then none
  else if reached 66 then some 2000
  else if reached 60 then some 2400
  else if reached 50 then some 2800
  else if reached 40 then some 3500
  else some 4000

/-- FINDING: the list of ages has a hole at 70. It goes from “entre 66 y 69” to “más de 70”. On my reading only the birthday itself is lost; whoever reads “más de 70” in completed years loses the whole year of age 70. -/
theorem seventy_is_missing : annuityShare ⟨1956, 7, 1⟩ ⟨2026, 7, 1⟩ = none ∧ annuityShare ⟨1956, 7, 1⟩ ⟨2026, 7, 2⟩ = some 800 ∧
    annuityShare ⟨1956, 7, 1⟩ ⟨2026, 6, 30⟩ = some 2000 := by decide

/-- Taxed share of an annuity for a fixed time.
    [L:2006:35 art. 25] «12 por ciento, cuando la renta tenga una duración inferior o igual a 5 años.» «25 por ciento, cuando la renta tenga una duración superior a 15 años.» -/
def temporaryAnnuityShare (years : Nat) : BasisPoints := if years ≤ 5 then 1200 else if years ≤ 10 then 1600 else if years ≤ 15 then 2000 else 2500

/-! ## Lottery prizes -/

/-- Tax on the share of a prize of the state, regional, Red Cross or ONCE lotteries, and of similar ones of the Union, for one ticket. `share` in basis points for a ticket held in common.
    [L:2006:35 art. da-33] «Estarán exentos del gravamen especial los premios cuyo importe íntegro sea igual o inferior a 40.000 euros.» «la cuantía máxima exenta señalada en el párrafo anterior se reducirá de forma proporcional»
    «la cuantía exenta prevista en los párrafos anteriores se prorrateará entre los cotitulares en función de la cuota que les corresponda» «el tipo del 20 por ciento» -/
def lotteryTax (prize ticketPrice : NatCents) (share : BasisPoints) : NatCents :=
  let free := if ticketPrice < 50 then euros 40000 * ticketPrice / 50 else euros 40000
  applyBpsFloor (applyBpsFloor (prize - free) share) 2000

/-- The 400,000 euro of the first prize for a tenth: 72,000 euro of tax, and as much when ten friends share it. -/
theorem friends_gain_nothing : lotteryTax (euros 400000) (euros 20) 10000 = euros 72000 ∧ 10 * lotteryTax (euros 400000) (euros 20) 1000 = euros 72000 := by decide

/-! ## Exit tax -/

/-- Holding of a taxpayer who moves his residence abroad, at the end of the last period of residence. -/
structure Leaver where
  /-- Periods as a taxpayer among the fifteen before the last one. Those under the special regime for posted workers do not count. -/
  periodsOfFifteen : Nat
  /-- Market value of all shares and units. -/
  allShares : NatCents
  /-- Highest share in one entity, in basis points, and the market value of that holding. -/
  largestShare : BasisPoints
  largestValue : NatCents
  /-- Positive differences between the market value and the purchase value: for all, and for the holding above. -/
  gainAll : NatCents
  gainLargest : NatCents
  deriving DecidableEq, Repr

/-- Gain taxed on leaving, though nothing was sold. Losses are not set against it: only positive differences count.
    [L:2006:35 art. 95-bis] «se considerarán ganancias patrimoniales las diferencias positivas entre el valor de mercado de las acciones o participaciones de cualquier tipo de entidad cuya titularidad corresponda al contribuyente, y su
    valor de adquisición, siempre que el contribuyente hubiera tenido tal condición durante al menos diez de los quince períodos impositivos anteriores al último período impositivo que deba declararse por este impuesto»
    «exceda, conjuntamente, de 4.000.000 de euros» «el porcentaje de participación en la entidad sea superior al 25 por ciento» «exceda de 1.000.000 de euros» «En este caso únicamente se aplicará lo dispuesto en este artículo a las ganancias
    patrimoniales correspondientes a las acciones o participaciones a que se refiere esta letra b).» -/
def exitGain (l : Leaver) : NatCents :=
  if 10 ≤ l.periodsOfFifteen then
    if euros 4000000 < l.allShares then l.gainAll
    else if 2500 < l.largestShare ∧ euros 1000000 < l.largestValue then l.gainLargest
    else 0
  else 0

/-- With a move inside the Union the tax waits: it is only due on a sale, a move out of the Union or a missing notice within ten years.
    [L:2006:35 art. 95-bis] «La ganancia patrimonial únicamente deberá ser objeto de autoliquidación cuando en el plazo de los diez ejercicios siguientes al último que deba declararse por este impuesto se produzca alguna de las siguientes
    circunstancias» «Que se transmitan inter vivos las acciones o participaciones.» «Que el contribuyente pierda la condición de residente en un Estado miembro de la Unión Europea o del Espacio Económico Europeo.»
    «Que se incumpla la obligación de comunicación» -/
def exitTaxDueInUnion (yearsAfterLast : Option Nat) : Bool := match yearsAfterLast with
  | none => false
  | some n => decide (n ≤ 10)

/-- Return with the shares unsold: what was paid is refunded, and a debt that was put off for a temporary posting ends if the return falls within five years, or up to five more for a longer posting by work.
    [L:2006:35 art. 95-bis] «adquiera de nuevo la condición de contribuyente por este impuesto en cualquier momento dentro del plazo de los cinco ejercicios siguientes al último que deba declararse por este impuesto sin haber transmitido la
    titularidad de las acciones o participaciones a que se refiere el apartado 1 anterior, la deuda tributaria objeto de aplazamiento quedará extinguida» «sin que en ningún caso la ampliación pueda exceder de cinco ejercicios adicionales» -/
def deferredDebtEnds (sold : Bool) (yearsAway extension : Nat) : Bool := !sold && decide (yearsAway ≤ 5 + min extension 5)

/-- A founder with 30 per cent of a company, worth 1.2 million euro, is taxed on leaving; with 25 per cent exactly he is not, whatever his gain below 4 million euro in all. -/
theorem founder_leaves (g : NatCents) :
    exitGain ⟨10, euros 1200000, 3000, euros 1200000, g, g⟩ = g ∧ exitGain ⟨15, euros 4000000, 2500, euros 4000000, g, g⟩ = 0 ∧
    exitGain ⟨9, euros 9000000, 10000, euros 9000000, g, g⟩ = 0 := by
  simp [exitGain, euros]

/-- What a founder who leaves with a gain of 1.2 million euro owes by the whole savings scale: 341,880 euro without having received anything. -/
theorem price_of_leaving : savingsScaleAbroad.eval (euros 1200000) = euros 341880 := by decide

end SpanishLaw.Tax.SavingsIncome
