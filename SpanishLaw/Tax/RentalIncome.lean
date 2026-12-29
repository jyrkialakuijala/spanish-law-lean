import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Rent and homes in the personal income tax

Net rent, the reductions for letting a home and what the date of the contract means for them, imputed income of a second home, the deduction of the tenant.
Real Decreto-ley 29/2026 gave the reductions a new wording for contracts made after 1 December 2026, and brought back a deduction for tenants.

COVERS L:2006:35 22-24, 85
COVERS RD:2007:439 13-15
LEFT OUT L:2006:35 68: all deductions but that of the tenant, number 6
LEFT OUT L:2006:35 22: the definition of rent from immovables; VAT is not part of it
LEFT OUT RD:2007:439 14: movables let with the home, by the table of depreciation
-/

namespace SpanishLaw.Tax.RentalIncome

open SpanishLaw.Core

/-! ## Costs -/

/-- Costs of interest and repairs that can be deducted this year, and the rest that goes to the next four years. `earlier` is what is left from the four years before.
    [L:2006:35 art. 23] «Los intereses de los capitales ajenos invertidos en la adquisición o mejora del bien» «así como los gastos de reparación y conservación del inmueble. El importe total a deducir por estos gastos
    no podrá exceder, para cada bien o derecho, de la cuantía de los rendimientos íntegros obtenidos. El exceso se podrá deducir en los cuatro años siguientes» -/
def cappedCosts (gross interestAndRepairs earlier : NatCents) : NatCents := min gross (interestAndRepairs + earlier)

/-- Greatest depreciation of the building for a year, without the land.
    [L:2006:35 art. 23] «no excede del resultado de aplicar el 3 por ciento sobre el mayor de los siguientes valores: el coste de adquisición satisfecho o el valor catastral, sin incluir el valor del suelo»
    [RD:2007:439 art. 14] «Cuando no se conozca el valor del suelo, éste se calculará prorrateando el coste de adquisición satisfecho entre los valores catastrales del suelo y de la construcción de cada año.» -/
def depreciation (costWithoutLand cadastralWithoutLand : NatCents) : NatCents := applyBpsFloor (max costWithoutLand cadastralWithoutLand) 300

/-- Whether unpaid rent can be deducted as a doubtful debt.
    [RD:2007:439 art. 13] «Cuando el deudor se halle en situación de concurso.» «Cuando entre el momento de la primera gestión de cobro realizada por el contribuyente y el de la finalización del período impositivo
    hubiesen transcurrido más de seis meses, y no se hubiese producido una renovación de crédito.» -/
def doubtfulDebt (debtorInsolvent : Bool) (firstDemand : Option Date) (endOfPeriod : Date) (renewed : Bool) : Bool :=
  debtorInsolvent || (!renewed && match firstDemand with
    | none => false
    | some d => decide (d.addMonths 6 < endOfPeriod))

/-- Net rent, which can be negative because of the other costs but never because of interest and repairs.
    [L:2006:35 art. 23] «Todos los gastos necesarios para la obtención de los rendimientos.»
    [RD:2007:439 art. 13] «No serán deducibles por este concepto las cantidades destinadas a ampliación o mejora.» -/
def netRent (gross capped other depreciation : NatCents) : Int := (gross : Int) - capped - other - depreciation

/-- A landlord with nothing but interest and repairs has no loss, however high they are. -/
theorem interest_makes_no_loss (g i e : NatCents) : 0 ≤ netRent g (cappedCosts g i e) 0 0 := by
  have : cappedCosts g i e ≤ g := Nat.min_le_left _ _
  unfold netRent; simp only [NatCents] at *; omega

/-- An unpaid rent demanded for the first time in July is not yet a deductible debt at the end of the year. -/
theorem demand_before_july :
    doubtfulDebt false (some ⟨2026, 6, 30⟩) ⟨2026, 12, 31⟩ false = true ∧ doubtfulDebt false (some ⟨2026, 7, 1⟩) ⟨2026, 12, 31⟩ false = false := by decide

/-! ## Reductions for the letting of a home -/

/-- Wording of art. 23, paragraph 2, that governs a contract, by the day on which it was made. -/
inductive Wording where
  /-- Before Ley 12/2023: 60 per cent for every home. -/
  | before2023
  /-- From 26 May 2023 to 1 December 2026: 90, 70, 60 or 50 per cent. -/
  | from2023
  | current
  deriving DecidableEq, Repr

/-- [L:2006:35 art. dt-38] «A los rendimientos netos positivos de capital inmobiliario derivados de contratos de arrendamiento de vivienda que se hubieran celebrado con anterioridad a la entrada en vigor de la Ley 12/2023, de 24
    de mayo, por el derecho a la vivienda, les resultará de aplicación la reducción prevista en el apartado 2 del artículo 23 de esta ley en su redacción vigente a 31 de diciembre de 2021.»
    «que se hubieran celebrado entre las fechas de entrada en vigor de la Ley 12/2023, de 24 de mayo, por el derecho a la vivienda y el 1 de diciembre de 2026, se les aplicará la reducción prevista en el apartado 2 del artículo 23 de esta
    ley en su redacción vigente a 31 de diciembre de 2025»
    [L:2023:12 art. df-9] «La presente ley entrará en vigor el día siguiente al de su publicación en el “Boletín Oficial del Estado”, excepto la disposición final segunda» that is, on 26 May 2023; its second final
    provision, on this tax, came into force on 1 January 2024, but art. dt-38 looks at the date of the law. Reading adopted: a contract of 1 December 2026 itself falls under the older wording. -/
def wordingFor (contract : Date) : Wording :=
  if contract < ⟨2023, 5, 26⟩ then .before2023 else if contract ≤ ⟨2026, 12, 1⟩ then .from2023 else .current

/-- Who signs the contract after another one. -/
inductive NextTenant where
  /-- The same tenant, after the minimum term of five years or the last extension. -/
  | sameAfterFullTerm
  /-- The same tenant, before that. -/
  | sameBeforeFullTerm
  | another
  deriving DecidableEq, Repr

/-- How the first rent compares with the last rent of the contract before, after its yearly update. -/
structure Earlier where
  lastRent : NatCents
  tenant : NextTenant
  deriving DecidableEq, Repr

/-- A letting of a home, as the facts stand when the contract is made. -/
structure Letting where
  rent : NatCents
  /-- The contract before, of the same landlord for the same home. `none`: this landlord lets the home for the first time. -/
  earlier : Option Earlier
  /-- Upper limit of the price by the system of reference indices; 0 where the system gives none, for then no rent is below it (reading adopted). -/
  indexLimit : NatCents
  /-- *Gran tenedor*. [L:2023:12 art. 3] «titular de más de diez inmuebles urbanos de uso residencial o una superficie construida de más de 1.500 m² de uso residencial, excluyendo en todo caso garajes y trasteros»; a region may bring it down to five homes in a stressed zone. -/
  largeHolder : Bool
  /-- In a zone of stressed housing market (*zona de mercado residencial tensionado*) listed by the ministry. -/
  stressedZone : Bool
  /-- The tenant is from 18 to 35 years old. With several tenants, the reduction for age is for the part of who fulfils it: see `mixed`. -/
  youngTenant : Bool
  /-- Let to a public body or a non-profit entity for social housing, or a home under a public programme that limits the rent. -/
  socialLetting : Bool
  /-- Renovated, with works that ended in the two years before the contract. -/
  renovated : Bool
  /-- The rent of a new contract in a stressed zone is above the limit of art. 17.6 of Ley 29/1994. -/
  breaksRentCap : Bool
  deriving DecidableEq, Repr

/-- Percentage when the rent goes down by more than 5 per cent. The index frees the rent only if the new tenant is another one.
    [L:2006:35 art. 23] «En un 100 por ciento cuando una vez finalizado el plazo mínimo de cinco años o la última de las prórrogas» «un nuevo contrato de arrendamiento con el mismo arrendatario» «con otro arrendatario, siempre que la citada renta inicial fuera inferior al límite máximo del precio aplicable»
    «En un 95 por ciento, cuando no dándose el requisito previsto en el párrafo anterior, la vivienda esté situada en una zona de mercado residencial tensionado y el arrendatario tenga una edad comprendida entre 18 y 35 años.»
    «En un 70 por ciento, en los restantes casos no previstos en los párrafos anteriores.» -/
def Letting.lowered (l : Letting) (t : NextTenant) : Nat :=
  if t == .sameAfterFullTerm || (t == .another && decide (l.rent < l.indexLimit)) then 100
  else if l.stressedZone && l.youngTenant then 95
  else if l.stressedZone then 90
  else if l.youngTenant then 85
  else 70

/-- Percentage when it does not. The steps of 5, 10, 15 and 20 per cent are compared without rounding.
    [L:2006:35 art. 23] «En el que la renta inicial no sea superior a la última renta del anterior contrato de arrendamiento de la misma vivienda, una vez aplicada, en su caso, la cláusula de actualización anual del contrato anterior, en un 50 por ciento.»
    «En un 40 por ciento, cuando el citado incremento de la renta inicial sea igual o inferior al 5 por ciento.» «En un 30 por ciento, cuando el citado incremento de la citada renta inicial fuera superior al 5 por ciento pero igual o inferior al
    10 por ciento.» «En un 15 por ciento, cuando el citado incremento de la citada renta inicial fuera superior al 20 por ciento.» -/
def stepFor (rent last : NatCents) : Nat :=
  if rent ≤ last then 50
  else if 100 * rent ≤ 105 * last then 40
  else if 100 * rent ≤ 110 * last then 30
  else if 100 * rent ≤ 115 * last then 25
  else if 100 * rent ≤ 120 * last then 20
  else 15

/-- Letter a): a new contract after another one of the same landlord.
    [L:2006:35 art. 23] «En el que la renta inicial se hubiera rebajado en más de un 5 por ciento en relación con la última renta del anterior contrato de arrendamiento de la misma vivienda» -/
def Letting.afterEarlier (l : Letting) (e : Earlier) : Nat :=
  if 100 * l.rent < 95 * e.lastRent then l.lowered e.tenant else stepFor l.rent e.lastRent

/-- Letter b): the landlord lets the home for the first time. A home in a stressed zone keeps 90 per cent even if the rent is above the index, for of several reductions the largest one applies.
    [L:2006:35 art. 23] «En un 100 por ciento, cuando la citada renta inicial fuera inferior al límite máximo del precio aplicable conforme al sistema de índices de precios de referencia señalado anteriormente»
    «En un 90 por ciento, cuando no dándose los requisitos previstos en los párrafos anteriores, la vivienda esté situada en una zona de mercado residencial tensionado.»
    «En un 50 por ciento, cuando la renta sea superior o igual al límite máximo del precio aplicable»
    «En caso de cumplirse los requisitos para aplicar varias de las reducciones señaladas a un mismo rendimiento neto, le resultará de aplicación la reducción de mayor cuantía.» -/
def Letting.firstTime (l : Letting) : Nat :=
  if l.rent < l.indexLimit then 100
  else if l.stressedZone && l.youngTenant then 95
  else if l.stressedZone then 90
  else if l.youngTenant then 85
  else 50

/-- Percentage of the positive net rent that is not taxed, for a contract under the current wording.
    [L:2006:35 art. 23] «no tenga éste, en el momento de la celebración del contrato, la consideración de gran tenedor»
    «En un 70 por ciento cuando el arrendatario sea una Administración Pública o entidad sin fines lucrativos» «o cuando la vivienda esté acogida a algún programa público de vivienda»
    «En un 60 por ciento cuando la vivienda hubiera sido objeto de una actuación de rehabilitación» «que hubiera finalizado en los dos años anteriores a la fecha de la celebración del contrato de arrendamiento»
    «Tampoco resultarán de aplicación las reducciones en relación con aquellos contratos de arrendamiento que incumplan lo dispuesto en el apartado 6 del artículo 17 de la Ley de Arrendamientos Urbanos.» -/
def Letting.percent (l : Letting) : Nat :=
  if l.breaksRentCap then 0
  else
    let byRent := if l.largeHolder then 0 else match l.earlier with
      | some e => l.afterEarlier e
      | none => l.firstTime
    max byRent (max (if l.socialLetting then 70 else 0) (if l.renovated then 60 else 0))

/-- Percentage during a tacit extension of the contract after its minimum term: 80, unless a higher one applies. It holds for contracts of any date whose minimum term of five years ends after 1 December 2026.
    [L:2006:35 art. 23] «No obstante, la reducción será del 80 por ciento durante el periodo en que, de acuerdo con lo dispuesto en el apartado 1 del artículo 10 de la Ley de Arrendamientos Urbanos, se prorrogue tácitamente el contrato de
    arrendamiento de vivienda en los supuestos en que la renta inicial no exceda del límite máximo del precio aplicable» «siempre que el arrendador no tenga la consideración de gran tenedor»
    [L:2006:35 art. dt-38] «No obstante lo dispuesto en los apartados anteriores, con independencia de la fecha en que se hubiera celebrado el contrato de arrendamiento, la reducción del 80 por ciento» «siempre que el plazo mínimo de cinco años
    previsto en el artículo 9 de la Ley de Arrendamientos Urbanos se produzca con posterioridad al 1 de diciembre de 2026» -/
def tacitExtensionPercent (ordinary : Nat) (initialRentWithinIndex largeHolder breaksRentCap : Bool) (endOfMinimumTerm : Date) : Nat :=
  if breaksRentCap then 0 else if initialRentWithinIndex && !largeHolder && decide (⟨2026, 12, 1⟩ < endOfMinimumTerm) then max 80 ordinary else ordinary

/-- Percentage under the wording from 26 May 2023 to 1 December 2026, read in the version of 31 December 2025: 90 for a rent lowered by more than 5 per cent in a stressed zone; 70 for a first letting to a young tenant in
    such a zone, and for social letting; 60 after a renovation; 50 in every other case, also for large holders.
    [L:2006:35@2025-12-31 art. 23] «En un 90 por ciento cuando se hubiera formalizado por el mismo arrendador un nuevo contrato de arrendamiento sobre una vivienda situada en una zona de mercado residencial tensionado, en el que la renta inicial se hubiera rebajado en más de un 5 por ciento»
    «Que el contribuyente hubiera alquilado por primera vez la vivienda, siempre que ésta se encuentre situada en una zona de mercado residencial tensionado y el arrendatario tenga una edad comprendida entre 18 y 35 años.»
    «Cuando el arrendatario sea una Administración Pública o entidad sin fines lucrativos» «En un 60 por ciento cuando, no cumpliéndose los requisitos de las letras anteriores, la vivienda hubiera sido objeto de una actuación de rehabilitación» «En un 50 por ciento, en cualquier otro caso.»
    «Tampoco resultarán de aplicación las reducciones en relación con aquellos contratos de arrendamiento que incumplan lo dispuesto en el apartado 6 del artículo 17 de la Ley de Arrendamientos Urbanos.» -/
def percent2023 (l : Letting) : Nat :=
  let lowered := match l.earlier with
    | some e => decide (100 * l.rent < 95 * e.lastRent)
    | none => false
  if l.breaksRentCap then 0
  else if lowered && l.stressedZone then 90
  else if (l.earlier.isNone && l.stressedZone && l.youngTenant) || l.socialLetting then 70
  else if l.renovated then 60
  else 50

/-- The percentage for a contract by its date.
    [L:2006:35@2021-12-31 art. 23] «En los supuestos de arrendamiento de bienes inmuebles destinados a vivienda, el rendimiento neto positivo calculado con arreglo a lo dispuesto en el apartado anterior, se reducirá en un 60 por ciento.» -/
def percentFor (contract : Date) (l : Letting) : Nat :=
  match wordingFor contract with
  | .before2023 => 60
  | .from2023 => percent2023 l
  | .current => l.percent

/-- Taxed part of the net rent. The reduction is only for a positive amount that the taxpayer declared before an audit or check of this rent began.
    [L:2006:35 art. 23] «Estas reducciones sólo resultarán aplicables sobre los rendimientos netos positivos que hayan sido calculados por el contribuyente en una autoliquidación presentada antes de que se haya iniciado un procedimiento de
    verificación de datos, de comprobación limitada o de inspección»
    «En ningún caso resultarán de aplicación las reducciones respecto de la parte de los rendimientos netos positivos derivada de ingresos no incluidos o de gastos indebidamente deducidos» -/
def taxedRent (declared foundByAudit : NatCents) (percent : Nat) : NatCents := declared - declared * percent / 100 + foundByAudit

/-- With several tenants the reduction for the young ones is computed on their part of the net rent. `youngShare` in basis points.
    [L:2006:35 art. 23] «cuando existan varios arrendatarios de una misma vivienda, esta reducción se aplicará sobre la parte del rendimiento neto que proporcionalmente corresponda a los arrendatarios que cumplan el requisito de edad referido» -/
def mixed (net : NatCents) (youngShare : BasisPoints) (l : Letting) : NatCents :=
  let young := applyBpsFloor net youngShare
  taxedRent young 0 ({ l with youngTenant := true } : Letting).percent + taxedRent (net - young) 0 ({ l with youngTenant := false } : Letting).percent

/-- A plain letting under a contract before, without index, zone or age. -/
def renewal (last new : NatCents) (tenant : NextTenant) : Letting := ⟨new, some ⟨last, tenant⟩, 0, false, false, false, false, false, false⟩

/-- FINDING: a rent lower by one cent leaves the landlord more. A sitting tenant after the full term: with 950.00 euro after 1,000 half of the net rent is taxed, with 949.99 none of it. Here a year of rent without costs. -/
theorem one_cent_lower_frees_the_rent :
    (renewal (euros 1000) (euros 950) .sameAfterFullTerm).percent = 50 ∧ (renewal (euros 1000) (euros 950 - 1) .sameAfterFullTerm).percent = 100 ∧
    taxedRent (12 * euros 950) 0 50 = euros 5700 ∧ taxedRent (12 * (euros 950 - 1)) 0 100 = 0 := by decide

/-- FINDING: a rent lowered below the index during the term is free of tax for the landlord if he finds another tenant, and has a reduction of 70 per cent only if the tenant who is there signs the new contract. -/
theorem sitting_tenant_worth_less :
    let l (t : NextTenant) : Letting := { renewal (euros 1000) (euros 800) t with indexLimit := euros 900 }
    (l .another).percent = 100 ∧ (l .sameBeforeFullTerm).percent = 70 ∧ (l .sameAfterFullTerm).percent = 100 := by decide

/-- FINDING: in a stressed zone the index does not matter much for the tax. Who lets a home there for the first time above the limit of the index still has a reduction of 90 per cent, while the same rent elsewhere gives 50. The article shuts
    out only contracts that break paragraph 6 of art. 17 of Ley 29/1994, not those that break its paragraph 7, the cap by the index. -/
theorem above_the_index_in_a_stressed_zone (r i : NatCents) (h : i ≤ r) :
    (⟨r, none, i, false, true, false, false, false, false⟩ : Letting).percent = 90 ∧ (⟨r, none, i, false, false, false, false, false, false⟩ : Letting).percent = 50 := by
  have : ¬ r < i := Nat.not_lt.mpr h
  simp [Letting.percent, Letting.firstTime, this]

/-- Under the new wording a large holder has no reduction, unless the letting is social or follows a renovation; the same letting signed up to 1 December 2026 keeps 50 per cent. -/
theorem large_holder_after_december (l : Letting) (h : l.largeHolder = true) (s : l.socialLetting = false) (r : l.renovated = false) : l.percent = 0 := by
  simp [Letting.percent, h, s, r]

theorem same_letting_one_day_earlier :
    let l : Letting := ⟨euros 900, none, euros 1000, true, false, false, false, false, false⟩
    percentFor ⟨2026, 12, 1⟩ l = 50 ∧ percentFor ⟨2026, 12, 2⟩ l = 0 := by decide

private theorem step_antitone {a b : NatCents} (c : NatCents) (h : a ≤ b) : stepFor b c ≤ stepFor a c := by
  unfold stepFor
  simp only [NatCents] at *
  (repeat' split) <;> omega

private theorem step_le_fifty (a c : NatCents) : stepFor a c ≤ 50 := by
  unfold stepFor
  (repeat' split) <;> omega

private theorem lowered_ge_seventy (l : Letting) (s : NextTenant) : 70 ≤ l.lowered s := by
  unfold Letting.lowered
  (repeat' split) <;> omega

private theorem lowered_antitone (l : Letting) (s : NextTenant) (r : NatCents) (h : l.rent ≤ r) : ({ l with rent := r } : Letting).lowered s ≤ l.lowered s := by
  unfold Letting.lowered
  by_cases i : r < l.indexLimit
  · have i' : l.rent < l.indexLimit := Nat.lt_of_le_of_lt h i
    cases s <;> simp [i, i']
  · by_cases i' : l.rent < l.indexLimit
    · cases s <;> simp [i, i'] <;> (repeat' split) <;> omega
    · simp [i, i']

/-- For the landlord with ten homes or fewer a higher rent never brings a higher reduction. -/
theorem higher_rent_never_more_relief (l : Letting) (e : Earlier) (r : NatCents) (h : l.rent ≤ r) :
    ({ l with rent := r } : Letting).afterEarlier e ≤ l.afterEarlier e := by
  unfold Letting.afterEarlier
  have a := lowered_antitone l e.tenant r h
  have b := step_antitone e.lastRent h
  have c := step_le_fifty r e.lastRent
  have d := lowered_ge_seventy l e.tenant
  simp only [NatCents] at *
  split <;> split <;> omega

/-- Rent of several years received at once: the transfer of the lease of business premises, damages paid by the tenant, rights of use for life.
    [L:2006:35 art. 23] «Los rendimientos netos con un período de generación superior a dos años, así como los que se califiquen reglamentariamente como obtenidos de forma notoriamente irregular en el tiempo, se reducirán en un 30 por ciento, cuando, en
    ambos casos, se imputen en un único período impositivo.» «no podrá superar el importe de 300.000 euros anuales»
    [RD:2007:439 art. 15] «Importes obtenidos por el traspaso o la cesión del contrato de arrendamiento de locales de negocio.» «Indemnizaciones percibidas del arrendatario, subarrendatario o cesionario por daños o desperfectos en el inmueble.» -/
def irregularRentTaxed (net : NatCents) (inOnePeriod : Bool) : NatCents := if inOnePeriod then net - applyBpsFloor (min net (euros 300000)) 3000 else net

/-! ## Imputed income -/

/-- What a building is used for. -/
inductive Use where
  | mainHome | let_ | ownBusiness | emptyLand | underConstruction | unusableByPlanning
  /-- At the disposal of the owner: a second home, an empty flat. -/
  | atDisposal
  deriving DecidableEq, Repr

/-- How the cadastral value stands. -/
inductive CadastralValue where
  /-- `recent`: general revision in force in this period or the ten before; for the periods 2023 to 2026, since 1 January 2012. -/
  | known (value : NatCents) (recent : Bool)
  /-- No value, or none notified: the greater of the value checked by the administration for other taxes and the price. -/
  | unknown (greaterValue : NatCents)
  deriving DecidableEq, Repr

/-- Income imputed for a year in which the building was at the disposal for `days` of `daysOfYear`; it holds up to the period 2026. From 1 January 2027 a scale on the sum of the cadastral values of all these buildings takes its place, from 1.1 to 3
    per cent: `imputedScale2027`.
    [L:2006:35 art. 85] «no afectos en ambos casos a actividades económicas, ni generadores de rendimientos del capital, excluida la vivienda habitual y el suelo no edificado, tendrá la consideración de renta imputada la cantidad que resulte de aplicar
    el 2 por ciento al valor catastral, determinándose proporcionalmente al número de días que corresponda en cada período impositivo» «el porcentaje será el 1,1 por ciento»
    «el porcentaje será del 1,1 por ciento y se aplicará sobre el 50 por ciento del mayor de los siguientes valores»
    «Cuando se trate de inmuebles en construcción y en los supuestos en que, por razones urbanísticas, el inmueble no sea susceptible de uso, no se estimará renta alguna.»
    [L:2006:35 art. da-55] «siempre que hubieran entrado en vigor a partir de 1 de enero de 2012» -/
def imputedIncome (u : Use) (v : CadastralValue) (days daysOfYear : Nat) : NatCents :=
  if u = .atDisposal then
    (match v with
      | .known c recent => c * (if recent then 110 else 200)
      | .unknown w => (w / 2) * 110) * days / (10000 * daysOfYear)
  else 0

/-- Scale of the wording in force from 1 January 2027, on the sum of the values of all buildings at disposal, each in proportion to its days.
    [L:2006:35@2027-01-01 art. 85] «0 | 0 | 100.000,00 | 1,1 // 100.000,00 | 1.100,00 | 400.000,00 | 1,5 // 500.000,00 | 7.100,00 | 500.000,00 | 2 // 1.000.000,00 | 17.100,00 | En adelante | 3»
    «El valor catastral correspondiente a cada inmueble se determinará de forma proporcional al número de días que corresponda en cada período impositivo.» -/
def imputedScale2027 : ProgressiveSchedule := ⟨110, [⟨euros 100000, 110000, 150⟩, ⟨euros 500000, 710000, 200⟩, ⟨euros 1000000, 1710000, 300⟩]⟩

theorem imputedScale2027_exact : imputedScale2027.IsExact 300 := by
  unfold ProgressiveSchedule.IsExact imputedScale2027; simp [BracketsExact, euros]

/-- A second home of 90,000 euro whose value was never revised: 1,800 euro in 2026, 990 euro from 2027. Five homes of 100,000 euro each with recent values: 5,500 euro in 2026, 7,100 euro from 2027. -/
theorem who_wins_in_2027 :
    imputedIncome .atDisposal (.known (euros 90000) false) 365 365 = euros 1800 ∧ imputedScale2027.eval (euros 90000) = euros 990 ∧
    5 * imputedIncome .atDisposal (.known (euros 100000) true) 365 365 = euros 5500 ∧ imputedScale2027.eval (euros 500000) = euros 7100 := by decide

/-- A building without a notified cadastral value never pays more than one of the same value with an old one. -/
theorem no_value_is_cheaper (w : NatCents) (d y : Nat) :
    imputedIncome .atDisposal (.unknown w) d y ≤ imputedIncome .atDisposal (.known w false) d y := by
  have h : (w / 2) * 110 ≤ w * 200 := by simp only [NatCents] at *; omega
  simp only [imputedIncome, ite_true, Bool.false_eq_true, ite_false]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right d h)

/-- Time-share: no imputation up to two weeks a year. [L:2006:35 art. 85] «No procederá la imputación de renta inmobiliaria a los titulares de derechos de aprovechamiento por turno de bienes inmuebles cuando su duración no exceda de dos semanas por
    año.» -/
def timeShareImputed (daysPerYear : Nat) : Bool := decide (14 < daysPerYear)

inductive TaxedPerson where
  | owner | holderOfTheRight
  deriving DecidableEq, Repr

/-- Who bears the imputed income: who has the right of enjoyment, as if he were the owner, and otherwise the owner. The bare owner bears none.
    [L:2006:35 art. 85] «Cuando existan derechos reales de disfrute, la renta computable a estos efectos en el titular del derecho será la que correspondería al propietario.» -/
def imputedTo (hasUsufructuary : Bool) : TaxedPerson := if hasUsufructuary then .holderOfTheRight else .owner

/-- Let to a relative: net rent is never less than the imputed income. The wording changes on 1 January 2027: then the average rate of the new scale takes the place of art. 85.
    [L:2006:35 art. 24] «sea el cónyuge o un pariente, incluidos los afines, hasta el tercer grado inclusive, del contribuyente, el rendimiento neto total no podrá ser inferior al que resulte de las reglas del artículo 85 de esta ley» -/
def netRentFromRelative (relativeUpToThirdDegree : Bool) (net : Int) (imputed : NatCents) : Int := if relativeUpToThirdDegree then max net imputed else net

/-- A home lent to a son for nothing is taxed as if it stood empty. -/
theorem free_loan_to_relative (i : NatCents) : netRentFromRelative true 0 i = i := by
  simp only [netRentFromRelative, ite_true]; exact Int.max_eq_right (Int.natCast_nonneg i)

/-! ## Deduction of the tenant -/

/-- Deduction for the rent of the main home, taken whole from the state half of the tax.
    [L:2006:35 art. 68] «Los contribuyentes cuya base imponible sea inferior a 33.007,20 euros anuales podrán deducirse el 10 por ciento de las cantidades satisfechas en el período impositivo por el alquiler de su vivienda habitual.»
    «cuando la base imponible sea igual o inferior a 23.007,20 euros anuales: 11.630 euros anuales» «11.630 euros menos el resultado de multiplicar 1,163 por la diferencia entre la base imponible y 23.007,20 euros anuales»
    «será necesario que, durante al menos la mitad del periodo impositivo, ni el contribuyente ni ninguno de los miembros de su unidad familiar sean titulares, de manera individual o conjuntamente, de la totalidad del pleno dominio o de un derecho real de uso o
    disfrute constituido sobre otra vivienda distante a menos de cincuenta kilómetros de la vivienda arrendada, salvo que exista una resolución administrativa o judicial que les impida su uso como residencia»
    [L:2006:35 art. 67] «Las deducciones previstas en el apartado 1 y 6 del artículo 68 de esta ley.» -/
def tenantDeduction (base rentPaid : NatCents) (familyOwnsHomeNearby barredFromUsingIt : Bool) : NatCents :=
  if base < 3300720 ∧ (familyOwnsHomeNearby = false ∨ barredFromUsingIt = true) then
    applyBpsFloor (min rentPaid (euros 11630 - 1163 * (base - 2300720) / 1000)) 1000
  else 0

/-- Never more than 1,163 euro, and it fades out without a cliff. -/
theorem tenant_deduction_bounded (b r : NatCents) (o x : Bool) : tenantDeduction b r o x ≤ euros 1163 := by
  unfold tenantDeduction applyBpsFloor euros
  simp only [NatCents] at *
  split <;> omega

theorem tenant_deduction_fades :
    tenantDeduction 2300720 (euros 12000) false false = euros 1163 ∧ tenantDeduction (euros 28000 + 720) (euros 12000) false false = 58150 ∧
    tenantDeduction 3300719 (euros 12000) false false = 0 := by decide

end SpanishLaw.Tax.RentalIncome
