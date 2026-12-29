import SpanishLaw.Tax.TaxProcedures

/-!
# Local taxes

Municipal taxes on real estate, business, vehicles, building works and the increase in value of urban land, and how to contest them. The law gives
limits; the rate is in the ordinance of each town, here an input.

COVERS RDLEG:2004:2 14, 72, 75, 82, 86, 95, 96, 102, 104, 105, 107-110
LEFT OUT RDLEG:2004:2 14: suspension on security, form of the appeal, other parties
LEFT OUT RDLEG:2004:2 61-71, 73, 74, 76-78: exemptions, reductions and rebates of the tax on real estate, cadastre
LEFT OUT RDLEG:2004:2 72: lower rates after a general valuation, rates by use
LEFT OUT RDLEG:2004:2 82: exemptions of bodies, schools, associations, treaties
LEFT OUT RDLEG:2004:2 96: theft
LEFT OUT RDLEG:2004:2 104: divorce, contributions between spouses, victims of violence, bank restructuring company
LEFT OUT RDLEG:2004:2 105: exemptions but that of the dwelling given in payment
LEFT OUT RDLEG:2004:2 106, 108: the taxpayer is in `TaxPacts`; rebates
LEFT OUT RDLEG:2004:2 107: rights of use, building rights, expropriation, reductions by ordinance
LEFT OUT RDLEG:2004:2 109: par. 4, conditions: a suspensive one puts the tax off, a resolutory one does not
LEFT OUT RDLEG:2004:2 110: duties of notaries, self-assessment
LEFT OUT L:1985:7 121, 137: how a town comes under the rules for large towns
-/

namespace SpanishLaw.Tax.LocalTaxes

open SpanishLaw.Core

/-! ## Real estate, *Impuesto sobre Bienes Inmuebles* -/

/-- Conditions that let a town exceed the normal maximum.
    [RDLEG:2004:2 art. 72] «En el supuesto de que sean varias, se podrá optar por hacer uso del incremento previsto para una sola, algunas o todas ellas: Puntos porcentuales | Bienes
    urbanos | Bienes rústicos // A) Municipios que sean capital de provincia o comunidad autónoma | 0,07 | 0,06 // B) Municipios en los que se preste servicio de transporte
    público colectivo de superficie | 0,07 | 0,05 // C) Municipios cuyos ayuntamientos presten más servicios de aquellos a los que están obligados según lo dispuesto en el
    artículo 26 de la Ley 7/1985, de 2 de abril | 0,06 | 0,06 // D) Municipios en los que los terrenos de naturaleza rústica representan más del 80 por ciento de la superficie
    total del término | 0,00 | 0,15» -/
structure Town where
  capital : Bool
  surfaceTransport : Bool
  extraServices : Bool
  ruralAbove80 : Bool
  deriving DecidableEq, Repr

private def pts (b : Bool) (n : Nat) : Nat := if b then n else 0

/-- Lowest and highest rate in hundredths of a per cent.
    [RDLEG:2004:2 art. 72] «El tipo de gravamen mínimo y supletorio será el 0,4 por ciento cuando se trate de bienes inmuebles urbanos y el 0,3 por ciento cuando se trate de bienes
    inmuebles rústicos, y el máximo será el 1,10 por ciento para los urbanos y 0,90 por ciento para los rústicos.» -/
def urbanRate (t : Town) : Nat × Nat := (40, 110 + pts t.capital 7 + pts t.surfaceTransport 7 + pts t.extraServices 6)
def ruralRate (t : Town) : Nat × Nat :=
  (30, 90 + pts t.capital 6 + pts t.surfaceTransport 5 + pts t.extraServices 6 + pts t.ruralAbove80 15)

/-- No town may go above 1.30 % for urban or 1.22 % for rural land. -/
theorem absolute_ceilings (t : Town) : (urbanRate t).2 ≤ 130 ∧ (ruralRate t).2 ≤ 122 := by
  rcases t with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The owner on the first of January owes the whole year; a sale later in the year moves nothing towards the town. A sale on that very day is not settled by these words; it is taken as made before the tax fell due (reading).
    [RDLEG:2004:2 art. 75] «El impuesto se devengará el primer día del período impositivo. 2. El período impositivo coincide con el año natural.» -/
def yearlyTaxOwedBySeller (sold : Date) (taxYear : Int) : Bool := decide ((⟨taxYear, 1, 1⟩ : Date) < sold)

theorem second_of_january : yearlyTaxOwedBySeller ⟨2026, 1, 2⟩ 2026 = true ∧ yearlyTaxOwedBySeller ⟨2025, 12, 31⟩ 2026 = false := by decide

/-- Dwelling left empty. Vacancy without a just cause (such as work elsewhere, illness, works, a lawsuit, being offered for sale up to a year or for rent
    up to six months) in full years exceeded. -/
structure EmptyDwelling where
  moreThanTwoYears : Bool
  moreThanThreeYears : Bool
  dwellingsOwned : Nat
  emptyOwnedInTown : Nat
  stressedArea : Bool
  deriving DecidableEq, Repr

/-- Highest surcharge on an empty dwelling, in per cent of the net tax, for tax years from 2027 (`newRules`) and before. The new wording applies
    [RDL:2026:29 art. 8] «Con efectos para los períodos impositivos que se inicien a partir de la entrada en vigor de este Real Decreto-ley y con vigencia indefinida»; it is in
    force since 8 October 2026 and the tax period is the calendar year.
    [RDLEG:2004:2 art. 72] «los ayuntamientos podrán exigir un recargo de hasta el 50 por ciento de la cuota líquida del impuesto. A estos efectos tendrá la consideración de inmueble
    desocupado con carácter permanente aquel que permanezca desocupado, de forma continuada y sin causa justificada, por un plazo superior a dos años, conforme a los
    requisitos, medios de prueba y procedimiento que establezca la ordenanza fiscal, y pertenezcan a titulares de cuatro o más inmuebles de uso residencial. El recargo podrá
    ser de hasta el 100 por ciento de la cuota líquida del impuesto cuando el periodo de desocupación sea superior a tres años» «en hasta 50 puntos porcentuales adicionales en
    caso de inmuebles pertenecientes a titulares de dos o más inmuebles de uso residencial que se encuentren desocupados en el mismo término municipal»
    In a stressed area: «En el caso de titulares de cuatro o más inmuebles de uso residencial, este recargo podrá ser de hasta el 100 por ciento de la cuota líquida del
    impuesto. Cuando el período de desocupación sea superior a tres años, los ayuntamientos podrán aumentar el porcentaje de recargo en hasta 50 puntos porcentuales adicionales
    en el caso de inmuebles pertenecientes a titulares de cuatro o más inmuebles de uso residencial.» -/
def emptySurcharge (newRules : Bool) (e : EmptyDwelling) : Nat :=
  if !(e.moreThanTwoYears || e.moreThanThreeYears) then 0
  else if newRules && e.stressedArea then
    if e.dwellingsOwned < 4 then 50 else if e.moreThanThreeYears then 150 else 100
  else if e.dwellingsOwned < 4 then 0
  else (if e.moreThanThreeYears then 100 else 50) + (if 2 ≤ e.emptyOwnedInTown then 50 else 0)

/-- FINDING: only in a stressed area does the owner of a single empty dwelling risk the surcharge; elsewhere one needs four. -/
theorem single_dwelling (b c : Bool) (n : Nat) :
    emptySurcharge true ⟨true, b, 1, n, true⟩ = 50 ∧ emptySurcharge c ⟨true, b, 1, n, false⟩ = 0 := by
  cases b <;> cases c <;> exact ⟨rfl, rfl⟩

theorem surcharge_at_most (nr : Bool) (e : EmptyDwelling) : emptySurcharge nr e ≤ 150 := by
  unfold emptySurcharge; repeat' split
  all_goals omega

/-- Surcharge on tourist lodging in a stressed area, tax years from 2027.
    [RDLEG:2004:2 art. 72] «los ayuntamientos podrán exigir un recargo de hasta el 50 por ciento de la cuota líquida del impuesto. Este recargo podrá ser de hasta el 100 por ciento de la
    cuota líquida del impuesto cuando se trate de titulares de dos o más inmuebles de uso residencial destinados a alojamientos de uso turístico. Este recargo podrá ser de
    hasta el 150 por ciento» for four or more. -/
def touristSurcharge (taxYear : Int) (stressedArea : Bool) (lodgingsOwned : Nat) : Nat :=
  if taxYear < 2027 ∨ stressedArea = false ∨ lodgingsOwned = 0 then 0
  else if lodgingsOwned = 1 then 50 else if lodgingsOwned < 4 then 100 else 150

/-! ## Business, *Impuesto sobre Actividades Económicas* -/

inductive Trader where
  | naturalPerson
  /-- Company, civil company or entity without personality; for a group of companies the turnover of the whole group. -/
  | entity
  /-- Not resident, with a permanent establishment; a natural person not resident is `naturalPerson`. -/
  | foreignWithEstablishment
  | foreignWithoutEstablishment
  deriving DecidableEq, Repr

/-- Whether the trader is exempt. `periodsBefore`: tax periods in which the activity has already been carried on; `takenOver`: the same activity was
    carried on before by another, as after a merger. Turnover: of the period whose return was due in the year before.
    [RDLEG:2004:2 art. 82] «Los sujetos pasivos que inicien el ejercicio de su actividad en territorio español, durante los dos primeros períodos impositivos de este impuesto en que se
    desarrolle aquella. A estos efectos, no se considerará que se ha producido el inicio del ejercicio de una actividad cuando esta se haya desarrollado anteriormente
    bajo otra titularidad» «Las personas físicas, sean o no residentes en territorio español.» «que tengan un importe neto de la cifra de negocios inferior a 1.000.000 de euros»
    «la exención solo alcanzará a los que operen en España mediante establecimiento permanente» -/
def businessTaxExempt (t : Trader) (turnover : NatCents) (periodsBefore : Nat) (takenOver : Bool) : Bool :=
  (decide (periodsBefore < 2) && !takenOver) ||
  match t with
  | .naturalPerson => true
  | .entity | .foreignWithEstablishment => decide (turnover < euros 1000000)
  | .foreignWithoutEstablishment => false

/-- A self-employed person never pays, however large the turnover; a company pays from exactly one million. -/
theorem person_and_company (n : NatCents) (k : Nat) (b : Bool) :
    businessTaxExempt .naturalPerson n k b = true ∧ businessTaxExempt .entity (euros 1000000) 5 false = false ∧
    businessTaxExempt .entity (euros 1000000 - 1) 5 false = true := by
  refine ⟨by simp [businessTaxExempt], by decide, by decide⟩

/-- Factor on the quota by turnover, in hundredths; `none`: no net turnover.
    [RDLEG:2004:2 art. 86] «Desde 1.000.000,00 hasta 5.000.000,00 | 1,29 // Desde 5.000.000,01 hasta 10.000.000,00 | 1,30 // Desde 10.000.000,01 hasta 50.000.000,00 | 1,32 // Desde
    50.000.000,01 hasta 100.000.000,00 | 1,33 // Más de 100.000.000,00 | 1,35 // Sin cifra neta de negocio | 1,31»
    The table begins at one million: after a takeover nobody below pays anyway, except a foreigner without establishment, for whom it has no line. -/
def turnoverFactor (turnover : Option NatCents) : Option Nat :=
  match turnover with
  | none => some 131
  | some t =>
    if t < euros 1000000 then none
    else if t ≤ euros 5000000 then some 129
    else if t ≤ euros 10000000 then some 130
    else if t ≤ euros 50000000 then some 132
    else if t ≤ euros 100000000 then some 133
    else some 135

/-- FINDING: a taxpayer without any turnover is weighted more heavily than one with four million. -/
theorem nothing_weighs_more : turnoverFactor none = some 131 ∧ turnoverFactor (some (euros 4000000)) = some 129 := by decide

/-! ## Vehicles, *Impuesto sobre Vehículos de Tracción Mecánica* -/

inductive Vehicle where
  /-- Passenger car, fiscal horsepower in hundredths. -/
  | car (fiscalPowerHundredths : Nat)
  | moped
  /-- Motorcycle, engine in cubic centimetres. -/
  | motorcycle (cc : Nat)
  /-- Lorry, payload in kilograms. -/
  | lorry (payload : Nat)
  | bus (seats : Nat)
  deriving DecidableEq, Repr

/-- Tariff of the act in cents a year. Tractors and trailers left out.
    [RDLEG:2004:2 art. 95] «De menos de ocho caballos fiscales | 12,62 // De 8 hasta 11,99 caballos fiscales | 34,08 // De 12 hasta 15,99 caballos fiscales | 71,94 // De 16 hasta 19,99
    caballos fiscales | 89,61 // De 20 caballos fiscales en adelante | 112,00» «De menos de 21 plazas | 83,30 // De 21 a 50 plazas | 118,64 // De más de 50 plazas | 148,30»
    «De menos de 1.000 kilogramos de carga útil | 42,28 // De 1.000 a 2.999 kilogramos de carga útil | 83,30 // De más de 2.999 a 9.999 kilogramos de carga útil | 118,64 // De
    más de 9.999 kilogramos de carga útil | 148,30» «Ciclomotores | 4,42 // Motocicletas hasta 125 centímetros cúbicos | 4,42 // Motocicletas de más de 125 hasta 250
    centímetros cúbicos | 7,57 // Motocicletas de más de 250 hasta 500 centímetros cúbicos | 15,15 // Motocicletas de más de 500 hasta 1.000 centímetros cúbicos | 30,29 //
    Motocicletas de más de 1.000 centímetros cúbicos | 60,58» -/
def Vehicle.tariff : Vehicle → Nat
  | .car p => if p < 800 then 1262 else if p < 1200 then 3408 else if p < 1600 then 7194 else if p < 2000 then 8961 else 11200
  | .moped => 442
  | .motorcycle c => if c ≤ 125 then 442 else if c ≤ 250 then 757 else if c ≤ 500 then 1515 else if c ≤ 1000 then 3029 else 6058
  | .lorry k => if k < 1000 then 4228 else if k ≤ 2999 then 8330 else if k ≤ 9999 then 11864 else 14830
  | .bus s => if s < 21 then 8330 else if s ≤ 50 then 11864 else 14830

/-- The most a town may ask. [RDLEG:2004:2 art. 95] «mediante la aplicación sobre ellas de un coeficiente, el cual no podrá ser superior a 2» -/
def Vehicle.ceiling (v : Vehicle) : Nat := 2 * v.tariff

/-- No passenger car can cost more than 224 euros a year. -/
theorem car_at_most (p : Nat) : (Vehicle.car p).ceiling ≤ 22400 := by
  unfold Vehicle.ceiling Vehicle.tariff; dsimp only; repeat' split
  all_goals omega

inductive VehicleEvent where
  | firstAcquisition | finalDeregistration
  /-- Sale of a used vehicle. -/
  | changeOfOwner
  deriving DecidableEq, Repr

/-- Quarters of the calendar year that are paid. Reading adopted: the quarter of the event counts.
    [RDLEG:2004:2 art. 96] «El período impositivo coincide con el año natural, salvo en el caso de primera adquisición de los vehículos.» «El importe de la cuota del impuesto se
    prorrateará por trimestres naturales en los casos de primera adquisición o baja definitiva del vehículo.» -/
def quartersPaid (e : VehicleEvent) (month : Nat) : Nat :=
  match e with
  | .firstAcquisition => 4 - (month - 1) / 3
  | .finalDeregistration => (month - 1) / 3 + 1
  | .changeOfOwner => 4

/-- Selling a used car gives nothing back: whoever is on the registration certificate on the first of January pays the year. Scrapping it does. -/
theorem sale_and_scrapping (m : Nat) : quartersPaid .changeOfOwner m = 4 ∧ quartersPaid .finalDeregistration 2 = 1 := ⟨rfl, rfl⟩

/-! ## Building works, *Impuesto sobre Construcciones, Instalaciones y Obras* -/

/-- Highest tax. `cost`: material cost of the works, without VAT, fees, and the profit of the builder.
    [RDLEG:2004:2 art. 102] «La base imponible del impuesto está constituida por el coste real y efectivo de la construcción, instalación u obra, y se entiende por tal, a estos efectos, el
    coste de ejecución material de aquélla. No forman parte de la base imponible el Impuesto sobre el Valor Añadido» «ni tampoco los honorarios de profesionales, el beneficio
    empresarial del contratista» «sin que dicho tipo pueda exceder del cuatro por cien» It is due when the works begin, with or without licence: «aun cuando no se haya
    obtenido la correspondiente licencia». -/
def worksTaxCeiling (cost : NatCents) : NatCents := applyBpsFloor cost 400

/-! ## Increase in value of urban land, *plusvalía municipal* -/

/-- Whole months from acquisition to transfer. -/
def wholeMonths (acquired transferred : Date) : Nat :=
  let m := (Core.monthIndex transferred - Core.monthIndex acquired).toNat
  if acquired.addMonths m ≤ transferred then m else m - 1

/-- Highest factors in hundredths, for less than one year, then 1, 2, … 19, and 20 years or more. -/
def factorsOf2023 : List Nat := [15, 15, 14, 15, 17, 18, 19, 18, 15, 12, 10, 9, 9, 9, 9, 10, 13, 17, 23, 29, 45]
def factorsUntilNovember2026 : List Nat := [15, 15, 14, 14, 16, 18, 19, 20, 19, 15, 12, 10, 9, 9, 9, 9, 10, 13, 17, 23, 40]
def factorsOfJanuary : List Nat := [16, 15, 15, 15, 16, 18, 20, 22, 23, 21, 16, 13, 11, 10, 10, 10, 10, 12, 16, 22, 35]
def factorsSinceDecember2026 : List Nat := [17, 16, 16, 17, 17, 19, 21, 23, 24, 25, 22, 18, 14, 12, 11, 11, 11, 11, 13, 20, 30]

/-- Table in force when the tax fell due. The Constitutional Court annulled the older rules on the base (arts. 107 and 110, STC 59/2017 and later); the present ones date from
    November 2021 (RDL 26/2021). Decrees changed it from 1 January 2025 and from 1 January 2026, and lost their effect when the Congress repealed
    them, on 23 January 2025 and 28 January 2026. A first decree for December 2026 was repealed too and repeated in October. For 2023 and since 1 January 2024: [RDL:2023:8 art. 24] «Con
    efectos desde el día 1 de enero de 2024, los importes máximos de los coeficientes a aplicar sobre el valor del terreno en el momento del devengo». Before 2023: `none`.
    [RDL:2026:29 art. 10] «Con efectos desde el 1 de diciembre de 2026, los importes máximos de los coeficientes a aplicar sobre el valor del terreno en el momento del devengo»
    [RDLEG:2004:2 art. 107] «Inferior a 1 año. | 0,17 // 1 año. | 0,16 // 2 años. | 0,16 // 3 años. | 0,17 // 4 años. | 0,17 // 5 años. | 0,19 // 6 años. | 0,21 // 7 años. | 0,23 // 8 años. |
    0,24 // 9 años. | 0,25 // 10 años. | 0,22 // 11 años. | 0,18 // 12 años. | 0,14 // 13 años. | 0,12 // 14 años. | 0,11 // 15 años. | 0,11 // 16 años. | 0,11 // 17 años. | 0,11 //
    18 años. | 0,13 // 19 años. | 0,20 // Igual o superior a 20 años. | 0,30» -/
def factorTable (due : Date) : Option (List Nat) :=
  if due < ⟨2023, 1, 1⟩ then none
  else if due < ⟨2024, 1, 1⟩ then some factorsOf2023
  else if (⟨2025, 1, 1⟩ ≤ due ∧ due < ⟨2025, 1, 23⟩) ∨ (⟨2026, 1, 1⟩ ≤ due ∧ due < ⟨2026, 1, 28⟩) then some factorsOfJanuary
  else if due < ⟨2026, 12, 1⟩ then some factorsUntilNovember2026
  else some factorsSinceDecember2026

/-- Highest factor in hundredths × 12, so that whole months of the first year can be counted. A town may have lower ones in its ordinance; higher ones give
    way to these. [RDLEG:2004:2 art. 107] «En el cómputo del número de años transcurridos se tomarán años completos, es decir, sin tener en cuenta las fracciones de año. En el caso de que el
    periodo de generación sea inferior a un año, se prorrateará el coeficiente anual teniendo en cuenta el número de meses completos, es decir, sin tener en cuenta las
    fracciones de mes.» «se aplicará este directamente hasta que entre en vigor la nueva ordenanza fiscal que corrija dicho exceso» -/
def factorTwelfths (table : List Nat) (months : Nat) : Nat :=
  let years := months / 12
  if years = 0 then table.getD 0 0 * months else table.getD (min years 20) 0 * 12

/-- How the land came to the one who transfers it now. -/
inductive Acquisition where
  /-- The tax fell due then. -/
  | taxed
  /-- The tax did not: assets brought into or paid out of the property of spouses, divorce, restructuring of companies. -/
  | notSubject
  /-- It did not because it was shown that the value had not grown. -/
  | noGain
  deriving DecidableEq, Repr

/-- Day from which the years are counted. A transfer between spouses does not start them anew.
    [RDLEG:2004:2 art. 107] «En los supuestos de no sujeción, salvo que por ley se indique otra cosa, para el cálculo del periodo de generación del incremento de valor puesto de
    manifiesto en una posterior transmisión del terreno, se tomará como fecha de adquisición, a los efectos de lo dispuesto en el párrafo anterior, aquella en la que se
    produjo el anterior devengo del impuesto.» [RDLEG:2004:2 art. 104] «no se tendrá en cuenta el periodo anterior a su adquisición» -/
def yearsCountFrom (a : Acquisition) (acquired previousAccrual : Date) : Date :=
  match a with
  | .taxed | .noGain => acquired
  | .notSubject => previousAccrual

/-- Base by the table. `acquired`: see `yearsCountFrom`. `landValue`: cadastral value of the land on the day of the transfer. -/
def tableBase (due : Date) (acquired : Date) (landValue : NatCents) : Option NatCents :=
  (factorTable due).map fun t => landValue * factorTwelfths t (wholeMonths acquired due) / 1200

/-- Prices for the real gain. Each is the higher of the price in the deed and the one verified by the administration, without costs and taxes; for gifts and
    inheritances the value declared for that tax takes the place of the deed. Land and total cadastral value give the share of the land. -/
structure RealGain where
  acquiredFor : NatCents
  transferredFor : NatCents
  landCadastral : Nat
  totalCadastral : Nat
  deriving DecidableEq, Repr

/-- Gain on the land, zero if there is none. If no cadastral value is entered (0), the whole price is taken as that of the land.
    [RDLEG:2004:2 art. 104] «se tomará en cada caso el mayor de los siguientes valores, sin que a estos efectos puedan computarse los gastos o tributos que graven dichas operaciones: el que
    conste en el título que documente la operación o el comprobado, en su caso, por la Administración tributaria» «se tomará como valor del suelo a estos efectos el que resulte
    de aplicar la proporción que represente en la fecha de devengo del impuesto el valor catastral del terreno respecto del valor catastral total y esta proporción se aplicará
    tanto al valor de transmisión como, en su caso, al de adquisición» -/
def RealGain.amount (g : RealGain) : NatCents :=
  if g.totalCadastral = 0 then g.transferredFor - g.acquiredFor else (g.transferredFor - g.acquiredFor) * g.landCadastral / g.totalCadastral

/-- Taxable base, by the wording of November 2021, written after the Constitutional Court had annulled the older one. `proved`: the taxpayer declares the transfer, brings both deeds and asks for it; otherwise only the table counts.
    [RDLEG:2004:2 art. 104] «No se producirá la sujeción al impuesto en las transmisiones de terrenos respecto de los cuales se constate la inexistencia de incremento de valor por diferencia
    entre los valores de dichos terrenos en las fechas de transmisión y adquisición. Para ello, el interesado en acreditar la inexistencia de incremento de valor deberá declarar
    la transmisión, así como aportar los títulos que documenten la transmisión y la adquisición»
    [RDLEG:2004:2 art. 107] «Cuando, a instancia del sujeto pasivo, conforme al procedimiento establecido en el artículo 104.5, se constate que el importe del incremento de valor es inferior al
    importe de la base imponible determinada con arreglo a lo dispuesto en los apartados anteriores de este artículo, se tomará como base imponible el importe de dicho
    incremento de valor.» -/
def landGainBase (byTable : NatCents) (g : RealGain) (proved : Bool) : NatCents :=
  if proved then min byTable g.amount else byTable

/-- [RDLEG:2004:2 art. 108] «sin que dicho tipo pueda exceder del 30 por ciento» -/
def landGainTax (base : NatCents) (rateBps : BasisPoints) : NatCents := applyBpsFloor base (min rateBps 3000)

/-- Bought at the price of sale or above: no tax, if it is proved. -/
theorem no_gain_no_tax (t : NatCents) (g : RealGain) (h : g.transferredFor ≤ g.acquiredFor) : landGainBase t g true = 0 := by
  have : g.transferredFor - g.acquiredFor = 0 := Nat.sub_eq_zero_of_le h
  simp [landGainBase, RealGain.amount, this]

/-- Asking for the real gain can never make the tax higher. -/
theorem asking_never_harms (t : NatCents) (g : RealGain) : landGainBase t g true ≤ landGainBase t g false := by
  simp only [landGainBase, ite_true, Bool.false_eq_true, ite_false]; exact Nat.min_le_left _ _

/-- FINDING: the loss must be shown. The same loss-making sale is taxed in full if the seller stays silent, and costs do not count: bought for 200 000 plus
    20 000 of costs, sold for 210 000, there is a gain of 10 000 although money was lost. -/
theorem silence_and_costs :
    landGainBase (euros 5000) ⟨euros 200000, euros 150000, 50, 100⟩ false = euros 5000 ∧
    landGainBase (euros 5000) ⟨euros 200000, euros 150000, 50, 100⟩ true = 0 ∧
    landGainBase (euros 5000) ⟨euros 200000, euros 210000, 50, 100⟩ true = euros 5000 := by decide

/-- FINDING: only whole months count in the first year, so whoever sells within a month of buying pays nothing, whatever the gain. -/
theorem sold_within_a_month (t : List Nat) : factorTwelfths t 0 = 0 := by simp [factorTwelfths]

theorem quick_sale : tableBase ⟨2026, 3, 9⟩ ⟨2026, 2, 10⟩ (euros 100000) = some 0 ∧
    tableBase ⟨2026, 3, 10⟩ ⟨2026, 2, 10⟩ (euros 100000) = some (euros 1250) := by decide

/-- FINDING: the tax does not grow with the years. On the day before December 2026 land held for 13 years is taxed on 9 % of its value, held for one year
    on 15 %; and the factor jumps from 23 to 40 % with the twentieth year. -/
theorem not_monotone :
    tableBase ⟨2026, 11, 30⟩ ⟨2013, 6, 1⟩ (euros 100000) = some (euros 9000) ∧
    tableBase ⟨2026, 11, 30⟩ ⟨2025, 6, 1⟩ (euros 100000) = some (euros 15000) ∧
    tableBase ⟨2026, 11, 30⟩ ⟨2006, 12, 1⟩ (euros 100000) = some (euros 23000) ∧
    tableBase ⟨2026, 11, 30⟩ ⟨2006, 11, 30⟩ (euros 100000) = some (euros 40000) := by decide

/-- The December table is dearer for everybody except those who held for 17 years or more. -/
theorem december_dearer :
    (List.range 21).filter (fun i => factorsSinceDecember2026.getD i 0 ≤ factorsUntilNovember2026.getD i 0) = [17, 18, 19, 20] := by decide

/-- FINDING: a repealed decree still counts for the days it lived: held for ten years, land transferred on 27 January 2026 has a base of 16 %, on 28 January 12 %. -/
theorem january_window :
    tableBase ⟨2026, 1, 27⟩ ⟨2015, 6, 1⟩ (euros 100000) = some (euros 16000) ∧
    tableBase ⟨2026, 1, 28⟩ ⟨2015, 6, 1⟩ (euros 100000) = some (euros 12000) := by decide

/-- (Number 4 of art. 110, annulled in part by the Constitutional Court in 2017, was written anew in 2021.) Last day for the declaration, or for the self-assessment with payment where the ordinance has it.
    [RDLEG:2004:2 art. 110] «a) Cuando se trate de actos ínter vivos, el plazo será de treinta días hábiles. b) Cuando se trate de actos por causa de muerte, el plazo será de seis meses
    prorrogables hasta un año a solicitud del sujeto pasivo.» -/
def landGainDeclaration (p : Place) (due : Date) (byDeath extended : Bool) : Date :=
  if byDeath then adminExpiry p due (if extended then .years 1 else .months 6) else adminDaysExpiry p due 30

/-- The debtor of a mortgage who gives the dwelling in payment, or loses it in the enforcement of the mortgage, is exempt. `habitual`: registered there (*empadronado*) for the two years before
    without interruption, or since the purchase. `otherMeansFound`: he or a member of his family unit had other goods enough for the whole mortgage debt; the contrary is presumed.
    [RDLEG:2004:2 art. 105] «Las transmisiones realizadas por personas físicas con ocasión de la dación en pago de la vivienda habitual del deudor hipotecario o garante del mismo, para la cancelación
    de deudas garantizadas con hipoteca que recaiga sobre la misma, contraídas con entidades de crédito o cualquier otra entidad que, de manera profesional, realice la actividad de
    concesión de préstamos o créditos hipotecarios. Asimismo, estarán exentas las transmisiones de la vivienda en que concurran los requisitos anteriores, realizadas en ejecuciones
    hipotecarias judiciales o notariales.» «Se presumirá el cumplimiento de este requisito.» -/
def dwellingInPaymentExempt (naturalPerson habitual professionalLender otherMeansFound : Bool) : Bool :=
  naturalPerson && habitual && professionalLender && !otherMeansFound

/-- How a transfer came to nothing. -/
inductive Undoing where
  /-- Null, rescinded or resolved by a final decision of a court or authority; `forTaxpayersBreach`: because the taxpayer had not kept the contract. -/
  | byDecision (forTaxpayersBreach : Bool)
  /-- By agreement of the parties. Settlement in conciliation and plain acceptance of the claim in court count as such. -/
  | byAgreement
  deriving DecidableEq, Repr

/-- Undoing a sale by agreement costs the tax twice: it is not refunded, and the return of the land is taxed as a new transfer.
    [RDLEG:2004:2 art. 109] «Si el contrato queda sin efecto por mutuo acuerdo de las partes contratantes, no procederá la devolución del impuesto satisfecho y se considerará como un acto nuevo sujeto
    a tributación. Como tal mutuo acuerdo se estimará la avenencia en acto de conciliación y el simple allanamiento a la demanda.» -/
def Undoing.taxedAgain (u : Undoing) : Bool := decide (u = .byAgreement)

/-- Refund when the transfer is undone by a final decision, within five years of it, and not if it was undone for the fault of the taxpayer.
    [RDLEG:2004:2 art. 109] «siempre que dicho acto o contrato no le hubiere producido efectos lucrativos y que reclame la devolución en el plazo de cinco años desde que la resolución quedó
    firme» There was profit if nothing shows that the parties must give back to each other what they received. «si la rescisión o resolución se declarase por incumplimiento de las obligaciones del sujeto pasivo del impuesto, no habrá lugar a devolución alguna» -/
def landGainRefund (u : Undoing) (final claimed : Date) (profited : Bool) : Bool :=
  decide (u = .byDecision false) && !profited && decide (claimed ≤ civilExpiry final (.years 5))

theorem agreement_or_judgment :
    landGainRefund .byAgreement ⟨2026, 3, 2⟩ ⟨2026, 4, 1⟩ false = false ∧ Undoing.byAgreement.taxedAgain = true ∧
    landGainRefund (.byDecision false) ⟨2026, 3, 2⟩ ⟨2031, 3, 2⟩ false = true ∧ landGainRefund (.byDecision true) ⟨2026, 3, 2⟩ ⟨2026, 4, 1⟩ false = false := by decide

/-! ## Contesting a local tax -/

/-- `large`: town under title X of the act on local government (above 250 000 inhabitants, or a capital above 175 000, or so declared). It has its own body for tax claims.
    [L:1985:7 art. 121] «A los municipios cuya población supere los 250.000 habitantes. b) A los municipios capitales de provincia cuya población sea superior a los 175.000 habitantes.»
    [L:1985:7 art. 137] «El conocimiento y resolución de las reclamaciones sobre actos de gestión, liquidación, recaudación e inspección de tributos e ingresos de derecho público, que sean de
    competencia municipal.» -/
inductive Step where
  | reconsideration | municipalTribunal | court
  deriving DecidableEq, Repr

/-- Steps open against a municipal tax bill, `done` being those already taken. Fills the gap left by `TaxProcedures.reconsiderationOpen`.
    [RDLEG:2004:2 art. 14] «Contra los actos de aplicación y efectividad de los tributos y restantes ingresos de derecho público de las entidades locales, sólo podrá interponerse el recurso
    de reposición que a continuación se regula.» «pudiendo los interesados interponer directamente recurso contencioso-administrativo, todo ello sin perjuicio de los
    supuestos en los que la ley prevé la interposición de reclamaciones económico-administrativas»
    [L:1985:7 art. 137] «La resolución que se dicte pone fin a la vía administrativa y contra ella sólo cabrá la interposición del recurso contencioso-administrativo.» «los interesados podrán,
    con carácter potestativo, presentar previamente contra los actos previstos en el apartado 1 a) el recurso de reposición» -/
def openSteps (large : Bool) (done : List Step) : List Step :=
  if done.contains .municipalTribunal then [.court]
  else match large, done.contains .reconsideration with
    | false, false => [.reconsideration]
    | false, true => [.court]
    | true, false => [.reconsideration, .municipalTribunal]
    | true, true => [.municipalTribunal]

/-- Nobody can go straight to court against a local tax bill. -/
theorem never_straight_to_court (large : Bool) : Step.court ∉ openSteps large [] := by cases large <;> decide

/-- What starts the month for the reconsideration: notification, or for yearly lists the last day of their display.
    [RDLEG:2004:2 art. 14] «dentro del plazo de un mes contado desde el día siguiente al de la notificación expresa del acto cuya revisión se solicita o al de finalización del período de
    exposición pública de los correspondientes padrones o matrículas de contribuyentes u obligados al pago» The appeal is
    decided within a month, else it counts as refused: «El recurso se entenderá desestimado cuando no haya recaído resolución en plazo.» -/
def reconsiderationUntil (p : Place) (start : Date) : Date := adminExpiry p start (.months 1)
def refusedBySilenceAfter (p : Place) (filed : Date) : Date := adminExpiry p filed (.months 1)

/-- The appeal does not suspend the bill, except for penalties; suspension on security is left out.
    [RDLEG:2004:2 art. 14] «La interposición del recurso de reposición no suspenderá la ejecución del acto impugnado, con las consecuencias legales consiguientes, incluso la recaudación de
    cuotas o derechos liquidados, intereses y recargos. Los actos de imposición de sanciones tributarias quedarán automáticamente suspendidos» -/
def suspendedByAppeal (isPenalty : Bool) : Bool := isPenalty

/-- The yearly bill cannot reopen the cadastral value: it had to be contested when it was notified.
    [RDLEG:2004:2 art. 77] «Una vez transcurrido el plazo de impugnación previsto en las citadas notificaciones sin que se hayan utilizado los recursos pertinentes, se entenderán consentidas y
    firmes las bases imponible y liquidable notificadas, sin que puedan ser objeto de nueva impugnación al procederse a la exacción anual del impuesto.» -/
def valueContestableWithYearlyBill (valueNotified periodForAppealOver : Bool) : Bool := !(valueNotified && periodForAppealOver)

end SpanishLaw.Tax.LocalTaxes
