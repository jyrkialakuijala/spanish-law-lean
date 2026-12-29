import SpanishLaw.Tax.LocalTaxes

/-!
# Tariff of the business tax for hotels and shops

*Impuesto sobre Actividades Económicas*: quota by rooms, by town or by area, the element of surface, and what the town and the province add. Who is exempt, and the factor by turnover, are in `Tax.LocalTaxes`.

COVERS RDLEG:1990:1175 regla-4, regla-10, regla-14, regla-16, agrupacion-64, agrupacion-65, agrupacion-66, agrupacion-68
COVERS RDLEG:2004:2 87, 134
LEFT OUT RDLEG:1990:1175 regla-4: powers that go with the quotas of other trades; self-service cash at the till
LEFT OUT RDLEG:1990:1175 regla-10: professionals and artists
LEFT OUT RDLEG:1990:1175 regla-14: motive power, workers, seats, tables II and III (transport, offices), sports grounds, cinemas, schools, provincial and national quotas, offices and stores elsewhere, crises, industries at a standstill
LEFT OUT RDLEG:1990:1175 agrupacion-64: most of the food shops, vending machines
LEFT OUT RDLEG:1990:1175 agrupacion-65: most of the other shops and what else each may sell
LEFT OUT RDLEG:1990:1175 agrupacion-66: other large shops, street trade, mail order; sale of tobacco
LEFT OUT RDLEG:1990:1175 agrupacion-68: guest houses, tourist flats, camp sites; gaming machines
-/

namespace SpanishLaw.Tax.BusinessTaxTariff

open SpanishLaw.Core

/-- Millionths of a euro: the tariff has six decimals, and its text has no rule on rounding. -/
abbrev MicroEuros := Nat

/-! ## Quota of the tariff -/

/-- One room a year in a hotel; `stars` 1 to 5. [RDLEG:1990:1175 art. agrupacion-68] «Hoteles de cinco estrellas «gran lujo»: 4.140 pesetas/habitación. (24,881901 euros) Hoteles de cinco estrellas: 2.898 pesetas/habitación. (17,417331 euros) Hoteles de cuatro estrellas: 1.656 pesetas/habitación. (9,952760 euros) Hoteles y moteles de tres estrellas: 932 pesetas/habitación. (5,601433 euros)
    Hoteles y moteles de dos estrellas: 725 pesetas/habitación. (4,357338 euros) Hoteles y moteles de una estrella: 570 pesetas/habitación. (3,425769 euros)» -/
def hotelRoom (stars : Nat) (grandLuxury : Bool) : Option MicroEuros := match stars with
  | 5 => some (if grandLuxury then 24881901 else 17417331)
  | 4 => some 9952760 | 3 => some 5601433 | 2 => some 4357338 | 1 => some 3425769
  | _ => none

/-- *Hostales* and *pensiones*. [RDLEG:1990:1175 art. agrupacion-68] «Hostales y pensiones de tres estrellas: 725 pesetas/habitación. (4,357338 euros) Hostales y pensiones de dos estrellas: 497 pesetas/habitación. (2,987030 euros) Hostales y pensiones de una estrella: 414 pesetas/habitación. (2,488190 euros)» -/
def hostelRoom (stars : Nat) : Option MicroEuros := match stars with
  | 3 => some 4357338 | 2 => some 2987030 | 1 => some 2488190 | _ => none

/-- Share of the quota, and of the surface, for a lodging open for `months` whole months a year.
    [RDLEG:1990:1175 art. agrupacion-68] «En aquellos hoteles o moteles que permanezcan abiertos menos de ocho meses al año, su cuota será el 70 por ciento de la señalada en este grupo.»
    [RDLEG:1990:1175 art. regla-14] «dicho porcentaje será de aplicación también a la superficie de los locales» Nobody may take the reduction and also strike himself off for the winter: «la presentación de la declaración de baja en la actividad será incompatible con la aplicación de las reducciones en la cuota» -/
def seasonPercent (months : Nat) : Nat := if months < 8 then 70 else 100

/-- Every quota is at least 37.32 euros. Reading adopted: before the surface is added, since the table of weights begins at that sum. [RDLEG:1990:1175 art. regla-16] «Salvo lo previsto en la Regla anterior, el importe mínimo de las cuotas será de 6.210 pesetas. (37,32 euros)» -/
def leastQuota : MicroEuros := 37320000

def lodgingQuota (perRoom : MicroEuros) (rooms months : Nat) : MicroEuros := max leastQuota (perRoom * rooms * seasonPercent months / 100)

/-- FINDING: a hotel open for eight months pays as one open all the year, and one open a day less pays 70 per cent: with 100 rooms and four stars 995 euros or 697. The other elements fall with it. -/
theorem eight_month_cliff : lodgingQuota 9952760 100 8 = lodgingQuota 9952760 100 12 ∧ lodgingQuota 9952760 100 8 = 995276000 ∧ lodgingQuota 9952760 100 7 = 696693200 := by decide

/-- Extra quota for hairdresser, laundry, garage, sports and the like in a hotel, in per cent of the quota of that trade.
    [RDLEG:1990:1175 art. regla-4] «sin pago de cuota adicional alguna» «siempre que los mismos se exploten directamente por aquéllos y se destinen a uso exclusivo de los clientes del establecimiento» «deberán satisfacer el 50 por 100 de la cuota correspondiente a cada uno de ellos, aunque los exploten directamente» «satisfarán el 100 por 100 de las cuotas
    correspondientes a los mismos, con independencia de que dichos servicios se presten con carácter exclusivo a los clientes» -/
def extraServicePercent (runByHotel openToPublic : Bool) : Nat := if !runByHotel then 100 else if openToPublic then 50 else 0

/-- Shop of clothes or of footwear, by the inhabitants of the town, in cents.
    [RDLEG:1990:1175 art. agrupacion-65] «Epígrafe 651.2 Comercio al por menor de toda clase de prendas para el vestido y tocado. Cuota mínima municipal de: – En poblaciones de más de 500.000 habitantes: 57.960 pesetas. (348,35 euros) – En poblaciones de más de 100.000 a 500.000 habitantes: 46.575 pesetas. (279,92 euros) – En poblaciones de más de 40.000 a 100.000 habitantes: 35.190 pesetas. (211,50 euros) – En
    poblaciones de más de 10.000 a 40.000 habitantes: 25.875 pesetas. (155,51 euros) – En las poblaciones restantes: 15.525 pesetas. (93,31 euros)» «Comercio al por menor de calzado» «36.225 pesetas. (217,72 euros)» «28.980 pesetas. (174,17 euros)» «22.149 pesetas. (133,12 euros)» «16.560 pesetas. (99,53 euros)» «11.385 pesetas. (68,43 euros)» -/
def clothesShop (inhabitants : Nat) : NatCents :=
  if 500000 < inhabitants then 34835 else if 100000 < inhabitants then 27992 else if 40000 < inhabitants then 21150 else if 10000 < inhabitants then 15551 else 9331
def shoeShop (inhabitants : Nat) : NatCents :=
  if 500000 < inhabitants then 21772 else if 100000 < inhabitants then 17417 else if 40000 < inhabitants then 13312 else if 10000 < inhabitants then 9953 else 6843

/-- Self-service food shop by whole square metres of its sales room, in cents, the same in every town. Between 399 and 400 the text has a gap, so whole metres.
    [RDLEG:1990:1175 art. agrupacion-64] «cuya sala de ventas tenga una superficie inferior a 120 metros cuadrados. Cuota de: 44.505 pesetas. (267,48 euros)» «cuando la superficie de su sala de ventas se halle comprendida entre 120 y 399 metros cuadrados. Cuota de: 109.710 pesetas. (659,37 euros)» «cuando la superficie de su sala de ventas sea igual o superior a 400 metros cuadrados. Cuota de: 183.195 pesetas.
    (1.101,02 euros)» -/
def foodSelfService (salesRoom : Nat) : NatCents := if salesRoom < 120 then 26748 else if salesRoom < 400 then 65937 else 110102

/-- Small shops of groups 64 and 65 pay a part, by their countable area in hundredths of a square metre.
    [RDLEG:1990:1175 art. agrupacion-65] «tengan una superficie computable inferior a 50 metros cuadrados, la cuota de los grupos o epígrafes correspondientes será el 50 por 100 de la señalada en cada caso. Cuando dicha superficie computable se encuentre comprendida entre 50 y 70 metros cuadrados la cuota de los grupos o epígrafes correspondientes será el 80 por 100» -/
def smallShopPercent (area : Nat) : Nat := if area < 5000 then 50 else if area ≤ 7000 then 80 else 100
def shopQuota (tariff : NatCents) (area : Nat) : MicroEuros := max leastQuota (tariff * 10000 * smallShopPercent area / 100)

/-- Boundaries: 49.99, 50, 70 and 70.01 square metres. -/
theorem small_shops : [4999, 5000, 7000, 7001].map smallShopPercent = [50, 80, 80, 100] := by decide

/-- A shoe shop under 50 square metres in a village: half of 68.43 would be 34.22, so the least quota applies. -/
theorem village_shoe_shop : shopQuota (shoeShop 3000) 4000 = leastQuota := by decide

/-- Department store, by whole square metres of the entire house, with offices, covered parking, stores and the space let to others. It has no element of surface besides.
    [RDLEG:1990:1175 art. agrupacion-66] «Hasta 10.000 m2: 280 pesetas por m2. (1,682834 euros) De 10.001 a 20.000 m2: 271 pesetas por m2. (1,628743 euros) De 20.001 a 30.000 m2: 235 pesetas por m2. (1,412378 euros) De 30.001 a 40.000 m2: 225 pesetas por m2. (1,352277 euros) De 40.001 a 50.000 m2: 214 pesetas por m2. (1,286166 euros) De 50.001 a 60.000 m2: 188 pesetas por m2. (1,129903 euros) De
    60.001 a 70.000 m2: 175 pesetas por m2. (1,051771 euros) Exceso de 70.000 m2: 75 pesetas por m2. (0,450759 euro)» «Hasta 10.000 m2: 233 pesetas por m2. (1,400358 euros) De 10.001 a 20.000 m2: 223 pesetas por m2. (1,340257 euros) De 20.001 a 30.000 m2: 207 pesetas por m2. (1,244095 euros) Exceso de 30.000 m2: 185 pesetas por m2. (1,111872 euros)» «se computará la superficie íntegra del
    establecimiento» «Asimismo, se computarán las zonas ocupadas por terceros» «No se computarán, sin embargo, las superficies descubiertas»
    [RDLEG:1990:1175 art. regla-14] «no se aplicará en la determinación de aquellas cuotas para cuyo cálculo las tarifas del impuesto hayan tenido en cuenta expresamente, como elemento tributario, la superficie» -/
def departmentStoreRates : List MicroEuros := [1682834, 1628743, 1412378, 1352277, 1286166, 1129903, 1051771, 450759]
def hypermarketRates : List MicroEuros := [1400358, 1340257, 1244095, 1111872]
/-- Each step of 10 000 square metres at its own rate, the last rate for all the rest. -/
def byBrackets : List MicroEuros → Nat → MicroEuros
  | [], _ => 0
  | [r], a => r * a
  | r :: rest, a => r * min a 10000 + byBrackets rest (a - 10000)

/-- FINDING: the tariff does not say whether each rate is for its own step or for the whole house. On the second reading a department store would pay less for one square metre more. So the first is adopted above; the word "exceso" in the last line and the rule on the element of surface point the same way. -/
theorem whole_area_reading_is_absurd : 1628743 * 10001 < 1682834 * 10000 ∧ byBrackets departmentStoreRates 10000 < byBrackets departmentStoreRates 10001 := by decide

/-- General store of group 662, in cents; the whole quota is 50 or 80 per cent for a small one as above. [RDLEG:1990:1175 art. agrupacion-66] «Cuota de: 67.275 pesetas. (404,33 euros)» «con población de derecho inferior a 2.500 habitantes, tributará por una cuota de 6.210 pesetas. (37,32 euros)» -/
def generalStore (inhabitants : Nat) : NatCents := if inhabitants < 2500 then 3732 else 40433

/-! ## Element of surface -/

/-- Areas in hundredths of a square metre. Gardens, drives and open parking are not counted at all. -/
structure Premises where
  /-- Built, directly for the lodging itself. -/
  lodging : Nat
  /-- Other built area, with the rooms of the extra services. -/
  otherBuilt : Nat
  storesAndCoveredParking : Nat
  /-- Open ground on which the trade is carried on. -/
  openGroundUsed : Nat
  deriving DecidableEq, Repr

/-- Countable area. Reading adopted: a hotel takes 40 per cent off the lodging part and five off the rest.
    [RDLEG:1990:1175 art. regla-14] «El 20 por 100 de la superficie no construida o descubierta» «no se computará, a ningún efecto, la superficie no construida o descubierta en la que no se realice directamente la actividad» «El 55 por 100 de la superficie de los almacenes y depósitos de todas clases.» «El 55 por 100 de la superficie de los aparcamientos cubiertos.» «se deducirá, en todo caso, el 5 por 100»
    «Tratándose de la actividad de hospedaje, la deducción a que se refiere el párrafo anterior será del 40 por ciento, si bien dicha deducción se aplicará, exclusivamente, sobre el número total de metros cuadrados de superficie construida destinada directamente a la referida actividad principal de hospedaje.» -/
def Premises.countable (p : Premises) (season : Nat) : Nat :=
  (p.lodging * 6000 + (100 * p.otherBuilt + 55 * p.storesAndCoveredParking + 20 * p.openGroundUsed) * 95) * season / 1000000

/-- Rates per square metre, one list for each size of town.
    [RDLEG:1990:1175 art. regla-14] «De 0 a 500 m2 | 0,721215 | 0,504850 | 0,330557 | 0,204344 | 0,102172 | 0,042071 // De 500,1 a 3.000 m2 | 0,558941 | 0,390658 | 0,252425 | 0,150253 | 0,078132 | 0,036061 // De 3.000,1 a 6.000 m2 | 0,444749 | 0,312526 | 0,210354 | 0,126213 | 0,066111 | 0,030051 // De 6.000,1 a 10.000 m2 | 0,384648 | 0,270455 | 0,174294 | 0,108182 | 0,060101 | 0,030051 // Exceso de 10.000 m2 | 0,330557 |
    0,234395 | 0,150253 | 0,090152 | 0,048081 | 0,024040» «Más de 500.000 habitantes | De 100.001 a 500.000 hbts. | De 50.001 a 100.000 hbts. | De 20.001 a 50.000 hbts. | De 5.001 a 20.000 hbts. | Menos de 5.000 hbts.» -/
def surfaceRates (inhabitants : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  if 500000 < inhabitants then some (721215, 558941, 444749, 384648, 330557)
  else if 100000 < inhabitants then some (504850, 390658, 312526, 270455, 234395)
  else if 50000 < inhabitants then some (330557, 252425, 210354, 174294, 150253)
  else if 20000 < inhabitants then some (204344, 150253, 126213, 108182, 90152)
  else if 5000 < inhabitants then some (102172, 78132, 66111, 60101, 48081)
  else if inhabitants < 5000 then some (42071, 36061, 30051, 30051, 24040)
  else none

/-- FINDING: a town of exactly 5 000 inhabitants is in no column of the table. -/
theorem five_thousand_forgotten (n : Nat) : surfaceRates n = none ↔ n = 5000 := by
  unfold surfaceRates; repeat' split
  all_goals simp
  all_goals omega

/-- Each step of the area at its own rate. `area` in hundredths of a square metre. [RDLEG:1990:1175 art. regla-14] «será el resultante de sumar, en su caso, los valores parciales correspondientes a cada tramo de superficie del local» -/
def surfaceValue (r : Nat × Nat × Nat × Nat × Nat) (area : Nat) : MicroEuros :=
  (min area 50000 * r.1 + min (area - 50000) 250000 * r.2.1 + min (area - 300000) 300000 * r.2.2.1 + min (area - 600000) 400000 * r.2.2.2.1 + (area - 1000000) * r.2.2.2.2) / 100

/-- Weight of the surface in tenths, by the quota before it. [RDLEG:1990:1175 art. regla-14] «De 37,32 a 622,05 | 1,0 | 0,5 // De 622,06 a 1.244,10 | 1,5 | 0,5 // De 1.244,11 a 3.110,24 | 2,0 | 1,0 // De 3.110,25 a 6.220,48 | 2,5 | 1,5 // Más de 6.220,48 | 3,0 | 2,0» -/
def surfaceWeight (quota : MicroEuros) : Nat :=
  if quota ≤ 622050000 then 10 else if quota ≤ 1244100000 then 15 else if quota ≤ 3110240000 then 20 else if quota ≤ 6220480000 then 25 else 30

/-- Quota with the surface, for one house. Each house and each trade in it pays its own. [RDLEG:1990:1175 art. regla-10] «el sujeto pasivo estará obligado a satisfacer tantas cuotas mínimas municipales» «cuantos locales en los que ejerza la actividad. Si en un mismo local se ejercen varias actividades, se satisfarán tantas cuotas mínimas municipales cuantas actividades se realicen» -/
def quotaWithSurface (quota : MicroEuros) (countable inhabitants : Nat) : Option MicroEuros :=
  (surfaceRates inhabitants).map fun r => quota + surfaceValue r countable * surfaceWeight quota / 10

/-- Four stars, 100 rooms, 5 000 square metres of lodging, in a city of 300 000: 995.28 for the rooms and 1 843.61 for the surface; open for seven months much less, for the rooms and the area both fall and with them the rate of a step. -/
theorem city_hotel :
    (Premises.mk 500000 0 0 0).countable 100 = 300000 ∧ quotaWithSurface (lodgingQuota 9952760 100 12) 300000 300000 = some 2838881000 ∧
    (Premises.mk 500000 0 0 0).countable 70 = 210000 ∧ quotaWithSurface (lodgingQuota 9952760 100 7) 210000 300000 = some 2012909900 := by decide

/-- FINDING: one room more can raise the tax on every square metre by half. With the same area a four-star hotel of 62 rooms has weight 1, one of 63 rooms 1.5. -/
theorem one_room_more : surfaceWeight (lodgingQuota 9952760 62 12) = 10 ∧ surfaceWeight (lodgingQuota 9952760 63 12) = 15 := by decide

/-- A change of up to a fifth of an element leaves the quota as it was; a larger one must be declared. [RDLEG:1990:1175 art. regla-14] «Las oscilaciones en más o en menos no superiores al 20 por 100 de los elementos tributarios, no alterarán la cuantía de las cuotas por las que se venga tributando.» -/
def changeCounts (before now : Nat) : Bool := decide (20 * before < 100 * (if before ≤ now then now - before else before - now))

theorem twenty_rooms_more_unnoticed : changeCounts 100 120 = false ∧ changeCounts 100 121 = true ∧ changeCounts 100 80 = false := by decide

/-! ## What is paid -/

/-- Whether a town's scale of factors for its streets, from the best category down or up, in hundredths, is allowed. A town need not have one; with one kind of street only it may not.
    [RDLEG:2004:2 art. 87] «los ayuntamientos podrán establecer una escala de coeficientes» «no podrá ser inferior a 2 ni superior a 9» «no podrá ser menor de 0,10» -/
def streetScaleAllowed (scale : List Nat) : Bool :=
  let apart (a b : Nat) : Bool := decide (a + 10 ≤ b ∨ b + 10 ≤ a)
  decide (2 ≤ scale.length ∧ scale.length ≤ 9) && scale.all (fun s => decide (40 ≤ s ∧ s ≤ 380)) && (scale.zip (scale.drop 1)).all fun p => apart p.1 p.2

theorem street_scales : streetScaleAllowed [380, 200, 40] = true ∧ streetScaleAllowed [200] = false ∧ streetScaleAllowed [200, 195] = false ∧ streetScaleAllowed [390, 200] = false := by decide

/-- Quota times the factor by turnover, times the factor of the street if the town has one, plus the surcharge of the province on the part before the street. Factors in hundredths, surcharge in per cent. `none`: outside what the act allows, or no factor by turnover.
    [RDLEG:2004:2 art. 87] «Dicho coeficiente no podrá ser inferior a 0,4 ni superior a 3,8.» «En los municipios en los que no sea posible distinguir más de una categoría de calle, no se podrá establecer el coeficiente de situación.»
    [RDLEG:2004:2 art. 134] «recaerá sobre las cuotas municipales modificadas por la aplicación del coeficiente de ponderación previsto en el artículo 86 de esta ley y su tipo no podrá ser superior al 40 por ciento» -/
def tax (quota : MicroEuros) (turnover : Option NatCents) (street : Option Nat) (surcharge : Nat) : Option MicroEuros :=
  match LocalTaxes.turnoverFactor turnover with
  | none => none
  | some f =>
    let s := street.getD 100
    if s < 40 ∨ 380 < s ∨ 40 < surcharge then none else some (quota * f * (s + surcharge) / 10000)

/-- The hotel above with a turnover of six million, in a street at 2.00, with a surcharge of 20 per cent: 8 119.20 euros. At most a tariff quota can grow to 1.35 times 4.2, that is 5.67 times. -/
theorem city_hotel_pays : tax 2838881000 (some (euros 6000000)) (some 200) 20 = some 8119199660 ∧ tax 1000000 (some (euros 200000000)) (some 380) 40 = some 5670000 := by decide

end SpanishLaw.Tax.BusinessTaxTariff
