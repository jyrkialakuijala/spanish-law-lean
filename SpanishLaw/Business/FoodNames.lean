import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Names of foods: bread, Iberian pork, beer, vinegar

Real Decreto 308/2019 (bread), 4/2014 (Iberian ham, shoulder, loin and meat), 678/2016 (beer) and 661/2012 (vinegar), with the changes made to bread and vinegar by Real Decreto 142/2026 from 1 March 2026.
The names of honey, chocolate, jam, cheese and sweets are fixed in annexes that are not among the texts. General rules on labels are in `Business/FoodStandards.lean`. Shares are in hundredths of one per cent unless said otherwise.

COVERS RD:2019:308 1-6, 8-11, 13-15, da-1, dt-2
COVERS RD:2014:4 1-4, 6-9, 11-12, 17, da-3, da-4
COVERS RD:2016:678 1-9, da-1
COVERS RD:2012:661 3-5, 7-8, 10-11, da-unica
LEFT OUT RD:2019:308 1: object
LEFT OUT RD:2019:308 13: names under the protected designations of the Union
LEFT OUT RD:2014:4 1, 2: pork of Portugal under the agreement of the two states; definitions
LEFT OUT RD:2014:4 9: seals in the slaughterhouse and their numbers; only the colours and the loss of the name
LEFT OUT RD:2014:4 6: load of animals per hectare, from an annex that is not among the texts
LEFT OUT RD:2014:4 7, 8: general rules on the keeping of pigs, which hold besides
LEFT OUT RD:2014:4 11: phases of the making
LEFT OUT RD:2014:4 17: which fines, by reference to a decree of 1983 and regional law
LEFT OUT RD:2016:678 1, 5: object; other ingredients up to two per cent
LEFT OUT RD:2016:678 8: gas; marks on taps
LEFT OUT RD:2012:661 4, 7: heating, bacteria, oxygen; list of raw materials and optional ingredients
LEFT OUT RD:2012:661 8: dry extract, acetoin, methanol
-/

namespace SpanishLaw.Business.FoodNames

open SpanishLaw.Core

/-! ## Bread -/

/-- Bread without any other word. [RD:2019:308 art. 2] «Pan, sin otro calificativo, es el producto resultante de la cocción de una masa obtenida por la mezcla de harina y agua, con o sin adición de sal, fermentada con la ayuda de levadura de panificación o masa madre.» «Adicionalmente, se podrán incorporar a la masa de pan los ingredientes enumerados en esta norma.» -/
structure Dough where
  /-- Another ingredient than flour, water, yeast or sourdough, salt, bran, and whole meal, groats or grains in wholemeal bread. Not counted: starch, vegetable fibre and the like that stand in the place of the flour in gluten-free bread and are needed for the qualities of bread. -/
  extraIngredient : Bool
  /-- *Harina tratada* as the rules on flour define it. Flour treated only to lower its gluten does not count. -/
  treatedFlour : Bool
  /-- A special process: crumbed, baked in a tin, special shape, part of the flour scalded. -/
  specialProcess : Bool
  deriving DecidableEq, Repr

inductive BreadKind where
  | common | special
  deriving DecidableEq, Repr

/-- Common bread is of habitual consumption within a day of baking. Since 1 March 2026 gluten-free bread is common or special like any other, also when other ingredients replace the flour; before, the definitions did not name it, and nothing is answered here for that time.
    [RD:2019:308 art. 3] «Es el pan definido en el primer párrafo del artículo 2, de consumo habitual en las veinticuatro horas siguientes a su cocción, elaborado con harina o harina integral de cereales. Podrá incorporar en su composición salvado de cereales.» «Tendrá también la consideración de “pan común” aquel que, respondiendo a la definición del párrafo anterior, haya sido elaborado con harina exenta de gluten, bien sea de forma natural o porque haya sido objeto de un tratamiento especial para reducir su contenido de gluten, o en el que la harina haya sido sustituida por otros ingredientes exentos de gluten de forma natural necesarios para dotarle de sus atributos intrínsecos, aunque estos sean mayoritarios en su composición.»
    [RD:2019:308 art. 11] «En el pan definido en el párrafo segundo del artículo 3, ingredientes empleados en sustitución de la harina y necesarios para dotarle de sus atributos intrínsecos, tales como almidones o fibras vegetales.»
    [RD:2019:308 art. 5] «Es el pan no incluido en la definición de pan común, que reúna alguna de las condiciones siguientes» «Que se haya incorporado una harina tratada, definida en la legislación vigente.» «Que se haya incorporado cualquier ingrediente de acuerdo con el artículo 11.3.» «Que se haya incorporado en la elaboración un procedimiento tecnológico especial, diferente de los utilizados habitualmente para la elaboración del pan común» -/
def breadKind (d : Dough) : BreadKind := if d.extraIngredient || d.treatedFlour || d.specialProcess then .special else .common

/-- How a bread with whole-grain flour may be called. The whole-grain share is of all the flour, whole meal and grains included; the sourdough of a fully wholemeal bread must be wholemeal too.
    [RD:2019:308 art. 4] «Se denominarán «pan 100 % integral» o «pan integral» los panes elaborados con harina exclusivamente integral.» «Los panes en los que la harina utilizada en la elaboración no sea exclusivamente integral incluirán en la denominación la mención «elaborado con harina integral X %», correspondiendo «X» al porcentaje de harina integral utilizada.» «Dicho porcentaje se calculará sobre la harina total utilizada en la elaboración.» «La masa madre utilizada para la elaboración de «pan 100 % integral» deberá proceder de harina integral.» «El término «integral» podrá ser sustituido por «de grano entero».» «Queda prohibido el uso de la denominación «pan integral» en el etiquetado de panes diferentes a los descritos en el apartado a).» -/
inductive WholemealName where
  | wholemealBread
  | madeWithWholemeal (share : Nat)
  | none
  deriving DecidableEq, Repr

def wholemealName (wholeGrainShare : Nat) (sourdoughWholemeal : Bool) : WholemealName :=
  if 10000 ≤ wholeGrainShare ∧ sourdoughWholemeal = true then .wholemealBread
  else if 0 < wholeGrainShare then .madeWithWholemeal wholeGrainShare
  else .none

/-- Either name is complete only with the cereal or cereals of the flour. [RD:2019:308 art. 4] «La denominación se completará con el nombre del cereal o cereales de los que procedan la harina o las harinas utilizadas.» -/
def wholemealLabelOk (legal printed : WholemealName) (cerealNamed : Bool) : Bool := legal == printed && (cerealNamed || printed == .none)

theorem wholemeal_label_examples :
    wholemealLabelOk (wholemealName 10000 true) .wholemealBread false = false ∧ wholemealLabelOk (wholemealName 10000 true) .wholemealBread true = true ∧
    wholemealLabelOk (wholemealName 7500 true) .wholemealBread true = false ∧ wholemealLabelOk (wholemealName 7500 true) (.madeWithWholemeal 7500) true = true := by decide

/-- Ninety-nine per cent of wholemeal flour is no wholemeal bread: there is no tolerance. -/
theorem no_tolerance_for_wholemeal (s : Nat) (b : Bool) (h : s < 10000) : wholemealName s b ≠ .wholemealBread := by
  unfold wholemealName
  split
  · omega
  · split <;> simp

/-- Bread of other cereals: "rye bread" without a share only if all the flour is rye; else the share stands after each cereal named.
    [RD:2019:308 art. 4] «es el pan elaborado, exclusivamente, con harina de un cereal distinto al trigo. Se denominarán «pan 100 % de» o «pan de» seguido del nombre del cereal.» «A continuación de cada nombre de cereal se indicará el porcentaje que dicha harina representa, respecto al total de la harina incorporada en el pan.» -/
def cerealNameNeedsShare (shareOfCereal : Nat) : Bool := decide (shareOfCereal < 10000)

/-- Multigrain: at least three flours, two of cereals; each of the three largest ten per cent or more; cereals together thirty or more. The flours are `(share, isCereal)`, in falling order.
    [RD:2019:308 art. 6] «Es el pan elaborado con tres o más harinas diferentes, de las cuales dos al menos procederán de cereales. Cada una de las tres harinas mayoritarias estará en una proporción mínima del diez por ciento y las harinas procedentes de cereales no podrán suponer menos del treinta por ciento, sobre la mezcla total de harinas.» -/
def multigrain (flours : List (Nat × Bool)) : Bool :=
  let cereals := flours.filter (·.2)
  decide (3 ≤ flours.length) && decide (2 ≤ cereals.length) && (flours.take 3).all (fun f => decide (1000 ≤ f.1)) && decide (3000 ≤ (cereals.map (·.1)).sum)

/-- Wheat 85, rye 10 and spelt 5 per cent is not multigrain; wheat 70, rye 20, spelt 10 is. -/
theorem multigrain_examples :
    multigrain [(8500, true), (1000, true), (500, true)] = false ∧ multigrain [(7000, true), (2000, true), (1000, true)] = true ∧
    multigrain [(7500, false), (1500, true), (1000, true)] = false := by decide

/-- Salt in common bread, in hundredths of a gram for 100 grams of bread, by method of analysis; binding since 1 April 2022.
    [RD:2019:308 art. 11] «debe ser de 1,31 gramos por 100 gramos de pan» «si se analiza mediante determinación de cloruros o de 1,66 gramos de sal por 100 gramos de pan» [RD:2019:308 art. dt-2] «será obligatorio a partir del 1 de abril de 2022» -/
def saltAllowed (k : BreadKind) (totalSodiumMethod : Bool) (salt : Nat) : Bool :=
  k == .special || decide (salt ≤ if totalSodiumMethod then 166 else 131)

/-- Statements that need a condition. Temperatures in tenths of a degree, acidity in hundredths of pH.
    [RD:2019:308 art. 14] «Los panes elaborados conforme al método de elaboración artesana, definido en el artículo 10, podrán incluir la expresión «de elaboración artesana».» «Los panes que en su proceso de elaboración incorporen levadura de panificación y realicen una fermentación de la masa, después del amasado y antes de la cocción, a una temperatura superior a 4 ºC durante al menos ocho horas, podrán incluir la mención «elaborado con larga fermentación»» «en una proporción igual o superior al 5 % del peso total de la harina de la masa final y sin la adición de aditivos, podrán indicar la mención «elaborado con masa madre»» «deberá tener un pH inferior a 4,2» «deberán tener un pH inferior a 4,8» «en una dosis máxima de 0,2 % del peso de la harina total utilizada en la masa final» «solo podrá utilizarse para los panes cocidos íntegramente en un horno que utilice como combustible la leña» -/
inductive BreadClaim where
  /-- The dough holds baker's yeast; hours between kneading and baking. -/
  | longFermentation (yeastAdded : Bool) (tenthsOfDegree hours : Nat)
  /-- Share of active sourdough on the flour of the final dough; pH of the sourdough, and of dough and bread; share of baker's yeast added at the end. The acidity (more than 6 millilitres) must be met too. -/
  | sourdough (share : Nat) (additives : Bool) (phSourdough phBread : Nat) (yeast : Nat) (acidityOverSix : Bool)
  | woodOven (onlyWood : Bool)
  /-- All conditions of article 10 and of the rules on crafts. -/
  | artisan (allConditions : Finding)
  deriving DecidableEq, Repr

def BreadClaim.allowed : BreadClaim → Option Bool
  | .longFermentation y t h => some (y && decide (40 < t) && decide (8 ≤ h))
  | .sourdough s add ph1 ph2 y ac => some (decide (500 ≤ s) && !add && decide (ph1 < 420) && decide (ph2 < 480) && decide (y ≤ 20) && ac)
  | .woodOven w => some w
  | .artisan f => f.decide true false

theorem sourdough_examples :
    (BreadClaim.sourdough 500 false 419 479 20 true).allowed = some true ∧ (BreadClaim.sourdough 2000 false 400 470 21 true).allowed = some false ∧
    (BreadClaim.longFermentation true 40 24).allowed = some false ∧ (BreadClaim.longFermentation true 41 8).allowed = some true ∧
    (BreadClaim.longFermentation false 200 24).allowed = some false := by decide

/-- What "made by craft" asks for. [RD:2019:308 art. 10] «se cumpla la legislación que le sea aplicable en materia de artesanía y se respeten, en su conjunto, las siguientes condiciones» «Se haya elaborado conforme a lo establecido en este real decreto.» «En el proceso de elaboración primará el factor humano sobre el mecánico.» «Se realizará una fermentación en bloque de la masa, salvo en las masas refinadas con cilindros.» «La producción no se realizará en grandes series. El formado de las piezas se realizará, total o parcialmente, de forma manual de manera que se obtenga un resultado final individualizado.» «La elaboración se llevará a cabo bajo la dirección de un maestro panadero o asimilado, o artesano con experiencia o conocimientos demostrables.» -/
structure Craft where
  craftLawKept : Bool
  /-- Made as this decree asks. -/
  decreeKept : Bool
  humanFactorPrevails : Bool
  bulkFermentation : Bool
  doughRefinedByRollers : Bool
  noLargeSeries : Bool
  shapedByHandAtLeastPartly : Bool
  masterBakerDirects : Bool
  deriving DecidableEq, Repr

def Craft.ok (c : Craft) : Bool :=
  c.craftLawKept && c.decreeKept && c.humanFactorPrevails && (c.bulkFermentation || c.doughRefinedByRollers) && c.noLargeSeries && c.shapedByHandAtLeastPartly && c.masterBakerDirects

/-- Dried or pasteurised sourdough that no longer raises the dough does not support the claim: only that of article 8 does. [RD:2019:308 art. 8] «cuya función es asegurar la fermentación de la masa de pan» «Asimismo, puede deshidratarse si tras su hidratación contiene una flora viva de bacterias lácticas y levaduras que asegure la fermentación de la masa de pan.» [RD:2019:308 art. 9] «Es la masa madre en la cual los microorganismos se encuentran en estado fisiológicamente inactivo, por haber sido sometida a un tratamiento de secado, pasterización o equivalente» -/
def countsAsSourdough (raisesTheDough : Bool) : Bool := raisesTheDough

/-- How common bread baked `hours` ago may be sold. After a day: apart, with a sign, and told by word of mouth as well. Special bread has no such limit.
    [RD:2019:308 art. 15] «El pan común solo podrá venderse en las 24 horas siguientes a su cocción. Excepcionalmente se autoriza la venta pasado ese tiempo, siempre que las existencias de este tipo de pan estén separadas adecuadamente en el punto de venta y se indique claramente que su cocción se ha realizado hace más de 24 horas, mediante carteles colocados en las vitrinas o estanterías que lo contengan y siempre que al mismo tiempo se informe verbalmente al consumidor de tal circunstancia.» -/
def breadSaleAllowed (k : BreadKind) (hours : Nat) (keptApart sign toldOrally : Bool) : Bool :=
  k == .special || decide (hours ≤ 24) || (keptApart && sign && toldOrally)

theorem sign_alone_is_not_enough : breadSaleAllowed .common 25 true true false = false ∧ breadSaleAllowed .common 24 false false false = true := by decide

/-- The information on bread sold unpacked, or packed by the shop, includes the weight of the piece; breadcrumbs may not be made from what is left over in restaurants.
    [RD:2019:308 art. 15] «de los alimentos que se presenten sin envasar para la venta al consumidor final y a las colectividades, de los envasados en los lugares de venta a petición del comprador, y de los envasados por los titulares del comercio al por menor, se completará con la indicación del peso de la pieza»
    [RD:2019:308 art. 6] «Se prohíbe fabricarlo con restos de pan procedentes de establecimientos de consumo.» -/
def crumbSourceAllowed (leftOverFromPlacesOfConsumption : Bool) : Bool := !leftOverFromPlacesOfConsumption

/-! ## Iberian pork -/

inductive Feeding where
  /-- *De bellota*, *de cebo de campo*, *de cebo*. -/
  | acorn | fieldFed | fed
  deriving DecidableEq, Repr

inductive Race where
  | pure | iberian
  deriving DecidableEq, Repr

/-- Race of the animal by its parents. Pure: animal and both parents wholly Iberian. Iberian: at least half, but only two crossings are described: dam always pure; sire Duroc (half), or a cross of a pure dam and a Duroc (three quarters). All in the herd book. `share` in per cent.
    [RD:2014:4 art. 3] «Cuando se trate de productos procedentes de animales con un 100% de pureza genética de la raza ibérica, cuyos progenitores tengan así mismo un 100% de pureza racial ibérica y estén inscritos en el correspondiente libro genealógico.» «con al menos el 50% de su porcentaje genético correspondiente a la raza porcina ibérica, con progenitores de las siguientes características» «Para obtener animales del 75% ibérico se emplearán hembras de raza 100% ibérica inscritas en libro genealógico y machos procedentes del cruce de madre de raza 100% ibérica y padre de raza 100% duroc» «Para obtener animales del 50% ibérico se emplearán hembras de raza 100% ibérica y machos de raza 100% duroc»
    The Alentejo breed of Portugal in its herd book counts as Iberian. [RD:2014:4 art. da-4] «serán equivalentes a los animales de raza Ibérica inscritos también en su Libro Genealógico» -/
inductive Sire where
  | pureIberian | crossOfPureDamAndDuroc | pureDuroc | other
  deriving DecidableEq, Repr

def raceOf (damPure : Bool) (sire : Sire) (allInHerdBook : Bool) : Option (Race × Nat) :=
  if !damPure || !allInHerdBook then none
  else match sire with
    | .pureIberian => some (.pure, 100)
    | .crossOfPureDamAndDuroc => some (.iberian, 75)
    | .pureDuroc => some (.iberian, 50)
    | .other => none

/-- FINDING: the decree speaks of at least half, but the parents it demands can give only three shares: 100, 75 or 50. A pig that is Iberian to seven eighths, or half with a crossed dam, has the share and yet no right to the name. [RD:2014:4 art. 3] «con al menos el 50% de su porcentaje genético correspondiente a la raza porcina ibérica, con progenitores de las siguientes características» -/
theorem only_three_shares (dam : Bool) (s : Sire) (b : Bool) (r : Race) (n : Nat) (h : raceOf dam s b = some (r, n)) : n = 100 ∨ n = 75 ∨ n = 50 := by
  cases dam <;> cases s <;> cases b <;> simp_all [raceOf] <;> omega

/-- The seal of ham and shoulder. [RD:2014:4 art. 9] «Negro: De bellota 100% ibérico.» «Rojo: De bellota ibérico.» «Verde: De cebo de campo ibérico.» «Blanco: De cebo ibérico.» -/
inductive Seal where
  | black | red | green | white
  deriving DecidableEq, Repr

/-- For pure animals that were not fed on acorns the list has no line of its own: `none`. -/
def sealOf : Feeding → Race → Option Seal
  | .acorn, .pure => some .black
  | .acorn, .iberian => some .red
  | .fieldFed, .iberian => some .green
  | .fed, .iberian => some .white
  | _, .pure => none

/-- FINDING: the names allow the pure race with every feeding (the three parts of the name are independent, and article 4 excuses only the pure race from showing the share), and articles 7 and 8 set a lower weight for pure animals fed otherwise than on acorns; but there is no colour of seal for them. The text does not say whether green and white, whose lines name the race without the 100 per cent, serve them too. [RD:2014:4 art. 9] «Verde: De cebo de campo ibérico.» «Blanco: De cebo ibérico.» [RD:2014:4 art. 7] «excepto para los animales 100% ibéricos que será de 108 kg» [RD:2014:4 art. 8] «excepto para los animales 100% ibéricos que será de 108 kg» -/
theorem no_seal_for_pure_fed_pigs : sealOf .fieldFed .pure = none ∧ sealOf .fed .pure = none := ⟨rfl, rfl⟩

/-- Optional words and for whom they are reserved. *Pata negra*: pure and acorn; *dehesa*, *montanera* and every picture or word that calls up acorns or their pastures: acorn. Forbidden to all: *recebo*, *ibérico puro*.
    [RD:2014:4 art. 4] «“Pata negra”, que queda reservada exclusivamente a la designación “de bellota 100% ibérico”» «“Dehesa” o “montanera”, que quedan reservadas exclusivamente a la designación “de bellota”» «quedan reservados exclusivamente a la designación «de bellota» los nombres, logotipos, imágenes, símbolos, o menciones facultativas que evoquen o hagan alusión a algún aspecto relacionado o referido con la bellota o la dehesa. Se prohíbe así mismo el empleo de los términos «recebo» e «ibérico puro».» -/
inductive HamWord where
  | pataNegra | dehesaOrMontanera | pictureOfAcornOrPasture | recebo | ibericoPuro
  deriving DecidableEq, Repr

def HamWord.allowed (w : HamWord) (f : Feeding) (r : Race) : Bool :=
  match w with
  | .pataNegra => f == .acorn && r == .pure
  | .dehesaOrMontanera | .pictureOfAcornOrPasture => f == .acorn
  | .recebo | .ibericoPuro => false

/-- Whoever may write *pata negra* may write every permitted word. -/
theorem pata_negra_is_the_strictest (w : HamWord) (f : Feeding) (r : Race) (h : HamWord.pataNegra.allowed f r = true) (hw : w ≠ .recebo ∧ w ≠ .ibericoPuro) : w.allowed f r = true := by
  cases w <;> simp_all [HamWord.allowed]

/-- The full name has three parts in this order: product, feeding, race. For fresh meat the feeding may be left out, and may be named only if the lot of feeding can be traced (`traced`; for the made products traceability is asked elsewhere). An incomplete name, another word added, or one of its parts alone (save the product) is forbidden, also on invoices, delivery notes and in advertising, and also for goods outside the decree.
    [RD:2014:4 art. 3] «se compone obligatoriamente de tres designaciones, que deben concordar en género y figurar por el orden que se indica a continuación» «la designación indicada del tipo de alimentación y manejo es opcional, y se podrá utilizar sólo en el caso de que la trazabilidad de la pieza o de su preparación y presentación comercial permita identificar el lote de alimentación correspondiente.»
    [RD:2014:4 art. 4] «Sin perjuicio de lo establecido en la legislación sobre información alimentaria al consumidor, en el etiquetado, facturas, albaranes, publicidad, folletos y cartelería en el punto de venta, así como en las acciones promocionales o publicitarias, deberá figurar completa la denominación de venta» «Queda prohibida la utilización incompleta de la denominación de venta, la adición a la misma de términos diferentes a los designados en el Artículo 3 o el uso aislado de alguno de los términos que la componen, excepto el tipo de producto, tanto para los productos de esta norma como los que se encuentren fuera de ella. Se excluyen de esta prohibición los productos de ibérico regulados en la norma de calidad de productos cárnicos.» -/
def hamNameComplete (fresh traced product feeding race otherWord : Bool) : Bool :=
  product && race && !otherWord && (if fresh then !feeding || traced else feeding)

/-- Whether an Iberian word may stand on a product: the whole name, or a product under the standard for meat products, which is outside the prohibition. -/
def iberianWordingAllowed (nameComplete underMeatProductStandard : Bool) : Bool := nameComplete || underMeatProductStandard

/-- "Jamón ibérico" alone, on a label or an invoice, is an incomplete name; fresh meat needs no feeding, and may not claim one that cannot be traced. -/
theorem iberian_ham_alone_is_incomplete : hamNameComplete false true true false true false = false ∧ hamNameComplete true false true false true false = true ∧
    hamNameComplete true false true true true false = false := by decide

/-- The label also shows the Iberian share unless the animal was pure, and who certified it; not for fresh meat.
    [RD:2014:4 art. 4] «Además de la denominación de venta, los productos regulados por esta norma, salvo la carne fresca, deberán indicar en el etiquetado las siguientes menciones obligatorias» «Para los productos procedentes de animales cuya designación por tipo racial no sea «100% ibérico», el porcentaje de raza ibérica del animal del que procede el producto» «La expresión «certificado por» seguida del nombre del organismo independiente de control o su acrónimo.» -/
def shareMustBeShown (fresh : Bool) (r : Race) : Bool := !fresh && r != .pure

/-- Conditions of the animal. [RD:2014:4 art. 3] «Para productos procedentes de animales sacrificados inmediatamente después del aprovechamiento exclusivo de bellota, hierba y otros recursos naturales de la dehesa, sin aporte de pienso suplementario» Weights in kilograms, areas in square metres. `days`: in the pasture (acorn) or on the field farm.
    [RD:2014:4 art. 6] «La entrada de los animales a la montanera deberá realizarse entre el 1 de octubre y el 15 de diciembre, estableciéndose como período para su sacrificio entre el 15 de diciembre y el 31 de marzo.» «El peso medio del lote a la entrada en montanera estará situado entre 92 y 115 kg.» «La reposición mínima en montanera será de 46 kg, durante más de 60 días.» «La edad mínima al sacrificio será de 14 meses.» «El peso mínimo individual de la canal será de 115 kg, excepto para los animales 100% ibéricos que será de 108 kg.»
    [RD:2014:4 art. 7] «deben disponer de una superficie mínima de suelo libre total por animal de 100 m2., en su fase de cebo» «La estancia mínima en dichas explotaciones, previa a su sacrificio, será de 60 días.» «La edad mínima al sacrificio será de 12 meses.»
    [RD:2014:4 art. 8] «deben disponer de una superficie mínima de suelo libre total por animal de 2 m2., en su fase de cebo» «La edad mínima al sacrificio será de 10 meses.» -/
structure Pig where
  race : Race
  ageMonths : Nat
  carcass : Nat
  days : Nat
  areaPerAnimal : Nat
  /-- Only for acorns: mean weight of the lot at entry, gain in the pasture, days of entry and slaughter in the season, land in the official map of oak pastures. -/
  lotWeightAtEntry : Nat
  gain : Nat
  seasonKept : Bool
  mappedPasture : Bool
  /-- Only acorns, grass and other natural food of the pasture, no feed besides, and slaughter at once afterwards. -/
  onlyAcornAndGrass : Bool
  deriving DecidableEq, Repr

def Pig.carcassOk (p : Pig) : Bool := decide ((if p.race = .pure then 108 else 115) ≤ p.carcass)

/-- The space of a field-fed pig is that of the intensive farms in the open air; extensive farms have rules of their own (`areaPerAnimal` is then the area they need, at least 100, as an input). -/
def Pig.meets (p : Pig) : Feeding → Bool
  | .acorn => p.carcassOk && decide (14 ≤ p.ageMonths) && decide (60 < p.days) && decide (46 ≤ p.gain) && decide (92 ≤ p.lotWeightAtEntry) && decide (p.lotWeightAtEntry ≤ 115)
      && p.seasonKept && p.mappedPasture && p.onlyAcornAndGrass
  | .fieldFed => p.carcassOk && decide (12 ≤ p.ageMonths) && decide (60 ≤ p.days) && decide (100 ≤ p.areaPerAnimal)
  | .fed => p.carcassOk && decide (10 ≤ p.ageMonths) && decide (2 ≤ p.areaPerAnimal)

/-- The season: in between 1 October and 15 December, out between 15 December and 31 March after more than sixty days. `year`: that of the entry. -/
def acornSeasonKept (year : Int) (entry slaughter : Date) : Bool :=
  decide (⟨year, 10, 1⟩ ≤ entry) && decide (entry ≤ ⟨year, 12, 15⟩) && decide (⟨year, 12, 15⟩ ≤ slaughter) && decide (slaughter ≤ ⟨year + 1, 3, 31⟩)
    && decide (60 < entry.daysBetween slaughter)

/-- The last lot of a season cannot be slaughtered before 14 February; the first not before 15 December, though the sixty days end at the start of the month. -/
theorem acorn_season_edges :
    acornSeasonKept 2026 ⟨2026, 12, 15⟩ ⟨2027, 2, 13⟩ = false ∧ acornSeasonKept 2026 ⟨2026, 12, 15⟩ ⟨2027, 2, 14⟩ = true ∧
    acornSeasonKept 2026 ⟨2026, 10, 1⟩ ⟨2026, 12, 14⟩ = false ∧ acornSeasonKept 2026 ⟨2026, 12, 16⟩ ⟨2027, 3, 20⟩ = false := by decide

/-- A carcass of 110 kilograms is enough for a pure pig only; under 108 all names are lost.
    [RD:2014:4 art. 9] «descalificando aquellas que no cumplan con el peso mínimo» «La descalificación de la canal, la carencia de identificación, su ilegibilidad o la imposibilidad de correlacionar las piezas, las porciones, los loncheados o fileteados con el lote o lotes de alimentación o producto, supondrá la pérdida del derecho a utilizar en el etiquetado las denominaciones de venta incluidas en el artículo 3.» -/
theorem light_carcass_loses_name (p : Pig) (f : Feeding) (h : p.carcass < 108) : p.meets f = false := by
  have : p.carcassOk = false := by simp only [Pig.carcassOk]; split <;> simp <;> omega
  cases f <;> simp [Pig.meets, this]

inductive Cut where
  | ham | shoulder | loin
  deriving DecidableEq, Repr

/-- Shortest making in days from the salting, by the weight of the finished piece in grams. [RD:2014:4 art. 12] «contados a partir del día de entrada en salazón» «Peso piezas elaboradas (Kg) | Tiempo mínimo de elaboración // < 7 | 600 días // ≥ 7 | 730 días» «Independientemente del peso el tiempo mínimo de elaboración será de 365 días.» «El tiempo mínimo del proceso de elaboración para el lomo será de 70 días.» -/
def makingDays : Cut → Nat → Nat
  | .ham, g => if g < 7000 then 600 else 730
  | .shoulder, _ => 365
  | .loin, _ => 70

/-- Lowest weight in grams when the piece leaves the last factory. [RD:2014:4 art. 12] «Jamón 100% ibérico: ≥ 5,75 kg.» «Jamón ibérico: ≥ 7 kg.» «Paleta 100% ibérica: ≥ 3,7 kg.» «Paleta ibérica: ≥ 4 kg.» -/
def lowestWeight : Cut → Race → Nat
  | .ham, .pure => 5750
  | .ham, .iberian => 7000
  | .shoulder, .pure => 3700
  | .shoulder, .iberian => 4000
  | .loin, _ => 0

def pieceOk (c : Cut) (r : Race) (grams days : Nat) : Bool := decide (lowestWeight c r ≤ grams) && decide (makingDays c grams ≤ days)

/-- The shorter time of 600 days is open to pure Iberian hams only: any other ham light enough for it is too light for the name. -/
theorem short_curing_only_for_pure (grams days : Nat) (h : pieceOk .ham .iberian grams days = true) : 730 ≤ days := by
  have h' := h
  simp only [pieceOk, Bool.and_eq_true] at h'
  have h1 : 7000 ≤ grams := of_decide_eq_true h'.1
  have h2 : (if grams < 7000 then 600 else 730) ≤ days := of_decide_eq_true h'.2
  split at h2 <;> omega

/-! ## Beer -/

/-- Alcohol and dry extract of the original wort in hundredths of one per cent; colour in units; share of barley malt in all the malt. -/
structure Beer where
  alcohol : Nat
  extract : Nat
  colour : Nat
  barleyMalt : Nat
  deriving DecidableEq, Repr

inductive BeerName where
  | ofCereal | extra | special | dark | lowAlcohol | alcoholFree
  deriving DecidableEq, Repr

/-- The kinds of beer by their true figures; for the margin of the analysis see `extractAccepted`.
    [RD:2016:678 art. 3] «Cuando en el mosto cervecero la presencia de malta de cebada sea inferior al 50 % respecto al total de la malta llevará la denominación de «Cerveza de» seguida del nombre del cereal con mayor contenido en peso.» «Cerveza con un extracto seco primitivo superior o igual al 15 por 100 en masa.» «Cerveza con un extracto seco primitivo superior o igual al 13 por 100 en masa e inferior al 15 por 100 en masa.» «Cerveza que supere las 50 unidades de color» «Cerveza cuya graduación alcohólica esté comprendida entre el 1 y el 3 por 100 en volumen.» «Cerveza cuya graduación alcohólica sea menor al 1 por 100 en volumen.» -/
def BeerName.fits (b : Beer) : BeerName → Bool
  | .ofCereal => decide (b.barleyMalt < 5000)
  | .extra => decide (1500 ≤ b.extract)
  | .special => decide (1300 ≤ b.extract) && decide (b.extract < 1500)
  | .dark => decide (50 < b.colour)
  | .lowAlcohol => decide (100 ≤ b.alcohol) && decide (b.alcohol ≤ 300)
  | .alcoholFree => decide (b.alcohol < 100)

/-- The legal name joins all that fit; with none it is plain *cerveza*. The names are compulsory, not a choice.
    [RD:2016:678 art. 7] «deberán emplear la denominación legal que les corresponda» «En caso contrario, deberán emplear la denominación legal «cerveza».» «deberán emplear una denominación legal en la que se combinen las correspondientes denominaciones» -/
def beerNames (b : Beer) : List BeerName := [BeerName.ofCereal, .extra, .special, .dark, .lowAlcohol, .alcoholFree].filter (·.fits b)

theorem beer_examples :
    beerNames ⟨500, 1200, 10, 10000⟩ = [] ∧ beerNames ⟨700, 1600, 80, 10000⟩ = [.extra, .dark] ∧ beerNames ⟨90, 500, 8, 4000⟩ = [.ofCereal, .alcoholFree] := by decide

/-- "Alcohol-free" still allows up to one per cent; it and "low in alcohol" never go together, nor do *extra* and *especial*. -/
theorem names_exclude_each_other (b : Beer) :
    (BeerName.alcoholFree.fits b && BeerName.lowAlcohol.fits b) = false ∧ (BeerName.extra.fits b && BeerName.special.fits b) = false := by
  constructor
  · by_cases h : b.alcohol < 100
    · have : ¬ 100 ≤ b.alcohol := by omega
      simp [BeerName.fits, this]
    · simp [BeerName.fits, h]
  · by_cases h : b.extract < 1500
    · have : ¬ 1500 ≤ b.extract := by omega
      simp [BeerName.fits, this]
    · simp [BeerName.fits, h]

/-- The original extract found by analysis may fall short of the lower limit by 0,3 (*extra*) or 0,2 (*especial*). Reading adopted: "units in the percentage" are points of the percentage.
    [RD:2016:678 art. 9] «En la determinación del extracto seco primitivo se admitirá una tolerancia de 0,3 unidades en el porcentaje calculado para la cerveza extra y de 0,2 unidades para las demás.» -/
def extractAccepted (measured : Nat) : BeerName → Bool
  | .extra => decide (1500 ≤ measured + 30)
  | .special => decide (1300 ≤ measured + 20) && decide (measured < 1500 + 20)
  | _ => true

/-- FINDING: between 14,7 and 15,2 per cent an analysis can refute neither *extra* nor *especial*, although the definitions exclude each other. (On the reading of the tolerance above, applied to both limits.) -/
theorem tolerance_overlaps (m : Nat) (h : 1470 ≤ m ∧ m < 1520) : extractAccepted m .extra = true ∧ extractAccepted m .special = true := by
  simp only [extractAccepted, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- What every beer must show besides its definition. `ph` in hundredths; bitterness in milligrams a litre (*IBU*); malt drinks need no bitterness.
    [RD:2016:678 art. 6] «Un pH inferior o igual a 5,5.» «Un amargor superior a 5 mg/l (1 mg/l de α isoácidos en cervezas equivale a una unidad de amargor IBU), excepto en el caso de las bebidas de malta.» -/
def finishedOk (maltDrink : Bool) (ph bitterness : Nat) : Bool := decide (ph ≤ 550) && (maltDrink || decide (5 < bitterness))

/-- Share of malt in all the raw material, by mass: at least half; the rest other starch or sugar. [RD:2016:678 art. 2] «Podrán utilizarse otros productos amiláceos o también azúcares siempre y cuando la malta represente, al menos, el 50 % en masa del total de la materia prima empleada.» -/
def maltShareOk (malt : Nat) : Bool := decide (5000 ≤ malt)

/-- *De fabricación artesana*: all of these together. Whether the human factor prevails and the series are large is judged from the facts, an input.
    [RD:2016:678 art. 3] «mediante un proceso que se desarrolle de forma completa en la misma instalación y en el que la intervención personal constituye el factor predominante, bajo la dirección de un maestro cervecero o artesano con experiencia demostrable y primando en su fabricación el factor humano sobre el mecánico, obteniéndose un resultado final individualizado, que no se produzca en grandes series, siempre y cuando se cumpla la legislación que le sea aplicable en materia de artesanía»
    [RD:2016:678 art. 7] «Las cervezas que se elaboren conforme al método de fabricación artesana podrán incluir la expresión «de fabricación artesana», como información alimentaria voluntaria.» -/
def craftBeerClaim (allInOnePlant masterDirects humanFactorPrevails smallSeries craftLawKept : Bool) : Bool :=
  allInOnePlant && masterDirects && humanFactorPrevails && smallSeries && craftLawKept

theorem beer_brewed_elsewhere_is_not_craft (m h s l : Bool) : craftBeerClaim false m h s l = false := rfl

/-- An alcohol-free beer just under 1 per cent need not show its alcohol (that duty begins above 1,2 per cent, see `FoodStandards.alcoholStated`): the name alone does not tell a buyer that there is any. -/
theorem alcohol_free_is_not_zero : BeerName.alcoholFree.fits ⟨99, 1200, 8, 10000⟩ = true ∧ BeerName.alcoholFree.fits ⟨100, 1200, 8, 10000⟩ = false := by decide

/-- Beer mixed with lemonade: more than half beer, or more than half a per cent of alcohol. [RD:2016:678 art. 3] «en la que el porcentaje de cerveza sea superior al 50 por 100 o su graduación alcohólica sea superior a 0,5 por 100 en volumen» -/
def isShandy (beerShare alcohol : Nat) : Bool := decide (5000 < beerShare) || decide (50 < alcohol)

/-- Forbidden to brewer and bar. A bar may not decant or treat the beer outside the brewery without leave of the brewer.
    [RD:2016:678 art. 4] «Cualquier manipulación o trasvase fuera de las instalaciones productivas, salvo que se realice con autorización de la empresa cervecera elaboradora.» «La adición de alcohol, excepto el procedente del propio proceso de fermentación y elaboración de la cerveza.» «La sustitución del lúpulo o sus derivados por otros principios amargos.» «La neutralización después del proceso de fermentación.» «La transformación del almidón en azúcares, mediante hidrólisis exclusivamente ácida.» -/
inductive BeerPractice where
  | decantingOutsideBrewery (leaveOfBrewer : Bool)
  | addedAlcohol (fromOwnProcess : Bool)
  | otherBitterInsteadOfHops
  | neutralisingAfterFermentation
  | acidOnlyHydrolysis
  deriving DecidableEq, Repr

def BeerPractice.allowed : BeerPractice → Bool
  | .decantingOutsideBrewery leave => leave
  | .addedAlcohol own => own
  | _ => false

/-! ## Vinegar -/

inductive Vinegar where
  | wine | fruit | cider | spirit | cereal | malt | distilledMalt | balsamic | ciderBalsamic | other
  deriving DecidableEq, Repr

/-- Acidity in grams a litre: sixty for wine, fifty for the rest. Reading adopted: *otros vinagres* in article 8 means every kind but wine vinegar, balsamic included; article 3.12 uses the same words for a narrower class. Alcohol left in hundredths of one per cent: at most 1,5 for wine and 0,5 for the rest, unless a protected name says otherwise (`specification`).
    [RD:2012:661 art. 8] «Vinagre de vino: Mínimo 60 g/l.» «Otros vinagres: Mínimo 50 g/l.» «Vinagre de vino: Máximo 1,5 por 100 V/V.» «Otros vinagres: Máximo 0,5 por 100 V/V.» «Como excepción, el alcohol residual máximo de los vinagres con denominación de origen protegida (DOP) o indicación geográfica protegida (IGP) será el que se establezca en el correspondiente pliego de condiciones» -/
def vinegarOk (v : Vinegar) (acidity alcohol : Nat) (specification : Option Nat) : Bool :=
  decide ((if v = .wine then 60 else 50) ≤ acidity) && decide (alcohol ≤ specification.getD (if v = .wine then 150 else 50))

/-- Difference allowed between the acidity printed and the true one, in tenths of a degree; new from 1 March 2026. The minimum of article 8 must be met all the same.
    [RD:2012:661 art. 11] «se admitirá, siempre que el vinagre cumpla con el mínimo establecido en el artículo 8.c), una diferencia, en más o en menos, de 0,2°, y, para los vinagres acogidos a Denominación de Origen Protegida (DOP) o Indicación Geográfica Protegida (IGP), de 0,5°» -/
def labelledAcidityOk (printed true_ : Nat) (protectedName minimumMet : Bool) : Bool :=
  let gap := if protectedName then 5 else 2
  minimumMet && decide (printed ≤ true_ + gap) && decide (true_ ≤ printed + gap)

/-- Sweet, half-sweet, and *añejo* after twelve months in oak of at most a thousand litres. Sugar in grams a litre.
    [RD:2012:661 art. 11] «Vinagre con un contenido de materias reductoras mínimo de 150 g/l.» «Vinagre con un contenido de materias reductoras mínimo de 60 g/l e inferior a 150 g/l.» «Vinagre sometido a un periodo de envejecimiento mínimo de doce meses en recipientes de madera de roble, cuya capacidad no exceda de 1.000 litros.» «Como excepción, la denominación de venta de los vinagres con DOP o IGP será la que establezca el correspondiente pliego de condiciones» -/
inductive VinegarWord where
  | sweet (sugar : Nat) | halfSweet (sugar : Nat) | aged (months litres : Nat) (oak : Bool)
  deriving DecidableEq, Repr

def VinegarWord.allowed : VinegarWord → Bool
  | .sweet s => decide (150 ≤ s)
  | .halfSweet s => decide (60 ≤ s) && decide (s < 150)
  | .aged m l oak => decide (12 ≤ m) && decide (l ≤ 1000) && oak

/-- Balsamic vinegar must be sweet: at least 150 grams of sugar a litre, all from the must (or, of cider, from concentrated apple juice). [RD:2012:661 art. 3] «dando lugar a un vinagre dulce, con un contenido mínimo de azúcar total de 150 g/l, procedente exclusivamente de los mostos indicados» -/
def balsamicOk (sugar : Nat) (sugarOnlyFromMust : Bool) : Bool := decide (150 ≤ sugar) && sugarOnlyFromMust

/-- Every balsamic vinegar may be called sweet. (The text counts total sugar for the one and reducing matter for the other; here they are taken as equal.) -/
theorem balsamic_is_sweet (s : Nat) (h : balsamicOk s true = true) : (VinegarWord.sweet s).allowed = true := by simpa [balsamicOk, VinegarWord.allowed] using h

/-- Never: mixing vinegars of different kinds, adding acetic acid, adding alcohol except in spirit vinegar. Since 1 March 2026 must stopped with alcohol may go into a vinegar with a protected name whose specification says so.
    [RD:2012:661 art. 5] «La mezcla de vinagres de distinta naturaleza.» «La adición de alcohol a las materias primas y durante el proceso de elaboración de los vinagres, excepto en el vinagre de alcohol.» «La adición de ácido acético.»
    [RD:2012:661 art. 7] «Mosto de uva fresca “apagado” con alcohol para el vinagre con denominación de origen protegida (DOP) o indicación geográfica protegida (IGP), en los términos establecidos en el correspondiente pliego de condiciones.»
    [RD:2012:661 art. 4] «La adición de agua al líquido alcohólico para rebajar su grado y facilitar la acetificación, así como a los vinagres elaborados, siempre que no se haga en la fase de comercio minorista.» -/
inductive VinegarPractice where
  | mixingKinds | aceticAcid | alcohol
  | mustStoppedWithAlcohol (protectedName specificationAllows : Bool)
  | water (inRetail : Bool)
  deriving DecidableEq, Repr

def VinegarPractice.allowed (v : Vinegar) : VinegarPractice → Bool
  | .mixingKinds | .aceticAcid => false
  | .alcohol => v == .spirit
  | .mustStoppedWithAlcohol p sp => p && sp
  | .water retail => !retail

/-- Vinegar for the final consumer is sold packed; loose only to industry, wholesalers and the like. [RD:2012:661 art. 10] «El vinagre destinado al consumidor final deberá presentarse envasado, pudiendo encontrarse a granel cuando se destine a las industrias, los mayoristas y otras entidades similares.» -/
def vinegarSaleAllowed (toFinalConsumer packed : Bool) : Bool := !toFinalConsumer || packed

theorem no_vinegar_from_the_barrel (v : Vinegar) : vinegarSaleAllowed true false = false ∧ (VinegarPractice.water true).allowed v = false := ⟨rfl, rfl⟩

/-! ## Goods made by the rules of other countries -/

inductive Standard where
  | bread | iberian | beer | vinegar
  deriving DecidableEq, Repr

inductive Country where
  /-- States of the European Free Trade Association: parties to the agreement on the European Economic Area, or not. -/
  | memberState | freeTradeEconomicArea | freeTradeOther | turkey | otherCustomsAssociate | elsewhere
  deriving DecidableEq, Repr

/-- Whether goods lawfully made or sold there escape the Spanish standard. Turkey is named only for bread; the other decrees speak of States with a customs association with the Union, and which they are is not said (`none` for Turkey under them). A State of the Free Trade Association outside the Economic Area is named by the decree on Iberian pork only. From the Association the goods must also originate there (and for bread be lawfully sold there); from the Union it is enough that they are lawfully made or sold there (bread: sold).
    [RD:2019:308 art. da-1] «Las mercancías comercializadas legalmente en otro Estado miembro de la Unión Europea o en Turquía, u originarias de un Estado de la Asociación Europea de Libre Comercio signatario del Acuerdo sobre el Espacio Económico Europeo y comercializadas legalmente en él, se consideran conformes con el presente real decreto.»
    [RD:2014:4 art. da-3] «no se aplicarán a los productos legalmente fabricados o comercializados de acuerdo con otras especificaciones en otros Estados Miembros de la Unión Europea, ni a los productos originarios de los países de la Asociación Europea de Libre Comercio (AELC), ni partes contratantes en el Acuerdo del Espacio Económico Europeo (EEE), ni a los Estados que tengan un acuerdo de asociación aduanera con la Unión Europea.»
    [RD:2016:678 art. da-1] «no serán de aplicación a los productos legalmente fabricados o comercializados en los otros Estados miembros de la Unión Europea, ni a los productores originarios de los países de la Asociación Europea de Libre Comercio (AELC), partes contratantes en el Acuerdo del Espacio Económico Europeo (EEE), ni a los Estados que tengan un acuerdo de Asociación Aduanera con la Unión Europea»
    [RD:2012:661 art. da-unica] «no se aplicarán a los productos legalmente fabricados o comercializados, en los otros Estados miembros de la Unión Europea, ni a los productos originarios de los países de la Asociación Europea de Libre Comercio (AELC) Partes Contratantes en el Acuerdo del Espacio Económico Europeo (EEE), ni a los Estados que tengan un acuerdo de Asociación Aduanera con la Unión Europea.» -/
def escapes (s : Standard) (c : Country) : Option Bool :=
  match c with
  | .memberState | .freeTradeEconomicArea => some true
  | .freeTradeOther => some (s == .iberian)
  | .elsewhere => some false
  | .turkey => if s = .bread then some true else none
  | .otherCustomsAssociate => some (s != .bread)

end SpanishLaw.Business.FoodNames
