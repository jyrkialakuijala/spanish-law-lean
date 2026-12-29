import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Information on food for buyers, protected names of origin, fines

Real Decreto 126/2015 (loose food, food packed at the request of the buyer or by the retailer), Real Decreto 1334/1999 (prepacked food), Ley 28/2015 (food quality before the sale to the consumer) and Ley 6/2015 (protected designations of more than one community).
Regulation (EU) 1169/2011 comes first and is not among the texts: where a decree refers to it, only the words of the decree are formalized. The names of bread, Iberian ham, beer and vinegar are in `Business/FoodNames.lean`; contracts between firms of the food chain in `Business/FoodChain.lean`; food waste in `Public/FoodWaste.lean`.

COVERS RD:2015:126 1-12
COVERS RD:1999:1334 1-14, 17-19, da-unica
COVERS RD:2003:1049 da-2, dt-unica
COVERS L:2015:28 2, 9, 12, 16-17, 20, 23-24, da-2, da-5
COVERS L:2015:6 1, 12-13, 30-34, 36-37, da-5
LEFT OUT RD:2015:126 1, 3: object; definitions by reference to the regulations of the Union
LEFT OUT RD:2015:126 2: order of precedence against rules of the Union, said in the header
LEFT OUT RD:2015:126 5: size of letters, contents by reference to the regulation
LEFT OUT RD:2015:126 7, 8, 11: legibility, voluntary information, information passed on between operators
LEFT OUT RD:1999:1334 3: definitions; what is no ingredient
LEFT OUT RD:1999:1334 5: annex IV, whose text is not among the sources; cheese sold by the cut
LEFT OUT RD:1999:1334 7: how ingredients are grouped, ordered and named; only when no list is needed
LEFT OUT RD:1999:1334 8: when the share of an ingredient need not be shown
LEFT OUT RD:1999:1334 9: how the alcohol of wine is stated, by reference to other rules
LEFT OUT RD:1999:1334 10: packs of several units, liquid that is poured off, thresholds of other rules
LEFT OUT RD:1999:1334 11: the list of foods without a date in detail
LEFT OUT RD:1999:1334 12: lots, by reference to another decree
LEFT OUT RD:1999:1334 17: information in commercial documents before the last sale
LEFT OUT RD:2003:1049 dt-unica: only for honey labelled before August 2004. The standard itself (kinds of honey, names, limits, land of origin) is in an annex that is not among the texts: whether a jar may be called honey is answered nowhere here
LEFT OUT L:2015:28 9: seizure of perishable goods, powers of the inspectors
LEFT OUT L:2015:28 16: several infringements at once; crimes
LEFT OUT L:2015:28 24: new proceedings after a lapse
LEFT OUT L:2015:6 30, 31, 32: most of the lists of infringements; bodies of control and management
LEFT OUT L:2015:6 33: liability of managers and technicians
LEFT OUT L:2015:6 36: criteria
LEFT OUT L:2015:6 37: analyses that interrupt the terms
-/

namespace SpanishLaw.Business.FoodStandards

open SpanishLaw.Core

/-! ## Loose food and food packed in the shop -/

/-- How the food is offered. [RD:2015:126 art. 2] «Que se presenten sin envasar para la venta al consumidor final y a las colectividades» «Envasados en los lugares de venta a petición del comprador» «Envasados por los titulares del comercio al por menor para su venta inmediata en el establecimiento o establecimientos de su propiedad» «ofrecidos para la venta mediante comunicación a distancia» -/
inductive Offer where
  | loose | packedOnRequest | packedByRetailer
  /-- Served unpacked by a restaurant, canteen, hospital or the like. -/
  | servedByCaterer
  /-- Packed before it came to the shop: the other decree. -/
  | prepacked
  deriving DecidableEq, Repr

inductive Item where
  | name | allergens | shareOfIngredient | alcohol | ingredients | netQuantity | date | storage | instructions | firm | lot | origin
  deriving DecidableEq, Repr

structure Food where
  /-- The name of the food itself speaks clearly of the substance that causes allergies. -/
  nameTellsAllergen : Bool
  containsAllergen : Bool
  /-- Alcohol in hundredths of one per cent by volume. -/
  alcohol : Nat
  /-- Not needed for every food; whether this one needs it is an input. -/
  shareOfIngredientDue : Bool
  deriving DecidableEq, Repr

/-- Alcohol above 1,2 per cent is stated. -/
def alcoholStated (hundredths : Nat) : Bool := decide (120 < hundredths)

/-- What must be told about loose food. Restaurants and canteens owe the allergens only. For food packed by the retailer the list is that of the regulation of the Union, which is not here: `none`. Other rules on single foods add to it; for soft drinks one item of their own decree is owed by restaurants too.
    [RD:2015:126 art. 4] «deberá incluir, al menos, las indicaciones siguientes» «La denominación del alimento» «con una referencia clara a la sustancia o producto de que se trate según figura en el anexo II del citado Reglamento» «Esta indicación no será necesaria en aquellos casos en que la denominación del alimento haga referencia claramente a la sustancia o producto de que se trate.» «La cantidad de un ingrediente o de una categoría de ingredientes» «El grado alcohólico en las bebidas con una graduación superior en volumen al 1,2 por 100.» «Los requisitos previstos en los apartados anteriores, a excepción de lo que se refiere el artículo 9, apartado 1, letra c), del Reglamento (UE) n.º 1169/2011» «no serán aplicables en la comercialización de los alimentos entregados por las colectividades que se presenten sin envasar»
    [RD:2015:126 art. 5] «excepto lo indicado en el artículo 9, apartado 1, letra l)» -/
def looseItemDue (o : Offer) (f : Food) (i : Item) : Option Bool :=
  let allergen := f.containsAllergen && !f.nameTellsAllergen
  match o with
  | .loose | .packedOnRequest => some (match i with
      | .name => true
      | .allergens => allergen
      | .shareOfIngredient => f.shareOfIngredientDue
      | .alcohol => alcoholStated f.alcohol
      | _ => false)
  | .servedByCaterer => some (i == .allergens && allergen)
  | .packedByRetailer | .prepacked => none

/-- A restaurant never owes more information than a shop with loose food. -/
theorem caterer_owes_no_more (f : Food) (i : Item) (h : looseItemDue .servedByCaterer f i = some true) : looseItemDue .loose f i = some true := by
  cases i <;> simp_all [looseItemDue]

/-- How the shop or restaurant informs about allergens. -/
structure AllergenInformation where
  /-- On a label on the food or a card beside it, readable before the purchase ends. -/
  onLabelOrCard : Bool
  /-- Given by word of mouth by the staff, or by another means, easily, when asked, before the purchase ends. -/
  oralBeforePurchase : Bool
  costsExtra : Bool
  /-- Kept in writing or electronically where the food is sold, open to staff, inspectors and customers who ask. -/
  recordOnSite : Bool
  /-- A clear sign in every section that tells where the information is, or that the staff can be asked. -/
  signInEachSection : Bool
  /-- The place serves meals specially adapted to persons with allergies. -/
  adaptedMeals : Bool
  deriving DecidableEq, Repr

/-- Oral information is enough only with a written record and a sign; without a sign only where the meals are specially adapted.
    [RD:2015:126 art. 6] «No obstante lo dispuesto en los apartados 2 y 3, para facilitar la información a la que se refiere el artículo 4.1.b) se permite el empleo de otros medios apropiados siempre que estén accesibles para el consumidor antes de que finalice el acto de compra y no supongan un coste adicional para el consumidor» «La información se registre de forma escrita o electrónica en el establecimiento donde los alimentos se ofrecen para su venta y sea fácilmente accesible tanto para el personal del establecimiento como para las autoridades de control y los consumidores que la soliciten.» «se indicará que los consumidores pueden dirigirse al personal del establecimiento para obtener la información» «deberán estar disponibles en cada una de tales secciones» «no será necesaria cuando la información a que se refiere el artículo 4.1.b) se facilite mediante etiquetas adheridas al alimento o mediante carteles situados junto a los mismos» «no será necesaria en los lugares en que se suministren comidas específicamente adaptadas a las necesidades de los consumidores afectados de alergias o intolerancias alimentarias. No obstante, la información sobre las sustancias y productos susceptibles de causar alergias e intolerancias a que se refiere el artículo 4.1.b) estará disponible en tales establecimientos» -/
def AllergenInformation.sufficient (a : AllergenInformation) : Bool :=
  a.onLabelOrCard || (a.oralBeforePurchase && !a.costsExtra && a.recordOnSite && (a.signInEachSection || a.adaptedMeals))

/-- "Ask the waiter" without anything in writing in the kitchen is not enough, whatever the sign says. -/
theorem oral_only_with_record (a : AllergenInformation) (hl : a.onLabelOrCard = false) (hr : a.recordOnSite = false) : a.sufficient = false := by
  simp [AllergenInformation.sufficient, hl, hr]

/-- Where the information on food packed by the retailer stands: on the pack; on a card at the counter where a seller serves, except the date.
    [RD:2015:126 art. 6] «deberán figurar sobre el envase o en una etiqueta unida al mismo. No obstante, a excepción de la fecha de duración mínima o la fecha de caducidad, el resto de las indicaciones podrán figurar rotuladas en carteles colocados en el lugar donde los alimentos se presenten para su venta, cuando ésta se realice bajo la modalidad de venta con vendedor.» «En régimen de autoservicio, la indicación de la denominación de venta para los productos enumerados en el artículo 5.2, podrá figurar rotulada en carteles» -/
def cardIsEnough (servedBySeller fruitVegetablesOrNuts : Bool) (i : Item) : Bool :=
  if servedBySeller then i != .date else fruitVegetablesOrNuts && i == .name

/-- Transparent bags of fruit, vegetables, tubers or nuts need at least these three.
    [RD:2015:126 art. 5] «el etiquetado de bolsas y otros envases que permitan a simple vista una identificación normal del producto y contengan frutas, hortalizas, tubérculos o frutos secos, como mínimo, deberá indicar» «La denominación del alimento acompañada, según proceda conforme a los requisitos de la normativa específica, de la categoría y la variedad o el tipo comercial y el país de origen.» «La cantidad neta.» «La identificación del operador de la empresa alimentaria» -/
def transparentBagItems : List Item := [.name, .netQuantity, .firm]

/-- Sale at a distance: what the buyer must have before he buys, and what can wait. At delivery everything must be there. `exceptedByRegulation`: article 14.1 of the regulation, to which the decree refers for the time before the purchase, lets this item wait; it is not among the texts, so this is an input.
    [RD:2015:126 art. 9] «estarán disponibles conforme a lo dispuesto en el artículo 14, apartado 1, del Reglamento (UE) n.º 1169/2011» «No obstante lo anterior, la indicación relativa al país de origen o lugar de procedencia a la que se refiere el artículo 9, apartado 1, letra i), del mencionado Reglamento, así como las indicaciones que siendo obligatorias no se enumeran en dicho artículo 9, apartado 1, podrán no estar disponibles antes de que se realice la compra.» «Todas las menciones obligatorias según lo establecido en los artículos 4 y 5, deberán estar disponibles en el momento de la entrega.» -/
def distanceItemDue (atDelivery listedInRegulation exceptedByRegulation : Bool) (i : Item) : Bool :=
  atDelivery || (listedInRegulation && !exceptedByRegulation && i != .origin)

theorem allergens_before_the_order : distanceItemDue false true false .allergens = true ∧ distanceItemDue false true false .origin = false ∧ distanceItemDue true true true .origin = true := by decide

/-- Traditional products of a community with a language of its own may be labelled in that language alone. For loose food the allergens must be in Spanish all the same. For prepacked food the rule on Spanish binds the communities only for the ingredients, the storage and the use; for the rest regional rules may differ.
    [RD:2015:126 art. 10] «se expresarán, al menos, en castellano, lengua española oficial del Estado» «no será de aplicación a los productos tradicionales elaborados y distribuidos exclusivamente en el ámbito de una comunidad autónoma con lengua oficial propia, excepto en lo relativo a la indicación de las menciones específicas a las que se refiere el artículo 9, apartado 1, letra c)»
    [RD:1999:1334 art. 18] «se expresarán, al menos, en la lengua española oficial del Estado» «Lo dispuesto en el apartado anterior no será de aplicación a los productos tradicionales elaborados y distribuidos exclusivamente en el ámbito de una Comunidad Autónoma con lengua oficial propia.» [RD:1999:1334 art. da-unica] «No obstante, la exigencia establecida en el primer párrafo del artículo 18 sólo tendrá carácter básico respecto de las indicaciones relativas a la lista de ingredientes, las instrucciones para la conservación y el modo de empleo.» -/
def spanishRequired (o : Offer) (traditionalAndOnlyInCommunity communityHasOwnLanguage : Bool) (i : Item) : Bool :=
  !(traditionalAndOnlyInCommunity && communityHasOwnLanguage) || (o != .prepacked && i == .allergens)

/-- FINDING: the decree of 2015 keeps the allergens of a traditional regional product in Spanish when it is sold loose, but the decree of 1999, still in force for prepacked food, frees the whole label, allergens included. The same cheese carries the warning in Spanish at the counter and may lack it in the pack. (The regulation of the Union, not read here, may say more.) -/
theorem allergen_language_gap :
    spanishRequired .loose true true .allergens = true ∧ spanishRequired .prepacked true true .allergens = false := by decide

/-- The information on loose food is kept as long as it may still be eaten. [RD:2015:126 art. 12] «mantendrá a disposición de los órganos de control o de los consumidores que la soliciten, la información a la que hace referencia el artículo 11, al menos, hasta que pueda suponerse razonablemente que los alimentos han sido consumidos» -/
def recordMayGo (reasonablyConsumed : Finding) : Option Bool := reasonablyConsumed.decide true false

/-! ## Prepacked food -/

/-- Exports outside the Union are not covered; restaurants are treated as buyers too.
    [RD:1999:1334 art. 1] «al etiquetado de los productos alimenticios destinados a ser entregados sin ulterior transformación al consumidor final» «Se aplicará también a los productos alimenticios destinados a ser entregados a los restaurantes, hospitales, cantinas y otras colectividades similares»
    [RD:1999:1334 art. 2] «Quedan excluidos del ámbito de aplicación de la presente Norma, los productos destinados a ser exportados a países no pertenecientes a la Unión Europea.» -/
def labelDecreeApplies (toConsumerOrCaterer exportedOutsideUnion : Bool) : Bool := toConsumerOrCaterer && !exportedOutsideUnion

/-- What a label, a shape, a display or an advertisement may not do. Whether it misleads is for the court; a claim to cure is forbidden as such, except under the rules for mineral waters and special diets.
    [RD:1999:1334 art. 4] «El etiquetado y las modalidades de realizarlo no deberán ser de tal naturaleza que induzcan a error al comprador» «Sobre las características del producto alimenticio y, en particular, sobre su naturaleza, identidad, cualidades, composición, cantidad, duración, origen o procedencia y modo de fabricación o de obtención.» «Sugiriendo que el producto alimenticio posee características particulares, cuando todos los productos similares posean estas mismas características.» «Atribuyendo a un producto alimenticio propiedades preventivas, terapéuticas o curativas de una enfermedad humana, ni mencionando dichas propiedades, sin perjuicio de las disposiciones aplicables a las aguas minerales naturales y a los productos alimenticios destinados a una alimentación especial.» «Estas prohibiciones se aplicarán igualmente a la presentación de los productos alimenticios» «y a la publicidad» -/
inductive Claim where
  | curesDisease (mineralWaterOrSpecialDiet : Bool)
  /-- A quality that all similar products have too. -/
  | selfEvidentQuality
  | effectItLacks
  | about (misleads : Finding)
  deriving DecidableEq, Repr

def Claim.allowed : Claim → Option Bool
  | .curesDisease special => if special then none else some false
  | .selfEvidentQuality | .effectItLacks => some false
  | .about m => m.decide false true

/-- On a pack whose largest side is below ten square centimetres three items are enough.
    [RD:1999:1334 art. 14] «Cuando la cara mayor de los envases tenga una superficie inferior a 10 centímetros cuadrados solamente será obligatorio indicar la denominación del producto, la cantidad neta y el marcado de fechas.»
    [RD:1999:1334 art. 5] «salvo las excepciones previstas en este capítulo, las indicaciones obligatorias siguientes» «La denominación de venta del producto.» «La lista de ingredientes.» «El grado alcohólico en las bebidas con una graduación superior en volumen al 1,2 por 100.» «La cantidad neta, para productos envasados.» «La fecha de duración mínima o la fecha de caducidad.» «Identificación de la empresa: el nombre, la razón social o la denominación del fabricante o el envasador o de un vendedor establecido dentro de la Unión Europea y, en todo caso, su domicilio.» «El lote.» «El lugar de origen o procedencia.» -/
def smallPackItems : List Item := [.name, .netQuantity, .date]

/-- The items of the general list for a pack whose largest side has so many square millimetres. An item can still be needless by its own article; special storage and instructions only where the food needs them (`ingredientListNeedless`, `originDue`, `DateRule`). -/
def onGeneralList (largestSide : Nat) (f : Food) (i : Item) : Bool :=
  if largestSide < 1000 then smallPackItems.contains i
  else match i with
    | .alcohol => alcoholStated f.alcohol
    | .shareOfIngredient => f.shareOfIngredientDue
    | .allergens => f.containsAllergen && !f.nameTellsAllergen
    | _ => true

/-- FINDING: the rule for small packs says that only three items are compulsory, and allergens are not among them: under the words of the decree a pack below ten square centimetres need not name them, while loose food, which has no pack at all, must. (The regulation of the Union, not read here, may say more.)
    [RD:1999:1334 art. 14] «solamente será obligatorio indicar la denominación del producto, la cantidad neta y el marcado de fechas»
    [RD:1999:1334 art. 7] «No obstante lo dispuesto en el tercer párrafo del apartado 3, en los apartados 5, 6, 7 y en los párrafos a), b), c), d) y e) del apartado 8, cualquier ingrediente que se utilice en la producción de un producto alimenticio que siga presente en el producto acabado» «se indicará en la etiqueta mediante una referencia clara al nombre de dicho ingrediente» -/
theorem small_pack_without_allergens (f : Food) (h : f.containsAllergen = true) (hn : f.nameTellsAllergen = false) :
    onGeneralList 999 f .allergens = false ∧ onGeneralList 1000 f .allergens = true ∧ looseItemDue .loose f .allergens = some true := by
  simp [onGeneralList, smallPackItems, looseItemDue, h, hn]

/-- Foods without a list of ingredients. Allergens are named all the same (see above).
    [RD:1999:1334 art. 7] «Los productos alimenticios constituidos por un solo ingrediente, siempre que la denominación de venta sea idéntica al nombre del ingrediente, o siempre que la denominación de venta permita determinar la naturaleza del ingrediente sin riesgo de confusión.» «Las frutas, las hortalizas frescas y las patatas, excepto las mondadas, cortadas o sometidas a cualquier otro tratamiento similar.» «Los quesos, la mantequilla, la leche y la nata fermentadas, siempre que no se les hayan añadido más ingredientes que productos lácteos, enzimas y cultivos de microorganismos necesarios para la fabricación de los citados productos» «Las aguas de bebida envasadas gasificadas cuya denominación señale esta característica.» «Los vinagres de fermentación que procedan de un solo producto base a los que no se les haya incorporado ningún otro ingrediente.» «Las bebidas con un grado alcohólico adquirido superior en volumen al 1,2 por 100.» -/
inductive Kind where
  | singleIngredient (nameSaysIt : Bool)
  | freshProduce (cutOrPeeled : Bool)
  /-- Other than milk products, enzymes, cultures, and the salt a cheese needs that is neither fresh nor melted. -/
  | plainDairy (otherAdditions : Bool)
  | drink (alcohol : Nat)
  | sparklingWater (nameSaysIt : Bool)
  /-- Fermented from one base product, nothing added. -/
  | plainVinegar
  | other
  deriving DecidableEq, Repr

def ingredientListNeedless : Kind → Bool
  | .singleIngredient named => named
  | .freshProduce cut => !cut
  | .plainDairy added => !added
  | .drink a => alcoholStated a
  | .sparklingWater named => named
  | .plainVinegar => true
  | .other => false

/-- A trade mark or a fancy name does not replace the name of the food, and where a decree fixes qualities no other adjective of quality may be used.
    [RD:1999:1334 art. 6] «No podrá ser sustituida la denominación de venta por una marca comercial o de fábrica o una denominación de fantasía.» «Cuando el producto alimenticio está regulado por disposiciones específicas, deberán utilizarse las designaciones de calidad tipificadas, quedando expresamente prohibidos los adjetivos calificativos diferentes a los establecidos en las disposiciones correspondientes.» «Todos los productos alimenticios que hayan sido tratados con radiación ionizante deberán llevar una de las menciones siguientes: «irradiado» o «tratado con radiación ionizante».» -/
inductive NameUsed where
  | setByLaw | customaryOrDescription | tradeMark | fancyName
  deriving DecidableEq, Repr

/-- Order of the names: that of the rules (of the Union, then of Spain); without one the customary name or a description. `lawfulNameOfOtherMemberState`: the goods are lawfully made and sold under that name in the member state they come from, and are not so different from what the name means here that no added words could prevent an error.
    [RD:1999:1334 art. 6] «A falta de disposiciones de la Comunidad Europea, la denominación de venta será la denominación prevista por las disposiciones legales, reglamentarias o administrativas que le sean aplicables en España.» «En defecto de lo anterior, estará constituida por el nombre consagrado por el uso en España, o por una descripción del producto alimenticio y de su utilización» «Se admitirá también la utilización de la denominación de venta con la que el producto se fabrique y comercialice legalmente en el Estado miembro de procedencia.» «En casos excepcionales, la denominación de venta del Estado miembro de procedencia no se utilizará cuando el producto que designe se diferencie, desde el punto de vista de su composición o de su fabricación, del producto conocido bajo esta denominación hasta el punto de que las disposiciones del párrafo b) no basten para garantizar una información correcta a los consumidores.» -/
def nameAllowed (rulesSetAName : Bool) (lawfulNameOfOtherMemberState : Bool) : NameUsed → Bool
  | .setByLaw => rulesSetAName
  | .customaryOrDescription => !rulesSetAName || lawfulNameOfOtherMemberState
  | .tradeMark | .fancyName => false

theorem brand_is_no_name (r l : Bool) : nameAllowed r l .tradeMark = false ∧ nameAllowed r l .fancyName = false := ⟨rfl, rfl⟩

/-- The share of an ingredient must be shown when the name or the picture stresses it.
    [RD:1999:1334 art. 8] «El ingrediente o la categoría de ingredientes de que se trate figure en la denominación de venta o el consumidor lo asocie en general con la denominación de venta» «En el etiquetado se destaque el ingrediente o la categoría de ingredientes de que se trate por medio de palabras, imágenes o representación gráfica» «sea esencial para definir un producto alimenticio y para distinguirlo de los productos con los que se pudiera confundir» -/
def shareToBeShown (inNameOrAssociated stressedOnLabel essentialToTellApart exempt : Bool) : Bool := (inNameOrAssociated || stressedOnLabel || essentialToTellApart) && !exempt

/-- [RD:1999:1334 art. 9] «Las bebidas con grado alcohólico superior en volumen al 1,2 por 100 deberán incluir la indicación del grado alcohólico volumétrico adquirido.»
    Net quantity: volume for liquids, mass for the rest; needless below five grams or millilitres except for spices and herbs, and for goods that lose weight and are sold by the piece or weighed before the buyer, and for goods usually sold by the piece whose number can be seen and counted from outside or is printed. Rules on single foods can set a higher threshold. `quantity` in tenths of a gram or millilitre.
    [RD:1999:1334 art. 10] «En unidades de volumen para los productos líquidos.» «En unidades de masa para los demás.» «En el caso de productos alimenticios que se vendan normalmente por unidades no será obligatoria la indicación de la cantidad neta, siempre y cuando el número de unidades pueda verse claramente y contarse fácilmente desde el exterior o, en su defecto, que venga indicada en el etiquetado.» «Que estén sujetos a pérdidas considerables de su volumen o de su masa y se vendan por unidades o se pesen ante el comprador.» «Cuya cantidad neta sea inferior a 5 gramos o 5 mililitros. Esta excepción no se aplicará en el caso de especias y plantas aromáticas.» -/
def netQuantityDue (quantity : Nat) (spiceOrHerb losesWeightAndSoldByPieceOrWeighed soldByPieceAndNumberKnown : Bool) : Bool :=
  !soldByPieceAndNumberKnown && !losesWeightAndSoldByPieceOrWeighed && (spiceOrHerb || decide (50 ≤ quantity))

/-! ### Dates -/

/-- Best before or use by. [RD:1999:1334 art. 11] «En el caso de productos alimenticios microbiológicamente muy perecederos y que por ello puedan suponer un peligro inmediato para la salud humana después de un corto período de tiempo, la fecha de duración mínima se cambiará por la fecha de caducidad» «Consumir preferentemente antes del ...» «Consumir preferentemente antes del fin de...» -/
inductive DateKind where
  | bestBefore | useBy
  deriving DecidableEq, Repr

def dateKind (highlyPerishable : Bool) : DateKind := if highlyPerishable then .useBy else .bestBefore

inductive DateForm where
  | dayMonthYear | dayMonth | monthYear | year
  deriving DecidableEq, Repr

/-- The shortest form allowed for a best-before date; a fuller one is always good. Durability in days beyond the full months: `(months, days)`.
    [RD:1999:1334 art. 11] «La fecha estará compuesta por la indicación clara y en orden del día, el mes y el año.» «Cuya duración sea inferior a tres meses bastará indicar el día y el mes.» «Cuya duración sea superior a tres meses, pero sin sobrepasar los dieciocho meses, bastará indicar el mes y el año.» «Cuya duración sea superior a dieciocho meses, bastará indicar el año.» «No obstante, en el caso de los productos alimenticios» -/
def shortestDate (months days : Nat) : DateForm :=
  if months < 3 then .dayMonth
  else if months = 3 ∧ days = 0 then .dayMonthYear
  else if months < 18 ∨ (months = 18 ∧ days = 0) then .monthYear
  else .year

/-- FINDING: a food that keeps exactly three months falls into none of the easier forms, one for less and one for more than three months, and needs day, month and year, while one that keeps a day less or a day more does not.
    [RD:1999:1334 art. 11] «Cuya duración sea inferior a tres meses» «Cuya duración sea superior a tres meses» -/
theorem exactly_three_months : shortestDate 3 0 = .dayMonthYear ∧ shortestDate 2 29 = .dayMonth ∧ shortestDate 3 1 = .monthYear := by decide

theorem only_three_months_need_all (m d : Nat) : shortestDate m d = .dayMonthYear ↔ m = 3 ∧ d = 0 := by
  unfold shortestDate
  repeat' split
  all_goals simp_all
  all_goals omega

/-- Some foods that need no best-before date. The list says no more than that; a food that is highly perishable needs its use-by date.
    [RD:1999:1334 art. 11] «Sin perjuicio de las disposiciones comunitarias de directa aplicación o de las nacionales que incorporen la normativa comunitaria que impongan otras indicaciones de fecha, no precisarán indicar la fecha de duración mínima los productos siguientes» «Las frutas y las hortalizas frescas, incluidas las patatas que no hayan sido peladas, cortadas o sometidas a cualquier otro tratamiento similar. Esta excepción no se aplicará a las semillas germinantes» «Las bebidas con una graduación de un 10 por 100 o más en volumen de alcohol.» «Las bebidas refrescantes sin alcohol, jugos de frutas, néctares de frutas y bebidas alcohólicas en envases individuales de más de cinco litros destinados a distribuirse a las colectividades.» «Los productos de panadería o repostería que por su naturaleza se consumen normalmente en el plazo de veinticuatro horas después de su fabricación.» «Los vinagres.» «La sal de cocina.» «Los azúcares en estado sólido.» -/
inductive Undated where
  | freshProduce (cutOrPeeled sprouts : Bool)
  | wine
  | drink (alcohol : Nat)
  /-- Soft or alcoholic drink or juice, by the litres of the single pack. -/
  | drinkForCaterers (litres : Nat)
  | bakeryOfTheDay
  | vinegar | salt | solidSugar | sugarConfectionery | chewingGum | singleIceCream
  deriving DecidableEq, Repr

def Undated.needsNoDate : Undated → Bool
  | .freshProduce cut sprouts => !cut && !sprouts
  | .drink a => decide (1000 ≤ a)
  | .drinkForCaterers l => decide (5 < l)
  | _ => true

/-- Beer of five per cent needs the date, wine never, a spirit of forty per cent neither. -/
theorem drinks_and_dates : (Undated.drink 500).needsNoDate = false ∧ Undated.wine.needsNoDate = true ∧ (Undated.drink 4000).needsNoDate = true := by decide

/-- Origin: always for goods from outside the Union; for goods from the Union only if silence could mislead.
    [RD:1999:1334 art. 13] «En los productos procedentes de los Estados miembros de la Unión Europea, se deberá indicar el lugar de origen o procedencia solamente en los casos en que su omisión pudiera inducir a error al consumidor sobre el origen o procedencia real del producto alimenticio.» «Los productos originarios de países no pertenecientes a la Unión Europea deberán indicar el lugar de origen o procedencia, sin perjuicio de lo dispuesto en los Tratados o Convenios internacionales sobre la materia que resulten de aplicación en España.» -/
def originDue (fromUnion : Bool) (silenceMisleads : Finding) : Option Bool := if fromUnion then silenceMisleads.decide true false else some true

/-- In one field of vision, except on the smallest packs. [RD:1999:1334 art. 17] «Será obligatorio que figuren en el mismo campo visual, salvo para los envases a que se refiere el artículo 14» «Denominación de venta.» «Cantidad neta.» «Marcado de fechas.» «Grado alcohólico, en su caso.» -/
def sameFieldOfVision : List Item := [.name, .netQuantity, .date, .alcohol]

/-- Voluntary statements are free as long as they do not contradict the decree. [RD:1999:1334 art. 19] «podrá presentar cualquier mención adicional escrita, impresa o gráfica, siempre que no esté en contradicción con lo establecido en la presente Norma general» -/
def extraStatementAllowed (contradictsDecree : Bool) : Bool := !contradictsDecree

/-! ## Goods lawful in another country -/

/-- Where the food comes from or was lawfully sold. -/
inductive Lawful where
  | onlySpain | memberState | turkey
  /-- Originating in a State of the free trade association that has signed the European Economic Area, and lawfully sold there. -/
  | freeTradeArea
  | elsewhere
  deriving DecidableEq, Repr

/-- Honey lawfully sold in another member state, Turkey or the Economic Area counts as in conformity with the Spanish standard, which then cannot be held against it. [RD:2003:1049 art. da-2] «Las mercancías comercializadas legalmente en otro Estado miembro de la Unión Europea o en Turquía, u originarias en un Estado de la Asociación Europea de Libre Comercio signatario del Acuerdo sobre el Espacio Económico Europeo y legalmente comercializadas, se consideran conformes con el presente real decreto.» -/
def deemedInConformity : Lawful → Bool
  | .memberState | .turkey | .freeTradeArea => true
  | _ => false

/-! ## Quality of food before the last sale: Ley 28/2015 -/

inductive Stage where
  | processing | packing | wholesaleStore | logisticsOfRetailChain | importer | broker | transportBetween
  | shopToConsumer | farm | foreignTrade
  deriving DecidableEq, Repr

/-- The act stops where the food is offered to the consumer and does not touch hygiene and food safety, the special laws on genetically modified and irradiated food, organic production, animal welfare, farms or foreign trade (`excludedMatter`); nor food made by the rules of another state of the Union, the free trade association or the customs association.
    [L:2015:28 art. 2] «En instalaciones de manipulación, clasificación, fábricas, plantas de envasado, almacenes de los mayoristas o de los distribuidores mayoristas incluidos los denominados almacenes de logística pertenecientes a la moderna distribución, almacenes de los importadores de productos alimenticios, oficinas de intermediarios mercantiles con o sin almacén, así como en el transporte entre todos ellos.» «Quedan excluidos de su ámbito de aplicación: los aspectos higiénico-sanitarios y de seguridad alimentaria» «la legislación específica de organismos modificados genéticamente y de la irradiación de productos alimenticios» «la oferta para la venta al consumidor final, incluidos los obradores de las instalaciones detallistas; el comercio exterior; la producción primaria, incluida la legislación sobre bienestar de los animales y la producción ecológica.»
    [L:2015:28 art. da-2] «Esta ley no se aplicará a los productos alimenticios legalmente fabricados o comercializados de acuerdo con otras especificaciones en otros Estados miembros de la Unión Europea» -/
def qualityActApplies (s : Stage) (excludedMatter lawfulUnderForeignRules : Bool) : Bool :=
  !excludedMatter && !lawfulUnderForeignRules && match s with
    | .shopToConsumer | .farm | .foreignTrade => false
    | _ => true

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Lowest and highest fine in cents; the benefit is a floor. The accessory measures are not here.
    [L:2015:28 art. 20] «Las infracciones leves serán sancionadas con apercibimiento o multa de hasta 4.000 euros.» «Las infracciones graves serán sancionadas con multa entre 4.001 y 150.000 euros.» «Las infracciones muy graves serán sancionadas con multa entre 150.001 y 3.000.000 de euros.» «La sanción que se imponga en ningún caso podrá ser inferior en su cuantía al beneficio ilícito obtenido por la comisión de las infracciones.» -/
def Gravity.fine : Gravity → NatCents × NatCents
  | .minor => (0, euros 4000)
  | .serious => (euros 4001, euros 150000)
  | .verySerious => (euros 150001, euros 3000000)

/-- What is an infringement, and how grave, is no longer in the State act: the Constitutional Court annulled its lists (articles 13 to 15, and the words of articles 12, 17 and 23 that rest on them) by judgment 142/2016, and since 2018 the law of each community says it. `regional`: the class it gives to the fact, `none` if it has none.
    [L:2015:28 art. da-5] «La tipificación de las infracciones en materia de calidad alimentaria será la que al efecto se regule por la legislación de cada comunidad autónoma en la materia»
    [L:2015:28 art. 12] «será considerado infracción administrativa, que se calificará como leve, grave o muy grave» «Las sanciones aplicables a las infracciones serán las establecidas en este título en función de su calificación.» -/
def fineFor (regional : Option Gravity) : Option (NatCents × NatCents) := regional.map Gravity.fine

/-- Without a law of the community the scale of the State act has nothing to be applied to. -/
theorem no_regional_list_no_fine : fineFor none = none ∧ fineFor (some .minor) = some (0, 400000) := by decide

/-- Who answers. Packed goods: the names on the label, unless the label was forged or the holder kept the goods badly though the label told how. Loose goods, or goods without a name on the label: the holder, unless an earlier one is surely found.
    [L:2015:28 art. 17] «de las infracciones en productos envasados serán responsables las firmas o razones sociales, incluido el distribuidor, que figuren en la etiqueta» «Se exceptúan los casos en que se demuestre falsificación o mala conservación del producto por el tenedor, siempre que se especifiquen en el etiquetado las condiciones de conservación.» «la responsabilidad corresponderá al falsificador y a las personas que comercialicen los productos a sabiendas de la falsificación» «De las infracciones en productos a granel, o envasados sin etiqueta, o cuando en la etiqueta no figure ninguna firma o razón social, será responsable su tenedor, excepto cuando se pueda identificar de manera cierta la responsabilidad de un tenedor anterior, y sin perjuicio de la responsabilidad que corresponda al actual tenedor» «Salvo que la normativa de la Unión Europea prevea un régimen diferente» «Sin perjuicio de las sanciones que procedan, los responsables de las infracciones quedarán obligados a indemnizar los daños y perjuicios que se hubieran causado»
    [L:2015:6 art. 33] «En el caso de mala conservación del producto, la responsabilidad será del causante de la misma.» -/
inductive Answerable where
  | firmsOnLabel | holder | earlierHolder | forgerAndKnowingSellers
  deriving DecidableEq, Repr

def answerable (firmOnLabel forged badlyKeptByHolder labelTellsStorage earlierHolderSurelyFound : Bool) : Answerable :=
  if firmOnLabel then
    if forged then .forgerAndKnowingSellers else if badlyKeptByHolder && labelTellsStorage then .holder else .firmsOnLabel
  else if earlierHolderSurelyFound then .earlierHolder else .holder

/-- A maker who forgets to print how to store the food keeps the liability for a shop that let it spoil. -/
theorem silent_label_keeps_liability : answerable true false true false false = .firmsOnLabel ∧ answerable true false true true false = .holder := by decide

/-- A maker or packer who is not on the label answers jointly if he knew of the breach and agreed. [L:2015:28 art. 17] «Asimismo, será responsable solidario el elaborador, fabricante o envasador y el distribuidor que no figure en la etiqueta si se prueba que conocía la infracción cometida y que prestó su consentimiento.» -/
def hiddenMakerJointlyLiable (knew agreed : Bool) : Bool := knew && agreed

/-- Limitation in years of infringement and sanction; the proceedings last at most a year unless the community sets more; and they must begin within a year after the facts are established.
    [L:2015:28 art. 24] «Las infracciones y sanciones muy graves prescribirán a los seis años, las graves a los cuatro años, y las leves a los dos años.» «El plazo máximo para resolver el procedimiento sancionador y notificar la resolución correspondiente será de un año contado desde la incoación del mismo, salvo que la normativa autonómica fije otro superior.» «hubiera transcurrido más de un año sin que la autoridad competente hubiera ordenado incoar el oportuno procedimiento»
    [L:2015:6 art. 37] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años, y las leves al año, a contar desde la fecha de comisión de la infracción.» «El plazo máximo para resolver el procedimiento sancionador y notificar la resolución expresa del procedimiento sancionador por las infracciones establecidas en la presente ley será de diez meses.» «hubiera transcurrido un año sin que la autoridad competente hubiera ordenado incoar ningún procedimiento en relación con la infracción. En caso de caducidad del procedimiento este apartado no será de aplicación.» -/
def limitationYears (protectedName : Bool) : Gravity → Nat
  | .minor => if protectedName then 1 else 2
  | .serious => if protectedName then 2 else 4
  | .verySerious => if protectedName then 3 else 6

/-- Misuse of a protected name is time-barred twice as fast as a breach of the ordinary quality rules. -/
theorem protected_names_expire_sooner (g : Gravity) : 2 * limitationYears true g = limitationYears false g := by cases g <;> rfl

/-- Goods seized by an inspector: the authority confirms, changes or lifts the seizure within fifteen days; after them it must be lifted unless proceedings have begun. [L:2015:28 art. 9] «deberán ser confirmadas, modificadas o levantadas, en un plazo no superior a quince días por la autoridad competente» «Transcurrido el citado plazo habrán de levantarse si no se ha acordado ya la iniciación de procedimiento sancionador.» -/
def seizureMustBeLifted (p : Place) (seized today : Date) (proceedingsBegun : Bool) : Bool :=
  !proceedingsBegun && decide (adminDaysExpiry p seized 15 < today)

/-- Exclusion from public contracts follows every serious infringement; its length of five years was annulled by judgment 142/2016 of the Constitutional Court, so the act now names none. Aid can be withheld for up to five years.
    [L:2015:28 art. 23] «inhabilitará a las empresas u operadores sancionados para contratar con las Administraciones públicas, total o parcialmente» «la supresión, cancelación o suspensión total o parcial de toda clase de ayudas oficiales, tales como créditos, subvenciones y otros que hubiere solicitado o solicitase en el futuro la empresa sancionada, en un plazo de cinco años» -/
def excludedFromPublicContracts : Gravity → Bool
  | .minor => false
  | _ => true

/-! ## Protected designations of origin and geographical indications -/

/-- Ley 6/2015 is for names whose area reaches into more than one community; regulations of the Union come before it.
    [L:2015:6 art. 1] «cuyo ámbito territorial se extienda a más de una comunidad autónoma» [L:2015:6 art. da-5] «serán aplicables con carácter prevalente al contenido de la presente Ley, los Reglamentos de la Unión Europea que se mencionan a continuación» -/
def nameActApplies (communities : Nat) : Bool := decide (1 < communities)

/-- The names are public property of the State: nobody can own, sell or charge them. [L:2015:6 art. 12] «son bienes de dominio público estatal que no pueden ser objeto de apropiación individual, venta, enajenación o gravamen» -/
inductive Dealing where
  | sale | charge | exclusiveAppropriation | use
  deriving DecidableEq, Repr

/-- Whoever fulfils the specification may use the name; it can be refused only as a sanction or for another ground of law. [L:2015:6 art. 12] «No podrá negarse el uso de los nombres protegidos a cualquier persona física o jurídica que cumpla los requisitos establecidos para cada DOP o IGP, salvo por sanción de pérdida temporal del uso del nombre protegido o por cualquier otra causa legalmente establecida.» -/
def dealingAllowed (d : Dealing) (meetsSpecification sanctionedOrOtherGround : Bool) : Bool :=
  d == .use && meetsSpecification && !sanctionedOrOtherGround

/-- Uses of a protected name on goods outside the specification. [L:2015:6 art. 13] «Los nombres protegidos por estar asociados a una DOP o IGP no podrán utilizarse para la designación de otros productos comparables no amparados.» «aunque tales nombres vayan traducidos a otras lenguas o precedidos de expresiones como «tipo», «estilo », «imitación» u otros similares, ni aun cuando se indique el verdadero origen geográfico del producto» «La protección se aplica contra cualquier uso indebido, imitación o evocación» «No podrán registrarse como marcas, nombres comerciales o razones sociales los signos que reproduzcan, imiten o evoquen una denominación protegida como DOP o IGP» -/
inductive NameUse where
  | plain | translated | withWordTypeOrStyle | withTrueOrigin | evocation
  /-- Registered as a trade mark, trade name or firm. -/
  | tradeMark
  /-- As a domain name to sell comparable goods, without a right or lawful interest in the name. -/
  | domainWithoutRight
  deriving DecidableEq, Repr

/-- `comparableGoods`: the same, similar or comparable goods. `ingredientOrReputation`: goods that can be an ingredient or profit from the reputation, which counts for the register only. The register is closed also to goods that fulfil the specification. For other goods the article says nothing: `none`.
    [L:2015:6 art. 13] «siempre que se apliquen a los mismos productos o a productos similares, comparables o que puedan considerarse ingredientes o que puedan aprovecharse de la reputación de aquéllas» «cuando su titular carezca de derechos o intereses legítimos sobre el nombre y lo emplee para la promoción o comercialización de productos comparables no amparados por ellas» -/
def nameUseAllowed (u : NameUse) (goodsMeetSpecification comparableGoods ingredientOrReputation : Bool) : Option Bool :=
  match u with
  | .tradeMark => if comparableGoods || ingredientOrReputation then some false else none
  | _ => if goodsMeetSpecification then some true else if comparableGoods then some false else none

/-- "Type" before the name does not help: the qualified use is as forbidden as the plain one. -/
theorem word_type_does_not_help (g c i : Bool) : nameUseAllowed .withWordTypeOrStyle g c i = nameUseAllowed .plain g c i := rfl

/-- Whoever may use the name may still not register it as a mark for the same goods. -/
theorem use_but_no_register : nameUseAllowed .plain true true false = some true ∧ nameUseAllowed .tradeMark true true false = some false := ⟨rfl, rfl⟩

/-- A management body cannot make members use a trade mark for goods of that name only. [L:2015:6 art. 13] «No podrá exigirse a los operadores de una determinada DOP o IGP el uso de marcas en exclusiva para los productos de dicha DOP o IGP.» -/
def exclusiveMarkClauseEnforceable : Bool := false

/-- Classes of some frequent breaches. Errors of quantity up to five per cent are minor if they are occasional; if they are not, no list names them (`none`). Stock against papers: two per cent of tolerance, one for the qualified designation. `points` in hundredths of one per cent.
    [L:2015:6 art. 30] «Las inexactitudes o errores de cantidad de carácter ocasional en los registros, los documentos de acompañamiento, las declaraciones o en general en la documentación que fuera preceptiva, cuando la diferencia entre la cantidad consignada en los mismos y la correcta no supere un cinco por ciento de esta última»
    [L:2015:6 art. 31] «cuando la diferencia entre la cantidad consignada y la real supere un cinco por ciento» «admitiéndose una tolerancia del dos por cien en más o menos, con carácter general, y del uno por cien para las Denominaciones de Origen Calificadas»
    [L:2015:6 art. 32] «La utilización, cuando no se tenga derecho a ello, de indicaciones, nombres, nombres comerciales, marcas, símbolos o emblemas que hagan referencia a los nombres amparados por una DOP o IGP» «aunque vayan precedidos por los términos «tipo», «estilo», «género», «imitación», «sucedáneo» u otros análogos» «La producción o elaboración de los productos amparados por una DOP o IGP con materias primas con un origen no autorizado en el correspondiente pliego de condiciones.» -/
inductive Breach where
  | useWithoutRight | rawMaterialOfOtherOrigin | noBackLabel | booksWrong (points : Nat) (occasional : Bool) | stockDiffers (points : Nat) (qualified : Bool)
  deriving DecidableEq, Repr

def Breach.gravity : Breach → Option Gravity
  | .useWithoutRight | .rawMaterialOfOtherOrigin => some .verySerious
  | .noBackLabel => some .serious
  | .booksWrong pts occasional => if 500 < pts then some .serious else if occasional then some .minor else none
  | .stockDiffers pts q => if pts ≤ (if q then 100 else 200) then none else some .serious

/-- FINDING: wrong figures of up to five per cent are a minor breach when they happen now and then; when they are the habit of the firm, neither the list of minor nor that of serious breaches of quantity has them. (Another item may fit the facts, such as an error on the qualities of the goods.) -/
theorem habitual_small_errors_unnamed : (Breach.booksWrong 500 true).gravity = some .minor ∧ (Breach.booksWrong 500 false).gravity = none ∧ (Breach.booksWrong 501 true).gravity = some .serious := by decide

/-- Highest fine under Ley 6/2015: the fixed ceiling, or once, five or ten times the benefit or the value of the goods (of the financial year before the proceedings) if more.
    [L:2015:6 art. 34] «multa de hasta 2.000,00 euros, pudiendo rebasarse este importe hasta alcanzar el valor del beneficio ilícito obtenido o de las mercancías o productos objeto de infracción» «multa comprendida entre 2.000,01 y 30.000,00 euros, pudiendo rebasarse esta cantidad hasta alcanzar el quíntuplo del valor del beneficio ilícito obtenido, o de las mercancías o productos objeto de infracción» «multa comprendida entre 30.000,01 y 300.000 euros, pudiendo rebasarse esta cantidad hasta alcanzar el décuplo del valor del beneficio ilícito obtenido, o de las mercancías o productos objeto de infracción» -/
def nameFineCeiling (g : Gravity) (benefitOrGoods : NatCents) : NatCents :=
  match g with
  | .minor => max (euros 2000) benefitOrGoods
  | .serious => max (euros 30000) (5 * benefitOrGoods)
  | .verySerious => max (euros 300000) (10 * benefitOrGoods)

/-- Lowest fine, and half of it where the fine would be too heavy for a small firm, no grave harm was done and there is no relapse.
    [L:2015:6 art. 34] «Los límites mínimos de las sanciones establecidos en los apartados anteriores, podrán ser reducidos hasta en un cincuenta por cien» [L:2015:6 art. 36] «la sanción que se imponga en ningún caso podrá ser inferior en su cuantía al mismo» -/
def nameFineFloor (g : Gravity) (reduced : Bool) (benefit : NatCents) : NatCents :=
  let low := match g with
    | .minor => 0
    | .serious => 200001
    | .verySerious => 3000001
  max benefit (if reduced then (low + 1) / 2 else low)

/-- The fixed ceilings do not reach the value of the goods in a large case, the multiples do; and the ceiling is never below the floor. -/
theorem name_fine_range_not_empty (g : Gravity) (r : Bool) (b v : Nat) (h : b ≤ v) : nameFineFloor g r b ≤ nameFineCeiling g v := by
  have hm : ∀ a c d : Nat, a ≤ d → c ≤ d → max a c ≤ d := fun a c d h1 h2 => Nat.max_le.mpr ⟨h1, h2⟩
  cases g <;> cases r <;> refine hm _ _ _ ?_ ?_ <;>
    first
    | exact Nat.le_trans (by show b ≤ _; omega) (Nat.le_max_right _ _)
    | exact Nat.le_trans (by decide) (Nat.le_max_left _ _)

/-- Loss of the name as an extra sanction, in years at most; only for an operator who is under that name and whose breach affects it. [L:2015:6 art. 34] «Cuando las infracciones graves sean cometidas por operadores acogidos a DOP o IGP y afecten a éstas, podrá imponerse como sanción accesoria la pérdida temporal del uso de las mismas por un plazo máximo de tres años» «podrá imponerse como sanción accesoria la pérdida temporal por un plazo máximo de cinco años» -/
def lossOfNameYears : Gravity → Nat
  | .minor => 0
  | .serious => 3
  | .verySerious => 5

end SpanishLaw.Business.FoodStandards
