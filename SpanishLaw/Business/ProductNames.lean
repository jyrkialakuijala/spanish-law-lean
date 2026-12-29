import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Names and labels of goods: precious metals, second-hand jewellery, textiles, shoes, crystal glass, industrial products

Ley 17/1985 and Real Decreto 197/1988 (platinum, gold, silver), Real Decreto 928/1987 (textiles), 1718/1995 (shoes), 168/1988 (crystal glass) and 1468/1988 (industrial products in general). Regulations of the Union on textile names, which are not among the texts, may add to this.

COVERS L:1985:17 1-2, 7, 9-14, 17-18
COVERS RD:1988:197 8-9, 14, 40-41, 44-45, 58-59, 87-93, 96, 99
COVERS RD:1987:928 1-2, 4-6, 9-10
COVERS RD:1995:1718 3, 5, 7-8
COVERS RD:1988:168 2-3
COVERS RD:1988:1468 unico, 2-3, 6-8
LEFT OUT L:1985:17 1: definitions of the metals
LEFT OUT L:1985:17 2: official assay of raw material on request
LEFT OUT L:1985:17 10: articles too small to be marked
LEFT OUT L:1985:17 12: information, by reference to the regulation
LEFT OUT L:1985:17 13: details of the marks of other member states, off-shore laboratories, content of agreements with other states
LEFT OUT L:1985:17 14: conventions with other states, returned exports
LEFT OUT L:1985:17 17: who punishes; loss of the goods, closing; crimes
LEFT OUT RD:1988:197 41: consequences beyond the need of new marks
LEFT OUT RD:1988:197 9: certificates of the exact share
LEFT OUT RD:1988:197 90: pawnshops
LEFT OUT RD:1987:928 1: rules of foreign trade on exported goods
LEFT OUT RD:1987:928 2: parts of furniture, umbrellas and the like
LEFT OUT RD:1987:928 4: union cloth and thread, silk in detail
LEFT OUT RD:1987:928 5: higher tolerances for certain techniques, decorative fibres
LEFT OUT RD:1987:928 6: corsets, velvets and embroidery; place of the label; documents in place of labels between firms; country of origin of some imports; tax and register numbers
LEFT OUT RD:1987:928 9: annexes III and IV, whose text is not among the sources
LEFT OUT RD:1988:168 2: the annex with the names and the limits of lead and density, whose text is not among the sources
LEFT OUT RD:1988:1468 unico: which articles bind in communities with powers of their own
LEFT OUT RD:1988:1468 8: abbreviations, place of the label
-/

namespace SpanishLaw.Business.ProductNames

open SpanishLaw.Core

/-! ## Precious metals -/

inductive Metal where
  | platinum | gold | silver
  deriving DecidableEq, Repr

/-- Legal standards of fineness, in thousandths. [L:1985:17 art. 9] «Para que un objeto de metal precioso pueda ser comercializado en el Estado español deberá alcanzar alguna de las "leyes" siguientes» «Platino: 999, 950, 900, 850.» «Oro: 999, 916, 750, 585, 375.» «Plata: 999, 925, 800.» -/
def Metal.standards : Metal → List Nat
  | .platinum => [999, 950, 900, 850]
  | .gold => [999, 916, 750, 585, 375]
  | .silver => [999, 925, 800]

/-- The standard an article may be sold under: the highest it reaches, none if it reaches none. No tolerance below. [L:1985:17 art. 9] «Respecto de estas «leyes» no se admitirá tolerancia en menos.» «Para que un objeto sea considerado de una determinada "ley" deberá tener un contenido de metal precioso igual o superior al marcado por dicha "ley".» -/
def standardOf (m : Metal) (fineness : Nat) : Option Nat := m.standards.find? (fun s => decide (s ≤ fineness))

/-- Whether it may be sold as an article of that metal under the stated standard. -/
def soldAsAllowed (m : Metal) (stated fineness : Nat) : Bool := m.standards.contains stated && decide (stated ≤ fineness)

/-- Goods made for export need only what the receiving state asks; if they come back, they count as goods of that state. [L:1985:17 art. 14] «Los objetos de metales preciosos destinados a la exportación podrán fabricarse cualquiera que sea su "ley" cumpliéndose exclusivamente las prescripciones del Estado receptor.» -/
def mayBeMade (forExport rulesOfReceivingStateKept : Bool) (m : Metal) (stated fineness : Nat) : Bool :=
  if forExport then rulesOfReceivingStateKept else soldAsAllowed m stated fineness

theorem export_below_every_standard : mayBeMade true true .gold 333 333 = true ∧ mayBeMade false true .gold 333 333 = false := by decide

/-- Gold of 749 thousandths is not 18-carat gold but gold of 585. -/
theorem one_thousandth_short : standardOf .gold 749 = some 585 ∧ standardOf .gold 374 = none ∧ standardOf .silver 799 = none ∧ soldAsAllowed .gold 750 749 = false := by decide

/-- The standards of the regulation of 1988, never adapted. [RD:1988:197 art. 8] «Platino: 950 milésimas.» «Oro segunda ley: 585 milésimas.» «Plata primera ley: 925 milésimas.» «Plata segunda ley: 800 milésimas.» «Respecto de estas «leyes» no se admitirá tolerancia en menos.» -/
def oldStandards : Metal → List Nat
  | .platinum => [950]
  | .gold => [750, 585]
  | .silver => [925, 800]

/-- FINDING: the act (as changed from 1997) lets gold of 375 and platinum of 850 or 900 be sold as such, while its regulation still names one standard for platinum and two for gold and orders whatever falls short to be sold as low alloy. The act, later and higher, prevails; the regulation was never brought into line.
    [L:1985:17 art. 9] «Oro: 999, 916, 750, 585, 375.» [RD:1988:197 art. 58] «Los objetos que, aun conteniendo metales preciosos, no cumplan, bien por la «ley» de su aleación o por su forma de fabricación, los preceptos de este Reglamento. Estos objetos se venderán identificados como «platino de baja aleación», «oro de baja aleación» o «plata de baja aleación».» -/
theorem act_and_regulation_disagree : soldAsAllowed .gold 375 375 = true ∧ (oldStandards .gold).any (· ≤ 375) = false ∧ soldAsAllowed .platinum 850 850 = true ∧ (oldStandards .platinum).any (· ≤ 850) = false := by decide

/-- Every standard of the regulation is also one of the act: what satisfied the one satisfies the other. -/
theorem old_standards_still_good (m : Metal) (s f : Nat) (h : (oldStandards m).contains s = true) (hf : s ≤ f) : soldAsAllowed m s f = true := by
  cases m <;> simp [oldStandards] at h <;> rcases h with rfl | rfl <;> simp [soldAsAllowed, Metal.standards, hf]

/-- How the metal is there. -/
inductive Make where
  | solid | dipped | plated
  deriving DecidableEq, Repr

inductive MetalName where
  /-- The metal with its standard. -/
  | metal (standard : Nat)
  /-- *De baja aleación*. -/
  | lowAlloy
  /-- *Metal dorado, plateado, platinado*. -/
  | dippedMetal
  /-- *Metal chapado con* … -/
  | platedMetal
  deriving DecidableEq, Repr

/-- The compulsory name. The fineness of a coating does not matter; a dipped or plated article is one of base metal under the coating. `fineness` above zero: what holds no precious metal at all has none of these names.
    [L:1985:17 art. 11] «Para que un objeto sea comercializado como fabricado con metal precioso deberá cumplir los requisitos de los artículos 9.º y 10, prohibiéndose toda denominación que pueda inducir a error.» «Los objetos que contengan alguna cantidad de metales preciosos sin alcanzar las «leyes» establecidas, en el artículo 9.1, deben ser claramente comercializados con las siguientes denominaciones: «platino de baja aleación», «oro de baja aleación» y «plata de baja aleación», y no llevarán contraste alguno de los considerados como obligatorios.» «deberán denominarse claramente como «metal dorado», «metal plateado» o «metal platinado»» «cualquiera que sea la «ley» del recubrimiento»
    [RD:1988:197 art. 45] «bien mediante chapado, que deberán denominarse «metal chapado con platino», «metal chapado con oro» o «metal chapado con plata»» -/
def nameOf (m : Metal) (make : Make) (fineness : Nat) : MetalName :=
  match make with
  | .dipped => .dippedMetal
  | .plated => .platedMetal
  | .solid => match standardOf m fineness with
    | some s => .metal s
    | none => .lowAlloy

/-- Silver under a bath of gold stays silver, and gold under rhodium stays gold. [L:1985:17 art. 7] «Podrán recubrirse los objetos de plata total o parcialmente con un baño de oro, rodio u otro elemento con fines protectores o decorativos, siendo en tal caso considerados como de plata en tanto se cumplan las especificaciones de la plata.» «serán considerados como de oro siempre que cumplan las especificaciones que se establecen para el mismo» -/
def gildedSilver (finenessOfSilver : Nat) : MetalName := nameOf .silver .solid finenessOfSilver

theorem gilding_does_not_make_gold : gildedSilver 925 = .metal 925 ∧ nameOf .gold .dipped 999 = .dippedMetal ∧ nameOf .gold .solid 300 = .lowAlloy := by decide

/-- FINDING: the regulation contradicts itself, and the act, on base metal dipped in silver: article 45 and the act call it *metal plateado*, article 58, on the labels in shops, *metal chapado con plata*, which is the name of plated goods. The act prevails. [RD:1988:197 art. 58] «los cuales serán identificados y etiquetados como «metal platinado», «metal dorado» o «metal chapado con plata».» -/
def shopLabelOfDipped : Metal → MetalName
  | .silver => .platedMetal
  | _ => .dippedMetal

theorem silver_dip_mislabelled (m : Metal) (f : Nat) : shopLabelOfDipped m = nameOf m .dipped f ↔ m ≠ .silver := by
  cases m <;> simp [shopLabelOfDipped, nameOf]

/-- White gold too must reach a standard of gold; the regulation speaks of its own two, the later act has five, which are used here. [RD:1988:197 art. 44] «Podrá alearse el oro con otros metales para obtener distintas coloraciones, tales como «oro blanco», por aleación con paladio o níquel, «oro rosa» y «oro rojo», debiendo, en todo caso, mantenerse la proporción de oro en la aleación para que se alcance alguna de las dos «leyes» oficiales del oro.» -/
def whiteGoldAllowed (goldFineness : Nat) : Bool := (standardOf .gold goldFineness).isSome

/-- Outside the act. Ingots, plates, wire and the like only while they are raw material: sold directly to the public they need the same guarantees as any article. Unfinished parts may pass between makers only. [L:1985:17 art. 2] «Las materias primas, destinadas a la fabricación de objetos, incluyendo lingotes, chapas, hojas, láminas, varillas, hilos, bandas y tubos, excepto cuando sean directamente comercializadas para el público, en cuyo caso deben contar con las mismas garantías que los restantes objetos fabricados con metales preciosos.» «Las partes de artículos o de productos semifacturados incompletos, las cuales sólo podrán ser transferidas entre fabricantes.» «Las piezas para las prótesis dentarias y uso médico.» «considerando como tales los que tengan más de cien años» «Las monedas que tienen o han tenido curso legal.» «Las piezas e instrumentos de uso científico, destinados a laboratorios o al uso industrial, o a aplicaciones estratégicas.» -/
inductive Exempt where
  | medical | scientific | coin | age (years : Nat)
  | rawMaterial (soldToPublic : Bool)
  | unfinishedPart (betweenMakers : Bool)
  deriving DecidableEq, Repr

def Exempt.outside : Exempt → Bool
  | .age y => decide (100 < y)
  | .rawMaterial toPublic => !toPublic
  | .unfinishedPart betweenMakers => betweenMakers
  | _ => true

/-- A gold bar sold over the counter is not raw material. -/
theorem ingot_for_the_public : (Exempt.rawMaterial true).outside = false ∧ (Exempt.rawMaterial false).outside = true ∧ (Exempt.age 100).outside = false := by decide

/-- Where the article comes from, and the marks it bears. -/
inductive Source where
  | spain
  | unionEqualRules
  /-- A member state without equal rules; `voluntaryControlPassed`: it has a system of voluntary control beforehand, and the article passed it there and bears its hallmark of guarantee. -/
  | unionOtherRules (voluntaryControlPassed : Bool)
  | outsideUnion
  /-- A state with which there is an agreement on mutual recognition. -/
  | agreement
  deriving DecidableEq, Repr

/-- Whether the article must get a Spanish hallmark of guarantee before it is sold. A mark struck outside the Union never frees an import, even if by a laboratory of a member state. `bothMarksOfMemberState`: mark of origin registered there and mark of guarantee of an independent or supervised body there, not of an off-shore laboratory. Articles too small to be marked are not treated here.
    [L:1985:17 art. 10] «En primer lugar la señal del punzón de identificación de origen (de fabricante o de importador), que deberá apreciarse con toda nitidez.»
    [L:1985:17 art. 13] «deben ser marcados en destino con el punzón de contraste de garantía, efectuado por un laboratorio de contraste reconocido en España» «podrán ser comercializados en el territorio español sin necesidad de cumplir los requisitos previstos en el apartado 1 del presente artículo, siempre que posean el contraste de identificación de origen y el contraste de garantía del Estado Miembro de procedencia» «En el caso en el que el Estado Miembro tuviera un sistema de contraste voluntario a priori, y si el objeto ha pasado el control del laboratorio u organismo independiente habilitado en el citado Estado a tal efecto y dispone de contraste de garantía, no tiene que ser contrastado de nuevo por un laboratorio español oficial o autorizado.» «No serán de aplicación las previsiones de los apartados 1, 2 y 3 del presente artículo si existiesen acuerdos con otro u otros Estados sobre condiciones de reconocimiento mutuo de contrastes» -/
def spanishHallmarkNeeded (s : Source) (bothMarksOfMemberState : Bool) : Option Bool :=
  match s with
  | .spain | .outsideUnion => some true
  | .unionEqualRules => some (!bothMarksOfMemberState)
  | .unionOtherRules passed => some (!passed)
  | .agreement => none

/-- The mark of origin is lost with the trade mark: goods struck with it count as of unknown origin. A change that destroys the marks or adds or replaces material is no repair: the piece must be marked anew.
    [RD:1988:197 art. 40] «En caso de pérdida de vigor de la marca, el punzón de origen no podrá ser utilizado como contraste, por lo que los objetos marcados con el mismo serán considerados como de origen desconocido a efectos del contraste de garantía.»
    [RD:1988:197 art. 41] «No se podrán considerar reparaciones aquellas que comporten la destrucción total o parcial de las marcas de los punzones obligatorios, o conlleven un aumento o sustitución de los materiales que forman la pieza.» «deberán punzonarse de nuevo con la marca del fabricante y ser sometidos a nuevo contraste con el punzón de garantía» -/
def newMarksNeeded (marksDestroyed materialAddedOrReplaced : Bool) : Bool := marksDestroyed || materialAddedOrReplaced

/-- Articles without a mark of origin may be hallmarked, and so sold, only in these cases.
    [RD:1988:197 art. 14] «Cuando procedan de casas de empeño o casas de compraventa o Montes de Piedad.» «Cuando hayan de ser objeto de subasta y no tengan la consideración de antigüedad.» «Cuando procedan de comiso y sean presentados como tales por el Ministerio de Economía y Hacienda.» «Cuando hayan de ser objeto de tráfico entre particulares y el vendedor pueda acreditar fehacientemente su propiedad.» «dicho tráfico como clandestino, a menos que vengan punzonados con el contraste de garantía» -/
inductive Unknown where
  | pawnOrSecondHandHouse | auction (antique : Bool) | confiscated | betweenPrivatePersons (ownershipProved : Bool) | other
  deriving DecidableEq, Repr

def Unknown.canBeHallmarked : Unknown → Bool
  | .pawnOrSecondHandHouse | .confiscated => true
  | .auction antique => !antique
  | .betweenPrivatePersons proved => proved
  | .other => false

/-- The buyer who asks is told the standard, the maker and the laboratory. [RD:1988:197 art. 59] «facilitar a los compradores cuanta información soliciten acerca de aquellos, especialmente: la «ley» oficial de la aleación, la identidad del fabricante y, en su caso, el laboratorio oficial responsable de la marca del contraste de garantía» -/
inductive JewellerTells where
  | standard | maker | laboratory
  deriving DecidableEq, Repr

/-! ### Trade in used jewellery -/

/-- Who keeps the police book: every business that passes on used articles of precious metal, whatever the deal, also jewellers who take them in exchange or on commission.
    [RD:1988:197 art. 87] «quienes se dediquen al comercio de objetos usados de oro, plata o platino, con o sin piedras preciosas o perlas finas»
    [RD:1988:197 art. 88] «todas las que constituyan transferencia de objetos usados, en cuya composición entren metales preciosos, cualquiera que sea la forma de la operación»
    [RD:1988:197 art. 89] «Respecto de los objetos de la naturaleza indicada que reciban los titulares de los establecimientos con encargo de venta» «Respecto a los objetos usados de metales preciosos que puedan adquirir los establecimientos de joyería o platería a cambio de otros efectos» -/
inductive UsedDeal where
  | purchase | pledgeLoan | commissionOrAuction | exchange
  deriving DecidableEq, Repr

/-- What each entry of the book holds. [RD:1988:197 art. 91] «Fecha de la operación.» «Nombre y apellidos, domicilio y número del documento nacional de identidad del interesado o interesados.» «Clase y peso de metal del objeto de que se trate, y si contiene piedras preciosas, el peso en quilates.» «Reseña de los contrastes oficiales, si los hubiere.» «Precio abonado.» «Fecha de enajenación del objeto u objetos.» «podrán emplearse registros informáticos que incluyan los datos anteriores, debidamente controlados, y de los que se conserve la pertinente constancia escrita» -/
inductive EntryItem where
  | date | person | metalAndWeight | hallmarks | price | pawnTicket | dateOfDisposal
  deriving DecidableEq, Repr

/-- First day on which the shop may sell, melt or otherwise dispose of an article: it is kept for fifteen days from the day the copy of the entry was handed to the police, not from the purchase. Earlier only with express leave of the police; a public pawn office (*Monte de Piedad*) may give a pledge back to its owner at any time. Reading adopted: the days are working days of administrative procedure, since the text does not say calendar days.
    [RD:1988:197 art. 92] «deberán entregar semanalmente en la Jefatura Superior o Comisaría de Policía correspondiente»
    [RD:1988:197 art. 93] «quedan obligados a conservar en su poder los objetos adquiridos o recibidos, durante un plazo de quince días a contar desde la fecha de presentación de la fotocopia de los folios o del Parte o listado informático de la operación respectiva; y en ningún caso podrán disponer de dichos objetos, dentro de dicho plazo, salvo que la dependencia policial correspondiente permita expresamente la disponibilidad de las piezas» «No obstante, los Montes de Piedad podrán reintegrar en cualquier momento a sus titulares los objetos que hubieran recibido en garantía de los préstamos concedidos.» -/
def freeToDispose (p : Place) (handedToPolice today : Date) (policeLeave returnOfPledgeByMonte : Bool) : Bool :=
  policeLeave || returnOfPledgeByMonte || decide (adminDaysExpiry p handedToPolice 15 < today)

/-- Melting down needs a notice seven days before as well. [RD:1988:197 art. 96] «requerirán la previa comunicación, con siete días de anticipación, a la Jefatura Superior o Comisaría de Policía correspondiente» -/
def meltingAllowed (p : Place) (handedToPolice noticeOfMelting today : Date) (policeLeave : Bool) : Bool :=
  freeToDispose p handedToPolice today policeLeave false && decide (adminDaysExpiry p noticeOfMelting 7 ≤ today)

/-- Handed in on Friday 6 February 2026: free from Saturday 28 February on, whatever the day of the purchase. -/
theorem fifteen_working_days :
    freeToDispose .plain ⟨2026, 2, 6⟩ ⟨2026, 2, 27⟩ false false = false ∧ freeToDispose .plain ⟨2026, 2, 6⟩ ⟨2026, 2, 28⟩ false false = true := by decide

/-- A dealer may not buy what is broken beyond recognition, and must have what he resells hallmarked first; the book is kept five years after its last use.
    [RD:1988:197 art. 90] «no podrán adquirir objetos de metales preciosos fracturados, machacados o en estado físico tal que su identificación resulte imposible por las deformaciones a que hayan sido sometidos» «si se destinasen de nuevo para su venta o cambio al público, deberán someterlos, previamente, al contraste de garantía»
    [RD:1988:197 art. 99] «durante un periodo de cinco años, a contar desde la fecha en que finalice la utilización de cada uno de ellos» -/
def dealerMayBuy (recognisable : Bool) : Bool := recognisable

def bookKeptUntil (lastUse : Date) : Date := lastUse.addYears 5

/-! ### Fines -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

inductive Offence where
  | noSeparationInShop | praisingWords | missingInformationToBuyer | soldWithoutHallmark | policeBookMissing | forgedHallmark | solderAsFilling | makerStatesFineness
  deriving DecidableEq, Repr

/-- [L:1985:17 art. 17] «La falta de separación en los comercios entre objetos de metales preciosos y los de baja aleación o los recubiertos con metales preciosos.» «El uso de expresiones que adjetiven el nombre de los metales preciosos, al margen de las autorizadas en esta Ley.» «así como las omisiones de la información debida al consumidor» «La comercialización en el interior del país de objetos de metales preciosos sin los contrastes establecidos en la presente Ley.» «La omisión de la documentación o de la comunicación de datos e informaciones y el incumplimiento de los requisitos exigidos por razones de seguridad ciudadana.» «La falsificación de punzones de garantía.» «El uso abusivo de soldaduras o su empleo como relleno.» «El marcado con expresión de «leyes» cuya determinación corresponde a los punzones de garantía.» -/
def Offence.gravity : Offence → Gravity
  | .noSeparationInShop | .praisingWords | .missingInformationToBuyer | .makerStatesFineness => .minor
  | .soldWithoutHallmark | .policeBookMissing => .serious
  | .forgedHallmark | .solderAsFilling => .verySerious

/-- Highest fine in cents; from the serious class on up to five times the value of the goods.
    [L:1985:17 art. 17] «Estas infracciones se castigarán con sanciones hasta 3.005,06 euros.» «Estas infracciones se castigarán con sanciones hasta 15.025,3 euros, pudiendo rebasar dicha cantidad hasta alcanzar el quíntuplo del valor de los productos objeto de la infracción.» «Estas infracciones se castigarán con sanciones hasta 601.012,1 euros, pudiendo rebasar dicha cantidad hasta alcanzar el quíntuplo del valor de los productos objeto de la infracción.» -/
def Gravity.ceiling (g : Gravity) (goods : NatCents) : NatCents :=
  match g with
  | .minor => 300506
  | .serious => max 1502530 (5 * goods)
  | .verySerious => max 60101210 (5 * goods)

/-- Once five times the goods passes the fixed ceiling of the gravest class (goods of more than 120 202 euros), serious and very serious breaches have the same ceiling. -/
theorem ceilings_meet_for_valuable_goods (goods : Nat) (h : 60101210 ≤ 5 * goods) : Gravity.serious.ceiling goods = Gravity.verySerious.ceiling goods := by
  show max 1502530 (5 * goods) = max 60101210 (5 * goods)
  rw [Nat.max_eq_right (by omega), Nat.max_eq_right h]

/-- Limitation: three years for the breach, four for the sanction, whatever the gravity. The act names no first day; reading adopted: the day of the breach. [L:1985:17 art. 18] «Las infracciones administrativas previstas en la presente Ley prescriben a los tres años y las sanciones correspondientes impuestas en virtud de resolución firme, a los cuatro años.» -/
def breachExpires (committed : Date) : Date := committed.addYears 3

/-! ## Textiles -/

/-- Goods outside the decree: exported beyond the Union, in transit under customs control, handed free of charge to homeworkers or subcontractors to be worked on, imported for inward processing.
    [RD:1987:928 art. 1] «Destinados a la exportación a países no miembros de la Comunidad Económica Europea, sin perjuicio de las normas, que en relación con el comercio exterior de estos productos, pudieran establecerse.» «Introducidos en el país en régimen de tránsito, bajo control aduanero.» «Cuando se entreguen a título no oneroso para su manufactura a trabajadores a domicilio o a Empresas independientes que trabajen subcontratadas.» «Los productos importados de países no miembros de la Comunidad Económica Europea y destinados a tráfico de perfeccionamiento activo.» -/
def textileRulesApply (exportedOutsideUnion inTransit handedForWorking inwardProcessing : Bool) : Bool :=
  !exportedOutsideUnion && !inTransit && !handedForWorking && !inwardProcessing

/-- Fibres of a product with their shares, in hundredths of one per cent of the weight. A product counts as textile from eighty per cent of fibres. [RD:1987:928 art. 2] «Los productos cuyo peso esté constituido, al menos en un 80 por 100, por fibras textiles.» -/
def isTextile (fibreShare : Nat) : Bool := decide (8000 ≤ fibreShare)

/-- "Pure", "all", "100 %": one fibre only, with two per cent of others (five if carded) when technically justified and not added as a rule.
    [RD:1987:928 art. 4] «Sólo se permite el uso de las calificaciones «100 por 100», «puro», «todo», seguidas de la denominación de una fibra, para designar productos textiles compuestos exclusivamente por dicha fibra. Queda prohibida cualquier otra expresión equivalente.» «se tolerará una cantidad de otras fibras hasta un total de 2 por 100 del peso del producto textil si está justificada por motivos técnicos y no resulta de una adición sistemática. Esa tolerancia se elevará al 5 por 100 para los productos textiles obtenidos por el proceso de cardado.» -/
def pureAllowed (otherFibres : Nat) (technicalNotSystematic carded : Bool) : Bool :=
  otherFibres == 0 || (technicalNotSystematic && decide (otherFibres ≤ if carded then 500 else 200))

/-- Virgin wool: wool never before in a finished product and not damaged. In a mixture: all its wool is such, at least a quarter of the weight, with only one other fibre if blended before spinning; and the full composition is shown. Alone: impurities up to 0,3 per cent, also if carded. (In the analysis the quarter has the general tolerance of three points.)
    [RD:1987:928 art. 4] «cuando se compongan exclusivamente de la citada fibra, y no haya sido incorporada nunca a un producto acabado y no haya sufrido operaciones de hilatura o enfieltrado, excepto las requeridas por la fabricación del producto, ni un tratamiento o utilización que haya dañado a la fibra» «La cantidad de esta lana con relación al peso total de la mezcla no sea inferior al 25 por 100.» «En caso de mezcla íntima, la lana sólo se mezclará con una única fibra.» «la indicación de la composición porcentual completa será obligatoria» «se limitará al 0,3 por 100 de impurezas fibrosas para los productos calificados de lana virgen o lana de esquilado, incluso para los productos de lana obtenidos por el ciclo del cardado» -/
def virginWoolInMixtureAllowed (allWoolVirgin : Bool) (woolShare : Nat) (intimateBlend : Bool) (otherFibreKinds : Nat) (fullCompositionShown : Bool) : Bool :=
  allWoolVirgin && decide (2500 ≤ woolShare) && (!intimateBlend || otherFibreKinds == 1) && fullCompositionShown

def virginWoolAloneAllowed (allWoolVirgin : Bool) (impurities : Nat) : Bool := allWoolVirgin && decide (impurities ≤ 30)

/-- Carded pure wool may hold five per cent of other fibres, carded virgin wool a third of one per cent. -/
theorem virgin_wool_is_stricter : pureAllowed 500 true true = true ∧ virginWoolAloneAllowed true 500 = false ∧ virginWoolAloneAllowed true 30 = true := by decide

/-- How a mixture is named: from eighty-five per cent of one fibre its name alone with the share (or "85 % at least"), below it at least the two largest with their shares and the others by name.
    [RD:1987:928 art. 4] «Todo producto textil compuesto por dos o más fibras, en el que una de ellas represente el 85 por 100 del peso total, como mínimo» «Por el nombre de la fibra y la indicación de «85 por 100 mínimo».» «Por la composición porcentual completa del producto, ordenada de mayor a menor.» «serán designados por la denominación y el porcentaje del peso de al menos, las dos fibras con porcentajes mayores, seguidos de la enumeración de las denominaciones de las demás fibras que componen el producto, en orden decreciente» «podrá ser designado por la expresión «otras fibras», seguida de su porcentaje global» «En el caso de especificar la denominación de una fibra que formara parte en menos del 10 por 100 de la composición de un producto, deberá expresarse la composición porcentual completa.» -/
def singleNameAllowed (largest : Nat) : Bool := decide (8500 ≤ largest)

/-- Whoever boasts of a trace of cashmere must show the whole composition: a fibre under ten per cent that is named calls for all the shares. Where one fibre makes eighty-five per cent, the only form that names a second one at all is the full composition. `sharesOfNamedFibres`: all fibres named, the largest included. -/
def fullCompositionNeeded (sharesOfNamedFibres : List Nat) (largest : Nat) : Bool :=
  if singleNameAllowed largest then decide (1 < sharesOfNamedFibres.length) else sharesOfNamedFibres.any (fun s => decide (s < 1000))

theorem trace_of_cashmere :
    fullCompositionNeeded [6000, 3500, 500] 6000 = true ∧ fullCompositionNeeded [6000, 3000, 1000] 6000 = false ∧
    fullCompositionNeeded [9500, 500] 9500 = true ∧ fullCompositionNeeded [9500] 9500 = false := by decide

/-- Tolerance of three points between label and analysis for goods for the final consumer. [RD:1987:928 art. 5] «Una tolerancia de fabricación del 3 por 100 en relación con el peso total de las fibras especificadas en la etiqueta, entre los porcentajes de fibras indicadas y los que resulten del análisis.» -/
def shareWithinTolerance (label analysis : Nat) : Bool := decide (label ≤ analysis + 300) && decide (analysis ≤ label + 300)

/-- A word, mark or picture that calls up a fibre needs eighty-five per cent of it. [RD:1987:928 art. 10] «Se prohíbe expresamente el empleo de toda inscripción, marca, diseño o cualquier mención que pueda evocar la idea de una fibra textil determinada, cuando el producto no contenga una proporción de dicha fibra igual o superior al 85 por 100 en peso, con excepción de lo regulado en la presente disposición.» -/
def evocationAllowed (shareOfFibre : Nat) : Bool := decide (8500 ≤ shareOfFibre)

/-- A blend of ninety per cent viscose may not be sold under a silk worm, however fine it is; and "silk" is for silk only. [RD:1987:928 art. 4] «se aplicará exclusivamente a lo definido en el anexo I, no pudiendo utilizarse tal denominación para designar la forma o presentación en filamento o hilo continuo de cualquier otra fibra» -/
theorem evocation_same_threshold_as_single_name (s : Nat) : evocationAllowed s = singleNameAllowed s := rfl

/-- Parts of different composition are labelled apart, unless a part is under thirty per cent of the weight; the main linings always. If every part is under thirty, the composition of the whole is shown.
    [RD:1987:928 art. 6] «irá provisto de una etiqueta que indique el contenido en fibras de cada una de las partes. Este etiquetado no será obligatorio para las partes que representen menos del 30 por 100 del peso total del producto, a excepción de los forros princiales. Cuando todas las partes representen menos del 30 por 100 se indicará la composición global del artículo textil.» «el comerciante será responsable del producto y, por tanto, de todas las infracciones en que aquél pueda incurrir» «deberán figurar obligatoriamente, al menos, en la lengua española oficial del Estado» -/
def partLabelNeeded (share : Nat) (mainLining : Bool) : Bool := mainLining || decide (3000 ≤ share)

def wholeCompositionInstead (sharesOfParts : List Nat) : Bool := sharesOfParts.all (fun s => decide (s < 3000))

/-- No garment escapes: if no part (linings apart) needs its own label, the whole does. -/
theorem some_composition_is_shown (parts : List Nat) (h : parts.any (fun s => partLabelNeeded s false) = false) : wholeCompositionInstead parts = true := by
  simp [partLabelNeeded, wholeCompositionInstead] at *
  exact h

/-- Who answers for the label: the shop that sells under its own mark takes the place of the maker. -/
def shopAnswersForLabel (soldUnderShopsOwnMark : Bool) : Bool := soldUnderShopsOwnMark

/-! ## Shoes -/

/-- Number of materials shown for each of the three parts (upper; lining and sock; sole): the one that makes eighty per cent, else the two main ones.
    [RD:1995:1718 art. 5] «que sea mayoritario, al menos, en el 80 por ciento, medido en superficie, del empeine, del forro y la plantilla del calzado y en el 80 por ciento, al menos, del volumen de la suela. Si ningún material representa como mínimo el 80 por ciento, se facilitará la información sobre los dos materiales principales que compongan el calzado.» «el etiquetado consistirá en proveer de las indicaciones prescritas a uno al menos, de los artículos de calzado de cada par» -/
def materialsShown (largestShare : Nat) : Nat := if 8000 ≤ largestShare then 1 else 2

/-- Shoes outside the decree. [RD:1995:1718 art. 3] «El calzado de ocasión, usado.» «El calzado de protección, que entra en el ámbito de aplicación del Real Decreto 1407/1992» «El calzado que entra en el ámbito de aplicación del Real Decreto 1406/1989, de 10 de noviembre, por el que se imponen limitaciones a la comercialización y al uso de ciertas sustancias y preparados peligrosos.» «El calzado que tenga características de juguete.» -/
def shoeRulesApply (used protective dangerousSubstanceRules toy : Bool) : Bool := !used && !protective && !dangerousSubstanceRules && !toy

/-- The retailer answers that the label is there and fits the shoe; the maker or his legal representative, or who first put it on the Spanish market, that the label is supplied and right.
    [RD:1995:1718 art. 7] «El fabricante o su representante legal responderán tanto de facilitar la etiqueta como de la exactitud de la información contenida en la misma. Cuando ni el fabricante ni su representante legal estén establecidos en España, esta obligación recaerá en el responsable de su primera puesta en el mercado español.»
    [RD:1995:1718 art. 8] «El detallista será responsable de la presencia del etiquetado sobre el calzado que venda, así como de que se corresponda con lo establecido en el presente Real Decreto.» -/
inductive ShoeDuty where
  | labelPresentInShop | labelFitsShoe | labelSupplied | labelTrue
  deriving DecidableEq, Repr

inductive ShoeFirm where
  | retailer | makerOrRepresentative | firstOnSpanishMarket
  deriving DecidableEq, Repr

def ShoeDuty.owedBy (makerOrRepresentativeInSpain : Bool) : ShoeDuty → ShoeFirm
  | .labelPresentInShop | .labelFitsShoe => .retailer
  | .labelSupplied | .labelTrue => if makerOrRepresentativeInSpain then .makerOrRepresentative else .firstOnSpanishMarket

/-! ## Crystal glass -/

/-- Names of the annex (lead crystal and the like) only for glass with the values of the annex, which are an input. A firm or trade mark that holds such a word must be followed at once by the right name or the true nature of the product, in very visible letters.
    [RD:1988:168 art. 2] «Está prohibido utilizar en el comercio las denominaciones que figuran en la columna (b) del anexo I para designar productos que no posean las características especificadas en las columnas (d) a (g) incluidas en el anexo mencionado.»
    [RD:1988:168 art. 3] «Cuando la marca de fábrica, la razón social de una Empresa o cualquier otra inscripción lleven incluidas, bien sea con carácter principal, o como adjetivo o raíz, una denominación prevista en las columnas (b) y (c) del anexo I» «La indicación de la naturaleza exacta del producto, cuando éste no posea las características» -/
def crystalUseLawful (usedAsProductName onlyInFirmOrMark hasValuesOfAnnex trueNatureBeside : Bool) : Bool :=
  if usedAsProductName then hasValuesOfAnnex else !onlyInFirmOrMark || trueNatureBeside

/-- A firm called after crystal may sell plain glass, if it says so beside its name. -/
theorem firm_named_after_crystal : crystalUseLawful false true false true = true ∧ crystalUseLawful false true false false = false ∧ crystalUseLawful true false false true = false := by decide

/-! ## Industrial products in general -/

/-- Not for cosmetics, medicines, food, craft products, art and antiques, nor where a rule for the product exists. [RD:1988:1468 art. 3] «Cosméticos y productos sanitarios.» «Productos farmacéuticos.» «Productos alimenticios.» «Los productos considerados como obras de arte o antigüedades.» «Todos aquellos productos industriales que tengan normativa específica en esta materia.» «Productos artesanos.» -/
def generalLabelRulesApply (excludedKind hasOwnRules : Bool) : Bool := !excludedKind && !hasOwnRules

/-- What the label holds, where the product calls for it.
    [RD:1988:1468 art. 7] «Nombre o denominación usual o comercial del producto, que será aquel por el que sea conocido con el fin de que pueda identificarse plenamente su naturaleza, distinguiéndole de aquellos con los que se pueda confundir salvo para los productos que razonablemente sean identificables.» «Este dato debe hacerse figurar en la etiqueta cuando la aptitud para el consumo o utilización del producto dependa de los materiales empleados en su fabricación» «Plazo recomendado para su uso o consumo, cuando se trate de productos que por el transcurso del tiempo pierdan alguna de sus cualidades.» «Contenido neto del producto, expresado en unidades de masa o volumen, cuando se trate de productos susceptibles de ser usados en fracciones o el número de unidades en su caso.» «Lote de fabricación, cuando el proceso de elaboración se realice en series identificables» «Potencia máxima, tensión de alimentación y consumo energético en el caso de productos que utilicen energía eléctrica para su normal funcionamiento.» «en el caso de que dicha información sea necesaria para el uso correcto y seguro del producto» «Se indicará el nombre o la razón social o la denominación del fabricante o del envasador o transformador o de un vendedor, establecidos en la Comunidad Económica Europea y, en todo caso, su domicilio.» «en el caso de que su omisión pudiera inducir a error al consumidor, en cuanto el verdadero origen o procedencia del producto. Los productos importados de terceros países no firmantes del Acuerdo de Ginebra sobre obstáculos técnicos al comercio de 12 de abril de 1979, deberán hacer constar en su etiquetado el país de origen.»
    [RD:1988:1468 art. 6] «No dejarán lugar a dudas respecto de la verdadera naturaleza del producto.» «Advertirán de la peligrosidad que tiene el producto o sus partes integrantes, cuando de su utilización pudieran resultar riesgos previsibles.» -/
structure ProductLabel where
  nameOrObvious : Bool
  firmWithAddress : Bool
  safetyInstructionsNeeded : Bool
  safetyInstructionsGiven : Bool
  /-- Silence on the origin could mislead, or the goods come from a third state that has not signed the Geneva agreement on technical obstacles to trade. -/
  originDue : Bool
  originGiven : Bool
  /-- Every other item that this product calls for is there: composition, time for use, net content or number, lot, power, voltage and consumption, fuel. -/
  otherDueItemsGiven : Bool
  /-- [RD:1988:1468 art. 8] «Todas las inscripciones a las que se ha hecho referencia deberán figurar, al menos, en castellano, lengua española oficial del Estado.» -/
  inSpanish : Bool
  deriving DecidableEq, Repr

def ProductLabel.ok (l : ProductLabel) : Bool :=
  l.nameOrObvious && l.firmWithAddress && (!l.safetyInstructionsNeeded || l.safetyInstructionsGiven) && (!l.originDue || l.originGiven) && l.otherDueItemsGiven && l.inSpanish

/-- Goods from a member state, or from a state that signed the Geneva agreement of 1979, and lawfully sold there, are presumed to comply, but only if their information is in Spanish and does not mislead: the language is not waived. [RD:1988:1468 art. 2] «Los productos procedentes de un Estado miembro de la Comunidad Económica Europea o firmante del Acuerdo de Ginebra sobre obstáculos técnicos al comercio de 12 de abril de 1979, legalmente comercializados en éste, se presumirá satisfacer las exigencias en materia de etiquetado del presente Reglamento, si su etiqueta o presentación asegura una información suficiente al consumidor en castellano y no le induce a error» -/
def presumedCompliant (lawfulInMemberOrSignatoryState sufficientInSpanish misleading : Bool) : Bool := lawfulInMemberOrSignatoryState && sufficientInSpanish && !misleading

theorem no_label_without_spanish (l : ProductLabel) (h : l.inSpanish = false) (m : Bool) : l.ok = false ∧ presumedCompliant true false m = false := by
  simp [ProductLabel.ok, h, presumedCompliant]

end SpanishLaw.Business.ProductNames
