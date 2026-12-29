import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Deposit

Keeping a thing for another: duties of the depositary, return, things of hotel guests, judicial deposit, commercial deposit and general warehouses.

COVERS CC 1758-1789
COVERS CCOM 193-198, 303-310
COVERS L:2000:1 627, 628
LEFT OUT CC 1764, 1765: details of the enrichment of a person with support measures
LEFT OUT CC 1772, 1773: several depositors, depositor who later gets support
LEFT OUT CC 1782: law that imposes the deposit
LEFT OUT CCOM 308: acts to preserve the rights of securities
LEFT OUT L:2000:1 627: removal by the court
LEFT OUT L:2000:1 628: advances, costs and pay of a warehouse
-/

namespace SpanishLaw.Civil.Deposit

open SpanishLaw.Core

/-! ## The contract -/

/-- A thing left with someone. -/
structure Setting where
  movable : Bool
  handedOver : Bool
  /-- He may use the thing, by proved permission. -/
  mayUse : Bool
  fungible : Bool
  deriving DecidableEq, Repr

inductive Kind where
  | deposit
  /-- Money or other fungible things that he may use: a loan. -/
  | loan
  /-- Another thing that he may use: a loan for use. -/
  | loanForUse
  /-- No contract of this title. -/
  | none
  deriving DecidableEq, Repr

/-- [CC art. 1759] «El depósito puede constituirse judicial o extrajudicialmente.» [CC art. 1758] «Se constituye el depósito desde que uno recibe la cosa ajena con la obligación de guardarla y de restituirla.» [CC art. 1761] «Sólo pueden ser objeto del depósito las cosas muebles.»
    In commerce too: [CCOM art. 305] «El depósito quedará constituido mediante la entrega al depositario de la cosa que constituya su objeto.»
    [CC art. 1768] «Cuando el depositario tiene permiso para servirse o usar de la cosa depositada, el contrato pierde el concepto de depósito y se convierte en préstamo o comodato. El permiso no se presume, debiendo probarse su existencia.» -/
def Setting.kind (s : Setting) : Kind :=
  if !s.movable || !s.handedOver then .none
  else if s.mayUse then (if s.fungible then .loan else .loanForUse) else .deposit

/-- Money that the keeper may spend is no deposit, whatever the paper calls it. -/
theorem money_that_may_be_spent : (⟨true, true, true, true⟩ : Setting).kind = .loan ∧ (⟨true, true, false, true⟩ : Setting).kind = .deposit := by decide

/-- Whether the depositary can ask for pay when nothing was said. [CC art. 1760] «El depósito es un contrato gratuito, salvo pacto en contrario.»
    [CCOM art. 304] «El depositario tendrá derecho a exigir retribución por el depósito, a no mediar pacto expreso en contrario.» -/
def paid (commercial : Bool) (agreement : Option Bool) : Bool := agreement.getD commercial

/-- Silence means "for nothing" at home and "for pay" in trade. -/
theorem silence_reads_twice : paid false none = false ∧ paid true none = true := ⟨rfl, rfl⟩

/-- Whether a deposit is commercial. [CCOM art. 303] «Para que el depósito sea mercantil se requiere: 1.º Que el depositario, al menos, sea comerciante. 2.º Que las cosas depositadas sean objeto de comercio. 3.º Que el depósito constituya por sí una operación mercantil o se
    haga como causa o a consecuencia de operaciones mercantiles.» -/
def isCommercial (depositaryMerchant thingsOfCommerce commercialOperation : Bool) : Bool := depositaryMerchant && thingsOfCommerce && commercialOperation

/-! ## Return -/

/-- Whether the depositor gets the thing on demand on day `on`. An agreed time binds the depositary, not him.
    [CC art. 1775] «El depósito debe ser restituido al depositante cuando lo reclame, aunque en el contrato se haya fijado un plazo o tiempo determinado para la devolución. Esta disposición no tendrá lugar cuando judicialmente haya sido embargado el depósito en poder del
    depositario, o se haya notificado a éste la oposición de un tercero a la restitución o traslación de la cosa depositada.»
    [CC art. 1780] «El depositario puede retener en prenda la cosa depositada hasta el completo pago de lo que se le deba por razón del depósito.» -/
def mustReturn (_agreedUntil : Option Date) (_on : Date) (attached thirdOpposes : Bool) (owedForDeposit : NatCents) : Bool :=
  !attached && !thirdOpposes && decide (owedForDeposit = 0)

/-- The agreed time never helps the keeper. -/
theorem term_is_for_the_depositor (t : Option Date) (d : Date) : mustReturn t d false false 0 = true := by simp [mustReturn]

/-- Whether the keeper may give the thing back before the time. [CC art. 1776] «El depositario que tenga justos motivos para no conservar el depósito podrá, aun antes del término designado, restituirlo al depositante; y, si éste lo resiste, podrá obtener del Juez su
    consignación.» -/
def mayGiveBackEarly (termOver justReasons : Bool) : Bool := termOver || justReasons

/-- What the depositary does with a thing that he finds to be stolen, on day `on`; `told`: day on which he told the true owner.
    [CC art. 1771] «El depositario no puede exigir que el depositante pruebe ser propietario de la cosa depositada. Sin embargo, si llega a descubrir que la cosa ha sido hurtada y quién es su verdadero dueño, debe hacer saber a éste el depósito. Si el dueño, a pesar de esto, no
    reclama en el término de un mes, quedará libre de toda responsabilidad el depositario, devolviendo la cosa depositada a aquel de quien la recibió.» -/
inductive StolenStep where
  | tellTheOwner | wait | freeIfReturnedToDepositor | ownerClaims
  deriving DecidableEq, Repr

def stolenThing (told claimed : Option Date) (on : Date) : StolenStep :=
  match told with
  | none => .tellTheOwner
  | some t =>
    if claimed.any (fun c => decide (c ≤ civilExpiry t (.months 1))) then .ownerClaims
    else if on ≤ civilExpiry t (.months 1) then .wait else .freeIfReturnedToDepositor

theorem stolen_example :
    stolenThing (some ⟨2026, 3, 2⟩) none ⟨2026, 4, 2⟩ = .wait ∧ stolenThing (some ⟨2026, 3, 2⟩) none ⟨2026, 4, 3⟩ = .freeIfReturnedToDepositor := by decide

/-- Place of return, and who pays the way there. [CC art. 1774] «Cuando al hacerse el depósito se designó lugar para la devolución, el depositario debe llevar a él la cosa depositada; pero los gastos que ocasione la traslación serán de cargo del depositante. No habiéndose
    designado lugar para la devolución, deberá ésta hacerse en el que se halle la cosa depositada, aunque no sea el mismo en que se hizo el depósito, con tal que no haya intervenido malicia de parte del depositario.» -/
inductive ReturnPlace where
  | agreedPlace | whereTheThingIs
  deriving DecidableEq, Repr

def returnPlace (placeAgreed : Bool) : ReturnPlace := if placeAgreed then .agreedPlace else .whereTheThingIs

/-- What the depositor owes: expenses and all harm from the thing, even without a price. [CC art. 1779] «El depositante está obligado a reembolsar al depositario los gastos que haya hecho para la conservación de la cosa depositada y a indemnizarle de todos los perjuicios que se
    le hayan seguido del depósito.» -/
def depositorOwes (preservation harm fee : NatCents) : NatCents := preservation + harm + fee

/-- What the depositary must give back: [CC art. 1770] «La cosa depositada será devuelta con todos sus productos y accesiones.» If he lost it by force majeure, what he got in its place: [CC art. 1777] «El depositario que por fuerza mayor hubiese perdido la cosa depositada y
    recibido otra en su lugar, estará obligado a entregar ésta al depositante.» His heir who sold it in good faith owes only the price: [CC art. 1778] «sólo está obligado a restituir el precio que hubiese recibido o a ceder sus acciones contra el comprador en el caso de que el
    precio no se le haya pagado» For an heir in bad faith the article gives no rule; the value is read from its "only". -/
def heirOwes (inGoodFaith : Bool) (priceReceived value : NatCents) : NatCents := if inGoodFaith then priceReceived else value

/-- Liability of the depositary. [CC art. 1767] «El depositario no puede servirse de la cosa depositada sin permiso expreso del depositante. En caso contrario, responderá de los daños y perjuicios.»
    [CC art. 1766] «Su responsabilidad, en cuanto a la guarda y la pérdida de la cosa, se regirá por lo dispuesto en el título I de este libro.» That title presumes his fault in every loss:
    [CC art. 1183] «Siempre que la cosa se hubiese perdido en poder del deudor, se presumirá que la pérdida ocurrió por su culpa y no por caso fortuito, salvo prueba en contrario, y sin perjuicio de lo dispuesto en el artículo 1.096.»
    A keeper in delay answers for chance too (art. 1096); not modelled here. A broken seal is presumed to be his fault too: [CC art. 1769] «Se presume la culpa en el depositario, salvo la prueba en contrario.» -/
structure Harm where
  provedFault : Bool
  /-- The thing was lost in his hands. -/
  lost : Bool
  usedWithoutLeave : Bool
  /-- Given closed and sealed, and found forced. -/
  sealForced : Bool
  provedNoFault : Bool
  deriving DecidableEq, Repr

def Harm.depositaryPays (h : Harm) : Bool := h.provedFault || h.usedWithoutLeave || ((h.lost || h.sealForced) && !h.provedNoFault)

/-- With a forced seal the depositor need prove no fault, and his word on the value counts.
    [CC art. 1769] «En cuanto al valor de lo depositado, cuando la fuerza sea imputable al depositario, se estará a la declaración del depositante, a no resultar prueba en contrario.» -/
theorem forced_seal :
    (⟨false, false, false, true, false⟩ : Harm).depositaryPays = true ∧ (⟨false, false, false, true, true⟩ : Harm).depositaryPays = false := by decide

/-- For a loss the keeper must clear himself; for mere damage the depositor must prove the fault. -/
theorem loss_and_damage :
    (⟨false, true, false, false, false⟩ : Harm).depositaryPays = true ∧ (⟨false, false, false, false, false⟩ : Harm).depositaryPays = false := by decide

/-- Whether a minor who received the thing must answer for it; his own deposit with an adult binds the adult in full.
    [CC art. 1765] «Si el depósito ha sido hecho en un menor, el depositante solo tendrá acción para reivindicar la cosa depositada mientras exista en poder del depositario, o a que este le abone la cantidad en que se hubiese enriquecido con la cosa o con el precio.»
    [CC art. 1764] «El depósito hecho por un menor o por persona con discapacidad sin contar con la medida de apoyo prevista vinculará al depositario a todas las obligaciones que nacen del contrato de depósito.» -/
def minorOwes (enrichment : NatCents) : NatCents := enrichment

/-! ## Necessary deposit, hotels -/

/-- How the thing came to the keeper. -/
inductive Occasion where
  | byWill | legalDuty | calamity | hotelGuest | courtOrder
  deriving DecidableEq, Repr

/-- Whether the deposit is "necessary", not chosen. [CC art. 1762] «El depósito extrajudicial es necesario o voluntario.» [CC art. 1763] «Depósito voluntario es aquel en que se hace la entrega por la voluntad del depositante.»
    [CC art. 1781] «Es necesario el depósito: 1.º Cuando se hace en cumplimiento de una obligación legal. 2.º Cuando tiene lugar con ocasión de alguna calamidad, como incendio, ruina, saqueo, naufragio u otras semejantes.»
    [CC art. 1783] «Se reputa también depósito necesario el de los efectos introducidos por los viajeros en las fondas y mesones.» `none`: judicial, which is neither. -/
def Occasion.necessary : Occasion → Option Bool
  | .byWill => some false
  | .legalDuty | .calamity | .hotelGuest => some true
  | .courtOrder => none

/-- What happened to the things of a guest. -/
inductive Loss where
  | byStaff | byStranger | armedRobbery | otherForceMajeure
  deriving DecidableEq, Repr

/-- Whether the hotel pays. [CC art. 1783] «Los fondistas o mesoneros responden de ellos como tales depositarios, con tal que se hubiese dado conocimiento a los mismos, o a sus dependientes, de los efectos introducidos en su casa, y que los viajeros, por su parte, observen las
    prevenciones que dichos posaderos o sus sustitutos les hubiesen hecho sobre cuidado y vigilancia de los efectos.»
    [CC art. 1784] «La responsabilidad a que se refiere el artículo anterior comprende los daños hechos en los efectos de los viajeros, tanto por los criados o dependientes de los fondistas o mesoneros como por los extraños; pero no los que provengan de robo a mano armada, o sean
    ocasionados por otro suceso de fuerza mayor.» -/
def hotelPays (hotelTold guestFollowedWarnings : Bool) (l : Loss) : Bool :=
  hotelTold && guestFollowedWarnings &&
    match l with
    | .byStaff | .byStranger => true
    | .armedRobbery | .otherForceMajeure => false

/-- A thief who comes unseen costs the hotel the suitcase, one with a gun does not. -/
theorem gun_frees_the_hotel : hotelPays true true .byStranger = true ∧ hotelPays true true .armedRobbery = false := by decide

/-- The guest who told nobody of the jewels has no claim under these articles. -/
theorem untold_jewels (g : Bool) (l : Loss) : hotelPays false g l = false := by simp [hotelPays]

/-! ## Judicial deposit -/

/-- What can be deposited: an agreed deposit takes movables only, a judicial one land too. [CC art. 1786] «El secuestro puede tener por objeto así los bienes muebles como los inmuebles.»
    [CC art. 1785] «El depósito judicial o secuestro tiene lugar cuando se decreta el embargo o el aseguramiento de bienes litigiosos.» -/
def mayBeDeposited (judicial movable : Bool) : Bool := judicial || movable

/-- When the judicial depositary is free. [CC art. 1787] «El depositario de los bienes u objetos secuestrados no puede quedar libre de su encargo hasta que se termine la controversia que lo motivó, a no ser que el Juez lo ordenare por consentir en ello todos los interesados o por
    otra causa legítima.» He keeps the things at the court's disposal: [L:2000:1 art. 627] «El depositario judicial estará obligado a conservar los bienes con la debida diligencia a disposición del Tribunal» and he owes [CC art. 1788] «todas las obligaciones de un buen padre de
    familia» [CC art. 1789] «En lo que no se hallare dispuesto en este Código, el secuestro judicial se regirá por las disposiciones de la Ley de Enjuiciamiento Civil.» -/
def judicialDepositaryFree (disputeOver courtReleases : Bool) : Bool := disputeOver || courtReleases

/-- Until a depositary is named, the debtor answers as one without having accepted, and so does a third person who holds the goods and knows of the attachment.
    [L:2000:1 art. 627] «Hasta que se nombre depositario y se le entreguen los bienes, las obligaciones y responsabilidades derivadas del depósito incumbirán, sin necesidad de previa aceptación ni requerimiento, al ejecutado y, si conocieran el embargo, a los administradores,
    representantes o encargados o al tercero en cuyo poder se encontraron los bienes.» -/
def interimDepositary (isDebtor holdsTheGoods knowsOfAttachment : Bool) : Bool := isDebtor || (holdsTheGoods && knowsOfAttachment)

/-- Who gets expenses back: a depositary who is neither creditor, nor debtor, nor the third person who had the thing.
    [L:2000:1 art. 628] «Si el depositario fuera persona distinta del ejecutante, del ejecutado y del tercero poseedor del bien mueble objeto del depósito tendrá derecho al reembolso de los gastos ocasionados por el transporte, conservación, custodia, exhibición y administración
    de los bienes» «pudiendo acordarse por el Letrado de la Administración de Justicia encargado de la ejecución, mediante diligencia de ordenación, el adelanto de alguna cantidad por el ejecutante, sin perjuicio de su derecho al reintegro en concepto de costas.» -/
def expensesRefunded (isCreditor isDebtor isThirdHolder : Bool) : Bool := !isCreditor && !isDebtor && !isThirdHolder

/-! ## Commercial deposit -/

/-- Deposit of money in commerce: coins named one by one or sealed, or a mere sum. -/
inductive MoneyDeposit where
  | specifiedOrSealed | sumOnly
  deriving DecidableEq, Repr

/-- Whether the depositary bears a loss of the money. [CCOM art. 307] «Los riesgos de dichos depósitos correrán a cargo del depositario, siendo de cuenta del mismo los daños que sufrieren, a no probar que ocurrieron por fuerza mayor o caso fortuito insuperable. Cuando los
    depósitos de numerario se constituyeren sin especificación de monedas o sin cerrar o sellar, el depositario responderá de su conservación y riesgos en los términos establecidos por el párrafo segundo del artículo 306.»
    [CCOM art. 306] «En la conservación del depósito responderá el depositario de los menoscabos, daños y perjuicios que las cosas depositadas sufrieren por su malicia o negligencia»
    Reading adopted: for a loss his fault is presumed in the second case too, by the general law that fills the gaps of the commercial code (art. 50): [CC art. 1183] «se presumirá que la
    pérdida ocurrió por su culpa y no por caso fortuito, salvo prueba en contrario». -/
def depositaryBearsMoneyLoss (m : MoneyDeposit) (provedCare provedForceMajeure : Bool) : Bool :=
  match m with
  | .specifiedOrSealed => !provedForceMajeure
  | .sumOnly => !provedCare && !provedForceMajeure

/-- The sealed envelope is better protected than the open sum: for the first the merchant must prove force majeure, for the second it is enough that he took due care. This holds only for a true deposit; money that he may use is a loan and always at his risk. -/
theorem sealed_is_safer (m : MoneyDeposit) : depositaryBearsMoneyLoss .specifiedOrSealed true false = true ∧ depositaryBearsMoneyLoss .sumOnly true false = false ∧
    depositaryBearsMoneyLoss m false false = true := by cases m <;> decide

/-- Harm that comes from the nature of the thing (fruit that rots) is his too if he did not act and give notice at once.
    [CCOM art. 306] «y también de los que provengan de la naturaleza o vicio de las cosas, si en estos casos no hizo por su parte lo necesario para evitarlos o remediarlos dando aviso de ellos además al depositante inmediatamente que se manifestaren» -/
def bearsNaturalDecay (didWhatWasNeeded gaveNoticeAtOnce : Bool) : Bool := !(didWhatWasNeeded && gaveNoticeAtOnce)

/-- With consent to dispose of the things the contract becomes another. [CCOM art. 309] «Siempre que con asentimiento del depositante dispusiere el depositario de las cosas que fueren objeto de depósito, ya para sí o sus negocios, ya para operaciones que aquél le encomendare, cesarán
    los derechos y obligaciones propios del depositante y depositario y se observarán las reglas y disposiciones aplicables al préstamo mercantil, a la comisión o al contrato que en sustitución del depósito hubieren celebrado.» -/
def depositRulesStillApply (disposesWithConsent : Bool) : Bool := !disposesWithConsent

/-- Rules on a deposit with a bank, a warehouse or a company, in the order in which they are asked. -/
inductive Source where
  | ownStatutes | commercialCode | generalLaw
  deriving DecidableEq, Repr

/-- [CCOM art. 310] «No obstante lo dispuesto en los artículos anteriores, los depósitos verificados en los bancos, en los almacenes generales, en las sociedades de crédito o en otras cualesquiera compañías, se regirán, en primer lugar, por los estatutos de las mismas; en segundo, por
    las prescripciones de este Código, y últimamente, por las reglas del Derecho común, que son aplicables a todos los depósitos.» -/
def sourcesInOrder (withCompany : Bool) : List Source := if withCompany then [.ownStatutes, .commercialCode, .generalLaw] else [.commercialCode, .generalLaw]

/-- FINDING: by the words of 1885 the statutes of the depositary itself come before the Code. Later laws on banks, payments and consumers stand above this order and are not named in it. -/
theorem depositary_writes_the_first_rule : (sourcesInOrder true).head? = some .ownStatutes := rfl

/-! ## General warehouses -/

/-- A claim against the holder of a warehouse receipt (*resguardo*). -/
inductive ReceiptClaim where
  /-- Against the depositor or an earlier holder, for whatever reason. -/
  | againstPredecessor
  /-- For carriage, storage and preservation of these goods. -/
  | carriageOrStorage
  deriving DecidableEq, Repr

/-- Whether the holder must bear it. [CCOM art. 195] «El poseedor de los resguardos tendrá pleno dominio sobre los efectos depositados en los almacenes de la compañía y estará exento de responsabilidad por las reclamaciones que se dirijan contra el depositante, los endosantes o
    poseedores anteriores, salvo si procedieren del transporte, almacenaje y conservación de las mercancías.»
    [CCOM art. 194] «serán negociables, se transferirán por endoso, cesión u otro cualquier título traslativo de dominio, según que sean nominativos o al portador, y tendrán la fuerza y el valor del conocimiento mercantil» -/
def holderBears : ReceiptClaim → Bool
  | .againstPredecessor => false
  | .carriageOrStorage => true

/-- The unpaid pledgee of a receipt has the goods sold at a public auction without a court. [CCOM art. 196] «El acreedor que, teniendo legítimamente en prenda un resguardo, no fuere pagado el día del vencimiento de su crédito, podrá requerir a la compañía para que enajene los efectos
    depositados, en cantidad bastante para el pago, y tendrá preferencia sobre los demás débitos del depositante, excepto los expresados en el artículo anterior, que gozarán de prelación.»
    [CCOM art. 197] «sin necesidad de decreto judicial, en subasta pública anunciada previamente»
    Result: what the storage and carriage get, and what the pledgee gets. -/
def shareProceeds (proceeds storage pledged : NatCents) : NatCents × NatCents := (min proceeds storage, min (proceeds - storage) pledged)

/-- Storage is served first, and no more is given out than came in. -/
theorem storage_first (p s d : NatCents) : (p ≤ s → (shareProceeds p s d).2 = 0) ∧ (shareProceeds p s d).1 + (shareProceeds p s d).2 ≤ p := by
  unfold shareProceeds; unfold NatCents at *; simp only
  constructor
  · intro h; omega
  · omega

/-- The company answers as a paid depositary, always: [CCOM art. 198] «Las compañías de almacenes generales de depósito serán en todo caso responsables de la identidad y conservación de los efectos depositados, a ley de depósito retribuido.» What it does is in
    [CCOM art. 193] «El depósito, conservación y custodia de los frutos y mercaderías que se les encomienden.» -/
def warehouseAnswers (goodsExchangedOrSpoiled _priceAgreed : Bool) : Bool := goodsExchangedOrSpoiled

theorem free_storage_is_no_excuse (g : Bool) : warehouseAnswers g false = warehouseAnswers g true := rfl

end SpanishLaw.Civil.Deposit
