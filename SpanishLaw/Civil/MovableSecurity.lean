import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Mortgage of movables and pledge that stays with the debtor

*Hipoteca mobiliaria* and *prenda sin desplazamiento*: which goods admit which of the two, form and registry, duties of the debtor, causes of early
maturity, notarial sale. Text: Ley of 16 December 1954.

COVERS BOE-A-1954-15448 1-66
COVERS BOE-A-1954-15448 86-95
COVERS BOE-A-1954-15448 da-1, da-3
LEFT OUT BOE-A-1954-15448 7, 15: security for current accounts and for negotiable titles follows the Ley Hipotecaria
LEFT OUT BOE-A-1954-15448 10: rank among creditors; the articles of the Civil Code on preference are not read here
LEFT OUT BOE-A-1954-15448 13, 14, 24, 35, 40, 43, 47, 57: contents of the deed
LEFT OUT BOE-A-1954-15448 18: judicial control of the goods after a loss of value
LEFT OUT BOE-A-1954-15448 23, 25, 26, 28, 30-33, 89, 90: relations with the landlord of the business premises, under rules on leases that have since been replaced
LEFT OUT BOE-A-1954-15448 34, 37, 41, 44, 49, 50, 56, 59, 61, 63: details of vehicles, aircraft, machines, author's rights, custody and inspection
LEFT OUT BOE-A-1954-15448 87, 88: registry, deposits, deed of award and causes of suspension; terms and prices are modelled
LEFT OUT BOE-A-1954-15448 91, 94: seizure of a mortgaged vehicle; other actions of the creditor against a debtor who keeps the goods
LEFT OUT BOE-A-1954-15448 95: auction of a harvest is put off until it is brought in
-/

namespace SpanishLaw.Civil.MovableSecurity

open SpanishLaw.Core

/-! ## Which goods, which security -/

/-- Goods in co-ownership, or split between usufructuary and bare owner. [BOE-A-1954-15448 art. 1] «Si tales bienes estuvieren en proindivisión o
    pertenecieren en usufructo y en nuda propiedad a distintos titulares, sólo podrán hipotecarse o pignorarse en su totalidad y mediante el
    consentimiento de todos los partícipes.» -/
def sharedGoodsChargeable (chargedWhole allConsent : Bool) : Bool := chargedWhole && allConsent

inductive Goods where
  | business
  /-- Cars and other motor vehicles, tractors, privately owned trams and railway wagons. -/
  | vehicle
  | aircraft
  /-- Machines fixed in and serving an industry entered in the industrial or mining census in the name of the grantor. -/
  | industrialMachinery
  /-- Registered rights that can be sold and have a money content. -/
  | intellectualProperty
  /-- Industrialised components for buildings, made in a controlled place and assembled on site. -/
  | buildingComponents
  /-- Crops, separated fruits, animals and their products, machines and tools of a farm, forest or livestock holding, pledged by its holder. No
      companion animals: art. 1864 of the Civil Code, in `Civil/Security.lean`. -/
  | farmGoods
  /-- Other machines and movables that can be identified by marks of their own. -/
  | identifiableMovable
  | storedMerchandise
  /-- Objects of artistic or historic value, in a collection or alone. -/
  | artCollection
  /-- Rights from administrative contracts, licences, concessions or subsidies; `assignable`: law or title allows their sale. -/
  | administrativeRight (assignable : Bool)
  /-- Claims, future ones too; `financialInstrument`: represented by securities or a financial instrument. -/
  | claim (financialInstrument : Bool)
  | mortgageRight
  deriving DecidableEq, Repr

/-- Whether they can be mortgaged. The sixth number stands in the text since 8 October 2026, by a decree-law of that month.
    [BOE-A-1954-15448 art. 12] «Únicamente podrán ser hipotecados: Primero. Los establecimientos mercantiles. Segundo. Los automóviles y otros
    vehículos de motor, así como los tranvías y vagones de ferrocarril, de propiedad particular. Tercero. Las aeronaves. Cuarto. La maquinaria
    industrial. Quinto. La propiedad intelectual y la industrial. Sexto. El conjunto de componentes industrializados destinados a la construcción
    industrializada de edificios, fabricados en entorno controlado para su posterior transporte, recepción, montaje y ensamblaje en obra. No
    podrá hipotecarse el derecho real de hipoteca mobiliaria ni los bienes comprendidos en los artículos cincuenta y dos, cincuenta y tres y
    cincuenta y cuatro.»
    [BOE-A-1954-15448 art. 42] «Dicha industria deberá figurar anotada en el censo industrial o minero a nombre del hipotecante.»
    [BOE-A-1954-15448 art. 45] «No son susceptibles de hipoteca mobiliaria los derechos de propiedad industrial registrables pero no registrados,
    los derechos personalísimos, carentes de contenido patrimonial o no enajenables»
    [BOE-A-1954-15448 art. 46] «No son susceptibles de hipoteca mobiliaria los derechos de propiedad intelectual registrables pero no registrados
    así como los derechos personalísimos tales como el llamado derecho moral de autor, los no enajenables» -/
def Goods.mortgageable : Goods → Bool
  | .business | .vehicle | .aircraft | .industrialMachinery | .intellectualProperty | .buildingComponents => true
  | _ => false

/-- Whether they can be pledged while the debtor keeps them.
    [BOE-A-1954-15448 art. 52] «Podrán constituir prenda sin desplazamiento los titulares legítimos de explotaciones agrícolas, forestales y
    pecuarias sobre los siguientes bienes: Primero. Los frutos pendientes y las cosechas esperadas dentro del año agrícola en que se celebre el
    contrato.»
    [BOE-A-1954-15448 art. 53] «Primero. Las máquinas y demás bienes muebles identificables por características propias, como marca y número de
    fabricación, modelo y otras análogas, que no reúnan los requisitos exigidos en el artículo cuarenta y dos. Segundo. Las mercaderías y
    materias primas almacenadas.»
    [BOE-A-1954-15448 art. 54] «las colecciones de objetos de valor artístico e histórico» «siempre que la Ley o el correspondiente título de
    constitución autoricen su enajenación a un tercero.» «Los derechos de crédito, incluso los créditos futuros, siempre que no estén
    representados por valores y no tengan la consideración de instrumentos financieros a los efectos de lo previsto en el Real Decreto Ley
    5/2005»
    [BOE-A-1954-15448 art. 2] «prenda sin desplazamiento sobre el mismo derecho de hipoteca o prenda» -/
def Goods.pledgeable : Goods → Bool
  | .farmGoods | .identifiableMovable | .storedMerchandise | .artCollection | .mortgageRight => true
  | .administrativeRight assignable => assignable
  | .claim instrument => !instrument
  | _ => false

/-- Whether a charge that already lies on the goods stands in the way of a pledge. `ordinary`: the new pledge is one with possession.
    [BOE-A-1954-15448 art. 55] «No podrá constituirse prenda sin desplazamiento sobre los bienes expresados en el artículo doce o que por pacto
    hubieren sido hipotecados con arreglo al artículo ciento once de la Ley Hipotecaria. Tampoco podrá constituirse prenda ordinaria sobre
    bienes que se hallen pignorados con arreglo a esta Ley.» -/
def blockedByEarlierCharge (ordinary mortgagedWithLandByPact pledgedUnderThisAct : Bool) : Bool :=
  if ordinary then pledgedUnderThisAct else mortgagedWithLandByPact

/-- Goods already pledged under this act can be pledged again under it (art. 2), but not by handing them over. -/
theorem second_pledge_only_of_the_same_kind : blockedByEarlierCharge false false true = false ∧ blockedByEarlierCharge true false true = true := by
  decide

/-- No goods admit both, as art. 55 wants. -/
theorem never_both (g : Goods) : (g.mortgageable && g.pledgeable) = false := by
  cases g with
  | administrativeRight a => cases a <;> rfl
  | claim a => cases a <;> rfl
  | _ => rfl

/-- FINDING: art. 2 lets a movable mortgage be set up on a right of mortgage, art. 12 forbids it for the right of movable mortgage. What is left
    of the permission is not said.
    [BOE-A-1954-15448 art. 2] «También podrá constituirse hipoteca mobiliaria o prenda sin desplazamiento sobre el mismo derecho de hipoteca o
    prenda» -/
theorem right_of_mortgage_is_no_object : Goods.mortgageRight.mortgageable = false := rfl

/-- Whether goods already charged can be charged again. [BOE-A-1954-15448 art. 2] «Carecerá de eficacia el pacto de no volver a hipotecar o
    pignorar los bienes ya hipotecados o pignorados» «sobre bienes embargados o cuyo precio de adquisición no se hallare íntegramente
    satisfecho.» «El presente apartado carecerá de efectos retroactivos.» The wording is that of 9 December 2007.
    Reading adopted: the day of the second charge decides, not that of the pact against it. -/
def secondChargeAllowed (chargedAgainOn : Date) : Option Bool := if (⟨2007, 12, 9⟩ : Date) ≤ chargedAgainOn then some true else none

/-! ## Form and registry -/

inductive Kind where
  | mortgage
  | pledge
  deriving DecidableEq, Repr

inductive Form where
  | publicDeed
  /-- A *póliza* certified by the public officer whom the article names. -/
  | certifiedPolicy
  | privateWriting
  deriving DecidableEq, Repr

/-- Whether the creditor has the rights of this act. `bankOperation`: it is a banking operation or a case of art. 93 of the Code of Commerce.
    [BOE-A-1954-15448 art. 3] «La hipoteca mobiliaria y la prenda sin desplazamiento se constituirán en escritura pública. No obstante, la prenda
    sin desplazamiento podrá también constituirse mediante póliza intervenida por Agente de Cambio y Bolsa o Corredor de Comercio colegiado,
    cuando se trate de operaciones bancarias o se refiera a cualquiera de los supuestos comprendidos en el artículo noventa y tres del Código de
    Comercio.» «La falta de inscripción de la hipoteca o de la prenda en el Registro privará al acreedor hipotecario o pignoraticio de los
    derechos que, respectivamente, les concede esta Ley. La inscripción no convalida los actos y contratos que sean nulos con arreglo a las
    Leyes.» -/
def effective (k : Kind) (f : Form) (bankOperation registered : Bool) : Bool :=
  registered && match f with
    | .publicDeed => true
    | .certifiedPolicy => k == .pledge && bankOperation
    | .privateWriting => false

theorem registry_is_needed (k : Kind) (f : Form) (b : Bool) : effective k f b false = false := rfl

/-- A mortgage of movables never rests on a certified policy, not even for a bank. -/
theorem policy_only_for_pledge (b r : Bool) : effective .mortgage .certifiedPolicy b r = false := by cases b <;> cases r <;> rfl

/-- Assignment of the secured claim. The notice to the debtor is by notarial act in every case.
    [BOE-A-1954-15448 art. 8] «podrá enajenarse o cederse en todo o en parte por escritura, en todo caso, con los requisitos y efectos de los
    artículos ciento cuarenta y nueve y ciento cincuenta y uno de la Ley Hipotecaria. El crédito garantizado con prenda sin desplazamiento y
    formalizado en póliza intervenida por Agente de Cambio y Bolsa o Corredor colegiado, podrá enajenarse o cederse total o parcialmente por
    documento intervenido también por Agente o Corredor. La notificación al deudor deberá ser hecha en todos los casos por acta notarial» -/
def assignmentFormOk (madeBy assignedBy : Form) : Bool :=
  assignedBy == .publicDeed || (madeBy == .certifiedPolicy && assignedBy == .certifiedPolicy)

/-! ## What it covers -/

/-- Interest secured where a third person would suffer: `past` years, the latest first, and the part due of the running one.
    [BOE-A-1954-15448 art. 9] «Salvo pacto expreso, la hipoteca mobiliaria y la prenda sin desplazamiento, en garantía de una obligación que
    devengue intereses, asegurará, en perjuicio de tercero, además del principal, los intereses de los dos últimos años y la parte vencida de la
    anualidad corriente.» A pact may say otherwise; the article sets no longest time. Whether the five years of the Ley Hipotecaria apply through
    [BOE-A-1954-15448 art. da-3] «En el caso de insuficiencia de los preceptos de esta Ley se aplicarán subsidiariamente los de la legislación
    hipotecaria» is not decided here. -/
def interestSecuredWithoutPact (past : List NatCents) (current : NatCents) : NatCents := (past.take 2).sum + current

/-- What the mortgage of a business includes.
    [BOE-A-1954-15448 art. 20] «La hipoteca comprenderá, necesariamente, el derecho de arrendamiento sobre el local si lo tuviere el hipotecante»
    «Asimismo comprenderá las instalaciones fijas o permanentes siempre que pertenezcan al titular del establecimiento.»
    [BOE-A-1954-15448 art. 21] «También comprenderá la hipoteca, si no se estableciere otra cosa, los siguientes bienes»
    [BOE-A-1954-15448 art. 22] «La hipoteca se extenderá, mediante pacto, a las mercaderías y materias primas destinadas a la explotación propia
    del establecimiento cuando concurrieran los dos primeros requisitos exigidos en el párrafo último del artículo anterior.» -/
inductive Part where
  | lease
  | fixedInstallations
  | tradeNameAndIndustrialRights
  | machinesAndFurniture
  | merchandise
  deriving DecidableEq, Repr

inductive Clause where
  | silent
  | includes
  | excludes
  deriving DecidableEq, Repr

/-- `paid`: the price has been paid; `lasting`: the goods serve the business for good. [BOE-A-1954-15448 art. 21] «Que sean de la propiedad del
    titular del establecimiento; que su precio de adquisición esté pagado, y que se hallen destinados de modo permanente a satisfacer las
    necesidades de la explotación mercantil o industrial.» -/
def Part.covered (c : Clause) (owned paid lasting : Bool) : Part → Bool
  | .lease => true
  | .fixedInstallations => owned
  | .tradeNameAndIndustrialRights | .machinesAndFurniture => c != .excludes && owned && paid && lasting
  | .merchandise => c == .includes && owned && paid

/-- Stock is in only by pact, machines are out only by pact; the lease cannot be left out. -/
theorem silent_deed : Part.merchandise.covered .silent true true true = false ∧ Part.machinesAndFurniture.covered .silent true true true = true ∧
    Part.lease.covered .excludes false false false = true := by decide

/-- The holder must own the premises or rent them with the right to transfer the lease.
    [BOE-A-1954-15448 art. 19] «Para que puedan ser hipotecados los establecimientos mercantiles deberán estar instalados en local de negocio del
    que, el titular, sea dueño o arrendatario, con facultad de traspasar.» -/
def businessMortgageable (ownsPremises rents mayTransferLease : Bool) : Bool := ownsPremises || (rents && mayTransferLease)

/-- Compensation for the goods is covered. [BOE-A-1954-15448 art. 5] «si el siniestro o hecho que los motiva acaeciere después de la constitución
    de la hipoteca o prenda.» -/
def compensationCovered (constituted event : Date) : Bool := decide (constituted < event)

/-- An aircraft under construction: [BOE-A-1954-15448 art. 38] «podrá hipotecarse cuando se hubiere invertido un tercio de la cantidad total
    presupuestaria.» Parts of a finished one: [BOE-A-1954-15448 art. 39] «La hipoteca comprenderá, salvo pacto en contrario, la célula, motores,
    hélices, aparatos de radio y navegación» -/
def unfinishedAircraftOk (invested budget : NatCents) : Bool := decide (budget ≤ 3 * invested)

/-- A mortgaged work: whether its translation or adaptation is charged too.
    [BOE-A-1954-15448 art. 46] «A menos que otra cosa se pacte en el contrato, la garantía sobre la obra original no se extiende a las
    traducciones y adaptaciones» -/
def coversTranslations (agreed : Bool) : Bool := agreed

/-! ## What the debtor may not do -/

/-- Acts that need the consent of the creditor. -/
inductive Act where
  | sellGoods
  /-- Merchandise of a mortgaged business sold in the course of trade; `stockKept`: the stock stays at the agreed quantity and value. -/
  | sellStock (stockKept : Bool)
  | takeVehicleAbroad
  | movePledgedGoods
  /-- `film`: partial assignment of a film for some regions after the matching part of the debt was cancelled. -/
  | assignIntellectualRight (film : Bool)
  | useNormally
  | repayPledgeEarly
  | chargeAgain
  deriving DecidableEq, Repr

/-- [BOE-A-1954-15448 art. 4] «El deudor no podrá enajenar los bienes hipotecados o dados en prenda sin el consentimiento del acreedor.»
    [BOE-A-1954-15448 art. 22] «Quedarán a salvo los derechos del comprador, de conformidad con el artículo ochenta y cinco del Código de
    Comercio, pero el deudor viene obligado a tener en el establecimiento mercaderías o materias primas en cantidad y valor igual o superior al
    que se haya determinado en la escritura de hipoteca»
    [BOE-A-1954-15448 art. 37] «no podrán salir del territorio nacional sin consentimiento del acreedor.»
    [BOE-A-1954-15448 art. 60] «Los bienes pignorados no se podrán trasladar del lugar en que se encuentren, según la escritura o póliza, sin
    consentimiento del acreedor.»
    [BOE-A-1954-15448 art. 48] «El titular no podrá renunciar a su derecho ni ceder su uso o explotación, total o parcial, sin consentimiento del
    acreedor. Exceptúase el titular de una película cinematográfica»
    [BOE-A-1954-15448 art. 58] «El deudor podrá devolver al acreedor, en cualquier tiempo, el importe del principal, con los intereses devengados
    hasta el día.»
    [BOE-A-1954-15448 art. 59] «no obstante su derecho a usar de los mismos sin menoscabo de su valor.» -/
def Act.needsConsent : Act → Bool
  | .sellGoods | .takeVehicleAbroad | .movePledgedGoods => true
  | .sellStock kept => !kept
  | .assignIntellectualRight film => !film
  | .useNormally | .repayPledgeEarly | .chargeAgain => false

/-- Selling needs consent, a further charge on the same goods does not. -/
theorem charge_is_freer_than_sale : Act.sellGoods.needsConsent = true ∧ Act.chargeAgain.needsConsent = false := by decide

/-- Insurance of a mortgaged vehicle. [BOE-A-1954-15448 art. 36] «Los vehículos hipotecados deberán ser asegurados contra los riesgos de robo,
    hurto, extravío, sustracción o menoscabo, por una cantidad igual o superior al importe total de la responsabilidad hipotecaria.» -/
def vehicleInsuranceOk (insured mortgageLiability : NatCents) : Bool := decide (mortgageLiability ≤ insured)

/-! ## Early maturity -/

inductive Cause where
  /-- Premium of the insurance unpaid. -/
  | insurancePremiumUnpaid
  /-- Business: another trade than before; `allowedByPact`. -/
  | tradeChanged (allowedByPact : Bool)
  /-- Business: rent, social and tax charges unpaid, or the trade not carried on or a harmful event not reported. -/
  | dutiesNeglected
  | goodsSoldWithoutConsent
  | leaseEnded
  /-- Business: the stock lost `lost` of `value` and the debtor did not replace it. -/
  | stockFell (lost value : NatCents)
  /-- Six months since the notarial notice of the order to demolish the building. -/
  | demolition (noticeOn : Date)
  /-- Machines: misuse, or inspection refused. -/
  | machineMisused
  /-- Industrial property: fee unpaid. -/
  | feeUnpaid
  /-- Patent not worked for so many months, trade mark not used for so many years; `pactOtherwise`. -/
  | patentIdle (months : Nat) (pactOtherwise : Bool)
  | markIdle (years : Nat) (pactOtherwise : Bool)
  | pledgedGoodsAbandoned
  | causeInDeed
  deriving DecidableEq, Repr

/-- Whether the creditor may treat the debt as due.
    [BOE-A-1954-15448 art. 6] «La falta de pago de la prima de seguro de los bienes hipotecados o pignorados, cuando proceda su aseguramiento,
    facultará al acreedor para dar por vencida la obligación o para abonar su importe»
    [BOE-A-1954-15448 art. 29] «Primera. Modificación de la clase de comercio o industria del establecimiento hipotecado, si no se pactare otra
    cosa.» «Tercera. Enajenación por el deudor, sin consentimiento del acreedor, de alguno de los bienes hipotecados, excepto las mercaderías, de
    conformidad con el artículo veintidós.» «Séptima. El transcurso de seis meses desde la notificación notarial por el arrendador de la
    resolución gubernativa que acuerde la demolición del inmueble. Octava. La disminución en un veinticinco por ciento del valor de las
    mercaderías o materias primas hipotecadas, si el deudor no las repusiere, de conformidad con el artículo veintidós. Novena. Cualquiera otra
    causa especialmente fijada por la Ley o estipulada en la escritura de hipoteca al efecto de dar por vencida la obligación.»
    [BOE-A-1954-15448 art. 27] «El hipotecante está obligado a continuar el comercio o industria en el establecimiento hipotecado con arreglo a
    los usos del comercio y a participar al acreedor, dentro de los ocho días, cualquier acto o novedad dañosa.»
    [BOE-A-1954-15448 art. 44] «El mal uso o la resistencia del deudor a la inspección de la cosa por el acreedor o persona que éste designe,
    conferirá al acreedor derecho a dar por vencida la obligación hipotecaria.»
    [BOE-A-1954-15448 art. 51] «Primero. Por falta de pago del canon correspondiente. Segundo. Por falta de explotación de la patente en un
    período superior a seis meses, o por falta de uso de las marcas durante cuatro años consecutivos, a no ser que se hubiere estipulado otra
    cosa.»
    [BOE-A-1954-15448 art. 64] «En caso de abandono de los bienes pignorados, se entenderá vencida la obligación»
    Not modelled: loans to consumers and on homes, where other acts limit early maturity. -/
def Cause.allowsAcceleration (today : Date) : Cause → Bool
  | .tradeChanged allowed => !allowed
  | .stockFell lost value => decide (value * 25 ≤ lost * 100)
  | .demolition n => decide (civilExpiry n (.months 6) < today)
  | .patentIdle m p => !p && decide (6 < m)
  | .markIdle y p => !p && decide (4 ≤ y)
  | _ => true

/-- A quarter of the stock is the threshold; six idle months are not enough for a patent, four idle years are for a mark. -/
theorem thresholds (t : Date) :
    (Cause.stockFell (euros 25000) (euros 100000)).allowsAcceleration t = true ∧ (Cause.stockFell (euros 24999) (euros 100000)).allowsAcceleration t = false ∧
    (Cause.patentIdle 6 false).allowsAcceleration t = false ∧ (Cause.markIdle 4 false).allowsAcceleration t = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Term for the report of a harmful event. The days of this act are working days.
    [BOE-A-1954-15448 art. da-1] «En los plazos de días señalados en esta Ley se computarán solamente los hábiles.»
    Reading adopted: working days are those of the administrative calendar (`Place.adminDay`); the act does not define them. -/
def reportBy (p : Place) (event : Date) : Date := adminDaysExpiry p event 8

/-- What the creditor can ask when the debtor misuses pledged goods: [BOE-A-1954-15448 art. 62] «el acreedor podrá exigir la devolución de la
    cantidad adecuada o la inmediata venta de la prenda, sin perjuicio de las responsabilidades que procedieren.» A mortgagor owes care too:
    [BOE-A-1954-15448 art. 17] «El hipotecante conservará los bienes hipotecados, principales y accesorios, con la diligencia de un buen padre de
    familia» and the goods answer in any hands: [BOE-A-1954-15448 art. 16] «cualquiera que sea su poseedor» -/
def pledgeSaleForMisuse (misuse dutyBroken : Bool) : Bool := misuse || dutyBroken

/-- The creditor buys the pledged goods for his claim when the debtor, with his consent, is about to sell them for less than the claim.
    [BOE-A-1954-15448 art. 65] «tendrá el último derecho preferente para adquirirlos por dación en pago, siempre que el precio convenido para esa
    proyectada venta fuere inferior al total importe del crédito, y quedará subsistente por la diferencia.» The result is what remains owed;
    `none`: he has no such right. -/
def preferentialPurchase (price claim : NatCents) : Option NatCents := if price < claim then some (claim - price) else none

/-- Claims paid before the pledge. [BOE-A-1954-15448 art. 66] «No obstante lo establecido en el párrafo primero del artículo 10, serán
    satisfechos con prelación al crédito pignoraticio: 1.º Los créditos debidamente justificados por semillas, gastos de cultivo y recolección de
    las cosechas o frutos. 2.º Los de alquileres o rentas de los últimos doce meses de la finca en que se produjeren, almacenaren o depositaren
    los bienes pignorados.» «En caso de concurso, se estará a lo dispuesto en la Ley Concursal.» -/
inductive Rival where
  | seedsAndHarvest
  /-- Rent of the land where the goods grew or are stored; months since it fell due. -/
  | rent (monthsAgo : Nat)
  | other
  deriving DecidableEq, Repr

/-- `none`: the debtor is in insolvency proceedings, and the insolvency act decides. `some false`: this article gives the rival no priority. -/
def Rival.beforePledge (insolvency : Bool) (r : Rival) : Option Bool :=
  if insolvency then none else some (match r with
    | .seedsAndHarvest => true
    | .rent m => decide (m ≤ 12)
    | .other => false)

/-! ## Limitation -/

/-- Last day of the action on the goods. [BOE-A-1954-15448 art. 11] «La acción hipotecaria y la pignoraticia prescribirán a los tres años,
    contados desde que puedan ser legalmente ejercitadas.» -/
def actionEnds (exercisable : Date) : Date := civilExpiry exercisable (.years 3)

/-- FINDING: the security on movables dies before the debt, that on land long after it. From the same day the action on a mortgaged car lasts
    three years, the personal action five, the action on mortgaged land twenty.
    [CC art. 1964] «1. La acción hipotecaria prescribe a los veinte años. 2. Las acciones personales que no tengan plazo especial prescriben a
    los cinco años desde que pueda exigirse el cumplimiento de la obligación.» -/
theorem movable_security_ends_before_debt :
    actionEnds ⟨2026, 3, 1⟩ < civilExpiry ⟨2026, 3, 1⟩ (.years 5) ∧ civilExpiry ⟨2026, 3, 1⟩ (.years 5) < civilExpiry ⟨2026, 3, 1⟩ (.years 20) := by decide

/-! ## Notarial sale -/

/-- What the deed of a mortgage must say for the sale out of court to be open. `priceForNotary`, `priceForCourt`: the value set for each of the
    two procedures. A pledge is sold as the Civil Code provides instead (art. 94).
    [BOE-A-1954-15448 art. 86] «Que en la escritura de constitución de la hipoteca se designe por el deudor, o por el hipotecante no deudor, en su
    caso, un mandatario que le represente, en su día, en la venta de los bienes hipotecarios. Este mandatario podrá ser el propio acreedor.»
    «Que asimismo se haga constar el precio en el que los interesados tasan los bienes. El tipo de subasta pactado no podrá ser distinto del que
    se fije, en su caso, para el procedimiento judicial.» «Que se fije por el deudor, o hipotecante no deudor en su caso, un domicilio para
    requerimientos y notificaciones.» -/
def notarialSaleOpen (agentNamed domicileFixed : Bool) (priceForNotary priceForCourt : Option NatCents) : Bool :=
  agentNamed && domicileFixed && match priceForNotary, priceForCourt with
    | none, _ => false
    | some _, none => true
    | some p, some q => p == q

/-- Two different values, or none, close the way to the notary. -/
theorem one_value_for_both (a d : Bool) (p q : NatCents) (h : p ≠ q) : notarialSaleOpen a d (some p) (some q) = false := by
  simp [notarialSaleOpen, h]

/-- Last day to pay or to hand over the goods after the demand of the notary.
    [BOE-A-1954-15448 art. 87] «Los requeridos, dentro de los cinco días siguientes al del requerimiento, deberán pagar o entregar la posesión
    material de los bienes hipotecados al acreedor o mandatario»
    [BOE-A-1954-15448 art. 94] «El requerido, dentro de los tres días siguientes, deberá pagar o entregar la posesión de los bienes pignorados al
    acreedor o a la persona que éste haya designado al efecto» -/
def payBy (p : Place) (k : Kind) (demanded : Date) : Date :=
  adminDaysExpiry p demanded (match k with | .mortgage => 5 | .pledge => 3)

/-- A demand of Friday 4 December 2026: five working days end on Monday 14 December, since the constitution day falls on a Sunday and the eighth
    is a holiday. -/
theorem demand_example : payBy .plain .mortgage ⟨2026, 12, 4⟩ = ⟨2026, 12, 14⟩ ∧ payBy .plain .pledge ⟨2026, 12, 4⟩ = ⟨2026, 12, 10⟩ := by decide

/-- If the debtor does not hand the goods over, the notary stops and the creditor has to go to court.
    [BOE-A-1954-15448 art. 94] «Cuando el deudor incumpliera la obligación de entregar la posesión de los bienes, el Notario no seguirá adelante
    su actuación, y el acreedor podrá, para hacer efectivo su crédito, acudir a cualquiera de los procedimientos judiciales»
    [BOE-A-1954-15448 art. 87] «el Notario no seguirá adelante con el procedimiento de venta si así lo solicitare el acreedor, quien podrá
    también, para hacer efectivo su crédito, acudir a cualquiera de los procedimientos judiciales» -/
def notaryGoesOn (k : Kind) (handedOver creditorAsksToStop : Bool) : Bool :=
  handedOver || (k == .mortgage && !creditorAsksToStop)

/-- State of the single auction of mortgaged goods. -/
structure Auction where
  /-- Value in the deed, at which the auction starts. -/
  value : NatCents
  claim : NatCents
  bestBid : Option NatCents
  deriving DecidableEq, Repr

/-- The best bid wins at once. [BOE-A-1954-15448 art. 87] «si se presentaran posturas por un importe igual o superior al 70 por ciento del valor
    por el que el bien hubiera salido a subasta, se entenderá adjudicada la finca a quien presente la mejor postura.» -/
def Auction.winsAtOnce (a : Auction) : Bool := match a.bestBid with
  | none => false
  | some b => decide (a.value * 70 ≤ b * 100)

/-- Offer by the person whom the debtor brings within ten days. [BOE-A-1954-15448 art. 87] «ofreciendo cantidad igual o superior al 70 por ciento
    del valor de tasación o que, aun inferior a dicho importe, resulte suficiente para lograr la completa satisfacción del derecho del acreedor.» -/
def Auction.broughtBidderOk (a : Auction) (offer : NatCents) : Bool := decide (a.value * 70 ≤ offer * 100) || decide (a.claim ≤ offer)

/-- Whether the creditor can take the goods for the price `p`: after a bid below 70 per cent, or when nobody bid.
    [BOE-A-1954-15448 art. 87] «el acreedor podrá pedir, dentro del término de cinco días, la adjudicación del bien o bienes por el 70 por ciento
    del valor en que hubiera salido a subasta, o por la cantidad que se le deba por todos los conceptos, siempre que dicha cantidad sea superior
    al 60 por ciento del valor de tasación y a la mejor postura.» «Si en la subasta no hubiere ningún postor podrá el acreedor, en el plazo de
    diez días, pedir la adjudicación por cantidad igual o superior al 50 por ciento de su valor de tasación o por la cantidad que se le deba por
    todos los conceptos.» -/
def Auction.creditorMayTakeFor (a : Auction) (p : NatCents) : Bool :=
  match a.bestBid with
  | some b => !a.winsAtOnce && (decide (p * 100 = a.value * 70) || (decide (p = a.claim) && decide (a.value * 60 < p * 100) && decide (b < p)))
  | none => decide (a.value * 50 ≤ p * 100) || decide (p = a.claim)

/-- A bid of 70 per cent shuts the creditor out. -/
theorem good_bid_shuts_creditor_out (a : Auction) (p : NatCents) (h : a.winsAtOnce = true) : a.creditorMayTakeFor p = false := by
  unfold Auction.creditorMayTakeFor
  cases e : a.bestBid with
  | none => simp [Auction.winsAtOnce, e] at h
  | some b => simp [h]

/-- The low bid wins if the creditor stays silent. [BOE-A-1954-15448 art. 87] «siempre que la cantidad que haya ofrecido supere el 50 por ciento
    del valor de tasación o, siendo inferior, cubra, al menos, la cantidad reclamada por todos los conceptos.» -/
def Auction.lowBidWins (a : Auction) : Bool := match a.bestBid with
  | none => false
  | some b => decide (a.value * 50 < b * 100) || decide (a.claim ≤ b)

/-- FINDING: the creditor of a mortgage does better when nobody comes. For a claim of 5,000 euros he can take a machine worth 100,000 euros for his claim if
    there was no bid at all; a single bid of one euro raises his price to 70,000 euros. -/
theorem no_bidder_is_best_for_creditor :
    let v := euros 100000
    let c := euros 5000
    (Auction.mk v c none).creditorMayTakeFor c = true ∧ (Auction.mk v c (some (euros 1))).creditorMayTakeFor c = false ∧
    (Auction.mk v c (some (euros 1))).creditorMayTakeFor (euros 70000) = true := by decide

/-- What is still owed after the sale. [BOE-A-1954-15448 art. 87] «Si el precio de los bienes rematados fuere insuficiente para pagar el crédito
    total del acreedor, conservará éste su derecho por la diferencia.» -/
def restOwed (claim price : NatCents) : NatCents := claim - price

/-- Art. 91 excepts vehicles from a rule of art. 84, which has been repealed; the exception stands in the text without its rule.
    [BOE-A-1954-15448 art. 91] «No será de aplicación, en este caso, lo dispuesto en la regla tercera del artículo ochenta y cuatro, salvo si el
    acreedor prestare fianza suficiente.» `articlesInForce`: the numbers of this chapter that still have a text. -/
def articlesInForce : List Nat := [81, 86, 87, 88, 89, 90, 91, 94, 95]

/-- FINDING: the exception of art. 91 for vehicles refers to art. 84, which has no text any more. -/
theorem art_84_is_gone : 84 ∉ articlesInForce := by decide

end SpanishLaw.Civil.MovableSecurity
