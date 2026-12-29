import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Ground rents and emphyteusis (*censos, enfiteusis, foros, rabassa morta*)

Yearly charges on land: the three kinds, redemption, pensions, division, loss and expropriation of the land, pre-emption, *laudemio*, forfeiture (*comiso*), vineyards let for the life of the vines. A regional civil law may have its own rules, which come first there; these are the rules of the Civil Code.

COVERS CC 1604-1664
COVERS CC 1963, 1966, 1970
LEFT OUT CC 1617, 1623, 1632, 1633: that land and rent can be transferred, that the claim lies against the land and the person, and that the emphyteuta has the products, treasure and mines
LEFT OUT CC 1642: order among several co-owners beyond the first place
LEFT OUT CC 1643: warranty against eviction needs the notice of art. 1481
LEFT OUT CC 1963, 1966, 1970: other actions (`Civil/Limitation`)
-/

namespace SpanishLaw.Civil.GroundRents

open SpanishLaw.Core

/-! ## Kinds -/

/-- What the person who will be paid gave for the rent. -/
inductive Given where
  | money
  /-- The use (*dominio útil*) of the land; he keeps the direct ownership. -/
  | useOfLand
  | fullOwnership
  deriving DecidableEq, Repr

inductive Kind where
  /-- *Consignativo*. -/
  | consignative
  /-- *Enfitéutico*. -/
  | emphyteutic
  /-- *Reservativo*. -/
  | reservative
  deriving DecidableEq, Repr

/-- [CC art. 1604] «Se constituye el censo cuando se sujetan algunos bienes inmuebles al pago de un canon o rédito anual en retribución de un capital que se recibe en dinero, o del dominio pleno o menos pleno que se transmite de los mismos bienes.»
    [CC art. 1605] «cuando una persona cede a otra el dominio útil de una finca, reservándose el directo y el derecho a percibir del enfiteuta una pensión anual en reconocimiento de este mismo dominio»
    [CC art. 1606] «cuando el censatario impone sobre un inmueble de su propiedad el gravamen del canon o pensión que se obliga a pagar al censualista por el capital que de éste recibe en dinero»
    [CC art. 1607] «cuando una persona cede a otra el pleno dominio de un inmueble, reservándose el derecho a percibir sobre el mismo inmueble una pensión anual que deba pagar el censatario» -/
def kindOf : Given → Kind
  | .money => .consignative
  | .useOfLand => .emphyteutic
  | .fullOwnership => .reservative

/-- *Foros* and the like made under the Code. [CC art. 1655] «cuando sean por tiempo indefinido, se regirán por las disposiciones establecidas para el censo enfitéutico en la sección que precede. Si fueren temporales o por tiempo limitado, se estimarán como arrendamientos y se regirán por las disposiciones relativas a este contrato.» -/
inductive Regime where
  | emphyteusis | lease
  deriving DecidableEq, Repr

def foroRegime (limitedInTime : Bool) : Regime := if limitedInTime then .lease else .emphyteusis

/-- How the pension is set. -/
inductive Pension where
  | money
  /-- Fixed quantity of fruits, their kind and quality stated or not. -/
  | fixedFruits (kindAndQualityStated : Bool)
  /-- Share of what the land bears. -/
  | shareOfFruits
  deriving DecidableEq, Repr

/-- What the contract must have.
    [CC art. 1628] «El censo enfitéutico sólo puede establecerse sobre bienes inmuebles y en escritura pública.»
    [CC art. 1629] «Al constituirse el censo enfitéutico se fijará en el contrato, bajo pena de nulidad, el valor de la finca y la pensión anual que haya de satisfacerse.»
    [CC art. 1661] «No puede constituirse válidamente el censo reservativo sin que preceda la valoración de la finca por estimación conforme de las partes o por justiprecio de peritos.» For a consignative rent these articles ask no form; whether the general rules on form do is in `Civil/ContractForm`. -/
def validlyMade (k : Kind) (publicDeed valueFixed pensionFixed : Bool) : Bool :=
  match k with
  | .emphyteutic => publicDeed && valueFixed && pensionFixed
  | .reservative => valueFixed && pensionFixed
  | .consignative => pensionFixed

/-- A share of the harvest is possible only in emphyteusis. [CC art. 1613] «Podrá consistir en dinero o frutos.» [CC art. 1630] «Cuando la pensión consista en una cantidad determinada de frutos, se fijarán en el contrato su especie y calidad.»
    [CC art. 1657] «Cuando se pacte el pago en frutos de la pensión del censo consignativo, deberá fijarse la especie, cantidad y calidad de los mismos, sin que pueda consistir en una parte alícuota de los que produzca la finca acensuada.»
    [CC art. 1663] «La disposición del artículo 1.657 es aplicable al censo reservativo.» -/
def pensionAllowed : Kind → Pension → Bool
  | _, .money => true
  | _, .fixedFruits stated => stated
  | k, .shareOfFruits => decide (k = .emphyteutic)

/-- New sub-emphyteusis. [CC art. 1654] «Queda suprimido para lo sucesivo el contrato de subenfiteusis.» From which day the future counts is an input. -/
def subEmphyteusisAllowed (madeBeforeTheCode : Bool) : Bool := madeBeforeTheCode

/-! ## Redemption -/

/-- Agreement that keeps the debtor from redeeming for a time. -/
inductive Lock where
  | none_
  /-- During the life of the creditor or of a person named. -/
  | oneLife
  | years (n : Nat)
  | forEver
  deriving DecidableEq, Repr

/-- [CC art. 1608] «el censatario podrá redimir el censo a su voluntad aunque se pacte lo contrario, siendo esta disposición aplicable a los censos que hoy existen. Puede, no obstante, pactarse que la redención del censo no tenga lugar durante la vida del censualista o de una persona determinada, o que no pueda redimirse en cierto número de años, que no excederá de veinte en el consignativo, ni de sesenta en el reservativo y enfitéutico.» -/
def Lock.allowed (k : Kind) : Lock → Bool
  | .none_ | .oneLife => true
  | .years n => decide (n ≤ if k = .consignative then 20 else 60)
  | .forEver => false

/-- What the debtor has done to redeem. -/
structure Redemption where
  /-- Notice to the creditor. -/
  noticeGiven : Option Date
  /-- He paid a year's pension in advance instead. -/
  yearPrepaid : Bool
  pensionsUpToDate : Bool
  creditorAgreesDespiteArrears : Bool
  partial_ : Bool
  partialExpresslyAgreed : Bool
  deriving DecidableEq, Repr

/-- Whether redemption can be carried out on a day when no lock binds.
    [CC art. 1609] «Para llevar a efecto la redención, el censatario deberá avisarlo al censualista con un año de antelación o anticiparle el pago de una pensión anual.»
    [CC art. 1610] «Los censos no pueden redimirse parcialmente sino en virtud de pacto expreso. Tampoco podrán redimirse contra la voluntad del censualista, sin estar al corriente el pago de las pensiones.» -/
def Redemption.ready (r : Redemption) (on : Date) : Bool :=
  (r.yearPrepaid || match r.noticeGiven with | some d => decide (civilExpiry d (.years 1) ≤ on) | none => false) &&
    (r.pensionsUpToDate || r.creditorAgreesDespiteArrears) && (!r.partial_ || r.partialExpresslyAgreed)

/-- What is paid. [CC art. 1651] «La redención del censo enfitéutico consistirá en la entrega en metálico, y de una vez, al dueño directo del capital que se hubiese fijado como valor de la finca al tiempo de constituirse el censo, sin que pueda exigirse ninguna otra prestación, a menos que haya sido estipulada.»
    [CC art. 1658] «La redención del censo consignativo consistirá en la devolución al censualista, de una vez y en metálico, del capital que hubiese entregado para constituir el censo.»
    [CC art. 1662] «entregando el censatario al censualista, de una vez y en metálico, el capital que se hubiese fijado conforme al artículo anterior» The three have the same figure: the capital of the contract, never the value of today. `extra`: a sum stipulated besides, which only the rule on emphyteusis mentions. -/
def redemptionPrice (k : Kind) (capital extraStipulated : NatCents) : NatCents := if k = .emphyteutic then capital + extraStipulated else capital

/-- FINDING: the price of redemption is the nominal capital of the contract, without any adjustment for time. Land valued at the equivalent of 600 euros in 1920 is freed of an emphyteusis for 600 euros today, whatever it is worth: the value of today is in no article. -/
theorem price_is_nominal (capital valueToday : NatCents) (h : capital < valueToday) : redemptionPrice .emphyteutic capital 0 < valueToday := by
  simpa [redemptionPrice] using h

/-- Capital of an old rent whose capital nobody knows. [CC art. 1611] «Para la redención de los censos constituidos antes de la promulgación de este Código, si no fuere conocido el capital, se regulará éste por la cantidad que resulte, computada la pensión al 3 por 100. Si la pensión se paga en frutos, se estimarán éstos, para determinar el capital, por el precio medio que hubiesen tenido en el último quinquenio. Lo dispuesto en este artículo no será aplicable a los foros, subforos, derechos de superficie y cualesquiera otros gravámenes semejantes» `none`: no rule here. For fruits `pension` is their mean price of five years. -/
def oldCapital (beforeTheCode capitalUnknown foroOrLike : Bool) (pension : NatCents) : Option NatCents :=
  if beforeTheCode && capitalUnknown && !foroOrLike then some (pension * 100 / 3) else none

/-- A pension of 30 euros stands for 1 000. -/
theorem old_capital_example : oldCapital true true false (euros 30) = some (euros 1000) := by decide

/-- Costs. [CC art. 1612] «Los gastos que se ocasionen para la redención y liberación del censo serán de cuenta del censatario, salvo los que se causen por oposición temeraria, a juicio de los Tribunales.» `true`: the debtor bears them. -/
def debtorBearsCosts (causedByRecklessOpposition : Finding) : Option Bool := causedByRecklessOpposition.decide false true

/-! ## Pensions -/

/-- When a pension is due without agreement. [CC art. 1614] «Las pensiones se pagarán en los plazos convenidos; y, a falta de convenio, si consisten en dinero, por años vencidos, a contar desde la fecha del contrato, y, si en frutos, al fin de la respectiva recolección.» `n`: which year. -/
def pensionDue (contract harvestEnds : Date) (p : Pension) (n : Nat) : Date := if p = .money then contract.addYears n else harvestEnds

inductive PayPlace where
  /-- Municipality of the land. -/
  | whereTheLandLies
  | homeOfDebtor
  deriving DecidableEq, Repr

/-- [CC art. 1615] «Si no se hubiere designado en el contrato el lugar en que hayan de pagarse las pensiones, se cumplirá esta obligación en el que radique la finca gravada con el censo, siempre que el censualista o su apoderado tuvieren su domicilio en el término municipal del mismo pueblo. No teniéndolo, y sí el censatario, en el domicilio de éste se hará el pago.» `none`: neither lives there, and the article is silent. -/
def payAt (creditorOrAgentLivesThere debtorLivesThere : Bool) : Option PayPlace :=
  if creditorOrAgentLivesThere then some .whereTheLandLies else if debtorLivesThere then some .homeOfDebtor else none

/-- What receipts prove. [CC art. 1621] «A pesar de lo dispuesto en el artículo 1.110, será necesario el pago de dos pensiones consecutivas para suponer satisfechas todas las anteriores.» -/
def earlierPensionsPresumedPaid (consecutivePaid : Nat) : Bool := decide (2 ≤ consecutivePaid)

/-- Under the general rule the last instalment is enough; here one receipt is not. -/
theorem one_receipt_is_not_enough : earlierPensionsPresumedPaid 1 = false ∧ earlierPensionsPresumedPaid 2 = true := by decide

/-- The debtor pays the taxes on the land and takes off the part that falls on the creditor. [CC art. 1622] «Al verificar el pago de la pensión podrá descontar de ella la parte de los impuestos que corresponda al censualista.» -/
def pensionAfterTax (pension creditorsTax : NatCents) : NatCents := pension - creditorsTax

/-- A bad year. [CC art. 1624] «El censatario no podrá pedir el perdón o reducción de la pensión por esterilidad accidental de la finca, ni por la pérdida de sus frutos.» A pension that is a share of the fruits shrinks by itself. -/
def pensionInBadYear (p : Pension) (fixed shareOfHarvest : NatCents) : NatCents := if p = .shareOfFruits then shareOfHarvest else fixed

/-- The creditor's receipt in return. [CC art. 1616] «El censualista, al tiempo de entregar el recibo de cualquier pensión, puede obligar al censatario a que le dé un resguardo en que conste haberse hecho el pago.» He needs it because the time for limitation of the capital runs from the last payment.
    [CC art. 1620] «Son prescriptibles tanto el capital como las pensiones de los censos» [CC art. 1966] «La de cualesquiera otros pagos que deben hacerse por años o en plazos más breves.»
    [CC art. 1970] «Lo mismo se entiende respecto al capital del censo consignativo. En los censos enfitéutico y reservativo se cuenta asimismo el tiempo de la prescripción desde el último pago de la pensión o renta.»
    [CC art. 1963] «Las acciones reales sobre bienes inmuebles prescriben a los treinta años.» Last days without interruption: of a pension due on `due`, and of the action on the land when the last pension was paid on `lastPaid`. -/
def pensionClaimUntil (due : Date) : Date := civilExpiry due (.years 5)
def realActionUntil (lastPaid : Date) : Date := civilExpiry lastPaid (.years 30)

/-- Acknowledgment by the possessor. [CC art. 1647] «Cada veintinueve años podrá el dueño directo exigir el reconocimiento de su derecho por el que se encuentre en posesión de la finca enfitéutica. Los gastos del reconocimiento serán de cuenta del enfiteuta, sin que pueda exigírsele ninguna otra prestación por este concepto.» -/
def acknowledgmentFrom (last : Date) : Date := civilExpiry last (.years 29)

/-- The year between is what makes the right useful: it can be asked for before thirty years are over. -/
theorem acknowledged_in_time (d : Date) (h : Real d) : acknowledgmentFrom d < realActionUntil d :=
  addMonths_strict d h (by decide)

/-! ## Division -/

/-- [CC art. 1618] «No pueden dividirse entre dos o más personas las fincas gravadas con censo sin el consentimiento expreso del censualista, aunque se adquieran a título de herencia.» «constituyéndose tantos censos distintos cuantas sean las porciones en que se divida la finca» Number of rents after a division; `none`: no division. -/
def rentsAfterDivision (expressConsent : Bool) (portions : Nat) : Option Nat := if expressConsent then some portions else none

/-- Heirs without that consent. [CC art. 1619] «se pondrá a licitación entre ellos. A falta de conformidad, o no ofreciéndose por alguno de los interesados el precio de tasación, se venderá la finca con la carga, repartiéndose el precio entre los herederos.» -/
inductive HeirsWay where
  | divide | oneHeirTakesIt | sellWithTheCharge
  deriving DecidableEq, Repr

def heirsWay (creditorConsents heirsAgree valuationBidByOne : Bool) : HeirsWay :=
  if creditorConsents then .divide else if heirsAgree && valuationBidByOne then .oneHeirTakesIt else .sellWithTheCharge

/-! ## Loss and expropriation -/

inductive Loss where
  | total | part
  deriving DecidableEq, Repr

/-- Whether the pension goes on. [CC art. 1625] «Si por fuerza mayor o caso fortuito se pierde o inutiliza totalmente la finca gravada con censo, quedará éste extinguido, cesando el pago de la pensión. Si se pierde sólo en parte, no se eximirá el censatario de pagar la pensión, a no ser que prefiera abandonar la finca al censualista. Interviniendo culpa del censatario, quedará sujeto, en ambos casos, al resarcimiento de daños y perjuicios.» The article ties the end to chance; with fault it speaks of damages. -/
def pensionGoesOn (l : Loss) (abandoned : Bool) : Bool := decide (l = .part) && !abandoned

/-- Insured land that was lost. [CC art. 1626] «el valor del seguro quedará afecto al pago del capital del censo y de las pensiones vencidas, a no ser que el censatario prefiera invertirlo en reedificar la finca, en cuyo caso revivirá el censo con todos sus efectos, incluso el pago de las pensiones no satisfechas» First: to the creditor, second: to the debtor. `none`: he rebuilds, and the rent revives. -/
def insuranceSplit (insured capital pensionsDue : NatCents) (rebuilds : Bool) : Option (NatCents × NatCents) :=
  if rebuilds then none else some (min insured (capital + pensionsDue), insured - (capital + pensionsDue))

/-- What becomes of the rent when part of the land is expropriated. -/
inductive AfterPart where
  /-- The price pays the capital and the rent ends. -/
  | paidOff
  | continuesOnTheRest
  /-- The debtor chooses: other security in place of what was taken, or redemption. -/
  | securityOrRedemption
  deriving DecidableEq, Repr

/-- Consignative and reservative rents. [CC art. 1627] «Si la finca gravada con censo fuere expropiada por causa de utilidad pública, su precio estará afecto al pago del capital del censo y de las pensiones vencidas, quedando éste extinguido.» «cuando su precio baste para cubrir el capital del censo. Si no bastare, continuará gravando el censo sobre el resto de la finca, siempre que su precio sea suficiente para cubrir el capital censual y un 25 por 100 más del mismo. En otro caso estará obligado el censatario a sustituir con otra garantía la parte expropiada, o a redimir el censo, a su elección, salvo lo dispuesto para el enfitéutico en el artículo 1.631.» -/
def afterPartTaken (price capital valueOfRest : NatCents) : AfterPart :=
  if capital ≤ price then .paidOff else if 125 * capital ≤ 100 * valueOfRest then .continuesOnTheRest else .securityOrRedemption

/-- Emphyteusis. [CC art. 1631] «se distribuirá el precio de lo expropiado entre el dueño directo y el útil, recibiendo aquél la parte del capital del censo que proporcionalmente corresponda a la parte expropiada, según el valor que se dio a toda la finca al constituirse el censo o que haya servido de tipo para la redención, y el resto corresponderá al enfiteuta. En este caso continuará el censo sobre el resto de la finca, con la correspondiente reducción en el capital y las pensiones, a no ser que el enfiteuta opte por la redención total o por el abandono a favor del dueño directo.»
    The part taken in ten-thousandths of the whole. Whole cents, rounded down. -/
structure Shared where
  directOwner : NatCents
  emphyteuta : NatCents
  capitalLeft : NatCents
  pensionLeft : NatCents
  deriving DecidableEq, Repr

def emphyteuticPart (price capital pension : NatCents) (taken : BasisPoints) : Shared :=
  let c := min price (applyBpsFloor capital taken)
  ⟨c, price - c, capital - applyBpsFloor capital taken, pension - applyBpsFloor pension taken⟩

/-- A quarter of a farm with a capital of 8 000 euros and a pension of 160, taken for 50 000: 2 000 to the direct owner, the rest to the emphyteuta, and the pension falls to 120. -/
theorem expropriation_example : emphyteuticPart (euros 50000) (euros 8000) (euros 160) 2500 = ⟨euros 2000, euros 48000, euros 6000, euros 120⟩ := by decide

/-- FINDING: when a part of the land is taken and the price is below the capital, an emphyteusis falls in proportion, but the other two rents go on over the rest without a word on a lower capital or pension or on where the price goes: the first paragraph of art. 1627, which binds the price to the capital, holds for a part only when that price covers the capital. -/
theorem small_taking : afterPartTaken (euros 2000) (euros 8000) (euros 30000) = .continuesOnTheRest ∧
    (emphyteuticPart (euros 2000) (euros 8000) (euros 160) 2500).capitalLeft = euros 6000 := by decide

/-! ## Weak security: consignative and reservative rents -/

inductive Demand where
  | redeem | completeSecurity | abandon
  deriving DecidableEq, Repr

structure Weakness where
  /-- The land was proceeded against for unpaid pensions, and this is what is left of its value. -/
  afterRealAction : Bool
  valueLeft : NatCents
  capital : NatCents
  /-- The value fell by fault or negligence of the debtor. -/
  debtorsFault : Bool
  /-- Years in a row without a pension. -/
  yearsUnpaid : Nat
  insolvencyDeclared : Bool
  deriving DecidableEq, Repr

/-- What the creditor can put before the debtor, who chooses.
    [CC art. 1659] «si lo que reste del valor de la misma no fuera suficiente para cubrir el capital del censo y un 25 por 100 más del mismo, podrá el censualista obligar al censatario a que, a su elección, redima el censo o complete la garantía, o abandone el resto de la finca a favor de aquél»
    [CC art. 1660] «1.ª Que haya disminuido el valor de la finca por culpa o negligencia del censatario. En tal caso éste será además responsable de los daños y perjuicios. 2.ª Que haya dejado de pagar la pensión por dos años consecutivos. 3.ª Que el censatario haya sido declarado en quiebra, concurso o insolvencia.»
    [CC art. 1664] «el deudor del censo reservativo sólo podrá ser obligado a redimir el censo, o a que abandone la finca a favor del censualista» For emphyteusis there is forfeiture instead. -/
def Weakness.options (w : Weakness) (k : Kind) : List Demand :=
  if 125 * w.capital ≤ 100 * w.valueLeft || !(w.afterRealAction || w.debtorsFault || decide (2 ≤ w.yearsUnpaid) || w.insolvencyDeclared) then []
  else match k with
    | .consignative => [.redeem, .completeSecurity, .abandon]
    | .reservative => [.redeem, .abandon]
    | .emphyteutic => []

/-- Two years without a pension bring nothing while the land is worth enough. -/
theorem good_land_no_demand (w : Weakness) (k : Kind) (h : 125 * w.capital ≤ 100 * w.valueLeft) : w.options k = [] := by
  simp [Weakness.options, h]

/-! ## Emphyteusis: transfers, pre-emption -/

inductive Transfer where
  | sale
  /-- Given in payment of a debt. -/
  | inPayment
  | swap
  | gift
  /-- Compulsory, for public use. -/
  | expropriation
  /-- By will or by law on death. -/
  | death
  deriving DecidableEq, Repr

/-- Pre-emption, of each of the two owners against the other. [CC art. 1636] «Corresponden recíprocamente al dueño directo y al útil el derecho de tanteo y el de retracto, siempre que vendan o den en pago su respectivo dominio sobre la finca enfitéutica. Esta disposición no es aplicable a las enajenaciones forzosas por causa de utilidad pública.» Only sale and giving in payment open it. -/
def Transfer.opensPreemption : Transfer → Bool
  | .sale | .inPayment => true
  | _ => false

/-- What must be told beforehand. [CC art. 1635] «El enfiteuta podrá donar o permutar libremente la finca, poniéndolo en conocimiento del dueño directo.» [CC art. 1637] «deberá avisarlo al otro condueño, declarándole el precio definitivo que se le ofrezca, o en que pretenda enajenar su dominio» -/
def Transfer.toBeTold : Transfer → Bool
  | .sale | .inPayment | .swap | .gift => true
  | .expropriation | .death => false

/-- Last day to buy first. [CC art. 1637] «Dentro de los veinte días siguientes al del aviso, podrá el condueño hacer uso del derecho de tanteo, pagando el precio indicado. Si no lo verifica, perderá este derecho y podrá llevarse a efecto la enajenación.» -/
def buyFirstUntil (notice : Date) : Date := civilExpiry notice (.days 20)

/-- Several plots under one rent. [CC art. 1641] «Cuando sean varias las fincas enajenadas sujetas a un mismo censo, no podrá utilizarse el derecho de tanteo ni el de retracto respecto de unas con exclusión de las otras.» All or none. -/
def choiceOfPlotsAllowed (sold taken : Nat) : Bool := decide (taken = sold) || decide (taken = 0)

structure Sale where
  /-- Notice with the price, given before. -/
  noticeGiven : Bool
  /-- Sale by a court; no notice is needed. -/
  judicial : Bool
  deed : Date
  /-- Presented at the land register. -/
  presented : Option Date
  registered : Option Date
  /-- Hiding of the deed proven by other means. -/
  hidingProven : Bool
  /-- The presumption of hiding, a rebuttable one, was overturned. The article does not say whether it can be; an input. -/
  presumptionOverturned : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1638] «Se presume la ocultación cuando no se presenta la escritura en el Registro dentro de los nueve días siguientes al de su otorgamiento. Independientemente de la presunción, la ocultación puede probarse por los demás medios legales.» -/
def Sale.hidden (s : Sale) : Bool :=
  s.hidingProven || (!s.presumptionOverturned && match s.presented with | some p => decide (civilExpiry s.deed (.days 9) < p) | none => true)

/-- Last day to take the place of the buyer; `none`: the time does not run yet. `useful` says which days are *útiles*, a word that the article does not explain.
    [CC art. 1638] «Cuando el dueño directo, o el enfiteuta en su caso, no haya hecho uso del derecho de tanteo a que se refiere el artículo anterior, podrá utilizar el de retracto para adquirir la finca por el precio de la enajenación. En este caso deberá utilizarse el retracto dentro de los nueve días útiles siguientes al del otorgamiento de la escritura de venta. Si ésta se ocultare, se contará dicho término desde la inscripción de la misma en el Registro de la Propiedad.»
    [CC art. 1639] «Si se hubiere realizado la enajenación sin el previo aviso que ordena el artículo 1.637, el dueño directo, y en su caso el útil, podrán ejercitar la acción de retracto en todo tiempo hasta que transcurra un año, contando desde que la enajenación se inscriba en el Registro de la Propiedad.»
    [CC art. 1640] «En las ventas judiciales de fincas enfitéuticas, el dueño directo y el útil, en sus casos respectivos, podrán hacer uso del derecho de tanteo, dentro del término fijado en los edictos para el remate, pagando el precio que sirva de tipo para la subasta, y del de retracto dentro de los nueve días útiles siguientes al del otorgamiento de la escritura. En este caso no será necesario el aviso previo que exige el artículo 1.637.» -/
def Sale.redeemUntil (s : Sale) (useful : Date → Bool) : Option Date :=
  if s.judicial then some (countDays useful 60 9 s.deed)
  else if !s.noticeGiven then s.registered.map (civilExpiry · (.years 1))
  else if s.hidden then s.registered.map (countDays useful 60 9 ·)
  else some (countDays useful 60 9 s.deed)

/-- Deed of 2 March 2026. With notice and prompt presentation the right ends on Thursday 12 March (Sunday not useful); without notice, a year after registration; without notice and register, never. -/
theorem redemption_examples :
    (⟨true, false, ⟨2026, 3, 2⟩, some ⟨2026, 3, 4⟩, some ⟨2026, 3, 20⟩, false, false⟩ : Sale).redeemUntil (fun d => decide (d.dayOfWeek ≠ .sunday)) = some ⟨2026, 3, 12⟩ ∧
    (⟨false, false, ⟨2026, 3, 2⟩, some ⟨2026, 3, 4⟩, some ⟨2026, 3, 20⟩, false, false⟩ : Sale).redeemUntil (fun d => decide (d.dayOfWeek ≠ .sunday)) = some ⟨2027, 3, 20⟩ ∧
    (⟨false, false, ⟨2026, 3, 2⟩, none, none, false, false⟩ : Sale).redeemUntil (fun d => decide (d.dayOfWeek ≠ .sunday)) = none := by decide

/-- FINDING: who was told of the price and let the twenty days go has not lost the land. By art. 1637 he loses *este derecho*, the first refusal, and by art. 1638 he can still take the place of the buyer for the price of the sale, within nine days of the deed. The notice clears the seller, not the buyer. -/
theorem silence_does_not_clear_the_buyer (s : Sale) (u : Date → Bool) (n : s.noticeGiven = true) (j : s.judicial = false) (h : s.hidden = false) :
    s.redeemUntil u = some (countDays u 60 9 s.deed) := by
  simp [Sale.redeemUntil, n, j, h]

/-- Burdens on land whose pension is a share of the fruits. [CC art. 1634] «no podrá imponerse servidumbre ni otra carga que disminuya los productos sin consentimiento expreso del dueño directo» -/
def burdenAllowed (p : Pension) (lowersProducts expressConsent : Bool) : Bool := !(decide (p = .shareOfFruits) && lowersProducts) || expressConsent

/-- When there is a share of fruits, the direct owner must be told of the day of the harvest, unless agreed otherwise; then the emphyteuta need not wait. [CC art. 1630] «Dado el aviso, el enfiteuta podrá levantar la cosecha, aunque no concurra el dueño directo ni su representante o interventor.» -/
def mayHarvest (p : Pension) (noticeGiven otherwiseAgreed : Bool) : Bool := !decide (p = .shareOfFruits) || noticeGiven || otherwiseAgreed

/-- When a co-owner sells his part, who comes first. [CC art. 1642] «cada una de ellas podrá hacer uso del derecho de retracto con sujeción a las reglas establecidas para el de comuneros, y con preferencia del dueño directo, si se hubiese enajenado parte del dominio útil; o el enfiteuta, si la enajenación hubiese sido del dominio directo» Reading adopted: co-owners come before the other owner. -/
inductive FirstPlace where
  | coOwner | otherOwner
  deriving DecidableEq, Repr

def firstPlace (coOwnerClaims : Bool) : FirstPlace := if coOwnerClaims then .coOwner else .otherOwner

/-! ## Laudemio -/

/-- What the contract, or custom, says of the *laudemio*. -/
inductive Clause where
  | none_
  /-- Expressly agreed, without a figure. -/
  | agreedWithoutFigure
  /-- Expressly agreed, with a fixed quantity or rate that comes to this. -/
  | agreed (amount : NatCents)
  /-- Emphyteusis older than the Code, owed by custom only. -/
  | oldCustom (amount : NatCents)
  deriving DecidableEq, Repr

/-- [CC art. 1644] «En las enajenaciones a título oneroso de fincas enfitéuticas sólo se pagará laudemio al dueño directo cuando se haya estipulado expresamente en el contrato de enfiteusis. Si al pactarlo no se hubiera señalado cantidad fija, ésta consistirá en el 2 por 100 del precio de la enajenación. En las enfiteusis anteriores a la promulgación de este Código, que estén sujetas al pago de laudemio, aunque no se haya pactado, seguirá esta prestación en la forma acostumbrada, pero no excederá del 2 por 100 del precio de la enajenación cuando no se haya contratado expresamente otra mayor.»
    In an expropriation [CC art. 1631] «el dueño directo percibirá lo que por este concepto le corresponda sólo de la parte del precio que pertenezca al enfiteuta»; then `price` is that part. -/
def laudemio (c : Clause) (forConsideration : Bool) (price : NatCents) : NatCents :=
  if !forConsideration then 0 else match c with
    | .none_ => 0
    | .agreedWithoutFigure => applyBpsFloor price 200
    | .agreed a => a
    | .oldCustom a => min a (applyBpsFloor price 200)

/-- Custom alone never brings more than two in a hundred. -/
theorem custom_is_capped (a p : NatCents) (o : Bool) : laudemio (.oldCustom a) o p ≤ applyBpsFloor p 200 := by
  cases o
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-- A swap brings laudemio, for it is for consideration, but no pre-emption. -/
theorem swap_pays_without_preemption : Transfer.swap.opensPreemption = false ∧ laudemio .agreedWithoutFigure true (euros 100000) = euros 2000 := by decide

/-- Who pays. [CC art. 1645] «La obligación de pagar el laudemio corresponde al adquirente, salvo pacto en contrario.» -/
def acquirerPaysLaudemio (otherwiseAgreed : Bool) : Bool := !otherwiseAgreed

/-- Last day to claim it, when the owner gave leave or was told before. `none`: not registered yet. In other cases [CC art. 1646] «esta acción estará sujeta a la prescripción ordinaria», see `Civil/Limitation`.
    [CC art. 1646] «Cuando el enfiteuta hubiese obtenido del dueño directo licencia para la enajenación o le hubiese dado el aviso previo que previene el artículo 1.637, no podrá el dueño directo reclamar, en su caso, el pago de laudemio sino dentro del año siguiente al día en que se inscriba la escritura en el Registro de la Propiedad.» -/
def laudemioUntil (registered : Option Date) : Option Date := registered.map (civilExpiry · (.years 1))

/-! ## Emphyteusis: forfeiture and end -/

inductive Ground where
  /-- Years in a row without a pension. -/
  | unpaid (consecutiveYears : Nat)
  /-- Breach of a condition of the contract. -/
  | conditionBroken
  | graveDamage
  deriving DecidableEq, Repr

/-- [CC art. 1648] «Caerá en comiso la finca, y el dueño directo podrá reclamar su devolución: 1.º Por falta de pago de la pensión durante tres años consecutivos. 2.º Si el enfiteuta no cumple la condición estipulada en el contrato o deteriora gravemente la finca.» -/
def Ground.stands : Ground → Bool
  | .unpaid n => decide (3 ≤ n)
  | _ => true

/-- Whether forfeiture can be claimed on a day. `demanded`: demand for payment by a court or a notary.
    [CC art. 1649] «deberá requerir de pago al enfiteuta judicialmente o por medio de Notario; y, si no paga dentro de los treinta días siguientes al requerimiento, quedará expedito el derecho de aquél» -/
def forfeitureOpen (g : Ground) (demanded paid : Option Date) (on : Date) : Bool :=
  g.stands && match g with
    | .unpaid _ => match demanded with
      | none => false
      | some d => decide (civilExpiry d (.days 30) < on) && match paid with | some p => decide (civilExpiry d (.days 30) < p) | none => true
    | _ => true

/-- Last day to escape by redeeming and paying the pensions due: for the emphyteuta from the demand or, without one, the service of the claim; for his creditors from the day on which the direct owner recovered the full ownership.
    [CC art. 1650] «Podrá el enfiteuta librarse del comiso en todo caso, redimiendo el censo y pagando las pensiones vencidas dentro de los treinta días siguientes al requerimiento de pago o al emplazamiento de la demanda. Del mismo derecho podrán hacer uso los acreedores del enfiteuta hasta los treinta días siguientes al en que el dueño directo haya recobrado el pleno dominio.» -/
def escapeUntil (demandOrService : Date) : Date := civilExpiry demandOrService (.days 30)
def creditorsEscapeUntil (ownershipRecovered : Date) : Date := civilExpiry ownershipRecovered (.days 30)

/-- Three years unpaid, demand by notary on 1 June: open from 2 July, not if he paid on 20 June. A letter opens nothing. -/
theorem forfeiture_examples :
    forfeitureOpen (.unpaid 3) (some ⟨2026, 6, 1⟩) none ⟨2026, 7, 1⟩ = false ∧ forfeitureOpen (.unpaid 3) (some ⟨2026, 6, 1⟩) none ⟨2026, 7, 2⟩ = true ∧
    forfeitureOpen (.unpaid 3) (some ⟨2026, 6, 1⟩) (some ⟨2026, 6, 20⟩) ⟨2026, 7, 2⟩ = false ∧
    forfeitureOpen (.unpaid 3) none none ⟨2026, 7, 2⟩ = false ∧ forfeitureOpen (.unpaid 2) (some ⟨2026, 6, 1⟩) none ⟨2026, 7, 2⟩ = false := by decide

/-- What passes at the end, in cents: positive to the emphyteuta, negative what he still owes in person.
    [CC art. 1652] «el dueño directo deberá abonar las mejoras que hayan aumentado el valor de la finca, siempre que este aumento subsista al tiempo de devolverla. Si ésta tuviese deterioros por culpa o negligencia del enfiteuta, serán compensables con las mejoras, y en lo que no basten quedará el enfiteuta obligado personalmente a su pago, y lo mismo al de las pensiones vencidas y no prescritas.» -/
def settlementAtEnd (increaseStillThere damageByFault pensionsDue : NatCents) : Int := (increaseStillThere : Int) - damageByFault - pensionsDue

/-- Who is left when the last emphyteuta dies without having disposed of the land otherwise. -/
inductive Survivor where
  | testamentaryHeir | descendant | ascendant | spouse
  | collateral (degree : Nat)
  | nobody
  deriving DecidableEq, Repr

/-- Whether the land goes back. [CC art. 1653] «A falta de herederos testamentarios descendientes, ascendientes, cónyuge supérstite y parientes dentro del sexto grado del último enfiteuta, volverá la finca al dueño directo en el estado en que se halle, si no dispuso de ella el enfiteuta en otra forma.» Reading adopted: heirs by will are a case of their own, as if a comma stood after *testamentarios*. -/
def Survivor.landReturns : Survivor → Bool
  | .nobody => true
  | .collateral n => decide (6 < n)
  | _ => false

/-- FINDING: a cousin of the fifth or sixth degree keeps the land from going back but does not inherit it, for the Code now ends intestate succession at the fourth: [CC art. 954] «hasta el cuarto grado, más allá del cual no se extiende el derecho de heredar abintestato». So the state takes it, whom art. 1653 does not name. -/
theorem sixth_degree_blocks_without_inheriting (n : Nat) (h : 4 < n) (k : n ≤ 6) : (Survivor.collateral n).landReturns = false ∧ ¬ n ≤ 4 := by
  simp only [Survivor.landReturns, decide_eq_false_iff_not]; omega

/-! ## Vineyards for the life of the vines -/

/-- [CC art. 1656] «El contrato en cuya virtud el dueño del suelo cede su uso para plantar viñas por el tiempo que vivieren las primeras cepas» «1.ª Se tendrá por extinguido a los cincuenta años de la concesión, cuando en ésta no se hubiese fijado expresamente otro plazo. 2.ª También quedará extinguido por muerte de las primeras cepas, o por quedar infructíferas las dos terceras partes de las plantadas.» -/
structure Vineyard where
  granted : Date
  agreedYears : Option Nat
  firstVinesDead : Bool
  planted : Nat
  barren : Nat
  deriving DecidableEq, Repr

def Vineyard.termEnds (v : Vineyard) : Date := civilExpiry v.granted (.years (v.agreedYears.getD 50))
def Vineyard.ended (v : Vineyard) (on : Date) : Bool := decide (v.termEnds < on) || v.firstVinesDead || decide (0 < v.planted ∧ 2 * v.planted ≤ 3 * v.barren)

/-- After the term, if the owner lets him stay. [CC art. 1656] «no podrá aquél ser desahuciado sin el aviso previo que éste deberá darle con un año de antelación para la conclusión del contrato» First day on which eviction can follow a notice; never before the term is over. -/
def evictionFrom (tacitlyAllowed : Bool) (termEnds notice : Date) : Date :=
  if tacitlyAllowed then Date.max (termEnds.addDays 1) (civilExpiry notice (.years 1)) else termEnds.addDays 1

/-- Improvements at the end. [CC art. 1656] «El cesionario no tendrá derecho a las mejoras que existan en la finca al tiempo de la extinción del contrato, siempre que sean necesarias o hechas en cumplimiento de lo pactado. En cuanto a las útiles y voluntarias, tampoco tendrá derecho a su abono, a no haberlas ejecutado con consentimiento por escrito del dueño del terreno, obligándose a abonarlas. En este caso se abonarán dichas mejoras por el valor que tengan al devolver la finca.» -/
def vineyardImprovements (necessaryOrAgreed writtenConsentWithDutyToPay : Bool) (valueAtReturn : NatCents) : NatCents :=
  if !necessaryOrAgreed && writtenConsentWithDutyToPay then valueAtReturn else 0

/-- Transfer by the grower. [CC art. 1656] «El cesionario puede transmitir libremente su derecho a título oneroso o gratuito, pero sin que pueda dividirse el uso de la finca, a no consentirlo expresamente su dueño.» «En las enajenaciones a título oneroso, el cedente y el cesionario tendrán recíprocamente los derechos de tanteo y de retracto, conforme a lo prevenido para la enfiteusis» He may also give the land back when it suits him, paying for damage by his fault. -/
def growerMayTransfer (dividesUse ownerConsents : Bool) : Bool := !dividesUse || ownerConsents

/-- Granted in 1980 without a term: over in 2030, or earlier with two thirds of the vines barren. -/
theorem vineyard_examples :
    (⟨⟨1980, 2, 1⟩, none, false, 900, 599⟩ : Vineyard).ended ⟨2026, 1, 1⟩ = false ∧ (⟨⟨1980, 2, 1⟩, none, false, 900, 600⟩ : Vineyard).ended ⟨2026, 1, 1⟩ = true ∧
    (⟨⟨1980, 2, 1⟩, none, false, 900, 0⟩ : Vineyard).ended ⟨2030, 2, 2⟩ = true := by decide

end SpanishLaw.Civil.GroundRents
