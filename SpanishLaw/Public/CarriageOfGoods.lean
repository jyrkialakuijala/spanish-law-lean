import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Civil.Carriage

/-!
# Carriage of goods: late vehicle, services and papers of a removal

What `Civil/Carriage.lean` leaves out of Ley 15/2009. Price, loading, waiting, liability and its limits, reservations and limitation are there; sanctions of public law are in `Transport`.

COVERS L:2009:15 18, 71-74
LEFT OUT L:2009:15 72: the rules of the mode of transport, which fill the gaps
LEFT OUT L:2009:15 74: questions and advice on access and permits; the insurance is in `Civil/Carriage.lean`
-/

namespace SpanishLaw.Public.CarriageOfGoods

open SpanishLaw.Core

/-! ## The vehicle comes too late -/

/-- What was agreed on the time at which the vehicle must be there. -/
inductive VehicleTime where
  /-- Day and hour, or last hour, expressly agreed beforehand. -/
  | dayAndHour (hour : Nat)
  /-- Only the day. -/
  | dayOnly
  deriving DecidableEq, Repr

/-- Hour of the day before which a vehicle for carriage by road must be there.
    [L:2009:15 art. 18] «Si se trata de un contrato de transporte de mercancías por carretera, y no se hubiere pactado plazo, el transportista cumplirá con su obligación poniendo a disposición el vehículo para su carga antes de las dieciocho horas del día señalado.» -/
def VehicleTime.latestHour : VehicleTime → Nat
  | .dayAndHour h => h
  | .dayOnly => 18

/-- Whether the shipper can give up the consignment and look for another carrier at once.
    [L:2009:15 art. 18] «Si existe pacto expreso previo entre las partes acerca del día y la hora u hora límite para la puesta a disposición del vehículo y el porteador no cumple dicho plazo, el cargador podrá desistir de la expedición de que se trate y buscar inmediatamente otro porteador.» -/
def mayWithdraw (t : VehicleTime) (late : Bool) : Bool :=
  match t with
  | .dayAndHour _ => late
  | .dayOnly => false

/-- Damages for the delay need no agreed hour, but harm and a delay that is the carrier's doing.
    [L:2009:15 art. 18] «Cuando el cargador haya sufrido perjuicios como consecuencia de la demora, y ésta fuere imputable al porteador, podrá además exigir la indemnización que proceda.» -/
def damagesForLateVehicle (late harm imputable : Bool) : Bool := late && harm && imputable

/-! ## Removals -/

inductive MovingService where
  | loadAndUnload
  /-- Into the dwelling, shop or office of destination. -/
  | carryIn
  | packing
  | assembling
  deriving DecidableEq, Repr

/-- What the remover owes if nothing is agreed, by the article on the object of the contract.
    [L:2009:15 art. 71] «además de realizar las operaciones de carga, descarga y traslado de los objetos a transportar desde donde se encuentren hasta situarlos en la vivienda, local o centro de trabajo de destino. El resto de las operaciones, como la preparación, armado o desarmado, embalaje, desembalaje y otras
    complementarias, quedarán a la voluntad contractual de las partes contratantes.» -/
def MovingService.owedByObject : MovingService → Bool
  | .loadAndUnload | .carryIn => true
  | .packing | .assembling => false

/-- What he owes if nothing is agreed, by the article on his duties: all of it.
    [L:2009:15 art. 74] «Las operaciones de carga y descarga, salvo que expresamente se pacte lo contrario, serán de cuenta del porteador. En los mismos términos, estará obligado a armar, desarmar, embalar, desembalar y colocar en el lugar que se le indique los bienes objeto de la mudanza.» -/
def MovingService.owedByDuties : MovingService → Bool := fun _ => true

/-- Whether he owes a service. `agreed`: what the contract says of it, if anything; `none` where it says nothing and the two articles differ. -/
def MovingService.owed (s : MovingService) (agreed : Option Bool) : Option Bool :=
  match agreed with
  | some a => some a
  | none => if s.owedByObject = s.owedByDuties then some s.owedByObject else none

/-- FINDING: contradiction. If the contract is silent on packing and on taking furniture apart, art. 71 leaves them to agreement, so that they are not owed, and art. 74 imposes them unless the contrary is agreed. -/
theorem packing_is_contradictory :
    MovingService.packing.owed none = none ∧ MovingService.assembling.owed none = none ∧ MovingService.carryIn.owed none = some true := by decide

/-- A written offer before the removal is a duty. `permitsMentioned`: whether the costs of permits are included, or no permit is needed.
    [L:2009:15 art. 73] «Antes de iniciar la mudanza, el porteador estará obligado a presentar un presupuesto escrito al cargador en el que consten los servicios que se prestarán, su coste, el coste del presupuesto y el precio total de la mudanza, especificando, en su caso, si los gastos que generen los trámites administrativos o de los
    permisos que fuera necesario solicitar están o no incluidos. Una vez aceptado por el cargador, el presupuesto hará prueba de la existencia y contenido del contrato.» -/
def offerComplete (services costOfServices costOfOffer total permitsMentioned : Bool) : Bool := services && costOfServices && costOfOffer && total && permitsMentioned

/-- An inventory can be asked for by either side when no paper lists the goods; the one who refuses can be taken to have given up the contract.
    [L:2009:15 art. 73] «A falta de documento en el que se indiquen los bienes objeto de la mudanza, las partes podrán exigirse mutuamente, antes de iniciar el traslado, la realización y aceptación de un inventario de dichos bienes.» «se negase a ello, la otra podrá considerarla desistida del contrato» -/
def refusalCountsAsWithdrawal (goodsListed askedBeforeStart refused : Bool) : Bool := !goodsListed && askedBeforeStart && refused

/-- A customer who gives up owes the price or offers a similar transport at once, as any shipper without goods: `Civil/Carriage.lean`.
    [L:2009:15 art. 73] «con los efectos que, en su caso, correspondan de conformidad con lo dispuesto en los artículos 18.2 y 19.1» -/
def customerWithdrawalCosts (price : NatCents) (offersSimilar : Bool) : NatCents := SpanishLaw.Civil.Carriage.shipperOwesForNoGoods price offersSimilar

end SpanishLaw.Public.CarriageOfGoods
