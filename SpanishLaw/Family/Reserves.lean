import SpanishLaw.Core.Terms
import SpanishLaw.Core.Sources

/-!
# Goods to be kept for others: reserves and return of gifts

The reserve of the ascendant who inherits from a descendant, the return of gifts to the ascendant who made them, and the reserve of the widowed spouse
who starts a new family.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 811-812, 968-980
LEFT OUT CC 831: the powers of the widowed spouse are in `Family/SuccessionAgreements`
LEFT OUT CC 974, 976: security and indemnity for goods sold before or after the new marriage
LEFT OUT CC 977: list of the goods, entry in the land register and valuation
-/

namespace SpanishLaw.Family.Reserves

open SpanishLaw.Core

/-! ## The ascendant who inherits from a descendant -/

/-- From whom the descendant had the goods. -/
inductive Origin where
  | anotherAscendant | sibling | elsewhere
  deriving DecidableEq, Repr

structure Inherited where
  origin : Origin
  /-- The descendant got the goods for nothing (gift or inheritance). -/
  gratuitousToDescendant : Bool
  /-- The ascendant has them by operation of law, not by the free will of the descendant. -/
  byOperationOfLaw : Bool
  deriving DecidableEq, Repr

/-- [CC art. 811] «El ascendiente que heredare de su descendiente bienes que éste hubiese adquirido por título lucrativo de otro ascendiente, o de un hermano, se halla obligado a reservar
    los que hubiere adquirido por ministerio de la ley en favor de los parientes que estén dentro del tercer grado y pertenezcan a la línea de donde los bienes
    proceden.» -/
def Inherited.mustReserve (i : Inherited) : Bool := i.origin != .elsewhere && i.gratuitousToDescendant && i.byOperationOfLaw

/-- For whom. The article does not say from whom the three degrees count; the caller gives the degree. -/
def beneficiary (degree : Nat) (ofTheLineOfTheGoods : Bool) : Bool := decide (degree ≤ 3) && ofTheLineOfTheGoods

/-- A will of the descendant in the ascendant's favour escapes the reserve. The caller decides whether the forced portion left by will
    comes by operation of law; the article does not say. -/
theorem will_escapes_the_reserve (o : Origin) (g : Bool) : (Inherited.mk o g false).mustReserve = false := by simp [Inherited.mustReserve]

/-- What goes back to the ascendant who gave it.
    [CC art. 812] «Los ascendientes suceden con exclusión de otras personas en las cosas dadas por ellos a sus hijos o descendientes muertos sin posteridad, cuando los mismos objetos
    donados existan en la sucesión. Si hubieren sido enajenados, sucederán en todas las acciones que el donatario tuviera con relación a ellos, y en el precio si se hubieren
    vendido, o en los bienes con que se hayan sustituido, si los permutó o cambió.» -/
inductive GiftNow where
  | inEstate | soldForPrice | exchanged | givenAway
  deriving DecidableEq, Repr

inductive Returned where
  | theThing | thePrice | theThingInItsPlace | theActionsOnly | nothing
  deriving DecidableEq, Repr

def returnToGiver (giverIsAscendant descendantLeftIssue : Bool) (g : GiftNow) : Returned :=
  if !giverIsAscendant || descendantLeftIssue then .nothing
  else match g with
    | .inEstate => .theThing
    | .soldForPrice => .thePrice
    | .exchanged => .theThingInItsPlace
    | .givenAway => .theActionsOnly

/-- A grandchild of the giver stops the return whatever became of the thing. -/
theorem issue_stops_the_return (a : Bool) (g : GiftNow) : returnToGiver a true g = .nothing := by cases a <;> rfl

/-! ## The widowed spouse -/

/-- What starts the reserve. -/
inductive NewFamily where
  | none
  | marriage
  /-- A child outside marriage, born during the marriage or in widowhood. -/
  | childOutsideMarriage
  /-- An adoption; whether the adopted is a child of the deceased spouse. -/
  | adoption (childOfDeceasedSpouse : Bool)
  /-- A life with a partner without marriage and without a child. -/
  | partnerOnly
  deriving DecidableEq, Repr

/-- [CC art. 968] «Además de la reserva impuesta en el artículo 811, el viudo o viuda que pase a segundo matrimonio estará obligado a reservar a los hijos y descendientes del primero la
    propiedad de todos los bienes que haya adquirido de su difunto consorte por testamento, por sucesión intestada, donación u otro cualquier título lucrativo; pero no su
    mitad de gananciales.»
    [CC art. 979] «Lo dispuesto en los artículos anteriores para el caso de segundo matrimonio rige igualmente en el tercero y ulteriores.»
    [CC art. 980] «La obligación de reservar impuesta en los anteriores artículos será también aplicable: 1.° Al viudo que durante el matrimonio haya tenido o en estado de viudez tenga un hijo
    no matrimonial. 2.° Al viudo que adopte a otra persona. Se exceptúa el caso de que el adoptado sea hijo del consorte de quien descienden los que serían reservatarios.» -/
def NewFamily.startsReserve : NewFamily → Bool
  | .none | .partnerOnly => false
  | .marriage | .childOutsideMarriage => true
  | .adoption ofSpouse => !ofSpouse

/-- The reserve follows a new marriage and not a life with a new partner, while art. 831 ends the powers of the same widowed spouse in both cases. Who marries again must keep the
    goods for the children of the first marriage; who lives with a partner need not, until a child is born.
    [CC art. 831] «Las facultades conferidas al cónyuge cesarán desde que hubiere pasado a ulterior matrimonio o a relación de hecho análoga o tenido algún hijo no común, salvo que
    el testador hubiera dispuesto otra cosa.» -/
theorem marriage_or_partner : NewFamily.marriage.startsReserve = true ∧ NewFamily.partnerOnly.startsReserve = false := by decide

/-- Where the goods of the widowed spouse come from. -/
inductive Source where
  | deceasedSpouseGratuitously
  | halfOfCommunityProperty
  | childOfFirstMarriage
  /-- Relatives of the deceased, out of regard for the deceased. -/
  | relativesOfDeceased
  | own
  deriving DecidableEq, Repr

/-- [CC art. 969] «La disposición del artículo anterior es aplicable a los bienes que, por los títulos en él expresados, haya adquirido el viudo o viuda de cualquiera de los hijos de su
    primer matrimonio y los que haya habido de los parientes del difunto por consideración a éste.» -/
def Source.reservable : Source → Bool
  | .deceasedSpouseGratuitously | .childOfFirstMarriage | .relativesOfDeceased => true
  | .halfOfCommunityProperty | .own => false

/-- What ends the duty.
    [CC art. 970] «Cesará la obligación de reservar cuando los hijos de un matrimonio, mayores de edad, que tengan derecho a los bienes, renuncien expresamente a él, o cuando se trate de cosas
    dadas o dejadas por los hijos a su padre o a su madre, sabiendo que estaban segunda vez casados.»
    [CC art. 971] «Cesará además la reserva si al morir el padre o la madre que contrajo segundo matrimonio no existen hijos ni descendientes del primero.» -/
def reserveCeases (adultChildrenRenouncedExpressly givenKnowingOfRemarriage noIssueAtDeath : Bool) : Bool :=
  adultChildrenRenouncedExpressly || givenKnowingOfRemarriage || noIssueAtDeath

def mustKeep (n : NewFamily) (s : Source) (ceased : Bool) : Bool := n.startsReserve && s.reservable && !ceased

/-- Community property is never caught. -/
theorem own_half_is_free (n : NewFamily) (c : Bool) : mustKeep n .halfOfCommunityProperty c = false := by simp [mustKeep, Source.reservable]

/-- How the goods are divided among the children of the first marriage.
    [CC art. 972] «A pesar de la obligación de reservar, podrá el padre o madre, segunda vez casado, mejorar en los bienes reservables a cualquiera de los hijos o descendientes del primer
    matrimonio, conforme a lo dispuesto en el artículo 823.»
    [CC art. 973] «los hijos y descendientes del primer matrimonio sucederán en los bienes sujetos a reserva, conforme a las reglas prescritas para la sucesión en línea descendente, aunque a
    virtud de testamento hubiesen heredado desigualmente al cónyuge premuerto o hubiesen repudiado su herencia.» «El hijo desheredado justamente por el padre o por la madre
    perderá todo derecho a la reserva, pero si tuviere hijos o descendientes, se estará a lo dispuesto en el artículo 857 y en el número 2 del artículo 164.» -/
def takesReservedGoods (childOfFirstMarriage _repudiatedDeceasedsEstate justlyDisinherited : Bool) : Bool :=
  childOfFirstMarriage && !justlyDisinherited

/-- Whether a sale of immovables under the reserve stands in the end.
    [CC art. 974] «Serán válidas las enajenaciones de los bienes inmuebles reservables hechas por el cónyuge sobreviviente antes de celebrar segundas bodas»
    [CC art. 975] «La enajenación que de los bienes inmuebles sujetos a reserva hubiere hecho el viudo o la viuda después de contraer segundo matrimonio subsistirá únicamente si a su muerte
    no quedan hijos ni descendientes del primero, sin perjuicio de lo dispuesto en la Ley Hipotecaria.»
    [CC art. 978] «Estará, además, obligado el viudo o viuda, al repetir matrimonio, a asegurar con hipoteca:» «4.º El valor de los bienes inmuebles válidamente enajenados.»
    The protection of the buyer by the land register is not modelled. -/
def landSaleStands (sold remarried : Date) (issueAtDeath : Bool) : Bool := decide (sold < remarried) || !issueAtDeath

/-- The same sale a day before and on the day of the wedding. -/
theorem wedding_day_divides :
    landSaleStands ⟨2026, 5, 8⟩ ⟨2026, 5, 9⟩ true = true ∧ landSaleStands ⟨2026, 5, 9⟩ ⟨2026, 5, 9⟩ true = false := by decide

end SpanishLaw.Family.Reserves
