import SpanishLaw.Family.ForcedHeirship

/-!
# Collation

What a forced heir received from the deceased in life and must bring into the account with the other forced heirs, what stays out, at which
value, and what each heir then takes.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 1035-1050
LEFT OUT CC 1048: sale of other goods if there is neither money nor listed securities, and the choice among movables
-/

namespace SpanishLaw.Family.Collation

open SpanishLaw.Core
open SpanishLaw.Family.ForcedHeirship (nonneg)

/-! ## Who collates -/

/-- An heir who received something, and how. -/
structure Receiver where
  /-- Forced heir who takes part in the succession together with other forced heirs. -/
  forcedHeirAmongOthers : Bool
  /-- The donor expressly freed the gift from collation. -/
  expresslyFreed : Bool
  repudiated : Bool
  /-- Left in the will, not given in life. -/
  leftByWill : Bool
  /-- For what was left by will: the testator ordered collation. -/
  orderedByWill : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1035] «El heredero forzoso que concurra, con otros que también lo sean, a una sucesión deberá traer a la masa hereditaria los bienes o valores que
    hubiese recibido del causante de la herencia, en vida de éste, por dote, donación u otro título lucrativo, para computarlo en la regulación de las
    legítimas y en la cuenta de partición.»
    [CC art. 1036] «La colación no tendrá lugar entre los herederos forzosos si el donante así lo hubiese dispuesto expresamente o si el donatario repudiare la
    herencia, salvo el caso en que la donación deba reducirse por inoficiosa.» For that case see `Gifts.reduceGifts`.
    [CC art. 1037] «No se entiende sujeto a colación lo dejado en testamento si el testador no dispusiere lo contrario, quedando en todo caso a salvo las
    legítimas.» -/
def Receiver.collates (r : Receiver) : Bool :=
  r.forcedHeirAmongOthers && !r.repudiated && if r.leftByWill then r.orderedByWill else !r.expresslyFreed

/-- Silence means collation for a gift and none for a legacy. -/
theorem silence_of_the_deceased :
    (Receiver.mk true false false false false).collates = true ∧ (Receiver.mk true false false true false).collates = false := by decide

/-- A friend made heir beside the children brings in nothing, whatever he or she received. -/
theorem stranger_never_collates (r : Receiver) (h : r.forcedHeirAmongOthers = false) : r.collates = false := by simp [Receiver.collates, h]

/-- To whom the gift was made, seen from the heir who may have to account for it. -/
inductive GivenTo where
  | heir
  | childOfHeir
  | spouseOfHeir
  | heirAndSpouseJointly
  /-- The heir is a grandchild who represents a parent; the gift was made to that parent. -/
  | representedParent
  deriving DecidableEq, Repr

/-- The part of the gift that the heir accounts for.
    [CC art. 1038] «Cuando los nietos sucedan al abuelo en representación del padre, concurriendo con sus tíos o primos, colacionarán todo lo que debiera colacionar
    el padre si viviera, aunque no lo hayan heredado. También colacionarán lo que hubiesen recibido del causante de la herencia durante la vida de éste, a
    menos que el testador hubiese dispuesto lo contrario, en cuyo caso deberá respetarse su voluntad si no perjudicare a la legítima de los coherederos.»
    [CC art. 1039] «Los padres no estarán obligados a colacionar en la herencia de sus ascendientes lo donado por éstos a sus hijos.»
    [CC art. 1040] «Tampoco se traerán a colación las donaciones hechas al consorte del hijo; pero si hubieren sido hechas por el padre conjuntamente a los dos, el hijo
    estará obligado a colacionar la mitad de la cosa donada.» -/
def GivenTo.part : GivenTo → Rat
  | .heir | .representedParent => 1
  | .heirAndSpouseJointly => 1 / 2
  | .childOfHeir | .spouseOfHeir => 0

/-- The same help for the same household weighs differently by the name on it. A flat given to the child's spouse or to the grandchildren is not
    brought in at all, given to the couple by half, given to the child wholly. -/
theorem name_on_the_gift : GivenTo.spouseOfHeir.part = 0 ∧ GivenTo.childOfHeir.part = 0 ∧ GivenTo.heirAndSpouseJointly.part = 1 / 2 ∧ GivenTo.heir.part = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The part collated in the estate of one spouse. [CC art. 1046] «La dote o donación hecha por ambos cónyuges se colacionará por mitad en la herencia de cada uno de
    ellos. La hecha por uno solo se colacionará en su herencia.» -/
def partInEstateOf (givenByBoth givenByDeceased : Bool) : Rat := if givenByBoth then 1 / 2 else if givenByDeceased then 1 else 0

/-! ## Expenses -/

inductive Expense where
  /-- Maintenance, education, cure of illness, apprenticeship. -/
  | upbringing
  | customaryPresent
  | needsOfDisability
  /-- A professional or artistic career; whether the parent ordered collation or it harms a forced portion. -/
  | career (orderedOrHarmful : Bool)
  /-- Debts of the child paid, a title of honour obtained, and the like. -/
  | debtsPaid
  deriving DecidableEq, Repr

/-- What is brought in of an expense of `cost`; `livingAtHome` is what the child would have cost at home.
    [CC art. 1041] «No estarán sujetos a colación los gastos de alimentos, educación, curación de enfermedades, aunque sean extraordinarias, aprendizaje, ni los regalos de
    costumbre. Tampoco estarán sujetos a colación los gastos realizados por los progenitores y ascendientes para cubrir las necesidades especiales de sus hijos o
    descendientes requeridas por su situación de discapacidad.»
    [CC art. 1042] «No se traerán a colación, sino cuando el padre lo disponga o perjudiquen a la legítima, los gastos que éste hubiere hecho para dar a sus hijos una
    carrera profesional o artística; pero cuando proceda colacionarlos, se rebajará de ellos lo que el hijo habría gastado viviendo en la casa y compañía de sus
    padres.»
    [CC art. 1043] «Serán colacionables las cantidades satisfechas por el padre para redimir a sus hijos de la suerte de soldado, pagar sus deudas, conseguirles un título de
    honor y otros gastos análogos.» -/
def Expense.collated (e : Expense) (cost livingAtHome : Nat) : Nat :=
  match e with
  | .upbringing | .customaryPresent | .needsOfDisability => 0
  | .career orderedOrHarmful => if orderedOrHarmful then cost - livingAtHome else 0
  | .debtsPaid => cost

/-- Studies of 40 000 are free where debts of 40 000 are not. -/
theorem studies_and_debts : (Expense.career false).collated 40000 0 = 0 ∧ Expense.debtsPaid.collated 40000 0 = 40000 := by decide

/-- What a wedding present of jewels, clothes and outfit loses as excessive.
    [CC art. 1044] «Los regalos de boda, consistentes en joyas, vestidos y equipos, no se reducirán como inoficiosos sino en la parte que excedan en un décimo o más de la
    cantidad disponible por testamento.» Reading adopted: only what lies above the disposable amount and a tenth of it is cut. -/
def weddingPresentCut (value disposable : Rat) : Rat := nonneg (value - disposable * (11 / 10))

/-- The other reading: once the excess reaches a tenth, the whole excess is cut. -/
def weddingPresentCutWhole (value disposable : Rat) : Rat := if disposable * (11 / 10) ≤ value then value - disposable else 0

/-- FINDING: the one sentence of art. 1044 is ambiguous: an allowance of a tenth, or a threshold. The two readings give different sums. At an excess of exactly a tenth nothing is cut in the one reading and the whole tenth in the
    other. -/
theorem wedding_present_two_readings : weddingPresentCut 110 100 = 0 ∧ weddingPresentCutWhole 110 100 = 10 := by decide +kernel

/-! ## Value and account -/

/-- The value brought in: that of the time of the valuation, for the thing in the state in which it was given.
    [CC art. 1045] «No han de traerse a colación y partición las mismas cosas donadas, sino su valor al tiempo en que se evalúen los bienes hereditarios. El aumento o deterioro
    físico posterior a la donación y aun su pérdida total, casual o culpable, será a cargo y riesgo o beneficio del donatario.» -/
def collatedValue (_valueWhenGiven valueAtValuationInStateGiven _valueAtValuationAsItIs : Nat) : Nat := valueAtValuationInStateGiven

/-- A house that burnt down counts as if it stood; a rise of prices counts, a new storey does not. -/
theorem lost_house_counts (g v a b : Nat) : collatedValue g v a = collatedValue g v b := rfl

/-- The account among heirs with equal shares: `left` is divided, `gifts` holds what each has received (0 for none).
    `none` if somebody has already received more than the share.
    [CC art. 1047] «El donatario tomará de menos en la masa hereditaria tanto como ya hubiese recibido, percibiendo sus coherederos el equivalente, en cuanto sea posible, en
    bienes de la misma naturaleza, especie y calidad.» -/
def shareOf (left : Rat) (gifts : List Rat) : Rat := (left + gifts.sum) / gifts.length

def takes (left : Rat) (gifts : List Rat) : Option (List Rat) :=
  if gifts.all fun g => decide (g ≤ shareOf left gifts) then some (gifts.map (shareOf left gifts - ·)) else none

private theorem sum_sub (s : Rat) (l : List Rat) : (l.map (s - ·)).sum = s * l.length - l.sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil]; grind
  | cons a l ih =>
      have : ((l.length + 1 : Nat) : Rat) = (l.length : Rat) + 1 := by exact_mod_cast rfl
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, this]; grind

/-- What the heirs take is exactly what was left, for any number of heirs and any gifts. -/
theorem takes_sum (left : Rat) (gifts t : List Rat) (hn : gifts ≠ []) (h : takes left gifts = some t) : t.sum = left := by
  unfold takes at h
  split at h
  · cases h
    have hl : (gifts.length : Rat) ≠ 0 := by
      intro hc; apply hn; apply List.eq_nil_of_length_eq_zero; exact_mod_cast hc
    rw [sum_sub]; unfold shareOf; grind
  · cases h

/-- Two children, 100 left, 40 given to the first: the first takes 30 and the second 70. -/
theorem collation_example : takes 100 [40, 0] = some [30, 70] := by decide +kernel

/-- FINDING: the articles do not say what happens if the gift is larger than the share. 20 left and 100 given to one of two children: the share is 60, and the donee cannot take less
    than nothing. Art. 1047 only lets the donee take less; no article of the section orders a payment to the others, who can go only against an
    excessive gift (art. 1036). -/
theorem gift_larger_than_share : shareOf 20 [100, 0] = 60 ∧ takes 20 [100, 0] = none := by decide +kernel

/-- In what the others are made equal if goods of the same kind are missing.
    [CC art. 1048] «si los bienes donados fueren inmuebles, los coherederos tendrán derecho a ser igualados en metálico o valores mobiliarios al tipo de cotización» «Cuando los
    bienes donados fueren muebles, los coherederos sólo tendrán derecho a ser igualados en otros muebles de la herencia por el justo precio, a su libre
    elección.» -/
inductive EqualisedIn where
  | sameKind | moneyOrListedSecurities | otherMovables
  deriving DecidableEq, Repr

def equalisedIn (sameKindAvailable giftWasLand : Bool) : EqualisedIn :=
  if sameKindAvailable then .sameKind else if giftWasLand then .moneyOrListedSecurities else .otherMovables

/-- From when fruits and interest of the gift are owed.
    [CC art. 1049] «Los frutos e intereses de los bienes sujetos a colación no se deben a la masa hereditaria sino desde el día en que se abra la sucesión.» -/
def fruitsOwed (day opening : Date) : Bool := decide (opening ≤ day)

/-- A dispute does not stop the partition.
    [CC art. 1050] «Si entre los coherederos surgiere contienda sobre la obligación de colacionar o sobre los objetos que han de traerse a colación, no por eso dejará de
    proseguirse la partición, prestando la correspondiente fianza.» -/
def partitionGoesOn (dispute securityGiven : Bool) : Bool := !dispute || securityGiven

end SpanishLaw.Family.Collation
