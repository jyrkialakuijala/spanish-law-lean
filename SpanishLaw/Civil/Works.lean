import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Contract for works

Work for a price: who bears the loss before delivery, change of price, withdrawal of the owner, death of the maker, claims of those who worked for the
contractor, ruin of a building under the Civil Code. Buildings under the building act (Ley 38/1999) are in `Buildings.lean`, chains of subcontractors on
construction sites in `Subcontracting.lean`.

COVERS CC 1544, 1588-1600
COVERS L:1999:38 dd-1
LEFT OUT CC 1544: hire of services, which is in `Services.lean`
-/

namespace SpanishLaw.Civil.Works

open SpanishLaw.Core

/-- [CC art. 1588] «Puede contratarse la ejecución de una obra conviniendo en que el que la ejecute ponga solamente su trabajo o su industria, o que también suministre el
    material.» -/
inductive Supply where
  | labourOnly | labourAndMaterial
  deriving DecidableEq, Repr

/-- The work was destroyed before delivery. -/
structure Destruction where
  supply : Supply
  /-- The owner was in default in receiving it. -/
  ownerLateInReceiving : Bool
  /-- The bad quality of the owner's materials destroyed it. -/
  badMaterials : Bool
  /-- The maker had warned the owner of that in due time. -/
  warned : Bool
  deriving DecidableEq, Repr

/-- Whether the maker can still ask his price. [CC art. 1589] «Si el que contrató la obra se obligó a poner el material, debe sufrir la pérdida en el caso de destruirse la obra antes
    de ser entregada, salvo si hubiese habido morosidad en recibirla.»
    [CC art. 1590] «El que se ha obligado a poner sólo su trabajo o industria, no puede reclamar ningún estipendio si se destruye la obra antes de haber sido entregada, a no ser que haya
    habido morosidad para recibirla, o que la destrucción haya provenido de la mala calidad de los materiales, con tal que haya advertido oportunamente esta circunstancia al dueño.» -/
def Destruction.makerPaid (d : Destruction) : Bool :=
  d.ownerLateInReceiving || (d.supply == .labourOnly && d.badMaterials && d.warned)

/-- Who gives only his work loses his pay, but not the material, which was the owner's. -/
theorem no_delivery_no_pay (s : Supply) : (⟨s, false, false, false⟩ : Destruction).makerPaid = false := by cases s <;> rfl

/-- Seeing that the material is bad and keeping silent costs the pay. -/
theorem warning_decides (w : Bool) : (⟨.labourOnly, false, true, w⟩ : Destruction).makerPaid = w := by cases w <;> rfl

/-- Work by the piece or by measure. [CC art. 1592] «El que se obliga a hacer una obra por piezas o por medida, puede exigir del dueño que la reciba por partes y que la pague en proporción.
    Se presume aprobada y recibida la parte satisfecha.» -/
def partDue (byPieceOrMeasure : Bool) (price : NatCents) (done total : Nat) : Option NatCents :=
  if byPieceOrMeasure && decide (0 < total) then some (price * done / total) else none

/-- Whether an architect or contractor at a lump sum (*ajuste alzado*) for a building or other work on an agreed plan can ask more.
    [CC art. 1593] «El arquitecto o contratista que se encarga por un ajuste alzado de la construcción de un edificio u otra obra en vista de un plano convenido con el propietario del suelo, no puede
    pedir aumento de precio aunque se haya aumentado el de los jornales o materiales; pero podrá hacerlo cuando se haya hecho algún cambio en el plano que produzca aumento de obra,
    siempre que hubiese dado su autorización el propietario.» The parties can agree otherwise, with a clause that revises the price for instance. -/
def mayRaiseLumpSum (planChanged moreWork ownerAuthorized revisionClause : Bool) : Bool :=
  revisionClause || (planChanged && moreWork && ownerAuthorized)

/-- Dearer wages and materials alone are never a ground; extra work without the owner's leave neither. The article does not ask that the leave be in writing. -/
theorem extra_work_needs_leave (c m : Bool) : mayRaiseLumpSum c m false false = false := by cases c <;> cases m <;> rfl

/-- What the owner who gives up the work pays: nothing need have gone wrong.
    [CC art. 1594] «El dueño puede desistir, por su sola voluntad, de la construcción de la obra aunque se haya empezado, indemnizando al contratista de todos sus gastos, trabajo y utilidad que
    pudiera obtener de ella.» -/
def withdrawalCost (expenses work lostProfit : NatCents) : NatCents := expenses + work + lostProfit

/-- Giving up never frees the owner of the contractor's profit. -/
theorem withdrawal_keeps_the_profit (e w p : NatCents) : p ≤ withdrawalCost e w p := by
  unfold withdrawalCost; unfold NatCents at *; omega

/-- What is due to the heirs when the maker, chosen for his personal qualities, dies, or to himself when he cannot finish for a cause that he did not will.
    Outside a work given for personal qualities the contract goes on, and the answer is `none`.
    [CC art. 1595] «Cuando se ha encargado cierta obra a una persona por razón de sus cualidades personales, el contrato se rescinde por la muerte de esta persona. En este caso el propietario debe
    abonar a los herederos del constructor, a proporción del precio convenido, el valor de la parte de obra ejecutada y de los materiales preparados, siempre que de estos materiales
    reporte algún beneficio. Lo mismo se entenderá si el que contrató la obra no puede acabarla por alguna causa independiente de su voluntad.» -/
def dueOnDeath (chosenForQualities : Bool) (partDone preparedMaterials : NatCents) (materialsUseful : Bool) : Option NatCents :=
  if chosenForQualities then some (partDone + if materialsUseful then preparedMaterials else 0) else none

theorem death_example :
    dueOnDeath true (euros 4000) (euros 700) false = some (euros 4000) ∧ dueOnDeath true (euros 4000) (euros 700) true = some (euros 4700) := by decide

/-- [CC art. 1596] «El contratista es responsable del trabajo ejecutado por las personas que ocupare en la obra.» -/
def contractorAnswers (ownFault helpersFault : Bool) : Bool := ownFault || helpersFault

/-- What those who put work or materials into a lump-sum work can get from the owner when the contractor does not pay them: up to what the owner owes the
    contractor on the day of the claim. [CC art. 1597] «Los que ponen su trabajo y materiales en una obra ajustada alzadamente por el contratista, no tienen acción contra el dueño de ella sino hasta la
    cantidad que éste adeude a aquél cuando se hace la reclamación.» -/
def directClaim (lumpSum : Bool) (owedToClaimant ownerStillOwes : NatCents) : Option NatCents :=
  if lumpSum then some (min owedToClaimant ownerStillOwes) else none

/-- An owner who has paid the contractor in full owes his workers nothing; and one who has not never pays twice. -/
theorem direct_claim_bounds (c o x : NatCents) (h : directClaim true c o = some x) : x ≤ c ∧ x ≤ o ∧ directClaim true c 0 = some 0 := by
  simp only [directClaim, ite_true, Option.some.injEq] at *
  unfold NatCents at *
  omega

/-- How "to the satisfaction of the owner" is judged. [CC art. 1598] «Cuando se conviniere que la obra se ha de hacer a satisfacción del propietario, se entiende reservada la aprobación, a falta de
    conformidad, al juicio pericial correspondiente. Si la persona que ha de aprobar la obra es un tercero, se estará a lo que éste decida.» -/
inductive Approver where
  | owner | thirdPerson
  deriving DecidableEq, Repr

def approved (who : Approver) (theirWord expertFinds : Bool) : Bool :=
  match who with
  | .owner => theirWord || expertFinds
  | .thirdPerson => theirWord

/-- The unwilling owner is overruled by experts, the unwilling third person is not. -/
theorem owner_is_not_the_last_judge : approved .owner false true = true ∧ approved .thirdPerson false true = false := ⟨rfl, rfl⟩

/-- When the price falls due. [CC art. 1599] «Si no hubiere pacto o costumbre en contrario, el precio de la obra deberá pagarse al hacerse la entrega.» -/
def priceDue (agreedOrCustomary : Option Date) (delivery : Date) : Date := agreedOrCustomary.getD delivery

/-- Whether the maker can hold the thing until he is paid. [CC art. 1600] «El que ha ejecutado una obra en cosa mueble tiene el derecho de retenerla en prenda hasta que se le pague.» -/
def mayRetain (movable paid : Bool) : Bool := movable && !paid

/-- The repairer of a car may keep it, the builder of a house may not on this ground. -/
theorem retention_is_for_movables : mayRetain true false = true ∧ mayRetain false false = false := ⟨rfl, rfl⟩

/-! ## Ruin of a building under the Civil Code -/

inductive RuinCause where
  /-- Defect of the construction. -/
  | construction
  /-- Defect of the ground or of the direction. -/
  | groundOrDirection
  /-- The contractor did not keep the terms of the contract. -/
  | breachOfContract
  deriving DecidableEq, Repr

inductive Answerable where
  | contractor | architect
  deriving DecidableEq, Repr

/-- [CC art. 1591] «El contratista de un edificio que se arruinase por vicios de la construcción, responde de los daños y perjuicios si la ruina tuviere lugar dentro de diez años, contados desde que concluyó
    la construcción; igual responsabilidad, y por el mismo tiempo, tendrá el arquitecto que la dirigiere, si se debe la ruina a vicio del suelo o de la dirección. Si la causa fuere la falta del
    contratista a las condiciones del contrato, la acción de indemnización durará quince años.» -/
def answerable : RuinCause → Answerable
  | .construction => .contractor
  | .groundOrDirection => .architect
  | .breachOfContract => .contractor

/-- Whether this article governs a ruined building; `underBuildingAct`: `Buildings.actApplies`. Works whose licence was asked before 6 May 2000, and the small ones outside the scope of
    Ley 38/1999, have only this rule. For works under that act it is left open (`none`): neither text says whether art. 1591 survives beside it, and the act repeals only
    what contradicts it: [L:1999:38 art. dd-1] «Quedan derogadas todas las disposiciones de igual o inferior rango que se opongan a lo dispuesto en esta Ley.» -/
def ruinRuleGoverns (underBuildingAct : Bool) : Option Bool := if underBuildingAct then none else some true

/-- Last day on which the ruin must have happened, for defects of construction, ground or direction: [CC art. 1591] «si la ruina tuviere lugar dentro de diez años, contados desde que
    concluyó la construcción» -/
def ruinEnds (finished : Date) : Date := civilExpiry finished (.years 10)

/-- Last day of the claim for breach of the terms of the contract: [CC art. 1591] «la acción de indemnización durará quince años». The start is not stated; the end of the works, named for
    the ten years, is read here too. -/
def breachClaimEnds (finished : Date) : Date := civilExpiry finished (.years 15)

/-- Whether the claim for a building that fell on day `ruin` is open on day `on`. `none`: the ruin came in time, and the article sets no time for the claim; the general term is
    [CC art. 1964] «Las acciones personales que no tengan plazo especial prescriben a los cinco años desde que pueda exigirse el cumplimiento de la obligación.» -/
def ruinClaimOpen (c : RuinCause) (finished ruin on : Date) : Option Bool :=
  match c with
  | .breachOfContract => some (decide (ruin ≤ on) && decide (on ≤ breachClaimEnds finished))
  | _ => if ruin ≤ ruinEnds finished then none else some false

/-- FINDING: the two terms of art. 1591 measure different things: in the first ten years the *ruin* must happen, whatever the day of the claim; the fifteen years are the life of the *claim*. The
    article sets no time for the claim after a ruin in the tenth year. This rests on the letter (the ruin must "take place" within ten years, the action "lasts" fifteen). -/
theorem two_terms_measure_different_things :
    ruinClaimOpen .construction ⟨1998, 5, 4⟩ ⟨2008, 5, 4⟩ ⟨2012, 5, 4⟩ = none ∧
    ruinClaimOpen .construction ⟨1998, 5, 4⟩ ⟨2010, 5, 4⟩ ⟨2012, 5, 4⟩ = some false ∧
    ruinClaimOpen .breachOfContract ⟨1998, 5, 4⟩ ⟨2010, 5, 4⟩ ⟨2012, 5, 4⟩ = some true ∧
    ruinClaimOpen .breachOfContract ⟨1998, 5, 4⟩ ⟨2010, 5, 4⟩ ⟨2013, 5, 5⟩ = some false := by decide

/-- The claim for breach can still be brought after the last day on which a ruin counts for the other causes. -/
theorem breach_lives_longer (f : Date) (r : Real f) : ruinEnds f ≤ breachClaimEnds f :=
  addMonths_mono f r (by decide : 12 * 10 ≤ 12 * 15)

end SpanishLaw.Civil.Works
