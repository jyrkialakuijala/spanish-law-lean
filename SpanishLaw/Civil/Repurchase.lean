import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# The right to buy back and pre-emption by law (*retracto convencional y legal*)

The seller's reserved right to recover the thing, what he pays back, several sellers or heirs, fruits and burdens; the right of a co-owner
and of a neighbour of a small rural plot to take the place of the buyer, and that of a co-heir. The right of tenants is in the modules on leases, the wider one of neighbours with a priority farm
(Ley 19/1995: plots up to twice the smallest unit, one year) in `Preemption.lean`.

COVERS CC 1506-1525
COVERS CC 1067
LEFT OUT CC 1506: it only lists the ways in which a sale ends
LEFT OUT CC 1511: the buyer has all rights of the seller meanwhile
LEFT OUT CC 1512: creditors of the seller must first exhaust his goods; order of enforcement
LEFT OUT CC 1513: buyer of a share who acquired the whole through a sale of the indivisible thing
-/

namespace SpanishLaw.Civil.Repurchase

open SpanishLaw.Core

/-! ## Reserved by contract -/

/-- Months for which the right lasts. `agreed`: the term of the contract, in months.
    [CC art. 1508] «El derecho de que trata el artículo anterior durará, a falta de pacto expreso, cuatro años contados desde la fecha del
    contrato. En caso de estipulación, el plazo no podrá exceder de diez años.»
    Reading adopted: a longer term is cut to ten years; the article does not say what becomes of the excess. -/
def months (agreed : Option Nat) : Nat := match agreed with
  | none => 48
  | some m => min m 120

/-- Last day of the right. [CC art. 1507] «Tendrá lugar el retracto convencional cuando el vendedor se reserve el derecho de recuperar la cosa
    vendida, con obligación de cumplir lo expresado en el artículo 1.518 y lo demás que se hubiese pactado.» -/
def ends (contract : Date) (agreed : Option Nat) : Date := civilExpiry contract (.months (months agreed))

/-- No agreement carries the right beyond ten years from the contract. -/
theorem ten_years_at_most (contract : Date) (h : Real contract) (agreed : Option Nat) :
    ends contract agreed ≤ civilExpiry contract (.years 10) := by
  apply addMonths_mono contract h
  cases agreed <;> simp [months]
  omega

theorem duration_examples :
    ends ⟨2026, 5, 4⟩ none = ⟨2030, 5, 4⟩ ∧ ends ⟨2026, 5, 4⟩ (some 240) = ⟨2036, 5, 4⟩ ∧ ends ⟨2026, 5, 4⟩ (some 12) = ⟨2027, 5, 4⟩ := by
  decide

/-- What the one who takes the thing back has to pay. -/
structure Refund where
  price : NatCents
  /-- Costs of the contract and any other lawful payment made for the sale. -/
  contractCosts : NatCents
  /-- Necessary and useful expenses on the thing. -/
  necessaryAndUseful : NatCents
  deriving DecidableEq, Repr

/-- [CC art. 1518] «El vendedor no podrá hacer uso del derecho de retracto sin reembolsar al comprador el precio de la venta, y además: 1.º Los
    gastos del contrato y cualquier otro pago legítimo hecho para la venta. 2.º Los gastos necesarios y útiles hechos en la cosa vendida.»
    The same sum is due in the pre-emption by law: [CC art. 1525] «En el retracto legal tendrá lugar lo dispuesto en los artículos 1.511 y
    1.518.» -/
def Refund.total (r : Refund) : NatCents := r.price + r.contractCosts + r.necessaryAndUseful

/-- Whether the thing goes back to the seller. [CC art. 1509] «Si el vendedor no cumple lo prescrito en el artículo 1.518, el comprador
    adquirirá irrevocablemente el dominio de la cosa vendida.» -/
def recovers (contract : Date) (agreed : Option Nat) (on : Date) (r : Refund) (paid : NatCents) : Bool :=
  decide (on ≤ ends contract agreed) && decide (r.total ≤ paid)

/-- Offering the price alone does not bring the thing back when there were expenses. -/
theorem price_alone_is_not_enough (c on : Date) (a : Option Nat) (r : Refund) (h : 0 < r.contractCosts + r.necessaryAndUseful) :
    recovers c a on r r.price = false := by
  have : ¬ r.total ≤ r.price := by
    unfold Refund.total; unfold NatCents at *; omega
  simp [recovers, this]

/-- Whether the seller can turn against one who bought from the buyer. [CC art. 1510] «El vendedor podrá ejercitar su acción contra todo poseedor
    que traiga su derecho del comprador, aunque en el segundo contrato no se haya hecho mención del retracto convencional; salvo lo
    dispuesto en la Ley Hipotecaria respecto de terceros.» That law protects one who bought for value in good faith and is registered, if the
    cause is not in the Register: [LH art. 37] «Las acciones rescisorias, revocatorias y resolutorias no se darán contra tercero que haya
    inscrito los títulos de sus respectivos derechos conforme a lo prevenido en esta Ley. Se exceptúan de la regla contenida en el párrafo anterior: Primero. Las acciones rescisorias y resolutorias que
    deban su origen a causas que consten explícitamente en el Registro.» `protectedThird`: such a third person. -/
def reachesPossessor (rightInRegister protectedThird : Bool) : Bool := rightInRegister || !protectedThird

theorem registration_makes_it_follow_the_thing (t : Bool) : reachesPossessor true t = true ∧ reachesPossessor false true = false := ⟨rfl, rfl⟩

/-- How several persons came to stand on the seller's side. -/
inductive Sellers where
  /-- They sold together, in one contract, an undivided property; or the only seller left several heirs. -/
  | together
  /-- Each co-owner sold his share by himself. -/
  | separately
  deriving DecidableEq, Repr

/-- Whether one of them can use the right when the buyer insists on all or nothing: alone for his part, or with the others for the whole (`allAgree`).
    [CC art. 1514] «Cuando varios, conjuntamente y en un solo contrato, vendan una finca indivisa con pacto de retro, ninguno de ellos podrá
    ejercitar este derecho más que por su parte respectiva.»
    [CC art. 1515] «el comprador podrá exigir de todos los vendedores o coherederos que se pongan de acuerdo sobre la redención de la totalidad
    de la cosa vendida; y, si así no lo hicieren, no se podrá obligar al comprador al retracto parcial»
    [CC art. 1516] «podrá ejercitar, con la misma separación, el derecho de retracto por su porción respectiva, y el comprador no podrá obligarle
    a redimir la totalidad de la finca» -/
def partialRecovery (s : Sellers) (buyerInsistsOnWhole allAgree : Bool) : Bool :=
  match s with
  | .separately => true
  | .together => !buyerInsistsOnWhole || allAgree

/-- The form of the sale decides: the same co-owners are at the buyer's mercy if they signed one contract, free if they signed several. -/
theorem one_contract_or_several : partialRecovery .together true false = false ∧ partialRecovery .separately true false = true := ⟨rfl, rfl⟩

/-- Against the heirs of the buyer. [CC art. 1517] «Si el comprador dejare varios herederos, la acción de retracto no podrá ejercitarse contra cada
    uno sino por su parte respectiva, ora se halle indivisa, ora se haya distribuido entre ellos. Pero si se ha dividido la herencia, y la cosa
    vendida se ha adjudicado a uno de los herederos, la acción de retracto podrá intentarse contra él por el todo.» -/
def againstOneHeirForAll (thingAllottedToHim : Bool) : Bool := thingAllottedToHim

/-- The buyer's part of the fruits on the land when it is taken back. `days`: the days for which he had the land in the last year, counted from
    the anniversary of the sale; a year of 365 days, rounded down.
    [CC art. 1519] «Cuando al celebrarse la venta hubiese en la finca frutos manifiestos o nacidos, no se hará abono ni prorrateo de los que haya al
    tiempo del retracto. Si no los hubo al tiempo de la venta, y los hay al del retracto, se prorratearán entre el retrayente y el comprador,
    dando a éste la parte correspondiente al tiempo que poseyó la finca en el último año, a contar desde la venta.» -/
def buyersFruits (fruitsAtSale : Bool) (fruits days : Nat) : Nat := if fruitsAtSale then 0 else fruits * days / 365

theorem buyers_fruits_bounded (b : Bool) (f d : Nat) (h : d ≤ 365) : buyersFruits b f d ≤ f := by
  unfold buyersFruits
  split
  · omega
  · calc f * d / 365 ≤ f * 365 / 365 := Nat.div_le_div_right (Nat.mul_le_mul_left f h)
      _ = f := Nat.mul_div_cancel f (by decide)

/-- What the seller finds on the thing. [CC art. 1520] «El vendedor que recobre la cosa vendida, la recibirá libre de toda carga o hipoteca
    impuesta por el comprador, pero estará obligado a pasar por los arriendos que éste haya hecho de buena fe y según costumbre del lugar en que
    radique.» -/
inductive Burden where
  | mortgageOrCharge
  | lease (goodFaith localCustom : Bool)
  deriving DecidableEq, Repr

def Burden.survives : Burden → Bool
  | .mortgageOrCharge => false
  | .lease g c => g && c

/-! ## Given by law -/

/-- Why someone outside the sale may take the place of the buyer. -/
inductive Title where
  | coOwner
  | neighbour
  deriving DecidableEq, Repr

/-- How the thing was transferred. [CC art. 1521] «El retracto legal es el derecho de subrogarse, con las mismas condiciones estipuladas en el
    contrato, en lugar del que adquiere una cosa por compra o dación en pago.» -/
inductive Transfer where
  | sale | inPayment | gift | exchange | inheritance
  deriving DecidableEq, Repr

def Transfer.opensPreemption : Transfer → Bool
  | .sale | .inPayment => true
  | _ => false

/-- The plot next to that of the claimant. -/
structure Plot where
  rural : Bool
  squareMetres : Nat
  /-- Streams, ditches, ravines, roads or other apparent servitudes for the benefit of other plots lie between the two. -/
  separated : Bool
  deriving DecidableEq, Repr

/-- Whether the neighbour may step in; the transfer must be one that opens the right. [CC art. 1523] «También tendrán el derecho de retracto los propietarios de las tierras colindantes cuando se trate de la venta de una finca
    rústica cuya cabida no exceda de una hectárea. El derecho a que se refiere el párrafo anterior no es aplicable a las tierras colindantes que
    estuvieren separadas por arroyos, acequias, barrancos, caminos y otras servidumbres aparentes en provecho de otras fincas.» -/
def Plot.neighbourMayClaim (p : Plot) (t : Transfer) : Bool := t.opensPreemption && p.rural && decide (p.squareMetres ≤ 10000) && !p.separated

/-- [CC art. 1522] «El copropietario de una cosa común podrá usar del retracto en el caso de enajenarse a un extraño la parte de todos los demás
    condueños o de alguno de ellos.» -/
def coOwnerMayClaim (t : Transfer) (buyerIsCoOwner : Bool) : Bool := t.opensPreemption && !buyerIsCoOwner

theorem no_preemption_on_gifts (b : Bool) : coOwnerMayClaim .gift b = false := rfl

/-- One hectare still opens the neighbour's right, one square metre more does not. -/
theorem hectare_line : (⟨true, 10000, false⟩ : Plot).neighbourMayClaim .sale = true ∧ (⟨true, 10001, false⟩ : Plot).neighbourMayClaim .sale = false := by
  decide

/-- Day from which the nine days run, judged on day `on`: the registration if it has taken place by then, else the day on which the claimant knew of the sale. -/
def clockStart (registered known : Option Date) (on : Date) : Option Date := (registered.filter (fun r => decide (r ≤ on))).or known

/-- Whether the claim is in time on day `on`.
    [CC art. 1524] «No podrá ejercitarse el derecho de retracto legal sino dentro de nueve días, contados desde la inscripción en el Registro, y en su
    defecto, desde que el retrayente hubiera tenido conocimiento de la venta.» While neither has happened the time does not run. The nine days
    are days of the calendar. -/
def inTime (registered known : Option Date) (on : Date) : Bool :=
  match clockStart registered known on with
  | none => true
  | some d => decide (on ≤ civilExpiry d (.days 9))

/-- FINDING: after registration the nine days run against a co-owner who knows nothing of the sale. He can lose the right before he could
    have used it, and the later day of his knowledge changes nothing. -/
theorem registration_runs_against_the_ignorant (r k on : Date) (hr : r ≤ on) (h : civilExpiry r (.days 9) < on) :
    inTime (some r) none on = false ∧ inTime (some r) (some k) on = false := by
  have a : ¬ on ≤ civilExpiry r (.days 9) := by
    intro c
    have x : (civilExpiry r (.days 9)).toEpochDays < on.toEpochDays := h
    have y : on.toEpochDays ≤ (civilExpiry r (.days 9)).toEpochDays := c
    omega
  simp [inTime, clockStart, Option.filter, a, hr]

/-- FINDING: by the letter a late registration opens the time again. The co-owner who knew of the sale and let nine days go is out of time while
    the sale is unregistered, and in time again when it is registered: knowledge counts only [CC art. 1524] «en su defecto». This rests on the
    letter alone; the article does not deal with the sequence. -/
theorem late_registration_reopens :
    inTime none (some ⟨2026, 3, 2⟩) ⟨2026, 4, 15⟩ = false ∧
    inTime (some ⟨2026, 4, 10⟩) (some ⟨2026, 3, 2⟩) ⟨2026, 4, 15⟩ = true := by decide

/-- Who wins when both kinds of claimant come. [CC art. 1524] «El retracto de comuneros excluye el de colindantes.» -/
def wins (coOwner neighbour : Bool) : Option Title :=
  if coOwner then some .coOwner else if neighbour then some .neighbour else none

/-- A neighbour who claims: the area of his own land and the order of the request. -/
structure Neighbour where
  area : Nat
  order : Nat
  deriving DecidableEq, Repr

/-- Whether `a` is preferred to `b`. [CC art. 1523] «Si dos o más colindantes usan del retracto al mismo tiempo será preferido el que de ellos sea
    dueño de la tierra colindante de menor cabida; y si las dos la tuvieran igual, el que primero lo solicite.» -/
def preferred (a b : Neighbour) : Prop := a.area < b.area ∨ (a.area = b.area ∧ a.order < b.order)

instance (a b : Neighbour) : Decidable (preferred a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- The rule always decides between two who did not come at the same moment, and never both ways. -/
theorem preference_decides (a b : Neighbour) (h : a.order ≠ b.order) : (preferred a b ∨ preferred b a) ∧ ¬ (preferred a b ∧ preferred b a) := by
  unfold preferred; omega

/-- Share of one of several co-owners who claim, in parts of the thing sold. `mine` and `all` are the quotas of the claimant and of all
    claimants. [CC art. 1522] «Cuando dos o más copropietarios quieran usar del retracto, sólo podrán hacerlo a prorrata de la porción que tengan
    en la cosa común.» -/
def share (sold mine all : Nat) : Nat := sold * mine / all

theorem shares_do_not_exceed_what_was_sold (sold a b : Nat) : share sold a (a + b) + share sold b (a + b) ≤ sold := by
  unfold share
  by_cases h : a + b = 0
  · have : a = 0 := by omega
    have : b = 0 := by omega
    subst a; subst b; simp
  · have h' : 0 < a + b := by omega
    have e : sold * a + sold * b = sold * (a + b) := by rw [Nat.mul_add]
    have x := Nat.div_mul_le_self (sold * a) (a + b)
    have y := Nat.div_mul_le_self (sold * b) (a + b)
    apply Nat.le_of_mul_le_mul_right _ h'
    rw [Nat.add_mul]
    omega

/-! ## Co-heirs -/

/-- Last day on which a co-heir can take the place of a stranger who bought a share of the undivided estate; none runs before he is told.
    [CC art. 1067] «Si alguno de los herederos vendiere a un extraño su derecho hereditario antes de la partición, podrán todos o cualquiera de los
    coherederos subrogarse en lugar del comprador, reembolsándole el precio de la compra, con tal que lo verifiquen en término de un mes, a
    contar desde que esto se les haga saber.» -/
def coheirEnds (told : Option Date) : Option Date := told.map (civilExpiry · (.months 1))

/-- The co-heir has more time than the co-owner from the day on which each knew. -/
theorem coheir_has_longer (d : Date) (h : Real d) (hm : Modern d) :
    civilExpiry d (.days 9) ≤ civilExpiry d (.months 1) := by
  have a := addMonths_ge d h 1
  have b := toEpochDays_addDays d 9 (by unfold Modern at hm; omega)
  show (d.addDays (9 : Nat)).toEpochDays ≤ (d.addMonths 1).toEpochDays
  have c : ((9 : Nat) : Int) = 9 := rfl
  rw [c]; omega

end SpanishLaw.Civil.Repurchase
