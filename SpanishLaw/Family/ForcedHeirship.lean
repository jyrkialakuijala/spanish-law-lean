import SpanishLaw.Family.IntestateSuccession

/-!
# Forced heirship

The *legítima* of descendants and ascendants, the *mejora*, the usufruct of the surviving spouse, the mass on which they are computed, the
reduction of dispositions, the forced heir who was passed over, and the payment of a portion in money.

COVERS CC 806-810, 813-825, 828-830, 832-847
LEFT OUT CC 809: whether a separated spouse lowers the portion of the ascendants; the caller enters only a spouse with rights
LEFT OUT CC 814: number of the persons who represent, and the parts of several forced heirs passed over; see `Family/IntestateSuccession`
LEFT OUT CC 816: agreements on a future portion, in `Family/SuccessionAgreements`
LEFT OUT CC 821: the sale at auction if nobody uses the right to the land
LEFT OUT CC 822: how the right of the disabled heir and those of artt. 1406 and 1407 live side by side
LEFT OUT CC 832: payment of the *mejora* in goods of the estate, with the equality of artt. 1061 and 1062
LEFT OUT CC 842: the division follows artt. 1058-1063, in `Family/Partition`
-/

namespace SpanishLaw.Family.ForcedHeirship

open SpanishLaw.Core
open SpanishLaw.Family.IntestateSuccession (Marriage)

/-! ## The portions -/

/-- Who survives. `descendants` counts the stirpes that take; `ascendants` tells whether some take; `spouse` whether there is a surviving
    spouse with rights (`spouseHasUsufruct`).
    [CC art. 807] «Son herederos forzosos: 1.° Los hijos y descendientes respecto de sus padres y ascendientes. 2.° A falta de los anteriores,
    los padres y ascendientes respecto de sus hijos y descendientes. 3.° El viudo o viuda en la forma y medida que establece este Código.»
    Siblings are not among them. -/
structure Survivors where
  descendants : Nat
  ascendants : Bool
  spouse : Bool
  deriving DecidableEq, Repr

/-- The part that the law reserves in ownership, as a fraction of the mass.
    [CC art. 806] «Legítima es la porción de bienes de que el testador no puede disponer por haberla reservado la ley a determinados herederos,
    llamados por esto herederos forzosos.»
    [CC art. 808] «Constituyen la legítima de los hijos y descendientes las dos terceras partes del haber hereditario de los progenitores.»
    [CC art. 809] «Constituye la legítima de los padres o ascendientes la mitad del haber hereditario de los hijos y descendientes salvo el caso
    en que concurrieren con el cónyuge viudo del descendiente causante, en cuyo supuesto será de una tercera parte de la herencia.» -/
def reserved (s : Survivors) : Rat :=
  if s.descendants ≠ 0 then 2 / 3
  else if s.ascendants then (if s.spouse then 1 / 3 else 1 / 2)
  else 0

/-- *Tercio de mejora*: the part of the reserve that the testator may distribute unequally, among descendants only.
    [CC art. 808] «podrán estos disponer de una parte de las dos que forman la legítima, para aplicarla como mejora a sus hijos o
    descendientes»
    [CC art. 823] «El padre o la madre podrán disponer en concepto de mejora a favor de alguno o algunos de sus hijos o descendientes, ya lo sean
    por naturaleza ya por adopción, de una de las dos terceras partes destinadas a legítima.» -/
def improvement (s : Survivors) : Rat := if s.descendants ≠ 0 then 1 / 3 else 0

/-- The part of free disposal, in ownership. [CC art. 808] «La tercera parte restante será de libre disposición.»
    [CC art. 763] «El que no tuviere herederos forzosos puede disponer por testamento de todos sus bienes o de parte de ellos en favor de
    cualquiera persona que tenga capacidad para adquirirlos.» -/
def free (s : Survivors) : Rat := 1 - reserved s

/-- The usufruct of the surviving spouse, as a fraction of the mass. Reading adopted: the mass of art. 818 also where the articles say
    *herencia*, since the spouse is a forced heir (art. 807).
    [CC art. 834] «si concurre a la herencia con hijos o descendientes, tendrá derecho al usufructo del tercio destinado a mejora»
    [CC art. 837] «No existiendo descendientes, pero sí ascendientes, el cónyuge sobreviviente tendrá derecho al usufructo de la mitad de la
    herencia.»
    [CC art. 838] «No existiendo descendientes ni ascendientes el cónyuge sobreviviente tendrá derecho al usufructo de los dos tercios de la
    herencia.» -/
def usufruct (s : Survivors) : Rat :=
  if !s.spouse then 0
  else if s.descendants ≠ 0 then 1 / 3
  else if s.ascendants then 1 / 2
  else 2 / 3

/-- The portions in ownership make the whole, and at least a third can always be given to anybody. -/
theorem portions_make_the_whole (s : Survivors) : reserved s + free s = 1 ∧ 1 / 3 ≤ free s := by
  unfold free reserved
  repeat' split
  all_goals constructor <;> grind

/-- The number of children does not change the reserve of the class, only what each of them gets. -/
theorem reserve_does_not_grow (m n : Nat) (a b s t : Bool) (hm : m ≠ 0) (hn : n ≠ 0) :
    reserved ⟨m, a, s⟩ = reserved ⟨n, b, t⟩ := by simp [reserved, hm, hn]

/-- A surviving spouse takes a sixth from the reserve of the ascendants, and adds it to the part of free disposal. -/
theorem spouse_lowers_the_ascendants :
    reserved ⟨0, true, false⟩ - reserved ⟨0, true, true⟩ = 1 / 6 ∧ free ⟨0, true, true⟩ = 2 / 3 := by decide +kernel

/-- The usufruct never needs the strict reserve of the descendants, nor the reserve of the ascendants: it fits in the rest. -/
theorem usufruct_fits (s : Survivors) : usufruct s ≤ 1 - (reserved s - improvement s) := by
  obtain ⟨d, a, p⟩ := s
  by_cases hd : d = 0 <;> cases a <;> cases p <;> simp [usufruct, reserved, improvement, hd] <;> grind

/-- What each stirps can claim at least, when the testator has given `improved` of the improvement third to others.
    [CC art. 985] «Si la parte repudiada fuere la legítima, sucederán en ella los coherederos por su derecho propio, y no por el derecho de
    acrecer.» So a child who repudiates is not counted. -/
def claimOfEach (s : Survivors) (improved : Rat) : Rat :=
  if s.descendants = 0 then 0 else (2 / 3 - improved) / s.descendants

/-- *Legítima estricta*: a third in equal parts. -/
def strictPortion (n : Nat) : Rat := claimOfEach ⟨n, false, false⟩ (1 / 3)

/-- With two children a testator can leave one five sixths and the other one sixth. -/
theorem most_unequal_distribution : strictPortion 2 = 1 / 6 ∧ strictPortion 2 + 1 / 3 + 1 / 3 = 5 / 6 := by decide +kernel

/-- Mass 300, three children, a widow: 200 are reserved, 100 of them for improvement. Each child has 66 2/3, or 33 1/3 if the improvement went
    to the others; the widow has the usufruct of 100. With two parents instead of children: 50 to each parent and the usufruct of 150, and
    without a widow 75 to each parent. -/
theorem portions_example :
    let s : Survivors := ⟨3, false, true⟩
    300 * reserved s = 200 ∧ 300 * improvement s = 100 ∧ 300 * claimOfEach s 0 = 200 / 3 ∧ 300 * claimOfEach s (1 / 3) = 100 / 3 ∧
    300 * usufruct s = 100 ∧ 300 * reserved ⟨0, true, true⟩ / 2 = 50 ∧ 300 * usufruct ⟨0, true, true⟩ = 150 ∧
    300 * reserved ⟨0, true, false⟩ / 2 = 75 := by decide +kernel

/-- [CC art. 810] «La legítima reservada a los padres se dividirá entre los dos por partes iguales; si uno de ellos hubiere muerto, recaerá toda en
    el sobreviviente.» Among further ascendants: «en igual grado, de las líneas paterna y materna, se dividirá la herencia por mitad
    entre ambas líneas. Si los ascendientes fueren de grado diferente, corresponderá por entero a los más próximos de una u otra línea.»
    That division is `IntestateSuccession.ascendantShares`. -/
def parentClaim (parentsAlive : Nat) (spouse : Bool) : Rat :=
  if parentsAlive = 0 then 0 else reserved ⟨0, true, spouse⟩ / parentsAlive

/-! ## The surviving spouse -/

/-- What the letter of the articles asks of the spouse. Only art. 834 speaks of separation.
    [CC art. 834] «El cónyuge que al morir su consorte no se hallase separado de éste legalmente o de hecho» -/
def usufructByLetter (descendants : Nat) (ascendants : Bool) (m : Marriage) : Rat :=
  if descendants ≠ 0 ∧ !m.keepsRights then 0 else usufruct ⟨descendants, ascendants, true⟩

/-- Reading adopted: a separation ends the usufruct in every case. Art. 835 lets the reconciled spouse keep the rights without
    distinguishing the cases, and art. 945 excludes the separated spouse from the intestate succession.
    [CC art. 835] «el sobreviviente conservará sus derechos» -/
def spouseHasUsufruct (m : Marriage) : Bool := m.keepsRights

/-- FINDING: by the letter, a separated spouse has no usufruct beside descendants, and has two thirds if there are neither descendants nor
    ascendants: artt. 837 and 838 do not repeat the condition of art. 834. The adopted reading gives nothing in both cases. -/
theorem separated_spouse_by_letter :
    let separated : Marriage := ⟨true, true, false⟩
    usufructByLetter 1 false separated = 0 ∧ usufructByLetter 0 false separated = 2 / 3 ∧ spouseHasUsufruct separated = false := by
  decide +kernel

/-- How the heirs may satisfy the usufruct.
    [CC art. 839] «Los herederos podrán satisfacer al cónyuge su parte de usufructo, asignándole una renta vitalicia, los productos de determinados
    bienes, o un capital en efectivo, procediendo de mutuo acuerdo y, en su defecto, por virtud de mandato judicial.» «Mientras esto no se
    realice, estarán afectos todos los bienes de la herencia al pago de la parte de usufructo que corresponda al cónyuge.»
    [CC art. 840] «Cuando el cónyuge viudo concurra con hijos sólo del causante, podrá exigir que su derecho de usufructo le sea satisfecho, a
    elección de los hijos, asignándole un capital en dinero o un lote de bienes hereditarios.» -/
inductive Commutation where
  | lifeAnnuity | proceeds | capital | lotOfGoods
  deriving DecidableEq, Repr

inductive Basis where
  | agreement
  /-- The heirs ask and the court orders, for want of an agreement. -/
  | courtOrder
  /-- The spouse demands it; the children then choose between the two ways of art. 840. -/
  | demandOfSpouse (childrenOnlyOfDeceased : Bool)
  deriving DecidableEq, Repr

/-- Reading adopted: by agreement the spouse can also take a lot of goods, which art. 839 does not name and nothing forbids. -/
def commutationOpen (c : Commutation) : Basis → Bool
  | .agreement => true
  | .courtOrder => c != .lotOfGoods
  | .demandOfSpouse onlyOfDeceased => onlyOfDeceased && (c == .capital || c == .lotOfGoods)

/-- The spouse can force a commutation only against children who are not common. -/
theorem spouse_forces_only_stepchildren (c : Commutation) : commutationOpen c (.demandOfSpouse false) = false := by
  cases c <;> rfl

/-! ## The mass -/

/-- Values in cents or in any other unit; fractions of them are exact. Assets and debts are those at the death (art. 818). For the gifts that
    article names no day; art. 1045 takes, for collation, the time of the valuation of the estate. Not in the gifts: what never counts, such as
    the expenses of art. 1041 (`Family/Collation`). -/
structure Estate where
  assets : Rat
  /-- Debts and charges, without those that the will creates. -/
  debts : Rat
  giftsToForcedHeirs : Rat
  giftsToOthers : Rat

def nonneg (x : Rat) : Rat := if x < 0 then 0 else x

def Estate.net (e : Estate) : Rat := nonneg (e.assets - e.debts)

/-- The mass by the letter of the article: only gifts subject to collation, which are those to forced heirs (art. 1035), and strictly only
    where several of them concur.
    [CC art. 818] «Para fijar la legítima se atenderá al valor de los bienes que quedaren a la muerte del testador, con deducción de las deudas y
    cargas, sin comprender entre ellas las impuestas en el testamento. Al valor líquido de los bienes hereditarios se agregará el de las donaciones
    colacionables.» -/
def Estate.massByLetter (e : Estate) : Rat := e.net + e.giftsToForcedHeirs

/-- The mass with all gifts. Reading adopted, since the gifts to others are charged to the free part and cut to it.
    [CC art. 819] «Las donaciones hechas a extraños se imputarán a la parte libre de que el testador hubiese podido disponer por su última
    voluntad.» «En cuanto fueren inoficiosas o excedieren de la cuota disponible, se reducirán según las reglas de los artículos siguientes.» -/
def Estate.mass (e : Estate) : Rat := e.net + e.giftsToForcedHeirs + e.giftsToOthers

theorem massByLetter_le (e : Estate) (h : 0 ≤ e.giftsToOthers) : e.massByLetter ≤ e.mass := by
  unfold Estate.mass Estate.massByLetter; grind

/-- FINDING: art. 818 adds only the gifts subject to collation, and art. 819 measures the gifts to strangers by the free part. Who gives 90 to a
    stranger and dies with nothing, leaving a child, leaves by the letter a mass of 0 and a reserve of 0, so that nothing could be reduced;
    with all gifts the reserve is 60. The code follows the second reading. -/
theorem stranger_gift_outside_the_mass :
    let e : Estate := ⟨0, 0, 0, 90⟩
    reserved ⟨1, false, false⟩ * e.massByLetter = 0 ∧ reserved ⟨1, false, false⟩ * e.mass = 60 := by decide +kernel

/-- More debts than goods at death do not eat into the gifts: the net value is zero, not negative. -/
theorem insolvent_estate (e : Estate) (h : e.assets < e.debts) : e.mass = e.giftsToForcedHeirs + e.giftsToOthers := by
  unfold Estate.mass Estate.net nonneg; split <;> grind

/-! ## Supplement and reduction -/

/-- What the forced heirs lack when they have received `got`.
    [CC art. 815] «El heredero forzoso a quien el testador haya dejado por cualquier título menos de la legítima que le corresponda, podrá pedir
    el complemento de la misma.»
    [CC art. 819] «Las donaciones hechas a los hijos, que no tengan el concepto de mejoras, se imputarán en su legítima.» Such gifts belong
    to `got`. -/
def lack (portion mass got : Rat) : Rat := nonneg (portion * mass - got)

/-- What is taken from each disposition when `x` is lacking and they are cut one after the other. -/
def cut : Rat → List Rat → List Rat
  | _, [] => []
  | x, g :: gs => (if x ≤ g then x else g) :: cut (if x ≤ g then 0 else x - g) gs

/-- The order of reduction: the institution of heir, the ordinary legacies, the preferred ones, the gifts from the latest to the first.
    [CC art. 814] «Se reducirá la institución de heredero antes que los legados, mejoras y demás disposiciones testamentarias.»
    [CC art. 817] «Las disposiciones testamentarias que mengüen la legítima de los herederos forzosos se reducirán, a petición de éstos, en lo que
    fueren inoficiosas o excesivas.»
    [CC art. 820] «Se respetarán las donaciones mientras pueda cubrirse la legítima, reduciendo o anulando, si necesario fuere, las mandas hechas
    en testamento.» «Si el testador hubiere dispuesto que se pague cierto legado con preferencia a otros, no sufrirá aquél reducción sino después
    de haberse aplicado éstos por entero al pago de la legítima.»
    [CC art. 656] «Si, siendo dos o más las donaciones, no cupieren todas en la parte disponible, se suprimirán o reducirán en cuanto al exceso
    las de fecha más reciente.» -/
def inOrder (institution ordinaryLegacies preferredLegacies : Rat) (giftsLatestFirst : List Rat) : List Rat :=
  institution :: ordinaryLegacies :: preferredLegacies :: giftsLatestFirst

/-- What is taken from an ordinary legacy of the value `v` when `x` is taken from all of them, worth `sum`.
    [CC art. 820] «La reducción de éstas se hará a prorrata, sin distinción alguna.» -/
def cutOfLegacy (x sum v : Rat) : Rat := x * v / sum

private theorem sum_mul (l : List Rat) (c : Rat) : (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- The parts of the legacies add up to what they must yield. -/
theorem cutOfLegacy_sum (x : Rat) (vs : List Rat) (h : vs.sum ≠ 0) : (vs.map (cutOfLegacy x vs.sum)).sum = x := by
  have : cutOfLegacy x vs.sum = ((x / vs.sum) * ·) := by funext v; unfold cutOfLegacy; grind
  rw [this, sum_mul]; grind

theorem sum_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have h1 := h a (by simp)
      have h2 := ih fun x hx => h x (by simp [hx])
      simp only [List.sum_cons]; grind

/-- The dispositions yield what is lacking when they are worth enough, else everything. -/
theorem cut_sum (x : Rat) (gs : List Rat) (h0 : 0 ≤ x) (h : ∀ g ∈ gs, 0 ≤ g) :
    (cut x gs).sum = if x ≤ gs.sum then x else gs.sum := by
  induction gs generalizing x with
  | nil => simp only [cut, List.sum_nil]; grind
  | cons g gs ih =>
      have hg := h g (by simp)
      have ht : ∀ x ∈ gs, 0 ≤ x := fun x hx => h x (by simp [hx])
      have hs := sum_nonneg gs ht
      simp only [cut, List.sum_cons]
      by_cases hc : x ≤ g
      · simp only [hc, ite_true]; rw [ih 0 (by grind) ht]; grind
      · simp only [hc, ite_false]; rw [ih (x - g) (by grind) ht]; grind

theorem cut_zero (gs : List Rat) (h : ∀ g ∈ gs, 0 ≤ g) : ∀ c ∈ cut 0 gs, c = 0 := by
  induction gs with
  | nil => simp [cut]
  | cons g gs ih =>
      have hg := h g (by simp)
      simp only [cut, hg, ite_true, List.mem_cons]
      rintro c (hc | hc)
      · exact hc
      · exact ih (fun x hx => h x (by simp [hx])) c hc

/-- Whatever comes later in the order is untouched while the first covers what is lacking: a gift is safe while the will suffices, and an
    earlier gift while the later one does. -/
theorem later_in_order_is_safe (x g : Rat) (gs : List Rat) (h : x ≤ g) (hn : ∀ y ∈ gs, 0 ≤ y) :
    ∃ rest, cut x (g :: gs) = x :: rest ∧ ∀ c ∈ rest, c = 0 :=
  ⟨cut 0 gs, by simp [cut, h], cut_zero gs hn⟩

/-- Reduction always suffices. Whatever is given to others in the will (`willed`, at most what is left) and in life, cutting it in order
    recovers all that is lacking, and the others keep the free part exactly, if anything was lacking. -/
theorem reduction_restores_the_portion (net portion : Rat) (willed gifts : List Rat) (h1 : willed.sum ≤ net) (h3 : portion ≤ 1)
    (hw : ∀ g ∈ willed, 0 ≤ g) (hg : ∀ g ∈ gifts, 0 ≤ g) :
    let mass := net + gifts.sum
    let x := lack portion mass (net - willed.sum)
    let taken := (cut x (willed ++ gifts)).sum
    taken = x ∧ portion * mass ≤ net - willed.sum + taken ∧ (0 < x → willed.sum + gifts.sum - taken = (1 - portion) * mass) := by
  intro mass x taken
  have hW := sum_nonneg willed hw
  have hG := sum_nonneg gifts hg
  have hm : 0 ≤ mass := by simp only [mass]; grind
  have hr : portion * mass ≤ 1 * mass := Rat.mul_le_mul_of_nonneg_right h3 hm
  have hl : 0 ≤ x ∧ x ≤ willed.sum + gifts.sum ∧ portion * mass - (net - willed.sum) ≤ x ∧
      (0 < x → x = portion * mass - (net - willed.sum)) := by
    simp only [x, lack, nonneg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> grind
  have ht : taken = x := by
    simp only [taken]
    rw [cut_sum _ _ hl.1 (by intro g hx; rcases List.mem_append.mp hx with h | h; exact hw g h; exact hg g h), List.sum_append]
    simp [hl.2.1]
  refine ⟨ht, by rw [ht]; grind, fun hp => ?_⟩
  have := hl.2.2.2 hp
  rw [ht, this]; simp only [mass]; grind

/-- 60 left at death all to a friend as heir, a legacy of 30 out of it, gifts of 90 (last) and 60 (first), one child: the mass is 210 and 140
    are reserved. Heir and legatee lose all 60, the last donee 80 of 90, the first nothing. -/
theorem reduction_example :
    lack (reserved ⟨1, false, false⟩) (60 + 150) 0 = 140 ∧ cut 140 (inOrder 30 30 0 [90, 60]) = [30, 30, 0, 80, 0] := by decide +kernel

/-- 120 left at death all to a friend, two children, 60 given in life to the first and not as an improvement: the mass is 180 and each child has
    60. The first already has it, the second lacks 60, and the friend keeps 60, the free third. -/
theorem gift_is_an_advance :
    let mass := (Estate.mk 120 0 60 0).mass
    let each := claimOfEach ⟨2, false, false⟩ 0
    mass = 180 ∧ lack each mass 60 = 0 ∧ lack each mass 0 = 60 ∧ 120 - 60 = free ⟨2, false, false⟩ * mass := by decide +kernel

/-- The choice of the forced heirs when a usufruct or a life annuity was left.
    [CC art. 820] «Si la manda consiste en un usufructo o renta vitalicia, cuyo valor se tenga por superior a la parte disponible, los herederos
    forzosos podrán escoger entre cumplir la disposición testamentaria o entregar al legatario la parte de la herencia de que podía disponer
    libremente el testador.» -/
def heirsMayChoose (valueOfUsufruct disposable : Rat) : Bool := decide (disposable < valueOfUsufruct)

/-- Who keeps land that cannot well be divided when the legacy of it must be reduced. The two settle the difference in money.
    [CC art. 821] «quedará ésta para el legatario si la reducción no absorbe la mitad de su valor, y en caso contrario para los herederos
    forzosos» «El legatario que tenga derecho a legítima podrá retener toda la finca, con tal que su valor no supere, el importe de la porción
    disponible y de la cuota que le corresponda por legítima.» -/
def legateeKeepsLand (value reduction : Rat) (forcedHeir : Option (Rat × Rat)) : Bool :=
  decide (2 * reduction < value) || match forcedHeir with
    | some (disposable, own) => decide (value ≤ disposable + own)
    | none => false

/-- At exactly half the land goes to the forced heirs. -/
theorem half_goes_to_the_heirs (v : Rat) : legateeKeepsLand (2 * v) v none = false := by
  simp [legateeKeepsLand]

/-! ## The improvement -/

/-- How the testator or donor favoured a descendant. -/
inductive Favour where
  | gift
  | legacy
  deriving DecidableEq, Repr

/-- Whether the disposition counts as *mejora*. `fitsFree`: it fits in the part of free disposal.
    [CC art. 825] «Ninguna donación por contrato entre vivos, sea simple o por causa onerosa, en favor de hijos o descendientes, que sean
    herederos forzosos, se reputará mejora, si el donante no ha declarado de una manera expresa su voluntad de mejorar.»
    [CC art. 828] «La manda o legado hecho por el testador a uno de los hijos o descendientes no se reputará mejora sino cuando el testador haya
    declarado expresamente ser ésta su voluntad, o cuando no quepa en la parte libre.» -/
def isImprovement (f : Favour) (declared fitsFree : Bool) : Bool :=
  match f with
  | .gift => declared
  | .legacy => declared || !fitsFree

/-- Without an express word a legacy too large for the free part becomes an improvement, and a gift never does. -/
theorem silent_improvement_iff (f : Favour) (fits : Bool) : isImprovement f false fits = true ↔ f = .legacy ∧ fits = false := by
  cases f <;> cases fits <;> decide

/-- What the improved descendant must pay to the others in money when the improvement is a given thing.
    [CC art. 829] «Si el valor de ésta excediere del tercio destinado a la mejora y de la parte de legítima correspondiente al mejorado, deberá
    éste abonar la diferencia en metálico a los demás interesados.» -/
def excessOfThing (value improvementThird ownPortion : Rat) : Rat := nonneg (value - (improvementThird + ownPortion))

/-- [CC art. 830] «La facultad de mejorar no puede encomendarse a otro.» The exception is the spouse, or the other parent
    of common descendants, of art. 831, in `Family/SuccessionAgreements`. -/
def mayDelegateImprovement (toSpouseUnderArt831 : Bool) : Bool := toSpouseUnderArt831

/-- [CC art. 833] «El hijo o descendiente mejorado podrá renunciar a la herencia y aceptar la mejora.» -/
def mayAcceptImprovementAlone : Bool := true

/-! ## Burdens on the portion -/

/-- What a testator may want to lay on the portion of a forced heir. -/
inductive Burden where
  | condition
  | charge
  | substitution
  /-- The usufruct of the surviving spouse. -/
  | spouseUsufruct
  /-- The burden of artt. 782 and 808: the strict portion of the others goes to a forced heir with a disability. -/
  | forDisabledHeir (beneficiaryDisabled burdenedDisabled : Bool)
  /-- A burden for forced heirs or their descendants. -/
  | forForcedHeirsOrTheirs
  deriving DecidableEq, Repr

/-- On the strict portion.
    [CC art. 813] «El testador no podrá privar a los herederos de su legítima sino en los casos expresamente determinados por la ley. Tampoco podrá
    imponer sobre ella gravamen, ni condición, ni sustitución de ninguna especie, salvo lo dispuesto en cuanto al usufructo del viudo y lo
    establecido en los artículos 782 y 808.»
    [CC art. 808] «Cuando alguno o varios de los legitimarios se encontraren en una situación de discapacidad, el testador podrá disponer a su favor
    de la legítima estricta de los demás legitimarios sin discapacidad.» -/
def allowedOnStrictPortion : Burden → Bool
  | .spouseUsufruct => true
  | .forDisabledHeir beneficiary burdened => beneficiary && !burdened
  | _ => false

/-- On the improvement third. [CC art. 824] «No podrán imponerse sobre la mejora otros gravámenes que los que se establezcan en favor de los
    legitimarios o sus descendientes.» -/
def allowedOnImprovement : Burden → Bool
  | .forForcedHeirsOrTheirs | .spouseUsufruct | .forDisabledHeir _ _ => true
  | _ => false

theorem strict_portion_is_better_guarded (b : Burden) (h : allowedOnStrictPortion b = true) : allowedOnImprovement b = true := by
  cases b <;> simp_all [allowedOnStrictPortion, allowedOnImprovement]

/-- What the favoured heir may do with the strict portion of the others.
    [CC art. 808] «salvo disposición contraria del testador, lo así recibido por el hijo beneficiado quedará gravado con sustitución fideicomisaria
    de residuo a favor de los que hubieren visto afectada su legítima estricta y no podrá aquel disponer de tales bienes ni a título gratuito ni
    por acto mortis causa.» -/
def favouredHeirMayDispose (testatorAllowed gratuitousOrAtDeath : Bool) : Bool := testatorAllowed || !gratuitousOrAtDeath

/-- Who must prove, when the child attacks the burden. [CC art. 808] «corresponderá al hijo que impugne el gravamen de su legítima estricta
    acreditar que no concurre causa que la justifique» So the burden stands while nothing is proved. -/
def burdenStands (noCauseProved : Finding) : Bool := !noCauseProved.isEstablished

theorem burden_stands_in_doubt : burdenStands .unassessed = true := rfl

/-- The right to live on in the home of a forced heir with a disability. -/
structure Habitation where
  forcedHeirWithDisability : Bool
  livedTogetherAtDeath : Bool
  givenByOwner : Bool
  needsIt : Bool
  /-- The testator disposed otherwise, or excluded the heir expressly. -/
  excludedByWill : Bool
  deriving DecidableEq, Repr

/-- A gift or legacy of the right on the usual home is left out of the computation.
    [CC art. 822] «La donación o legado de un derecho de habitación sobre la vivienda habitual que su titular haga a favor de un legitimario que se
    encuentre en una situación de discapacidad, no se computará para el cálculo de las legítimas si en el momento del fallecimiento ambos
    estuvieren conviviendo en ella.» -/
def Habitation.leftOutOfMass (h : Habitation) : Bool := h.givenByOwner && h.forcedHeirWithDisability && h.livedTogetherAtDeath

/-- The law gives the right if the owner did not.
    [CC art. 822] «Este derecho de habitación se atribuirá por ministerio de la ley en las mismas condiciones al legitimario que se halle en la
    situación prevista en el párrafo anterior, que lo necesite y que estuviere conviviendo con el fallecido, a menos que el testador hubiera
    dispuesto otra cosa o lo hubiera excluido expresamente, pero su titular no podrá impedir que continúen conviviendo los demás legitimarios
    mientras lo necesiten.» «El derecho a que se refieren los dos párrafos anteriores será intransmisible.» -/
def Habitation.byLaw (h : Habitation) : Bool :=
  h.forcedHeirWithDisability && h.livedTogetherAtDeath && h.needsIt && !h.excludedByWill

/-- Need is asked for the right given by law, not for the one that the owner gives. -/
theorem need_only_for_the_right_by_law :
    (Habitation.mk true true true false false).leftOutOfMass = true ∧ (Habitation.mk true true true false false).byLaw = false := ⟨rfl, rfl⟩

/-! ## The forced heir passed over -/

/-- What happens to the will. -/
inductive Effect where
  /-- The will stands and no portion is touched. -/
  | none
  /-- The heir gets the portion; the institution of heir is reduced first. -/
  | portionOnly
  /-- The institution of heir falls; legacies and improvements stand as far as they are not excessive. -/
  | institutionVoid
  /-- All dispositions on property fall. -/
  | allDispositionsVoid
  deriving DecidableEq, Repr

/-- A forced heir of whom the will says nothing (*preterición*). -/
structure Omission where
  descendant : Bool
  /-- The testator left the heir out knowingly; a court must find it. -/
  intentional : Bool
  allDescendantsOmitted : Bool
  diedBeforeTestator : Bool
  /-- A descendant of a descendant who was not passed over. -/
  parentNotOmitted : Bool
  deriving DecidableEq, Repr

/-- [CC art. 814] «La preterición de un heredero forzoso no perjudica la legítima.» «Sin embargo, la preterición no intencional de hijos o
    descendientes producirá los siguientes efectos: 1.° Si resultaren preteridos todos, se anularán las disposiciones testamentarias de contenido
    patrimonial. 2.° En otro caso, se anulará la institución de herederos, pero valdrán las mandas y mejoras ordenadas por cualquier título, en
    cuanto unas y otras no sean inoficiosas.» «Los descendientes de otro descendiente que no hubiere sido preterido, representan a éste en la
    herencia del ascendiente y no se consideran preteridos. Si los herederos forzosos preteridos mueren antes que el testador, el testamento
    surtirá todos sus efectos.» Descendants of a forgotten child who died before are forced heirs themselves: ask again for them. If the
    spouse was made heir, `spouseInstitutionLost` takes the place of the last effects for
    that institution. -/
def Omission.effect (o : Omission) : Effect :=
  if o.diedBeforeTestator || o.parentNotOmitted then .none
  else if o.intentional || !o.descendant then .portionOnly
  else if o.allDescendantsOmitted then .allDispositionsVoid
  else .institutionVoid

/-- The part of the institution of the spouse that falls. `harm` is what the portions lack because of it.
    [CC art. 814] «No obstante, la institución de heredero a favor del cónyuge sólo se anulará en cuanto perjudique a las legítimas.» -/
def spouseInstitutionLost (instituted harm : Rat) : Rat := if harm ≤ instituted then harm else instituted

/-- Who is forgotten breaks the will, who is remembered with a trifle or left out on purpose does not. One of three children forgotten
    voids the institution of heir, so that the free part too goes by law; the same child left one cent can ask only for the supplement to the
    portion (art. 815), like the child whom the testator knowingly passed over. -/
theorem forgotten_child_gets_more :
    (Omission.mk true false false false false).effect = .institutionVoid ∧ (Omission.mk true true false false false).effect = .portionOnly := by
  decide

/-- An omitted parent never voids the institution of heir. -/
theorem omitted_ascendant (o : Omission) (h : o.descendant = false) : o.effect = .none ∨ o.effect = .portionOnly := by
  unfold Omission.effect; simp only [h]; split <;> simp

/-! ## Payment of the portion in money -/

/-- The testator, or the *contador-partidor*, gives the goods to one descendant and lets the others be paid in money. -/
structure CashOrder where
  opening : Date
  /-- When the decision was notified to those to be paid. -/
  notified : Option Date
  paid : Option Date
  /-- Ordered under art. 1056 to keep a business whole or the control of a company. -/
  forBusiness : Bool
  /-- Last day of the payment that the parties agreed on, or that the testator or the *contador-partidor* set for a business. -/
  otherTerm : Option Date
  confirmedByAll : Bool
  approved : Bool
  deriving DecidableEq, Repr

/-- [CC art. 841] «El testador, o el contador-partidor expresamente autorizado por aquél, podrá adjudicar todos los bienes hereditarios o parte de
    ellos a alguno de los hijos o descendientes ordenando que se pague en metálico la porción hereditaria de los demás legitimarios.»
    The divider appointed under art. 1057 may do the same. -/
def mayOrderCash (byTestator byAuthorisedDivider byAppointedDivider goodsToDescendant : Bool) : Bool :=
  goodsToDescendant && (byTestator || byAuthorisedDivider || byAppointedDivider)

/-- Last day to notify the decision. [CC art. 844] «La decisión de pago en metálico no producirá efectos si no se comunica a los perceptores en el
    plazo de un año desde la apertura de la sucesión.»
    [CC art. 1056] «No será de aplicación a la partición así realizada lo dispuesto en el artículo 843 y en el párrafo primero del artículo
    844.» -/
def CashOrder.noticeUntil (c : CashOrder) : Option Date := if c.forBusiness then none else some (civilExpiry c.opening (.years 1))

/-- Last day to pay. [CC art. 844] «El pago deberá hacerse en el plazo de otro año más, salvo pacto en contrario.» Reading adopted: the second year
    follows the first, so that the two run from the death.
    For a business the testator may set a term, [CC art. 1056] «siempre que éste no supere cinco años a contar desde el fallecimiento del
    testador». Reading adopted: a longer term is cut to the five years. Without a term the article gives none, and the answer is `none`; any
    forced heir can then ask for goods instead (`Family/Partition`). Art. 1056 sets aside the whole first paragraph of art. 844, so the
    notice, the second year and the guarantees; the second paragraph, on the lapse, holds for a business too. -/
def CashOrder.payUntil (c : CashOrder) : Option Date :=
  if c.forBusiness then c.otherTerm.map fun d => Date.min d (civilExpiry c.opening (.years 5))
  else some (c.otherTerm.getD (civilExpiry c.opening (.years 2)))

/-- Whether the power to pay in money still stands on day `today`; if not, the estate is divided by the general rules.
    [CC art. 843] «Salvo confirmación expresa de todos los hijos o descendientes la partición a que se refieren los dos artículos anteriores
    requerirá aprobación por el Secretario judicial o Notario.»
    [CC art. 844] «Transcurrido el plazo sin que el pago haya tenido lugar, caducará la facultad conferida a los hijos o descendientes por el
    testador o el contador-partidor y se procederá a repartir la herencia según las disposiciones generales sobre la partición.» -/
def CashOrder.stands (c : CashOrder) (today : Date) : Bool :=
  (c.forBusiness || c.confirmedByAll || c.approved) &&
  (match c.noticeUntil, c.notified with
    | none, _ => true
    | some last, some d => decide (d ≤ last)
    | some last, none => decide (today ≤ last)) &&
  (match c.payUntil with
    | none => true
    | some last => decide ((c.paid.getD today) ≤ last))

/-- The death on 10 March 2026: notice until 10 March 2027, payment until 10 March 2028. Paid in time but notified a day late, it has no
    effect. -/
theorem cash_example :
    let c : CashOrder := ⟨⟨2026, 3, 10⟩, some ⟨2027, 3, 10⟩, some ⟨2028, 3, 10⟩, false, none, false, true⟩
    c.noticeUntil = some ⟨2027, 3, 10⟩ ∧ c.payUntil = some ⟨2028, 3, 10⟩ ∧ c.stands ⟨2028, 4, 1⟩ = true ∧
    ({ c with notified := some ⟨2027, 3, 11⟩ } : CashOrder).stands ⟨2028, 4, 1⟩ = false := by decide

/-- Things that the payment in money leaves alone. [CC art. 845] «La opción de que tratan los artículos anteriores no afectará a los legados de cosa
    específica.» [CC art. 846] «Tampoco afectará a las disposiciones particionales del testador señaladas en cosas determinadas.» -/
def untouchedByCash (legacyOfSpecificThing partitionOfGivenThings : Bool) : Bool := legacyOfSpecificThing || partitionOfGivenThings

/-- Any single debtor can turn the money back into goods.
    [CC art. 842] «No obstante lo dispuesto en el artículo anterior, cualquiera de los hijos o descendientes obligados a pagar en metálico la cuota
    hereditaria de sus hermanos podrá exigir que dicha cuota sea satisfecha en bienes de la herencia» -/
def paidInGoods (demandedByDebtors : Nat) : Bool := decide (0 < demandedByDebtors)

/-- The sum owed. [CC art. 847] «Para fijar la suma que haya de abonarse a los hijos o descendientes se atenderá al valor que tuvieren los bienes al
    tiempo de liquidarles la porción correspondiente, teniendo en cuenta los frutos o rentas hasta entonces producidas. Desde la liquidación, el
    crédito metálico devengará el interés legal.» -/
def cashOwed (portion valueAtLiquidation fruitsSoFar : Rat) : Rat := portion * (valueAtLiquidation + fruitsSoFar)

/-- The risk of the goods is shared until the liquidation: whatever they gain, the others gain their portion of it. -/
theorem cash_follows_the_value (p v f g : Rat) : cashOwed p (v + g) f - cashOwed p v f = p * g := by unfold cashOwed; grind

/-- The answers of this module hold under the Civil Code only: in several regions the portions are different or none. -/
def reservedUnder (law : CivilLaw) (s : Survivors) : Option Rat := law.answer (reserved s)

end SpanishLaw.Family.ForcedHeirship
