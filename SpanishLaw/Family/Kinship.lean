/-!
# Lines and degrees of kinship

Civil Code, artt. 915-923. Kinship is computed on an explicit family tree. Adoption replaces the family of origin by the adoptive one
(art. 178), but not for the impediments to marriage: the tree in law and the tree by blood are kept apart.

COVERS CC 915-923
LEFT OUT CC 921, 922: representation and the double tie of art. 949 belong to the module on intestate succession
LEFT OUT CC 175: the conditions of adoption are in `Parenthood`; here only the use of affinity
-/

namespace SpanishLaw.Family.Kinship

/-! ## Paths and degrees -/

/-- A way from one relative to the other: `up` generations from the first to the common ancestor (*tronco común*), then `down`
    generations to the second. -/
structure Path where
  up : Nat
  down : Nat
  deriving DecidableEq, Repr

/-- [CC art. 916] «Se llama directa la constituida por la serie de grados entre personas que descienden una de otra. Y colateral la
    constituida por la serie de grados entre personas que no descienden unas de otras, pero que proceden de un tronco común.» -/
def Path.direct (p : Path) : Prop := p.up = 0 ∨ p.down = 0

instance (p : Path) : Decidable p.direct := inferInstanceAs (Decidable (_ ∨ _))

/-- [CC art. 917] «Se distingue la línea recta en descendente y ascendente.» «La segunda liga a una persona con aquellos de quienes
    desciende.» The first person of the path is the one from whom one looks: `true` where the other is an ancestor. -/
def Path.ascending (p : Path) : Bool := decide (p.down = 0) && decide (0 < p.up)

/-- [CC art. 915] «La proximidad del parentesco se determina por el número de generaciones. Cada generación forma un grado.»
    [CC art. 918] «En las líneas se cuentan tantos grados como generaciones o como personas, descontando la del progenitor. En la recta
    se sube únicamente hasta el tronco.» «En la colateral se sube hasta el tronco común y después se baja hasta la persona con quien se
    hace la computación.»
    [CC art. 919] «El cómputo de que trata el artículo anterior rige en todas las materias.» -/
def Path.degree (p : Path) : Nat := p.up + p.down

/-- All persons on the path, both ends and the common ancestor included. -/
def Path.persons (p : Path) : Nat := p.up + p.down + 1

def Path.reverse (p : Path) : Path := ⟨p.down, p.up⟩

/-- The two ways of counting in art. 918 agree: generations, or persons without the ancestor. -/
theorem generations_or_persons (p : Path) : p.degree = p.persons - 1 := rfl

theorem degree_reverse (p : Path) : p.reverse.degree = p.degree := Nat.add_comm ..

/-- There is no first degree in the collateral line. -/
theorem collateral_from_second (p : Path) (h : ¬ p.direct) : 2 ≤ p.degree := by
  unfold Path.direct at h; unfold Path.degree; omega

/-- Collaterals of the second degree are siblings and no one else; those of the third are uncle or aunt with nephew or niece. -/
theorem second_and_third_collateral (p : Path) (h : ¬ p.direct) :
    (p.degree = 2 → p = ⟨1, 1⟩) ∧ (p.degree = 3 → p = ⟨1, 2⟩ ∨ p = ⟨2, 1⟩) := by
  obtain ⟨u, d⟩ := p
  simp only [Path.direct, Path.degree, Path.mk.injEq] at *; omega

/-- The examples of the article itself.
    [CC art. 918] «el hijo dista del padre un grado, dos del abuelo y tres del bisabuelo» «el hermano dista dos grados del hermano, tres del
    tío, hermano de su padre o madre, cuatro del primo hermano y así en adelante» -/
theorem examples_of_the_article :
    (⟨1, 0⟩ : Path).degree = 1 ∧ (⟨2, 0⟩ : Path).degree = 2 ∧ (⟨3, 0⟩ : Path).degree = 3 ∧
    (⟨1, 1⟩ : Path).degree = 2 ∧ (⟨2, 1⟩ : Path).degree = 3 ∧ (⟨2, 2⟩ : Path).degree = 4 := by decide

/-! ## The family tree -/

/-- Persons are numbered; `parents x` are the parents of `x`. -/
structure Pedigree where
  parents : Nat → List Nat

/-- Ancestors exactly `k` generations above `x`. -/
def Pedigree.above (t : Pedigree) : Nat → Nat → List Nat
  | 0, x => [x]
  | k + 1, x => (t.parents x).flatMap (t.above k)

/-- `x` and `y` descend from a common ancestor along the path `p`. -/
def Pedigree.joinedBy (t : Pedigree) (p : Path) (x y : Nat) : Prop :=
  ∃ s, s ∈ t.above p.up x ∧ s ∈ t.above p.down y

/-- A tie of `n` degrees: some path of that length joins the two. -/
def Pedigree.tie (t : Pedigree) (n : Nat) (x y : Nat) : Prop := ∃ p : Path, p.degree = n ∧ t.joinedBy p x y

theorem tie_symm (t : Pedigree) (n x y : Nat) (h : t.tie n x y) : t.tie n y x := by
  obtain ⟨p, hp, s, hx, hy⟩ := h
  exact ⟨p.reverse, by rw [degree_reverse, hp], s, hy, hx⟩

/-- Each generation adds one degree: a child of `x` is one degree further from the relatives of `x`. -/
theorem child_adds_one (t : Pedigree) (n x y c : Nat) (hc : x ∈ t.parents c) (h : t.tie n x y) : t.tie (n + 1) c y := by
  obtain ⟨p, hp, s, hx, hy⟩ := h
  refine ⟨⟨p.up + 1, p.down⟩, ?_, s, List.mem_flatMap.mpr ⟨x, hc, hx⟩, hy⟩
  unfold Path.degree at *; simp only; omega

/-- Children of the same parent are kin of the second degree, whether they share one parent or two. -/
theorem siblings_second_degree (t : Pedigree) (a b p : Nat) (ha : p ∈ t.parents a) (hb : p ∈ t.parents b) : t.tie 2 a b :=
  ⟨⟨1, 1⟩, rfl, p, by simp [Pedigree.above, ha], by simp [Pedigree.above, hb]⟩

/-- Children of siblings, first cousins, are kin of the fourth degree, in every family. -/
theorem cousins_fourth_degree (t : Pedigree) (a b p : Nat) (ha : p ∈ t.parents a) (hb : p ∈ t.parents b) (c d : Nat)
    (hc : a ∈ t.parents c) (hd : b ∈ t.parents d) : t.tie 4 c d :=
  tie_symm _ _ _ _ (child_adds_one t 3 b c d hd
    (tie_symm _ _ _ _ (child_adds_one t 2 a b c hc (siblings_second_degree t a b p ha hb))))

/-- Double tie. [CC art. 920] «Llámase doble vínculo al parentesco por parte del padre y de la madre conjuntamente.» Reading adopted, for
    siblings: two parents in common. -/
def Pedigree.doubleTie (t : Pedigree) (x y : Nat) : Bool := decide (2 ≤ ((t.parents x).filter (t.parents y).contains).eraseDups.length)

/-! ## The degree as a number -/

def pathsOfDegree (n : Nat) : List Path := (List.range (n + 1)).map fun u => ⟨u, n - u⟩

theorem mem_pathsOfDegree (n : Nat) (p : Path) : p ∈ pathsOfDegree n ↔ p.degree = n := by
  obtain ⟨u, d⟩ := p
  simp only [pathsOfDegree, List.mem_map, List.mem_range, Path.mk.injEq, Path.degree]
  constructor
  · rintro ⟨a, h1, h2, h3⟩; omega
  · intro h; exact ⟨u, by omega, rfl, by omega⟩

def Pedigree.joins (t : Pedigree) (x y : Nat) (p : Path) : Bool := (t.above p.up x).any fun s => (t.above p.down y).contains s

theorem joins_iff (t : Pedigree) (x y : Nat) (p : Path) : t.joins x y p = true ↔ t.joinedBy p x y := by
  simp [Pedigree.joins, Pedigree.joinedBy, List.any_eq_true]

def Pedigree.tied (t : Pedigree) (x y n : Nat) : Bool := (pathsOfDegree n).any (t.joins x y)

theorem tied_iff (t : Pedigree) (x y n : Nat) : t.tied x y n = true ↔ t.tie n x y := by
  simp only [Pedigree.tied, List.any_eq_true, mem_pathsOfDegree, joins_iff, Pedigree.tie]

/-- The degree of kinship, looked for up to `limit`. The Code sets no degree after which kinship ends: each rule has its own limit, such
    as the fourth degree for intestate succession. [CC art. 954] «en línea colateral hasta el cuarto grado, más allá del cual no se
    extiende el derecho de heredar abintestato» `none`: not kin within the limit.
    Reading adopted: when two persons are joined by more than one path, the shortest counts; the articles do not settle the case. -/
def Pedigree.degree (t : Pedigree) (limit x y : Nat) : Option Nat := (List.range (limit + 1)).find? (t.tied x y)

/-- The search is complete: a degree is found exactly when there is a tie within the limit. -/
theorem degree_isSome_iff (t : Pedigree) (limit x y : Nat) :
    (t.degree limit x y).isSome = true ↔ ∃ n, n ≤ limit ∧ t.tie n x y := by
  simp only [Pedigree.degree, List.find?_isSome, List.mem_range, tied_iff]
  constructor
  · rintro ⟨n, h, k⟩; exact ⟨n, by omega, k⟩
  · rintro ⟨n, h, k⟩; exact ⟨n, by omega, k⟩

/-- Both relatives count the same degree. -/
theorem degree_symm (t : Pedigree) (limit x y : Nat) : t.degree limit x y = t.degree limit y x := by
  have h : t.tied x y = t.tied y x := by
    funext n
    rw [Bool.eq_iff_iff, tied_iff, tied_iff]
    exact ⟨tie_symm t n x y, tie_symm t n y x⟩
  simp [Pedigree.degree, h]

/-! ## Adoption: kin in law and kin by blood -/

/-- `birth x`: parents by nature; `adoptive x`: adoptive parents, empty for one who was not adopted; `kept x`: the parents by nature
    whose family remains, in the two exceptions.
    [CC art. 178] «1. La adopción produce la extinción de los vínculos jurídicos entre el adoptado y su familia de origen. 2. Por
    excepción subsistirán los vínculos jurídicos con la familia del progenitor que, según el caso, corresponda: a) Cuando el adoptado sea
    hijo del cónyuge o de la persona unida al adoptante por análoga relación de afectividad a la conyugal, aunque el consorte o la pareja
    hubiera fallecido. b) Cuando sólo uno de los progenitores haya sido legalmente determinado, siempre que tal efecto hubiera sido
    solicitado por el adoptante, el adoptado mayor de doce años y el progenitor cuyo vínculo haya de persistir.»
    «3. Lo establecido en los apartados anteriores se entiende sin perjuicio de lo dispuesto sobre impedimentos matrimoniales.» -/
structure Family where
  birth : Nat → List Nat
  adoptive : Nat → List Nat
  kept : Nat → List Nat

/-- [CC art. 108] «La filiación puede tener lugar por naturaleza y por adopción.» «La filiación matrimonial y la no matrimonial, así como
    la adoptiva, surten los mismos efectos, conforme a las disposiciones de este Código.» -/
def Family.inLaw (f : Family) : Pedigree := ⟨fun x => if (f.adoptive x).isEmpty then f.birth x else f.adoptive x ++ f.kept x⟩

def Family.byBlood (f : Family) : Pedigree := ⟨f.birth⟩

/-- Every line of descent, by nature or by adoption. -/
def Family.byBoth (f : Family) : Pedigree := ⟨fun x => f.birth x ++ f.adoptive x⟩

/-- Without adoptions the two trees are the same. -/
theorem no_adoption (f : Family) (h : ∀ x, f.adoptive x = []) : f.inLaw = f.byBlood := by
  unfold Family.inLaw Family.byBlood; congr; funext x; simp [h x]

/-- 1 and 2 are the parents by birth of 3 and 4; 5 and 6 those of 7. The couple 5 and 6 adopts 4. -/
def sample : Family where
  birth | 3 => [1, 2] | 4 => [1, 2] | 7 => [5, 6] | 8 => [3] | 9 => [7] | _ => []
  adoptive | 4 => [5, 6] | _ => []
  kept | _ => []

/-- After the adoption 4 is a sibling in law of 7 and no longer of 3; by blood it is the other way round. His nephews are 8 by
    blood and 9 in law, who are no kin of each other. -/
theorem adoption_moves_the_child :
    sample.inLaw.degree 4 4 7 = some 2 ∧ sample.inLaw.degree 4 4 3 = none ∧
    sample.byBlood.degree 4 4 3 = some 2 ∧ sample.byBlood.degree 4 4 7 = none ∧
    sample.byBlood.degree 4 4 8 = some 3 ∧ sample.inLaw.degree 4 4 9 = some 3 ∧ sample.inLaw.degree 4 8 9 = none := by decide

theorem double_tie_example :
    sample.byBlood.doubleTie 3 4 = true ∧ sample.inLaw.doubleTie 4 7 = true ∧ sample.byBlood.doubleTie 8 3 = false := by decide

/-! ## Affinity -/

/-- Degree in which `z` is an affine of the person married to `spouse`. The Code uses affinity without defining it, as in
    [CC art. 175] «A un pariente en segundo grado de la línea colateral por consanguinidad o afinidad.» and
    [CC art. 682] «dentro del cuarto grado de consanguinidad o segundo de afinidad». Reading adopted: the kin of one spouse are the
    affines of the other, in the degree in which they are kin.
    [CC art. 919] «rige en todas las materias». Whether affinity ends with the marriage the Code does not say. -/
def Pedigree.affinity (t : Pedigree) (limit spouse z : Nat) : Option Nat := if spouse = z then none else t.degree limit spouse z

/-- Affines of affines are strangers: 20 is married to 3 and 22 to 4 (siblings by blood); 20 is an affine of 4, not of 22. -/
theorem affinity_does_not_chain :
    sample.byBlood.affinity 4 3 4 = some 2 ∧ sample.byBlood.affinity 4 3 22 = none ∧ sample.byBlood.affinity 4 4 20 = none := by decide

/-! ## Who comes first among the kin called to an inheritance -/

/-- One of the kin of the same class: the degree, and whether he can and will succeed. -/
structure Kinsman where
  degree : Nat
  succeeds : Bool
  deriving DecidableEq, Repr

/-- The degree that inherits; `none` when nobody does.
    [CC art. 921] «el pariente más próximo en grado excluye al más remoto, salvo el derecho de representación en los casos en que deba tener
    lugar»
    [CC art. 923] «Repudiando la herencia el pariente más próximo, si es solo, o, si fueren varios, todos los parientes más próximos llamados
    por la ley heredarán los del grado siguiente por su propio derecho y sin que puedan representar al repudiante.»
    Only for kin of one class where no representation takes place. Reading adopted: the grade that follows is the next in which somebody
    succeeds. -/
def calledDegree : List Kinsman → Option Nat
  | [] => none
  | k :: ks =>
      match calledDegree ks with
      | none => if k.succeeds then some k.degree else none
      | some d => if k.succeeds then some (min k.degree d) else some d

/-- Into how many equal parts the estate goes.
    [CC art. 921] «Los parientes que se hallaren en el mismo grado heredarán por partes iguales, salvo lo que se dispone en el artículo 949
    sobre el doble vínculo.»
    [CC art. 922] «Si hubiere varios parientes de un mismo grado, y alguno o algunos no quisieren o no pudieren suceder, su parte acrecerá a
    los otros del mismo grado, salvo el derecho de representación cuando deba tener lugar.» -/
def heads (ks : List Kinsman) : Nat :=
  match calledDegree ks with
  | none => 0
  | some d => (ks.filter fun k => k.succeeds && k.degree == d).length

/-- Nobody nearer than the degree called is willing and able: the nearest excludes the more remote. -/
theorem nearest_excludes (ks : List Kinsman) (d : Nat) (h : calledDegree ks = some d) :
    ∀ k ∈ ks, k.succeeds = true → d ≤ k.degree := by
  induction ks generalizing d with
  | nil => simp
  | cons a ks ih =>
      intro k hk hs
      rcases List.mem_cons.1 hk with rfl | hk
      · simp only [calledDegree, hs, ite_true] at h
        split at h <;> simp only [Option.some.injEq] at h <;> omega
      · cases hc : calledDegree ks with
        | none =>
            exfalso
            have : ∀ (l : List Kinsman), calledDegree l = none → ∀ x ∈ l, x.succeeds = false := by
              intro l
              induction l with
              | nil => simp
              | cons b l il =>
                  intro hb x hx
                  simp only [calledDegree] at hb
                  split at hb
                  · next hl =>
                      split at hb
                      · cases hb
                      · next hbs =>
                          rcases List.mem_cons.1 hx with rfl | hx
                          · simpa using hbs
                          · exact il hl x hx
                  · split at hb <;> cases hb
            simp [this ks hc k hk] at hs
        | some e =>
            have := ih e hc k hk hs
            simp only [calledDegree, hc] at h
            split at h <;> simp only [Option.some.injEq] at h <;> omega

/-- Two brothers and a nephew: if one brother refuses his part goes to the other; if both refuse, to the nephew. -/
theorem refusal_example :
    let nephew : Kinsman := ⟨3, true⟩
    calledDegree [⟨2, true⟩, ⟨2, true⟩, nephew] = some 2 ∧ heads [⟨2, true⟩, ⟨2, true⟩, nephew] = 2 ∧
    heads [⟨2, false⟩, ⟨2, true⟩, nephew] = 1 ∧ calledDegree [⟨2, false⟩, ⟨2, false⟩, nephew] = some 3 := by decide

end SpanishLaw.Family.Kinship
