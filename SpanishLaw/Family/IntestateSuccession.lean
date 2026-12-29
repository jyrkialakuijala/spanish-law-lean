import SpanishLaw.Core.Terms
import SpanishLaw.Core.Sources
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Intestate succession

Who inherits without a will under the Civil Code, and how much: descendants, ascendants, spouse, siblings and their children, other
collaterals to the fourth degree, the State. `division` gives every heir an exact fraction and `division_total` proves that the
fractions make the whole estate for every family.

COVERS CC 912-951, 954-958
LEFT OUT CC 914-bis: care of the animal by the public authority while the succession is pending
LEFT OUT CC 916, 917, 920: definitions of the lines and of the double bond; `degreeInDirectLine` and `degreeAmongCollaterals` count the degrees
LEFT OUT CC 919: the count of degrees holds in all matters; nothing to compute
LEFT OUT CC 942: the reserve of art. 811 and the return of gifts of art. 812 are in `Family/Reserves`
LEFT OUT CC 956: another use of the goods decided by the Council of Ministers
LEFT OUT CC 958-bis: it governs the section on the pregnant widow, which is in `Family/Partition`
LEFT OUT BOE-A-1862-4073 55, 56: only who may ask the notary for the declaration of heirs is used, not the procedure
-/

namespace SpanishLaw.Family.IntestateSuccession

open SpanishLaw.Core

/-! ## When the law calls the heirs -/

/-- Why a part of the estate has no heir under a will. -/
inductive Vacancy where
  | noValidWill            -- no will, a void one, or one that lost its force
  | notDisposedOf          -- no heir named, or not for all the goods
  | conditionFailed
  | heirDiedBefore
  | heirRepudiated
  | heirIncapable
  deriving DecidableEq, Repr

/-- Whether the legitimate succession opens for that part, by the letter of the article.
    [CC art. 912] «1.º Cuando uno muere sin testamento, o con testamento nulo, o que haya perdido después su validez. 2.º Cuando el testamento
    no contiene institución de heredero en todo o en parte de los bienes o no dispone de todos los que corresponden al testador. En este
    caso, la sucesión legítima tendrá lugar solamente respecto de los bienes de que no hubiese dispuesto. 3.º Cuando falta la condición
    puesta a la institución del heredero, o éste muere antes que el testador, o repudia la herencia sin tener sustituto y sin que haya
    lugar al derecho de acrecer. 4.º Cuando el heredero instituido es incapaz de suceder.»
    Reading adopted: the words on the substitute and on accretion govern all cases of number 3. -/
def opensByLetter (v : Vacancy) (substitute accretion : Bool) : Bool :=
  match v with
  | .noValidWill | .notDisposedOf | .heirIncapable => true
  | .conditionFailed | .heirDiedBefore | .heirRepudiated => !substitute && !accretion

/-- What the rules on substitution and accretion give for an heir who is incapable.
    [CC art. 774] «Puede el testador sustituir una o más personas al heredero o herederos instituidos para el caso en que mueran antes que
    él, o no quieran, o no puedan aceptar la herencia.» «La sustitución simple, y sin expresión de casos, comprende los tres expresados en el párrafo
    anterior, a menos que el testador haya dispuesto lo contrario.»
    [CC art. 982] «Que uno de los llamados muera antes que el testador, o que renuncie la herencia, o sea incapaz de recibirla.» -/
def opens (v : Vacancy) (substitute accretion : Bool) : Bool :=
  match v with
  | .noValidWill | .notDisposedOf => true
  | _ => !substitute && !accretion

/-- FINDING: art. 912 excepts the substitute and accretion in its number 3 and not in its number 4. By its letter the heirs of the law
    come in the place of an incapable heir even if the testator named a substitute, whom art. 774 calls in that very case, or if the
    share accrues to the co-heirs under art. 982. `opens` follows artt. 774 and 982; the two readings differ in this case only. -/
theorem incapable_heir_with_substitute (v : Vacancy) (s a : Bool) :
    opensByLetter v s a ≠ opens v s a ↔ v = .heirIncapable ∧ (s = true ∨ a = true) := by
  cases v <;> cases s <;> cases a <;> decide

/-- Whether one of two persons inherits from the other. `order` tells whether the heir is proved to have outlived the deceased.
    [CC art. 33] «Si se duda, entre dos o más personas llamadas a sucederse, quién de ellas ha muerto primero, el que sostenga la muerte anterior de
    una o de otra, debe probarla; a falta de prueba, se presumen muertas al mismo tiempo y no tiene lugar la transmisión de derechos de uno a
    otro.» -/
def outlivesInLaw (order : Finding) : Bool := order.isEstablished

/-- Without proof neither inherits from the other. -/
theorem no_transmission_without_proof (o : Finding) (h : o ≠ .established) : outlivesInLaw o = false := by
  cases o <;> simp_all [outlivesInLaw, Finding.isEstablished]

/-! ## Degrees -/

/-- [CC art. 915] «La proximidad del parentesco se determina por el número de generaciones. Cada generación forma un grado.» -/
def degreeInDirectLine (generations : Nat) : Nat := generations

/-- `up` generations from the deceased to the common ancestor, `down` from there to the relative.
    [CC art. 918] «En la colateral se sube hasta el tronco común y después se baja hasta la persona con quien se hace la computación. Por
    esto, el hermano dista dos grados del hermano, tres del tío, hermano de su padre o madre, cuatro del primo hermano y así en
    adelante.» -/
def degreeAmongCollaterals (up down : Nat) : Nat := up + down

theorem degrees_of_the_article :
    degreeAmongCollaterals 1 1 = 2 ∧ degreeAmongCollaterals 2 1 = 3 ∧ degreeAmongCollaterals 2 2 = 4 := by decide

/-! ## Representation and division by stirpes -/

/-- What becomes of the call of a relative. -/
inductive Fate where
  | takes
  | predeceased
  /-- Disinherited or incapable of succeeding, unworthiness included.
      [CC art. 914] «Lo dispuesto sobre la incapacidad para suceder por testamento es aplicable igualmente a la sucesión intestada.» -/
  | barred
  | repudiates
  deriving DecidableEq, Repr

/-- Whether others can step into the place of that relative.
    [CC art. 924] «Llámase derecho de representación el que tienen los parientes de una persona para sucederle en todos los derechos que tendría si
    viviera o hubiera podido heredar.»
    [CC art. 929] «No podrá representarse a una persona viva sino en los casos de desheredación o incapacidad.» Who repudiates is alive and
    neither disinherited nor incapable. -/
def Fate.representable : Fate → Bool
  | .predeceased | .barred => true
  | .takes | .repudiates => false

/-- A descendant with his or her issue. The issue of one who takes gets nothing and need not be listed.
    [CC art. 928] «No se pierde el derecho de representar a una persona por haber renunciado su herencia.» So whether the representative accepted the
    estate of the person represented is not asked. -/
inductive Branch where
  | person (id : Nat) (fate : Fate) (issue : List Branch)

def Branch.issue : Branch → List Branch
  | .person _ _ i => i

mutual
/-- Somebody of this stirps takes. -/
def Branch.live : Branch → Bool
  | .person _ fate issue => fate == .takes || (fate.representable && anyLive issue)
def anyLive : List Branch → Bool
  | [] => false
  | b :: bs => b.live || anyLive bs
end

def liveCount : List Branch → Nat
  | [] => 0
  | b :: bs => (if b.live then 1 else 0) + liveCount bs

theorem anyLive_iff (bs : List Branch) : anyLive bs = true ↔ 0 < liveCount bs := by
  induction bs with
  | nil => simp [anyLive, liveCount]
  | cons b bs ih => cases h : b.live <;> simp [anyLive, liveCount, h, ih]; omega

mutual
/-- [CC art. 925] «El derecho de representación tendrá siempre lugar en la línea recta descendente, pero nunca en la ascendente.»
    [CC art. 926] «la división de la herencia se hará por estirpes, de modo que el representante o representantes no hereden más de lo que
    heredaría su representado, si viviera»
    [CC art. 933] «Los nietos y demás descendientes heredarán por derecho de representación, y, si alguno hubiese fallecido dejando varios
    herederos, la porción que le corresponda se dividirá entre éstos por partes iguales.» -/
def Branch.divide : Branch → Rat → List (Nat × Rat)
  | .person id fate issue, q =>
      if fate = .takes then [(id, q)]
      else if fate.representable then divideEach issue (q / liveCount issue) else []
/-- `q` to every stirps in which somebody takes. -/
def divideEach : List Branch → Rat → List (Nat × Rat)
  | [], _ => []
  | b :: bs, q => (if b.live then b.divide q else []) ++ divideEach bs q
end

/-- Sum of the shares in a division. -/
def total {α : Type} (l : List (α × Rat)) : Rat := (l.map (·.2)).sum

theorem total_append {α : Type} (a b : List (α × Rat)) : total (a ++ b) = total a + total b := by
  simp [total, List.sum_append]

theorem total_single {α : Type} (a : α) (q : Rat) : total [(a, q)] = q := by
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; grind

theorem total_nil {α : Type} : total ([] : List (α × Rat)) = 0 := rfl

private theorem mul_div_self' (n : Nat) (q : Rat) (h : 0 < n) : (n : Rat) * (q / n) = q := by
  have : (0 : Rat) < n := by exact_mod_cast h
  grind

mutual
/-- However the issue of a stirps is made up, the stirps receives exactly the share of the person represented (art. 926). -/
theorem Branch.divide_total : ∀ (b : Branch) (q : Rat), b.live = true → total (b.divide q) = q
  | .person id fate issue, q, h => by
      by_cases hf : fate = .takes
      · simp only [Branch.divide, hf, ite_true, total_single]
      · have hb : (fate == Fate.takes) = false := by simpa using hf
        simp only [Branch.live, hb, Bool.false_or, Bool.and_eq_true] at h
        simp only [Branch.divide, hf, ite_false, h.1, ite_true]
        rw [divideEach_total issue]
        exact mul_div_self' _ q ((anyLive_iff issue).mp h.2)
theorem divideEach_total : ∀ (bs : List Branch) (q : Rat), total (divideEach bs q) = (liveCount bs : Rat) * q
  | [], q => by simp [divideEach, total, liveCount]
  | b :: bs, q => by
      rw [divideEach, total_append, divideEach_total bs q]
      cases h : b.live with
      | true =>
          simp only [ite_true, liveCount, h, Rat.natCast_add]
          rw [Branch.divide_total b q h]; grind
      | false =>
          simp only [liveCount, h, total_nil, Bool.false_eq_true, ite_false, Nat.zero_add]; grind
end

mutual
def Branch.height : Branch → Nat
  | .person _ _ issue => heightAll issue + 1
def heightAll : List Branch → Nat
  | [] => 0
  | b :: bs => max b.height (heightAll bs)
end

/-- The generation that divides. If nobody of the nearer one takes, nor is represented, the next comes in its own right.
    [CC art. 923] «Repudiando la herencia el pariente más próximo, si es solo, o, si fueren varios, todos los parientes más próximos llamados por
    la ley heredarán los del grado siguiente por su propio derecho y sin que puedan representar al repudiante.» -/
def generation : Nat → List Branch → List Branch
  | 0, bs => bs
  | n + 1, bs => if anyLive bs then bs else generation n (bs.flatMap Branch.issue)

theorem generation_of_live (n : Nat) (bs : List Branch) (h : anyLive bs = true) : generation n bs = bs := by
  cases n <;> simp [generation, h]

def called (children : List Branch) : List Branch := generation (heightAll children) children

/-- Shares of the descendants in a part `q` of the estate.
    [CC art. 932] «Los hijos del difunto le heredarán siempre por su derecho propio, dividiendo la herencia en partes iguales.»
    [CC art. 934] «Si quedaren hijos y descendientes de otros hijos que hubiesen fallecido, los primeros heredarán por derecho propio, y los
    segundos, por derecho de representación.»
    [CC art. 931] «sin distinción de sexo, edad o filiación» -/
def descendantShares (children : List Branch) (q : Rat) : List (Nat × Rat) :=
  divideEach (called children) (q / liveCount (called children))

theorem descendantShares_total (children : List Branch) (q : Rat) (h : anyLive (called children) = true) :
    total (descendantShares children q) = q := by
  unfold descendantShares
  rw [divideEach_total]
  exact mul_div_self' _ q ((anyLive_iff _).mp h)

/-- The share of a child who repudiates goes to the others as if that child had never been, and the child's own issue gets nothing.
    [CC art. 922] «Si hubiere varios parientes de un mismo grado, y alguno o algunos no quisieren o no pudieren suceder, su parte acrecerá a los
    otros del mismo grado, salvo el derecho de representación cuando deba tener lugar.»
    [CC art. 981] «En las sucesiones legítimas la parte del que repudia la herencia acrecerá siempre a los coherederos.» -/
theorem repudiated_share_accrues (id : Nat) (issue bs : List Branch) (q : Rat) (h : anyLive bs = true) :
    descendantShares (.person id .repudiates issue :: bs) q = descendantShares bs q := by
  have hd : (Branch.person id .repudiates issue).live = false := by simp [Branch.live, Fate.representable]
  have h1 : anyLive (.person id .repudiates issue :: bs) = true := by simp [anyLive, h]
  simp [descendantShares, called, generation_of_live _ _ h1, generation_of_live _ _ h, divideEach, liveCount, hd]

/-- To die before the deceased or to repudiate is not the same for one's children: child 1, with two children of his own, and child 2,
    who takes. -/
theorem repudiation_costs_the_issue :
    let issue : List Branch := [.person 11 .takes [], .person 12 .takes []]
    descendantShares [.person 1 .predeceased issue, .person 2 .takes []] 1 = [(11, 1 / 4), (12, 1 / 4), (2, 1 / 2)] ∧
    descendantShares [.person 1 .repudiates issue, .person 2 .takes []] 1 = [(2, 1)] := by decide +kernel

/-- The other reading of a mixed case: the grandchildren all come in their own right, by heads. -/
def descendantSharesByNextDegree (children : List Branch) (q : Rat) : List (Nat × Rat) :=
  descendantShares (children.flatMap Branch.issue) q

/-- FINDING: the only living child repudiates and another died before, both with a child. Art. 923 calls all of the next degree if the
    nearest relative, being the only one, repudiates: a half to each grandchild. Art. 981 gives the repudiated share always to the co-heir, here the grandchild who represents the
    dead child: the whole to one. `descendantShares` follows art. 981, because the grandchild who represents already is a co-heir; the text
    does not say which rule yields. -/
theorem sole_living_child_repudiates :
    let f : List Branch := [.person 1 .repudiates [.person 11 .takes []], .person 2 .predeceased [.person 21 .takes []]]
    descendantShares f 1 = [(21, 1)] ∧ descendantSharesByNextDegree f 1 = [(11, 1 / 2), (21, 1 / 2)] := by decide +kernel

/-! ## Division by heads, ascendants and further collaterals -/

/-- Equal shares by head. [CC art. 921] «Los parientes que se hallaren en el mismo grado heredarán por partes iguales, salvo lo que se
    dispone en el artículo 949 sobre el doble vínculo.» -/
def perHead (ids : List Nat) (q : Rat) : List (Nat × Rat) := ids.map fun i => (i, q / ids.length)

theorem total_const (ids : List Nat) (c : Rat) : total (ids.map fun i => (i, c)) = (ids.length : Rat) * c := by
  induction ids with
  | nil => simp [total]
  | cons a l ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add] at *
      rw [ih]; grind

theorem perHead_total (ids : List Nat) (q : Rat) (h : ids ≠ []) : total (perHead ids q) = q := by
  unfold perHead
  rw [total_const]
  exact mul_div_self' _ q (List.length_pos_iff.mpr h)

/-- A relative who comes to the succession, with the degree of kinship. -/
structure Relative where
  id : Nat
  degree : Nat
  deriving DecidableEq, Repr

/-- The nearest relatives of a list. [CC art. 921] «el pariente más próximo en grado excluye al más remoto, salvo el derecho de
    representación en los casos en que deba tener lugar» -/
def closest (rs : List Relative) : List Relative := rs.filter fun r => rs.all fun s => decide (r.degree ≤ s.degree)

private theorem exists_nearest (rs : List Relative) (h : rs ≠ []) : ∃ r ∈ rs, ∀ s ∈ rs, r.degree ≤ s.degree := by
  induction rs with
  | nil => exact absurd rfl h
  | cons a l ih =>
      by_cases hl : l = []
      · exact ⟨a, by simp, by simp [hl]⟩
      · obtain ⟨r, hr, hm⟩ := ih hl
        by_cases hc : a.degree ≤ r.degree
        · refine ⟨a, by simp, fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact Nat.le_refl _
          · exact Nat.le_trans hc (hm s hs)
        · refine ⟨r, by simp [hr], fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · omega
          · exact hm s hs

theorem closest_ne_nil (rs : List Relative) (h : rs ≠ []) : closest rs ≠ [] := by
  obtain ⟨r, hr, hm⟩ := exists_nearest rs h
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr, by simpa using hm⟩)

def ids (rs : List Relative) : List Nat := rs.map (·.id)

theorem ids_ne_nil {rs : List Relative} (h : rs ≠ []) : ids rs ≠ [] := by simpa [ids] using h

def bestDegree : List Relative → Option Nat
  | [] => none
  | r :: rs => match bestDegree rs with
    | none => some r.degree
    | some d => some (min r.degree d)

/-- Ascendants beyond the parents, by line; only those who come are listed, for nobody represents them (art. 925).
    [CC art. 938] «A falta de padre y de madre sucederán los ascendientes más próximos en grado.»
    [CC art. 939] «Si hubiere varios ascendientes de igual grado pertenecientes a la misma línea, dividirán la herencia por cabezas.»
    [CC art. 940] «Si los ascendientes fueren de líneas diferentes, pero de igual grado, la mitad corresponderá a los ascendientes paternos y la
    otra mitad a los maternos.» [CC art. 941] «En cada línea la división se hará por cabezas.» -/
def ascendantShares (paternal maternal : List Relative) (q : Rat) : List (Nat × Rat) :=
  match bestDegree paternal, bestDegree maternal with
  | none, _ => perHead (ids (closest maternal)) q
  | some _, none => perHead (ids (closest paternal)) q
  | some p, some m =>
      if p < m then perHead (ids (closest paternal)) q
      else if m < p then perHead (ids (closest maternal)) q
      else perHead (ids (closest paternal)) (q / 2) ++ perHead (ids (closest maternal)) (q / 2)

private theorem bestDegree_none (rs : List Relative) : bestDegree rs = none ↔ rs = [] := by
  cases rs with
  | nil => simp [bestDegree]
  | cons r rs => simp only [bestDegree]; split <;> simp

theorem ascendantShares_total (p m : List Relative) (q : Rat) (h : p ++ m ≠ []) : total (ascendantShares p m q) = q := by
  have hp : p ≠ [] → ∀ x, total (perHead (ids (closest p)) x) = x :=
    fun hp x => perHead_total _ x (ids_ne_nil (closest_ne_nil p hp))
  have hm : m ≠ [] → ∀ x, total (perHead (ids (closest m)) x) = x :=
    fun hm x => perHead_total _ x (ids_ne_nil (closest_ne_nil m hm))
  unfold ascendantShares
  split
  · rename_i h1
    have hpn := (bestDegree_none p).mp h1
    exact hm (by simpa [hpn] using h) q
  · rename_i h1 h2
    exact hp (fun e => by simp [(bestDegree_none p).mpr e] at h1) q
  · rename_i h1 h2
    have hp' : p ≠ [] := fun e => by simp [(bestDegree_none p).mpr e] at h1
    have hm' : m ≠ [] := fun e => by simp [(bestDegree_none m).mpr e] at h2
    split
    · exact hp hp' q
    · split
      · exact hm hm' q
      · rw [total_append, hp hp', hm hm']; grind

/-- A grandfather on one side and both grandparents on the other: a half and two quarters, not three thirds. -/
theorem lines_before_heads :
    ascendantShares [⟨1, 2⟩] [⟨2, 2⟩, ⟨3, 2⟩] 1 = [(1, 1 / 2), (2, 1 / 4), (3, 1 / 4)] := by decide +kernel

/-! ## Siblings and their children -/

/-- A sibling, with those of his or her children who come. The children of nephews are not called in this class.
    [CC art. 925] «En la línea colateral sólo tendrá lugar en favor de los hijos de hermanos, bien sean de doble vínculo, bien de un solo lado.» -/
structure Sibling where
  id : Nat
  /-- Child of both parents of the deceased (*doble vínculo*). -/
  full : Bool
  fate : Fate
  children : List Nat
  deriving DecidableEq, Repr

/-- [CC art. 949] «Si concurrieren hermanos de padre y madre con medio hermanos, aquéllos tomarán doble porción que éstos en la
    herencia.» -/
def Sibling.weight (s : Sibling) : Nat := if s.full then 2 else 1

/-- The stirps takes beside a sibling. -/
def Sibling.live (s : Sibling) : Bool := s.fate == .takes || (s.fate.representable && !s.children.isEmpty)

def Sibling.divide (s : Sibling) (unit : Rat) : List (Nat × Rat) :=
  if s.live then
    if s.fate = .takes then [(s.id, s.weight * unit)] else perHead s.children (s.weight * unit)
  else []

def units : List Sibling → Nat
  | [] => 0
  | s :: ss => (if s.live then s.weight else 0) + units ss

def nephews (ss : List Sibling) : List Nat := ss.flatMap (·.children)

/-- Shares of siblings and nephews.
    [CC art. 927] «Quedando hijos de uno o más hermanos del difunto, heredarán a éste por representación si concurren con sus tíos. Pero si
    concurren solos, heredarán por partes iguales.»
    [CC art. 947] «Si no existieran más que hermanos de doble vínculo, éstos heredarán por partes iguales.»
    [CC art. 948] «los primeros heredarán por cabezas y los segundos por estirpes»
    [CC art. 950] «En el caso de no existir sino medio hermanos, unos por parte de padre y otros por la de la madre, heredarán todos por partes
    iguales, sin ninguna distinción de bienes.»
    [CC art. 951] «Los hijos de los medio hermanos sucederán por cabezas o por estirpes, según las reglas establecidas para los hermanos de doble
    vínculo.»
    Reading adopted: nephews who come alone take equal parts also if some descend from half-siblings; artt. 927 and 951 make no difference
    for them, and art. 949 speaks of the siblings. If no sibling takes, the children of one who repudiated come with the other nephews, for
    all are then called in their own right as the next degree (art. 923). -/
def siblingShares (ss : List Sibling) (q : Rat) : List (Nat × Rat) :=
  if ss.any (·.fate == .takes) then ss.flatMap fun s => s.divide (q / units ss) else perHead (nephews ss) q

private theorem divide_total_sibling (s : Sibling) (x : Rat) (h : s.live = true) : total (s.divide x) = s.weight * x := by
  unfold Sibling.divide
  simp only [h, ite_true]
  split
  · exact total_single _ _
  · rename_i hf
    refine perHead_total _ _ fun hn => ?_
    simp [Sibling.live, hf, hn] at h

private theorem flat_total (ss : List Sibling) (x : Rat) : total (ss.flatMap fun s => s.divide x) = (units ss : Rat) * x := by
  induction ss with
  | nil => simp [total, units]
  | cons s ss ih =>
      simp only [List.flatMap_cons, total_append, ih, units, Rat.natCast_add]
      cases h : s.live with
      | true => simp only [ite_true]; rw [divide_total_sibling s x h]; grind
      | false =>
          have : s.divide x = [] := by simp [Sibling.divide, h]
          simp only [this, total_nil, Bool.false_eq_true, ite_false]; grind

private theorem units_pos (ss : List Sibling) (h : ss.any (·.fate == .takes) = true) : 0 < units ss := by
  induction ss with
  | nil => simp at h
  | cons s ss ih =>
      have hw : 0 < s.weight := by unfold Sibling.weight; split <;> omega
      simp only [List.any_cons, Bool.or_eq_true] at h
      simp only [units]
      rcases h with h | h
      · have : s.live = true := by simp [Sibling.live, h]
        simp only [this, ite_true]; omega
      · have := ih h; omega

/-- Somebody of this class takes. -/
def siblingsLive (ss : List Sibling) : Bool := ss.any (·.fate == .takes) || !(nephews ss).isEmpty

theorem siblingShares_total (ss : List Sibling) (q : Rat) (h : siblingsLive ss = true) : total (siblingShares ss q) = q := by
  unfold siblingShares
  split
  · rename_i ht
    rw [flat_total]
    exact mul_div_self' _ q (units_pos ss ht)
  · rename_i ht
    simp only [siblingsLive, ht, Bool.false_or] at h
    exact perHead_total _ _ (by simpa using h)

/-- Two full siblings and one half-sibling: two fifths each and one fifth. -/
theorem half_blood_takes_half :
    siblingShares [⟨1, true, .takes, []⟩, ⟨2, true, .takes, []⟩, ⟨3, false, .takes, []⟩] 1 =
      [(1, 2 / 5), (2, 2 / 5), (3, 1 / 5)] := by decide +kernel

/-- FINDING: when an heir falls away, another can get less. Sibling 1 is dead and left one child, sibling 2 is dead and left three. Beside
    their uncle the nephews represent, and the only child gets a third. If the uncle repudiates they come alone and share by heads: that
    nephew falls to a quarter, though the repudiated share is to accrue to the co-heirs always.
    [CC art. 981] «En las sucesiones legítimas la parte del que repudia la herencia acrecerá siempre a los coherederos.» -/
theorem uncle_repudiates_and_nephew_loses :
    let f (uncle : Fate) : List Sibling := [⟨1, true, .predeceased, [11]⟩, ⟨2, true, .predeceased, [21, 22, 23]⟩, ⟨3, true, uncle, []⟩]
    siblingShares (f .takes) 1 = [(11, 1 / 3), (21, 1 / 9), (22, 1 / 9), (23, 1 / 9), (3, 1 / 3)] ∧
    siblingShares (f .repudiates) 1 = [(11, 1 / 4), (21, 1 / 4), (22, 1 / 4), (23, 1 / 4)] := by decide +kernel

/-- Grandchildren and nephews in the same position are treated differently: grandchildren always divide by stirpes (art. 933), nephews
    without an uncle by heads (art. 927). -/
theorem grandchildren_by_stirpes_nephews_by_heads :
    descendantShares [.person 1 .predeceased [.person 11 .takes []],
      .person 2 .predeceased [.person 21 .takes [], .person 22 .takes [], .person 23 .takes []]] 1 =
        [(11, 1 / 2), (21, 1 / 6), (22, 1 / 6), (23, 1 / 6)] ∧
    siblingShares [⟨1, true, .predeceased, [11]⟩, ⟨2, true, .predeceased, [21, 22, 23]⟩] 1 =
        [(11, 1 / 4), (21, 1 / 4), (22, 1 / 4), (23, 1 / 4)] := by decide +kernel

/-! ## The spouse -/

/-- The marriage at the time of death. -/
structure Marriage where
  legallySeparated : Bool
  separatedInFact : Bool
  /-- Reconciled after a legal separation, and notified to the court or the notary (artt. 84 and 835). -/
  reconciliationNotified : Bool
  deriving DecidableEq, Repr

/-- Whether the survivor keeps the rights of a spouse.
    [CC art. 945] «No tendrá lugar el llamamiento a que se refiere el artículo anterior si el cónyuge estuviere separado legalmente o de hecho.»
    [CC art. 835] «Si entre los cónyuges separados hubiera mediado reconciliación notificada al Juzgado que conoció de la separación o al Notario
    que otorgó la escritura pública de separación de conformidad con el artículo 84 de este Código, el sobreviviente conservará sus derechos.»
    Reading adopted: art. 835, written for the usufruct, holds for the call to the succession too, since a separation ended by reconciliation
    is none. -/
def Marriage.keepsRights (m : Marriage) : Bool := !m.separatedInFact && (!m.legallySeparated || m.reconciliationNotified)

/-- Separation in fact is enough; no judgment is needed. -/
theorem separation_in_fact_suffices (l r : Bool) : Marriage.keepsRights ⟨l, true, r⟩ = false := by cases l <;> cases r <;> rfl

/-- How somebody was attached to the deceased. -/
inductive Partner where
  | none
  | married (m : Marriage)
  | unmarried
  deriving DecidableEq, Repr

/-- [CC art. 943] «heredarán el cónyuge y los parientes colaterales por el orden que se establece en los artículos siguientes»
    [CC art. 944] «En defecto de ascendientes y descendientes, y antes que los colaterales, sucederá en todos los bienes del difunto el cónyuge
    sobreviviente.» The Code names no other partner. -/
def Partner.inherits : Partner → Bool
  | .married m => m.keepsRights
  | _ => false

/-- Who may ask a notary for the declaration of heirs, by the bond of affection.
    [BOE-A-1862-4073 art. 55] «Quienes se consideren con derecho a suceder abintestato a una persona fallecida y sean sus descendientes,
    ascendientes, cónyuge o persona unida por análoga relación de afectividad a la conyugal, o sus parientes colaterales, podrán instar la
    declaración de herederos abintestato.» -/
def Partner.mayAskForDeclaration : Partner → Bool
  | .none => false
  | _ => true

/-- The Notarial Act lets an unmarried partner ask to be declared heir, and the Civil Code gives such a partner nothing: the application can
    succeed only under a regional civil law. -/
theorem partner_may_ask_for_nothing :
    Partner.unmarried.mayAskForDeclaration = true ∧ Partner.unmarried.inherits = false := ⟨rfl, rfl⟩

/-! ## The order of the classes -/

/-- Who survives. `parents` and the lines of further ascendants and `others` hold only those who come. `others` are the collaterals who are
    neither siblings nor children of siblings. Not modelled: a child conceived and not yet born, for whom the division waits
    (`Family/Partition`). -/
structure Family where
  children : List Branch
  parents : List Nat
  paternal : List Relative
  maternal : List Relative
  partner : Partner
  siblings : List Sibling
  others : List Relative

/-- [CC art. 954] «No habiendo cónyuge supérstite, ni hermanos ni hijos de hermanos, sucederán en la herencia del difunto los demás parientes del
    mismo en línea colateral hasta el cuarto grado, más allá del cual no se extiende el derecho de heredar abintestato.» -/
def Family.callable (f : Family) : List Relative := f.others.filter (·.degree ≤ 4)

inductive Heir where
  | person (id : Nat)
  | spouse
  | state
  deriving DecidableEq, Repr

def named (l : List (Nat × Rat)) : List (Heir × Rat) := l.map fun x => (.person x.1, x.2)

theorem named_total (l : List (Nat × Rat)) : total (named l) = total l := by simp [named, total, Function.comp_def]

/-- The heirs of the law and their fractions of the estate.
    [CC art. 913] «A falta de herederos testamentarios, la ley defiere a los parientes del difunto, al viudo o viuda y al Estado.»
    [CC art. 930] «La sucesión corresponde en primer lugar a la línea recta descendente.»
    [CC art. 935] «A falta de hijos y descendientes del difunto le heredarán sus ascendientes.»
    [CC art. 936] «El padre y la madre heredarán por partes iguales.»
    [CC art. 937] «En el caso de que sobreviva uno solo de los padres, éste sucederá al hijo en toda su herencia.»
    [CC art. 946] «Los hermanos e hijos de hermanos suceden con preferencia a los demás colaterales.»
    [CC art. 955] «La sucesión de estos colaterales se verificará sin distinción de líneas ni preferencia entre ellos por razón del doble
    vínculo.»
    [CC art. 956] «A falta de personas que tengan derecho a heredar conforme a lo dispuesto en las precedentes Secciones, heredará el Estado»
    These are shares in ownership. Beside descendants or ascendants the spouse has a usufruct, which burdens them (`Family/ForcedHeirship`). -/
def division (f : Family) : List (Heir × Rat) :=
  if anyLive (called f.children) then named (descendantShares f.children 1)
  else if f.parents ≠ [] then named (perHead f.parents 1)
  else if f.paternal ++ f.maternal ≠ [] then named (ascendantShares f.paternal f.maternal 1)
  else if f.partner.inherits then [(.spouse, 1)]
  else if siblingsLive f.siblings then named (siblingShares f.siblings 1)
  else if f.callable ≠ [] then named (perHead (ids (closest f.callable)) 1)
  else [(.state, 1)]

/-- The answer under the Civil Code; none where a regional civil law governs the succession. -/
def divisionUnder (law : CivilLaw) (f : Family) : Option (List (Heir × Rat)) := law.answer (division f)

/-- The heirs together receive the whole estate, whoever survives. -/
theorem division_total (f : Family) : total (division f) = 1 := by
  unfold division
  split
  · rename_i h; rw [named_total]; exact descendantShares_total _ _ h
  split
  · rename_i h; rw [named_total]; exact perHead_total _ _ h
  split
  · rename_i h; rw [named_total]; exact ascendantShares_total _ _ _ h
  split
  · exact total_single _ _
  split
  · rename_i h; rw [named_total]; exact siblingShares_total _ _ h
  split
  · rename_i h; rw [named_total]; exact perHead_total _ _ (ids_ne_nil (closest_ne_nil _ h))
  · exact total_single _ _

/-- A descendant who comes excludes everybody else, however remote the descendant is. -/
theorem descendants_exclude (f g : Family) (h : anyLive (called f.children) = true) (hc : f.children = g.children) :
    division f = division g := by
  have h' : anyLive (called g.children) = true := hc ▸ h
  simp only [division, h', ite_true, hc]

/-- The spouse excludes all collaterals and is excluded from ownership by a single grandparent. -/
theorem spouse_between_the_lines (ss : List Sibling) (os : List Relative) :
    division ⟨[], [], [], [], .married ⟨false, false, false⟩, ss, os⟩ = [(.spouse, 1)] ∧
    division ⟨[], [], [⟨7, 2⟩], [], .married ⟨false, false, false⟩, ss, os⟩ = [(.person 7, 1)] := by
  constructor
  · rfl
  · show named (ascendantShares [⟨7, 2⟩] [] 1) = _
    decide +kernel

/-- The State inherits only if no relative and no spouse does. -/
theorem state_is_last (f : Family) (h : (Heir.state, (1 : Rat)) ∈ division f) :
    anyLive (called f.children) = false ∧ f.parents = [] ∧ f.partner.inherits = false ∧ siblingsLive f.siblings = false ∧ f.callable = [] := by
  have hn (l : List (Nat × Rat)) : (Heir.state, (1 : Rat)) ∉ named l := by simp [named]
  unfold division at h
  repeat' split at h
  all_goals first
    | exact absurd h (hn _)
    | (simp at h; done)
    | simp_all

/-- A cousin inherits everything and the child of a cousin nothing: beyond the fourth degree the State takes the whole. -/
theorem fourth_degree_cliff (id : Nat) :
    division ⟨[], [], [], [], .none, [], [⟨id, degreeAmongCollaterals 2 2⟩]⟩ = [(.person id, 1)] ∧
    division ⟨[], [], [], [], .none, [], [⟨id, degreeAmongCollaterals 2 3⟩]⟩ = [(.state, 1)] := by
  constructor
  · simp [division, called, heightAll, generation, anyLive, Partner.inherits, siblingsLive, nephews, Family.callable, degreeAmongCollaterals,
      closest, ids, perHead, named]
    grind
  · simp [division, called, heightAll, generation, anyLive, Partner.inherits, siblingsLive, nephews, Family.callable, degreeAmongCollaterals]

/-! ## The State as heir -/

/-- What goes to purposes of social interest, at least, from an estate worth this after the liquidation, in cents.
    [CC art. 956] «Dos terceras partes del valor de ese caudal relicto será destinado a fines de interés social» -/
def forSocialPurposes (estate : NatCents) : NatCents := (2 * estate + 2) / 3

/-- The State never pays the debts beyond the goods.
    [CC art. 957] «se entenderá siempre aceptada la herencia a beneficio de inventario, sin necesidad de declaración alguna sobre ello»
    [CC art. 958] «Para que el Estado pueda tomar posesión de los bienes y derechos hereditarios habrá de preceder declaración administrativa de
    heredero» -/
def stateMayTakePossession (declaredHeir : Bool) : Bool := declaredHeir

theorem social_purposes_bounds (e : Nat) : 2 * e ≤ 3 * forSocialPurposes e ∧ forSocialPurposes e ≤ e := by
  show 2 * e ≤ 3 * ((2 * e + 2) / 3) ∧ (2 * e + 2) / 3 ≤ e
  omega

/-! ## Companion animals -/

/-- Where a companion animal of the deceased goes. -/
inductive PetGoesTo where
  | asTheWillSays
  | claimant
  | courtDecides
  | authorityMayGiveAway
  deriving DecidableEq, Repr

/-- `claimants` counts the heirs or legatees who claim the animal.
    [CC art. 914-bis] «A falta de disposición testamentaria relativa a los animales de compañía propiedad del causante, estos se entregarán a los
    herederos o legatarios que los reclamen de acuerdo con las leyes.» «Si ninguno de los sucesores quiere hacerse cargo del animal de compañía,
    el órgano administrativo competente podrá cederlo a un tercero para su cuidado y protección. Si más de un heredero reclama el animal de
    compañía y no hay acuerdo unánime sobre el destino del mismo, la autoridad judicial decidirá su destino teniendo en cuenta el bienestar
    del animal.» -/
def petGoesTo (inWill : Bool) (claimants : Nat) (unanimous : Bool) : PetGoesTo :=
  if inWill then .asTheWillSays
  else if claimants = 0 then .authorityMayGiveAway
  else if claimants = 1 ∨ unanimous then .claimant
  else .courtDecides

/-- A majority of the heirs does not dispose of the animal: the court comes in with the second claimant, unless all agree. -/
theorem pet_court_iff (w : Bool) (n : Nat) (u : Bool) : petGoesTo w n u = .courtDecides ↔ w = false ∧ 2 ≤ n ∧ u = false := by
  unfold petGoesTo
  cases w <;> cases u <;> simp <;> repeat' split
  all_goals first | omega | (simp; done) | (simp; omega)

end SpanishLaw.Family.IntestateSuccession
