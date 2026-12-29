import SpanishLaw.Core.OpenTexture
import SpanishLaw.Criminal.Punishment

/-!
# Several offences: continued offence, concurrence and the longest time served

How penalties for several offences are added, joined and cut. Lengths are in the penalty days of `Criminal/Punishment`.

COVERS LO:1995:10 73-79
LEFT OUT LO:1995:10 75: order of successive service; no length depends on it
LEFT OUT LO:1995:10 78: the return to the general regime is a decision of the supervising court; only its two outer limits are modelled
LEFT OUT LO:1995:10 79: the sentence must name the accessory penalties; no threshold
-/

namespace SpanishLaw.Criminal.Concurrence

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Continued offence -/

/-- Whether several acts are one continued offence.
    [LO:1995:10 art. 74] «No obstante lo dispuesto en el artículo anterior, el que, en ejecución de un plan preconcebido o aprovechando idéntica ocasión, realice una pluralidad de acciones u
    omisiones que ofendan a uno o varios sujetos e infrinjan el mismo precepto penal o preceptos de igual o semejante naturaleza, será castigado como autor de un delito o falta continuados»
    «Quedan exceptuadas de lo establecido en los apartados anteriores las ofensas a bienes eminentemente personales, salvo las constitutivas de infracciones contra el honor y la
    libertad e indemnidad sexuales que afecten al mismo sujeto pasivo. En estos casos, se atenderá a la naturaleza del hecho y del precepto infringido para aplicar o no la
    continuidad delictiva.» -/
structure Series where
  acts : Nat
  /-- A preconceived plan, or the same kind of occasion used again. -/
  planOrSameOccasion : Finding
  sameOrSimilarProvision : Bool
  eminentlyPersonalGood : Bool
  honourOrSexualFreedom : Bool
  sameVictim : Bool
  /-- For honour and sexual freedom of one victim: nature of the act and of the provision. -/
  natureAllows : Finding
  deriving DecidableEq, Repr

@[inherit_doc Series] def Series.continued (s : Series) : Prop :=
  2 ≤ s.acts ∧ s.planOrSameOccasion.isEstablished = true ∧ s.sameOrSimilarProvision = true
  ∧ (s.eminentlyPersonalGood = true → s.honourOrSexualFreedom = true ∧ s.sameVictim = true ∧ s.natureAllows.isEstablished = true)
instance (s : Series) : Decidable s.continued := inferInstanceAs (Decidable (_ ∧ _))

/-- Assaults on several victims are never one continued offence. -/
theorem no_continued_assaults (s : Series) (h : s.eminentlyPersonalGood = true) (hv : s.sameVictim = false) : ¬ s.continued := by
  intro ⟨_, _, _, k⟩; have := (k h).2.1; simp_all

/-- The frame of a continued offence, `r` being that of the most serious act.
    [LO:1995:10 art. 74] «con la pena señalada para la infracción más grave, que se impondrá en su mitad superior, pudiendo llegar hasta la mitad inferior de la pena superior en grado»
    Reading adopted: up to the end of that lower half. -/
def continuedFrame (k : Kind) (r : Range) : Range := ⟨(upperHalf r).lo, (lowerHalf (higher k r)).hi⟩

/-- Against property the losses are added before the offence is qualified.
    [LO:1995:10 art. 74] «Si se tratare de infracciones contra el patrimonio, se impondrá la pena teniendo en cuenta el perjuicio total causado.» -/
def totalLoss (losses : List NatCents) : NatCents := losses.foldr (· + ·) 0

/-- [LO:1995:10 art. 74] «impondrá, motivadamente, la pena superior en uno o dos grados, en la extensión que estime conveniente, si el hecho revistiere notoria gravedad y hubiere
    perjudicado a una generalidad de personas» -/
def massFrames (k : Kind) (r : Range) (notoriousGravity manyPersonsHarmed : Bool) : List Range :=
  if notoriousGravity && manyPersonsHarmed then [higher k r, higher k (higher k r)] else [continuedFrame k r]

/-- Splitting a taking into small ones does not help: the total does not depend on the pieces, and a threshold passed in sum is passed. -/
theorem splitting_does_not_help (a b : List NatCents) : totalLoss (a ++ b) = totalLoss a + totalLoss b := by
  induction a with
  | nil => simp [totalLoss]
  | cons x xs ih => simp only [totalLoss, List.cons_append, List.foldr_cons] at *; rw [ih, Nat.add_assoc]

/-- Ten thefts of 90 euros by one plan pass the 400 euros of ordinary theft. -/
theorem ten_small_thefts : euros 400 < totalLoss (List.replicate 10 (euros 90)) := by decide

/-- A continued fraud of six months to three years: twenty-one months and a day up to three years and nine months. -/
theorem continued_fraud : continuedFrame .prison (.ofMonths 6 36) = ⟨months 21 + 1, months 45⟩ := by decide

/-! ## One act, several offences -/

/-- One act that is several offences. The answer is the joint frame, or `none` where the offences are punished separately because the joint penalty would be
    worse. `separate` is the sum of what the offences would get one by one, `chosen` the penalty the court has in mind.
    [LO:1995:10 art. 77] «En el primer caso, se aplicará en su mitad superior la pena prevista para la infracción más grave, sin que pueda exceder de la que represente la suma de las que
    correspondería aplicar si se penaran separadamente las infracciones. Cuando la pena así computada exceda de este límite, se sancionarán las infracciones por separado.» -/
def singleAct (gravest : Range) (chosen separate : Nat) : Option Range :=
  if separate < chosen then none else some ⟨(upperHalf gravest).lo, min gravest.hi separate⟩

/-- One offence as the necessary means of another; the concrete penalties of both.
    [LO:1995:10 art. 77] «se impondrá una pena superior a la que habría correspondido, en el caso concreto, por la infracción más grave, y que no podrá exceder de la suma de las penas
    concretas que hubieran sido impuestas separadamente por cada uno de los delitos» -/
/- Not modelled: the longest time of art. 76 is a limit here too. -/
def means (a b : Nat) : Range := ⟨max a b + 1, a + b⟩

/-- Joining a means with its end is never worse than adding the penalties, and never as light as the heavier one alone. There is room for
    a penalty whenever both are punished. -/
theorem means_between (a b d : Nat) (h : (means a b).contains d) : max a b < d ∧ d ≤ a + b := by
  simp only [means, Range.contains] at h; omega
theorem means_possible (a b : Nat) (ha : 0 < a) (hb : 0 < b) : (means a b).lo ≤ (means a b).hi := by
  simp only [means]; omega

/-- A private document falsified to deceive: eight and ten months in the concrete case give between ten months and a day and eighteen. -/
theorem means_example : means (months 8) (months 10) = ⟨months 10 + 1, months 18⟩ := by decide

/-! ## The longest time served -/

/-- One conviction: the prison imposed, and the longest prison the law threatens (`none`: reviewable permanent prison). -/
structure Conviction where
  imposed : Nat
  statutoryMax : Option Nat
  terrorism : Bool
  deriving DecidableEq, Repr

def Conviction.above20 (c : Conviction) : Bool := match c.statutoryMax with | some m => years 20 < m | none => true
def Conviction.exactly20 (c : Conviction) : Bool := c.statutoryMax == some (years 20)

/-- The absolute limit in years. `none`: fewer than two offences, so that there is nothing to limit, or one with permanent prison is among them, and arts. 92 and 78 bis govern.
    [LO:1995:10 art. 76] «declarando extinguidas las que procedan desde que las ya impuestas cubran dicho máximo, que no podrá exceder de 20 años. Excepcionalmente, este límite máximo será: a) De
    25 años, cuando el sujeto haya sido condenado por dos o más delitos y alguno de ellos esté castigado por la ley con pena de prisión de hasta 20 años. b) De 30 años, cuando el sujeto haya sido
    condenado por dos o más delitos y alguno de ellos esté castigado por la ley con pena de prisión superior a 20 años. c) De 40 años, cuando el sujeto haya sido condenado por dos o más delitos y, al
    menos, dos de ellos estén castigados por la ley con pena de prisión superior a 20 años. d) De 40 años, cuando el sujeto haya sido condenado por dos o más delitos referentes a organizaciones y grupos
    terroristas» «se estará a lo dispuesto en los artículos 92 y 78 bis»
    Reading adopted: letter a) means offences whose longest prison is exactly twenty years; see `literal_letter_a`. -/
def absoluteLimit (cs : List Conviction) : Option Nat :=
  if 2 ≤ cs.length ∧ cs.any (·.statutoryMax.isNone) then none
  else if cs.length < 2 then none
  else if 2 ≤ cs.countP (·.above20) then some 40
  else if 2 ≤ cs.countP (·.terrorism) ∧ cs.any (fun c => c.terrorism && c.above20) then some 40
  else if cs.any (·.above20) then some 30
  else if cs.any (·.exactly20) then some 25
  else some 20

def heaviest (cs : List Conviction) : Nat := cs.foldr (fun c m => max c.imposed m) 0
def total (cs : List Conviction) : Nat := cs.foldr (fun c m => c.imposed + m) 0

/-- Time actually served. [LO:1995:10 art. 76] «No obstante lo dispuesto en el artículo anterior, el máximo de cumplimiento efectivo de la condena del culpable no podrá exceder del triple del
    tiempo por el que se le imponga la más grave de las penas en que haya incurrido» -/
def served (cs : List Conviction) (limitYears : Nat) : Nat := min (total cs) (min (3 * heaviest cs) (years limitYears))

theorem heaviest_le_total (cs : List Conviction) : heaviest cs ≤ total cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih => simp only [heaviest, total, List.foldr_cons] at *; omega

/-- The limit never brings a sentence below its heaviest penalty, as long as that is itself within the absolute limit. -/
theorem heaviest_is_served (cs : List Conviction) (l : Nat) (h : heaviest cs ≤ years l) : heaviest cs ≤ served cs l := by
  have := heaviest_le_total cs
  simp only [served]; omega

theorem total_replicate (n : Nat) (c : Conviction) : total (List.replicate n c) = n * c.imposed := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [List.replicate_succ, total, List.foldr_cons] at *; rw [ih, Nat.succ_mul, Nat.add_comm]

theorem heaviest_replicate (n : Nat) (c : Conviction) : heaviest (List.replicate (n + 1) c) = c.imposed := by
  induction n with
  | zero => simp [heaviest]
  | succ n ih => rw [List.replicate_succ]; simp only [heaviest, List.foldr_cons] at *; omega

/-- FINDING: from the fourth equal offence on, a further conviction adds no day: three and thirty serve the same. The triple of the gravest
    penalty is the whole time for any number of them; what grows is only the base for leave and release, and that from the seventh on (art. 78). -/
theorem fourth_offence_is_free (n l : Nat) (c : Conviction) :
    served (List.replicate (n + 3) c) l = served (List.replicate 3 c) l := by
  have h1 := heaviest_replicate (n + 2) c
  have h2 := heaviest_replicate 2 c
  have h3 := total_replicate (n + 3) c
  have h4 := total_replicate 3 c
  simp only [served]
  rw [show n + 3 = (n + 2) + 1 from rfl] at *
  rw [h1, h3, show (3 : Nat) = 2 + 1 from rfl] at *
  rw [h2, h4]
  have : 3 * c.imposed ≤ (n + 2 + 1) * c.imposed := Nat.mul_le_mul_right _ (by omega)
  omega

/-- FINDING: read literally, letter a) covers every offence with prison of up to twenty years, so any two offences punished with prison would
    raise the limit to twenty-five years and the general one of twenty, which can only matter with several offences, would govern nothing. Here two
    offences of at most six years meet the literal words of letter a).
    [LO:1995:10 art. 76] «alguno de ellos esté castigado por la ley con pena de prisión de hasta 20 años» -/
theorem literal_letter_a (cs : List Conviction) (h : ∀ c ∈ cs, c.above20 = false ∧ 2 ≤ cs.length) (hne : cs ≠ []) :
    ∃ c ∈ cs, ∃ m, c.statutoryMax = some m ∧ m ≤ years 20 := by
  match cs, hne with
  | c :: rest, _ =>
    have := (h c (List.mem_cons_self ..)).1
    refine ⟨c, List.mem_cons_self .., ?_⟩
    unfold Conviction.above20 at this
    split at this
    · next m hm => exact ⟨m, hm, by simpa using this⟩
    · simp at this

/-- Worked cases of the limit: two homicides, two murders, one murder with a theft, a terrorist murder with another offence of terrorism. -/
theorem limits_by_offences :
    let homicide : Conviction := ⟨years 12, some (years 15), false⟩
    let murder : Conviction := ⟨years 20, some (years 25), false⟩
    let theft : Conviction := ⟨months 12, some (months 18), false⟩
    absoluteLimit [homicide, homicide] = some 20 ∧ absoluteLimit [murder, murder] = some 40 ∧ absoluteLimit [murder, theft] = some 30
    ∧ absoluteLimit [⟨years 20, some (years 25), true⟩, ⟨years 6, some (years 8), true⟩] = some 40
    ∧ served [homicide, homicide] 20 = years 20 ∧ absoluteLimit [murder] = none := by decide

/-- Offences judged in different proceedings share one limit only if committed before the first of them was judged.
    [LO:1995:10 art. 76] «La limitación se aplicará aunque las penas se hayan impuesto en distintos procesos cuando lo hayan sido por hechos cometidos antes de la fecha en que fueron enjuiciados los
    que, siendo objeto de acumulación, lo hubieran sido en primer lugar.» -/
def joined (firstJudged : Date) (committed : List Date) : Prop := ∀ d ∈ committed, d < firstJudged
instance (f : Date) (ds : List Date) : Decidable (joined f ds) := inferInstanceAs (Decidable (∀ d ∈ ds, d < f))

/-- Whether the court may count leave, third grade and conditional release from the whole sum instead of the limit.
    [LO:1995:10 art. 78] «Si a consecuencia de las limitaciones establecidas en el apartado 1 del artículo 76 la pena a cumplir resultase inferior a la mitad de la suma total de las
    impuestas, el juez o tribunal sentenciador podrá acordar que los beneficios penitenciarios, los permisos de salida, la clasificación en tercer grado y el cómputo de tiempo para la libertad
    condicional se refieran a la totalidad de las penas impuestas en las sentencias.» -/
def benefitsFromTotal (cs : List Conviction) (limitYears : Nat) : Prop := 2 * served cs limitYears < total cs
instance (cs : List Conviction) (l : Nat) : Decidable (benefitsFromTotal cs l) := inferInstanceAs (Decidable (_ < _))

/-- Equal offences reach that rule with the seventh, whatever their length, if the triple decides. -/
theorem seventh_offence_opens_art_78 (n : Nat) (c : Conviction) (l : Nat) (hc : 0 < c.imposed) (hl : 3 * c.imposed ≤ years l) (hn : 3 ≤ n) :
    benefitsFromTotal (List.replicate n c) l ↔ 7 ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := heaviest_replicate m c
  have h2 := total_replicate (m + 1) c
  simp only [benefitsFromTotal, served, h1, h2]
  have h3 : 3 * c.imposed ≤ (m + 1) * c.imposed := Nat.mul_le_mul_right _ hn
  have e : min ((m + 1) * c.imposed) (min (3 * c.imposed) (years l)) = 3 * c.imposed := by omega
  rw [e, ← Nat.mul_assoc]
  constructor
  · intro h; have := Nat.lt_of_mul_lt_mul_right h; omega
  · intro h; exact Nat.mul_lt_mul_of_pos_right (by omega) hc

/-- For terrorism and organised crime the general regime can come back only near the end: a fifth of the limit left for the third grade, an eighth for conditional release.
    [LO:1995:10 art. 78] «Al tercer grado penitenciario, cuando quede por cumplir una quinta parte del límite máximo de cumplimiento de la condena. b) A la libertad condicional, cuando quede por cumplir una
    octava parte del límite máximo de cumplimiento de la condena.» -/
def lateReturn (limit done : Nat) (conditionalRelease : Bool) : Prop :=
  if conditionalRelease then 8 * (limit - done) ≤ limit else 5 * (limit - done) ≤ limit
instance (a b : Nat) (c : Bool) : Decidable (lateReturn a b c) := by unfold lateReturn; infer_instance

/-! ## Permanent prison with other offences -/

/-- The three cases of art. 78 bis. -/
inductive PermanentCase where | a | b | c
  deriving DecidableEq, Repr

/-- `permanent`: offences punished with permanent prison; `rest`: sum of the other penalties.
    [LO:1995:10 art. 78-bis] «y el resto de las penas impuestas sumen un total que exceda de cinco años» «y el resto de las penas impuestas sumen un total que exceda de quince años»
    «dos o más de ellos estén castigados con una pena de prisión permanente revisable, o bien uno de ellos esté castigado con una pena de prisión permanente revisable y el resto de penas
    impuestas sumen un total de veinticinco años o más» -/
def permanentCase (permanent rest : Nat) : Option PermanentCase :=
  if 2 ≤ permanent ∨ (permanent = 1 ∧ years 25 ≤ rest) then some .c
  else if permanent = 1 ∧ years 15 < rest then some .b
  else if permanent = 1 ∧ years 5 < rest then some .a
  else none

/-- Years before the third grade. [LO:1995:10 art. 78-bis] «de un mínimo de dieciocho años de prisión» «de un mínimo de veinte años de prisión» «de un mínimo de veintidós años de prisión» «serán de veinticuatro
    años de prisión, en los supuestos a que se refieren las letras a) y b) del apartado primero, y de treinta y dos años de prisión en el de la letra c) del apartado primero» -/
def thirdGradeYears (organised : Bool) : PermanentCase → Nat
  | .a => if organised then 24 else 18
  | .b => if organised then 24 else 20
  | .c => if organised then 32 else 22

/-- Years before the rest can be suspended. Paragraph 3 says b) at its end where only c) makes sense: b) already has twenty-eight years.
    [LO:1995:10 art. 78-bis] «Un mínimo de veinticinco años de prisión, en los supuestos a los que se refieren las letras a) y b) del apartado anterior. b) Un mínimo de treinta años de prisión en el de la
    letra c) del apartado anterior.» «un mínimo de veintiocho años de prisión, en los supuestos a que se refieren las letras a) y b) del apartado primero, y de treinta y cinco años de prisión en
    el de la letra b)»
    Reading adopted: that second «letra b)» is c), as the editors of the BOE also note. -/
def suspensionYears (organised : Bool) : PermanentCase → Nat
  | .a | .b => if organised then 28 else 25
  | .c => if organised then 35 else 30

/-- The years that paragraph 3 literally gives to each letter for organised crime. -/
def literalSuspensionYears : PermanentCase → List Nat
  | .a => [28]
  | .b => [28, 35]
  | .c => []

/-- FINDING: the last sentence of art. 78 bis gives letter b) two different times, and letter c), the gravest case, none. -/
theorem wrong_letter : (literalSuspensionYears .b).length = 2 ∧ literalSuspensionYears .c = [] := by decide

/-- Every step in gravity keeps or lengthens both times, and the third grade never comes later than the suspension. -/
theorem permanent_times_ordered (o : Bool) :
    thirdGradeYears o .a ≤ thirdGradeYears o .b ∧ thirdGradeYears o .b ≤ thirdGradeYears o .c
    ∧ suspensionYears o .b ≤ suspensionYears o .c ∧ ∀ k, thirdGradeYears o k ≤ suspensionYears o k := by
  refine ⟨?_, ?_, ?_, fun k => ?_⟩ <;> cases o <;> try cases k
  all_goals decide

/-- FINDING: other penalties of up to five years in all, beside a permanent sentence, fall under no letter of art. 78 bis. Reading adopted: for the third grade
    the fifteen years of art. 36 then remain, as if there were no second offence. -/
theorem small_second_offence_is_ignored :
    permanentCase 1 (years 5) = none ∧ permanentCase 1 (years 5 + 1) = some .a ∧ thirdGradeFrom true false false 0 = years 15 := by decide

/-- Offences in real concurrence are punished with all their penalties, together where their nature allows.
    [LO:1995:10 art. 73] «se le impondrán todas las penas correspondientes a las diversas infracciones para su cumplimiento simultáneo, si fuera posible, por la naturaleza y efectos de las
    mismas» -/
def lengthTogether (compatible : Bool) (a b : Nat) : Nat := if compatible then max a b else a + b

/-- One act pays less than two: the upper half of the gravest offence never passes its own maximum, while two acts add up. -/
theorem single_act_is_milder (r : Range) (chosen separate : Nat) (f : Range) (h : singleAct r chosen separate = some f) :
    f.hi ≤ r.hi ∧ f.hi ≤ separate := by
  simp only [singleAct] at h; split at h <;> simp_all; subst h; dsimp only; omega

end SpanishLaw.Criminal.Concurrence
