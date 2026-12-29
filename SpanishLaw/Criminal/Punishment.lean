import SpanishLaw.Core.Days
import SpanishLaw.Core.Money

/-!
# Penalties: kinds, classes, degrees, day-fines and the rules that fix the frame

The arithmetic of the general part of the Criminal Code. A frame of a penalty is a range of days; the rules of degrees and halves
act on it exactly. Concurrence of offences and the longest time served are in `Criminal/Concurrence`.

COVERS LO:1995:10 32-72
LEFT OUT LO:1995:10 32, 34, 35, 39: definitions of kinds of penalties; no threshold or validity
LEFT OUT LO:1995:10 33: duties and powers of the judicial administrator of a company; the penalties of legal persons are in Criminal/CorporateLiability
LEFT OUT LO:1995:10 36: third grade is modelled for its times only; the power of the supervising court to depart from half in other cases is an assessment
LEFT OUT LO:1995:10 37: service at weekends or in a prison centre is a decision of the court
LEFT OUT LO:1995:10 38, 41, 42, 43, 44, 45, 46, 48, 51, 59, 60, 72: effects and execution of single penalties, without a threshold
LEFT OUT LO:1995:10 49: conditions of execution of community work under the supervising court
LEFT OUT LO:1995:10 50, 53: the special rules of legal persons beyond the limits of days, quotas and instalments
LEFT OUT LO:1995:10 54, 56: which accessory disqualification is chosen is a decision of the court
LEFT OUT LO:1995:10 58: the case of a deprivation that coincided with one of another cause is an input
LEFT OUT LO:1995:10 61, 62, 63, 64, 65, 67, 68: in Criminal/Liability
LEFT OUT LO:1995:10 69: in Criminal/Minors
LEFT OUT LO:1995:10 66-bis: in Criminal/CorporateLiability
-/

namespace SpanishLaw.Criminal.Punishment

open SpanishLaw.Core

/-! ## Time -/

/-- Length of penalties in days.
    [LO:1995:10 art. 50] «A efectos de cómputo, cuando se fije la duración por meses o por años, se entenderá que los meses son de treinta
    días y los años de trescientos sesenta.»
    Reading adopted: the Code says this for fines only; here it serves to compare the frames of the other penalties too. The day on
    which a term of prison ends is not computed with it. -/
def months (n : Nat) : Nat := 30 * n
@[inherit_doc months] def years (n : Nat) : Nat := 360 * n

/-- A frame: the shortest and the longest penalty that may be imposed, in days. -/
structure Range where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Range.contains (r : Range) (d : Nat) : Prop := r.lo ≤ d ∧ d ≤ r.hi
instance (r : Range) (d : Nat) : Decidable (r.contains d) := inferInstanceAs (Decidable (_ ∧ _))

def Range.ofMonths (a b : Nat) : Range := ⟨months a, months b⟩
def Range.ofYears (a b : Nat) : Range := ⟨years a, years b⟩

/-! ## Kinds and classes -/

/-- The penalties of natural persons whose class the Code fixes. -/
inductive Kind where
  | reviewablePermanentPrison | prison | homeDetention
  | absoluteDisqualification | specialDisqualification | animalDisqualification | suspension
  | driving | weapons | residence | approach | communication
  | communityWork | fine | proportionalFine | lossOfParentalAuthority
  deriving DecidableEq, Repr

/-- Classes of penalties and of offences. [LO:1995:10 art. 33] «las penas se clasifican en graves, menos graves y leves» -/
inductive Class where
  | light | lessGrave | grave
  deriving DecidableEq, Repr

def Class.rank : Class → Nat | .light => 0 | .lessGrave => 1 | .grave => 2
def Class.worst (a b : Class) : Class := if a.rank ≤ b.rank then b else a

/-- The class of a penalty of `d` days; `none` where the article names no class for that length.
    [LO:1995:10 art. 33] «La prisión permanente revisable. b) La prisión superior a cinco años. c) La inhabilitación absoluta. d) Las inhabilitaciones
    especiales por tiempo superior a cinco años. e) La suspensión de empleo o cargo público por tiempo superior a cinco años. f) La privación
    del derecho a conducir vehículos a motor y ciclomotores por tiempo superior a ocho años.» «La prisión de tres meses hasta cinco años.»
    «La privación del derecho a conducir vehículos a motor y ciclomotores de un año y un día a ocho años.» «La multa de más de tres meses.
    k) La multa proporcional, cualquiera que fuese su cuantía, salvo lo dispuesto en el apartado 7 de este artículo. l) Los trabajos en beneficio
    de la comunidad de treinta y un días a un año.» «por tiempo inferior a seis meses» «por tiempo de un mes a menos de seis meses» «La multa de hasta
    tres meses. h) La localización permanente de un día a tres meses. i) Los trabajos en beneficio de la comunidad de uno a treinta días.» -/
def classOf (k : Kind) (d : Nat) : Option Class :=
  match k with
  | .reviewablePermanentPrison | .absoluteDisqualification | .lossOfParentalAuthority => some .grave
  | .prison => if years 5 < d then some .grave else if months 3 ≤ d then some .lessGrave else none
  | .specialDisqualification | .suspension => if years 5 < d then some .grave else some .lessGrave
  | .animalDisqualification =>
      if years 5 < d then some .grave else if years 1 < d then some .lessGrave else if months 3 ≤ d then some .light else none
  | .driving | .weapons =>
      if years 8 < d then some .grave else if years 1 < d then some .lessGrave else if months 3 ≤ d then some .light else none
  | .residence => if years 5 < d then some .grave else if months 6 ≤ d then some .lessGrave else some .light
  | .approach | .communication =>
      if years 5 < d then some .grave else if months 6 ≤ d then some .lessGrave else if months 1 ≤ d then some .light else none
  | .communityWork => if d = 0 ∨ years 1 < d then none else if d ≤ 30 then some .light else some .lessGrave
  | .homeDetention => if d = 0 ∨ months 3 < d then none else some .light
  | .fine => if months 3 < d then some .lessGrave else some .light
  | .proportionalFine => some .lessGrave

/-- The normal limits of each penalty.
    [LO:1995:10 art. 36] «La pena de prisión tendrá una duración mínima de tres meses y máxima de veinte años, salvo lo que excepcionalmente
    dispongan otros preceptos del presente Código.»
    [LO:1995:10 art. 37] «La localización permanente tendrá una duración de hasta seis meses.»
    [LO:1995:10 art. 40] «La pena de inhabilitación absoluta tendrá una duración de seis a 20 años; las de inhabilitación especial, de tres meses a 20 años, y la
    de suspensión de empleo o cargo público, de tres meses a seis años. 2. La pena de privación del derecho a conducir vehículos a motor y ciclomotores, y la de
    privación del derecho a la tenencia y porte de armas, tendrán una duración de tres meses a 10 años.» «tendrá una duración de hasta 10 años» «tendrá
    una duración de un mes a 10 años. 4. La pena de trabajos en beneficio de la comunidad tendrá una duración de un día a un año. 5. La duración de cada una de estas penas
    será la prevista en los apartados anteriores, salvo lo que excepcionalmente dispongan otros preceptos de este Código.»
    [LO:1995:10 art. 50] «Su extensión mínima será de diez días y la máxima de dos años.» -/
def limits : Kind → Option Range
  | .prison => some ⟨months 3, years 20⟩
  | .homeDetention => some ⟨1, months 6⟩
  | .absoluteDisqualification => some ⟨years 6, years 20⟩
  | .specialDisqualification | .animalDisqualification => some ⟨months 3, years 20⟩
  | .suspension => some ⟨months 3, years 6⟩
  | .driving | .weapons => some ⟨months 3, years 10⟩
  | .residence => some ⟨1, years 10⟩
  | .approach | .communication => some ⟨months 1, years 10⟩
  | .communityWork => some ⟨1, years 1⟩
  | .fine => some ⟨10, years 2⟩
  | .reviewablePermanentPrison | .proportionalFine | .lossOfParentalAuthority => none

/-- FINDING: home detention can last six months, and art. 33 gives a class only to that of up to three: a home detention of four months is
    neither light nor less grave. -/
theorem home_detention_without_class :
    (∃ r, limits .homeDetention = some r ∧ r.contains (months 4)) ∧ classOf .homeDetention (months 4) = none := by
  refine ⟨⟨_, rfl, ?_⟩, ?_⟩ <;> decide

/-- All other penalties of fixed kind have a class throughout their normal limits. -/
theorem class_within_limits (k : Kind) (r : Range) (d : Nat) (hk : k ≠ .homeDetention) (h : limits k = some r) (hd : r.contains d) :
    (classOf k d).isSome := by
  cases k <;> simp [limits] at h hk <;> subst h <;>
    simp only [Range.contains, months, years] at hd <;> simp only [classOf, months, years] <;> grind

/-- A longer penalty of the same kind is never of a lower class. -/
theorem class_monotone (k : Kind) (a b : Nat) (ca cb : Class) (hab : a ≤ b) (ha : classOf k a = some ca) (hb : classOf k b = some cb) :
    ca.rank ≤ cb.rank := by
  cases k <;> simp only [classOf, months, years] at ha hb <;> grind [Class.rank]

/-- The class of an offence whose law threatens one penalty with this frame.
    [LO:1995:10 art. 13] «Cuando la pena, por su extensión, pueda incluirse a la vez entre las mencionadas en los dos primeros números de este artículo, el
    delito se considerará, en todo caso, como grave. Cuando la pena, por su extensión, pueda considerarse como leve y como menos grave, el
    delito se considerará, en todo caso, como leve.» -/
def offenceClass (k : Kind) (r : Range) : Option Class :=
  match classOf k r.lo, classOf k r.hi with
  | _, some .grave => some .grave
  | some .light, some _ => some .light
  | some .light, none => some .light
  | none, c => c
  | c, _ => c

/-- FINDING: a fine from three to twelve months makes the offence light, however high it goes, because its first day belongs to the
    light penalties; one day more at the bottom makes it less grave. Omission of help stands on the
    light side, and so does negligent homicide of the less grave kind (three to eighteen months, art. 142.2); both prescribe in one year.
    [LO:1995:10 art. 195] «será castigado con la pena de multa de tres a doce meses» -/
theorem fine_from_three_months_is_light :
    offenceClass .fine (.ofMonths 3 12) = some .light ∧ offenceClass .fine (.ofMonths 3 18) = some .light
    ∧ offenceClass .fine ⟨months 3 + 1, months 4⟩ = some .lessGrave := by decide

/-- Prison never makes a light offence, and above five years it makes a grave one. -/
theorem prison_class (r : Range) (h : months 3 ≤ r.lo) (hr : r.lo ≤ r.hi) :
    offenceClass .prison r = some (if years 5 < r.hi then .grave else .lessGrave) := by
  simp only [offenceClass, classOf, months, years] at *
  grind

/-- An offence with several penalties, cumulative or alternative. Reading adopted: art. 13 speaks of one penalty and not of several;
    the most serious of them gives the class. -/
def offenceClassOf : List (Kind × Range) → Option Class
  | [] => none
  | (k, r) :: rest =>
      match offenceClass k r, offenceClassOf rest with
      | some a, some b => some (a.worst b)
      | some a, none => some a
      | none, b => b

/-! ## Degrees and halves -/

/-- What art. 70.3 allows as the longest penalty when the higher degree goes beyond the normal limit; `none` where it names none.
    [LO:1995:10 art. 70] «Si la pena determinada fuera la de prisión, la misma pena, con la cláusula de que su duración máxima será de 30 años. 2.º Si fuera de
    inhabilitación absoluta o especial, la misma pena, con la cláusula de que su duración máxima será de 30 años. 3.º Si fuera de suspensión de empleo o cargo
    público, la misma pena, con la cláusula de que su duración máxima será de ocho años.» «la cláusula de que su duración máxima será de 15 años» «la cláusula
    de que su duración máxima será de 20 años» «Si fuera de multa, la misma pena, con la cláusula de que su duración máxima será de 30 meses.» -/
def exceptionalCap : Kind → Option Nat
  | .prison | .absoluteDisqualification | .specialDisqualification | .animalDisqualification => some (years 30)
  | .suspension => some (years 8)
  | .driving => some (years 15)
  | .weapons | .residence | .approach | .communication => some (years 20)
  | .fine => some (months 30)
  | _ => none

/-- The higher degree. [LO:1995:10 art. 70] «La pena superior en grado se formará partiendo de la cifra máxima señalada por la ley para el delito de que se trate
    y aumentando a ésta la mitad de su cuantía, constituyendo la suma resultante su límite máximo. El límite mínimo de la pena superior en grado será el
    máximo de la pena señalada por la ley para el delito de que se trate, incrementado en un día o en un día multa» «el día o el día multa se considerarán
    indivisibles y actuaran como unidades penológicas de más o menos, según los casos» -/
def higher (k : Kind) (r : Range) : Range :=
  let top := r.hi + r.hi / 2
  ⟨r.hi + 1, match exceptionalCap k with | some c => min top c | none => top⟩

/-- The lower degree. [LO:1995:10 art. 70] «La pena inferior en grado se formará partiendo de la cifra mínima señalada para el delito de que se trate y
    deduciendo de ésta la mitad de su cuantía, constituyendo el resultado de tal deducción su límite mínimo. El límite máximo de la pena inferior en grado será el
    mínimo de la pena señalada por la ley para el delito de que se trate, reducido en un día o en un día multa según la naturaleza de la pena a imponer.»
    [LO:1995:10 art. 71] «los jueces o tribunales no quedarán limitados por las cuantías mínimas señaladas en la ley a cada clase de pena»
    Reading adopted: half of an odd number of days is taken off without its fraction. -/
def lower (r : Range) : Range := ⟨r.lo - r.lo / 2, r.lo - 1⟩

/-- `n` degrees down, each from the one before. -/
def lowerBy : Nat → Range → Range
  | 0, r => r
  | n + 1, r => lowerBy n (lower r)

/-- [LO:1995:10 art. 70] «La pena inferior en grado a la de prisión permanente es la pena de prisión de veinte a treinta años.» -/
def belowPermanentPrison : Range := .ofYears 20 30

/-- The last day of the lower half. -/
def Range.middle (r : Range) : Nat := r.lo + (r.hi - r.lo) / 2
def lowerHalf (r : Range) : Range := ⟨r.lo, r.middle⟩
/-- The day after the lower half begins the upper one. Reading adopted: art. 70.2 calls the day indivisible, so the halves share no day. -/
def upperHalf (r : Range) : Range := ⟨r.middle + 1, r.hi⟩

/-- The two halves cover the frame and do not overlap. -/
theorem halves_partition (r : Range) (h : r.lo ≤ r.hi) (d : Nat) :
    r.contains d ↔ ((lowerHalf r).contains d ∧ ¬ (upperHalf r).contains d) ∨ (¬ (lowerHalf r).contains d ∧ (upperHalf r).contains d) := by
  simp only [Range.contains, lowerHalf, upperHalf, Range.middle]; omega

/-- The degrees join without a gap and without a day in common. -/
theorem degrees_are_adjacent (k : Kind) (r : Range) (h : 0 < r.lo) :
    (lower r).hi + 1 = r.lo ∧ (higher k r).lo = r.hi + 1 := by
  refine ⟨?_, rfl⟩
  simp only [lower]; omega

/-- A lower degree of a frame that starts with two days or more is a frame, and is wholly below it. -/
theorem lower_is_below (r : Range) (h : 2 ≤ r.lo) : (lower r).lo ≤ (lower r).hi ∧ (lower r).hi < r.lo := by
  simp only [lower]; omega

/-- Raising a penalty and lowering it again does not lead back. One to three years become three to four and a half, and then eighteen
    months to three years. -/
theorem up_and_down_is_not_neutral :
    lower (higher .prison (.ofYears 1 3)) = ⟨years 3 + 1 - (years 3 + 1) / 2, years 3⟩ ∧ lower (higher .prison (.ofYears 1 3)) ≠ .ofYears 1 3 := by decide

/-- Homicide of ten to fifteen years: the attempt, one or two degrees lower, and the higher degree, which may pass the limit of twenty years. -/
theorem degrees_of_ten_to_fifteen :
    lower (.ofYears 10 15) = ⟨years 5, years 10 - 1⟩ ∧ lowerBy 2 (.ofYears 10 15) = ⟨months 30, years 5 - 1⟩
    ∧ higher .prison (.ofYears 10 15) = ⟨years 15 + 1, months 270⟩ := by decide

/-- FINDING: art. 70.3 lists the longest durations for penalties raised above their normal limit and forgets community work and home
    detention. The higher degree of community work of one year passes the limit of art. 40 and has no cap of its own. -/
theorem no_cap_for_community_work :
    exceptionalCap .communityWork = none ∧ exceptionalCap .homeDetention = none
    ∧ (∃ r, limits .communityWork = some r ∧ r.hi < (higher .communityWork r).hi) := by
  refine ⟨rfl, rfl, _, rfl, ?_⟩; decide

/-- FINDING: legal persons can be fined for up to five years, but the only cap of art. 70.3 on a raised fine is thirty months. For a corporate
    fine of two to five years the higher degree would begin above its own end.
    [LO:1995:10 art. 50] «Las penas de multa imponibles a personas jurídicas tendrán una extensión máxima de cinco años.» -/
theorem raised_corporate_fine_is_empty : (higher .fine (.ofYears 2 5)).hi < (higher .fine (.ofYears 2 5)).lo := by decide

/-! ## The rules of art. 66 -/

/-- What remains after weighing circumstances of both signs; the court decides. -/
inductive Residue where | nothing | qualifiedMitigation | qualifiedAggravation
  deriving DecidableEq, Repr

/-- The circumstances found in an intentional offence that is not light. `ordinary` mitigating ones do not include the very qualified.
    Circumstances already part of the offence do not count: [LO:1995:10 art. 67] «Las reglas del artículo anterior no se aplicarán a las circunstancias agravantes o
    atenuantes que la Ley haya tenido en cuenta al describir o sancionar una infracción» -/
structure Circumstances where
  ordinaryMitigating : Nat
  veryQualifiedMitigating : Nat
  aggravating : Nat
  /-- Recidivism after three final convictions of the same title and nature; it is also one of `aggravating`. -/
  qualifiedRecidivism : Bool
  residue : Residue
  deriving DecidableEq, Repr

def Circumstances.mitigating (c : Circumstances) : Nat := c.ordinaryMitigating + c.veryQualifiedMitigating

/-- The frames among which the court may choose. The first is where it stays if it does not use a power.
    [LO:1995:10 art. 66] «Cuando concurra sólo una circunstancia atenuante, aplicarán la pena en la mitad inferior de la que fije la ley para el delito. 2.ª Cuando
    concurran dos o más circunstancias atenuantes, o una o varias muy cualificadas, y no concurra agravante alguna, aplicarán la pena inferior en uno o dos grados»
    «Cuando concurra sólo una o dos circunstancias agravantes, aplicarán la pena en la mitad superior de la que fije la ley para el delito. 4.ª Cuando concurran más de
    dos circunstancias agravantes y no concurra atenuante alguna, podrán aplicar la pena superior en grado a la establecida por la ley, en su mitad inferior.
    5.ª Cuando concurra la circunstancia agravante de reincidencia con la cualificación de que el culpable al delinquir hubiera sido condenado ejecutoriamente, al menos, por tres
    delitos comprendidos en el mismo título de este Código, siempre que sean de la misma naturaleza, podrán aplicar la pena superior en grado a la prevista por la ley»
    «Cuando no concurran atenuantes ni agravantes aplicarán la pena establecida por la ley para el delito cometido, en la extensión que estimen adecuada»
    «Cuando concurran atenuantes y agravantes, las valorarán y compensarán racionalmente para la individualización de la pena. En el caso de persistir un fundamento
    cualificado de atenuación aplicarán la pena inferior en grado. Si se mantiene un fundamento cualificado de agravación, aplicarán la pena en su mitad superior.»
    Reading adopted: where rule 4 is not used, no rule narrows the frame. -/
def frames (k : Kind) (r : Range) (c : Circumstances) : List Range :=
  let raised := if c.qualifiedRecidivism && 0 < c.aggravating then [higher k r] else []
  if 0 < c.mitigating ∧ 0 < c.aggravating then
    (match c.residue with
     | .nothing => [r]
     | .qualifiedMitigation => [lower r]
     | .qualifiedAggravation => [upperHalf r]) ++ raised
  else if 0 < c.mitigating then
    if c.veryQualifiedMitigating = 0 ∧ c.ordinaryMitigating = 1 then [lowerHalf r] else [lower r, lowerBy 2 r]
  else if c.aggravating = 0 then [r]
  else if c.aggravating ≤ 2 then upperHalf r :: raised
  else r :: lowerHalf (higher k r) :: raised

/-- Whether the rules bind the court at all. [LO:1995:10 art. 66] «En los delitos leves y en los delitos imprudentes, los jueces o tribunales aplicarán las
    reglas a su prudente arbitrio, sin sujetarse a las reglas prescritas en el apartado anterior, salvo lo dispuesto para los tipos agravados por multirreincidencia de
    delitos leves.» -/
def rulesBind (light negligent aggravatedByRepeatedLightOffences : Bool) : Bool :=
  aggravatedByRepeatedLightOffences || !(light || negligent)

/-- FINDING: one or two aggravating circumstances oblige the court to stay in the upper half; three only allow it to go higher. If it does not,
    no rule keeps it out of the lower half, because rule 3 speaks of one or two only. The person with three aggravating circumstances can
    get a penalty closed to the person with one. -/
theorem third_aggravating_circumstance_opens_lower_half :
    let r := Range.ofYears 2 6
    (∀ f ∈ frames .prison r ⟨0, 0, 1, false, .nothing⟩, ¬ f.contains (years 2))
    ∧ (∃ f ∈ frames .prison r ⟨0, 0, 3, false, .nothing⟩, f.contains (years 2)) := by
  simp only [frames]; decide

/-- Without aggravating circumstances the court never goes above the frame of the law. -/
theorem no_increase_without_aggravation (k : Kind) (r : Range) (c : Circumstances) (h : c.aggravating = 0) (hr : r.lo ≤ r.hi) (hl : 0 < r.lo) :
    ∀ f ∈ frames k r c, f.hi ≤ r.hi := by
  intro f hf
  simp only [frames, h] at hf
  by_cases hm : 0 < c.mitigating
  · by_cases ho : c.veryQualifiedMitigating = 0 ∧ c.ordinaryMitigating = 1 <;>
      simp [hm, ho] at hf
    · subst hf; simp only [lowerHalf, Range.middle]; omega
    · rcases hf with rfl | rfl <;> simp only [lowerBy, lower] <;> omega
  · simp [hm] at hf; subst hf; exact Nat.le_refl _

/-! ## Less than three months of prison -/

/-- What replaces a prison term of `d` days below three months. -/
structure Replacement where
  fineQuotas : Nat
  workDays : Nat
  homeDetentionDays : Nat
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 71] «No obstante, cuando por aplicación de las reglas anteriores proceda imponer una pena de prisión inferior a tres meses, ésta será en todo caso
    sustituida por multa, trabajos en beneficio de la comunidad, o localización permanente, aunque la ley no prevea estas penas para el delito de que se trate,
    sustituyéndose cada día de prisión por dos cuotas de multa o por una jornada de trabajo o por un día de localización permanente.» -/
def replacement (d : Nat) : Option Replacement := if d < months 3 then some ⟨2 * d, d, d⟩ else none

/-! ## Day-fines -/

/-- A day-fine. The quota is in cents. -/
structure DayFine where
  days : Nat
  dailyQuota : NatCents
  deriving DecidableEq, Repr

def DayFine.amount (f : DayFine) : NatCents := f.days * f.dailyQuota

/-- [LO:1995:10 art. 50] «La cuota diaria tendrá un mínimo de dos y un máximo de 400 euros, excepto en el caso de las multas imponibles a las personas jurídicas, en las que la cuota
    diaria tendrá un mínimo de 30 y un máximo de 5.000 euros.» «Las penas de multa imponibles a personas jurídicas tendrán una extensión máxima de cinco años.»
    The longest fine of a natural person is that of `limits`; a raised one may reach thirty months. -/
def DayFine.lawful (f : DayFine) (legalPerson raisedDegree : Bool) : Prop :=
  if legalPerson then 10 ≤ f.days ∧ f.days ≤ years 5 ∧ euros 30 ≤ f.dailyQuota ∧ f.dailyQuota ≤ euros 5000
  else 10 ≤ f.days ∧ f.days ≤ (if raisedDegree then months 30 else years 2) ∧ euros 2 ≤ f.dailyQuota ∧ f.dailyQuota ≤ euros 400
instance (f : DayFine) (l r : Bool) : Decidable (f.lawful l r) := by unfold DayFine.lawful; infer_instance

/-- The highest day-fines: 288 000 euros for a natural person, nine million for a legal person. -/
theorem highest_day_fines (f : DayFine) :
    (f.lawful false false → f.amount ≤ euros 288000) ∧ (f.lawful true false → f.amount ≤ euros 9000000) := by
  constructor <;> intro h <;> simp [DayFine.lawful, years, euros] at h <;> simp only [DayFine.amount, euros]
  · exact show f.days * f.dailyQuota ≤ 720 * 40000 from Nat.mul_le_mul h.2.1 h.2.2.2
  · exact show f.days * f.dailyQuota ≤ 1800 * 500000 from Nat.mul_le_mul h.2.1 h.2.2.2

/-- Days of deprivation of liberty for unpaid quotas.
    [LO:1995:10 art. 53] «quedará sujeto a una responsabilidad personal subsidiaria de un día de privación de libertad por cada dos cuotas diarias no satisfechas» «Esta
    responsabilidad subsidiaria no se impondrá a los condenados a pena privativa de libertad superior a cinco años.»
    Reading adopted: a single quota left over counts for nothing. -/
def daysForUnpaid (unpaidQuotas custodialPenalty : Nat) : Nat := if years 5 < custodialPenalty then 0 else unpaidQuotas / 2

/-- [LO:1995:10 art. 53] «la responsabilidad personal subsidiaria que proceda, que no podrá exceder, en ningún caso, de un año de duración» -/
def proportionalFineDaysAllowed (daysSet custodialPenalty : Nat) : Prop :=
  if years 5 < custodialPenalty then daysSet = 0 else daysSet ≤ years 1
instance (a b : Nat) : Decidable (proportionalFineDaysAllowed a b) := by unfold proportionalFineDaysAllowed; infer_instance

/-- The rates agree: prison replaced by a fine that is then not paid gives back the same number of days. -/
theorem replacement_round_trip (d : Nat) (x : Replacement) (h : replacement d = some x) : daysForUnpaid x.fineQuotas d = d := by
  simp only [replacement] at h
  split at h
  · next hd =>
    simp only [Option.some.injEq] at h; subst h
    simp only [months] at hd
    simp only [daysForUnpaid, years, show ¬ (360 * 5 < d) by omega, ite_false]; omega
  · simp at h

/-- FINDING: five years and one day of prison free from subsidiary liability altogether, five years do not, so the heavier sentence can cost less time:
    five years with a fine of twenty months unpaid mean three hundred days more. -/
theorem subsidiary_liability_cliff :
    daysForUnpaid (months 20) (years 5) = 300 ∧ daysForUnpaid (months 20) (years 5 + 1) = 0
    ∧ years 5 + 1 + daysForUnpaid (months 20) (years 5 + 1) < years 5 + daysForUnpaid (months 20) (years 5) := by decide

/-- Last day to which payment may be put off. [LO:1995:10 art. 50] «podrá autorizar el pago de la multa dentro de un plazo que no exceda de dos años desde la firmeza de la
    sentencia, bien de una vez o en los plazos que se determinen»
    For a legal person: [LO:1995:10 art. 53] «durante un período de hasta cinco años, cuando su cuantía ponga probadamente en peligro la supervivencia de aquélla o el
    mantenimiento de los puestos de trabajo existentes en la misma, o cuando lo aconseje el interés general» -/
def latestInstalment (final : Date) (legalPerson : Bool) : Date := (Span.years (if legalPerson then 5 else 2)).lastDay final

/-- [LO:1995:10 art. 50] «el impago de dos de ellos determinará el vencimiento de los restantes» -/
def allInstalmentsDue (missed : Nat) : Prop := 2 ≤ missed
instance (n : Nat) : Decidable (allInstalmentsDue n) := inferInstanceAs (Decidable (_ ≤ _))

/-- The day-fine of a legal person where its proportional fine cannot be computed; `prison` is the longest prison threatened to the natural person.
    [LO:1995:10 art. 52] «Multa de dos a cinco años, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años. b) Multa de uno a tres años,
    si el delito cometido por la persona física tiene prevista una pena de prisión de más de dos años no incluida en el inciso anterior. c) Multa de seis meses a dos años, en
    el resto de los casos.» «No obstante lo dispuesto en los artículos anteriores y cuando el Código así lo determine, la multa se establecerá en proporción al daño causado» -/
def fallbackCorporateFine (prison : Nat) : Range :=
  if years 5 < prison then .ofYears 2 5 else if years 2 < prison then .ofYears 1 3 else .ofMonths 6 24

/-! ## Accessory penalties and prohibitions -/

/-- [LO:1995:10 art. 55] «La pena de prisión igual o superior a diez años llevará consigo la inhabilitación absoluta durante el tiempo de la condena, salvo que ésta ya
    estuviere prevista como pena principal» -/
def carriesAbsoluteDisqualification (prison : Nat) (alreadyPrincipal : Bool) : Prop := years 10 ≤ prison ∧ alreadyPrincipal = false
instance (p : Nat) (b : Bool) : Decidable (carriesAbsoluteDisqualification p b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The time for which residence, approach or contact may be forbidden with the sentence.
    [LO:1995:10 art. 57] «por un tiempo que no excederá de diez años si el delito fuera grave, o de cinco si fuera menos grave. No obstante lo anterior, si la persona condenada lo
    fuera a pena de prisión y el Juez o Tribunal acordara la imposición de una o varias de dichas prohibiciones, lo hará por un tiempo superior entre uno y diez años al de la
    duración de la pena de prisión impuesta en la sentencia, si el delito fuera grave, y entre uno y cinco años, si fuera menos grave.» «por un periodo de tiempo que no excederá de seis
    meses» -/
def prohibitionRange (c : Class) (prison : Nat) : Range :=
  match c with
  | .light => ⟨0, months 6⟩
  | .lessGrave => if prison = 0 then ⟨0, years 5⟩ else ⟨prison + years 1, prison + years 5⟩
  | .grave => if prison = 0 then ⟨0, years 10⟩ else ⟨prison + years 1, prison + years 10⟩

/-- The prohibition of approach is not left to the court when the victim belongs to the family or household or is a vulnerable person in custody.
    [LO:1995:10 art. 57] «se acordará, en todo caso, la aplicación de la pena prevista en el apartado 2 del artículo 48 por un tiempo que no excederá de diez años si el delito fuera
    grave, o de cinco si fuera menos grave, sin perjuicio de lo dispuesto en el párrafo segundo del apartado anterior» -/
def approachBanMandatory (listedOffence familyOrHouseholdVictim : Bool) (c : Class) : Bool :=
  listedOffence && familyOrHouseholdVictim && c != .light

/-- A prohibition that goes with prison always outlasts it by a year at least, so the victim is protected after release. -/
theorem prohibition_outlasts_prison (c : Class) (p d : Nat) (hc : c ≠ .light) (hp : 0 < p) (h : (prohibitionRange c p).contains d) :
    p + years 1 ≤ d := by
  cases c <;> simp_all [prohibitionRange, Range.contains] <;> (split at h <;> simp_all <;> omega)

/-- [LO:1995:10 art. 47] «Cuando la pena impuesta lo fuere por un tiempo superior a dos años comportará la pérdida de vigencia del permiso o licencia» -/
def licenceLost (days : Nat) : Prop := years 2 < days
instance (d : Nat) : Decidable (licenceLost d) := inferInstanceAs (Decidable (_ < _))

/-- [LO:1995:10 art. 49] «que no podrán imponerse sin el consentimiento de la persona condenada» «Su duración diaria no podrá exceder de ocho horas» -/
def communityWorkLawful (consent : Bool) (hoursPerDay : Nat) : Prop := consent = true ∧ hoursPerDay ≤ 8
instance (c : Bool) (h : Nat) : Decidable (communityWorkLawful c h) := inferInstanceAs (Decidable (_ ∧ _))

/-- Days left to serve after detention and prison on remand.
    [LO:1995:10 art. 58] «El tiempo de privación de libertad sufrido provisionalmente será abonado en su totalidad» «En ningún caso un mismo periodo de privación de libertad podrá ser
    abonado en más de una causa.»  -/
def leftToServe (sentence remand creditedElsewhere : Nat) : Nat := sentence - (remand - creditedElsewhere)

/-- Dividing the same remand between two causes gains nothing over using it in one. -/
theorem remand_counts_once (s₁ s₂ remand used : Nat) (h : used ≤ remand) (h₁ : used ≤ s₁) (h₂ : remand - used ≤ s₂) :
    leftToServe s₁ used 0 + leftToServe s₂ remand used + remand = s₁ + s₂ := by
  simp only [leftToServe]; omega

/-- Days that must be served before the third grade is open, for one term of prison.
    [LO:1995:10 art. 36] «Hasta el cumplimiento de veinte años de prisión efectiva, en el caso de que el penado lo hubiera sido por un delito del Capítulo VII del Título XXII del Libro II de
    este Código. b) Hasta el cumplimiento de quince años de prisión efectiva, en el resto de los casos.» «cuando la duración de la pena de prisión impuesta sea superior a cinco años y
    se trate de los delitos enumerados a continuación, la clasificación del condenado en el tercer grado de tratamiento penitenciario no podrá efectuarse hasta el cumplimiento de la mitad de la
    misma» «la aplicación del régimen general de cumplimiento, salvo en los supuestos contenidos en el apartado anterior»
    Not modelled: the earlier third grade for the incurably ill and those over seventy, and the longer times of art. 78 bis for several offences. -/
def thirdGradeFrom (permanent terrorism listedOffence : Bool) (prison : Nat) : Nat :=
  if permanent then (if terrorism then years 20 else years 15)
  else if listedOffence && years 5 < prison then (prison + 1) / 2 else 0

end SpanishLaw.Criminal.Punishment
