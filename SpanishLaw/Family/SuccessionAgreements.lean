import SpanishLaw.Family.ForcedHeirship

/-!
# Agreements about a succession

Contracts on an inheritance not yet open, waivers of the forced portion, promises to improve, gifts of future goods in marriage
settlements, and the powers that a testator may give to the surviving spouse.
The rules are those of the Civil Code. A regional civil law on successions displaces them, and several regions know agreements that the Code
forbids: `Pact.valid` then answers `none`, and the other definitions hold only where the Code governs (`Core.CivilLaw.common`).

COVERS CC 816, 826-827, 831, 1271
LEFT OUT CC 831: administration of the goods by the spouse, transfer of possession by the acceptance, and the powers towards descendants who are not common
-/

namespace SpanishLaw.Family.SuccessionAgreements

open SpanishLaw.Core
open SpanishLaw.Family.ForcedHeirship (nonneg)

/-! ## Contracts on a future inheritance -/

/-- Where an agreement stands. -/
inductive Setting where
  | anyContract
  /-- Marriage settlements in a public deed (*capitulaciones matrimoniales*). -/
  | marriageSettlement (publicDeed beforeMarriage : Bool)
  deriving DecidableEq, Repr

/-- What an agreement does with an inheritance. -/
inductive Pact where
  /-- Partition among the living of one's own estate. -/
  | partitionOfOwnEstate
  | promiseToMakeHeir
  | saleOfExpectedInheritance
  /-- Between the person who owes the forced portion and the forced heir. -/
  | waiverOrSettlementOfPortion
  /-- Renunciation of the right to have the gifts reduced. -/
  | waiverOfReduction
  | promiseToImproveOrNot
  /-- Between future spouses, for the case of death. -/
  | giftOfFutureGoodsBetweenFutureSpouses
  deriving DecidableEq, Repr

/-- Whether the general rule on contracts lets the pact stand while the person lives.
    [CC art. 1271] «Sobre la herencia futura no se podrá, sin embargo, celebrar otros contratos que aquéllos cuyo objeto sea practicar entre vivos la
    división de un caudal y otras disposiciones particionales, conforme a lo dispuesto en el artículo 1056.» -/
def allowedByGeneralRule : Pact → Bool
  | .partitionOfOwnEstate => true
  | _ => false

/-- Whether a special rule lets the pact stand.
    [CC art. 826] «La promesa de mejorar o no mejorar, hecha por escritura pública en capitulaciones matrimoniales, será válida.»
    [CC art. 1341] «Igualmente podrán donarse antes del matrimonio en capitulaciones bienes futuros, sólo para el caso de muerte, y en la medida marcada
    por las disposiciones referentes a la sucesión testada.»
    [CC art. 1327] «Para su validez, las capitulaciones habrán de constar en escritura pública.» -/
def allowedBySpecialRule : Pact → Setting → Bool
  | .promiseToImproveOrNot, .marriageSettlement deed _ => deed
  | .giftOfFutureGoodsBetweenFutureSpouses, .marriageSettlement deed before => deed && before
  | _, _ => false

/-- Whether the pact is valid. `opened`: the person whose inheritance it is had died; then the inheritance is not future any more and
    the ban of art. 1271 is gone. Only that ban is judged here: not form, capacity, or the forced portions that a partition must respect.
    Where a regional civil law governs the succession the answer is `none`: several of them know agreements as to succession.
    [CC art. 816] «Toda renuncia o transacción sobre la legítima futura entre el que la debe y sus herederos forzosos es nula»
    [CC art. 655] «no podrán renunciar su derecho durante la vida del donante, ni por declaración expresa, ni prestando su consentimiento a la
    donación» -/
def Pact.valid (law : CivilLaw) (p : Pact) (s : Setting) (opened : Bool) : Option Bool :=
  law.answer (opened || allowedByGeneralRule p || allowedBySpecialRule p s)

/-- FINDING: art. 1271 allows on a future inheritance only acts of partition, in words that leave no room for others, and the Code itself allows two more:
    the promise to improve or not to improve, and the gift of future goods between future spouses. Neither is named as an exception. -/
theorem more_exceptions_than_the_article_admits (p : Pact) :
    (allowedByGeneralRule p = false ∧ ∃ s, allowedBySpecialRule p s = true) ↔
      p = .promiseToImproveOrNot ∨ p = .giftOfFutureGoodsBetweenFutureSpouses := by
  constructor
  · rintro ⟨h, s, hs⟩
    cases p <;> simp_all [allowedByGeneralRule, allowedBySpecialRule]
  · rintro (rfl | rfl)
    · exact ⟨rfl, .marriageSettlement true true, rfl⟩
    · exact ⟨rfl, .marriageSettlement true true, rfl⟩

/-- No form saves a waiver of the forced portion while the person who owes it lives; after the death it is free. -/
theorem waiver_needs_the_death (s : Setting) (o : Bool) :
    Pact.waiverOrSettlementOfPortion.valid .common s o = some o ∧ Pact.waiverOfReduction.valid .common s o = some o := by
  cases o <;> cases s <;> exact ⟨rfl, rfl⟩

/-- The promise to improve in a private contract is void, though notarised. -/
theorem promise_outside_settlement : Pact.promiseToImproveOrNot.valid .common .anyContract false = some false := rfl

/-- What the forced heir can still claim after a void waiver that was paid for.
    [CC art. 816] «y éstos podrán reclamarla cuando muera aquél; pero deberán traer a colación lo que hubiesen recibido por la renuncia o
    transacción» -/
def claimAfterWaiver (portion received : Rat) : Rat := nonneg (portion - received)

/-- The price of the waiver is an advance: price and claim make the portion, unless the price was higher. -/
theorem waiver_price_is_an_advance (p r : Rat) (h : r ≤ p) : r + claimAfterWaiver p r = p := by
  unfold claimAfterWaiver nonneg; split <;> grind

/-- Nobody can accept or repudiate the inheritance of a living person.
    [CC art. 991] «Nadie podrá aceptar ni repudiar sin estar cierto de la muerte de la persona a quien haya de heredar y de su derecho a la
    herencia.» -/
def mayAcceptOrRepudiate (certainOfDeath certainOfRight : Bool) : Bool := certainOfDeath && certainOfRight

/-! ## Promise and gift of the improvement -/

/-- Whether a disposition in the will against the promise has effect.
    [CC art. 826] «La disposición del testador contraria a la promesa no producirá efecto.» -/
def dispositionAgainstPromiseStands (promiseValid : Bool) : Bool := !promiseValid

/-- How an improvement was granted. -/
inductive ImprovementAct where
  | will
  | gift
  | marriageSettlement
  /-- An onerous contract with a third person. -/
  | onerousContractWithThird
  deriving DecidableEq, Repr

/-- [CC art. 827] «La mejora, aunque se haya verificado con entrega de bienes, será revocable, a menos que se haya hecho por capitulaciones
    matrimoniales o por contrato oneroso celebrado con un tercero.» -/
def ImprovementAct.revocable : ImprovementAct → Bool
  | .will | .gift => true
  | .marriageSettlement | .onerousContractWithThird => false

/-- The handing over of the goods does not make the improvement final; the kind of act does. -/
theorem final_iff (a : ImprovementAct) : a.revocable = false ↔ a = .marriageSettlement ∨ a = .onerousContractWithThird := by
  cases a <;> decide

/-- Until when a settlement made for a future marriage waits for it.
    [CC art. 1334] «Todo lo que se estipule en capitulaciones bajo el supuesto de futuro matrimonio quedará sin efecto en el caso de no contraerse en el
    plazo de un año.» -/
def marriageUntil (settlement : Date) : Date := civilExpiry settlement (.years 1)

/-! ## Powers of the surviving spouse -/

/-- When the last common child became independent. -/
inductive LastEmancipation where
  | beforeOpening
  | on (d : Date)
  | notYet
  deriving DecidableEq, Repr

/-- Powers given in the will to the surviving spouse, or to the other parent of common descendants.
    [CC art. 831] «No obstante lo dispuesto en el artículo anterior, podrán conferirse facultades al cónyuge en testamento para que, fallecido el testador,
    pueda realizar a favor de los hijos o descendientes comunes mejoras incluso con cargo al tercio de libre disposición y, en general, adjudicaciones o
    atribuciones de bienes concretos por cualquier título o concepto sucesorio o particiones» «Las disposiciones de los párrafos anteriores también
    serán de aplicación cuando las personas con descendencia común no estén casadas entre sí.» -/
structure SpousePowers where
  conferredInWill : Bool
  /-- The testator let the spouse act in the spouse's own will. -/
  mayActInOwnWill : Bool
  term : Option Date
  opening : Date
  lastEmancipation : LastEmancipation
  /-- Day of a new marriage, of a like relation in fact, or of the birth of a child who is not common. -/
  newFamilySince : Option Date
  /-- The testator let the powers survive a new family. -/
  survivesNewFamily : Bool
  deriving DecidableEq, Repr

/-- Last day to use the powers; `none` while no day is fixed.
    [CC art. 831] «Si no se le hubiere conferido la facultad de hacerlo en su propio testamento o no se le hubiere señalado plazo, tendrá el de dos
    años contados desde la apertura de la sucesión o, en su caso, desde la emancipación del último de los hijos comunes.»
    Reading adopted: a term set by the testator governs; without it the power to act in one's own will lasts for life. `untilByLetter` is the
    other reading, and the words of the article speak for it. -/
def SpousePowers.until (p : SpousePowers) : Option Date :=
  match p.term with
  | some d => some d
  | none =>
      if p.mayActInOwnWill then none
      else match p.lastEmancipation with
        | .beforeOpening => some (civilExpiry p.opening (.years 2))
        | .on d => some (civilExpiry d (.years 2))
        | .notYet => none

private def SpousePowers.twoYears (p : SpousePowers) : Option Date :=
  match p.lastEmancipation with
  | .beforeOpening => some (civilExpiry p.opening (.years 2))
  | .on d => some (civilExpiry d (.years 2))
  | .notYet => none

/-- The two years apply if one of the two is missing, the power to act in one's own will or the term. -/
def SpousePowers.untilByLetter (p : SpousePowers) : Option Date := if p.mayActInOwnWill && p.term.isSome then p.term else p.twoYears

/-- FINDING: art. 831 joins its two conditions by *o*, so that the two years apply if either is missing. By the letter a term of five years set by the testator
    does not help a spouse who was not also allowed to act in his or her own will: two years
    remain, and the testator's term is without effect. `until` rests on reading *y* for *o*. -/
theorem term_ignored_by_the_letter :
    let p : SpousePowers := ⟨true, false, some ⟨2031, 3, 1⟩, ⟨2026, 3, 1⟩, .beforeOpening, none, false⟩
    p.untilByLetter = some ⟨2028, 3, 1⟩ ∧ p.until = some ⟨2031, 3, 1⟩ := by decide

/-- Whether an act of the spouse on day `d` is within the powers.
    [CC art. 831] «Las facultades conferidas al cónyuge cesarán desde que hubiere pasado a ulterior matrimonio o a relación de hecho análoga o tenido
    algún hijo no común, salvo que el testador hubiera dispuesto otra cosa.» -/
def SpousePowers.mayAct (p : SpousePowers) (d : Date) : Bool :=
  p.conferredInWill && decide (p.opening ≤ d) &&
  (match p.until with
    | none => true
    | some last => decide (d ≤ last)) &&
  (p.survivesNewFamily || match p.newFamilySince with
    | none => true
    | some n => decide (d < n))

/-- A new family ends the powers whatever term the testator gave. -/
theorem new_family_ends_the_powers (p : SpousePowers) (n d : Date) (h1 : p.newFamilySince = some n) (h2 : p.survivesNewFamily = false)
    (h3 : n ≤ d) : p.mayAct d = false := by
  have : ¬ d < n := fun h => by
    have h4 : d.toEpochDays < n.toEpochDays := h
    have h5 : n.toEpochDays ≤ d.toEpochDays := h3
    omega
  simp [SpousePowers.mayAct, h1, h2, this]

/-- Death on 1 March 2026, the youngest child of age on 10 June 2030: the powers last until 10 June 2032. -/
theorem powers_example :
    (SpousePowers.mk true false none ⟨2026, 3, 1⟩ (.on ⟨2030, 6, 10⟩) none false).until = some ⟨2032, 6, 10⟩ := by decide

/-- Whether a common descendant can have the acts of the spouse rescinded, and for how much. `ordered`: what the deceased had ordered in the
    descendant's favour. Goods of the spouse count.
    [CC art. 831] «deberá respetar las legítimas estrictas de los descendientes comunes y las mejoras y demás disposiciones del causante en favor de
    ésos» «el perjudicado podrá pedir que se rescindan los actos del cónyuge en cuanto sea necesario para dar satisfacción al interés lesionado» «Se
    entenderán respetadas las disposiciones del causante a favor de los hijos o descendientes comunes y las legítimas cuando unas u otras resulten
    suficientemente satisfechas aunque en todo o en parte lo hayan sido con bienes pertenecientes sólo al cónyuge que ejercite las facultades.» -/
def rescindedFor (strictPortion ordered fromEstate fromSpouse : Rat) : Rat :=
  nonneg ((if strictPortion ≤ ordered then ordered else strictPortion) - (fromEstate + fromSpouse))

/-- The spouse can make good from his or her own goods whatever was taken from the estate. -/
theorem own_goods_repair (s o e : Rat) : rescindedFor s o e ((if s ≤ o then o else s) - e) = 0 := by
  unfold rescindedFor nonneg; grind

end SpanishLaw.Family.SuccessionAgreements
