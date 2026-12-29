/-!
# Sources of law: rank, conflict between norms, common and regional civil law

[CC art. 1], [CE art. 149], [L:1997:50 art. 24], [L:2015:39 art. 128]
-/

namespace SpanishLaw.Core

/-- Rank of a source; the lower number prevails.
    [CC art. 1] «Las fuentes del ordenamiento jurídico español son la ley, la costumbre y los principios generales del derecho.»
    «Carecerán de validez las disposiciones que contradigan otra de rango superior.»
    [CE art. 9] «La Constitución garantiza el principio de legalidad, la jerarquía normativa»
    [L:1997:50 art. 24] «Los reglamentos se ordenarán según la siguiente jerarquía: 1.º Disposiciones aprobadas por Real Decreto del
    Presidente del Gobierno o acordado en el Consejo de Ministros. 2.º Disposiciones aprobadas por Orden Ministerial.»
    The law of the European Union is not placed here: which act yields to it is not a matter of rank in these articles. -/
inductive Rank where
  | constitutional  -- Constitución
  | statute         -- ley orgánica, ley, real decreto legislativo, real decreto-ley; also laws of the regions
  | royalDecree     -- real decreto of the Council of Ministers or its President
  | ministerial     -- orden ministerial
  | custom          -- costumbre
  | principles      -- principios generales del derecho
  deriving DecidableEq, Repr

def Rank.level : Rank → Nat
  | .constitutional => 0
  | .statute => 1
  | .royalDecree => 2
  | .ministerial => 3
  | .custom => 4
  | .principles => 5

/-- A norm as a party to a conflict: rank, day of entry into force (days since 1970-01-01), and whether the later one is
    incompatible with the earlier on the same matter, which is a legal assessment. -/
structure Norm where
  rank : Rank
  since : Int
  deriving DecidableEq, Repr

/-- `prevails a b`: `a` displaces `b` where they contradict each other: the higher rank, and at equal rank the later one.
    [CC art. 2] «Las leyes sólo se derogan por otras posteriores.» «se extenderá siempre a todo aquello que en la ley nueva, sobre la
    misma materia sea incompatible con la anterior»
    Not modelled: the special norm that stands beside the general one, and laws of the state and of a region, which divide
    matters by competence and not by rank: see `stateLawPrevails`. -/
def prevails (a b : Norm) : Bool :=
  if a.rank.level < b.rank.level then true
  else if b.rank.level < a.rank.level then false
  else decide (b.since < a.since)

theorem prevails_asymm (a b : Norm) (h : prevails a b = true) : prevails b a = false := by
  unfold prevails at *
  by_cases h1 : a.rank.level < b.rank.level
  · have : ¬ b.rank.level < a.rank.level := by omega
    simp [h1, this]
  · by_cases h2 : b.rank.level < a.rank.level
    · simp [h1, h2] at h
    · simp_all; omega

/-- A later norm of lower rank never prevails. -/
theorem higher_rank_prevails (a b : Norm) (h : a.rank.level < b.rank.level) : prevails b a = false :=
  prevails_asymm a b (by simp [prevails, h])

/-- Whether the law of the state prevails over that of a region in a conflict.
    [CE art. 149] «prevalecerán, en caso de conflicto, sobre las de las Comunidades Autónomas en todo lo que no esté atribuido a la
    exclusiva competencia de éstas» -/
def stateLawPrevails (exclusiveRegionalMatter : Bool) : Bool := !exclusiveRegionalMatter

/-- Which civil law governs a person or a thing. In some regions a civil law of their own (*derecho civil foral o especial*) displaces
    parts of the Civil Code: succession, matrimonial property, in Catalonia also contracts and property. The modules formalize the
    Civil Code and the laws of the state; where a regional law governs, a rule of the Code must not answer.
    [CC art. 13] «En lo demás, y con pleno respeto a los derechos especiales o forales de las provincias o territorios en que están
    vigentes, regirá el Código Civil como derecho supletorio, en defecto del que lo sea en cada una de aquéllas según sus normas
    especiales.» -/
inductive CivilLaw where
  | common
  | regional
  deriving DecidableEq, Repr

/-- The answer of a rule of the Civil Code, `none` where regional civil law may answer otherwise. -/
def CivilLaw.answer {α : Type} (l : CivilLaw) (a : α) : Option α :=
  match l with
  | .common => some a
  | .regional => none

/-- Entry into force of a law published on day `published` (counted in days), when the law names no day itself.
    [CC art. 2] «Las leyes entrarán en vigor a los veinte días de su completa publicación en el “Boletín Oficial del Estado”, si en
    ellas no se dispone otra cosa.» -/
def entryIntoForceDay (published : Int) (ownRule : Option Int) : Int := ownRule.getD (published + 20)

end SpanishLaw.Core
