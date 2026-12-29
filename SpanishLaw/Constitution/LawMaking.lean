import SpanishLaw.Core.Days
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Constitution.Majorities

/-!
# Making and unmaking of laws

Entry into force, retroactivity, decree-laws and their confirmation by the Congress, popular initiative, delegated legislation,
judgments of unconstitutionality, states of emergency.

COVERS CE 82, 86-87, 91, 116, 164
COVERS CC 2
COVERS LO:1979:2 38-40
LEFT OUT CE 82: laws of bases and the scope of a delegation; only its form and its end are modelled
LEFT OUT CE 87: initiative of the Government, the chambers and the regions; only the popular one has a number
LEFT OUT CE 116: the state of siege, whose length the Congress sets, and the continuity of the powers
LEFT OUT CE 164: the part of a law that the judgment does not touch stays in force unless the judgment says otherwise
LEFT OUT LO:1979:2 38: effect of a judgment that rejects the challenge; when the court of the case and its parties are bound
LEFT OUT LO:1979:2 39: extension of the nullity to connected provisions
-/

namespace SpanishLaw.Constitution.LawMaking

open SpanishLaw.Core

/-! ## Entry into force -/

/-- [CC art. 2] «Las leyes entrarán en vigor a los veinte días de su completa publicación en el “Boletín Oficial del Estado”, si en ellas no se
    dispone otra cosa.»
    [L:2015:39 art. 131] «Las normas con rango de ley, los reglamentos y disposiciones administrativas habrán de publicarse en el diario oficial
    correspondiente para que entren en vigor y produzcan efectos jurídicos.» `own` is the day that the law itself sets.
    Reading adopted: the day of publication is not counted, as in art. 5 of the Code. -/
def entryIntoForce (published : Date) (own : Option Date) : Date := own.getD (published.addDays 20)

/-- A holiday does not move the day: published on 5 December 2026, a law is in force on Christmas Day. -/
theorem entry_ignores_holidays :
    entryIntoForce ⟨2026, 12, 5⟩ none = ⟨2026, 12, 25⟩ ∧ (⟨2026, 12, 25⟩ : Date).isNationalHoliday = true := by decide

/-- Whether a new norm governs a fact. `unfavourable`: it imposes a sanction or restricts individual rights.
    [CC art. 2] «Las leyes no tendrán efecto retroactivo, si no dispusieren lo contrario.»
    [CE art. 9] «la irretroactividad de las disposiciones sancionadoras no favorables o restrictivas de derechos individuales» -/
def mayApply (unfavourable expresslyRetroactive : Bool) (inForceFrom fact : Date) : Bool :=
  decide (inForceFrom ≤ fact) || (expresslyRetroactive && !unfavourable)

/-- No wording of a law makes a new sanction reach back. -/
theorem no_retroactive_sanction (r : Bool) (f d : Date) (h : ¬ f ≤ d) : mayApply true r f d = false := by
  simp [mayApply, h]

/-- Repeal does not revive. [CC art. 2] «Por la simple derogación de una ley no recobran vigencia las que ésta hubiere derogado.» `repeals` is the
    chain of laws, the newest first, with whether each one is still in force; `restores`: the last law says that the older one is back. -/
def olderLawInForce (repealedByMiddle middleRepealed restores : Bool) : Bool := !repealedByMiddle || (middleRepealed && restores)

theorem simple_repeal_revives_nothing (m : Bool) : olderLawInForce true m false = false := by cases m <;> rfl

/-! ## Decree-laws -/

/-- What the Congress did with a decree-law. -/
inductive Vote where
  | confirmed (on : Date)
  | rejected (on : Date)
  | none
  deriving DecidableEq, Repr

/-- Matters that a decree-law cannot touch. [CE art. 86] «no podrán afectar al ordenamiento de las instituciones básicas del Estado, a los derechos,
    deberes y libertades de los ciudadanos regulados en el Título I, al régimen de las Comunidades Autónomas ni al Derecho electoral
    general» -/
inductive Matter where
  | basicInstitutions | rightsOfTitleI | regions | generalElections | other
  deriving DecidableEq, Repr

/-- Whether the Government could issue it. [CE art. 86] «En caso de extraordinaria y urgente necesidad, el Gobierno podrá dictar disposiciones
    legislativas provisionales que tomarán la forma de Decretos-leyes» -/
def mayIssue (urgent : Finding) (m : Matter) : Option Bool := if m = .other then urgent.decide true false else some false

/-- Last day for the vote. [CE art. 86] «en el plazo de los treinta días siguientes a su promulgación. El Congreso habrá de pronunciarse
    expresamente dentro de dicho plazo sobre su convalidación o derogación»
    Not modelled: how the days are counted while the Congress is not in session; art. 86 does not say. -/
def lastDayOfVote (promulgated : Date) : Date := promulgated.addDays 30

/-- Whether the decree-law still has force on day `today` for facts of that day. A vote later than the thirty days is no answer that the
    article provides, so `none`: it does not say what a late confirmation is worth, nor from which day silence ends the decree.
    A rejection ends it from then on; that it had no effect before the article does not say. -/
def inForce (promulgated : Date) (v : Vote) (today : Date) : Option Bool :=
  if today < promulgated then some false
  else match v with
    | .confirmed d => if d ≤ lastDayOfVote promulgated then some true else if today ≤ lastDayOfVote promulgated then some true else none
    | .rejected d => some (decide (today < d) || decide (today = d))
    | .none => if today ≤ lastDayOfVote promulgated then some true else none

/-- FINDING: art. 86 asks the Congress to speak expressly within thirty days and says nothing for the case that it stays silent. After the
    thirtieth day the text decides neither that the decree-law stands nor that it has lapsed. -/
theorem silence_is_not_settled (p t : Date) (h : ¬ t < p) (k : ¬ t ≤ lastDayOfVote p) : inForce p .none t = none := by
  simp [inForce, h, k]

/-- Confirmed in time, it is in force on every day from its promulgation. -/
theorem confirmation_leaves_no_gap (p d t : Date) (h : d ≤ lastDayOfVote p) (k : ¬ t < p) : inForce p (.confirmed d) t = some true := by
  simp [inForce, h, k]

/-! ## Delegated legislation and popular initiative -/

/-- A delegation to the Government to write a law. -/
structure Delegation where
  express : Bool
  specificMatter : Bool
  until_ : Option Date
  organicMatter : Bool
  /-- The Government has already published a text under it. -/
  used : Bool
  deriving DecidableEq, Repr

/-- Whether a legislative decree published on `day` rests on the delegation.
    [CE art. 82] «sobre materias determinadas no incluidas en el artículo anterior» «habrá de otorgarse al Gobierno de forma expresa para materia
    concreta y con fijación del plazo para su ejercicio. La delegación se agota por el uso que de ella haga el Gobierno mediante la
    publicación de la norma correspondiente. No podrá entenderse concedida de modo implícito o por tiempo indeterminado.» -/
def Delegation.covers (d : Delegation) (day : Date) : Bool :=
  d.express && d.specificMatter && !d.organicMatter && !d.used && match d.until_ with
    | none => false
    | some u => decide (day ≤ u)

/-- A delegation can be used once. -/
theorem used_once (d : Delegation) (day : Date) (h : d.used = true) : d.covers day = false := by simp [Delegation.covers, h]

inductive Subject where
  | organicLaw | tax | international | pardon | other
  deriving DecidableEq, Repr

/-- [CE art. 87] «En todo caso se exigirán no menos de 500.000 firmas acreditadas. No procederá dicha iniciativa en materias propias de ley orgánica,
    tributarias o de carácter internacional, ni en lo relativo a la prerrogativa de gracia.» -/
def popularInitiative (s : Subject) (signatures : Nat) : Prop := s = .other ∧ 500000 ≤ signatures

/-- FINDING: citizens cannot propose a law on fundamental rights. Those laws are organic by art. 81, and art. 87 keeps matters of organic law from
    the popular initiative, whatever the number of signatures. [CE art. 81] «Son leyes orgánicas las relativas al desarrollo de los derechos
    fundamentales y de las libertades públicas» -/
theorem no_initiative_on_rights (n : Nat) : ¬ popularInitiative .organicLaw n := fun h => by cases h.1

/-- Last day for the royal assent. [CE art. 91] «El Rey sancionará en el plazo de quince días las leyes aprobadas por las Cortes Generales» -/
def assentBy (approved : Date) : Date := approved.addDays 15

/-! ## Judgments of unconstitutionality -/

/-- How a law ceases. -/
inductive End where
  | repealed (from_ : Date)
  | annulled (published : Date)
  deriving DecidableEq, Repr

/-- The state of the case in which the norm matters. -/
inductive Case where
  | open
  /-- Closed by a final judgment. -/
  | final
  /-- Closed by a final judgment that punished somebody, and without the norm the sanction would be less or none. -/
  | finalSanction
  deriving DecidableEq, Repr

/-- First day of the effect of the judgment. The Constitution and the organic law name different days.
    [CE art. 164] «Tienen el valor de cosa juzgada a partir del día siguiente de su publicación»
    [LO:1979:2 art. 38] «producirán efectos generales desde la fecha de su publicación en el “Boletín Oficial del Estado”» -/
def annulmentEffect (byConstitution : Bool) (published : Date) : Date := if byConstitution then published.addDays 1 else published

/-- FINDING: on the day of publication itself the two texts give different answers. By art. 164 of the Constitution the judgment is *res judicata*
    only from the next day; by art. 38 of the organic law it has its general effects on that day. -/
theorem two_days_of_effect : annulmentEffect true ⟨2026, 3, 10⟩ ≠ annulmentEffect false ⟨2026, 3, 10⟩ := by decide

/-- Whether a court still decides a fact by the norm, on a day `judged` after the day of publication.
    [LO:1979:2 art. 39] «Cuando la sentencia declare la inconstitucionalidad, declarará igualmente la nulidad de los preceptos impugnados»
    [LO:1979:2 art. 40] «no permitirán revisar procesos fenecidos mediante sentencia con fuerza de cosa juzgada en los que se haya hecho aplicación
    de las Leyes, disposiciones o actos inconstitucionales, salvo en el caso de los procesos penales o contencioso-administrativos
    referentes a un procedimiento sancionador en que, como consecuencia de la nulidad de la norma aplicada, resulte una reducción de la pena
    o de la sanción o una exclusión, exención o limitación de la responsabilidad»
    Reading adopted: nullity means that the norm governs no open case, whenever the fact happened. Not modelled: a judgment that limits
    its own effect in time. -/
def governs (inForceFrom : Date) (e : Option End) (fact judged : Date) (c : Case) : Bool :=
  decide (inForceFrom ≤ fact) &&
    match e with
    | none => true
    | some (.repealed f) => decide (fact < f)
    | some (.annulled p) => decide (judged < p) || c == .final

/-- The difference between repeal and annulment: an open case on an old fact is still decided by the repealed norm and no longer by the
    annulled one. -/
theorem repeal_differs_from_annulment (start stop fact judged : Date) (a : start ≤ fact) (b : fact < stop) (c : ¬ judged < stop) :
    governs start (some (.repealed stop)) fact judged .open = true ∧
    governs start (some (.annulled stop)) fact judged .open = false := by
  simp [governs, a, b, c]

/-- A final judgment stays, except for who was punished. -/
theorem only_sanctions_are_reopened (start p fact judged : Date) (a : start ≤ fact) (c : ¬ judged < p) :
    governs start (some (.annulled p)) fact judged .final = true ∧
    governs start (some (.annulled p)) fact judged .finalSanction = false := by
  simp [governs, a, c]

/-! ## States of emergency -/

inductive Emergency where
  | alarm | exception
  deriving DecidableEq, Repr

/-- Longest first period in days. [CE art. 116] «El estado de alarma será declarado por el Gobierno mediante decreto acordado en Consejo de Ministros
    por un plazo máximo de quince días» «su duración, que no podrá exceder de treinta días, prorrogables por otro plazo igual, con los
    mismos requisitos» -/
def Emergency.firstPeriod : Emergency → Nat
  | .alarm => 15
  | .exception => 30

/-- Whether the Government needs the Congress before it declares the state.
    [CE art. 116] «dando cuenta al Congreso de los Diputados, reunido inmediatamente al efecto y sin cuya autorización no podrá ser prorrogado dicho
    plazo» «previa autorización del Congreso de los Diputados» -/
def Emergency.needsPriorConsent : Emergency → Bool
  | .alarm => false
  | .exception => true

/-- Longest total length in days with every extension that the article allows; `none`: the article sets no limit. -/
def Emergency.longest : Emergency → Option Nat
  | .alarm => none
  | .exception => some 60

/-- FINDING: the state that interferes less with rights can last longer. The state of exception ends after sixty days at most; for the
    extension of a state of alarm art. 116 asks for the consent of the Congress and names no longest time. -/
theorem alarm_has_no_end : Emergency.longest .alarm = none ∧ Emergency.longest .exception = some 60 := ⟨rfl, rfl⟩

end SpanishLaw.Constitution.LawMaking
