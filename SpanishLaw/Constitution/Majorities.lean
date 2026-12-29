import SpanishLaw.Core.Days

/-!
# Majorities, investiture, censure, referendums and constitutional reform

The voting rules of the Constitution as decidable conditions on counted votes, with the relations between them.

COVERS CE 74, 79-81, 90, 92, 99, 102, 112-113, 155, 159, 162, 167-169
LEFT OUT CE 74: only the majority of the last step is modelled, not the joint committee before it
LEFT OUT CE 80: publicity of sessions; it needs only `Vote.absolute` or the rules of the chamber
LEFT OUT CE 159: term, renewal and incompatibilities of the judges of the Constitutional Court
-/

namespace SpanishLaw.Constitution.Majorities

open SpanishLaw.Core

/-- A vote in an assembly. `against` counts the votes cast against; who is present and casts no vote in favour or against abstains. -/
structure Vote where
  members : Nat
  present : Nat
  inFavour : Nat
  against : Nat
  deriving DecidableEq, Repr

/-- The counts are possible. -/
structure Vote.Valid (v : Vote) : Prop where
  present_le : v.present ≤ v.members
  cast_le : v.inFavour + v.against ≤ v.present

/-- [CE art. 79] «Para adoptar acuerdos, las Cámaras deben estar reunidas reglamentariamente y con asistencia de la mayoría de sus
    miembros.» -/
def Vote.quorum (v : Vote) : Prop := v.members < 2 * v.present

/-- The ordinary majority. [CE art. 79] «deberán ser aprobados por la mayoría de los miembros presentes, sin perjuicio de las
    mayorías especiales que establezcan la Constitución o las leyes orgánicas»
    Reading adopted: more than half of those present, so an abstention weighs against. The article does not say how abstentions
    count; `ofVotesCast` is the other reading. -/
def Vote.ofPresent (v : Vote) : Prop := v.quorum ∧ v.present < 2 * v.inFavour

/-- More votes in favour than against. -/
def Vote.ofVotesCast (v : Vote) : Prop := v.quorum ∧ v.against < v.inFavour

/-- *Mayoría absoluta*: more than half of all members. -/
def Vote.absolute (v : Vote) : Prop := v.members < 2 * v.inFavour

/-- *Mayoría de tres quintos.* -/
def Vote.threeFifths (v : Vote) : Prop := 3 * v.members ≤ 5 * v.inFavour

/-- *Mayoría de dos tercios.* -/
def Vote.twoThirds (v : Vote) : Prop := 2 * v.members ≤ 3 * v.inFavour

instance (v : Vote) : Decidable v.quorum := inferInstanceAs (Decidable (_ < _))
instance (v : Vote) : Decidable v.ofPresent := inferInstanceAs (Decidable (_ ∧ _))
instance (v : Vote) : Decidable v.ofVotesCast := inferInstanceAs (Decidable (_ ∧ _))
instance (v : Vote) : Decidable v.absolute := inferInstanceAs (Decidable (_ < _))
instance (v : Vote) : Decidable v.threeFifths := inferInstanceAs (Decidable (_ ≤ _))
instance (v : Vote) : Decidable v.twoThirds := inferInstanceAs (Decidable (_ ≤ _))

theorem threeFifths_of_twoThirds (v : Vote) (k : v.twoThirds) : v.threeFifths := by
  unfold Vote.twoThirds at k; unfold Vote.threeFifths; omega

theorem absolute_of_threeFifths (v : Vote) (h : 0 < v.members) (k : v.threeFifths) : v.absolute := by
  unfold Vote.threeFifths at k; unfold Vote.absolute; omega

theorem ofPresent_of_absolute (v : Vote) (hv : v.Valid) (k : v.absolute) : v.ofPresent := by
  have := hv.present_le; have := hv.cast_le
  unfold Vote.absolute at k; unfold Vote.ofPresent Vote.quorum; omega

theorem ofVotesCast_of_ofPresent (v : Vote) (hv : v.Valid) (k : v.ofPresent) : v.ofVotesCast := by
  have := hv.cast_le
  unfold Vote.ofPresent Vote.quorum at k; unfold Vote.ofVotesCast Vote.quorum; omega

/-- FINDING: art. 79 asks for the majority of the members present and does not say what an abstention counts. The two readings give
    different answers: with 170 votes to 160 and 20 abstentions a motion has more votes in favour than against, and not the majority of
    those present. -/
theorem readings_differ :
    let v : Vote := ⟨350, 350, 170, 160⟩
    v.ofVotesCast ∧ ¬ v.ofPresent := by decide

/-! ## Organic laws and the veto of the Senate -/

/-- [CE art. 81] «La aprobación, modificación o derogación de las leyes orgánicas exigirá mayoría absoluta del Congreso, en una votación
    final sobre el conjunto del proyecto.» For other laws the majority of art. 79 suffices. -/
def congressPasses (organic : Bool) (v : Vote) : Prop := if organic then v.absolute else v.ofPresent

instance (o : Bool) (v : Vote) : Decidable (congressPasses o v) := by unfold congressPasses; infer_instance

/-- An organic law passes with votes that would pass any other law. -/
theorem organic_is_harder (v : Vote) (hv : v.Valid) (h : congressPasses true v) : congressPasses false v :=
  ofPresent_of_absolute v hv h

/-- [CE art. 90] «El Senado en el plazo de dos meses, a partir del día de la recepción del texto, puede, mediante mensaje motivado, oponer
    su veto o introducir enmiendas al mismo. El veto deberá ser aprobado por mayoría absoluta.» For urgent bills the time is shorter:
    «se reducirá al de veinte días naturales en los proyectos declarados urgentes por el Gobierno o por el Congreso de los Diputados». -/
def senateLastDay (received : Date) (urgent : Bool) : Date :=
  civilExpiry received (if urgent then .days 20 else .months 2)

/-- Whether the Congress overrides a veto with this vote on day `on`.
    [CE art. 90] «sin que el Congreso ratifique por mayoría absoluta, en caso de veto, el texto inicial, o por mayoría simple, una vez
    transcurridos dos meses desde la interposición del mismo»
    Reading adopted: *mayoría simple* is that of the votes cast. -/
def vetoOverridden (vetoed on : Date) (v : Vote) : Prop :=
  v.absolute ∨ ((Span.months 2).lastDay vetoed < on ∧ v.ofVotesCast)

instance (a b : Date) (v : Vote) : Decidable (vetoOverridden a b v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The Senate can delay a bill and never stop it: after two months the Congress overrides with a simple majority. -/
theorem senate_only_delays (vetoed on : Date) (v : Vote) (h : (Span.months 2).lastDay vetoed < on) (k : v.ofVotesCast) :
    vetoOverridden vetoed on v := Or.inr ⟨h, k⟩

/-- FINDING: the veto weighs less against an organic law than its approval did. The Congress must pass such a law by an absolute
    majority, but two months after a veto art. 90 lets the simple majority confirm it, and it speaks of ordinary and organic
    laws alike: [CE art. 90] «Aprobado un proyecto de ley ordinaria u orgánica por el Congreso de los Diputados». Whether art. 81 asks for the
    absolute majority again the text does not say. -/
theorem organic_law_confirmed_by_fewer :
    let v : Vote := ⟨350, 340, 171, 169⟩
    vetoOverridden ⟨2026, 1, 10⟩ ⟨2026, 3, 11⟩ v ∧ ¬ congressPasses true v := by decide

/-! ## The President of the Government -/

/-- A ballot on the candidate for President of the Government: the first, or the second, forty-eight hours later.
    [CE art. 99] «por el voto de la mayoría absoluta de sus miembros» «De no alcanzarse dicha mayoría, se someterá la misma propuesta a nueva
    votación cuarenta y ocho horas después de la anterior, y la confianza se entenderá otorgada si obtuviere la mayoría simple.» -/
def invested (second : Bool) (v : Vote) : Prop := if second then v.ofVotesCast else v.absolute

instance (s : Bool) (v : Vote) : Decidable (invested s v) := by unfold invested; infer_instance

/-- Who fails in the first ballot can win the second with the same votes. -/
theorem second_ballot_is_easier (v : Vote) (hv : v.Valid) (h : invested false v) : invested true v :=
  ofVotesCast_of_ofPresent v hv (ofPresent_of_absolute v hv h)

/-- First day on which both chambers are to be dissolved for want of a President.
    [CE art. 99] «Si transcurrido el plazo de dos meses, a partir de la primera votación de investidura, ningún candidato hubiere obtenido
    la confianza del Congreso, el Rey disolverá ambas Cámaras y convocará nuevas elecciones» -/
def dissolutionFrom (firstBallot : Date) : Date := ((Span.months 2).lastDay firstBallot).addDays 1

/-- [CE art. 112] «La confianza se entenderá otorgada cuando vote a favor de la misma la mayoría simple de los Diputados.» -/
def confidenceGranted (v : Vote) : Prop := v.ofVotesCast

/-- A motion of censure. -/
structure Censure where
  signatures : Nat
  namesCandidate : Bool
  tabled : Date
  votedOn : Date
  vote : Vote
  deriving DecidableEq, Repr

/-- [CE art. 113] «mediante la adopción por mayoría absoluta de la moción de censura» «deberá ser propuesta al menos por la décima parte de
    los Diputados, y habrá de incluir un candidato a la Presidencia del Gobierno» «no podrá ser votada hasta que transcurran cinco días
    desde su presentación» -/
def Censure.succeeds (c : Censure) : Prop :=
  c.vote.members ≤ 10 * c.signatures ∧ c.namesCandidate = true ∧ (Span.days 5).lastDay c.tabled < c.votedOn ∧ c.vote.absolute

instance (c : Censure) : Decidable c.succeeds := inferInstanceAs (Decidable (_ ∧ _))

/-- FINDING: a Government can stay in office against the majority of the votes. It loses a question of confidence with more votes
    against than for, but if it asks for none, 175 votes to 160 do not remove it: censure needs 176 of 350. -/
theorem government_without_majority :
    let v : Vote := ⟨350, 350, 175, 160⟩
    v.ofVotesCast ∧ ¬ v.absolute := by decide

/-- [CE art. 115] «La propuesta de disolución no podrá presentarse cuando esté en trámite una moción de censura.» «No procederá nueva
    disolución antes de que transcurra un año desde la anterior, salvo lo dispuesto en el artículo 99, apartado 5.»
    [CE art. 116] «No podrá procederse a la disolución del Congreso mientras estén declarados algunos de los estados comprendidos en el
    presente artículo» -/
def mayProposeDissolution (censurePending emergencyDeclared : Bool) (last : Option Date) (today : Date) : Prop :=
  censurePending = false ∧ emergencyDeclared = false ∧ ∀ d ∈ last, d.addYears 1 ≤ today

/-- Accusation of a member of the Government of treason or a crime against the security of the State.
    [CE art. 102] «sólo podrá ser planteada por iniciativa de la cuarta parte de los miembros del Congreso, y con la aprobación de la mayoría
    absoluta del mismo» -/
def treasonCharge (signatures : Nat) (v : Vote) : Prop := v.members ≤ 4 * signatures ∧ v.absolute

/-- Whether a member of the Government can be pardoned for a crime of which that member was accused as such.
    [CE art. 102] «La prerrogativa real de gracia no será aplicable a ninguno de los supuestos del presente artículo.» -/
def pardonPossible (chargedUnderArt102 : Bool) : Bool := !chargedUnderArt102

/-- Measures of the state against a region that breaks its duties. `unheeded`: the request to its President was not met.
    [CE art. 155] «previo requerimiento al Presidente de la Comunidad Autónoma y, en el caso de no ser atendido, con la aprobación por mayoría
    absoluta del Senado» -/
def regionalMeasures (requested unheeded : Bool) (senate : Vote) : Prop := requested = true ∧ unheeded = true ∧ senate.absolute

/-! ## The Constitutional Court -/

/-- Who proposes the twelve judges. [CE art. 159] «se compone de 12 miembros nombrados por el Rey; de ellos, cuatro a propuesta del Congreso
    por mayoría de tres quintos de sus miembros; cuatro a propuesta del Senado, con idéntica mayoría; dos a propuesta del Gobierno, y dos a
    propuesta del Consejo General del Poder Judicial» -/
def judgesProposed : List Nat := [4, 4, 2, 2]

theorem twelve_judges : judgesProposed.sum = 12 := by decide

/-- Who can challenge a law of the state before the Court, by numbers of members.
    [CE art. 162] «el Presidente del Gobierno, el Defensor del Pueblo, 50 Diputados, 50 Senadores, los órganos colegiados ejecutivos de las
    Comunidades Autónomas y, en su caso, las Asambleas de las mismas» -/
def membersMayChallenge (deputies senators : Nat) : Prop := 50 ≤ deputies ∨ 50 ≤ senators

/-- FINDING: fifty members of either chamber are enough; forty-nine deputies and forty-nine senators together are not. -/
theorem no_joint_challenge : ¬ membersMayChallenge 49 49 ∧ membersMayChallenge 50 0 := by
  unfold membersMayChallenge; omega

/-! ## Referendum and constitutional reform -/

/-- [CE art. 92] «Las decisiones políticas de especial trascendencia podrán ser sometidas a referéndum consultivo de todos los ciudadanos.»
    [LO:1980:2 art. 6] «requerirá la previa autorización del Congreso de los Diputados por mayoría absoluta, a solicitud del Presidente del
    Gobierno» -/
def consultationAuthorised (askedByPresident : Bool) (v : Vote) : Prop := askedByPresident = true ∧ v.absolute

/-- What a reform touches. -/
inductive Reach where
  /-- The whole Constitution, the preliminary title, the fundamental rights of the first section, or the Crown. -/
  | core
  | other
  deriving DecidableEq, Repr

/-- Whether a reform may be started. [CE art. 169] «No podrá iniciarse la reforma constitucional en tiempo de guerra o de vigencia de alguno de
    los estados previstos en el artículo 116.» -/
def reformMayStart (war emergencyDeclared : Bool) : Bool := !war && !emergencyDeclared

/-- The ordinary procedure of art. 167.
    [CE art. 167] «deberán ser aprobados por una mayoría de tres quintos de cada una de las Cámaras» «siempre que el texto hubiere obtenido el voto
    favorable de la mayoría absoluta del Senado, el Congreso, por mayoría de dos tercios, podrá aprobar la reforma» -/
def ordinaryReformApproved (congress senate : Vote) : Prop :=
  (congress.threeFifths ∧ senate.threeFifths) ∨ (congress.twoThirds ∧ senate.absolute)

instance (a b : Vote) : Decidable (ordinaryReformApproved a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- The aggravated procedure of art. 168: two votes in two legislatures.
    [CE art. 168] «se procederá a la aprobación del principio por mayoría de dos tercios de cada Cámara, y a la disolución inmediata de las
    Cortes» «Las Cámaras elegidas deberán ratificar la decisión y proceder al estudio del nuevo texto constitucional, que deberá ser aprobado por
    mayoría de dos tercios de ambas Cámaras.» With which majority the new chambers ratify the decision the article does not say; it is
    an input. -/
structure CoreReform where
  congressBefore : Vote
  senateBefore : Vote
  dissolved : Bool
  ratifiedByNewChambers : Bool
  congressAfter : Vote
  senateAfter : Vote
  deriving DecidableEq, Repr

def CoreReform.approved (r : CoreReform) : Prop :=
  r.congressBefore.twoThirds ∧ r.senateBefore.twoThirds ∧ r.dissolved = true ∧ r.ratifiedByNewChambers = true ∧
    r.congressAfter.twoThirds ∧ r.senateAfter.twoThirds

/-- Whether a referendum must be held. Under art. 167 only on request, under art. 168 always.
    [CE art. 167] «será sometida a referéndum para su ratificación cuando así lo soliciten, dentro de los quince días siguientes a su aprobación,
    una décima parte de los miembros de cualquiera de las Cámaras»
    [CE art. 168] «Aprobada la reforma por las Cortes Generales, será sometida a referéndum para su ratificación.» -/
def referendumRequired (reach : Reach) (congressMembers senateMembers deputiesAsking senatorsAsking : Nat) (approved asked : Date) : Prop :=
  match reach with
  | .core => True
  | .other => (congressMembers ≤ 10 * deputiesAsking ∨ senateMembers ≤ 10 * senatorsAsking) ∧ asked ≤ (Span.days 15).lastDay approved

/-- Thirty-five of 350 deputies can force a referendum on any reform on the day it is approved, thirty-four cannot. -/
theorem a_tenth_forces_the_vote (s : Nat) (hs : 0 < s) (a : Date) (h : Modern a) :
    referendumRequired .other 350 s 35 0 a a ∧ ¬ referendumRequired .other 350 s 34 0 a a := by
  refine ⟨⟨Or.inl (by decide), ?_⟩, ?_⟩
  · show a.toEpochDays ≤ (a.addDays 15).toEpochDays
    unfold Modern at h
    rw [toEpochDays_addDays a 15 (by omega)]
    omega
  · rintro ⟨h | h, _⟩ <;> omega

/-- FINDING: the rules on reform are not themselves in the protected core. Art. 168 lists the preliminary title, the first section and
    the Crown, but not title X, where it stands, so by its letter it could be changed by the easier way of art. 167. The list:
    [CE art. 168] «una parcial que afecte al Título preliminar, al Capítulo segundo, Sección primera del Título I, o al Título II» -/
def protectedParts : List String := ["título preliminar", "título I, capítulo segundo, sección primera", "título II"]

theorem reform_rules_not_protected : "título X" ∉ protectedParts := by decide

/-- The core is harder to change than the rest: votes that carry a core reform would carry an ordinary one. -/
theorem core_reform_is_harder (r : CoreReform) (h : r.approved) : ordinaryReformApproved r.congressAfter r.senateAfter :=
  Or.inl ⟨threeFifths_of_twoThirds _ h.2.2.2.2.1, threeFifths_of_twoThirds _ h.2.2.2.2.2⟩

end SpanishLaw.Constitution.Majorities
