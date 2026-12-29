import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Resolutions of the general meeting: quorum, majorities, conflicts of interest, challenge

COVERS RDLEG:2010:1 190, 193, 194, 198-201, 204-208
LEFT OUT RDLEG:2010:1 204: what happens to a challenge when the resolution is replaced during the trial
LEFT OUT RDLEG:2010:1 207, 208: procedure and registration of the judgment
LEFT OUT RDLEG:2010:1 495: other rules for listed companies
-/

namespace SpanishLaw.Business.Resolutions

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Quorum of the S.A. -/

/-- Kind of matter in an S.A.: those of art. 194 need more. [RDLEG:2010:1 art. 194] «el aumento o la reducción del capital y cualquier otra modificación de los estatutos sociales, la emisión de obligaciones, la supresión o la
    limitación del derecho de adquisición preferente de nuevas acciones, así como la transformación, la fusión, la escisión o la cesión global de activo y pasivo» -/
inductive StockMatter where
  | ordinary
  | special
  deriving DecidableEq, Repr

/-- Whether the meeting of an S.A. can decide; there is no legal quorum for an S.L. `present` and `voting` are capital with the right to vote, present and in all.
    [RDLEG:2010:1 art. 193] «quedará validamente constituida en primera convocatoria cuando los accionistas presentes o representados posean, al menos, el veinticinco por ciento del capital suscrito con derecho de voto. Los
    estatutos podrán fijar un quórum superior.» «En segunda convocatoria, será válida la constitución de la junta cualquiera que sea el capital concurrente a la misma, salvo que los estatutos fijen un quórum
    determinado»
    [RDLEG:2010:1 art. 194] «será necesaria, en primera convocatoria, la concurrencia de accionistas presentes o representados que posean, al menos, el cincuenta por ciento del capital suscrito con derecho de voto» «En segunda
    convocatoria será suficiente la concurrencia del veinticinco por ciento de dicho capital.» -/
def quorumMet (m : StockMatter) (secondCall : Bool) (present voting : Nat) : Bool :=
  match m, secondCall with
  | .ordinary, false => decide (voting ≤ 4 * present)
  | .ordinary, true => decide (0 < present)
  | .special, false => decide (voting ≤ 2 * present)
  | .special, true => decide (voting ≤ 4 * present)

/-- Whether a quorum in the statutes (basis points, first and second call) is allowed. [RDLEG:2010:1 art. 193] «el cual, necesariamente, habrá de ser inferior al que aquellos hayan establecido o exija la ley para la primera
    convocatoria»
    [RDLEG:2010:1 art. 194] «Los estatutos sociales podrán elevar los quórum previstos en los apartados anteriores.» Reading adopted: that the second call must
    ask for less than the first, said in art. 193.2 of every meeting, holds for the raised quorums of art. 194 too. -/
def quorumClauseAllowed (m : StockMatter) (first second : BasisPoints) : Bool :=
  match m with
  | .ordinary => decide (2500 ≤ first) && decide (second < first)
  | .special => decide (5000 ≤ first) && decide (2500 ≤ second) && decide (second < first)

/-- A second call never asks for more than the first, and an ordinary matter never for more than a special one. -/
theorem quorum_falls (p v : Nat) (h : 0 < v) :
    (∀ m, quorumMet m false p v = true → quorumMet m true p v = true) ∧
    (∀ c, quorumMet .special c p v = true → quorumMet .ordinary c p v = true) := by
  constructor
  · intro m; cases m <;> simp only [quorumMet, decide_eq_true_eq] <;> omega
  · intro c; cases c <;> simp only [quorumMet, decide_eq_true_eq] <;> omega

/-! ## Majorities -/

/-- The three majorities of the S.L. -/
inductive LimitedMajority where
  | ordinary
  /-- Amendments of the statutes, increase and reduction of capital. -/
  | moreThanHalf
  /-- Competition by directors, suppression of pre-emption, structural changes, exclusion of members. -/
  | twoThirds
  deriving DecidableEq, Repr

inductive LimitedMatter where
  /-- Also what the law ties to the requirements of an amendment, such as a dissolution at will (art. 368). -/
  | capitalOrAmendment
  | competitionByDirectors
  | suppressionOfPreemption
  | structuralChange
  | exclusionOfMember
  | other
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 199] «a) El aumento o la reducción del capital y cualquier otra modificación de los estatutos sociales requerirán el voto favorable de más de la mitad de los votos correspondientes a las participaciones en
    que se divida el capital social. b) La autorización a los administradores para que se dediquen, por cuenta propia o ajena, al mismo, análogo o complementario género de actividad que constituya el objeto social; la supresión
    o la limitación del derecho de preferencia en los aumentos del capital; la transformación, la fusión, la escisión, la cesión global de activo y pasivo, y la exclusión de socios requerirán el voto favorable de, al menos, dos
    tercios de los votos correspondientes a las participaciones en que se divida el capital social.» -/
def LimitedMatter.majority : LimitedMatter → LimitedMajority
  | .capitalOrAmendment => .moreThanHalf
  | .other => .ordinary
  | _ => .twoThirds

/-- Votes in an S.L. `all` are those of every participation of the company; `excluded` those of members barred by a conflict of interest. Blank votes stand in no field. -/
structure LimitedVote where
  inFavour : Nat
  against : Nat
  all : Nat
  excluded : Nat

/-- [RDLEG:2010:1 art. 190] «se deducirán del capital social para el cómputo de la mayoría de los votos que en cada caso sea necesaria» -/
def LimitedVote.base (v : LimitedVote) : Nat := v.all - v.excluded

/-- [RDLEG:2010:1 art. 198] «por mayoría de los votos válidamente emitidos, siempre que representen al menos un tercio de los votos correspondientes a las participaciones sociales en que se divida el capital social. No se
    computarán los votos en blanco.» Reading adopted: the votes in favour must be a third. -/
def LimitedVote.adopted (v : LimitedVote) (m : LimitedMajority) : Bool :=
  match m with
  | .ordinary => decide (v.against < v.inFavour) && decide (v.base ≤ 3 * v.inFavour)
  | .moreThanHalf => decide (v.base < 2 * v.inFavour)
  | .twoThirds => decide (2 * v.base ≤ 3 * v.inFavour)

/-- The three are steps of one ladder, as long as nobody votes twice. -/
theorem limited_ladder (v : LimitedVote) (h : v.inFavour + v.against ≤ v.base) (p : 0 < v.base) :
    (v.adopted .twoThirds = true → v.adopted .moreThanHalf = true) ∧ (v.adopted .moreThanHalf = true → v.adopted .ordinary = true) := by
  simp only [LimitedVote.adopted, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Two members with half each: nothing passes against the other's will, and an amendment does not pass even when he stays away; a third of the votes suffices for the accounts then. -/
theorem fifty_fifty :
    (LimitedVote.mk 50 50 100 0).adopted .ordinary = false ∧ (LimitedVote.mk 50 0 100 0).adopted .moreThanHalf = false ∧
    (LimitedVote.mk 50 0 100 0).adopted .ordinary = true ∧ (LimitedVote.mk 33 0 100 0).adopted .ordinary = false ∧
    (LimitedVote.mk 34 0 100 0).adopted .ordinary = true := by decide

/-- Excluding a member with 60 of 100 votes: he does not vote, and 27 of the other 40 are enough. -/
theorem exclusion_of_majority_member :
    (LimitedVote.mk 27 13 100 60).adopted .twoThirds = true ∧ (LimitedVote.mk 26 14 100 60).adopted .twoThirds = false := by decide

/-- Which majority an S.A. needs, for matters of art. 194 by the capital present. `none` where the text gives no rule. -/
inductive StockMajority where
  /-- More for than against. -/
  | simple
  /-- *Mayoría absoluta*, which the article does not define; read here as more than half of the capital present. -/
  | absolute
  /-- Two thirds of the capital present. -/
  | twoThirds
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 201] «por mayoría simple de los votos de los accionistas presentes o representados en la junta, entendiéndose adoptado un acuerdo cuando obtenga más votos a favor que en contra del capital presente o
    representado» «si el capital presente o representado supera el cincuenta por ciento bastará con que el acuerdo se adopte por mayoría absoluta. Sin embargo, se requerirá el voto favorable de los dos tercios del capital
    presente o representado en la junta cuando en segunda convocatoria concurran accionistas que representen el veinticinco por ciento o más del capital suscrito con derecho de voto sin alcanzar el cincuenta por
    ciento.» -/
def stockMajority (m : StockMatter) (secondCall : Bool) (present voting : Nat) : Option StockMajority :=
  match m with
  | .ordinary => some .simple
  | .special =>
      if voting < 2 * present then some .absolute
      else if secondCall ∧ voting ≤ 4 * present ∧ 2 * present < voting then some .twoThirds
      else none

def StockMajority.reached (r : StockMajority) (inFavour against present : Nat) : Bool :=
  match r with
  | .simple => decide (against < inFavour)
  | .absolute => decide (present < 2 * inFavour)
  | .twoThirds => decide (2 * present ≤ 3 * inFavour)

/-- FINDING: with exactly half of the voting capital present a special matter has a quorum but no majority: art. 201.2 speaks of more than fifty per cent and, for the second call, of less than fifty. On both calls the
    article does not say how many votes are needed. -/
theorem exactly_half_has_no_rule (v p : Nat) (h : v = 2 * p) (c : Bool) :
    quorumMet .special c p v = true ∧ stockMajority .special c p v = none := by
  subst h
  constructor
  · cases c <;> simp [quorumMet]; omega
  · simp [stockMajority]

/-- For every other attendance that makes a quorum there is a rule. -/
theorem otherwise_there_is_a_rule (v p : Nat) (h : v ≠ 2 * p) (c : Bool) (q : quorumMet .special c p v = true) :
    (stockMajority .special c p v).isSome = true := by
  unfold stockMajority
  by_cases a : v < 2 * p
  · simp [a]
  · cases c
    · simp only [quorumMet, decide_eq_true_eq] at q; omega
    · simp only [quorumMet, decide_eq_true_eq] at q
      have : 2 * p < v := by omega
      simp [a, q, this]

/-- FINDING: a shareholder who comes in order to vote against an amendment can make it pass. On second call 30 of 49 shares present are not two thirds; if an opponent with two more comes, the bar falls to one half
    and the same 30 votes win. -/
theorem opponent_helps_by_coming :
    stockMajority .special true 49 100 = some .twoThirds ∧ StockMajority.twoThirds.reached 30 19 49 = false ∧
    stockMajority .special true 51 100 = some .absolute ∧ StockMajority.absolute.reached 30 21 51 = true := by decide

/-- Votes in favour that suffice need never be half of the capital in an S.A.: a sixth can amend the statutes on second call. In an S.L. an amendment always needs more than half of all votes. -/
theorem smallest_amending_minority :
    quorumMet .special true 25 100 = true ∧ StockMajority.twoThirds.reached 17 8 25 = true ∧ (LimitedVote.mk 50 0 100 0).adopted .moreThanHalf = false := by
  decide

/-- Whether a greater majority in the statutes is allowed; basis points of all votes (S.L.) or of the capital present (S.A.). [RDLEG:2010:1 art. 200] «Para todos o algunos asuntos determinados, los estatutos podrán exigir un
    porcentaje de votos favorables superior al establecido por la ley, sin llegar a la unanimidad.» «el voto favorable de un determinado número de socios»
    [RDLEG:2010:1 art. 201] «Los estatutos sociales podrán elevar las mayorías previstas en los apartados anteriores.» For the S.A. the text does not name unanimity. Removal of directors and the action of liability against
    them have limits of their own (`Business/Directors`). -/
def majorityClauseAllowed (k : Kind) (legal clause : BasisPoints) : Bool :=
  decide (legal ≤ clause) && (k.stockRules || decide (clause < 10000)) && decide (clause ≤ 10000)

theorem unanimity_clause_void_in_limited : majorityClauseAllowed .limited 5000 10000 = false ∧ majorityClauseAllowed .limited 5000 9900 = true := by decide

/-! ## Conflicts of interest -/

/-- What a resolution gives the member who votes. -/
inductive Conflict where
  /-- Leave to transfer restricted shares. -/
  | transferLeave
  | exclusion
  | releaseOrRight
  | financialHelp
  /-- Release from the duty of loyalty as a director. -/
  | loyaltyWaiver
  /-- Another conflict between member and company. -/
  | other
  /-- Appointment, removal or liability of directors and the like, where only the position of the member is at stake. -/
  | position
  deriving DecidableEq, Repr

/-- Whether the member may vote. [RDLEG:2010:1 art. 190] «a) autorizarle a transmitir acciones o participaciones sujetas a una restricción legal o estatutaria, b) excluirle de la sociedad, c) liberarle de una obligación o concederle
    un derecho, d) facilitarle cualquier tipo de asistencia financiera, incluida la prestación de garantías a su favor o e) dispensarle de las obligaciones derivadas del deber de lealtad conforme a lo previsto en el artículo
    230. En las sociedades anónimas, la prohibición de ejercitar el derecho de voto en los supuestos contemplados en las letras a) y b) anteriores solo será de aplicación cuando dicha prohibición esté expresamente prevista en las
    correspondientes cláusulas estatutarias» «En los casos de conflicto de interés distintos de los previstos en el apartado 1, los socios no estarán privados de su derecho de voto.» -/
def Conflict.mayVote (c : Conflict) (k : Kind) (statutesForbid : Bool) : Bool :=
  match c with
  | .transferLeave | .exclusion => k.stockRules && !statutesForbid
  | .releaseOrRight | .financialHelp | .loyaltyWaiver => false
  | .other | .position => true

inductive Party where
  | company
  | challenger
  deriving DecidableEq, Repr

/-- Who must prove that the resolution serves or harms the company, once the conflict is shown by the challenger. [RDLEG:2010:1 art. 190] «No obstante, cuando el voto del socio o socios incursos en conflicto haya sido decisivo para la
    adopción del acuerdo, corresponderá, en caso de impugnación, a la sociedad y, en su caso, al socio o socios afectados por el conflicto, la carga de la prueba de la conformidad del acuerdo al interés social.» «De esta regla se
    exceptúan los acuerdos relativos al nombramiento, el cese, la revocación y la exigencia de responsabilidad de los administradores» -/
def burdenOfProof (c : Conflict) (voteWasDecisive : Bool) : Party := if decide (c = .other) && voteWasDecisive then .company else .challenger

/-- A member may vote for himself as director, although not for his own release from the duty of loyalty. -/
theorem votes_for_himself (k : Kind) (s : Bool) : Conflict.position.mayVote k s = true ∧ Conflict.loyaltyWaiver.mayVote k s = false := ⟨rfl, rfl⟩

/-! ## Challenge -/

/-- Grounds for a challenge. [RDLEG:2010:1 art. 204] «Son impugnables los acuerdos sociales que sean contrarios a la Ley, se opongan a los estatutos o al reglamento de la junta de la sociedad o lesionen el interés social en beneficio de uno o
    varios socios o de terceros.» «Se entiende que el acuerdo se impone de forma abusiva cuando, sin responder a una necesidad razonable de la sociedad, se adopta por la mayoría en interés propio y en detrimento injustificado de los
    demás socios.» -/
inductive Ground where
  | againstLawOrStatutes
  /-- Harm to the company for the benefit of some. -/
  | harmToCompany
  /-- Imposed abusively, with the three elements of the text as findings. -/
  | abusive (reasonableNeed ownInterest unjustifiedDetriment : Finding)
  /-- [RDLEG:2010:1 art. 204] «La infracción de requisitos meramente procedimentales establecidos por la Ley, los estatutos o los reglamentos de la junta y del consejo, para la convocatoria o la constitución del órgano o para la adopción del acuerdo,
      salvo que se trate de una infracción relativa a la forma y plazo previo de la convocatoria, a las reglas esenciales de constitución del órgano o a las mayorías necesarias para la adopción de los acuerdos, así como cualquier otra que tenga
      carácter relevante.» -/
  | procedure (onFormOrTermOfCall onConstitution onMajority otherRelevant : Bool)
  /-- [RDLEG:2010:1 art. 204] «salvo que la información incorrecta o no facilitada hubiera sido esencial para el ejercicio razonable por parte del accionista o socio medio, del derecho de voto o de cualquiera
      de los demás derechos de participación» -/
  | poorInformation (essential : Bool)
  /-- [RDLEG:2010:1 art. 204] «salvo que esa participación hubiera sido determinante para la constitución del órgano» -/
  | intruders (decisiveForQuorum : Bool)
  /-- [RDLEG:2010:1 art. 204] «salvo que el voto inválido o el error de cómputo hubieran sido determinantes para la consecución de la mayoría exigible» -/
  | invalidVotes (decisiveForMajority : Bool)
  deriving DecidableEq, Repr

/-- `none`: not decided while a finding is open. -/
def Ground.good : Ground → Option Bool
  | .againstLawOrStatutes | .harmToCompany => some true
  | .abusive need own harm =>
      if need = .established ∨ own = .denied ∨ harm = .denied then some false
      else if need = .denied ∧ own = .established ∧ harm = .established then some true else none
  | .procedure a b c d => some (a || b || c || d)
  | .poorInformation e => some e
  | .intruders q => some q
  | .invalidVotes m => some m

/-- One vote counted wrongly out of a hundred, with 60 for and 39 against, changes nothing; a call one day short always does. -/
theorem small_errors_do_not_matter : (Ground.invalidVotes false).good = some false ∧ (Ground.procedure true false false false).good = some true := ⟨rfl, rfl⟩

/-- How the resolution was adopted and became known. -/
structure Adopted where
  /-- Day of the meeting. -/
  day : Date
  /-- Adopted in writing without a meeting: day on which the copy of the minutes was received. -/
  writtenCopyReceived : Option Date
  /-- Day from which its registration can be held against third parties. -/
  registrationEffective : Option Date

/-- [RDLEG:2010:1 art. 205] «El plazo de caducidad se computará desde la fecha de adopción del acuerdo si hubiera sido adoptado en junta de socios o en reunión del consejo de administración, y desde la fecha de recepción de la copia del acta si el
    acuerdo hubiera sido adoptado por escrito. Si el acuerdo se hubiera inscrito, el plazo de caducidad se computará desde la fecha de oponibilidad de la inscripción.» -/
def Adopted.start (a : Adopted) : Date :=
  match a.registrationEffective with
  | some r => r
  | none => a.writtenCopyReceived.getD a.day

/-- Last day for the action, `none`: never lost. [RDLEG:2010:1 art. 205] «caducará en el plazo de un año, salvo que tenga por objeto acuerdos que por sus circunstancias, causa o contenido resultaren contrarios al orden público, en cuyo caso la
    acción no caducará ni prescribirá»
    [RDLEG:2010:1 art. 495] «Sin perjuicio de lo dispuesto en el artículo 205.1 para los acuerdos que resultaren contrarios al orden público, la acción de impugnación de los acuerdos sociales caducará en el plazo de tres meses.» For
    structural changes see `Business/StructuralChanges`. -/
def challengeUntil (a : Adopted) (listed againstPublicOrder : Bool) : Option Date :=
  if againstPublicOrder then none else some (civilExpiry a.start (if listed then .months 3 else .years 1))

/-- FINDING: the registration sets the year going anew, however late it comes. A resolution of March 2024, safe since March 2025, can be challenged again until May 2027 if it is entered with effect in May 2026. The text makes no exception for an
    action already lost. -/
theorem late_registration_reopens :
    challengeUntil ⟨⟨2024, 3, 1⟩, none, none⟩ false false = some ⟨2025, 3, 1⟩ ∧
    challengeUntil ⟨⟨2024, 3, 1⟩, none, some ⟨2026, 5, 10⟩⟩ false false = some ⟨2027, 5, 10⟩ := by decide

theorem listed_has_less_time (a : Adopted) (h : Real a.start) (x y : Date) (hx : challengeUntil a true false = some x)
    (hy : challengeUntil a false false = some y) : x ≤ y := by
  simp only [challengeUntil, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx hy
  subst hx; subst hy
  exact addMonths_mono a.start h (by decide : 3 ≤ 12 * 1)

inductive Claimant where
  | director
  | thirdParty (legitimateInterest : Bool)
  /-- Members acting together, and their part of the capital. -/
  | members (sinceBeforeResolution : Bool) (held capital : Nat)
  deriving DecidableEq, Repr

/-- Share of the capital needed, in hundredths of a per cent. [RDLEG:2010:1 art. 206] «representen, individual o conjuntamente, al menos el uno por ciento del capital. Los estatutos podrán reducir los porcentajes de capital indicados»
    [RDLEG:2010:1 art. 495] «La fracción del capital social necesaria para poder impugnar acuerdos sociales, conforme a los artículos 206.1 y 251, será del uno por mil del capital social.» A clause that asks for more is ignored. -/
def shareNeeded (listed : Bool) (inStatutes : Option BasisPoints) : BasisPoints :=
  let legal := if listed then 10 else 100
  match inStatutes with | none => legal | some b => min b legal

/-- [RDLEG:2010:1 art. 206] «están legitimados cualquiera de los administradores, los terceros que acrediten un interés legítimo y los socios que hubieran adquirido tal condición antes de la adopción del acuerdo» «Para la impugnación de los acuerdos que
    sean contrarios al orden público estará legitimado cualquier socio, aunque hubieran adquirido esa condición después del acuerdo, administrador o tercero.» -/
def Claimant.mayChallenge (c : Claimant) (listed : Bool) (inStatutes : Option BasisPoints) (againstPublicOrder : Bool) : Bool :=
  againstPublicOrder ||
    match c with
    | .director => true
    | .thirdParty i => i
    | .members before held capital => before && decide (shareNeeded listed inStatutes * capital ≤ 10000 * held)

/-- What is left to a member below the threshold. [RDLEG:2010:1 art. 206] «los socios que no los alcancen tendrán derecho al resarcimiento del daño que les haya ocasionado el acuerdo impugnable» -/
def damagesOnly (held capital : Nat) (listed : Bool) (inStatutes : Option BasisPoints) : Bool :=
  !(Claimant.members true held capital).mayChallenge listed inStatutes false

theorem threshold_example :
    (Claimant.members true 10 1000).mayChallenge false none false = true ∧ (Claimant.members true 9 1000).mayChallenge false none false = false ∧
    (Claimant.members true 9 1000).mayChallenge true none false = true ∧ (Claimant.members true 10 1000).mayChallenge false (some 500) false = true ∧
    (Claimant.members false 500 1000).mayChallenge false none false = false ∧ (Claimant.members false 1 1000).mayChallenge false none true = true ∧
    damagesOnly 9 1000 false none = true := by decide

/-- Whether a defect of form can still be raised. [RDLEG:2010:1 art. 206] «No podrá alegar defectos de forma en el proceso de adopción del acuerdo quien habiendo tenido ocasión de denunciarlos en el momento oportuno, no lo hubiera hecho.» -/
def formalDefectOpen (hadOccasion denouncedInTime : Bool) : Bool := !hadOccasion || denouncedInTime

/-- A challenge as a whole; `formBarred`: the ground is a defect of form that can no longer be raised. [RDLEG:2010:1 art. 204] «No será procedente la impugnación de un acuerdo social cuando haya sido dejado sin efecto o sustituido válidamente por otro adoptado antes de que se hubiera interpuesto la demanda de impugnación.» «Lo dispuesto en
    este apartado se entiende sin perjuicio del derecho del que impugne a instar la eliminación de los efectos o la reparación de los daños» -/
def challengeSucceeds (g : Ground) (a : Adopted) (c : Claimant) (listed againstPublicOrder replacedBefore formBarred : Bool) (inStatutes : Option BasisPoints)
    (filed : Date) : Option Bool :=
  if replacedBefore || formBarred || !c.mayChallenge listed inStatutes againstPublicOrder ||
      (match challengeUntil a listed againstPublicOrder with | none => false | some d => decide (d < filed)) then some false
  else g.good

/-- Time and standing are no obstacle against public order, a missing ground still is. -/
theorem public_order_opens_the_door (g : Ground) (a : Adopted) (c : Claimant) (l : Bool) (s : Option BasisPoints) (f : Date) :
    challengeSucceeds g a c l true false false s f = g.good := by
  simp [challengeSucceeds, Claimant.mayChallenge, challengeUntil]

end SpanishLaw.Business.Resolutions
