import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Municipal elections: council size, seats, incompatibility, mayor, motion of censure, question of confidence

Paragraph 2 of article 197.1.a (more signatures when a signer comes from the group of the mayor) is annulled by Judgment 134/2025, in force 14 July 2025, and paragraph 3 by Judgment 151/2017.
COVERS LO:1985:5 163, 176-180, 182, 184, 194-198, 197-bis
LEFT OUT LO:1985:5 1-162, 164-175, 181, 183, 185-193, 199-227: general elections, candidacies, campaign, islands, provincial councils, European elections (their general rules are in `Elections`)
LEFT OUT LO:1985:5 163: Ceuta and Melilla
LEFT OUT LO:1985:5 176, 177: grounds of ineligibility of the general part (articles 3 to 7), an input here
LEFT OUT LO:1985:5 178: councillors of illegal parties; leave of the official who chooses the seat
LEFT OUT LO:1985:5 182: managing committee when vacancies cannot be filled
LEFT OUT LO:1985:5 197, 197-bis: open council; order of speeches
-/

namespace SpanishLaw.Public.LocalElections

open SpanishLaw.Core

/-! ## Who votes and who can be elected -/

/-- [LO:1985:5 art. 176] «los residentes extranjeros en España cuyos respectivos países permitan el voto a los españoles en dichas elecciones, en los términos de un tratado» «Tengan la condición de ciudadanos de la Unión Europea»; citizens of the Union must have «manifestado su voluntad de ejercer el derecho de sufragio activo en España»
    [LO:1985:5 art. 177] «sean nacionales de países que otorguen a los ciudadanos españoles el derecho de sufragio pasivo en sus elecciones municipales en los términos de un tratado» «No hayan sido desposeídos del derecho de sufragio pasivo en su Estado de origen.» -/
inductive Nationality where
  | spanish
  | union (statedWillToVote disqualifiedAtHome : Bool)
  | third (treatyToVote treatyToStand disqualifiedAtHome : Bool)
  deriving DecidableEq, Repr

/-- The other conditions are those of Spaniards. To stand, they include that the person is no debtor of the town under a warrant:
    [LO:1985:5 art. 177] «los deudores directos o subsidiarios de la correspondiente Corporación Local contra quienes se hubiera expedido mandamiento de apremio por resolución judicial» -/
def mayVote (resident otherConditions : Bool) : Nationality → Bool
  | .spanish => otherConditions
  | .union will _ => resident && otherConditions && will
  | .third t _ _ => resident && otherConditions && t

def mayStand (resident otherConditions : Bool) : Nationality → Bool
  | .spanish => otherConditions
  | .union _ d => resident && otherConditions && !d
  | .third _ t d => resident && otherConditions && t && !d

/-- The two rights of a national of a third State rest on two different treaty conditions. -/
theorem vote_without_standing : mayVote true true (.third true false false) = true ∧ mayStand true true (.third true false false) = false := by decide

/-- Incompatibilities of the councillor beside the general ones. [LO:1985:5 art. 178] «Los Abogados y Procuradores que dirijan o representen a partes en procedimientos judiciales o administrativos contra la Corporación, con excepción de las acciones a que se refiere el artículo 63.1 b) de la Ley Reguladora de las Bases de Régimen Local.»
    «Los Directores generales o asimilados de las Cajas de Ahorro Provinciales y Locales que actúen en el término municipal.» «Los Directores de Servicios, funcionarios o restante personal en activo del respectivo Ayuntamiento y de las entidades y establecimientos dependientes de él.» «Los contratistas o subcontratistas de contratos, cuya financiación total o parcial corra a cargo de la Corporación Municipal o de establecimientos de ella dependientes.» -/
inductive Activity where
  | lawyerAgainstTown (inActionAsDissentingCouncillor : Bool)
  | employeeInService (sameTownOrItsBodies : Bool)
  | contractor (paidByTownOrItsBodies : Bool)
  | directorOfLocalSavingsBank (activeInTown : Bool)
  | otherActivity
  deriving DecidableEq, Repr

/-- The councillor in this position chooses: [LO:1985:5 art. 178] «deberán optar entre la renuncia a la condición de Concejal o el abandono de la situación» -/
def Activity.incompatible : Activity → Bool
  | .lawyerAgainstTown dissent => !dissent
  | .employeeInService same => same
  | .contractor own => own
  | .directorOfLocalSavingsBank active => active
  | .otherActivity => false

/-! ## Council size -/

/-- Councillors by residents. [LO:1985:5 art. 179] «Hasta 100 residentes | 3 // De 101 a 250 residentes | 5 // De 251 a 1.000 | 7 // De 1.001 a 2.000 | 9 // De 2.001 a 5.000 | 11 // De 5.001 a 10.000 | 13 // De 10.001 a 20.000 | 17 // De 20.001 a 50.000 | 21 // De 50.001 a 100.000 | 25»
    «De 100.001 en adelante, un Concejal más por cada 100.000 residentes o fracción, añadiéndose uno más cuando el resultado sea un número par.» Not for the open council, where the voters elect the mayor alone. -/
def councilSize (residents : Nat) : Nat :=
  if residents ≤ 100 then 3 else if residents ≤ 250 then 5 else if residents ≤ 1000 then 7 else if residents ≤ 2000 then 9
  else if residents ≤ 5000 then 11 else if residents ≤ 10000 then 13 else if residents ≤ 20000 then 17 else if residents ≤ 50000 then 21
  else if residents ≤ 100000 then 25
  else let n := 25 + (residents - 100000 + 99999) / 100000; if n % 2 = 0 then n + 1 else n

/-- A council always has an odd number of seats, so a full council without abstention never ties. -/
theorem council_odd (r : Nat) : councilSize r % 2 = 1 := by
  unfold councilSize; dsimp only; repeat' split
  all_goals omega

example : councilSize 5000 = 11 ∧ councilSize 5001 = 13 ∧ councilSize 100001 = 27 ∧ councilSize 300001 = 29 ∧ councilSize 3300000 = 57 := by decide

/-! ## Seats: highest averages of d'Hondt with a threshold of five per cent -/

/-- A list of candidates: `id` its place in the order given, seats already won. -/
structure Tally where
  id : Nat
  votes : Nat
  seats : Nat
  deriving DecidableEq, Repr

/-- Whether `a` has the higher next quotient, or the same quotient and more votes in all. [LO:1985:5 art. 163] «Se divide el número de votos obtenidos por cada candidatura por 1, 2, 3, etcétera, hasta un número igual al de escaños correspondientes a la circunscripción» «Cuando en la relación de cocientes coincidan dos correspondientes a distintas candidaturas, el escaño se atribuirá a la que mayor número total de votos hubiese obtenido.» -/
def Tally.ahead (a b : Tally) : Bool :=
  decide (b.votes * (a.seats + 1) < a.votes * (b.seats + 1)) || (a.votes * (b.seats + 1) == b.votes * (a.seats + 1) && decide (b.votes < a.votes))

def best : List Tally → Option Tally
  | [] => none
  | t :: ts => match best ts with
    | none => some t
    | some b => if b.ahead t then some b else some t

def giveSeat (winner : Nat) (ts : List Tally) : List Tally := ts.map fun t => if t.id = winner then { t with seats := t.seats + 1 } else t

/-- `none`: the last seat falls to the lot between lists with the same votes. An earlier tie of that kind changes nothing, since the other list has the next quotient.
    [LO:1985:5 art. 163] «Si hubiera dos candidaturas con igual número total de votos, el primer empate se resolverá por sorteo y los sucesivos de forma alternativa.» -/
def allot : Nat → List Tally → Option (List Tally)
  | 0, ts => some ts
  | n + 1, ts => match best ts with
    | none => some ts
    | some b => if n = 0 && ts.any (fun t => t.id != b.id && !b.ahead t) then none else allot n (giveSeat b.id ts)

/-- The worked example that the statute itself gives, with 480,000 votes and eight seats: four, two, one and one.
    [LO:1985:5 art. 163] «Por consiguiente: la candidatura A obtiene cuatro escaños. La candidatura B dos escaños y las candidaturas C y D un escaño cada una.» -/
example : (allot 8 [⟨0, 168000, 0⟩, ⟨1, 104000, 0⟩, ⟨2, 72000, 0⟩, ⟨3, 64000, 0⟩, ⟨4, 40000, 0⟩, ⟨5, 32000, 0⟩]).map (·.map Tally.seats) = some [4, 2, 1, 1, 0, 0] := by decide

/-- [LO:1985:5 art. 180] «con la única salvedad de que no son tenidas en cuenta aquellas candidaturas que no obtengan, por lo menos, el 5 por 100 de los votos válidos emitidos en la circunscripción» -/
def reachesThreshold (validVotes : Nat) (t : Tally) : Bool := decide (5 * validVotes ≤ 100 * t.votes)

/-- Seats of the lists in towns above 250 residents. `none`: a lot decides, or the town is smaller and its voters choose persons and not lists (`smallTownElected`). -/
def councilSeats (residents validVotes : Nat) (lists : List Tally) : Option (List Tally) :=
  if residents ≤ 250 then none else allot (councilSize residents) (lists.filter (reachesThreshold validVotes))

theorem giveSeat_ids (w : Nat) (ts : List Tally) : (giveSeat w ts).map Tally.id = ts.map Tally.id := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [giveSeat, List.map_cons, List.map_map] at ih ⊢; rw [ih]; congr 1; split <;> rfl

/-- The allotment changes only the seats: the lists are the same before and after. -/
theorem allot_ids (n : Nat) (ts r : List Tally) (h : allot n ts = some r) : r.map Tally.id = ts.map Tally.id := by
  induction n generalizing ts with
  | zero => simp only [allot, Option.some.injEq] at h; rw [h]
  | succ n ih =>
    simp only [allot] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [h]
    · split at h
      · simp at h
      · rw [ih _ h, giveSeat_ids]

/-- A list below five per cent has no seat, whatever its quotients. -/
theorem below_threshold_absent (res valid : Nat) (ls r : List Tally) (h : councilSeats res valid ls = some r) (i : Nat) (hi : i ∈ r.map Tally.id) :
    ∃ t ∈ ls, t.id = i ∧ 5 * valid ≤ 100 * t.votes := by
  unfold councilSeats at h; split at h
  · cases h
  · rw [allot_ids _ _ _ h, List.mem_map] at hi
    obtain ⟨t, ht, e⟩ := hi
    rw [List.mem_filter] at ht
    exact ⟨t, ht.1, e, by simpa [reachesThreshold] using ht.2⟩

/-- With 25 seats a list just under five per cent stays out, though its quotient would have won a seat. -/
example : (councilSeats 60000 10000 [⟨0, 5000, 0⟩, ⟨1, 4501, 0⟩, ⟨2, 499, 0⟩]).map (·.map fun t => (t.id, t.seats)) = some [(0, 13), (1, 12)]
    ∧ (allot 25 [⟨0, 5000, 0⟩, ⟨1, 4501, 0⟩, ⟨2, 499, 0⟩]).map (·.map Tally.seats) = some [13, 11, 1] := by decide

/-! ### Towns of up to 250 residents without open council -/

/-- Most candidates for whom one elector may vote. The heading of the article speaks of towns *below* 250, its paragraphs of up to 250; the paragraphs are followed.
    [LO:1985:5 art. 184] «Cada elector podrá dar su voto a un máximo de dos entre los candidatos proclamados en el distrito en caso de municipios de hasta 100 residentes o a un máximo de cuatro en los municipios entre 101 y 250 residentes.» -/
def votesPerElector (residents : Nat) : Option Nat := if residents ≤ 100 then some 2 else if residents ≤ 250 then some 4 else none

/-- Whether a candidate with `own` votes is elected; `all`: the votes of every candidate, this one included; `none`: the lot decides. There is no threshold and no quotient.
    [LO:1985:5 art. 184] «Serán proclamados electos aquellos candidatos que obtengan mayor número de votos hasta completar el número total de concejales a elegir en función de la población.» «Los casos de empate se resolverán por sorteo.» -/
def smallTownElected (residents : Nat) (all : List Nat) (own : Nat) : Option Bool :=
  if (all.filter (own ≤ ·)).length ≤ councilSize residents then some true
  else if councilSize residents ≤ (all.filter (own < ·)).length then some false else none

/-- A village of 90 with three seats: two persons with 20 votes tie for the last one. -/
example : smallTownElected 90 [40, 31, 20, 20, 5] 31 = some true ∧ smallTownElected 90 [40, 31, 20, 20, 5] 20 = none ∧ smallTownElected 90 [40, 31, 20, 20, 5] 5 = some false := by decide

/-- Vacancy above 250 residents (below, the candidate with the next most votes follows, of whatever list: [LO:1985:5 art. 184] «la vacante será atribuida al candidato siguiente que más votos haya obtenido»): the next of the same list. [LO:1985:5 art. 182] «En el caso de fallecimiento, incapacidad o renuncia de un concejal, el escaño se atribuirá al candidato o, en su caso, al suplente de la misma lista a quien corresponda, atendiendo a su orden de colocación.»
    When the list is used up, its party names any adult who is not ineligible, but nobody who had given up the seat before: «En este caso, no podrán ser designadas aquellas personas que habiendo sido candidatos o suplentes en aquella lista, hubieran renunciado al cargo anteriormente.» -/
def filledByNextOnList (remainingOnList : Nat) : Bool := decide (0 < remainingOnList)

/-! ## Constitution of the council and election of the mayor -/

/-- [LO:1985:5 art. 195] «Las Corporaciones municipales se constituyen en sesión pública el vigésimo día posterior a la celebración de las elecciones, salvo que se hubiese presentado recurso contencioso-electoral contra la proclamación de los Concejales electos, en cuyo supuesto se constituyen el cuadragésimo día posterior a las elecciones.» -/
def constitutionDay (election : Date) (electoralAppeal : Bool) : Date := election.addDays (if electoralAppeal then 40 else 20)

example : constitutionDay ⟨2027, 5, 23⟩ false = ⟨2027, 6, 12⟩ := by decide

/-- Members present at the first session; without them it is held two days later with any number. [LO:1985:5 art. 195] «si concurren la mayoría absoluta de los Concejales electos. En caso contrario, se celebrará sesión dos días después, quedando constituida la Corporación cualquiera que fuere el número de Concejales presentes» -/
def constituted (elected present : Nat) (secondSession : Bool) : Bool := secondSession || decide (elected < 2 * present)

/-- After the end of the mandate only ordinary administration. [LO:1985:5 art. 194] «El mandato de los miembros de los Ayuntamientos es de cuatro años» «en ningún caso podrán adoptar acuerdos para los que legalmente se requiera una mayoría cualificada» -/
def outgoingMayDecide (ordinaryBusiness qualifiedMajorityNeeded : Bool) : Bool := ordinaryBusiness && !qualifiedMajorityNeeded

/-- A candidate for mayor. `popular`: votes of the list, or in a town of 100 to 250 inhabitants the personal votes of the councillor. -/
structure Candidate where
  id : Nat
  headsList : Bool
  councilVotes : Nat
  popular : Nat
  deriving DecidableEq, Repr

inductive MayorOutcome where
  | elected (id : Nat) | lot | noCandidate
  deriving DecidableEq, Repr

/-- Who may stand. [LO:1985:5 art. 196] «Pueden ser candidatos todos los Concejales que encabecen sus correspondientes listas.» «En los municipios comprendidos entre 100 y 250 habitantes pueden ser candidatos a Alcalde todos los Concejales» -/
def mayStandForMayor (inhabitants : Nat) (c : Candidate) : Bool := c.headsList || (decide (100 ≤ inhabitants) && decide (inhabitants ≤ 250))

/-- [LO:1985:5 art. 196] «Si alguno de ellos obtiene la mayoría absoluta de los votos de los Concejales es proclamado electo.» «Si ninguno de ellos obtiene dicha mayoría es proclamado Alcalde el Concejal que encabece la lista que haya obtenido mayor número de votos populares en el correspondiente municipio. En caso de empate se resolverá por sorteo.»
    The head of the most voted list is proclaimed also without having stood: give every head of a list. For towns of 100 to 250 the text does not name the lot; reading adopted: it decides there too. -/
def electMayor (inhabitants councillors : Nat) (cs : List Candidate) : MayorOutcome :=
  let cs := cs.filter (mayStandForMayor inhabitants)
  match cs.find? (fun c => decide (councillors < 2 * c.councilVotes)) with
  | some c => .elected c.id
  | none =>
    let top := cs.foldl (fun m c => max m c.popular) 0
    match cs.filter (fun c => c.popular == top) with
    | [] => .noCandidate
    | [c] => .elected c.id
    | _ => .lot

/-- Seven votes of thirteen beat the most voted list; six do not, and then the most voted list has the mayor even with four votes in the council. -/
example : electMayor 8000 13 [⟨1, true, 4, 2100⟩, ⟨2, true, 7, 1500⟩, ⟨3, true, 2, 900⟩] = .elected 2
    ∧ electMayor 8000 13 [⟨1, true, 4, 2100⟩, ⟨2, true, 6, 1500⟩, ⟨3, true, 3, 900⟩] = .elected 1
    ∧ electMayor 8000 13 [⟨1, true, 6, 1500⟩, ⟨2, true, 6, 1500⟩] = .lot := by decide

/-- A councillor who heads no list is no candidate in a town of more than 250, however many votes. -/
example : electMayor 251 7 [⟨1, false, 7, 100⟩, ⟨2, true, 0, 90⟩] = .elected 2 ∧ electMayor 250 5 [⟨1, false, 5, 100⟩, ⟨2, true, 0, 90⟩] = .elected 1 := by decide

/-- A vacancy outside censure and confidence: the same vote, and the next on the list of the former mayor counts as its head.
    [LO:1985:5 art. 198] «considerándose a estos efectos que encabeza la lista en que figuraba el Alcalde el siguiente de la misma, a no ser que renuncie a la candidatura» -/
def headAfterVacancy (list : List Nat) (formerMayor : Nat) (declined : List Nat) : Option Nat := (list.filter fun c => c != formerMayor && !declined.contains c).head?

/-! ## Motion of censure -/

/-- Signatures needed. `fromMayorsGroup`: signers who belong or belonged to the group of the mayor; they were added from 30 January 2011 until Judgment 134/2025 of the Constitutional Court annulled that paragraph
    (to the extent of its sixth ground, which the text does not repeat). In force: [LO:1985:5 art. 197] «La moción de censura deberá ser propuesta, al menos, por la mayoría absoluta del número legal de miembros de la Corporación y habrá de incluir un candidato a la Alcaldía, pudiendo serlo cualquier Concejal cuya aceptación expresa conste en el escrito de proposición de la moción.» -/
def signaturesNeeded (councillors fromMayorsGroup : Nat) (presented : Date) : Nat := councillors / 2 + 1 + (if ⟨2011, 1, 30⟩ ≤ presented ∧ presented < ⟨2025, 7, 14⟩ then fromMayorsGroup else 0)

inductive MotionFault where
  | tooFewSignatures | noAcceptingCandidate | notAuthenticated | signerSignedAnother | signerBackedConfidence
  deriving DecidableEq, Repr

/-- `repeatSigner`: someone has signed another motion in this mandate that was processed. [LO:1985:5 art. 197] «las firmas debidamente autenticadas por Notario o por el Secretario general de la Corporación» «Ningún concejal puede firmar durante su mandato más de una moción de censura. A dichos efectos no se tomarán en consideración aquellas mociones que no hubiesen sido tramitadas por no reunir los requisitos»
    `afterRejectedBudget`: the motion answers a question of confidence on the budget. [LO:1985:5 art. 197-bis] «A estos efectos, no rige la limitación establecida en el apartado 2 del artículo anterior.» «no podrán firmar una moción de censura contra el Alcalde que lo hubiese planteado hasta que transcurra un plazo de seis meses, contado a partir de la fecha de votación» -/
structure Motion where
  councillors : Nat
  signers : Nat
  fromMayorsGroup : Nat
  presented : Date
  candidateAccepts : Bool
  authenticated : Bool
  repeatSigner : Bool
  afterRejectedBudget : Bool
  signerVotedForConfidenceOn : Option Date
  deriving DecidableEq, Repr

def Motion.faults (m : Motion) : List MotionFault :=
  (if m.signers < signaturesNeeded m.councillors m.fromMayorsGroup m.presented then [.tooFewSignatures] else []) ++
  (if !m.candidateAccepts then [.noAcceptingCandidate] else []) ++ (if !m.authenticated then [.notAuthenticated] else []) ++
  (if m.repeatSigner && !m.afterRejectedBudget then [.signerSignedAnother] else []) ++
  (match m.signerVotedForConfidenceOn with
   | some d => if m.presented ≤ d.addMonths 6 then [.signerBackedConfidence] else []
   | none => [])

/-- Seven of thirteen with one defector from the group of the mayor: one signature short in June 2025, enough in August. -/
example : (Motion.faults ⟨13, 7, 1, ⟨2025, 6, 20⟩, true, true, false, false, none⟩ = [.tooFewSignatures]) ∧ (Motion.faults ⟨13, 7, 1, ⟨2025, 8, 20⟩, true, true, false, false, none⟩ = []) := by decide

/-- The least number of signatures is always more than half, so two motions cannot be ready at once without a common signer. -/
theorem two_motions_share_signer (n a b g h : Nat) (d e : Date) (ha : signaturesNeeded n g d ≤ a) (hb : signaturesNeeded n h e ≤ b) : n < a + b := by
  unfold signaturesNeeded at ha hb; omega

/-- The council meets by itself, at twelve. [LO:1985:5 art. 197] «quedando el Pleno automáticamente convocado para las doce horas del décimo día hábil siguiente al de su registro»
    Not even the resignation of the mayor stops it, and the mayor may vote: [LO:1985:5 art. 197] «La dimisión sobrevenida del Alcalde no suspenderá la tramitación y votación de la moción de censura.» «no son de aplicación a la moción de censura las causas de abstención y recusación previstas en la legislación de procedimiento administrativo» -/
def motionSession (p : Place) (registered : Date) : Date := adminDaysExpiry p registered 10

/-- Whether the motion makes its candidate mayor: an absolute majority of the legal number of councillors.
    [LO:1985:5@2011-01-29 art. 197] «El candidato incluido en la moción de censura quedará proclamado Alcalde si ésta prosperase con el voto favorable de la mayoría absoluta del número de concejales que legalmente componen la Corporación.»
    Reading adopted: this letter f still governs. Organic Act 2/2011 (item 57) wrote section 1 again as letter a, “letters b, c and d the same” and letter e. It did not mention letter f and did not repeal it in words, and since then the text in force lacks it. -/
def motionCarried (councillors inFavour : Nat) : Bool := decide (councillors < 2 * inFavour)

/-- What the text in force since 30 January 2011 decides by itself: an absolute majority carries the motion under any reading and a vote that is not won fails; between them it is silent (`none`). -/
def motionCarriedByPresentText (councillors inFavour against : Nat) : Option Bool :=
  if councillors < 2 * inFavour then some true else if inFavour ≤ against then some false else none

/-- The adopted reading never contradicts the present text; it only fills its silence. -/
theorem reading_agrees_with_text (n f a : Nat) (b : Bool) (h : motionCarriedByPresentText n f a = some b) (_v : f + a ≤ n) : motionCarried n f = b := by
  unfold motionCarriedByPresentText at h; unfold motionCarried
  split at h
  · simp_all
  · split at h <;> simp_all

/-- FINDING: the rewriting of 2011 lost the majority that carries a motion of censure: for every council of three members or more there is a vote that the text in force does not decide. The gap is in the amending act as published, not only in the consolidated text.
    (Judgments 134/2025 and 151/2017 of the Constitutional Court annulled words of letter a and of letter e, not this.) [LO:1985:5 art. 197] «a someter a votación la moción de censura» -/
theorem censure_majority_missing (n : Nat) (h : 3 ≤ n) : motionCarriedByPresentText n 1 0 = none := by
  unfold motionCarriedByPresentText; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## Question of confidence -/

/-- [LO:1985:5 art. 197-bis] «Los presupuestos anuales.» «El reglamento orgánico.» «Las ordenanzas fiscales.» «La aprobación que ponga fin a la tramitación de los instrumentos de planeamiento general de ámbito municipal.» -/
inductive ConfidenceMatter where
  | budget | organicRegulation | taxOrdinances | finalGeneralPlan
  deriving DecidableEq, Repr

/-- [LO:1985:5 art. 197-bis] «será requisito previo que el acuerdo correspondiente haya sido debatido en el Pleno y que éste no hubiera obtenido la mayoría necesaria para su aprobación»
    «Cada Alcalde no podrá plantear más de una cuestión de confianza en cada año, contado desde el inicio de su mandato, ni más de dos durante la duración total del mismo. No se podrá plantear una cuestión de confianza en el último año de mandato de cada Corporación.» «No se podrá plantear una cuestión de confianza desde la presentación de una moción de censura hasta la votación de esta última.» -/
def confidenceAllowed (debatedAndRejected : Bool) (thisYear inMandate : Nat) (lastYearOfMandate censurePending : Bool) : Bool :=
  debatedAndRejected && thisYear == 0 && decide (inMandate < 2) && !lastYearOfMandate && !censurePending

inductive ConfidenceResult where
  | approved | mayorCeases | budgetApprovedAnyway | newMayorByCensure
  deriving DecidableEq, Repr

/-- `rivalMotionCarried`: within a month a motion of censure with another candidate was presented and carried.
    [LO:1985:5 art. 197-bis] «el Alcalde cesará automáticamente, quedando en funciones hasta la toma de posesión de quien hubiere de sucederle en el cargo»
    «En este caso se entenderá otorgada la confianza y aprobado el proyecto si en el plazo de un mes desde que se votara el rechazo de la cuestión de confianza no se presenta una moción de censura con candidato alternativo a Alcalde, o si ésta no prospera.» -/
def confidenceResult (m : ConfidenceMatter) (enoughVotes rivalMotionCarried : Bool) : ConfidenceResult :=
  if enoughVotes then .approved else if m = .budget then (if rivalMotionCarried then .newMayorByCensure else .budgetApprovedAnyway) else .mayorCeases

/-- Who counts as head of the list of the mayor who lost the question of confidence. In towns of 100 to 250 inhabitants (`none`) the lists play no part and the former mayor is simply no candidate.
    [LO:1985:5 art. 197-bis] «En los municipios de más de 250 habitantes, el Alcalde cesante quedará excluido de la cabeza de lista a efectos de la elección, ocupando su lugar el segundo de la misma»
    «En los municipios comprendidos entre 100 y 250 habitantes, el Alcalde cesante no podrá ser candidato a la Alcaldía ni proclamado Alcalde» -/
def headAfterLostConfidence (inhabitants : Nat) (list : List Nat) (formerMayor : Nat) : Option Nat :=
  if inhabitants ≤ 250 then none else headAfterVacancy list formerMayor []

/-- The mayor who lost the confidence is never the head of the list again in that election. -/
theorem lost_confidence_excludes (n : Nat) (l : List Nat) (m : Nat) : headAfterLostConfidence n l m ≠ some m := by
  unfold headAfterLostConfidence headAfterVacancy; split
  · simp
  · intro h; have := List.mem_of_mem_head? h; simp at this

/-- Who voted for the matter tied to the confidence is bound to it for six months: the contrary vote is void.
    [LO:1985:5 art. 197-bis] «tampoco dichos concejales podrán emitir un voto contrario al asunto al que se hubiese vinculado la cuestión de confianza, siempre que sea sometido a votación en los mismos términos que en tal ocasión. Caso de emitir dicho voto contrario, éste será considerado nulo.» -/
def contraryVoteVoid (votedInFavourOn vote : Date) (sameTerms : Bool) : Bool := sameTerms && decide (vote ≤ votedInFavourOn.addMonths 6)

/-- A mayor can carry the budget against a hostile majority that cannot agree on a successor; no other matter works so. -/
theorem only_budget_survives_defeat (m : ConfidenceMatter) (r : Bool) (h : confidenceResult m false r = .budgetApprovedAnyway) : m = .budget ∧ r = false := by
  cases m <;> cases r <;> simp_all [confidenceResult]

end SpanishLaw.Public.LocalElections
