import SpanishLaw.Core.Time

/-!
# Composition of the Cortes Generales and the rule of D'Hondt

Seats of Congress and Senate, their distribution among the provinces and among the lists, terms and ages. The wording of
art. 69 is that of the reform of 2026, which gives Formentera a senator of its own.

COVERS CE 68, 69
COVERS LO:1985:5 161-166
LEFT OUT CE 57, 59: only the age of the regent is used
LEFT OUT LO:1985:5 164: substitution of a deputy by the next on the list
LEFT OUT LO:1985:5 161, 166: constituencies and proclamation; the numbers of votes and seats are in the definitions below
-/

namespace SpanishLaw.Constitution.Parliament

open SpanishLaw.Core

/-! ## The Congress -/

/-- [CE art. 68] «El Congreso se compone de un mínimo de 300 y un máximo de 400 Diputados» -/
def congressSizeAllowed (n : Nat) : Prop := 300 ≤ n ∧ n ≤ 400

/-- [LO:1985:5 art. 162] «El Congreso está formado por trescientos cincuenta Diputados.» «A cada provincia le corresponde un mínimo inicial de
    dos Diputados. Las poblaciones de Ceuta y Melilla están representadas cada una de ellas por un Diputado.» «Los doscientos cuarenta y
    ocho Diputados restantes se distribuyen entre las provincias en proporción a su población» -/
def deputies : Nat := 350
def minimumPerProvince : Nat := 2
def byPopulation : Nat := 248
/-- Ceuta and Melilla. -/
def citySeats : Nat := 2

/-- The figures of art. 162 fit together for exactly fifty provinces, a number that the article does not state. -/
theorem fifty_provinces (provinces : Nat) :
    minimumPerProvince * provinces + byPopulation + citySeats = deputies ↔ provinces = 50 := by
  unfold minimumPerProvince byPopulation citySeats deputies; omega

theorem size_within_constitution : congressSizeAllowed deputies := by unfold congressSizeAllowed deputies; omega

/-- Seats of a province by whole numbers. [LO:1985:5 art. 162] «Se adjudican a cada provincia tantos Diputados como resulten, en números enteros,
    de dividir la población de derecho provincial por la cuota de reparto.» The quota is the total population divided by the seats. -/
def wholeQuotient (seats total population : Nat) : Nat := population * seats / total

def seatsByQuotient (seats total : Nat) (populations : List Nat) : Nat :=
  (populations.map (wholeQuotient seats total)).sum

private theorem quotient_bounds (seats total : Nat) (ht : 0 < total) (ps : List Nat) :
    seatsByQuotient seats total ps * total ≤ ps.sum * seats ∧
    ps.sum * seats ≤ (seatsByQuotient seats total ps + ps.length) * total := by
  induction ps with
  | nil => simp [seatsByQuotient]
  | cons p ps ih =>
      obtain ⟨lo, hi⟩ := ih
      have h1 := Nat.div_mul_le_self (p * seats) total
      have h2 := Nat.lt_div_mul_add (a := p * seats) ht
      simp only [seatsByQuotient, wholeQuotient, List.map_cons, List.sum_cons, List.length_cons] at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega

/-- [LO:1985:5 art. 162] «Los Diputados restantes se distribuyen asignando uno a cada una de las provincias cuyo cociente, obtenido conforme al
    apartado anterior, tenga una fracción decimal mayor.» The rule always works out: the whole quotients never give more than the
    seats, and what is left is at most one seat for each province. -/
theorem remainders_fill_the_house (seats : Nat) (ps : List Nat) (h : 0 < ps.sum) :
    seatsByQuotient seats ps.sum ps ≤ seats ∧
    seats - seatsByQuotient seats ps.sum ps ≤ ps.length := by
  obtain ⟨lo, hi⟩ := quotient_bounds seats ps.sum h ps
  have a : seatsByQuotient seats ps.sum ps ≤ seats :=
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm seats]; exact lo) h
  have b : seats ≤ seatsByQuotient seats ps.sum ps + ps.length :=
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm seats]; exact hi) h
  exact ⟨a, by omega⟩

/-! ## From votes to seats: the rule of D'Hondt -/

/-- Whether a list takes part. [LO:1985:5 art. 163] «No se tienen en cuenta aquellas candidaturas que no hubieran obtenido, al menos, el 3 por
    100 de los votos válidos emitidos en la circunscripción.» -/
def passesThreshold (valid votes : Nat) : Bool := decide (3 * valid ≤ 100 * votes)

/-- A list in the count: its votes and the seats it has so far. -/
structure Party where
  votes : Nat
  seats : Nat
  deriving DecidableEq, Repr

/-- `a` has the greater next quotient, or the same one and more votes.
    [LO:1985:5 art. 163] «Se divide el número de votos obtenidos por cada candidatura por 1, 2, 3, etcétera, hasta un número igual al de escaños
    correspondientes a la circunscripción» «Los escaños se atribuyen a las candidaturas que obtengan los cocientes mayores en el cuadro»
    «Cuando en la relación de cocientes coincidan dos correspondientes a distintas candidaturas, el escaño se atribuirá a la que mayor número
    total de votos hubiese obtenido.»
    Not modelled: lists with the same number of votes, between which lots are drawn; here the first of the two gets the seat. -/
def Party.before (a b : Party) : Bool :=
  let x := a.votes * (b.seats + 1)
  let y := b.votes * (a.seats + 1)
  decide (y < x) || (decide (x = y) && decide (b.votes ≤ a.votes))

/-- Give one seat to the list with the greatest quotient. -/
def award : List Party → List Party
  | [] => []
  | p :: ps => if ps.all p.before then ⟨p.votes, p.seats + 1⟩ :: ps else p :: award ps

def count : Nat → List Party → List Party
  | 0, ps => ps
  | n + 1, ps => count n (award ps)

/-- The seats of each list in a constituency; lists below the threshold get none. -/
def dHondt (seats valid : Nat) (votes : List Nat) : List Nat :=
  (count seats ((votes.filter (passesThreshold valid)).map (⟨·, 0⟩))).map Party.seats

def total (ps : List Party) : Nat := (ps.map Party.seats).sum

/-- The practical example printed in the law: 480 000 votes, eight seats. The statute states the result as four seats for A, two
    for B, one each for C and D. -/
theorem example_of_the_law :
    dHondt 8 480000 [168000, 104000, 72000, 64000, 40000, 32000] = [4, 2, 1, 1, 0, 0] := by decide

theorem award_votes (ps : List Party) : (award ps).map Party.votes = ps.map Party.votes := by
  induction ps with
  | nil => rfl
  | cons p ps ih => unfold award; split <;> simp [ih]

/-- Every step gives away at most one seat, whatever the votes. -/
theorem total_award_le (ps : List Party) : total (award ps) ≤ total ps + 1 := by
  induction ps with
  | nil => simp [award, total]
  | cons p ps ih =>
      unfold award
      split
      · simp [total]; omega
      · simp only [total, List.map_cons, List.sum_cons] at *; omega

/-- No more seats are given than the constituency has. -/
theorem never_too_many (n : Nat) (ps : List Party) : total (count n ps) ≤ total ps + n := by
  induction n generalizing ps with
  | zero => simp [count]
  | succ n ih =>
      have := ih (award ps); have := total_award_le ps
      simp only [count]; omega

/-- FINDING: the threshold of three per cent has no effect in small constituencies. With ten votes in a hundred going to a list, it still
    wins nothing where two or three seats are filled; the size of the province excludes it, not the three per cent. -/
theorem size_excludes_more_than_threshold :
    passesThreshold 100000 10000 = true ∧ dHondt 3 100000 [40000, 30000, 20000, 10000] = [2, 1, 0, 0] := by decide

/-- Two lists that join never win fewer seats here than apart: 24 000 and 23 000 votes against 45 000, five seats. -/
theorem joining_can_win_a_seat :
    dHondt 5 92000 [45000, 24000, 23000] = [3, 1, 1] ∧ dHondt 5 92000 [45000, 47000] = [2, 3] := by decide

/-! ## The Senate -/

inductive Territory where
  /-- A province on the mainland. -/
  | province
  /-- Gran Canaria, Mallorca, Tenerife. -/
  | largeIsland
  /-- Ibiza, Formentera, Menorca, Fuerteventura, La Gomera, El Hierro, Lanzarote, La Palma. -/
  | smallIsland
  /-- Ceuta, Melilla. -/
  | city
  deriving DecidableEq, Repr

/-- Elected senators of a territory. [CE art. 69] «En cada provincia se elegirán cuatro Senadores» «correspondiendo tres a cada una de las islas
    mayores −Gran Canaria, Mallorca y Tenerife− y uno a cada una de las siguientes islas: Ibiza, Formentera, Menorca, Fuerteventura, La
    Gomera, El Hierro, Lanzarote y La Palma» «Las poblaciones de Ceuta y Melilla elegirán cada una de ellas dos Senadores.»
    [LO:1985:5 art. 165] «En cada circunscripción provincial se eligen cuatro Senadores.» -/
def Territory.senators : Territory → Nat
  | .province => 4
  | .largeIsland => 3
  | .smallIsland => 1
  | .city => 2

/-- Candidates for whom an elector can vote. [LO:1985:5 art. 166] «un máximo de tres candidatos en las circunscripciones provinciales, dos en Gran
    Canaria, Mallorca, Tenerife, Ceuta y Melilla, y uno en las restantes circunscripciones insulares» -/
def Territory.votes : Territory → Nat
  | .province => 3
  | .largeIsland => 2
  | .smallIsland => 1
  | .city => 2

/-- The limited vote: only in the mainland provinces and the large islands can one party not vote in all the senators. -/
theorem limited_vote (t : Territory) : t.votes < t.senators ↔ t = .province ∨ t = .largeIsland := by
  cases t <;> decide

/-- Senators elected: 47 provinces on the mainland, three large and eight small islands, two cities. The 47 is an input of this
    theorem, not a word of the article. -/
theorem elected_senators :
    47 * Territory.senators .province + 3 * Territory.senators .largeIsland + 8 * Territory.senators .smallIsland
      + 2 * Territory.senators .city = 209 := by decide

/-- Senators whom a region appoints. [CE art. 69] «Las Comunidades Autónomas designarán además un Senador y otro más por cada millón de
    habitantes de su respectivo territorio.» Reading adopted: whole millions. -/
def appointedSenators (population : Nat) : Nat := 1 + population / 1000000

/-- FINDING: two regions that merged would lose a senator, unless their remainders fill another million; none of them ever gains more
    than it loses. -/
theorem merging_never_gains (a b : Nat) : appointedSenators (a + b) ≤ appointedSenators a + appointedSenators b := by
  unfold appointedSenators; omega

/-! ## Terms, elections, ages -/

/-- [CE art. 68] «El Congreso es elegido por cuatro años. El mandato de los Diputados termina cuatro años después de su elección o el día de la
    disolución de la Cámara.» -/
def mandateEnds (elected : Date) (dissolved : Option Date) : Date :=
  match dissolved with
  | none => elected.addYears 4
  | some d => Date.min d (elected.addYears 4)

/-- A dissolution can only shorten the mandate. -/
theorem dissolution_shortens (e : Date) (d : Option Date) : mandateEnds e d ≤ e.addYears 4 := by
  cases d with
  | none => exact Date.le_refl _
  | some d => exact Date.min_le_right _ _

/-- [CE art. 68] «Las elecciones tendrán lugar entre los treinta días y sesenta días desde la terminación del mandato. El Congreso electo deberá
    ser convocado dentro de los veinticinco días siguientes a la celebración de las elecciones.» -/
def electionDayAllowed (mandateEnd election : Date) : Prop :=
  mandateEnd.addDays 30 ≤ election ∧ election ≤ mandateEnd.addDays 60

def convenedInTime (election session : Date) : Prop := session ≤ election.addDays 25

/-- Full age, which electors and candidates for either chamber and the regent need alike; the Constitution knows no higher age.
    [CE art. 12] «Los españoles son mayores de edad a los dieciocho años.»
    [CE art. 68] «Son electores y elegibles todos los españoles que estén en pleno uso de sus derechos políticos.»
    [CE art. 59] «Para ejercer la Regencia es preciso ser español y mayor de edad.» -/
def ofFullAge (birth on : Date) : Bool := decide (18 ≤ completedAgeYears birth on)

theorem eighteenth_birthday :
    ofFullAge ⟨2008, 5, 20⟩ ⟨2026, 5, 19⟩ = false ∧ ofFullAge ⟨2008, 5, 20⟩ ⟨2026, 5, 20⟩ = true := by decide

end SpanishLaw.Constitution.Parliament
