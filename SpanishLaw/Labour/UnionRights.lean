import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Unions and workers' representatives

Personnel delegates, works committees, their election and guarantees (Workers' Statute arts. 61-81), and the freedom of unions (Organic Act 11/1985).
Dismissal of a representative is in `Severance`; here only who is protected and when.

COVERS RDLEG:2015:2 61-81
COVERS LO:1985:11 1-15
COVERS RD:1994:1844 9, 12
LEFT OUT RD:1994:1844 9, 12: form of the lists, to which union a result is attributed
LEFT OUT RDLEG:2015:2 61, 64, 65: what must be told and heard, matter by matter; here only the time limit of the report and what may be withheld
LEFT OUT RDLEG:2015:2 67: withdrawal of a call for elections, several calls, publicity
LEFT OUT RDLEG:2015:2 68: agreements that change the guarantees or gather the hours
LEFT OUT RDLEG:2015:2 70, 73, 74, 75: the voting itself and its records
LEFT OUT RDLEG:2015:2 71: withdrawn candidates
LEFT OUT RDLEG:2015:2 76: who may be arbitrator, and the hearing
LEFT OUT RDLEG:2015:2 77, 81: running of the assembly, rooms and boards
LEFT OUT LO:1985:11 1, 3: judges, the armed forces and police, the self-employed
LEFT OUT LO:1985:11 2, 4, 5, 14: founding, statutes, assets and joining a lawsuit
LEFT OUT LO:1985:11 8, 9, 10: rooms, leave of union officers; an agreement can give more
-/

namespace SpanishLaw.Labour.UnionRights

open SpanishLaw.Core

/-! ## Who represents the workers, by numbers -/

/-- Workers counted before an election.
    [RDLEG:2015:2 art. 72] «Quienes presten servicios en trabajos fijos-discontinuos y los trabajadores vinculados por contrato de duración determinada superior a un año se computarán como
    trabajadores fijos de plantilla. b) Los contratados por término de hasta un año se computarán según el número de días trabajados en el periodo de un año anterior a la convocatoria de la
    elección. Cada doscientos días trabajados o fracción se computará como un trabajador más.»
    [RD:1994:1844 art. 9] «se contabilizarán tanto los días efectivamente trabajados como los días de descanso» «sea superior al número de trabajadores que se computan, se tendrá en cuenta, como máximo, el total de
    dichos trabajadores que presten servicio en la empresa en la fecha de iniciación del proceso electoral» -/
def counted (permanent seasonalPermanent longerThanAYear daysOfShortContracts shortContractsNow : Nat) : Nat :=
  permanent + seasonalPermanent + longerThanAYear + min ((daysOfShortContracts + 199) / 200) shortContractsNow

inductive Body where
  | personnelDelegates (n : Nat)
  | committee (n : Nat)
  deriving DecidableEq, Repr

/-- Members of the committee.
    [RDLEG:2015:2 art. 66] «a) De cincuenta a cien trabajadores, cinco. b) De ciento uno a doscientos cincuenta trabajadores, nueve. c) De doscientos cincuenta y uno a quinientos
    trabajadores, trece. d) De quinientos uno a setecientos cincuenta trabajadores, diecisiete. e) De setecientos cincuenta y uno a mil trabajadores, veintiuno. f) De mil en adelante, dos por
    cada mil o fracción, con el máximo de setenta y cinco.»
    Reading adopted for f): two more for each thousand, or part of it, above the first, on top of the twenty-one: 23 with 1,001 workers. -/
def committeeSize (workers : Nat) : Nat :=
  if workers ≤ 100 then 5 else if workers ≤ 250 then 9 else if workers ≤ 500 then 13 else if workers ≤ 750 then 17
  else if workers ≤ 1000 then 21 else min 75 (21 + 2 * ((workers - 1000 + 999) / 1000))

/-- The body of a centre. `none`: no body is provided for.
    [RDLEG:2015:2 art. 62] «menos de cincuenta y más de diez trabajadores corresponde a los delegados de personal» «podrá haber un delegado de personal en aquellas empresas o centros que
    cuenten entre seis y diez trabajadores, si así lo decidieran estos por mayoría» «hasta treinta trabajadores, uno; de treinta y uno a cuarenta y nueve, tres»
    [RDLEG:2015:2 art. 63] «constituyéndose en cada centro de trabajo cuyo censo sea de cincuenta o más trabajadores» -/
def body (workers : Nat) (majorityWantsOne : Bool) : Option Body :=
  if workers < 6 then none
  else if workers ≤ 10 then (if majorityWantsOne then some (.personnelDelegates 1) else none)
  else if workers ≤ 30 then some (.personnelDelegates 1)
  else if workers ≤ 49 then some (.personnelDelegates 3)
  else some (.committee (committeeSize workers))

theorem committeeSize_mono {a b : Nat} (h : a ≤ b) : committeeSize a ≤ committeeSize b := by
  unfold committeeSize; repeat' split
  all_goals omega

/-- The most is reached above 27,000 workers. -/
theorem committee_at_most_75 (n : Nat) : committeeSize n ≤ 75 ∧ (27000 < n → committeeSize n = 75) := by
  unfold committeeSize; constructor
  · repeat' split
    all_goals omega
  · intro h; repeat' split
    all_goals omega

/-- FINDING: letter f), read alone, would give a firm of 1,001 workers four members, against twenty-one for one of 1,000 workers. It makes sense only as an addition, which it does not say; and one of exactly 1,000 falls under both e) and f). -/
theorem letter_f_must_add : committeeSize 1001 = 23 ∧ 2 * ((1001 + 999) / 1000) = 4 ∧ committeeSize 1000 = 21 := by decide

/-- Small centres of one firm in the same province, or in neighbouring municipalities, are joined.
    [RDLEG:2015:2 art. 63] «dos o más centros de trabajo cuyos censos no alcancen los cincuenta trabajadores, pero que en su conjunto lo sumen, se constituirá un comité de empresa conjunto.
    Cuando unos centros tengan cincuenta trabajadores y otros de la misma provincia no, en los primeros se constituirán comités de empresa propios y con todos los segundos se constituirá
    otro.» -/
def jointCommittee (smallCentres : List Nat) : Bool := decide (2 ≤ smallCentres.length) && decide (50 ≤ smallCentres.sum) && smallCentres.all (· < 50)

/-- [RDLEG:2015:2 art. 63] «Solo por convenio colectivo podrá pactarse la constitución y funcionamiento de un comité intercentros con un máximo de trece miembros» -/
def betweenCentresCommitteeValid (byCollectiveAgreement : Bool) (members : Nat) : Bool := byCollectiveAgreement && decide (members ≤ 13)

/-- Two electoral colleges, by the letter.
    [RDLEG:2015:2 art. 71] «En las empresas de más de cincuenta trabajadores, el censo de electores y elegibles se distribuirá en dos colegios» -/
def twoColleges (workers : Nat) : Bool := decide (50 < workers)

/-- With exactly fifty workers there is a committee of five, but no division into colleges is ordered. -/
theorem fifty_workers_one_college (w : Nat) : (∃ n, body w true = some (.committee n)) ∧ twoColleges w = false ↔ w = 50 := by
  unfold body twoColleges
  constructor
  · rintro ⟨⟨n, h⟩, k⟩
    simp at k
    repeat' split at h
    all_goals first | (simp at h; done) | omega
  · rintro rfl; exact ⟨⟨5, by decide⟩, by decide⟩

/-! ## Elections -/

/-- [RDLEG:2015:2 art. 67] «las organizaciones sindicales más representativas, las que cuenten con un mínimo de un diez por ciento de representantes en la empresa o los trabajadores del
    centro de trabajo por acuerdo mayoritario» -/
inductive Promoter where
  | mostRepresentativeUnion
  | union (itsRepresentatives allRepresentatives : Nat)
  | workers (inFavour all : Nat)
  deriving DecidableEq, Repr
def Promoter.entitled : Promoter → Bool
  | .mostRepresentativeUnion => true
  | .union a b => decide (0 < b) && decide (b ≤ 10 * a)
  | .workers a b => decide (b < 2 * a)

/-- When the election may begin, from the entry of the notice in the public office.
    [RDLEG:2015:2 art. 67] «no podrá comenzar antes de un mes ni más allá de tres meses contabilizados a partir del registro de la comunicación en la oficina pública» «El incumplimiento de
    cualquiera de los requisitos establecidos en este artículo para la promoción de elecciones determinará la falta de validez del correspondiente proceso electoral» -/
def startValid (registered start : Date) : Bool := decide (registered.addMonths 1 ≤ start) && decide (start ≤ registered.addMonths 3)

/-- The firm was not told: a copy may still reach it.
    [RDLEG:2015:2 art. 67] «la omisión de la comunicación a la empresa podrá suplirse por medio del traslado a la misma de una copia» «con una anterioridad mínima de veinte días respecto de la
    fecha de iniciación del proceso electoral» -/
def omissionCured (copyToFirm start : Date) : Bool := decide (copyToFirm.addDays 20 ≤ start)

/-- To renew a body whose time runs out.
    [RDLEG:2015:2 art. 67] «solo podrá efectuarse a partir de la fecha en que falten tres meses para el vencimiento del mandato» `atThreeMonthsLeft` is that date. -/
def renewalInTime (atThreeMonthsLeft promoted : Date) : Bool := decide (atThreeMonthsLeft ≤ promoted)

/-- [RDLEG:2015:2 art. 69] «todos los trabajadores de la empresa o centro de trabajo mayores de dieciséis años y con una antigüedad en la empresa de, al menos, un mes» Reading adopted: the
    sixteenth birthday is enough. -/
def mayVote (age monthsInFirm : Nat) : Bool := decide (16 ≤ age) && decide (1 ≤ monthsInFirm)

/-- [RDLEG:2015:2 art. 69] «elegibles los trabajadores que tengan dieciocho años cumplidos y una antigüedad en la empresa de, al menos, seis meses, salvo en aquellas actividades en que, por
    movilidad de personal, se pacte en convenio colectivo un plazo inferior, con el límite mínimo de tres meses de antigüedad» -/
def mayBeElected (age monthsInFirm : Nat) (agreementMonths : Option Nat) : Bool :=
  decide (18 ≤ age) && decide ((match agreementMonths with | some m => max 3 (min m 6) | none => 6) ≤ monthsInFirm)

theorem electable_may_vote (a m : Nat) (c : Option Nat) (h : mayBeElected a m c = true) : mayVote a m = true := by
  unfold mayBeElected at h; unfold mayVote
  cases c <;> simp at h ⊢ <;> omega

/-- Candidates without a union.
    [RDLEG:2015:2 art. 69] «los trabajadores que avalen su candidatura con un número de firmas de electores de su mismo centro y colegio, en su caso, equivalente al menos a tres veces el número
    de puestos a cubrir» -/
def signaturesEnough (signatures seats : Nat) : Bool := decide (3 * seats ≤ signatures)

/-- Seats of a college shared between lists. `votes`: each list's votes. `valid`: all valid votes, blank ones too, which count for the five per cent but not for the quotient. `none`: equal remainders for the last seat; then the candidate with the longest service has it.
    [RDLEG:2015:2 art. 71] «No tendrán derecho a la atribución de representantes en el comité de empresa aquellas listas que no hayan obtenido como mínimo el cinco por ciento de los votos por
    cada colegio.» «de conformidad con el cociente que resulte de dividir el número de votos válidos por el de puestos a cubrir. Si hubiese puesto o puestos sobrantes se atribuirán a la lista o
    listas que tengan un mayor resto de votos.»
    [RD:1994:1844 art. 12] «no se deben tener en cuenta ni los votos en blanco ni las candidaturas que no hubieran obtenido, al menos, el 5 por 100 de los votos válidos de su colegio respectivo. En caso de empate de votos o de empate de enteros o
    de restos para la atribución del último puesto a cubrir, resultará elegido el candidato de mayor antigüedad en la empresa.» -/
def shareSeats (votes : List Nat) (valid seats : Nat) : Option (List Nat) :=
  let kept := votes.map (fun v => if valid ≤ 20 * v then v else 0)
  let total := kept.sum
  let whole := kept.map (fun v => v * seats / total)
  let rest := kept.map (fun v => v * seats % total)
  let left := seats - whole.sum
  let result := (whole.zip rest).map (fun (w, r) => if 0 < r && decide ((rest.filter (r < ·)).length < left) then w + 1 else w)
  if total = 0 then none else if result.sum = seats then some result else none

/-- Equal remainders leave the last seat to length of service, as a tie between delegates does.
    [RDLEG:2015:2 art. 70] «En caso de empate, resultará elegido el trabajador de mayor antigüedad en la empresa.» -/
theorem tie_open : shareSeats [50, 50] 100 5 = none ∧ shareSeats [60, 40] 100 5 = some [3, 2] := by decide

/-- One vote short of five per cent and the votes are lost. -/
theorem threshold_bites : shareSeats [96, 4] 100 21 = some [21, 0] ∧ shareSeats [95, 5] 100 21 = some [20, 1] := by decide

/-- Contesting an election, by arbitration.
    [RDLEG:2015:2 art. 76] «deberá presentarse en un plazo de tres días hábiles, contados desde el siguiente a aquel en que se hubieran producido los hechos o resuelto la reclamación por la mesa»
    «Si se impugnasen actos del día de la votación o posteriores al mismo, el plazo será de diez días hábiles, contados a partir de la entrada de las actas en la oficina pública» «La
    impugnación de actos de la mesa electoral requerirá haber efectuado reclamación dentro del día laborable siguiente al acto» For a union that had no candidates there the three days run «desde el día en que se conozca el hecho impugnable». -/
def contestWorkingDays (actOfVotingDayOrLater : Bool) : Nat := if actOfVotingDayOrLater then 10 else 3

def contestAdmissible (actOfElectionTable claimedNextWorkingDay inTime : Bool) : Bool := (!actOfElectionTable || claimedNextWorkingDay) && inTime

/-! ## Mandate and guarantees -/

/-- Four years, and on until new elections.
    [RDLEG:2015:2 art. 67] «será de cuatro años, entendiéndose que se mantendrán en funciones en el ejercicio de sus competencias y de sus garantías hasta tanto no se hubiesen promovido y
    celebrado nuevas elecciones» -/
def inOffice (elected today : Date) (newElectionHeld revokedOrResigned : Bool) : Bool := decide (elected ≤ today) && !revokedOrResigned && !newElectionHeld

/-- The four years do not end the office by themselves. -/
theorem office_outlasts_term (e t : Date) (h : e.addYears 4 ≤ t) (k : e ≤ e.addYears 4) : inOffice e t false false = true := by
  have : e ≤ t := Date.le_trans k h
  simp [inOffice, this]

/-- Recall.
    [RDLEG:2015:2 art. 67] «mediante asamblea convocada al efecto a instancia de un tercio, como mínimo, de los electores y por mayoría absoluta de estos, mediante sufragio personal, libre,
    directo y secreto. No obstante, esta revocación no podrá efectuarse durante la tramitación de un convenio colectivo, ni replantearse hasta transcurridos, por lo menos, seis meses.» -/
def recallValid (electors askedBy votesFor : Nat) (negotiatingAgreement sixMonthsSinceLast : Bool) : Bool :=
  decide (electors ≤ 3 * askedBy) && decide (electors < 2 * votesFor) && !negotiatingAgreement && sixMonthsSinceLast

inductive EndOfOffice where
  | expired (on : Date) | revokedOrResigned
  deriving DecidableEq, Repr

/-- Whether a representative is still protected against dismissal or punishment for his work as such. `none` for the end: still in office.
    [RDLEG:2015:2 art. 68] «No ser despedido ni sancionado durante el ejercicio de sus funciones ni dentro del año siguiente a la expiración de su mandato, salvo en caso de que esta se produzca
    por revocación o dimisión, siempre que el despido o sanción se base en la acción del trabajador en el ejercicio de su representación, sin perjuicio, por tanto, de lo establecido en el artículo
    54.» -/
def protectedOn (today : Date) (becauseOfHisOffice : Bool) : Option EndOfOffice → Bool
  | none => becauseOfHisOffice
  | some (.expired d) => becauseOfHisOffice && decide (today ≤ d.addYears 1)
  | some .revokedOrResigned => false

/-- Somebody who resigns or is recalled loses the year of protection of this article at once, even for what he did in office. -/
theorem resignation_ends_protection (t : Date) (b : Bool) : protectedOn t b (some .revokedOrResigned) = false := rfl

/-- For serious and very serious faults a hearing file is needed, whatever the ground.
    [RDLEG:2015:2 art. 68] «Apertura de expediente contradictorio en el supuesto de sanciones por faltas graves o muy graves, en el que serán oídos, aparte del interesado, el comité de empresa o
    restantes delegados de personal.» -/
def hearingFileNeeded (representative seriousOrWorse : Bool) : Bool := representative && seriousOrWorse

/-- In a dismissal or suspension for technological or economic reasons a representative stays before the others.
    [RDLEG:2015:2 art. 68] «Prioridad de permanencia en la empresa o centro de trabajo respecto de los demás trabajadores, en los supuestos de suspensión o extinción por causas tecnológicas o económicas.» -/
def staysFirst (representative technologicalOrEconomicGround : Bool) : Bool := representative && technologicalOrEconomicGround

/-- What the firm need not tell the committee: only specific industrial, financial or commercial secrets that would by objective standards do harm, and never the volume of employment. What it tells as confidential binds the members, also after their mandate, if the firm has a legitimate and objective interest in it.
    [RDLEG:2015:2 art. 65] «no estará obligada a comunicar aquellas informaciones específicas relacionadas con secretos industriales, financieros o comerciales cuya divulgación pudiera, según criterios objetivos, obstaculizar el funcionamiento de la empresa o del centro de trabajo u ocasionar graves perjuicios en su estabilidad económica. Esta excepción no
    abarca aquellos datos que tengan relación con el volumen de empleo en la empresa.» «en legítimo y objetivo interés de la empresa o del centro de trabajo, les haya sido expresamente comunicada con carácter reservado» «El deber de sigilo subsistirá incluso tras la expiración de su mandato» -/
def mayWithhold (specificSecret objectiveGraveHarm onVolumeOfEmployment : Bool) : Bool := specificSecret && objectiveGraveHarm && !onVolumeOfEmployment
def secrecyBinds (legitimateObjectiveInterest expresslyConfidential : Bool) : Bool := legitimateObjectiveInterest && expresslyConfidential

/-- Paid hours each month for each representative; an agreement may change them.
    [RDLEG:2015:2 art. 68] «1.º Hasta cien trabajadores, quince horas. 2.º De ciento uno a doscientos cincuenta trabajadores, veinte horas. 3.º De doscientos cincuenta y uno a quinientos
    trabajadores, treinta horas. 4.º De quinientos uno a setecientos cincuenta trabajadores, treinta y cinco horas. 5.º De setecientos cincuenta y uno en adelante, cuarenta horas.» -/
def paidHours (workers : Nat) : Nat := if workers ≤ 100 then 15 else if workers ≤ 250 then 20 else if workers ≤ 500 then 30 else if workers ≤ 750 then 35 else 40

theorem paidHours_mono {a b : Nat} (h : a ≤ b) : paidHours a ≤ paidHours b := by
  unfold paidHours; repeat' split
  all_goals omega

/-- Last day for the committee's report.
    [RDLEG:2015:2 art. 64] «tendrán que elaborarse en el plazo máximo de quince días desde que hayan sido solicitados y remitidas las informaciones correspondientes» -/
def reportDue (asked informationSent : Date) : Date := (Date.max asked informationSent).addDays 15

/-! ## Assemblies -/

/-- [RDLEG:2015:2 art. 77] «por los delegados de personal, el comité de empresa o centro de trabajo, o por un número de trabajadores no inferior al treinta y tres por ciento de la plantilla» -/
def assemblyMayBeCalled (byRepresentatives : Bool) (callers staff : Nat) : Bool := byRepresentatives || decide (33 * staff ≤ 100 * callers)

/-- Whether the employer must lend the workplace. It is outside working hours unless he agrees.
    [RDLEG:2015:2 art. 78] «El empresario deberá facilitar el centro de trabajo para la celebración de la asamblea, salvo en los siguientes casos: a) Si no se cumplen las disposiciones de esta ley.
    b) Si hubiesen transcurrido menos de dos meses desde la última reunión celebrada. c) Si aún no se hubiese resarcido o afianzado el resarcimiento por los daños producidos en alteraciones
    ocurridas en alguna reunión anterior. d) Cierre legal de la empresa. Las reuniones informativas sobre convenios colectivos que les sean de aplicación no estarán afectadas por lo establecido en
    la letra b).» «la misma tendrá lugar fuera de las horas de trabajo, salvo acuerdo con el empresario»
    [RDLEG:2015:2 art. 79] «se comunicará al empresario con cuarenta y ocho horas de antelación, como mínimo» -/
structure Assembly where
  calledProperly : Bool
  hoursOfNotice : Nat
  last : Option Date
  on : Date
  onCollectiveAgreement : Bool
  unpaidDamage : Bool
  lawfulClosure : Bool
  outsideWorkingHoursOrAgreed : Bool

def Assembly.placeDue (a : Assembly) : Bool :=
  a.calledProperly && decide (48 ≤ a.hoursOfNotice) && a.outsideWorkingHoursOrAgreed && !a.unpaidDamage && !a.lawfulClosure &&
  (a.onCollectiveAgreement || match a.last with | none => true | some d => decide (d.addMonths 2 ≤ a.on))

/-- Decisions that bind all: half of all workers plus one, not of those present. `none`: the number is odd and the votes are the bare majority; the text does not say how the half is rounded.
    [RDLEG:2015:2 art. 80] «el voto favorable personal, libre, directo y secreto, incluido el voto por correo, de la mitad más uno de los trabajadores de la empresa o centro de trabajo» -/
def decisionValid (staff votesFor : Nat) : Option Bool :=
  if staff + 2 ≤ 2 * votesFor then some true else if staff + 1 = 2 * votesFor then none else some false

/-- FINDING: "half plus one" leaves odd numbers open. Of eleven workers six are the majority, but half plus one is six and a half: six votes or seven, the text does not say. -/
theorem half_plus_one_odd : decisionValid 11 6 = none ∧ decisionValid 11 7 = some true ∧ decisionValid 10 6 = some true ∧ decisionValid 10 5 = some false := by decide

/-! ## Unions -/

inductive Standing where
  | mostRepresentativeState | mostRepresentativeRegion | sufficientInItsField | ordinary
  deriving DecidableEq, Repr

/-- Audience of a union, in its share of elected representatives.
    [LO:1985:11 art. 6] «del 10 por 100 o más del total de delegados de personal de los miembros de los comités de empresa y de los correspondientes órganos de las Administraciones públicas»
    [LO:1985:11 art. 7] «al menos, el 15 por 100 de los delegados de personal y de los representantes de los trabajadores en los comités de empresa, y en los órganos correspondientes de las
    Administraciones públicas, siempre que cuenten con un mínimo de 1.500 representantes y no estén federados o confederados con organizaciones sindicales de ámbito estatal» «hayan obtenido, en un
    ámbito territorial y funcional específico, el 10 por 100 o más de delegados de personal y miembros de comité de empresa» -/
structure Audience where
  stateShareBps : BasisPoints
  regionShareBps : BasisPoints
  regionRepresentatives : Nat
  federatedWithStateUnion : Bool
  fieldShareBps : BasisPoints
  affiliatedToMostRepresentativeOfState : Bool

def Audience.standing (a : Audience) : Standing :=
  if 1000 ≤ a.stateShareBps ∨ a.affiliatedToMostRepresentativeOfState then .mostRepresentativeState
  else if 1500 ≤ a.regionShareBps ∧ 1500 ≤ a.regionRepresentatives ∧ a.federatedWithStateUnion = false then .mostRepresentativeRegion
  else if 1000 ≤ a.fieldShareBps then .sufficientInItsField
  else .ordinary

/-- Affiliation carries the rank down whatever the affiliate's own results are: a branch without one elected delegate is most representative.
    [LO:1985:11 art. 6] «Los sindicatos o entes sindicales, afiliados, federados o confederados a una organización sindical de ámbito estatal que tenga la consideración de más representativa» -/
theorem rank_by_affiliation (r n f : Nat) (b : Bool) : (Audience.mk 0 r n b f true).standing = .mostRepresentativeState := by simp [Audience.standing]

/-- Union delegates of one union section in a firm or centre; an agreement can raise the number. `none`: the act gives no right to one.
    [LO:1985:11 art. 10] «En las empresas o, en su caso, en los centros de trabajo que ocupen a más de 250 trabajadores, cualquiera que sea la clase de su contrato» «sindicatos con presencia en los
    comités de empresa» «De 250 a 750 trabajadores: Uno. De 751 a 2.000 trabajadores: Dos. De 2.001 a 5.000 trabajadores: Tres. De 5.001 en adelante: Cuatro. Las Secciones Sindicales de aquellos
    sindicatos que no hayan obtenido el 10 por 100 de los votos estarán representadas por un solo delegado sindical.» -/
def unionDelegates (workers : Nat) (inCommittee tenPercentOfVotes : Bool) : Option Nat :=
  if workers ≤ 250 ∨ inCommittee = false then none
  else some (if tenPercentOfVotes = false then 1 else if workers ≤ 750 then 1 else if workers ≤ 2000 then 2 else if workers ≤ 5000 then 3 else 4)

/-- FINDING: the scale begins at 250 workers, but the right only above 250. With exactly 250 the scale gives a delegate that the first paragraph refuses. -/
theorem two_hundred_and_fifty : unionDelegates 250 true true = none ∧ unionDelegates 251 true true = some 1 := by decide

/-- The ten per cent matters only in firms above 750 workers. -/
theorem ten_percent_matters_above_750 (w : Nat) (h : w ≤ 750) : unionDelegates w true true = unionDelegates w true false := by
  unfold unionDelegates; repeat' split
  all_goals first | rfl | (simp_all; done) | omega

/-- A union delegate outside the committee has the guarantees of its members.
    [LO:1985:11 art. 10] «en el supuesto de que no formen parte del comité de empresa, tendrán las mismas garantías que las establecidas legalmente para los miembros de los comités de empresa»
    «Ser oídos por la empresa previamente a la adopción de medidas de carácter colectivo que afecten a los trabajadores en general y a los afiliados a su sindicato en particular, y especialmente
    en los despidos y sanciones de estos últimos.» -/
def unionHearingNeeded (workerIsMember unionHasDelegate dismissalOrSanction : Bool) : Bool := workerIsMember && unionHasDelegate && dismissalOrSanction

/-- A room of its own for a section, in centres above 250 workers.
    [LO:1985:11 art. 8] «A la utilización de un local adecuado en el que puedan desarrollar sus actividades en aquellas empresas o centros de trabajo con más de 250 trabajadores.» -/
def ownRoom (workers : Nat) (mostRepresentativeOrElected : Bool) : Bool := decide (250 < workers) && mostRepresentativeOrElected

/-- What an employer, a clause or a pact may not do.
    [LO:1985:11 art. 12] «Serán nulos y sin efecto los preceptos reglamentarios, las cláusulas de los convenios colectivos, los pactos individuales y las decisiones unilaterales del empresario que
    contengan o supongan cualquier tipo de discriminación en el empleo o en las condiciones de trabajo, sean favorables o adversas, por razón de la adhesión o no a un sindicato»
    [LO:1985:11 art. 13] «los actos de injerencia consistentes en fomentar la constitución de sindicatos dominados o controlados por un empleador»
    [LO:1985:11 art. 2] «no pudiendo nadie ser obligado a afiliarse a un sindicato» -/
inductive Measure where
  | rewardsNonMembers | rewardsMembers | punishesMembers | employerFundsUnionToControlIt | obligesToJoin | neutral
  deriving DecidableEq, Repr
def Measure.isVoid : Measure → Bool
  | .neutral => false
  | _ => true

/-- An advantage for members is as void as one for the others. -/
theorem favourable_discrimination_is_void_too : Measure.rewardsMembers.isVoid = true ∧ Measure.rewardsNonMembers.isVoid = true := by decide

/-- Money for unions out of the wage.
    [LO:1985:11 art. 11] «En todo caso, se respetará la voluntad individual del trabajador, que deberá expresarse por escrito» «a solicitud del sindicato del trabajador afiliado y previa conformidad,
    siempre, de éste» -/
inductive Deduction where
  | negotiationFee (agreementProvides workerAgreedInWriting : Bool)
  | membershipFee (unionAsks workerAgrees : Bool)
  deriving DecidableEq, Repr
def Deduction.allowed : Deduction → Bool
  | .negotiationFee a w => a && w
  | .membershipFee u w => u && w

/-- Relief in court.
    [LO:1985:11 art. 15] «decretará el cese inmediato del comportamiento antisindical, así como la reparación consiguiente de sus consecuencias ilícitas» -/
inductive Relief where
  | stop | repair | fileToProsecutor
  deriving DecidableEq, Repr
def relief (violationProved : Bool) : List Relief := if violationProved then [.stop, .repair, .fileToProsecutor] else []

/-! ## Worked cases -/

example : body 10 false = none ∧ body 11 false = some (.personnelDelegates 1) ∧ body 31 false = some (.personnelDelegates 3) ∧ body 50 false = some (.committee 5) := by decide
example : committeeSize 1001 = 23 ∧ committeeSize 2000 = 23 ∧ committeeSize 2001 = 25 := by decide
example : counted 40 3 2 850 6 = 50 ∧ counted 40 3 2 850 3 = 48 := by decide
/-- 200 valid votes, 20 of them blank, 9 for a list below five per cent: the thirteen seats are shared on the other 171. -/
example : shareSeats [100, 71, 9] 200 13 = some [8, 5, 0] := by decide
example : startValid ⟨2026, 1, 31⟩ ⟨2026, 2, 28⟩ = true ∧ startValid ⟨2026, 1, 31⟩ ⟨2026, 5, 1⟩ = false := by decide
example : protectedOn ⟨2026, 6, 1⟩ true (some (.expired ⟨2025, 6, 1⟩)) = true ∧ protectedOn ⟨2026, 6, 2⟩ true (some (.expired ⟨2025, 6, 1⟩)) = false := by decide
example : jointCommittee [20, 30] = true ∧ jointCommittee [20, 29] = false := by decide

end SpanishLaw.Labour.UnionRights
