import SpanishLaw.Business.Cooperatives

/-!
# Cooperatives: council, president, interveners, committees, equality of members

Who can sit in the governing council (*Consejo Rector*), who cannot, how it is chosen, meets and votes, whom it binds; the interveners (*Intervención*), who check the accounts and since 10 April 2026 are optional; pay, liability, the appeals committee, the equality commission and the equality plan.
Only for cooperatives under the state act (`Cooperatives.stateActGoverns`); the others have the act of their community. Size of the council, the seat for the works council, removal, challenge of its resolutions and acts in a conflict of interests are in `Business/Cooperatives`; capital and contributions (arts. 45 to 48) in `Business/CooperativeFinance`.

COVERS L:1999:27 12-bis, 19, 32-36, 38-44, 44-bis, 83-bis
COVERS L:2026:1 dt-1
COVERS L:2023:11 da-12
LEFT OUT L:1999:27 32: powers of attorney and issue of bonds
LEFT OUT L:1999:27 34: rules of the election in the statutes, renewal of the council in parts
LEFT OUT L:1999:27 35: who presides when both offices are vacant; removal, in `Cooperatives`
LEFT OUT L:1999:27 36: minutes, and technical conditions of meetings at a distance
LEFT OUT L:1999:27 41: guardians in cooperatives of persons with a mental disability, whose terms are older than the present law on support
LEFT OUT L:1999:27 42: in `Cooperatives`
LEFT OUT L:1999:27 44: procedure before the appeals committee
LEFT OUT L:1999:27 83-bis: contents of the diagnosis and of the plan
LEFT OUT L:2023:11 da-12: contents of the diagnosis and of the plan
-/

namespace SpanishLaw.Business.CooperativeCouncil

open SpanishLaw.Core
open SpanishLaw.Business.Cooperatives (smallestCouncil officeTermAllowed)

/-! ## Who governs -/

/-- Form of the government of a cooperative. -/
inductive Government where
  | council
  | soleManager
  /-- Two managers, joint or each alone. -/
  | twoManagers
  deriving DecidableEq, Repr

/-- Whether this form is open. `allMembers`: every manager is a member. No non-member expert can be sole manager.
    [L:1999:27 art. 32] «No obstante, en aquellas cooperativas cuyo número de personas socias sea inferior a diez, los estatutos podrán establecer la existencia de una persona administradora única o dos personas administradoras mancomunadas o solidarias, que ostenten todas ellas la condición de persona socia» -/
def Government.allowed (g : Government) (members : Nat) (inStatutes allMembers : Bool) : Bool :=
  match g with
  | .council => true
  | .soleManager | .twoManagers => decide (members < 10) && inStatutes && allMembers

/-- Whether an act done for the cooperative under the powers of the council binds it towards an outsider. The article says this of the council; the president acts within narrower limits (`Office.represents`). `withinObject`: it has to do with the activities of the object of the cooperative; `limitedByStatutes`: the statutes do not allow it without more.
    [L:1999:27 art. 32] «En todo caso, las facultades representativas del Consejo Rector se extienden a todos los actos relacionados con las actividades que integren el objeto social de la cooperativa, sin que surtan efectos frente a terceras personas las limitaciones que en cuanto a ellas pudieran contener los estatutos.»
    `none`: an act outside the object; what becomes of it this article does not say. -/
def bindsTowardsOutsiders (withinObject _limitedByStatutes : Bool) : Option Bool := if withinObject then some true else none

/-- Who represents the cooperative in law: the president, and the vice-president where he stands in for him; both are also those of the cooperative.
    [L:1999:27 art. 32] «La persona titular de la presidencia del Consejo Rector y, en su caso, la de la vicepresidencia, que será también la de la cooperativa, ostentarán la representación legal de esta, dentro del ámbito de facultades que les atribuyan los estatutos y de las concretas que resulten de los acuerdos de la Asamblea General o del Consejo Rector para su ejecución»
    [L:1999:27 art. 35] «Vacante el cargo de Presidente y en tanto no se proceda a elegir un sustituto, sus funciones serán asumidas por el Vicepresidente, sin perjuicio de las sustituciones que procedan en casos de imposibilidad o contraposición de intereses.» `presidencyVacant` below holds for these last cases too. -/
inductive Office where
  | president | vicePresident | secretary
  /-- A seat without office (*vocal*). -/
  | ordinarySeat
  deriving DecidableEq, Repr

def Office.represents (o : Office) (presidencyVacant : Bool) : Bool :=
  match o with
  | .president => true
  | .vicePresident => presidencyVacant
  | _ => false

/-! ## Who can sit in the council -/

/-- Whether the statutes may keep this office for a group of members, as those of one trade, region or sex. `objectiveGroup`: the group is marked out objectively.
    [L:1999:27 art. 33] «en ningún caso podrán establecer reserva de los cargos de presidencia, vicepresidencia o secretaría. No obstante, las cooperativas, si lo prevén los estatutos, podrán reservar puestos de vocalías o consejerías del Consejo Rector para su designación de entre colectivos de personas socias, determinados objetivamente.» -/
def Office.mayBeReserved (o : Office) (objectiveGroup : Bool) : Bool := o == .ordinarySeat && objectiveGroup

/-- Kinds of councillor. -/
inductive Councillor where
  /-- In a cooperative of the second degree also a member of a cooperative that belongs to it. -/
  | member
  /-- Qualified person from outside, where the statutes allow such. -/
  | expert
  /-- Sent by the works council. -/
  | workersSeat
  deriving DecidableEq, Repr

/-- Whether such a councillor may hold this office. `none`: the councillor of the workers in an office; the act calls him an ordinary member and says no more.
    [L:1999:27 art. 34] «que en ningún caso podrán ser nombrados Presidente ni Vicepresidente» «serán elegidos, de entre sus miembros, por el Consejo Rector o por la Asamblea según previsión estatutaria»
    [L:1999:27 art. 33] «uno de ellos formará parte del Consejo Rector como persona miembro vocal» So an expert can be secretary. -/
def Councillor.mayHold (c : Councillor) (o : Office) : Option Bool :=
  match c, o with
  | _, .ordinarySeat | .member, _ => some true
  | .expert, o => some (o == .secretary)
  | .workersSeat, _ => none

/-- Whether a council so made is lawful. `allowed`: the statutes let experts in. For the number see `smallestCouncil`; with three members the council has two seats, no more and no less: [L:1999:27 art. 33] «Cuando la cooperativa tenga tres personas socias, el Consejo Rector estará formado por dos personas miembros, no existiendo el cargo de la vicepresidencia.»
    [L:1999:27 art. 34] «Los Estatutos podrán admitir el nombramiento como consejeros de personas cualificadas y expertas que no ostenten la condición de socios, en número que no exceda de un tercio del total» «Salvo en tal supuesto y el previsto en el artículo anterior, tan sólo podrán ser elegidos como consejeros quienes ostenten la condición de socios de la cooperativa.» -/
def compositionLawful (cooperativeMembers : Nat) (council : List Councillor) (allowed : Bool) : Bool :=
  let experts := council.countP (· == .expert)
  decide (smallestCouncil cooperativeMembers false ≤ council.length) && (cooperativeMembers != 3 || council.length == 2) && (experts == 0 || (allowed && decide (3 * experts ≤ council.length)))

/-- One expert in a council of three is the most, two in five are too many; none may preside. The presidency can never be kept for one group, an ordinary seat can. -/
theorem experts_and_reserved_seats :
    compositionLawful 40 [.member, .member, .expert] true = true ∧ compositionLawful 40 [.member, .member, .member, .expert, .expert] true = false ∧ compositionLawful 40 [.member, .member, .expert] false = false ∧
    Councillor.expert.mayHold .president = some false ∧ Councillor.expert.mayHold .secretary = some true ∧ Office.president.mayBeReserved true = false ∧ Office.ordinarySeat.mayBeReserved true = true ∧ Office.ordinarySeat.mayBeReserved false = false := by decide

/-- Three members: two of them in the council, not all three, and no expert. -/
theorem council_of_a_cooperative_of_three :
    compositionLawful 3 [.member, .member] false = true ∧ compositionLawful 3 [.member, .member, .member] false = false ∧ compositionLawful 3 [.member, .expert] true = false ∧ compositionLawful 4 [.member, .member] false = false := by decide

/-- A candidature: secret vote of the assembly, most votes win. A list handed in late is void, and those whose own seats are at stake do not judge it. [L:1999:27 art. 34] «serán elegidos por la Asamblea General en votación secreta y por el mayor número de votos» «En todo caso, ni serán válidas las candidaturas presentadas fuera del plazo que señale la autorregulación correspondiente ni los consejeros sometidos a renovación podrán decidir sobre la validez de las candidaturas.» -/
def candidatureValid (inTime : Bool) : Bool := inTime

/-- Whether somebody holds the office on `today`. `accepted`: the day of his acceptance; `termEnds`: end of his time; `successorAccepted`: the day on which a successor accepted; `removedOrResigned`: the day on which he was removed, or his resignation accepted.
    [L:1999:27 art. 34] «El nombramiento de los consejeros surtirá efecto desde el momento de su aceptación»
    [L:1999:27 art. 35] «Los consejeros que hubieran agotado el plazo para el cual fueron elegidos, continuarán ostentando sus cargos hasta el momento en que se produzca la aceptación de los que les sustituyan.» «La renuncia de los consejeros podrá ser aceptada por el Consejo Rector o por la Asamblea General.»
    The end of the term alone changes nothing, and is therefore no input of the result. -/
def holdsOffice (accepted : Option Date) (_termEnds : Date) (successorAccepted removedOrResigned : Option Date) (today : Date) : Bool :=
  let ended (d : Option Date) : Bool := match d with | some x => decide (x ≤ today) | none => false
  ended accepted && !ended successorAccepted && !ended removedOrResigned

/-- A council elected for four years in 2022 whose assembly forgot to elect again still governs in 2027. -/
theorem old_council_goes_on : holdsOffice (some ⟨2022, 5, 10⟩) ⟨2026, 5, 10⟩ none none ⟨2027, 1, 11⟩ = true ∧ holdsOffice (some ⟨2022, 5, 10⟩) ⟨2026, 5, 10⟩ (some ⟨2026, 6, 1⟩) none ⟨2027, 1, 11⟩ = false ∧ officeTermAllowed 4 = true := by decide

/-- Last day to file the appointment with the register of cooperatives. [L:1999:27 art. 34] «deberá ser presentado a inscripción en el Registro de Sociedades Cooperativas, en el plazo de un mes» Reading adopted: from the acceptance, from which the appointment has effect. -/
def appointmentFiledBy (p : Place) (accepted : Date) : Date := adminExpiry p accepted (.months 1)

/-- Both offices of president and vice-president, elected by the assembly, are vacant, or too few councillors are left to meet: the assembly must be called within fifteen days, by the councillors who are left whatever their number.
    [L:1999:27 art. 35] «La Asamblea General, en un plazo máximo de quince días, deberá ser convocada a los efectos de cubrir las vacantes que se hubieran producido. Esta convocatoria podrá acordarla el Consejo Rector aunque no concurran el número de miembros que exige el artículo siguiente.» -/
def callForVacanciesBy (vacant : Date) : Date := civilExpiry vacant (.days 15)

/-! ### Who cannot be councillor or intervener -/

/-- What stands against a person. -/
inductive Bar where
  /-- Office or service with an administration, with tasks on cooperatives. `sentByIt`: he sits for that public body. -/
  | publicOffice (sentByIt : Bool)
  /-- Business that competes with the cooperative or completes it. `assemblyAllowed`: leave of the assembly for this case. -/
  | competingBusiness (assemblyAllowed : Bool)
  /-- Declared incapable by a judgment, within its limits. -/
  | incapable
  /-- Disqualified in an insolvency and the time still runs; barred from public employment; barred by his office from business. -/
  | disqualified
  /-- Punished twice or more, as member of such an organ, for grave or very grave breaches of the law of cooperatives; `lastFinal`: the day on which the last penalty became final. -/
  | punishedTwice (lastFinal : Date)
  /-- Sits already in this number of first-degree cooperatives as councillor, intervener or member of an appeals committee. -/
  | officesElsewhere (n : Nat)
  /-- Is, or is the spouse or a relative to the second degree of, a member of another of the three organs of this cooperative. `noMemberFree`: there is no member of the cooperative to whom such a tie does not apply. -/
  | otherOrgan (himself noMemberFree : Bool)
  /-- An unmarried partner of a member of another organ; the text speaks of the spouse. -/
  | partnerOfOtherOrgan
  deriving DecidableEq, Repr

/-- Whether it bars him on `today`.
    [L:1999:27 art. 41] «salvo que lo sean en representación, precisamente, del ente público en el que presten sus servicios» «salvo que medie autorización expresa de la Asamblea General, en cada caso» «mientras no haya concluido el período de inhabilitación fijado en la sentencia de calificación del concurso» «hubieran sido sancionados, al menos dos veces, por la comisión de faltas graves o muy graves por conculcar la legislación cooperativa. Esta prohibición se extenderá a un período de tiempo de cinco años, a contar desde la firmeza de la última sanción.»
    [L:1999:27 art. 41] «Son incompatibles entre sí, los cargos de miembros del Consejo Rector, interventor e integrantes del Comité de Recursos. Dicha incompatibilidad alcanzará también al cónyuge y parientes de los expresados cargos hasta el segundo grado de consanguinidad o de afinidad.» «no desplegarán su eficacia, cuando el número de socios de la cooperativa, en el momento de elección del órgano correspondiente, sea tal, que no existan socios en los que no concurran dichas causas» «Ninguno de los cargos anteriores podrá ejercerse simultáneamente en más de tres sociedades cooperativas de primer grado.» -/
def Bar.bars (b : Bar) (today : Date) : Bool :=
  match b with
  | .publicOffice sentByIt => !sentByIt
  | .competingBusiness allowed => !allowed
  | .incapable | .disqualified => true
  | .punishedTwice lastFinal => decide (today ≤ civilExpiry lastFinal (.years 5))
  | .officesElsewhere n => decide (3 ≤ n)
  | .otherOrgan himself noMemberFree => himself || !noMemberFree
  | .partnerOfOtherOrgan => false

/-- Who has a barred seat is removed at once if any member asks; who was elected to a second office that does not go with the first has five days to choose, else the second appointment is void. Last day to choose:
    [L:1999:27 art. 41] «será inmediatamente destituido a petición de cualquier socio, sin perjuicio de la responsabilidad en que pueda incurrir por su conducta desleal» «el afectado deberá optar por uno de ellos en el plazo de cinco días desde la elección para el segundo cargo y, si no lo hiciere, será nula la segunda designación» -/
def chooseOfficeBy (secondElection : Date) : Date := civilExpiry secondElection (.days 5)

/-- The wife of a councillor cannot be intervener in a cooperative of forty; she can where every member is so tied. The partner without marriage is not named. -/
theorem family_in_the_organs :
    (Bar.otherOrgan false false).bars ⟨2026, 5, 4⟩ = true ∧ (Bar.otherOrgan false true).bars ⟨2026, 5, 4⟩ = false ∧ (Bar.otherOrgan true true).bars ⟨2026, 5, 4⟩ = true ∧ Bar.partnerOfOtherOrgan.bars ⟨2026, 5, 4⟩ = false ∧
    (Bar.officesElsewhere 3).bars ⟨2026, 5, 4⟩ = true ∧ (Bar.officesElsewhere 2).bars ⟨2026, 5, 4⟩ = false := by decide

/-! ## Meetings of the council -/

/-- A vote in the council. -/
structure CouncilVote where
  seats : Nat
  /-- Present in person; at a distance too, if the statutes allow it. Nobody is there by proxy. -/
  present : Nat
  inFavour : Nat
  against : Nat
  /-- How the president voted: `none` if he abstained or is not there. -/
  presidentInFavour : Option Bool
  called : Bool
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 36] «Los consejeros no podrán hacerse representar.» «previa convocatoria, quedará válidamente constituido cuando concurran personalmente a la reunión más de la mitad de sus componentes» -/
def CouncilVote.quorum (v : CouncilVote) : Bool := v.called && decide (v.seats < 2 * v.present)

/-- [L:1999:27 art. 36] «Los acuerdos se adoptarán por más de la mitad de los votos válidamente expresados. Cada consejero tendrá un voto. El voto del Presidente dirimirá los empates.» Reading adopted: abstentions are no votes expressed. -/
def CouncilVote.adopted (v : CouncilVote) : Bool :=
  v.quorum && (decide (v.against < v.inFavour) || (v.inFavour == v.against && v.presidentInFavour == some true))

/-- Whether a councillor may take part from afar. [L:1999:27 art. 32] «Cuando los estatutos así lo prevean, las reuniones del Consejo Rector se podrán realizar, íntegra o parcialmente, mediante la utilización de medios telemáticos y/o digitales.» -/
def fromAfarAllowed (inStatutes : Bool) : Bool := inStatutes

/-- Nothing is resolved without more than half of the councillors, whatever the votes. -/
theorem no_quorum_no_resolution (v : CouncilVote) (h : 2 * v.present ≤ v.seats) : v.adopted = false := by
  have : ¬ v.seats < 2 * v.present := by omega
  simp [CouncilVote.adopted, CouncilVote.quorum, this]

/-- Seven seats, four present, two for and two against with the president for: adopted. Three present: no meeting. -/
theorem council_vote_example :
    (CouncilVote.mk 7 4 2 2 (some true) true).adopted = true ∧ (CouncilVote.mk 7 4 2 2 (some false) true).adopted = false ∧ (CouncilVote.mk 7 3 3 0 (some true) true).adopted = false ∧
    (CouncilVote.mk 7 4 1 0 none true).adopted = true := by decide

/-- FINDING: a cooperative of three members has a council of two, both must be there, and the vote of the president breaks the tie: he always wins and the other councillor never decides anything. -/
theorem in_a_council_of_two_the_president_rules (v : CouncilVote) (seats : v.seats = 2) (both : v.present = 2) (all : v.inFavour + v.against = 2) (c : v.called = true)
    (yes : v.presidentInFavour = some true) (h : 1 ≤ v.inFavour) : smallestCouncil 3 false = 2 ∧ v.adopted = true := by
  refine ⟨by decide, ?_⟩
  by_cases e : v.inFavour = v.against
  · simp [CouncilVote.adopted, CouncilVote.quorum, seats, both, c, yes, e]
  · have : v.against < v.inFavour := by omega
    simp [CouncilVote.adopted, CouncilVote.quorum, seats, both, c, this]

/-- The other half: with both votes given and that of the president against, nothing is adopted. -/
theorem nor_anything_against_him (v : CouncilVote) (all : v.inFavour + v.against = 2) (no : v.presidentInFavour = some false) (h : 1 ≤ v.against) : v.adopted = false := by
  have : ¬ v.against < v.inFavour := by omega
  simp [CouncilVote.adopted, no, this]

/-! ## Interveners -/

/-- The interveners that the statutes provide for. -/
structure Interveners where
  number : Nat
  /-- From outside, independent. -/
  experts : Nat
  termYears : Nat
  secretVoteOfAssembly : Bool
  deriving DecidableEq, Repr

/-- Whether they are lawful beside a council of `councillors`. Since 10 April 2026 a cooperative need not have any: `none` in the statutes is lawful.
    [L:1999:27 art. 38] «La existencia del órgano social de intervención tendrá naturaleza voluntaria en las cooperativas sujetas al ámbito de la presente ley.» «que no podrá ser superior al de consejeros» «fijarán la duración de su mandato de entre tres y seis años, pudiendo ser reelegidos» «Un tercio de las personas interventoras podrá ser designado entre personas expertas independientes.» «serán elegidas por la Asamblea General, en votación secreta, por el mayor número de votos» -/
def interveningLawful (i : Option Interveners) (councillors : Nat) : Bool :=
  match i with
  | none => true
  | some i => decide (1 ≤ i.number) && decide (i.number ≤ councillors) && decide (3 * i.experts ≤ i.number) && officeTermAllowed i.termYears && i.secretVoteOfAssembly

/-- Three interveners beside a council of three, one of them an expert: lawful. An only intervener must be a member. -/
theorem interveners_example :
    interveningLawful (some ⟨3, 1, 4, true⟩) 3 = true ∧ interveningLawful (some ⟨1, 1, 4, true⟩) 3 = false ∧ interveningLawful (some ⟨4, 0, 4, true⟩) 3 = false ∧ interveningLawful none 3 = true := by decide

/-- Who checks the yearly accounts before the assembly votes on them. -/
inductive AccountsCheck where
  | auditors | interveners
  /-- Nobody that the act names. -/
  | nobody
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 39] «deberán ser censurados por el interventor o interventores, salvo que la cooperativa esté sujeta a la auditoría de cuentas a que se refiere el artículo 62 de esta Ley» -/
def accountsCheckedBy (auditDue hasInterveners : Bool) : AccountsCheck := if auditDue then .auditors else if hasInterveners then .interveners else .nobody

/-- FINDING: since April 2026 the interveners are optional (art. 38), but art. 19 still names the *Intervención* among the organs that a cooperative has, before those that it may have, and art. 39 still says that the accounts of a cooperative without audit must be checked by them. In a small cooperative that gives them up nobody checks the accounts, and the text does not say whether the assembly may then approve them. -/
theorem nobody_checks_the_accounts : interveningLawful none 3 = true ∧ accountsCheckedBy false false = .nobody ∧ accountsCheckedBy false true = .interveners := ⟨rfl, rfl, rfl⟩

/-- Last day for the report of the interveners. [L:1999:27 art. 39] «en el plazo máximo de un mes desde que se entreguen las cuentas a tal fin» -/
def reportBy (accountsHandedOver : Date) : Date := civilExpiry accountsHandedOver (.months 1)

/-- Whether the assembly that votes on the accounts may be called: once the report is there or its time has run out. Where the accounts go to the auditors, or there are no interveners, this article sets no such bar. [L:1999:27 art. 39] «En tanto no se haya emitido el informe o transcurrido el plazo para hacerlo, no podrá ser convocada la Asamblea General a cuya aprobación deban someterse las cuentas.» -/
def accountsAssemblyMayBeCalled (handedOver : Date) (report : Option Date) (today : Date) : Bool :=
  decide (reportBy handedOver < today) || match report with | some r => decide (r ≤ today) | none => false

theorem report_example :
    accountsAssemblyMayBeCalled ⟨2026, 3, 31⟩ none ⟨2026, 4, 30⟩ = false ∧ accountsAssemblyMayBeCalled ⟨2026, 3, 31⟩ none ⟨2026, 5, 1⟩ = true ∧ accountsAssemblyMayBeCalled ⟨2026, 3, 31⟩ (some ⟨2026, 4, 10⟩) ⟨2026, 4, 10⟩ = true := by decide

/-! ## Pay and liability -/

/-- Who may be paid for the office. -/
inductive Holder where
  | memberCouncillor | outsideCouncillor | memberIntervener | outsideIntervener
  /-- Member of the appeals committee; `rapporteur`: he prepares the cases. -/
  | appealsCommittee (rapporteur : Bool)
  deriving DecidableEq, Repr

/-- Whether the statutes may give him a pay. Expenses are always made good.
    [L:1999:27 art. 40] «Los Estatutos podrán prever que los consejeros y los interventores no socios perciban retribuciones, en cuyo caso deberán establecer el sistema y los criterios para fijarlas por la Asamblea, debiendo figurar todo ello en la memoria anual. En cualquier caso, los consejeros y los interventores serán compensados de los gastos que les origine su función.»
    [L:1999:27 art. 44] «la posibilidad de retribución sólo podrán establecerla los Estatutos para los miembros de dicho Comité que actúen como ponentes»
    `none`: a councillor who is a member, see below. Pay for work done as a working member is another matter. -/
def Holder.mayBePaid : Holder → Option Bool
  | .memberCouncillor => none
  | .outsideCouncillor | .outsideIntervener => some true
  | .memberIntervener => some false
  | .appealsCommittee rapporteur => some rapporteur

/-- The two readings for a councillor who is a member: with the words on non-members for the interveners only, and for both. -/
def payReadingWide : Holder → Bool
  | .memberCouncillor => true
  | h => h.mayBePaid.getD false
def payReadingNarrow (h : Holder) : Bool := h.mayBePaid.getD false

/-- FINDING: the last words of [L:1999:27 art. 40] «los consejeros y los interventores no socios» can be read with the interveners only, and then any councillor can be paid, or with both, and then no member can. For the most common case, a president who is a member, the article has no single answer. -/
theorem pay_of_members_two_readings (h : Holder) : payReadingWide h ≠ payReadingNarrow h ↔ h = .memberCouncillor := by
  cases h <;> simp [payReadingWide, payReadingNarrow, Holder.mayBePaid]

/-- Whether an intervener answers for the whole harm together with the others. Councillors do, as directors of a company limited by shares; interveners answer each for himself.
    [L:1999:27 art. 43] «se regirá por lo dispuesto para los administradores de las sociedades anónimas, si bien, los interventores no tendrán responsabilidad solidaria» -/
def answersForAll (intervener : Bool) : Bool := !intervener

/-- Whether the assembly decides to sue: more votes for than against; it need not be on the agenda. [L:1999:27 art. 43] «requerirá mayoría ordinaria, que podrá ser adoptado aunque no figure en el orden del día» -/
def actionDecided (inFavour against : Nat) : Bool := decide (against < inFavour)

/-- Whether the assembly may settle or give up the action. `opposing` votes of `all`. [L:1999:27 art. 43] «siempre que no se opusieren a ello socios que ostenten el cinco por ciento de los votos sociales de la cooperativa» -/
def waiverPossible (opposing all : Nat) : Bool := decide (20 * opposing < all)

theorem five_per_cent_stop_a_waiver : waiverPossible 5 100 = false ∧ waiverPossible 4 100 = true := by decide

/-! ## Committees -/

/-- Appeals committee, where the statutes create it: at least three members of the cooperative, elected by the assembly in a secret vote. [L:1999:27 art. 44] «estará integrado por, al menos, tres miembros elegidos de entre los socios por la Asamblea General en votación secreta» -/
def appealsCommitteeLawful (inStatutes : Bool) (size : Nat) (allMembers secretVote : Bool) : Bool := inStatutes && decide (3 ≤ size) && allMembers && secretVote

/-- Its decision on a penalty: secret, and no casting vote, so that a tie does not confirm the penalty. [L:1999:27 art. 44] «Sus acuerdos, cuando recaigan sobre materia disciplinaria, se adoptarán mediante votación secreta y sin voto de calidad.» «serán inmediatamente ejecutivos y definitivos, pudiendo ser impugnados conforme a lo establecido en la presente Ley como si hubiesen sido adoptados por la Asamblea General» -/
def appealsDecisionAdopted (inFavour against : Nat) : Bool := decide (against < inFavour)

/-- Whether an equality commission can be set up: from fifty members, below by decision of the council. No cooperative must.
    [L:1999:27 art. 44-bis] «Las sociedades cooperativas que cuenten con un número de cincuenta o más personas socias o, en aquellas que no lleguen a tal número, si así lo acuerda el Consejo Rector, podrán constituir una Comisión de Igualdad» -/
def equalityCommissionOpen (members : Nat) (councilAgrees : Bool) : Bool := decide (50 ≤ members) || councilAgrees

/-- Whether its make-up is lawful: working members outside the council, an odd number, three at least, four years and one extension, which the assembly must grant. Beside them sits one councillor with a voice and no vote.
    [L:1999:27 art. 44-bis] «Como mínimo, estará conformada por tres personas socias, siendo siempre un número impar, elegidas por la Asamblea General entre todas las personas socias trabajadoras o de trabajo que no formen parte del Consejo Rector, por un periodo de cuatro años de mandato, que únicamente podrá prorrogarse por una vez, de acordarlo aquella.» «una persona miembro del Consejo Rector de la cooperativa, con voz, pero sin voto» -/
def equalityCommissionLawful (votingMembers : Nat) (allWorkingMembers noneInCouncil : Bool) (yearsServed : Nat) : Bool :=
  decide (3 ≤ votingMembers) && votingMembers % 2 == 1 && allWorkingMembers && noneInCouncil && decide (yearsServed ≤ 8)

/-- With fewer than fifty members the council itself may do its work. [L:1999:27 art. 44-bis] «Cuando el número de personas socias fuera menor a cincuenta, el Consejo Rector podrá asumir las competencias atribuidas en este artículo a la Comisión de Igualdad.» -/
def councilMayTakeOver (members : Nat) : Bool := decide (members < 50)

/-- FINDING: a commission needs working members, those who work in the cooperative as members. A consumers' or housing cooperative with thousands of members and none who works there may set up a commission but has nobody to elect to it. -/
theorem commission_without_candidates (n : Nat) : equalityCommissionOpen 5000 false = true ∧ equalityCommissionLawful n false true 0 = false := by simp [equalityCommissionOpen, equalityCommissionLawful]

/-! ## Equality of members -/

/-- Why a rule or a decision treats one member otherwise than another. -/
inductive Difference where
  /-- By the use of the cooperative or the class of member, as the act or the statutes allow (contributions, votes in proportion, returns). -/
  | byActivityOrClass
  /-- Help to join for persons of an age, a sex or in a situation that brings discrimination: the payment of the contribution put off or spread. -/
  | easierEntry
  /-- By sex, age, origin and the like, against the member. -/
  | discriminatory
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 12-bis] «Las cooperativas garantizarán la igualdad de trato y de oportunidades entre las personas socias en su actividad societaria y empresarial.»
    [L:1999:27 art. 46] «podrá ser diferente para las distintas clases de personas socias o para cada persona socia en proporción al compromiso o uso potencial que cada uno de ellos asuma de la actividad cooperativizada» «puedan aplazar temporalmente el desembolso de la aportación obligatoria hasta un momento posterior o prorratear dicho pago, sin que suponga alteración alguna del deber a realizar la aportación obligatoria mínima»
    The consequence for a resolution against equal treatment is that of any resolution against the act (`Cooperatives.Defect`). -/
def Difference.allowed : Difference → Bool
  | .discriminatory => false
  | _ => true

/-- The equality plan for working members: open to worker cooperatives, not a duty by this act; the plan for employees is a duty of another act. In force when the council has approved it and it is in the public register (before that is open to such plans: `planHasEffects`); at most four years.
    [L:1999:27 art. 83-bis] «Las cooperativas de trabajo asociado podrán proceder a la elaboración e implantación de un plan de igualdad cooperativo, de aplicación exclusiva a sus personas socias trabajadoras» «deberá ser aprobado por el Consejo Rector y será objeto de inscripción obligatoria en registro público previsto a tal fin» «vigencia o duración del plan, que no podrá ser superior a cuatro años»
    [L:1999:27 art. 12-bis] «serán de aplicación a las personas socias de trabajo en el caso de las sociedades cooperativas que cuenten con estas» -/
def equalityPlanEffective (councilApproved registered : Bool) (from_ until_ : Date) : Bool := councilApproved && registered && decide (until_ ≤ from_.addYears 4)

/-- Whether a plan has its effects on `today` although the public register may not take such plans yet: till then a deposit gives them; once the register is open there are three months to enter the plan. `opened`: the day on which the register was opened to them, `none` if it is not.
    [L:2026:1 art. dt-1] «hasta el momento en el que se habilite la posibilidad de registrar los planes de igualdad de las cooperativas de trabajo asociado» «deberá producirse su registro en el plazo de tres meses» «decaerán, para los planes no registrados, los efectos previstos»
    [L:2023:11 art. da-12] «Dicho depósito dotará a tales planes de igualdad de los efectos derivados de los artículos 45 y siguientes de la Ley Orgánica 3/2007»
    Reading adopted: the effects lapse when the three months are over, not on the day on which the register opens. For the approval and the length of the plan see `equalityPlanEffective`. -/
def planHasEffects (p : Place) (deposited : Bool) (opened registered : Option Date) (today : Date) : Bool :=
  (match registered with | some r => decide (r ≤ today) | none => false) ||
  (deposited && match opened with | none => true | some o => decide (today ≤ adminExpiry p o (.months 3)))

/-- A deposited plan has effects while there is no register; if that opens on 1 March 2027, the plan must be in it by 1 June. -/
theorem deposit_until_the_register :
    planHasEffects .plain true none none ⟨2026, 12, 1⟩ = true ∧ planHasEffects .plain false none none ⟨2026, 12, 1⟩ = false ∧ planHasEffects .plain true (some ⟨2027, 3, 1⟩) none ⟨2027, 6, 1⟩ = true ∧
    planHasEffects .plain true (some ⟨2027, 3, 1⟩) none ⟨2027, 6, 2⟩ = false ∧ planHasEffects .plain true (some ⟨2027, 3, 1⟩) (some ⟨2027, 5, 3⟩) ⟨2027, 6, 2⟩ = true := by decide

/-- Parity in the organs is in `Cooperatives.balanced`. [L:1999:27 art. 19] «deberán asegurar la presencia equilibrada de mujeres y hombres entre las personas socias en los órganos de que dispongan» A council with a majority of members' groups by seats may still not keep the presidency for a man or a woman. -/
theorem presidency_never_by_quota (b : Bool) : Office.president.mayBeReserved b = false ∧ Office.secretary.mayBeReserved b = false := ⟨rfl, rfl⟩

end SpanishLaw.Business.CooperativeCouncil
