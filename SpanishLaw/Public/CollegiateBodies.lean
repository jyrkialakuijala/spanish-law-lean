import SpanishLaw.Core.Terms

/-!
# Collegiate bodies of the administration: call, quorum, vote, minutes

Ley 40/2015, articles 15-22. Articles 15 to 18 bind every administration, 19 to 22 only that of the State and its entities. Bodies of towns and provinces have the rules of the act on local government; companies and associations theirs.

COVERS L:2015:40 15-22, df-14
LEFT OUT L:2015:40 15: bodies with social partners complete their own rules; publication
LEFT OUT L:2015:40 17: technical means of a remote session; certificates
LEFT OUT L:2015:40 19: who replaces the president and the members; tasks
LEFT OUT L:2015:40 20: what the founding rule must contain
LEFT OUT L:2015:40 21: members from other administrations and from social organizations
LEFT OUT L:2015:40 df-14: titles of competence
-/

namespace SpanishLaw.Public.CollegiateBodies

open SpanishLaw.Core

inductive Owner where
  | state
  /-- A region or another public body outside the State. -/
  | other
  deriving DecidableEq, Repr

/-- Whether articles 19 to 22 apply. [L:2015:40 art. df-14] «No tiene carácter básico y se aplica exclusivamente a la Administración General del Estado y al sector público estatal lo previsto en: a) La subsección 2.ª referida a los órganos colegiados de la Administración General del Estado» -/
def Owner.stateRules : Owner → Bool
  | .state => true | .other => false

structure Body where
  owner : Owner
  members : Nat
  /-- The secretary may be a member or a civil servant. [L:2015:40 art. 16] «podrá ser un miembro del propio órgano o una persona al servicio de la Administración Pública correspondiente» -/
  secretaryIsMember : Bool
  /-- Social organizations or several administrations sit in it: the body may set rules of its own.
      [L:2015:40 art. 15] «podrán establecer o completar sus propias normas de funcionamiento» -/
  mixed : Bool
  /-- Its own rules give the president a casting vote. -/
  ownRulesCastingVote : Bool
  deriving DecidableEq, Repr

/-- Who is there, in person or at a distance. -/
structure Attendance where
  /-- Members, the president (or the substitute) included, and the secretary if a member. -/
  members : Nat
  president : Bool
  secretary : Bool
  /-- In a mixed body: the spokespersons of the administrations and organizations are all present and the president deems that enough. -/
  spokespersonsEnough : Bool
  deriving DecidableEq, Repr

/-- Quorum of the act; a second call can have a smaller one, if the rules of the body say how many (`secondCall`).
    [L:2015:40 art. 17] «se requerirá la asistencia, presencial o a distancia, del Presidente y Secretario o en su caso, de quienes les suplan, y la de la mitad, al menos, de sus miembros» «si asisten los representantes de las Administraciones Públicas y de las organizaciones representativas de intereses sociales miembros del órgano a los que se haya atribuido la condición de portavoces» «Tal régimen
    podrá prever una segunda convocatoria y especificar para ésta el número de miembros necesarios para constituir válidamente el órgano.»
    Reading adopted: president and secretary are needed on a second call too, for only the number of members can be set otherwise. -/
def quorum (b : Body) (a : Attendance) (secondCall : Option Nat) : Bool :=
  (b.mixed && a.spokespersonsEnough) ||
  (a.president && a.secretary && match secondCall with
    | some n => decide (n ≤ a.members)
    | none => decide (b.members ≤ 2 * a.members))

/-- Without the secretary there is no session, however many come. -/
theorem no_secretary_no_session (b : Body) (a : Attendance) (s : Option Nat) (h : a.secretary = false) (m : b.mixed = false) : quorum b a s = false := by simp [quorum, h, m]

/-- Half is enough: four of eight, five of nine. -/
theorem half_is_enough :
    quorum ⟨.state, 8, false, false, false⟩ ⟨4, true, true, false⟩ none = true ∧ quorum ⟨.state, 9, false, false, false⟩ ⟨4, true, true, false⟩ none = false ∧ quorum ⟨.state, 9, false, false, false⟩ ⟨5, true, true, false⟩ none = true := by decide

/-! ## Call -/

/-- First day for the session of a body of the State, with the papers at hand as long before. Reading adopted: working days, as for terms of days in procedure, and the session at the earliest on the second. Elsewhere the rules of the body decide: `none`.
    [L:2015:40 art. 19] «Recibir, con una antelación mínima de dos días, la convocatoria conteniendo el orden del día de las reuniones. La información sobre los temas que figuren en el orden del día estará a disposición de los miembros en igual plazo.» -/
def earliestSession (o : Owner) (p : Place) (received : Date) : Option Date := if o.stateRules then some (adminDaysExpiry p received 2) else none

/-- Received on Friday 6 March 2026: not before Tuesday. -/
theorem call_over_the_weekend : earliestSession .state .plain ⟨2026, 3, 6⟩ = some ⟨2026, 3, 10⟩ := by decide

/-- No call is needed when secretary and all members are together and all want it. [L:2015:40 art. 17] «sin necesidad de convocatoria previa cuando así lo decidan todos sus miembros» -/
def sessionWithoutCall (b : Body) (a : Attendance) (allAgree : Bool) : Bool := decide (a.members = b.members) && a.secretary && allAgree

/-- A matter off the agenda: only with everybody there and a majority for its urgency. [L:2015:40 art. 17] «No podrá ser objeto de deliberación o acuerdo ningún asunto que no figure incluido en el orden del día, salvo que asistan todos los miembros del órgano colegiado y sea declarada la urgencia del asunto por el voto favorable de la mayoría.» -/
def mayDealWith (b : Body) (a : Attendance) (onAgenda : Bool) (votesForUrgency : Nat) : Bool := onAgenda || (decide (a.members = b.members) && decide (a.members < 2 * votesForUrgency))

/-- One absent member keeps a matter off, however urgent. -/
theorem one_absent_blocks (b : Body) (a : Attendance) (v : Nat) (h : a.members < b.members) : mayDealWith b a false v = false := by
  have : a.members ≠ b.members := by omega
  simp [mayDealWith, this]

/-! ## Vote -/

inductive Outcome where
  | adopted | rejected
  /-- A tie that no rule breaks: nothing is adopted. -/
  | tied
  deriving DecidableEq, Repr

/-- Has the president a casting vote? By the act only in the bodies of the State; in mixed ones, and elsewhere, only by their own rules.
    [L:2015:40 art. 19] «Dirimir con su voto los empates, a efectos de adoptar acuerdos, excepto si se trata de los órganos colegiados a que se refiere el artículo 15.2, en los que el voto será dirimente si así lo establecen sus propias normas.» -/
def Body.castingVote (b : Body) : Bool := if b.owner.stateRules && !b.mixed then true else b.ownRulesCastingVote

/-- Reading adopted: more votes for than against; abstentions are not votes. [L:2015:40 art. 17] «Los acuerdos serán adoptados por mayoría de votos.» -/
def Body.vote (b : Body) (yes no : Nat) (presidentVotedYes : Bool) : Outcome :=
  if no < yes then .adopted else if yes < no then .rejected else if b.castingVote then (if presidentVotedYes then .adopted else .rejected) else .tied

/-- On the other reading, a majority of all votes cast with the abstentions, the same count can fail. -/
def adoptedIfAbstentionsCount (yes no abstentions : Nat) : Bool := decide (yes + no + abstentions < 2 * yes)

/-- FINDING: "by majority of votes" does not say whether abstentions count. With three for, two against and two abstaining the decision is adopted on one reading and not on the other. -/
theorem abstentions_open (b : Body) (p : Bool) : b.vote 3 2 p = .adopted ∧ adoptedIfAbstentionsCount 3 2 2 = false := by simp [Body.vote, adoptedIfAbstentionsCount]

/-- FINDING: in a body of the State of three members one vote can decide: the president and one member are a quorum, and the casting vote breaks the tie between them. In a region without a rule of its own the same vote decides nothing. -/
theorem one_vote_decides :
    quorum ⟨.state, 3, false, false, false⟩ ⟨2, true, true, false⟩ none = true ∧ (Body.mk .state 3 false false false).vote 1 1 true = .adopted ∧ (Body.mk .other 3 false false false).vote 1 1 true = .tied := by decide

/-- May a member abstain? In the bodies of the State not those who sit there by office as authorities or staff. [L:2015:40 art. 19] «No podrán abstenerse en las votaciones quienes por su cualidad de autoridades o personal al servicio de las Administraciones Públicas, tengan la condición de miembros natos de órganos colegiados, en virtud del cargo que desempeñan.» -/
def mayAbstain (o : Owner) (memberByOffice : Bool) : Bool := !(o.stateRules && memberByOffice)

/-- With a conflict of interest no member may take part; the sentence quoted is for the bodies of the State, elsewhere those who belong to an administration must abstain by article 23, which does not always make the decision void. [L:2015:40 art. 23] «no implicará, necesariamente, y en todo caso, la invalidez de los actos en que hayan intervenido»
    [L:2015:40 art. 19] «Los miembros del órgano colegiado no podrán ejercer estas funciones cuando concurra conflicto de interés.»
    The secretary votes only as a member: «con voz pero sin voto, y con voz y voto si la Secretaría del órgano la ostenta un miembro del mismo» -/
def maySecretaryVote (b : Body) (conflict : Bool) : Bool := b.secretaryIsMember && !conflict

/-- Free of liability for a decision: who voted against or abstained. [L:2015:40 art. 17] «Cuando los miembros del órgano voten en contra o se abstengan, quedarán exentos de la responsabilidad que, en su caso, pueda derivarse de los acuerdos.» -/
inductive Ballot where
  | yes | no | abstained
  deriving DecidableEq, Repr
def Ballot.freeOfLiability : Ballot → Bool
  | .yes => false | _ => true

/-- FINDING: the act frees every member who abstains from liability, but forbids those who sit by office in the State's bodies to abstain, so to be free they must vote against. -/
theorem by_office_no_must_be_said (o : Owner) (h : mayAbstain o true = false) : o = .state ∧ Ballot.abstained.freeOfLiability = true := by cases o <;> simp_all [mayAbstain, Owner.stateRules, Ballot.freeOfLiability]

/-- Last day for the written dissent in a body of the State; elsewhere the rules of the body decide: `none`. Readings adopted: working days, from the session. [L:2015:40 art. 19] «Los miembros que discrepen del acuerdo mayoritario podrán formular voto particular por escrito en el plazo de dos días» -/
def dissentUntil (o : Owner) (p : Place) (session : Date) : Option Date := if o.stateRules then some (adminDaysExpiry p session 2) else none

/-! ## Minutes -/

/-- What the minutes must have; the recording takes the place of the main points.
    [L:2015:40 art. 18] «los asistentes, el orden del día de la reunión, las circunstancias del lugar y tiempo en que se ha celebrado, los puntos principales de las deliberaciones, así como el contenido de los acuerdos adoptados» «sin necesidad de hacer constar en ella los puntos principales de las deliberaciones» -/
structure Minutes where
  attendance : Bool
  agenda : Bool
  placeAndTime : Bool
  mainPoints : Bool
  decisions : Bool
  certifiedRecordingEnclosed : Bool
  deriving DecidableEq, Repr
def Minutes.complete (m : Minutes) : Bool := m.attendance && m.agenda && m.placeAndTime && (m.mainPoints || m.certifiedRecordingEnclosed) && m.decisions

/-- In a body of the State the decision can be certified before the minutes are approved, if the certificate says so.
    [L:2015:40 art. 19] «pudiendo no obstante emitir el Secretario certificación sobre los acuerdos que se hayan adoptado, sin perjuicio de la ulterior aprobación del acta» «En las certificaciones de acuerdos adoptados emitidas con anterioridad a la aprobación del acta se hará constar expresamente tal circunstancia.»
    [L:2015:40 art. 18] «podrá aprobarse en la misma reunión o en la inmediata siguiente» -/
def certificateInOrder (minutesApproved saysNotYetApproved : Bool) : Bool := minutesApproved || saysNotYetApproved

/-! ## Founding a body of the State -/

/-- [L:2015:40 art. 20] «estén integrados por tres o más personas, a los que se atribuyan funciones administrativas de decisión, propuesta, asesoramiento, seguimiento o control»
    [L:2015:40 art. 21] «Órganos colegiados interministeriales, si sus miembros proceden de diferentes Ministerios.» -/
structure Plan where
  persons : Nat
  interministerial : Bool
  presidentAboveDirectorGeneral : Bool
  /-- It decides, gives proposals or opinions that must underlie the decisions of others, or watches over other organs. -/
  hasListedPower : Bool
  deriving DecidableEq, Repr
inductive Form where
  | notACollegiateBody
  /-- Working group: an agreement is enough, and its decisions have no direct effect on others. -/
  | agreementOnly
  | royalDecree | jointMinisterialOrder | ministerialOrder
  deriving DecidableEq, Repr
/-- [L:2015:40 art. 22] «la norma de creación deberá revestir la forma de Real Decreto en el caso de los órganos colegiados interministeriales cuyo Presidente tenga rango superior al de Director general; Orden ministerial conjunta para los restantes órganos colegiados interministeriales, y Orden ministerial para los de este carácter» «Sus acuerdos no podrán tener efectos directos frente a terceros.» They end in
    the same form, «salvo que ésta hubiera fijado plazo previsto para su extinción» -/
def Plan.form (p : Plan) : Form :=
  if p.persons < 3 then .notACollegiateBody else if !p.hasListedPower then .agreementOnly else
  if !p.interministerial then .ministerialOrder else if p.presidentAboveDirectorGeneral then .royalDecree else .jointMinisterialOrder

theorem forms : (Plan.mk 7 true true true).form = .royalDecree ∧ (Plan.mk 7 true false true).form = .jointMinisterialOrder ∧ (Plan.mk 7 true true false).form = .agreementOnly := by decide

end SpanishLaw.Public.CollegiateBodies
