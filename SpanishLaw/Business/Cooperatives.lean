import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Cooperatives: which act governs, members, assembly, council

The state act governs few cooperatives; the others have the act of their autonomous community. Capital, funds and end are in `Business/CooperativeFinance`.
Cooperatives of credit and of insurance have acts of their own that go first. The wording is that of the act 1/2026, in force since 10 April 2026; for clauses, faults and calls of before that day it has no transitional rule.

COVERS L:1999:27 1-44
LEFT OUT L:1999:27 1, 3, 3-bis, 3-ter, 5, 6: name, seat, working of the web page, electronic letters, sections, classes
LEFT OUT L:1999:27 9, 10, 11, 12, 12-bis: formation, deed, statutes, who can be a member, equality
LEFT OUT L:1999:27 16, 16-bis: rights of members and information
LEFT OUT L:1999:27 20, 21, 22, 24-bis, 27, 29, 30: powers, kinds and place of the assembly, proxies, minutes, delegates
LEFT OUT L:1999:27 34, 36, 38-41, 43, 44, 44-bis: election and working of the council, interveners, committees, liability, in `Business/CooperativeCouncil`
-/

namespace SpanishLaw.Business.Cooperatives

open SpanishLaw.Core

/-! ## Scope -/

/-- Where a cooperative does its business with its members. -/
inductive Territory where
  /-- In several autonomous communities, in none of them mainly. -/
  | severalCommunities
  | mainlyInOneCommunity
  | mainlyCeutaOrMelilla
  deriving DecidableEq, Repr

/-- Whether the state act is the law of this cooperative. [L:1999:27 art. 2] «A las sociedades cooperativas que desarrollen su actividad cooperativizada en el territorio de varias Comunidades Autónomas, excepto cuando en una de ellas se desarrolle con carácter principal. B) A las sociedades cooperativas que realicen principalmente su actividad cooperativizada en las ciudades de Ceuta y Melilla.»     [L:1999:27 art. da-15] «sin perjuicio del ejercicio, el alcance y el desarrollo de la competencia exclusiva en materia de cooperativas así recogida en los Estatutos de Autonomía»
    All else in this module presumes it; use `answer` where the territory is open. -/
def stateActGoverns (t : Territory) : Bool := decide (t ≠ .mainlyInOneCommunity)

/-- An answer of this act for a cooperative: `none` where the act of a community governs. -/
def answer {α : Type} (t : Territory) (a : α) : Option α := if stateActGoverns t then some a else none

theorem most_have_another_act (x : Nat) : answer .mainlyInOneCommunity x = none := rfl

/-- Whether the cooperative must have a web page. [L:1999:27 art. 3-bis] «La existencia de una página web corporativa será obligatoria para las cooperativas de más de quinientas personas socias.»
    [L:2026:1 art. df-5] «No obstante lo anterior, la obligación para las cooperativas de más de quinientas personas socias de tener una página web corporativa» «entrará en vigor al año de la entrada en vigor de esta ley» So from 10 April 2027. -/
def webPageRequired (members : Nat) (today : Date) : Bool := decide (500 < members) && decide (⟨2027, 4, 10⟩ ≤ today)

/-! ## Members -/

/-- [L:1999:27 art. 8] «Salvo en aquellos supuestos en que por esta u otra Ley se establezcan otros mínimos, las cooperativas de primer grado deberán estar integradas, al menos, por tres socios. Las cooperativas de segundo grado deberán estar constituidas por, al menos, dos cooperativas.» State act only. -/
def minimumMembers (secondDegree : Bool) : Nat := if secondDegree then 2 else 3

/-- Personality comes with the register of cooperatives. [L:1999:27 art. 7] «La sociedad cooperativa se constituirá mediante escritura pública, que deberá ser inscrita en el Registro de Sociedades Cooperativas previsto en esta Ley. Con la inscripción adquirirá personalidad jurídica.» State act only. -/
def hasPersonality (registered : Bool) : Bool := registered

/-- Request to become a member. -/
inductive Reply where
  | pending
  | admitted
  | refused
  deriving DecidableEq, Repr

/-- State of a request; silence admits. `decision`: its day, and whether he is admitted; the silence is that of a decision not *adopted*, not of one told late. Who is admitted becomes a member once he has paid and the time for an appeal is over. [L:1999:27 art. 13] «que deberá resolver y comunicar su decisión en el plazo no superior a tres meses, a contar desde el recibo de aquélla» «Transcurrido el plazo sin haberse adoptado la decisión, se entenderá estimada.» «Denegada la admisión, el solicitante podrá recurrir, en el plazo de veinte días, computados desde la fecha de notificación del acuerdo del Consejo Rector» State act only. -/
def request (received : Date) (decision : Option (Date × Bool)) (today : Date) : Reply :=
  let last := civilExpiry received (.months 3)
  match decision with
  | some (d, yes) => if d ≤ last then (if yes then .admitted else .refused) else .admitted
  | none => if last < today then .admitted else .pending

theorem late_refusal_does_not_count : request ⟨2026, 5, 4⟩ (some (⟨2026, 8, 5⟩, false)) ⟨2026, 9, 1⟩ = .admitted ∧ request ⟨2026, 5, 4⟩ (some (⟨2026, 8, 4⟩, false)) ⟨2026, 9, 1⟩ = .refused := by decide

/-- Limits for groups of members. [L:1999:27 art. 13] «siempre que el conjunto de estos socios no sea superior a la quinta parte de los socios de carácter indefinido de la clase de que se trate» «no podrá superar el diez por ciento de la exigida a los socios de carácter indefinido» members for a fixed time.
    [L:1999:27 art. 14] «en ningún caso podrán exceder del cuarenta y cinco por ciento del total de las aportaciones al capital social, ni el conjunto de los votos a ellos correspondiente, sumados entre sí, podrán superar el treinta por ciento de los votos en los órganos sociales» supporting members (*socios colaboradores*). State act only. -/
def fixedTermMembersAllowed (fixedTerm permanent : Nat) : Bool := decide (5 * fixedTerm ≤ permanent)
/-- State act only. -/
def supportersAllowed (capital allCapital votes allVotes : Nat) : Bool := decide (100 * capital ≤ 45 * allCapital) && decide (100 * votes ≤ 30 * allVotes)

/-- Duties of a member. [L:1999:27 art. 15] «Cumplir los acuerdos válidamente adoptados por los órganos sociales de la cooperativa, sin perjuicio de lo dispuesto en el número 4 del artículo 17.» «Aceptar los cargos para los que fueren elegidos, salvo justa causa de excusa.» «No realizar actividades competitivas con las actividades empresariales que desarrolle la cooperativa, salvo autorización expresa del Consejo Rector.» State act only. -/
def mayRefuseOffice (justExcuse : Finding) : Option Bool := justExcuse.decide true false
/-- State act only. -/
def mayCompete (councilAuthorised : Bool) : Bool := councilAuthorised

/-- What a member stands for. [L:1999:27 art. 15] «La responsabilidad del socio por las deudas sociales estará limitada a las aportaciones al capital social que hubiera suscrito, estén o no desembolsadas en su totalidad.» «No obstante, el socio que cause baja en la cooperativa responderá personalmente por las deudas sociales, previa exclusión del haber social, durante cinco años desde la pérdida de su condición de socio, por las obligaciones contraídas por la cooperativa con anterioridad a su baja, hasta el importe reembolsado» State act only. -/
def formerMemberOwes (refunded debt : NatCents) (debtSince left today : Date) (cooperativeExhausted : Bool) : NatCents :=
  if cooperativeExhausted ∧ debtSince < left ∧ today ≤ civilExpiry left (.years 5) then min refunded debt else 0

theorem no_more_than_refunded (r d : NatCents) (a b c : Date) (x : Bool) : formerMemberOwes r d a b c x ≤ r := by
  unfold formerMemberOwes; split
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

/-! ## Leaving -/

/-- Notice and least stay that the statutes may ask, in months. [L:1999:27 art. 17] «El socio podrá darse de baja voluntariamente en la cooperativa en cualquier momento, mediante preaviso por escrito al Consejo Rector. El plazo de preaviso, que fijarán los Estatutos, no podrá ser superior a un año» «hasta el final del ejercicio económico en que quiera causar baja o hasta que haya transcurrido, desde su admisión, el tiempo que fijen los estatutos, que no será superior a cinco años, salvo lo previsto en esta ley para las cooperativas agroalimentarias y de
    explotación comunitaria de la tierra» State act only. -/
def noticeClauseAllowed (months : Nat) : Bool := decide (months ≤ 12)
/-- State act only. -/
def stayClauseAllowed (months : Nat) (farming : Bool) : Option Bool := if farming then none else some (decide (months ≤ 60))

/-- Whether the leaving is justified. [L:1999:27 art. 17] «en el plazo de tres meses, excepto que los Estatutos establezcan un plazo distinto» «todo ello sin perjuicio de lo previsto en el artículo 51 de esta Ley» «Transcurrido dicho plazo sin haber resuelto el Consejo Rector, el socio podrá considerar su baja como justificada» «mediante escrito dirigido al Consejo Rector dentro de los cuarenta días a contar del siguiente al de la recepción del acuerdo» against a resolution «que implique la asunción de obligaciones o cargas gravemente onerosas no previstas en los Estatutos».
    [L:1999:27 art. 11] «Cuando la modificación consista en el cambio de clase de la cooperativa, los socios que no hayan votado a favor del acuerdo, tendrán derecho a separarse de la sociedad, considerándose su baja como justificada.» -/
inductive Leaving where
  /-- What the council decided within three months of the leaving (or the term of the statutes), if anything. -/
  | ordinary (councilSaysJustified : Option Bool) (termOfCouncilOver : Bool)
  /-- Saved his vote, or was absent and disagrees. -/
  | newBurdens (opposed : Bool) (told exercised : Date)
  /-- New compulsory contributions. [L:1999:27 art. 46] «El socio disconforme con la exigencia de nuevas aportaciones al capital social podrá darse de baja, calificándose ésta como justificada.» No term is given. -/
  | newContributions (disagrees : Bool)
  | changeOfClass (votedInFavour : Bool) (registered exercised : Date)
  deriving DecidableEq, Repr

/-- State act only. -/
def Leaving.justified : Leaving → Option Bool
  | .ordinary (some b) _ => some b
  | .ordinary none true => some true
  | .ordinary none false => none
  | .newContributions disagrees => some disagrees
  | .newBurdens opposed told ex => some (opposed && decide (ex ≤ civilExpiry told (.days 40)))
  | .changeOfClass yes reg ex => some (!yes && decide (ex ≤ civilExpiry reg (.months 1)))

/-- Whether one who no longer meets the conditions, or was expelled, has lost his rights. [L:1999:27 art. 17] «Causarán baja obligatoria los socios que pierdan los requisitos exigidos para serlo» «No obstante, podrá establecer con carácter inmediato la suspensión cautelar de derechos y obligaciones del socio hasta que el acuerdo sea ejecutivo si así lo prevén los Estatutos» «El socio conservará su derecho de voto en la Asamblea General mientras el acuerdo no sea ejecutivo.»
    [L:1999:27 art. 18] «No obstante, podrá aplicarse el régimen de suspensión cautelar previsto en el artículo anterior.» State act only. -/
def rightsSuspended (executory statutesAllowSuspension suspended : Bool) : Bool := executory || (statutesAllowSuspension && suspended)
/-- State act only. -/
def keepsVote (executory : Bool) : Bool := !executory

/-- Discipline. [L:1999:27 art. 18] «Los socios sólo podrán ser sancionados por las faltas previamente tipificadas en los Estatutos» «prescribirán, si son leves, a los cuatro meses; si son graves, a los ocho meses; y, si son muy graves, a los doce meses» «La expulsión de los socios sólo procederá por falta muy grave.» -/
inductive Fault where
  | light
  | serious
  | verySerious
  deriving DecidableEq, Repr

/-- State act only. -/
def Fault.months : Fault → Nat
  | .light => 4
  | .serious => 8
  | .verySerious => 12

/-- Start of the time: knowledge of the council, at the latest eight months after the act. [L:1999:27 art. 18] «Los plazos de prescripción empezarán a computarse el día en el que el órgano de administración tuvo conocimiento de las infracciones y, en todo caso, a partir de los ocho meses de haberse cometido.» For a single act; a lasting one counts from its end. State act only. -/
def Fault.expires (f : Fault) (act : Date) (known : Option Date) : Date :=
  let latest := civilExpiry act (.months 8)
  civilExpiry (match known with | none => latest | some k => Date.min k latest) (.months f.months)

/-- State act only. -/
def expulsionPossible (f : Fault) (inStatutes : Bool) : Bool := inStatutes && decide (f = .verySerious)

/-- An expulsion or sanction is appealed within a month to the committee or the assembly; if they do not answer in time the member wins. [L:1999:27 art. 18] «Transcurridos dichos plazos sin haberse resuelto y notificado el recurso se entenderá que éste ha sido estimado.» State act only. -/
def appealUntil (notified : Date) : Date := civilExpiry notified (.months 1)

theorem limitation_example :
    Fault.serious.expires ⟨2026, 1, 10⟩ (some ⟨2026, 3, 1⟩) = ⟨2026, 11, 1⟩ ∧ Fault.serious.expires ⟨2026, 1, 10⟩ none = ⟨2027, 5, 10⟩ ∧ Fault.serious.expires ⟨2026, 1, 10⟩ (some ⟨2027, 1, 10⟩) = ⟨2027, 5, 10⟩ := by decide

/-! ## Assembly -/

/-- When it must be called and by whom. [L:1999:27 art. 23] «dentro de los seis meses siguientes a la fecha de cierre del ejercicio económico» «sin perjuicio de lo establecido en el párrafo anterior, cualquier socio podrá solicitar de la referida autoridad judicial que la convoque» «a petición efectuada, fehacientemente, por un número de socios que representen el veinte por ciento del total de los votos» State act only. -/
def ordinaryCallBy (yearEnd : Date) : Date := civilExpiry yearEnd (.months 6)
/-- State act only. -/
def minorityMayAsk (votes allVotes : Nat) : Bool := decide (allVotes ≤ 5 * votes)

/-- Whether the call was in time. [L:1999:27 art. 24] «no podrá ser inferior a quince días ni superior a dos meses» «El plazo quincenal se computará excluyendo tanto el día de la exposición, envío o publicación del anuncio, como el de celebración de la Asamblea.» State act only. -/
def callInTime (sent meeting : Date) : Bool := decide (sent.addDays 16 ≤ meeting) && decide (meeting ≤ civilExpiry sent (.months 2))

theorem fifteen_clear_days : callInTime ⟨2026, 6, 1⟩ ⟨2026, 6, 16⟩ = false ∧ callInTime ⟨2026, 6, 1⟩ ⟨2026, 6, 17⟩ = true ∧ callInTime ⟨2026, 6, 1⟩ ⟨2026, 8, 2⟩ = false := by decide

/-- [L:1999:27 art. 25] «en primera convocatoria, cuando estén presentes o representados más de la mitad de los votos sociales y, en segunda convocatoria, al menos, un diez por ciento de los votos o cien votos sociales» «Los estatutos podrán fijar un quórum superior.» «No obstante, y cuando expresamente lo establezcan los estatutos, la Asamblea General quedará válidamente constituida en segunda convocatoria cualquiera que sea el número de personas socias presentes o representadas.» `higher`: votes that the statutes ask for in this call, if they ask for more than the act. State act only. -/
def quorumMet (secondCall statutesAllowAnyNumber : Bool) (higher : Option Nat) (present all : Nat) : Bool :=
  decide (higher.getD 0 ≤ present) && if secondCall then statutesAllowAnyNumber || decide (all ≤ 10 * present) || decide (100 ≤ present) else decide (all < 2 * present)

/-- Votes of one member. -/
inductive Voter where
  | person
  /-- Cooperative, company controlled by cooperatives, public body. -/
  | cooperativeOrPublicBody
  /-- Member of a cooperative of farmers, services, carriers or of the sea. -/
  | farmingServicesTransportSea
  deriving DecidableEq, Repr

/-- First degree; cooperatives with several kinds of members, of credit and of common use of land have rules of their own. [L:1999:27 art. 26] «En la Asamblea General cada socio tendrá un voto.» «Sin perjuicio de lo dispuesto en el apartado anterior, en las cooperativas de primer grado, los Estatutos podrán establecer el derecho al voto plural ponderado, en proporción al volumen de la actividad cooperativizada, para los socios que sean cooperativas, sociedades controladas por éstas o entidades públicas.» «sin que el número de votos
    de un socio pueda ser superior al tercio de los votos totales de la cooperativa» «que no podrá ser superior en ningún caso a cinco votos sociales» State act only. -/
def pluralVoteAllowed (v : Voter) (votes all : Nat) (inStatutes : Bool) : Bool :=
  decide (votes ≤ 1) || (inStatutes && decide (3 * votes ≤ all) && match v with
    | .person => false
    | .cooperativeOrPublicBody => true
    | .farmingServicesTransportSea => decide (votes ≤ 5))

/-- [L:1999:27 art. 26] «La suma de votos plurales excepto en el caso de cooperativas de segundo grado, no podrá alcanzar la mitad del número de socios» State act only. -/
def pluralVotesInAll (pluralVotes members : Nat) : Bool := decide (2 * pluralVotes < members)

theorem one_person_one_vote (n all : Nat) (s : Bool) (h : 1 < n) : pluralVoteAllowed .person n all s = false := by
  have : ¬ n ≤ 1 := Nat.not_le.mpr h
  simp [pluralVoteAllowed, this]

/-- Second degree. [L:1999:27 art. 26] «No obstante, ningún socio podrá ostentar más de un tercio de los votos totales, salvo que la sociedad esté integrada sólo por tres socios, en cuyo caso el límite se elevará al cuarenta por ciento, y si la integrasen únicamente dos socios, los acuerdos deberán adoptarse por unanimidad» `none`: unanimity, no measure of votes. State act only. -/
def secondDegreeVoteAllowed (members votes all : Nat) : Option Bool :=
  if members ≤ 2 then none else if members = 3 then some (decide (100 * votes ≤ 40 * all)) else some (decide (3 * votes ≤ all))

/-- Members of a second-degree cooperative that are no cooperatives. [L:1999:27 art. 26] «En todo caso, el número de votos de las entidades que no sean sociedades cooperativas no podrá alcanzar el cuarenta por ciento de los votos sociales.» State act only. -/
def otherEntitiesVotesAllowed (votes all : Nat) : Bool := decide (100 * votes < 40 * all)

theorem three_cooperatives : secondDegreeVoteAllowed 3 40 100 = some true ∧ secondDegreeVoteAllowed 4 40 100 = some false := by decide

inductive Matter where
  | ordinary
  /-- Statutes, group, transformation, merger, split, dissolution, reactivation. -/
  | structural
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 28] «Excepto en los supuestos previstos en esta Ley, la Asamblea General adoptará los acuerdos por más de la mitad de los votos válidamente expresados, no siendo computables a estos efectos los votos en blanco ni las abstenciones» «Será necesaria la mayoría de dos tercios de los votos presentes y representados para adoptar acuerdos de modificación de Estatutos, adhesión o baja en un grupo cooperativo, transformación, fusión, escisión, disolución y reactivación de la sociedad.» State act only. -/
def adopted (m : Matter) (inFavour against present : Nat) : Bool :=
  match m with
  | .ordinary => decide (against < inFavour)
  | .structural => decide (2 * present ≤ 3 * inFavour)

/-- [L:1999:27 art. 28] «sin que, en ningún caso, rebasen las cuatro quintas partes de los votos válidamente emitidos» So unanimity cannot be asked. State act only. -/
def majorityClauseAllowed (bp : BasisPoints) : Bool := decide (bp ≤ 8000)

/-- An abstention is nothing in an ordinary matter and a vote against in a structural one. -/
theorem abstentions_count_in_structure : adopted .ordinary 10 5 30 = true ∧ adopted .structural 10 5 30 = false ∧ adopted .structural 20 10 30 = true := by decide

/-- What can be resolved though it is not on the agenda. [L:1999:27 art. 28] «Serán nulos los acuerdos sobre asuntos que no consten en el orden del día, salvo el de convocar una nueva Asamblea General; el de que se realice censura de las cuentas por miembros de la cooperativa o por persona externa; el de prorrogar la sesión de la Asamblea General; el ejercicio de la acción de responsabilidad contra los administradores, los interventores, los auditores o los liquidadores; la revocación de los cargos sociales antes mencionados» -/
inductive OffAgenda where
  | newAssembly
  | reviewOfAccounts
  | prolongSession
  | liabilityAction
  | dismissal
  | anythingElse
  deriving DecidableEq, Repr

/-- State act only. -/
def OffAgenda.valid (o : OffAgenda) : Bool := decide (o ≠ .anythingElse)

/-- Dismissal of a councillor. [L:1999:27 art. 35] «aunque no conste como punto del orden del día, si bien, en este caso, será necesaria la mayoría del total de votos de la cooperativa salvo norma estatutaria que, para casos justificados, prevea una mayoría inferior. Queda a salvo, en todo caso, lo dispuesto en el número 4, del artículo 41, para el que bastará la mayoría simple.» State act only. -/
def dismissed (onAgenda forbiddenPerson : Bool) (inFavour against all : Nat) : Bool := if onAgenda || forbiddenPerson then decide (against < inFavour) else decide (all < 2 * inFavour)

/-! ## Challenge -/

inductive Defect where
  /-- Against the law. -/
  | void
  | voidAgainstPublicOrder
  /-- Against the statutes or the interests of the cooperative. -/
  | voidable
  deriving DecidableEq, Repr

/-- Who may challenge a resolution of the assembly. -/
inductive Challenger where
  /-- `opposed`: his opposition is in the minutes or in a sure document given in within 48 hours. -/
  | attended (opposed : Bool)
  | absent
  | deprivedOfVote
  | councillorOrController
  /-- Outsider with a proved lawful interest. -/
  | thirdPerson
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 31] «Para la impugnación de los acuerdos nulos están legitimados: cualquier socio; los miembros del Consejo Rector; los interventores; el Comité de Recursos y los terceros que acrediten interés legítimo.» «los socios asistentes a la Asamblea que hubieran hecho constar, en acta o mediante documento fehaciente entregado dentro de las 48 horas siguientes, su oposición al acuerdo» State act only. -/
def Defect.mayChallenge (d : Defect) (c : Challenger) : Bool :=
  match d, c with
  | .voidable, .attended opposed => opposed
  | .voidable, .thirdPerson => false
  | _, _ => true

/-- What an assembly votes on, as far as the secret of the vote depends on it. -/
inductive Ballot where
  /-- Election or removal of members of the organs, or the action for liability against them, its settlement or waiver. -/
  | organsOrLiability
  /-- Sanction, expulsion or compulsory leaving of a member. -/
  | sanctionOrExpulsion
  | other
  deriving DecidableEq, Repr

/-- Whether the vote must be secret. `asking`: how many members asked for it. [L:1999:27 art. 25] «Las votaciones serán secretas, ya sean telemáticas o presenciales en los supuestos previstos estatutariamente, y, en todo caso, cuando tengan por finalidad la elección o revocación de las personas miembros de los órganos sociales o el acuerdo para ejercitar la acción de responsabilidad contra las mismas» «a solicitud de cualquier persona socia, cuando la misma esté relacionada con la aplicación de sanciones» «y cuando así lo soliciten el cinco por ciento del total de las personas socias o cincuenta personas socias»
    Reading adopted: five per cent or fifty members can ask in any matter. State act only. -/
def Ballot.secret (b : Ballot) (statutesAskIt : Bool) (asking members : Nat) : Bool :=
  statutesAskIt || (match b with
    | .organsOrLiability => true
    | .sanctionOrExpulsion => decide (0 < asking)
    | .other => decide (0 < asking) && (decide (members ≤ 20 * asking) || decide (50 ≤ asking)))

/-- Defect of a vote taken openly. [L:1999:27 art. 25] «La vulneración del secreto en la votación dará lugar a la nulidad de la decisión adoptada.» State act only. -/
def Ballot.defect (b : Ballot) (statutesAskIt : Bool) (asking members : Nat) (keptSecret : Bool) : Option Defect :=
  if b.secret statutesAskIt asking members && !keptSecret then some .void else none

/-- A council elected by show of hands is elected by a void resolution, though nobody asked for a secret vote. -/
theorem show_of_hands :
    Ballot.organsOrLiability.defect false 0 200 false = some .void ∧ Ballot.other.defect false 9 200 false = none ∧ Ballot.other.defect false 10 200 false = some .void ∧
    Ballot.sanctionOrExpulsion.defect false 1 200 false = some .void := by decide

/-- Whether an act of the cooperative with a councillor, a controller or a relative of theirs to the second degree can be annulled. [L:1999:27 art. 42] «Será preciso el previo acuerdo de la Asamblea General» «La autorización de la Asamblea no será necesaria cuando se trate de las relaciones propias de la condición de socio.» «Los actos, contratos u operaciones realizados sin la mencionada autorización serán anulables, quedando a salvo los derechos adquiridos de buena fe por terceros.» The member in conflict does not vote. State act only. -/
def conflictedActVoidable (withOrganOrRelative dealingsAsMember assemblyAgreedBefore : Bool) : Bool := withOrganOrRelative && !dealingsAsMember && !assemblyAgreedBefore

/-- Last day against a resolution of the assembly; `start`: its day, or that of the register if it must be entered. [L:1999:27 art. 31] «La acción de impugnación de los acuerdos nulos caducará, en el plazo de un año, con excepción de los acuerdos que, por su causa o contenido, resulten contrarios al orden público. La acción de impugnación de los acuerdos anulables caducará a los cuarenta días.» State act only. -/
def Defect.assemblyUntil (d : Defect) (start : Date) : Option Date :=
  match d with
  | .void => some (civilExpiry start (.years 1))
  | .voidAgainstPublicOrder => none
  | .voidable => some (civilExpiry start (.days 40))

/-- Against the council, first paragraph. [L:1999:27 art. 37] «que se consideren nulos o anulables en el plazo de dos meses o un mes, respectivamente, desde su adopción» State act only. -/
def councilUntilFirst (void : Bool) (adoptedOn : Date) : Date := civilExpiry adoptedOn (.months (if void then 2 else 1))

/-- Against the council, third paragraph. [L:1999:27 art. 37] «será de un mes computado desde la fecha de adopción del acuerdo, si el impugnante es consejero, o en los demás casos desde que los impugnantes tuvieren conocimiento de los mismos, siempre que no hubiese transcurrido un año desde su adopción» State act only. -/
def councilUntilThird (councillor : Bool) (adoptedOn known : Date) : Date := if councillor then civilExpiry adoptedOn (.months 1) else Date.min (civilExpiry known (.months 1)) (civilExpiry adoptedOn (.years 1))

/-- FINDING: art. 37 has two terms for the same action. A void resolution can be challenged for two months from its day under the first paragraph; under the third a councillor has one month, and a member who hears of it later has a month from then, up to a year. The text does not say which goes first. -/
theorem two_terms_against_the_council :
    councilUntilFirst true ⟨2026, 3, 10⟩ = ⟨2026, 5, 10⟩ ∧ councilUntilThird true ⟨2026, 3, 10⟩ ⟨2026, 3, 10⟩ = ⟨2026, 4, 10⟩ ∧ councilUntilThird false ⟨2026, 3, 10⟩ ⟨2026, 7, 1⟩ = ⟨2026, 8, 1⟩ := by decide

/-! ## Council -/

/-- Least number of councillors. [L:1999:27 art. 33] «El Consejo Rector estará formado por un mínimo de tres personas miembros.» «Cuando la cooperativa tenga tres personas socias, el Consejo Rector estará formado por dos personas miembros, no existiendo el cargo de la vicepresidencia.»
    [L:1999:27 art. 32] «No obstante, en aquellas cooperativas cuyo número de personas socias sea inferior a diez, los estatutos podrán establecer la existencia de una persona administradora única o dos personas administradoras mancomunadas o solidarias» State act only. -/
def smallestCouncil (members : Nat) (soleManagerInStatutes : Bool) : Nat := if soleManagerInStatutes && decide (members < 10) then 1 else if members = 3 then 2 else 3

/-- Seats for others than the members at large. [L:1999:27 art. 33] «No obstante, las cooperativas, si lo prevén los estatutos, podrán reservar puestos de vocalías» «Cuando la cooperativa tenga más de cincuenta personas trabajadoras con contrato por tiempo indefinido y esté constituido el comité de empresa, uno de ellos formará parte del Consejo Rector como persona miembro vocal» State act only. -/
def seatForWorkers (permanentWorkers : Nat) (worksCouncil : Bool) : Bool := decide (50 < permanentWorkers) && worksCouncil

/-- Powers against third persons. [L:1999:27 art. 32] «sin que surtan efectos frente a terceras personas las limitaciones que en cuanto a ellas pudieran contener los estatutos» «Asimismo, le corresponde acordar, salvo disposición contraria en los estatutos, la emisión de obligaciones» State act only. -/
def limitBindsThirdPersons : Bool := false

/-- Terms of office that statutes may set, in years; [L:1999:27 art. 35] all councillors leave together, «salvo que los Estatutos establezcan renovaciones parciales»; the vice-president stands in for the president, «sin perjuicio de las sustituciones que procedan»; «de entre tres y seis años, pudiendo ser reelegidos» State act only. -/
def officeTermAllowed (years : Nat) : Bool := decide (3 ≤ years) && decide (years ≤ 6)

/-- Balance of women and men in an organ. [L:1999:27 art. 19] «las personas de cada sexo no superen el sesenta por ciento, ni sean menos del cuarenta por ciento» Reading adopted: measured in each organ by itself; the text says «en el conjunto a que se refieran». State act only. -/
def balanced (women men : Nat) : Bool :=
  let all := women + men
  decide (5 * women ≤ 3 * all) && decide (2 * all ≤ 5 * women) && decide (5 * men ≤ 3 * all) && decide (2 * all ≤ 5 * men)

/-- FINDING: art. 33 allows a council of three, but no council of three can be balanced as art. 19 asks (since April 2026): two to one is 67 to 33 per cent. Every other number from two on can. -/
theorem three_cannot_be_balanced (w m : Nat) (h : w + m = 3) : balanced w m = false := by
  have hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hw with rfl | rfl | rfl | rfl <;> (have : m = 3 ∨ m = 2 ∨ m = 1 ∨ m = 0 := by omega) <;> rcases this with rfl | rfl | rfl | rfl <;> first | rfl | omega

theorem all_others_can (n : Nat) (h : 2 ≤ n) (h3 : n ≠ 3) : balanced (n / 2) (n - n / 2) = true := by
  simp only [balanced, Bool.and_eq_true, decide_eq_true_eq]; omega

/-! ## Business with others -/

/-- [L:1999:27 art. 4] «Las sociedades cooperativas podrán realizar actividades y servicios cooperativizados con terceros no socios sólo cuando lo prevean los Estatutos, en las condiciones y con las limitaciones que establece la presente Ley, así como otras Leyes de carácter sectorial» «No obstante, toda sociedad cooperativa, cualquiera que sea su clase, cuando, por circunstancias excepcionales no imputables a la misma» «podrá ser autorizada» State act only. -/
def mayDealWithOthers (inStatutes authorisedInEmergency : Bool) : Bool := inStatutes || authorisedInEmergency

end SpanishLaw.Business.Cooperatives
