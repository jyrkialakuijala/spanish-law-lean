import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Agreements among members beside the statutes; family protocols

Clauses of the statutes that the act itself forbids are with their subjects (`Business/Shares`, `Resolutions`, `Directors`, `AnnualAccounts`).

COVERS RDLEG:2010:1 28-29, 530-535
COVERS RDLEG:2010:1 86, 88, 107, 108, 112, 123, 291, 292
COVERS RD:1996:1784 114, 123, 175, 188
COVERS RD:2007:171 1-7
LEFT OUT RDLEG:2010:1 535-bis, 535-ter, 535-quater, 535-quinquies: companies listed in order to buy others, no agreements among members
LEFT OUT RDLEG:2010:1 86, 88: pay for ancillary duties; who authorises the transfer of shares that carry them
LEFT OUT RDLEG:2010:1 107, 108, 123: procedure and terms of each restriction, see `Business/Shares`
LEFT OUT RD:1996:1784 114, 175: contents of the first entry
LEFT OUT RD:1996:1784 123, 188: shares given out in a liquidation; representative of an estate
LEFT OUT CC 1257: contracts whose rights do not pass to heirs
LEFT OUT RDLEG:2010:1 532: who may make the communications (each signatory)
LEFT OUT RD:2007:171 1, 6, 7: object, deposit with the accounts, mention in the entries of resolutions
-/

namespace SpanishLaw.Business.ShareholderAgreements

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Statutes and reserved agreements -/

/-- What stands against a term of the statutes. [RDLEG:2010:1 art. 28] «En la escritura y en los estatutos se podrán incluir, además, todos los pactos y condiciones que los socios fundadores juzguen conveniente establecer, siempre que no se opongan a las leyes ni contradigan los principios configuradores del tipo social elegido.» -/
structure Clause where
  againstLaw : Bool
  /-- Contradicts the principles that shape the type of company: assessment of the court. -/
  againstPrinciplesOfType : Finding

def Clause.valid (c : Clause) : Option Bool := if c.againstLaw then some false else c.againstPrinciplesOfType.decide false true

/-- Where members have written what they agreed. -/
inductive Place where
  /-- In the deed or the statutes. -/
  | statutes
  /-- In an agreement of their own, whoever signed it. -/
  | reserved
  /-- S.L. that is an *empresa emergente*: agreement entered in the register.
      [L:2022:28 art. 11] «Los pactos de socios en las empresas emergentes en forma de sociedad limitada serán inscribibles y gozarán de publicidad registral si no contienen cláusulas contrarias a la ley.» -/
  | registeredByStartUp
  deriving DecidableEq, Repr

/-- Whether the agreement can be raised against the company. [RDLEG:2010:1 art. 29] «Los pactos que se mantengan reservados entre los socios no serán oponibles a la sociedad.» Among those who signed it is an ordinary contract; this act neither forbids nor protects it, and whether all members signed makes no difference in the text. An agreement entered in the register is no longer reserved, but no text says that it binds the company: `none`. -/
def bindsCompany (p : Place) (c : Clause) : Option Bool :=
  match p with
  | .statutes => c.valid
  | .reserved => some false
  | .registeredByStartUp => if c.againstLaw then some false else none

/-- The same words bind the company in the statutes and not in an agreement, even one that every member has signed. -/
theorem place_decides : bindsCompany .statutes ⟨false, .denied⟩ = some true ∧ ∀ c, bindsCompany .reserved c = some false := ⟨rfl, fun _ => rfl⟩

/-! ## Sale together: drag-along and tag-along, duties to transfer -/

/-- Clauses on a sale to a third person. No act names them; each is judged by what it does. -/
inductive ExitClause where
  /-- Drag-along (*derecho de arrastre*): if a majority sells, the others must sell too on the same terms. -/
  | dragAlong
  /-- Tag-along (*derecho de acompañamiento*): if a majority sells, the others may sell with it on the same terms. -/
  | tagAlong
  /-- Duty to sell on an event: end of employment, breach, deadlock. -/
  | saleOnEvent
  /-- Right of the others to buy first. -/
  | preemption
  deriving DecidableEq, Repr

/-- A clause for the statutes. -/
structure ExitTerm where
  clause : ExitClause
  kind : Kind
  /-- The events, transfers, conditions and times are stated clearly and precisely. -/
  precise : Bool
  /-- Those to whom he must transfer are the other members or persons that the clause names or makes certain. -/
  acquirerDetermined : Bool
  /-- It lets the member obtain the real value. -/
  realValue : Bool
  /-- Put in later, by a change of the statutes. -/
  addedLater : Bool
  /-- Every member on whom it lays a duty or whose rights it touches has agreed. -/
  allAffectedAgree : Bool
  /-- S.A.: the shares are registered ones. -/
  registeredShares : Bool
  deriving DecidableEq, Repr

/-- Whether the clause can stand in the statutes and in the register, and so bind every member and the company.
    S.L.: [RD:1996:1784 art. 188] «Serán inscribibles en el Registro Mercantil las cláusulas estatutarias que impongan al socio la obligación de transmitir sus participaciones a los demás socios o a terceras personas determinadas cuando concurran circunstancias expresadas de forma clara y precisa en los estatutos.» «Serán inscribibles cualesquiera cláusulas que restrinjan la transmisión de todas o de algunas de las participaciones sociales, sin más limitaciones que las establecidas por la Ley.»
    «cuando expresen de forma precisa las transmisiones en las que exista la preferencia, así como las condiciones de ejercicio de aquel derecho y el plazo máximo para realizarlo»
    S.A.: no rule on a duty to transfer, but [RD:1996:1784 art. 123] «se expresarán de forma precisa las transmisiones en las que existe la preferencia» «No podrán inscribirse en el Registro Mercantil las restricciones estatutarias que impidan al accionista obtener el valor real de las acciones.» and [RDLEG:2010:1 art. 123] «cuando recaigan sobre acciones nominativas y estén expresamente impuestas por los estatutos»
    Added later: [RDLEG:2010:1 art. 291] «Cuando la modificación de los estatutos implique nuevas obligaciones para los socios deberá adoptarse con el consentimiento de los afectados.» [RDLEG:2010:1 art. 292] «Cuando la modificación afecte a los derechos individuales de cualquier socio de una sociedad de responsabilidad limitada deberá adoptarse con el consentimiento de los afectados.»
    Reading adopted: a drag-along is a duty to transfer on a circumstance, the sale by the majority, to a person made certain by it; a tag-along limits the one who sells and gives a right to the others, so that it, like a right to buy first, needs the consent of those affected if it comes later: in an S.L. always; art. 292 leaves out the S.A., where a majority can bring in a limit on transfers and those who did not vote for it are free of it for three months only ([RDLEG:2010:1 art. 123] «no quedarán sometidos a él durante un plazo de tres meses a contar desde la publicación del acuerdo en el Boletín Oficial del Registro Mercantil»).
    A duty to sell in an S.A. is held to the limits of art. 123 as if it were a restriction. For an S.A. `none` on the clauses that oblige to sell: no text allows or forbids them, only the general freedom of art. 28 speaks for them.
    For an S.L. the real value is not asked for by art. 188; what is asked is in `Business/Shares`. -/
def ExitTerm.inStatutes (t : ExitTerm) : Option Bool :=
  if !t.precise then some false
  else match t.clause, t.kind with
    | .dragAlong, .limited | .saleOnEvent, .limited => some (t.acquirerDetermined && (!t.addedLater || t.allAffectedAgree))
    | .tagAlong, .limited | .preemption, .limited => some (!t.addedLater || t.allAffectedAgree)
    | .dragAlong, _ | .saleOnEvent, _ => if !t.registeredShares || !t.realValue || (t.addedLater && !t.allAffectedAgree) then some false else none
    | .tagAlong, _ | .preemption, _ => some (t.registeredShares && t.realValue)

/-- A drag-along in the statutes of an S.L. from the start, precise: good. Added by a majority against one member: not. In an S.A.: no text. -/
theorem drag_along_examples :
    let t : ExitTerm := ⟨.dragAlong, .limited, true, true, true, false, false, true⟩
    t.inStatutes = some true ∧ { t with addedLater := true }.inStatutes = some false ∧ { t with addedLater := true, allAffectedAgree := true }.inStatutes = some true ∧ { t with kind := .stock }.inStatutes = none ∧
    { t with precise := false }.inStatutes = some false := by decide

/-- FINDING: a right of the others to buy first, or to sell along, written in later against the vote of a member: void against him in an S.L., in an S.A. it binds him after three months. -/
theorem later_preemption_differs :
    let t : ExitTerm := ⟨.preemption, .limited, true, true, true, true, false, true⟩
    t.inStatutes = some false ∧ { t with kind := .stock }.inStatutes = some true := by decide

/-- In both kinds of company nobody is dragged by a majority that writes the duty in later. -/
theorem no_new_duty_without_consent (t : ExitTerm) (h : t.addedLater = true) (k : t.allAffectedAgree = false) (c : t.clause = .dragAlong ∨ t.clause = .saleOnEvent) : t.inStatutes = some false := by
  rcases t with ⟨cl, kd, p, a, r, l, g, n⟩
  simp only at h k c; subst h k
  rcases c with c | c <;> subst c <;> cases kd <;> cases p <;> cases a <;> cases r <;> cases n <;> rfl

/-- The regulation speaks of a duty to sell together in one case only, companies of a group that must consolidate its accounts: [RD:1996:1784 art. 175] «El pacto que establezca la obligación de venta conjunta por los socios de las partes sociales de las sociedades que se encuentren vinculadas entre sí por poseer unidad de decisión y estar obligadas a consolidación contable.» The same stands for the S.A.: [RD:1996:1784 art. 114] «El pacto que establezca la obligación de venta conjunta».
    For the usual company outside a group the duty has to be brought under art. 188, which exists for the S.L. only. `none`: no express rule. -/
def jointSaleNamedFor (_k : Kind) (groupMustConsolidate : Bool) : Option Bool := if groupMustConsolidate then some true else none
/-- FINDING: the duty to sell together has an express rule for groups that consolidate and none for the usual company. -/
theorem joint_sale_named_for_groups_only : jointSaleNamedFor .limited true = some true ∧ jointSaleNamedFor .limited false = none := by decide

/-- Whether a clause may oblige a member to transfer a number other than the one he offered. `heOfferedSome`: he had offered some himself. A limit on the clause where a member offers his own participations: [RDLEG:2010:1 art. 108] «Serán nulas las cláusulas estatutarias por las que el socio que ofrezca la totalidad o parte de sus participaciones quede obligado a transmitir un número diferente al de las ofrecidas.» Reading adopted: it protects the one who offers, so it does not touch a drag-along, where the one dragged has offered nothing; it does strike out *who sells any must sell all*. S.A.: [RD:1996:1784 art. 123] «queden obligados a transmitir un número de acciones distinto a aquél para el que solicitan la autorización» -/
def mustSellOtherNumber (heOfferedSome : Bool) : Bool := !heOfferedSome

/-- Where the same clause stands only in an agreement among members, and one of them sells against it: the sale is good for the company; the others have a claim on the contract against him.
    [RDLEG:2010:1 art. 112] «Las transmisiones de participaciones sociales que no se ajusten a lo previsto en la ley o, en su caso, a lo establecido en los estatutos no producirán efecto alguno frente a la sociedad.» It names the act and the statutes, not agreements. [CC art. 1257] «Los contratos sólo producen efecto entre las partes que los otorgan y sus herederos»
    For an S.A.: [RDLEG:2010:1 art. 123] «Solo serán válidas frente a la sociedad las restricciones o condicionamientos a la libre transmisibilidad de las acciones cuando» they are in the statutes. An agreement in the register of a start-up: `none`, as in `bindsCompany`. -/
structure SaleAgainstClause where
  place : Place
  clauseGood : Bool
  /-- The seller has signed the agreement, or is an heir of one who did. -/
  sellerBound : Bool
def SaleAgainstClause.goodForCompany (s : SaleAgainstClause) : Option Bool :=
  match s.place with
  | .statutes => some (!s.clauseGood)
  | .reserved => some true
  | .registeredByStartUp => none
def SaleAgainstClause.sellerInBreach (s : SaleAgainstClause) : Bool := s.clauseGood && (s.sellerBound || decide (s.place = .statutes))

/-- The agreement gives a claim, the statutes give the shares. -/
theorem agreement_gives_only_a_claim : (SaleAgainstClause.mk .reserved true true).goodForCompany = some true ∧ (SaleAgainstClause.mk .reserved true true).sellerInBreach = true ∧ (SaleAgainstClause.mk .statutes true false).goodForCompany = some false := by decide

/-- How an agreement can be given force through the statutes. -/
inductive Support where
  /-- Penalty clause in the statutes for a duty agreed and registered: [RD:1996:1784 art. 175] «Las cláusulas penales en garantía de obligaciones pactadas e inscritas, especialmente si están contenidas en protocolo familiar publicado» -/
  | penaltyInStatutes (dutyRegistered : Bool)
  /-- Ancillary duty of each member to keep the agreement. [RDLEG:2010:1 art. 86] «expresando su contenido concreto y determinado» For start-ups an act says so: [L:2022:28 art. 11] «serán inscribibles las cláusulas estatutarias que incluyan una prestación accesoria de suscribir las disposiciones de los pactos de socios en las empresas emergentes, siempre que el contenido del pacto esté identificado de forma que lo puedan conocer no solo los socios que lo hayan suscrito sino también los futuros socios» -/
  | ancillaryDuty (startUp contentKnownToFutureMembers : Bool)
  deriving DecidableEq, Repr

/-- `none`: outside start-ups no text says whether the duty to keep a reserved agreement is concrete enough. -/
def Support.canBeRegistered : Support → Option Bool
  | .penaltyInStatutes r => some r
  | .ancillaryDuty startUp known => if !known then some false else if startUp then some true else none

/-- The value, for transfers between living persons. The act forbids the statutes of an S.L. to leave the valuation to the auditor of the company; the regulation of 1996 still lets those of an S.A. do it. [RDLEG:2010:1 art. 107] «En los estatutos no podrá atribuirse al auditor de cuentas de la sociedad la fijación del valor que tuviera que determinarse a los efectos de su transmisión.» [RD:1996:1784 art. 123] «Los estatutos podrán establecer que el valor real sea fijado por el auditor de cuentas de la sociedad» On death the act shuts him out in an S.A. too: [RDLEG:2010:1 art. 124] «un experto independiente, distinto al auditor de la sociedad» -/
def auditorMayValue (k : Kind) : Bool := decide (k ≠ .limited)
/-- FINDING: the auditor of the company may value shares sold between living persons and may not value participations. -/
theorem auditor_values_shares_only : auditorMayValue .limited = false ∧ auditorMayValue .stock = true := by decide

/-- A ban on transfers can last five years in an S.L. and two in an S.A., the second by the regulation alone: the act has no number for shares, only the bar on making them practically untransferable. Years from the foundation; in an S.L. participations from an increase of capital count from the deed of the increase, and a ban without end is good if every member can leave at any time and all consented to it (`Business/Shares`). [RDLEG:2010:1 art. 108] «durante un período de tiempo no superior a cinco años a contar desde la constitución de la sociedad» [RD:1996:1784 art. 123] «durante un período de tiempo no superior a dos años a contar desde la fecha de constitución de la sociedad» -/
def lockUpYears (k : Kind) : Nat := if k = .limited then 5 else 2
/-- FINDING: a ban on transfers can last five years in an S.L. and two in an S.A. -/
theorem lock_up_differs : lockUpYears .limited = 5 ∧ lockUpYears .stock = 2 := by decide

/-! ## Listed companies -/

/-- What an agreement about shares of a listed company is about. -/
inductive Subject where
  | votingInMeetings
  | transferOfShares
  /-- The same for bonds that can be turned into shares. -/
  | convertibleBonds
  | anythingElse
  deriving DecidableEq, Repr

/-- Whether the rules on publicity apply. [RDLEG:2010:1 art. 530] «se entienden por pactos parasociales aquellos pactos que incluyan la regulación del ejercicio del derecho de voto en las juntas generales o que restrinjan o condicionen la libre transmisibilidad de las acciones en las sociedades anónimas cotizadas»
    [RDLEG:2010:1 art. 534] «Lo dispuesto en los artículos anteriores será de aplicación a los pactos parasociales entre socios o miembros de una entidad que ejerza el control sobre una sociedad cotizada.» -/
def mustBePublished (s : Subject) (companyListed controlsAListedCompany : Bool) : Bool := decide (s ≠ .anythingElse) && (companyListed || controlsAListedCompany)

/-- Steps of the publicity. [RDLEG:2010:1 art. 531] «habrá de ser comunicada con carácter inmediato a la propia sociedad y a la Comisión Nacional del Mercado de Valores» «el documento en el que conste el pacto parasocial deberá ser depositado en el Registro Mercantil en el que la sociedad esté inscrita» «El pacto parasocial deberá publicarse como hecho relevante.» -/
structure Publicity where
  toldCompany : Bool
  toldCommission : Bool
  deposited : Bool
  published : Bool
  /-- [RDLEG:2010:1 art. 535] «Cuando la publicidad pueda ocasionar un grave daño a la sociedad, la Comisión Nacional del Mercado de Valores, a solicitud de los interesados, podrá acordar, mediante resolución motivada, que no se dé publicidad alguna a un pacto parasocial que le haya sido comunicado» It sets the time of the secret. -/
  exemptedUntil : Option Date

/-- Whether the agreement has effect as to votes and transfers, also among those who signed. [RDLEG:2010:1 art. 533] «En tanto no tengan lugar las comunicaciones, el depósito y la publicación como hecho relevante, el pacto parasocial no producirá efecto alguno en cuanto a las referidas materias.» Reading adopted: an exemption stands in the place of the steps it covers. -/
def effective (s : Subject) (companyListed controlsAListedCompany : Bool) (p : Publicity) (today : Date) : Bool :=
  !mustBePublished s companyListed controlsAListedCompany ||
    (p.toldCommission && ((p.toldCompany && p.deposited && p.published) || (match p.exemptedUntil with | none => false | some d => decide (today ≤ d))))

/-- An agreement on votes that nobody published: worth something among the members of an ordinary company, nothing in a listed one. -/
theorem secret_agreement :
    let p : Publicity := ⟨false, false, false, false, none⟩
    effective .votingInMeetings false false p ⟨2026, 9, 1⟩ = true ∧ effective .votingInMeetings true false p ⟨2026, 9, 1⟩ = false ∧ effective .votingInMeetings false true p ⟨2026, 9, 1⟩ = false ∧
    effective .anythingElse true false p ⟨2026, 9, 1⟩ = true := by decide

/-- No secret from the supervisor: without the communication to it nothing makes the agreement effective. -/
theorem commission_must_know (s : Subject) (l c : Bool) (h : mustBePublished s l c = true) (p : Publicity) (hp : p.toldCommission = false) (d : Date) : effective s l c p d = false := by
  simp [effective, h, hp]

/-! ## Family protocol -/

/-- Request to have a family protocol mentioned in the register or published on the site. [RD:2007:171 art. 2] «se entiende por protocolo familiar aquel conjunto de pactos suscritos por los socios entre sí o con terceros con los que guardan vínculos familiares que afectan una sociedad no cotizada» «La sociedad sólo podrá publicar un único protocolo, suscrito por sus socios» «Publicada la existencia de un protocolo no podrá reflejarse en el Registro Mercantil la
    constancia de otro diferente si no se expresare en la solicitud que el que pretende su acceso al registro, es una modificación o sustitución del publicado.»
    [RD:2007:171 art. 3] «el órgano de administración deberá contar con el consentimiento expreso de los afectados cuyos datos sean incluidos en el protocolo»
    [RD:2007:171 art. 4] «El órgano de administración de las sociedades mercantiles de personas o de capital no cotizadas, podrá acordar la publicación» -/
structure Protocol where
  listed : Bool
  requestedByDirectors : Bool
  consentOfPersonsNamed : Bool
  earlierPublished : Bool
  saidToReplaceIt : Bool

/-- [RD:2007:171 art. 5] «En ningún caso podrá ser exigida por el Registrador la presentación del mismo ni será objeto de calificación su contenido, sin perjuicio de que el Registrador deberá comprobar que es accesible en el sitio a que se refiere el apartado anterior y que no existe otro protocolo anterior, salvo que sea modificación o sustitución de éste y así lo haga constar el órgano de administración.» -/
def Protocol.canBeMentioned (p : Protocol) : Bool := !p.listed && p.requestedByDirectors && p.consentOfPersonsNamed && (!p.earlierPublished || p.saidToReplaceIt)

/-- Members cannot force it. [RD:2007:171 art. 2] «La publicidad del protocolo tiene siempre carácter voluntario para la sociedad.»
    [RD:2007:171 art. 3] «El órgano de administración será el responsable de la publicación o no del mismo en atención al interés social.» -/
theorem only_directors_publish (p : Protocol) (h : p.requestedByDirectors = false) : p.canBeMentioned = false := by simp [Protocol.canBeMentioned, h]

/-- An old protocol counts as in force until it is brought up to date. [RD:2007:171 art. 3] «A falta de esta actualización se presume la vigencia del protocolo familiar.» -/
def presumedInForce (published updated : Bool) : Bool := published && !updated

/-- Publication tells third parties that a protocol exists, but the act gives it no effect on the company: a published protocol is no longer secret, yet neither this decree nor the companies act says whether it still is an agreement kept *reservado*. For listed companies art. 533 answers the question the other way round, no effect without publication. Here `none` where the text has no answer. -/
def protocolBindsCompany (published : Bool) : Option Bool := if published then none else some false

/-- FINDING: whether a published family protocol binds the company no text says. -/
theorem publication_leaves_question_open : protocolBindsCompany false = some false ∧ protocolBindsCompany true = none := ⟨rfl, rfl⟩

end SpanishLaw.Business.ShareholderAgreements
