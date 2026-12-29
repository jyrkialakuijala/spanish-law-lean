import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Directors: organisation, appointment, term, pay, power to bind, board

Rules on directors of S.L. and S.A. that are not listed. Listed companies have stricter rules on the board and the pay (arts. 529 bis and following),
which are not modelled. Duties and liability are in `Business/DirectorDuties`, liability for debts in `Business/Dissolution`.

COVERS RDLEG:2010:1 209-224, 233-235, 242-252
LEFT OUT RDLEG:2010:1 209, 211, 216: competence in general, number of directors, substitutes
LEFT OUT RDLEG:2010:1 235, 250: where notices to the company go, book of minutes
LEFT OUT RDLEG:2010:1 219: contents of the resolution on pay in shares
LEFT OUT RDLEG:2010:1 249: attorneys whom the board may appoint besides
-/

namespace SpanishLaw.Business.Directors

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Organisation -/

inductive Management where
  | sole
  /-- *Solidarios*: each acts alone. -/
  | several (n : Nat)
  /-- *Mancomunados* or *conjuntos*. -/
  | joint (n : Nat)
  /-- *Consejo de administración*. -/
  | board (n : Nat)
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 210] «La administración de la sociedad se podrá confiar a un administrador único, a varios administradores que actúen de forma solidaria o de forma conjunta o a un consejo de administración.» «En la
    sociedad anónima, cuando la administración conjunta se confíe a dos administradores, éstos actuarán de forma mancomunada y, cuando se confíe a más de dos administradores, constituirán consejo de administración.»
    [RDLEG:2010:1 art. 242] «El consejo de administración estará formado por un mínimo de tres miembros.» «En la sociedad de responsabilidad limitada, en caso de consejo de administración, el número máximo de los
    componentes del consejo no podrá ser superior a doce.» -/
def Management.allowed (m : Management) (k : Kind) : Bool :=
  match m with
  | .sole => true
  | .several n => decide (2 ≤ n)
  | .joint n => if k.stockRules then decide (n = 2) else decide (2 ≤ n)
  | .board n => decide (3 ≤ n) && (k.stockRules || decide (n ≤ 12))

/-- Three joint directors are a board in the S.A. and may stay joint directors in the S.L.; a board of thirteen is for the S.A. alone. -/
theorem organisation_differs :
    (Management.joint 3).allowed .stock = false ∧ (Management.joint 3).allowed .limited = true ∧
    (Management.board 13).allowed .stock = true ∧ (Management.board 13).allowed .limited = false ∧ (Management.board 2).allowed .stock = false := by decide

/-- Whether the meeting may pass from one way of managing to another without amending the statutes. [RDLEG:2010:1 art. 210] «En la sociedad de responsabilidad limitada los estatutos sociales podrán establecer distintos modos de organizar la
    administración atribuyendo a la junta de socios la facultad de optar alternativamente por cualquiera de ellos sin necesidad de modificación estatutaria.» -/
def changeWithoutAmendment (k : Kind) (alternativesInStatutes : Bool) : Bool := decide (k = .limited) && alternativesInStatutes

/-! ## Power to bind -/

/-- How many directors must sign so that the company is bound. [RDLEG:2010:1 art. 233] «En la sociedad de capital la representación de la sociedad, en juicio o fuera de él, corresponde a los administradores en la forma determinada por los
    estatutos, sin perjuicio de lo dispuesto en el apartado siguiente.» «a) En el caso de administrador único, el poder de representación corresponderá necesariamente a éste. b) En caso de varios administradores solidarios, el poder de
    representación corresponde a cada administrador, sin perjuicio de las disposiciones estatutarias o de los acuerdos de la junta sobre distribución de facultades, que tendrán un alcance meramente interno. c) En la sociedad de
    responsabilidad limitada, si hubiera más de dos administradores conjuntos, el poder de representación se ejercerá mancomunadamente al menos por dos de ellos en la forma determinada en los estatutos.Si la sociedad fuera anónima, el poder de
    representación se ejercerá mancomunadamente.» `jointInStatutes`: signatures that the statutes ask of the joint directors. For a board the result is `none`: it acts as a body, unless the statutes give the power to members. -/
def signaturesNeeded (m : Management) (jointInStatutes : Nat) : Option Nat :=
  match m with
  | .sole | .several _ => some 1
  | .joint n => some (if n ≤ 2 then n else min n (max 2 jointInStatutes))
  | .board _ => none

/-- [RDLEG:2010:1 art. 233] «En el caso de consejo de administración, el poder de representación corresponde al propio consejo, que actuará colegiadamente. No obstante, los estatutos podrán atribuir el poder de representación a uno o varios miembros
    del consejo a título individual o conjunto.» -/
def memberBindsForBoard (statutesGiveHimPower delegate : Bool) : Bool := statutesGiveHimPower || delegate

/-- One signature never suffices among joint directors, whatever the statutes say. -/
theorem joint_needs_two (n s : Nat) (h : 2 ≤ n) : ∃ k, signaturesNeeded (.joint n) s = some k ∧ 2 ≤ k ∧ k ≤ n := by
  refine ⟨_, rfl, ?_⟩; split <;> omega

inductive Act where
  | withinPurpose
  /-- Within the purpose but against a limit in the statutes, a resolution or the appointment. -/
  | beyondInternalLimit
  | outsidePurpose
  deriving DecidableEq, Repr

/-- Whether the company is bound by an act of directors with power to represent it. [RDLEG:2010:1 art. 234] «Cualquier limitación de las facultades representativas de los administradores, aunque se halle inscrita en el Registro Mercantil, será
    ineficaz frente a terceros.» «La sociedad quedará obligada frente a terceros que hayan obrado de buena fe y sin culpa grave, aún cuando se desprenda de los estatutos inscritos en el Registro Mercantil que el acto no está comprendido en el
    objeto social.» -/
def Act.bindsCompany (a : Act) (goodFaith : Finding) (thirdPartyFault : Fault) : Option Bool :=
  match a with
  | .withinPurpose | .beyondInternalLimit => some true
  | .outsidePurpose => if thirdPartyFault.atLeastGross then some false else goodFaith.decide true false

/-- The first sentence on limits asks for no good faith, the second on the purpose does: as the text stands, a third party who knows that the sale of the building needed the consent of the meeting is protected, one who knows that it lies outside the
    purpose is not. -/
theorem knowledge_matters_only_outside_purpose :
    Act.beyondInternalLimit.bindsCompany .denied .intent = some true ∧ Act.outsidePurpose.bindsCompany .denied .none = some false := by decide

/-! ## Who can be a director -/

structure Candidate where
  minorNotEmancipated : Bool
  judiciallyIncapacitated : Bool
  /-- Disqualified under the insolvency law, and the period is still running. -/
  disqualifiedInInsolvency : Bool
  /-- Convicted of one of the offences named. -/
  convicted : Bool
  mayNotTradeByOffice : Bool
  /-- Official whose functions relate to the business of the company. -/
  officialInSameField : Bool
  judge : Bool
  otherIncompatibility : Bool
  member : Bool

/-- [RDLEG:2010:1 art. 213] «No pueden ser administradores los menores de edad no emancipados, los judicialmente incapacitados, las personas inhabilitadas conforme a la Ley Concursal mientras no haya concluido el período de inhabilitación fijado en la sentencia
    de calificación del concurso y los condenados por delitos contra la libertad, contra el patrimonio o contra el orden socioeconómico, contra la seguridad colectiva, contra la Administración de Justicia o por cualquier clase de falsedad, así como
    aquéllos que por razón de su cargo no puedan ejercer el comercio.» «Tampoco podrán ser administradores los funcionarios al servicio de la Administración pública con funciones a su cargo que se relacionen con las actividades propias de las sociedades de
    que se trate, los jueces o magistrados y las demás personas afectadas por una incompatibilidad legal.» -/
def Candidate.barred (c : Candidate) : Bool :=
  c.minorNotEmancipated || c.judiciallyIncapacitated || c.disqualifiedInInsolvency || c.convicted || c.mayNotTradeByOffice || c.officialInSameField || c.judge ||
    c.otherIncompatibility

/-- [RDLEG:2010:1 art. 212] «Salvo disposición contraria de los estatutos, para ser nombrado administrador no se requerirá la condición de socio.»
    [RDLEG:2010:1 art. 252] «El nuevo administrador asumirá la condición de socio colectivo desde el momento en que acepte el nombramiento.» So in a partnership by shares the appointment makes the unlimited partner, and nothing more is asked of the candidate here. -/
def Candidate.eligible (c : Candidate) (statutesAskForMember : Bool) : Bool := !c.barred && (c.member || !statutesAskForMember)

/-- [RDLEG:2010:1 art. 212] «Los administradores de la sociedad de capital podrán ser personas físicas o jurídicas.»
    [RDLEG:2010:1 art. 212-bis] «será necesario que ésta designe a una sola persona natural para el ejercicio permanente de las funciones propias del cargo» «La revocación de su representante por la persona jurídica administradora no producirá efecto en
    tanto no designe a la persona que le sustituya.» In listed companies only natural persons (art. 529 bis); not modelled. -/
def companyAsDirectorInOrder (naturalPersonsNamed : Nat) : Bool := decide (naturalPersonsNamed = 1)

/-- [RDLEG:2010:1 art. 214] «La competencia para el nombramiento de los administradores corresponde a la junta de socios sin más excepciones que las establecidas en la ley.» «El nombramiento de los administradores surtirá efecto desde el momento de su
    aceptación.» -/
def appointedFrom (byMeeting coOpted : Bool) (accepted : Option Date) : Option Date := if byMeeting || coOpted then accepted else none

/-- [RDLEG:2010:1 art. 215] «La presentación a la inscripción deberá realizarse dentro de los diez días siguientes a la fecha de la aceptación.» -/
def registrationDue (accepted : Date) : Date := civilExpiry accepted (.days 10)

/-- Filling a vacancy by the board itself. [RDLEG:2010:1 art. 244] «En la sociedad anónima si durante el plazo para el que fueron nombrados los administradores se produjesen vacantes sin que existieran suplentes, el consejo podrá designar entre los
    accionistas las personas que hayan de ocuparlas hasta que se reúna la primera junta general.» -/
def coOptionAllowed (k : Kind) (duringTerm noSubstitute isShareholder : Bool) : Bool := k.stockRules && duringTerm && noSubstitute && isShareholder

/-- Seats that a group of shares may fill in an S.A.; `board` is the number of members. [RDLEG:2010:1 art. 243] «las acciones que voluntariamente se agrupen, hasta constituir una cifra del capital social igual o superior a la que resulte de dividir este último por el
    número de componentes del consejo, tendrán derecho a designar los que, superando fracciones enteras, se deduzcan de la correspondiente proporción» «las acciones así agrupadas no intervendrán en la votación de los restantes componentes del
    consejo» -/
def proportionalSeats (k : Kind) (grouped capital : Nat) (board : Nat) : Nat := if k.stockRules then grouped * board / capital else 0

theorem seats_example :
    proportionalSeats .stock 20 100 5 = 1 ∧ proportionalSeats .stock 19 100 5 = 0 ∧ proportionalSeats .stock 45 100 5 = 2 ∧ proportionalSeats .limited 49 100 5 = 0 := by decide

/-- Two separate groups never take more seats than one group of both. -/
theorem grouping_together_is_no_worse (a b c n : Nat) :
    proportionalSeats .stock a c n + proportionalSeats .stock b c n ≤ proportionalSeats .stock (a + b) c n := by
  simp only [proportionalSeats, Kind.stockRules, ↓reduceIte]
  rcases Nat.eq_zero_or_pos c with h | h
  · simp [h]
  · rw [Nat.le_div_iff_mul_le h, Nat.add_mul]
    have x := Nat.div_mul_le_self (a * n) c
    have y := Nat.div_mul_le_self (b * n) c
    rw [Nat.add_mul]; omega

/-! ## Term and removal -/

/-- Whether a clause on the term is allowed, in months; `none` for no term. [RDLEG:2010:1 art. 221] «Los administradores de la sociedad de responsabilidad limitada ejercerán su cargo por tiempo indefinido, salvo que los estatutos establezcan un plazo
    determinado» «Los administradores de la sociedad anónima ejercerán el cargo durante el plazo que señalen los estatutos sociales, que no podrá exceder de seis años y deberá ser igual para todos ellos.» -/
def termAllowed (k : Kind) (months : Option Nat) (sameForAll : Bool) : Bool :=
  if k.stockRules then sameForAll && match months with | none => false | some m => decide (m ≤ 72) else true

/-- End of the appointment. `ordinaryDeadline` is the first day, not before the end of the term, on which the time for the meeting on the accounts runs out; `firstMeeting` the first general meeting held after the term. [RDLEG:2010:1 art. 222] «El nombramiento de los
    administradores caducará cuando, vencido el plazo, se haya celebrado junta general o haya transcurrido el plazo para la celebración de la junta que ha de resolver sobre la aprobación de las cuentas del ejercicio anterior.» -/
def appointmentLapses (ordinaryDeadline : Date) (firstMeeting : Option Date) : Date :=
  match firstMeeting with
  | none => ordinaryDeadline
  | some m => Date.min m ordinaryDeadline

/-- Without any meeting the office does not go on for ever: it ends with the time for the ordinary meeting. -/
theorem lapse_never_later (d : Date) (m : Option Date) : appointmentLapses d m ≤ d := by
  cases m with
  | none => exact Date.le_refl _
  | some m => exact Date.min_le_right _ _

/-- Greatest majority that statutes may ask for the removal. [RDLEG:2010:1 art. 223] «Los administradores podrán ser separados de su cargo en cualquier momento por la junta general aun cuando la separación no conste en el orden del día.» «En la sociedad limitada los
    estatutos podrán exigir para el acuerdo de separación una mayoría reforzada que no podrá ser superior a los dos tercios de los votos correspondientes a las participaciones en que se divida el capital social.» Clause as a fraction of all votes; for the S.A. the article sets
    no limit. -/
def removalClauseAllowed (k : Kind) (num den : Nat) : Bool := k.stockRules || decide (3 * num ≤ 2 * den)

/-- Whether a resolution of removal stands. A clause that asks for good cause or for a mention in the agenda does not count. [RDLEG:2010:1 art. 223] «en cualquier momento por la junta general aun cuando la separación no conste en
    el orden del día» -/
def removalStands (majorityReached _inAgenda _causeAskedByStatutesShown : Bool) : Bool := majorityReached

theorem removal_clause_example :
    removalClauseAllowed .limited 2 3 = true ∧ removalClauseAllowed .limited 3 4 = false ∧ removalClauseAllowed .limited 1 1 = false := by decide

/-- Removal at the request of a single shareholder of an S.A. [RDLEG:2010:1 art. 224] «Los administradores que estuviesen incursos en cualquiera de las prohibiciones legales deberán ser inmediatamente destituidos, a solicitud de cualquier accionista, sin
    perjuicio de la responsabilidad en que puedan incurrir por su conducta desleal.» «tengan intereses opuestos a los de la sociedad cesarán en su cargo a solicitud de cualquier socio por acuerdo de la junta general» -/
inductive RemovalGround where
  | legalProhibition
  | opposedInterests (meetingAgrees : Bool)
  deriving DecidableEq, Repr

def removedAtRequest (k : Kind) : RemovalGround → Bool
  | .legalProhibition => k.stockRules
  | .opposedInterests agrees => k.stockRules && agrees

/-- Removal of a managing partner of a partnership by shares. [RDLEG:2010:1 art. 252] «La separación del cargo de administrador requerirá la modificación de los estatutos sociales. Si la separación tiene lugar sin justa causa el socio tendrá derecho a la
    indemnización de daños y perjuicios.» -/
def managingPartnerCompensated (justCause : Finding) : Option Bool := justCause.decide false true

/-- [RDLEG:2010:1 art. 252] «El cese del socio colectivo como administrador pone fin a su responsabilidad ilimitada con relación a las deudas sociales que se contraigan con posterioridad a la publicación de su inscripción en el Registro
    Mercantil.» -/
def formerManagingPartnerLiable (published : Option Date) (debt : Date) : Bool := match published with | none => true | some p => decide (debt ≤ p)

/-! ## Pay -/

/-- How a director is to be paid as such. -/
structure PayScheme where
  /-- System in the statutes. -/
  inStatutes : Bool
  /-- Greatest sum for all directors in a year, approved by the meeting. -/
  maximum : Option NatCents
  /-- Part of the sum that is a share in the profit. -/
  fromProfit : NatCents
  /-- S.L.: profit that can be distributed; S.A.: net profit after the legal and statutory reserve. -/
  profitBase : NatCents
  /-- S.A.: dividend granted to the shareholders and their nominal capital. -/
  dividend : NatCents
  nominalCapital : NatCents

/-- Whether pay for the office may be paid. [RDLEG:2010:1 art. 217] «El cargo de administrador es gratuito, a menos que los estatutos sociales establezcan lo contrario determinando el sistema de remuneración.» «El importe máximo de la remuneración anual del conjunto de los
    administradores en su condición de tales deberá ser aprobado por la junta general y permanecerá vigente en tanto no se apruebe su modificación. Salvo que la junta general determine otra cosa, la distribución de la retribución entre los distintos administradores se
    establecerá por acuerdo de éstos»
    [RDLEG:2010:1 art. 218] «En la sociedad de responsabilidad limitada, el porcentaje máximo de participación en ningún caso podrá ser superior al diez por ciento de los beneficios repartibles entre los socios.» «En la sociedad anónima, la participación solo podrá ser
    detraída de los beneficios líquidos y después de estar cubiertas las atenciones de la reserva legal y de la estatutaria y de haberse reconocido a los accionistas un dividendo del cuatro por ciento del valor nominal de las acciones o el tipo más alto que los estatutos
    hayan establecido.» A higher rate of the statutes is not modelled. -/
def payAllowed (k : Kind) (s : PayScheme) (totalPaid : NatCents) : Bool :=
  decide (totalPaid = 0) ||
  (s.inStatutes && (match s.maximum with | none => false | some m => decide (totalPaid ≤ m)) &&
    (decide (s.fromProfit = 0) ||
      if k.stockRules then decide (s.fromProfit ≤ s.profitBase) && decide (4 * s.nominalCapital ≤ 100 * s.dividend)
      else decide (10 * s.fromProfit ≤ s.profitBase)))

/-- Silent statutes: no pay for the office, whatever the meeting resolves. -/
theorem silent_statutes_no_pay (k : Kind) (s : PayScheme) (h : s.inStatutes = false) (t : NatCents) (p : t ≠ 0) : payAllowed k s t = false := by
  simp [payAllowed, h, p]

theorem profit_share_example :
    let s : PayScheme := ⟨true, some (euros 50000), euros 12000, euros 100000, 0, euros 60000⟩
    payAllowed .limited s (euros 12000) = false ∧ payAllowed .limited { s with fromProfit := euros 10000 } (euros 10000) = true ∧
    payAllowed .stock s (euros 12000) = false ∧ payAllowed .stock { s with dividend := euros 2400 } (euros 12000) = true := by decide

/-- [RDLEG:2010:1 art. 217] «f) indemnizaciones por cese, siempre y cuando el cese no estuviese motivado por el incumplimiento de las funciones de administrador» «La remuneración de los administradores deberá en todo caso guardar una proporción razonable con la importancia
    de la sociedad, la situación económica que tuviera en cada momento y los estándares de mercado de empresas comparables.» -/
def severanceAllowed (removedForBreach : Bool) (reasonableProportion : Finding) : Option Bool :=
  if removedForBreach then some false else reasonableProportion.decide true false

/-- Whether pay in shares or options is in order. [RDLEG:2010:1 art. 219] «deberá preverse expresamente en los estatutos sociales y su aplicación requerirá un acuerdo de la junta general de accionistas» -/
def sharePayInOrder (inStatutes resolvedByMeeting : Bool) : Bool := inStatutes && resolvedByMeeting

/-- Whether a contract for services between an S.L. and its director needs the meeting. [RDLEG:2010:1 art. 220] «En la sociedad de responsabilidad limitada el establecimiento o la modificación de cualquier clase de relaciones de prestación de servicios o de obra entre la
    sociedad y uno o varios de sus administradores requerirán acuerdo de la junta general.» -/
def serviceContractNeedsMeeting (k : Kind) : Bool := decide (k = .limited)

/-! ## The board -/

/-- Whether the board can decide: present or represented members. [RDLEG:2010:1 art. 247] «el número de consejeros previsto en los estatutos, siempre que alcancen, como mínimo, la mayoría de los vocales» «cuando concurran a la reunión, presentes o representados, la mayoría
    de los vocales» `statutes`: greater number in the statutes of an S.L.; the article names none for the S.A. -/
def boardQuorum (k : Kind) (present members : Nat) (statutes : Nat) : Bool := decide (members < 2 * present) && (k.stockRules || decide (statutes ≤ present))

/-- [RDLEG:2010:1 art. 248] «los acuerdos del consejo de administración se adoptarán por mayoría absoluta de los consejeros concurrentes a la sesión»
    [RDLEG:2010:1 art. 245] «el modo de deliberar y adoptar acuerdos por mayoría» For the S.L. the statutes say how; the result here is for the S.A. -/
def boardResolution (inFavour present : Nat) : Bool := decide (present < 2 * inFavour)

/-- With five members, three present and two in favour, a minority of the board decides; an abstention counts against. -/
theorem two_of_five_decide : boardQuorum .stock 3 5 0 = true ∧ boardResolution 2 3 = true ∧ boardResolution 2 4 = false := by decide

/-- [RDLEG:2010:1 art. 248] «En la sociedad anónima la votación por escrito y sin sesión sólo será admitida cuando ningún consejero se oponga a este procedimiento.» -/
def writtenBoardVoteAllowed (opponents : Nat) : Bool := decide (opponents = 0)

/-- [RDLEG:2010:1 art. 245] «En la sociedad anónima cuando los estatutos no dispusieran otra cosa, el consejo de administración podrá designar a su presidente» «El consejo de administración deberá reunirse, al menos, una vez al trimestre.» Meetings in the four quarters. -/
def meetsOftenEnough (perQuarter : List Nat) : Bool := perQuarter.all (fun n => decide (0 < n))

/-- Whether members may call the board themselves. [RDLEG:2010:1 art. 246] «Los administradores que constituyan al menos un tercio de los miembros del consejo podrán convocarlo, indicando el orden del día, para su celebración en la localidad donde radique el domicilio social, si,
    previa petición al presidente, éste sin causa justificada no hubiera hecho la convocatoria en el plazo de un mes.» -/
def membersMayCallBoard (asking members : Nat) (asked today : Date) (justifiedRefusal : Bool) : Bool :=
  decide (members ≤ 3 * asking) && decide (civilExpiry asked (.months 1) < today) && !justifiedRefusal

/-- Two thirds of all members, not of those present. [RDLEG:2010:1 art. 249] «La delegación permanente de alguna facultad del consejo de administración en la comisión ejecutiva o en el consejero delegado y la designación de los administradores que hayan de ocupar tales cargos
    requerirán para su validez el voto favorable de las dos terceras partes de los componentes del consejo y no producirán efecto alguno hasta su inscripción en el Registro Mercantil.» «Cuando los estatutos de la sociedad no dispusieran lo contrario» -/
def delegationEffective (inFavour members : Nat) (registered statutesForbid : Bool) : Bool :=
  decide (2 * members ≤ 3 * inFavour) && registered && !statutesForbid

/-- [RDLEG:2010:1 art. 249] «será necesario que se celebre un contrato entre este y la sociedad que deberá ser aprobado previamente por el consejo de administración con el voto favorable de las dos terceras partes de sus miembros. El consejero afectado deberá abstenerse de asistir
    a la deliberación y de participar en la votación. El contrato aprobado deberá incorporarse como anejo al acta de la sesión.» «El consejero no podrá percibir retribución alguna por el desempeño de funciones ejecutivas cuyas cantidades o conceptos no estén previstos en ese
    contrato.» -/
structure ExecutiveContract where
  inFavour : Nat
  members : Nat
  directorAbstained : Bool
  annexedToMinutes : Bool
  /-- Sum agreed for the year. -/
  agreed : NatCents

def ExecutiveContract.approved (c : ExecutiveContract) : Bool := decide (2 * c.members ≤ 3 * c.inFavour) && c.directorAbstained && c.annexedToMinutes
def ExecutiveContract.payDue (c : ExecutiveContract) : NatCents := if c.approved then c.agreed else 0

/-- The two thirds are counted on all members, while the director concerned must stay away: in the smallest board, of three, his contract needs both others, so that one of them can block it, whereas the
    delegation itself passes with his own vote. -/
theorem board_of_three (a : NatCents) (n : Nat) (h : n ≤ 2) :
    delegationEffective 2 3 true false = true ∧ ((ExecutiveContract.mk n 3 true true a).approved = true ↔ n = 2) := by
  constructor
  · decide
  · simp [ExecutiveContract.approved]; omega

/-- What the board cannot delegate. [RDLEG:2010:1 art. 249-bis] «El consejo de administración no podrá delegar en ningún caso las siguientes facultades» -/
inductive BoardPower where
  /-- [RDLEG:2010:1 art. 249-bis] «La supervisión del efectivo funcionamiento de las comisiones que hubiera constituido y de la actuación de los órganos delegados» -/
  | supervision
  /-- [RDLEG:2010:1 art. 249-bis] «La determinación de las políticas y estrategias generales de la sociedad.» -/
  | generalStrategy
  /-- [RDLEG:2010:1 art. 249-bis] «La autorización o dispensa de las obligaciones derivadas del deber de lealtad» -/
  | loyaltyWaiver
  | ownOrganisation
  /-- [RDLEG:2010:1 art. 249-bis] «La formulación de las cuentas anuales y su presentación a la junta general.» -/
  | drawingUpAccounts
  /-- [RDLEG:2010:1 art. 249-bis] «La formulación de cualquier clase de informe exigido por la ley al órgano de administración siempre y cuando la operación a que se refiere el informe no pueda ser delegada.» -/
  | reportsRequiredByLaw (operationDelegable : Bool)
  | appointingDelegatesAndTopManagers
  | payOfDirectors
  /-- [RDLEG:2010:1 art. 249-bis] «La convocatoria de la junta general de accionistas y la elaboración del orden del día y la propuesta de acuerdos.» -/
  | callingTheMeeting
  | ownSharePolicy
  /-- [RDLEG:2010:1 art. 249-bis] «Las facultades que la junta general hubiera delegado en el consejo de administración, salvo que hubiera sido expresamente autorizado por ella para subdelegarlas.» -/
  | delegatedByMeeting (mayPassOn : Bool)
  | dailyBusiness
  deriving DecidableEq, Repr

def BoardPower.delegable : BoardPower → Bool
  | .dailyBusiness => true
  | .delegatedByMeeting mayPassOn => mayPassOn
  | .reportsRequiredByLaw operationDelegable => operationDelegable
  | _ => false

/-- A general meeting called by the managing director alone is called by somebody who cannot have the power, however unanimous and registered the delegation. -/
theorem delegate_cannot_call_the_meeting : BoardPower.callingTheMeeting.delegable = false ∧ delegationEffective 5 5 true false = true := by decide

/-! ## Challenge of board resolutions -/

/-- Last day for the action. [RDLEG:2010:1 art. 251] «Los administradores podrán impugnar los acuerdos del consejo de administración o de cualquier otro órgano colegiado de administración, en el plazo de treinta días desde su adopción. Igualmente podrán impugnar tales acuerdos los
    socios que representen un uno por ciento del capital social, en el plazo de treinta días desde que tuvieren conocimiento de los mismos y siempre que no hubiere transcurrido un año desde su adopción.» In a listed company the share is one per thousand (art. 495).
    `none`: no right of challenge. -/
inductive BoardChallenger where
  | director
  | member (held capital : Nat) (knew : Date)
  deriving DecidableEq, Repr

def boardChallengeUntil (c : BoardChallenger) (adopted : Date) : Option Date :=
  match c with
  | .director => some (civilExpiry adopted (.days 30))
  | .member held capital knew =>
      if capital ≤ 100 * held then some (Date.min (civilExpiry knew (.days 30)) (civilExpiry adopted (.years 1))) else none

/-- A member who learns of the resolution late never has more than a year from its adoption. -/
theorem member_within_a_year (h c : Nat) (k a d : Date) (e : boardChallengeUntil (.member h c k) a = some d) : d ≤ civilExpiry a (.years 1) := by
  unfold boardChallengeUntil at e
  dsimp only at e
  split at e
  · cases e; exact Date.min_le_right _ _
  · cases e

theorem board_challenge_example :
    boardChallengeUntil .director ⟨2026, 3, 2⟩ = some ⟨2026, 4, 1⟩ ∧ boardChallengeUntil (.member 1 100 ⟨2027, 2, 20⟩) ⟨2026, 3, 2⟩ = some ⟨2027, 3, 2⟩ ∧
    boardChallengeUntil (.member 1 101 ⟨2026, 3, 5⟩) ⟨2026, 3, 2⟩ = none := by decide

end SpanishLaw.Business.Directors
