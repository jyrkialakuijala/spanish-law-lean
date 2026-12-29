import SpanishLaw.Business.Companies

/-!
# The general meeting: call, notice, attendance, proxies, information, minutes

For S.L. and S.A. whose shares are not listed; listed companies have shorter or stricter rules in arts. 495 to 527, of which only the ones named below are
modelled. Quorum, majorities, conflicts of interest and challenge are in `Business/Resolutions`.

COVERS RDLEG:2010:1 159-189, 191, 192, 195-197, 202, 203
LEFT OUT RDLEG:2010:1 163, 165, 180, 181, 191: ordinary and extraordinary meetings, presence of directors and others, chair and secretary
LEFT OUT RDLEG:2010:1 167: general duty of the directors to call when it is useful or due
LEFT OUT RDLEG:2010:1 495: other rules for listed companies
LEFT OUT RDLEG:2010:1 170: procedure of the clerk and the registrar who call the meeting
LEFT OUT RDLEG:2010:1 189: grouping of shares and distant vote
-/

namespace SpanishLaw.Business.Meetings

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## What the meeting decides -/

inductive Matter where
  /-- Accounts, use of the result, approval of the management. -/
  | accounts
  /-- Appointment and removal of directors, liquidators, auditors; action of liability against them. -/
  | officers
  | amendment
  | capitalChange
  | suppressionOfPreemption
  | essentialAsset
  | structuralChange
  | dissolution
  | finalBalance
  /-- Everyday or strategic management. -/
  | management
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 160] «Es competencia de la junta general deliberar y acordar sobre los siguientes asuntos: a) La aprobación de las cuentas anuales, la aplicación del resultado y la
    aprobación de la gestión social. b) El nombramiento y separación de los administradores, de los liquidadores y, en su caso, de los auditores de cuentas, así como el ejercicio de la
    acción social de responsabilidad contra cualquiera de ellos. c) La modificación de los estatutos sociales. d) El aumento y la reducción del capital social. e) La supresión o limitación
    del derecho de suscripción preferente y de asunción preferente. f) La adquisición, la enajenación o la aportación a otra sociedad de activos esenciales.» «g) La transformación, la fusión,
    la escisión o la cesión global de activo y pasivo. h) La disolución de la sociedad. i) La aprobación del balance final de liquidación. j) Cualesquiera otros asuntos que determinen la ley o
    los estatutos.»
    [RDLEG:2010:1 art. 159] «Todos los socios, incluso los disidentes y los que no hayan participado en la reunión, quedan sometidos a los acuerdos de la junta general.» -/
def Matter.belongsToMeeting (m : Matter) (statutesReserveIt : Bool) : Bool := decide (m ≠ .management) || statutesReserveIt

/-- Whether an asset is presumed essential. [RDLEG:2010:1 art. 160] «Se presume el carácter esencial del activo cuando el importe de la operación supere el veinticinco por ciento del valor de los
    activos que figuren en el último balance aprobado.» A presumption: below it an asset may still be essential. -/
def presumedEssential (price assetsInLastBalance : NatCents) : Bool := decide (assetsInLastBalance < 4 * price)

/-- Whether the meeting may give instructions on management. [RDLEG:2010:1 art. 161] «Salvo disposición contraria de los estatutos, la junta general de las sociedades de capital podrá impartir
    instrucciones al órgano de administración o someter a su autorización la adopción por dicho órgano de decisiones o acuerdos sobre determinados asuntos de gestión, sin perjuicio de lo
    establecido en el artículo 234.» Third parties are thus not touched. -/
def mayInstruct (statutesForbidIt : Bool) : Bool := !statutesForbidIt

/-- Whether a loan or guarantee of an S.L. for a member or director needs the meeting. [RDLEG:2010:1 art. 162] «En la sociedad de responsabilidad limitada la junta general, mediante acuerdo concreto
    para cada caso, podrá anticipar fondos, conceder créditos o préstamos, prestar garantías y facilitar asistencia financiera a sus socios y administradores.» «No será necesario el acuerdo de la
    junta general para realizar los actos anteriores en favor de otra sociedad perteneciente al mismo grupo.» -/
def loanNeedsMeeting (k : Kind) (toMemberOrDirector toGroupCompany : Bool) : Bool := decide (k = .limited) && toMemberOrDirector && !toGroupCompany

/-- [RDLEG:2010:1 art. 164] «se reunirá necesariamente dentro de los seis primeros meses de cada ejercicio, para, en su caso, aprobar la gestión social, las cuentas del ejercicio anterior y resolver
    sobre la aplicación del resultado» «La junta general ordinaria será válida aunque haya sido convocada o se celebre fuera de plazo.» `yearEnd` is the last day of the year to be
    approved. -/
def ordinaryMeetingUntil (yearEnd : Date) : Date := (yearEnd.addDays 1).addMonths 6 |>.addDays (-1)
def lateOrdinaryMeetingValid : Bool := true

theorem ordinary_meeting_dates :
    ordinaryMeetingUntil ⟨2025, 12, 31⟩ = ⟨2026, 6, 30⟩ ∧ ordinaryMeetingUntil ⟨2026, 8, 31⟩ = ⟨2027, 2, 28⟩ := by decide

/-! ## Who calls -/

/-- [RDLEG:2010:1 art. 166] «La junta general será convocada por los administradores y, en su caso, por los liquidadores de la sociedad.»
    [RDLEG:2010:1 art. 169] «podrá serlo, a solicitud de cualquier socio, previa audiencia de los administradores, por el Secretario judicial o Registrador mercantil del domicilio social»
    [RDLEG:2010:1 art. 171] «cualquiera de los administradores que permanezcan en el ejercicio del cargo podrá convocar la junta general con ese único objeto» -/
inductive Caller where
  | directors
  | liquidators
  | clerkOrRegistrar
  /-- A director who remains after the others died or left; `onlyToAppointDirectors` is the purpose of the call. -/
  | remainingDirector (onlyToAppointDirectors : Bool)
  | member
  deriving DecidableEq, Repr

def Caller.mayCall (c : Caller) (inLiquidation : Bool) : Bool :=
  match c with
  | .directors => !inLiquidation
  | .liquidators => inLiquidation
  | .clerkOrRegistrar => true
  | .remainingDirector only => only
  | .member => false

/-- Share of the capital that can make the directors call a meeting, in basis points. [RDLEG:2010:1 art. 168] «Los administradores deberán convocar la junta general cuando lo soliciten uno o varios socios que
    representen, al menos, el cinco por ciento del capital social, expresando en la solicitud los asuntos a tratar.»
    [RDLEG:2010:1 art. 495] «El porcentaje mínimo del cinco por ciento que determinadas disposiciones aplicables a las sociedades anónimas exigen para el ejercicio de ciertos derechos de los accionistas
    reconocidos en esta Ley será del tres por ciento en las sociedades cotizadas.» -/
def minorityShare (listed : Bool) : BasisPoints := if listed then 300 else 500

def minorityMayDemandMeeting (listed : Bool) (held capital : NatCents) (namesMatters : Bool) : Bool :=
  decide (minorityShare listed * capital ≤ 10000 * held) && namesMatters

/-- Last day for which the meeting demanded may be called. [RDLEG:2010:1 art. 168] «deberá ser convocada para su celebración dentro de los dos meses siguientes a la fecha en que se hubiere requerido
    notarialmente a los administradores para convocarla» -/
def demandedMeetingBy (notarialDemand : Date) : Date := civilExpiry notarialDemand (.months 2)

/-! ## Notice -/

inductive Notice where
  | website
  | gazetteAndNewspaper
  /-- An individual written message to every member. -/
  | individual
  deriving DecidableEq, Repr

/-- Whether the meeting is called in the right way. [RDLEG:2010:1 art. 173] «La junta general será convocada mediante anuncio publicado en la página web de la sociedad si ésta hubiera sido creada, inscrita y publicada en
    los términos previstos en el artículo 11 bis. Cuando la sociedad no hubiere acordado la creación de su página web o todavía no estuviera ésta debidamente inscrita y publicada, la convocatoria se publicará
    en el "Boletín Oficial del Registro Mercantil" y en uno de los diarios de mayor circulación en la provincia en que esté situado el domicilio social.» «En sustitución de la forma de convocatoria
    prevista en el párrafo anterior, los estatutos podrán establecer que la convocatoria se realice por cualquier procedimiento de comunicación individual y escrita, que asegure la recepción del anuncio
    por todos los socios» -/
def Notice.formRight (n : Notice) (websiteRegisteredAndPublished statutesProvideIndividual individualAssuresReceipt : Bool) : Bool :=
  if statutesProvideIndividual then decide (n = .individual) && individualAssuresReceipt
  else if websiteRegisteredAndPublished then decide (n = .website)
  else decide (n = .gazetteAndNewspaper)

/-- A letter or an e-mail to each member does not suffice unless the statutes provide for it, however sure its receipt. -/
theorem individual_notice_needs_statutes (w r : Bool) : Notice.formRight .individual w false r = false := by cases w <;> rfl

/-- [RDLEG:2010:1 art. 174] «la convocatoria expresará el nombre de la sociedad, la fecha y hora de la reunión, el orden del día, en el que figurarán los asuntos a tratar, y el cargo de la persona o
    personas que realicen la convocatoria»
    [RDLEG:2010:1 art. 175] «Si en la convocatoria no figurase el lugar de celebración, se entenderá que la junta ha sido convocada para su celebración en el domicilio social.» So the place may be
    missing. -/
structure CallContent where
  companyName : Bool
  dayAndHour : Bool
  agenda : Bool
  officeOfCaller : Bool

def CallContent.complete (c : CallContent) : Bool := c.companyName && c.dayAndHour && c.agenda && c.officeOfCaller

/-- [RDLEG:2010:1 art. 175] «Salvo disposición contraria de los estatutos, la junta general se celebrará en el término municipal donde la sociedad tenga su domicilio.»
    [RDLEG:2010:1 art. 182-bis] «La junta exclusivamente telemática se considerará celebrada en el domicilio social con independencia de dónde se halle el presidente de la junta.» -/
def placeAllowed (inMunicipalityOfSeat statutesAllowElsewhere : Bool) : Bool := inMunicipalityOfSeat || statutesAllowElsewhere

/-- First day on which the meeting can be held. [RDLEG:2010:1 art. 176] «Entre la convocatoria y la fecha prevista para la celebración de la reunión deberá existir un plazo de, al menos, un mes en las sociedades
    anónimas y quince días en las sociedades de responsabilidad limitada. Queda a salvo lo establecido para el complemento de convocatoria.» «En los casos de convocatoria individual a cada socio, el plazo se
    computará a partir de la fecha en que hubiere sido remitido el anuncio al último de ellos.» `called` is thus the day of publication or of the last message sent, not received. Reading adopted: the
    term is counted by art. 5 of the Civil Code, so the meeting may be held on its last day. Mergers and other structural changes have a term of their own (`Business/StructuralChanges`). -/
def earliestMeeting (k : Kind) (called : Date) : Date := civilExpiry called (if k.stockRules then .months 1 else .days 15)

def noticeLongEnough (k : Kind) (called meeting : Date) : Bool := decide (earliestMeeting k called ≤ meeting)

/-- A month is never shorter than fifteen days: a notice good for an S.A. is good for an S.L. -/
theorem stock_notice_suffices_for_limited (d m : Date) (hd : Real d) (md : Modern d) (h : noticeLongEnough .stock d m = true) :
    noticeLongEnough .limited d m = true := by
  simp only [noticeLongEnough, earliestMeeting, Kind.stockRules, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at *
  refine Date.le_trans ?_ h
  show (d.addDays 15).toEpochDays ≤ (d.addMonths 1).toEpochDays
  have a := addMonths_ge d hd 1
  unfold Modern at md
  rw [toEpochDays_addDays d 15 (by omega)]
  omega

/-- Published on 31 January 2027: an S.A. can meet on 28 February, an S.L. on 15 February. -/
theorem notice_example :
    noticeLongEnough .stock ⟨2027, 1, 31⟩ ⟨2027, 2, 28⟩ = true ∧ noticeLongEnough .stock ⟨2027, 1, 31⟩ ⟨2027, 2, 27⟩ = false ∧
    noticeLongEnough .limited ⟨2027, 1, 31⟩ ⟨2027, 2, 15⟩ = true ∧ noticeLongEnough .limited ⟨2027, 1, 31⟩ ⟨2027, 2, 14⟩ = false := by decide

/-- Whether the second call in the notice of an S.A. is far enough from the first; in minutes. [RDLEG:2010:1 art. 177] «En el anuncio de la convocatoria de las sociedades anónimas, podrá hacerse constar, asimismo, la fecha
    en la que, si procediera, se reunirá la junta en segunda convocatoria.» «Entre la primera y la segunda reunión deberá mediar, por lo menos, un plazo de veinticuatro horas.» An S.L. has no second call. -/
def secondCallAllowed (k : Kind) (minutesBetween : Nat) : Bool := k.stockRules && decide (24 * 60 ≤ minutesBetween)

/-- A second meeting not named in the notice. [RDLEG:2010:1 art. 177] «dentro de los quince días siguientes a la fecha de la junta no celebrada y con al menos diez días de antelación a la fecha fijada para la
    reunión» Reading adopted: the fifteen days are those for the announcement. -/
def separateSecondCallInTime (failed announced second : Date) : Bool :=
  decide (failed ≤ announced) && decide (announced ≤ civilExpiry failed (.days 15)) && decide (civilExpiry announced (.days 10) ≤ second)

/-- Request to add matters to the agenda of an S.A. [RDLEG:2010:1 art. 172] «En la sociedad anónima, los accionistas que representen, al menos, el cinco por ciento del capital social, podrán solicitar que se publique un
    complemento a la convocatoria» «mediante notificación fehaciente que habrá de recibirse en el domicilio social dentro de los cinco días siguientes a la publicación de la convocatoria» In a listed company art. 519 gives this right to three
    per cent, for the ordinary meeting only; not modelled. -/
def supplementDue (k : Kind) (held capital : NatCents) (certifiedNotice : Bool) (published received : Date) : Bool :=
  k.stockRules && decide (capital ≤ 20 * held) && certifiedNotice && decide (received ≤ civilExpiry published (.days 5))

/-- [RDLEG:2010:1 art. 172] «El complemento de la convocatoria deberá publicarse con quince días de antelación como mínimo a la fecha establecida para la reunión de la junta. La falta de publicación del complemento de la
    convocatoria en el plazo legalmente fijado será causa de nulidad de la junta.» -/
def supplementInTime (published meeting : Date) : Bool := decide (civilExpiry published (.days 15) ≤ meeting)

/-- The two terms fit: with the shortest notice of a month a request on the last day leaves the directors at least eight days. -/
theorem supplement_leaves_time (d : Date) (hd : Real d) :
    d.toEpochDays + 5 + 8 + 15 ≤ (earliestMeeting .stock d).toEpochDays := by
  have a := addMonths_ge d hd 1
  show _ ≤ (d.addMonths 1).toEpochDays
  omega

/-- FINDING: in an S.L. a member has no way to add a matter to a meeting already called: the supplement is given to the S.A. only, and a call of his own under art. 168
    makes a second meeting within two months. -/
theorem no_supplement_in_limited (h c : NatCents) (n : Bool) (p r : Date) : supplementDue .limited h c n p r = false := by
  simp [supplementDue, Kind.stockRules]

/-- A meeting without a call. [RDLEG:2010:1 art. 178] «La junta general quedará válidamente constituida para tratar cualquier asunto, sin necesidad de previa convocatoria, siempre que esté presente o representada la
    totalidad del capital social y los concurrentes acepten por unanimidad la celebración de la reunión.» «La junta universal podrá reunirse en cualquier lugar del territorio nacional o del extranjero.» -/
def universalMeeting (presentOrRepresented capital : NatCents) (allAcceptMeeting : Bool) : Bool :=
  decide (presentOrRepresented = capital) && allAcceptMeeting

/-- Whether the meeting is properly called or needs no call. -/
structure Meeting where
  kind : Kind
  callerEntitled : Bool
  noticeFormRight : Bool
  contentComplete : Bool
  called : Date
  day : Date
  placeRight : Bool
  presentOrRepresented : NatCents
  capital : NatCents
  allAcceptMeeting : Bool

def Meeting.regular (m : Meeting) : Bool :=
  universalMeeting m.presentOrRepresented m.capital m.allAcceptMeeting ||
    (m.callerEntitled && m.noticeFormRight && m.contentComplete && noticeLongEnough m.kind m.called m.day && m.placeRight)

/-- The whole capital in the room heals every defect of the call, but only if nobody objects to the meeting being held. -/
theorem presence_heals (m : Meeting) (p : m.presentOrRepresented = m.capital) (a : m.allAcceptMeeting = true) : m.regular = true := by
  simp [Meeting.regular, universalMeeting, p, a]

theorem one_objection_revives_the_defect (m : Meeting) (a : m.allAcceptMeeting = false) (n : m.noticeFormRight = false) : m.regular = false := by
  simp [Meeting.regular, universalMeeting, a, n]

/-! ## Attendance, also at a distance -/

/-- Greatest number of shares that the statutes may ask for attendance, `none` where they may ask nothing. [RDLEG:2010:1 art. 179] «Los estatutos no podrán exigir para la asistencia a la junta general la titularidad de un
    número mínimo de participaciones.» «sin que, en ningún caso, el número exigido pueda ser superior al uno por mil del capital social» -/
def attendanceClauseAllowed (k : Kind) (sharesAsked sharesInAll : Nat) : Bool :=
  if k.stockRules then decide (1000 * sharesAsked ≤ sharesInAll) else decide (sharesAsked = 0)

/-- [RDLEG:2010:1 art. 179] «en ningún caso podrán impedir el ejercicio de tal derecho a los titulares de acciones nominativas y de acciones representadas por medio de anotaciones en cuenta que las tengan inscritas en sus
    respectivos registros con cinco días de antelación a aquel en que haya de celebrarse la junta» -/
def registrationClauseAllowed (k : Kind) (daysBeforeAsked : Nat) : Bool := k.stockRules && decide (daysBeforeAsked ≤ 5)

inductive Mode where
  | inPerson
  /-- Members may come or take part at a distance. -/
  | hybrid
  /-- No physical presence at all. -/
  | onlineOnly
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 182] «Si los estatutos prevén la posibilidad de asistencia a la junta por medios telemáticos, que garanticen debidamente la identidad del sujeto»
    [RDLEG:2010:1 art. 182-bis] «los estatutos podrán autorizar la convocatoria por parte de los administradores de juntas para ser celebradas sin asistencia física de los socios o sus representantes» «estará supeditada en todo
    caso a que la identidad y legitimación de los socios y de sus representantes se halle debidamente garantizada y a que todos los asistentes puedan participar efectivamente en la reunión mediante medios de
    comunicación a distancia apropiados» «Las previsiones contenidas en este artículo serán igualmente aplicables a la sociedad de responsabilidad limitada.» -/
def modeAllowed (m : Mode) (statutesAllowIt identityAssured allCanTakePart : Bool) : Bool :=
  match m with
  | .inPerson => true
  | .hybrid => statutesAllowIt && identityAssured
  | .onlineOnly => statutesAllowIt && identityAssured && allCanTakePart

/-- Majority for the clause that allows meetings only online. [RDLEG:2010:1 art. 182-bis] «deberá ser aprobada por socios que representen al menos dos tercios del capital presente o representado en la reunión» In an S.L. an
    amendment also needs more than half of all votes (`Business/Resolutions`). -/
def onlineClauseAdopted (inFavour presentCapital : NatCents) : Bool := decide (2 * presentCapital ≤ 3 * inFavour)

/-- [RDLEG:2010:1 art. 182-bis] «La asistencia no podrá supeditarse en ningún caso a la realización del registro con una antelación superior a una hora antes del comienzo previsto de la reunión.» In minutes. -/
def onlineRegistrationClauseAllowed (minutesBefore : Nat) : Bool := decide (minutesBefore ≤ 60)

/-! ## Proxies -/

inductive Proxy where
  | spouseAscendantDescendant
  | anotherMember
  /-- Holder of a general power in a public document to administer the whole estate in the country. -/
  | generalAttorney
  | anybodyElse
  deriving DecidableEq, Repr

structure ProxyGrant where
  who : Proxy
  /-- In an S.A. also by means of communication at a distance that meet the requirements for the distant vote (art. 184.2); not so in an S.L. -/
  written : Bool
  publicDocument : Bool
  /-- Given for this meeting. -/
  special : Bool
  /-- S.L.: the statutes admit other persons. S.A.: the statutes limit proxies and exclude this one. -/
  statutesAdmitOthers : Bool
  statutesExclude : Bool

/-- Whether the proxy may act; `none` where the text does not decide. [RDLEG:2010:1 art. 183] «El socio sólo podrá hacerse representar en la junta general por su cónyuge, ascendiente o descendiente, por otro socio o por persona que ostente poder general
    conferido en documento público con facultades para administrar todo el patrimonio que el representado tuviere en territorio nacional. Los estatutos podrán autorizar la representación por medio de otras
    personas.» «La representación deberá conferirse por escrito. Si no constare en documento público, deberá ser especial para cada junta.»
    [RDLEG:2010:1 art. 184] «Todo accionista que tenga derecho de asistencia podrá hacerse representar en la junta general por medio de otra persona, aunque ésta no sea accionista. Los estatutos podrán limitar esta
    facultad.» «con carácter especial para cada junta»
    [RDLEG:2010:1 art. 187] «Las restricciones legales contempladas en los artículos 184 y 186 no serán de aplicación cuando el representante sea el cónyuge o un ascendiente o descendiente del representado ni tampoco cuando
    aquél ostente poder general conferido en documento público con facultades para administrar todo el patrimonio»
    The article lifts the restrictions of the law («restricciones legales»), the special written proxy; whether statutes that limit proxies can still exclude the spouse it does not say: `none`. -/
def ProxyGrant.valid (k : Kind) (p : ProxyGrant) : Option Bool :=
  let close := decide (p.who = .spouseAscendantDescendant) || decide (p.who = .generalAttorney)
  if k.stockRules then
    if close then (if p.statutesExclude then none else some true)
    else some (!p.statutesExclude && (p.written || p.publicDocument) && p.special)
  else some <| (decide (p.who ≠ .anybodyElse) || p.statutesAdmitOthers) && (p.publicDocument || (p.written && p.special))

/-- The lawyer of a member with a written proxy for the day: good in an S.A., good in an S.L. only if its statutes say so. A power in a notarial document need not name the meeting in an S.L., while in an
    S.A. the lawyer needs one for each meeting. -/
theorem lawyer_as_proxy :
    ProxyGrant.valid .stock ⟨.anybodyElse, true, false, true, false, false⟩ = some true ∧
    ProxyGrant.valid .limited ⟨.anybodyElse, true, false, true, false, false⟩ = some false ∧
    ProxyGrant.valid .limited ⟨.anybodyElse, true, true, false, true, false⟩ = some true ∧
    ProxyGrant.valid .stock ⟨.anybodyElse, true, true, false, false, false⟩ = some false := by decide

/-- The daughter without any paper may act for a shareholder of an S.A.; in an S.L. she needs a written proxy. -/
theorem daughter_as_proxy :
    ProxyGrant.valid .stock ⟨.spouseAscendantDescendant, false, false, false, false, false⟩ = some true ∧
    ProxyGrant.valid .limited ⟨.spouseAscendantDescendant, false, false, false, false, false⟩ = some false := by decide

/-- [RDLEG:2010:1 art. 183] «La representación comprenderá la totalidad de las participaciones de que sea titular el socio representado.» -/
def proxyVotes (votesOfMember : Nat) : Nat := votesOfMember

/-- [RDLEG:2010:1 art. 185] «La representación es siempre revocable. La asistencia personal a la junta del representado tendrá valor de revocación.» A clause that makes it irrevocable has no effect. -/
def proxyStands (_declaredIrrevocable revoked memberAttends : Bool) : Bool := !revoked && !memberAttends

/-- Whether proxies of an S.A. count as publicly solicited. [RDLEG:2010:1 art. 186] «Se entenderá que ha habido solicitud pública cuando una misma persona ostente la representación de más de tres accionistas.» The document must
    then hold the agenda, a request for instructions and how the proxy will vote without them; not so, by art. 187, for the spouse, an ascendant or descendant, or the holder of a general power. -/
def publicSolicitation (k : Kind) (who : Proxy) (shareholdersRepresented : Nat) (askedInPublic : Bool) : Bool :=
  k.stockRules && decide (who ≠ .spouseAscendantDescendant) && decide (who ≠ .generalAttorney) && (askedInPublic || decide (3 < shareholdersRepresented))

/-- Votes of a member. [RDLEG:2010:1 art. 188] «En la sociedad de responsabilidad limitada, salvo disposición contraria de los estatutos sociales, cada participación social concede a su titular el derecho a emitir un
    voto.» «En la sociedad anónima, los estatutos podrán fijar con carácter general el número máximo de votos que pueden emitir un mismo accionista, las sociedades pertenecientes a un mismo grupo o quienes actúen de
    forma concertada con los anteriores, sin perjuicio de la aplicación a las sociedades cotizadas de lo establecido en el artículo 527.» -/
def votesOf (shares : Nat) (cap : Option Nat) : Nat := match cap with | none => shares | some c => min shares c

theorem cap_only_lowers (s : Nat) (c : Option Nat) : votesOf s c ≤ s := by cases c <;> simp [votesOf]; omega

/-! ## Attendance list, sessions, information, minutes -/

/-- [RDLEG:2010:1 art. 192] «Antes de entrar en el orden del día se formará la lista de los asistentes, expresando el carácter o representación de cada uno y el número de participaciones o de acciones propias o ajenas con que
    concurran.» «En las sociedades de responsabilidad limitada la lista de asistentes se incluirá necesariamente en el acta.»
    [RDLEG:2010:1 art. 195] «podrán ser prorrogadas sus sesiones durante uno o más días consecutivos» «a petición de un número de socios que represente la cuarta parte del capital presente en la junta» -/
def prorogationMayBeAsked (byDirectors : Bool) (asking present : NatCents) : Bool := byDirectors || decide (present ≤ 4 * asking)

/-- When a question may be asked. [RDLEG:2010:1 art. 196] «podrán solicitar por escrito, con anterioridad a la reunión de la junta general o verbalmente durante la misma, los informes o aclaraciones que estimen precisos acerca de los
    asuntos comprendidos en el orden del día»
    [RDLEG:2010:1 art. 197] «Hasta el séptimo día anterior al previsto para la celebración de la junta, los accionistas podrán solicitar de los administradores las informaciones o aclaraciones que estimen precisas» «Durante la
    celebración de la junta general, los accionistas de la sociedad podrán solicitar verbalmente las informaciones o aclaraciones que consideren convenientes» -/
def questionInTime (k : Kind) (asked meeting : Date) (duringMeeting : Bool) : Bool :=
  duringMeeting || if k.stockRules then decide (asked ≤ meeting.addDays (-7)) else decide (asked ≤ meeting)

/-- What the directors hold against a question. -/
structure Refusal where
  /-- S.L.: in the view of the directors publicity harms the company. S.A.: objectively so, also for linked companies or for use outside the company. -/
  harmful : Bool
  /-- S.A. only: the information is not needed to protect the rights of the member. -/
  needless : Bool
  /-- Share of the capital that supports the question. -/
  supporters : NatCents
  capital : NatCents

/-- Whether the directors may refuse. [RDLEG:2010:1 art. 196] «salvo en los casos en que, a juicio del propio órgano, la publicidad de ésta perjudique el interés social» «No procederá la denegación de la información cuando la solicitud
    esté apoyada por socios que representen, al menos, el veinticinco por ciento del capital social.»
    [RDLEG:2010:1 art. 197] «salvo que esa información sea innecesaria para la tutela de los derechos del socio, o existan razones objetivas para considerar que podría utilizarse para fines extrasociales o su publicidad
    perjudique a la sociedad o a las sociedades vinculadas» «Los estatutos podrán fijar un porcentaje menor, siempre que sea superior al cinco por ciento del capital social.» `lowerShare` is that share in basis
    points; one that is not allowed is ignored. -/
def refusalAllowed (k : Kind) (r : Refusal) (lowerShare : Option BasisPoints) : Bool :=
  let threshold := if k.stockRules then match lowerShare with | some b => if 500 < b ∧ b < 2500 then b else 2500 | none => 2500 else 2500
  (r.harmful || (k.stockRules && r.needless)) && decide (10000 * r.supporters < threshold * r.capital)

theorem quarter_gets_the_answer (k : Kind) (r : Refusal) (s : Option BasisPoints) (h : r.capital ≤ 4 * r.supporters) :
    refusalAllowed k r s = false := by
  have key : ∀ t : Nat, t ≤ 2500 → ¬ 10000 * r.supporters < t * r.capital := by
    intro t ht hl
    have := Nat.mul_le_mul_right r.capital ht
    unfold NatCents at *; omega
  unfold refusalAllowed
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  apply key
  split
  · split
    · split
      · next hh => exact Nat.le_of_lt hh.2
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Last day for the written answer to a question put in the meeting. [RDLEG:2010:1 art. 197] «dentro de los siete días siguientes al de la terminación de la junta»
    [RDLEG:2010:1 art. 182] «por escrito durante los siete días siguientes a la finalización de la junta» For an S.L. only the second, on members who attend online, sets a term. -/
def writtenAnswerBy (meetingEnds : Date) : Date := civilExpiry meetingEnds (.days 7)

/-- Whether a wrong refusal can be a ground for challenging the meeting. [RDLEG:2010:1 art. 197] «La vulneración del derecho de información previsto en el apartado 2 solo facultará al accionista para exigir el cumplimiento de la
    obligación de información y los daños y perjuicios que se le hayan podido causar, pero no será causa de impugnación de la junta general.» For the S.L. the law has no such rule: the general grounds of art. 204 apply. -/
def refusalInMeetingIsGround (k : Kind) : Bool := !k.stockRules

/-- [RDLEG:2010:1 art. 197-bis] «En la junta general, deberán votarse separadamente aquellos asuntos que sean sustancialmente independientes.» «a) el nombramiento, la ratificación, la reelección o la separación de cada administrador. b) en la
    modificación de estatutos sociales, la de cada artículo o grupo de artículos que tengan autonomía propia. c) aquellos asuntos en los que así se disponga en los estatutos de la sociedad» -/
inductive BundledVote where
  | severalDirectors
  | independentArticles
  | reservedByStatutes
  | substantiallyIndependent
  | oneMatter
  deriving DecidableEq, Repr

def bundledVoteAllowed (b : BundledVote) : Bool := decide (b = .oneMatter)

/-- Minutes. [RDLEG:2010:1 art. 202] «Todos los acuerdos sociales deberán constar en acta.» «El acta deberá ser aprobada por la propia junta al final de la reunión o, en su defecto, y dentro del plazo de quince días, por el presidente de la
    junta general y dos socios interventores, uno en representación de la mayoría y otro por la minoría.» «Los acuerdos sociales podrán ejecutarse a partir de la fecha de la aprobación del acta en la que consten.» -/
def minutesApprovedInTime (meeting approval : Date) (byMeetingItself byChairAndTwoMembers : Bool) : Bool :=
  (byMeetingItself && decide (approval = meeting)) || (byChairAndTwoMembers && decide (approval ≤ civilExpiry meeting (.days 15)))

/-- Whether the directors must bring a notary. [RDLEG:2010:1 art. 203] «estarán obligados a hacerlo siempre que, con cinco días de antelación al previsto para la celebración de la junta, lo soliciten socios que representen, al menos, el uno por
    ciento del capital social en la sociedad anónima o el cinco por ciento en la sociedad de responsabilidad limitada. En este caso, los acuerdos sólo serán eficaces si constan en acta notarial.» -/
def notaryDue (k : Kind) (asking capital : NatCents) (asked meeting : Date) : Bool :=
  decide (capital ≤ (if k.stockRules then 100 else 20) * asking) && decide (civilExpiry asked (.days 5) ≤ meeting)

def resolutionsEffective (notaryWasDue notarialMinutes : Bool) : Bool := !notaryWasDue || notarialMinutes

theorem notary_example :
    notaryDue .limited (euros 150) (euros 3000) ⟨2026, 6, 10⟩ ⟨2026, 6, 15⟩ = true ∧
    notaryDue .limited (euros 149) (euros 3000) ⟨2026, 6, 10⟩ ⟨2026, 6, 15⟩ = false ∧
    notaryDue .stock (euros 600) (euros 60000) ⟨2026, 6, 11⟩ ⟨2026, 6, 15⟩ = false ∧ resolutionsEffective true false = false := by decide

end SpanishLaw.Business.Meetings
