import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Meetings and demonstrations: notice, prohibition, change of route, appeal

Ley Orgánica 9/1983. The fines for breaches (Ley Orgánica 4/2015) are in `PublicSecurity`; campaign meetings before an election follow the same rules with another authority.
The act is general and gives way to special ones: [LO:1983:9 art. df-1] «Esta Ley tiene carácter general y supletorio respecto de cualquiera otras de las que se regule el ejercicio de derecho de reunión.»

COVERS CE 21
COVERS LO:1983:9 1-11, df-1
COVERS L:1998:29 122
COVERS LO:1985:5 54
LEFT OUT LO:1983:9 6: presence of delegates of the authority at the request of the organisers
LEFT OUT LO:1983:9 7: delegates take no part in the debate
LEFT OUT L:1998:29 122: recording of the hearing
-/

namespace SpanishLaw.Public.RightOfAssembly

open SpanishLaw.Core

/-! ## Which meetings fall under the act -/

/-- Meetings the act leaves alone. -/
inductive Exempt where
  | atHome
  /-- In premises, for reasons of family or friendship. -/
  | familyOrFriends
  /-- Of a party, union, company, association, community of owners or other lawful body, in a closed place, for its own ends, called only for members or guests invited by name. -/
  | ownMembersIndoors
  /-- Of a professional with clients, in a closed place, for the ends of the profession. -/
  | professionalWithClients
  | militaryPremises
  deriving DecidableEq, Repr

inductive Venue where
  | closed
  /-- Place of public transit, or a demonstration. -/
  | publicTransitOrDemonstration
  | otherOpen
  deriving DecidableEq, Repr

structure Meeting where
  persons : Nat
  concerted : Bool
  exempt : Option Exempt
  place : Venue
  deriving DecidableEq, Repr

/-- [LO:1983:9 art. 1] «se entiende por reunión la concurrencia concertada y temporal de más de 20 personas, con finalidad determinada»
    [LO:1983:9 art. 2] «Se podrá ejercer el derecho de reunión sin sujeción a las prescripciones de la presente Ley Orgánica, cuando se trate de las reuniones siguientes» «Las que celebren las personas físicas en sus propios domicilios.» «por razones familiares o de amistad» «en lugares cerrados, para sus propios fines y mediante convocatoria que alcance exclusivamente a sus miembros, o a otras personas nominalmente invitadas» «Las que celebren los profesionales con sus clientes en lugares cerrados» «que se regirán por su legislación específica» -/
def Exempt.holds : Exempt → Venue → Bool
  | .ownMembersIndoors, v | .professionalWithClients, v => v == .closed
  | _, _ => true
def Meeting.underAct (m : Meeting) : Bool := m.concerted && decide (20 < m.persons) && !(m.exempt.any (·.holds m.place))

/-- Leave is never needed. Notice is needed only in the street.
    [CE art. 21] «El ejercicio de este derecho no necesitará autorización previa.» «En los casos de reuniones en lugares de tránsito público y manifestaciones se dará comunicación previa a la autoridad»
    [LO:1983:9 art. 3] «Ninguna reunión estará sometida al régimen de previa autorización.»
    [LO:1983:9 art. 8] «La celebración de reuniones en lugares de tránsito público y de manifestaciones deberán ser comunicadas por escrito a la autoridad gubernativa correspondiente por los organizadores o promotores» -/
def Meeting.needsPermission (_ : Meeting) : Bool := false
def Meeting.needsNotice (m : Meeting) : Bool := m.underAct && m.place == .publicTransitOrDemonstration

theorem twenty_is_no_meeting (m : Meeting) (h : m.persons ≤ 20) : m.needsNotice = false := by
  simp [Meeting.needsNotice, Meeting.underAct]; omega

/-- The yearly meeting of a community of owners in a hall falls outside; the same hall open to whoever comes falls under the act, still without notice. -/
theorem owners_meeting : (Meeting.mk 80 true (some .ownMembersIndoors) .closed).underAct = false ∧ (Meeting.mk 80 true none .closed).underAct = true ∧
    (Meeting.mk 80 true none .closed).needsNotice = false := by decide

/-- Members only, but in the street: the exception for lawful bodies asks for a closed place, so the notice is due. -/
theorem members_in_the_street : (Meeting.mk 80 true (some .ownMembersIndoors) .publicTransitOrDemonstration).needsNotice = true := by decide

/-- [LO:1983:9 art. 4] «sólo podrán ser promovidas y convocadas por personas que se hallen en el pleno ejercicio de sus derechos civiles»
    [LO:1983:9 art. 8] «Si se tratare de personas jurídicas la comunicación deberá hacerse por su representante.» -/
def mayCall (fullCivilRights legalPerson signedByRepresentative : Bool) : Bool := if legalPerson then signedByRepresentative else fullCivilRights

/-! ## The notice -/

/-- What the writing says. `security`: it states the measures planned or asked for; the list has no condition for them, as it has for the route. -/
structure Notice where
  inWriting : Bool
  organiserIdentified : Bool
  placeDateHourDuration : Bool
  purpose : Bool
  movesAlongTheStreet : Bool
  route : Bool
  security : Bool
  deriving DecidableEq, Repr

/-- [LO:1983:9 art. 9] «En el escrito de comunicación se hará constar» «Nombre, apellidos, domicilio y documento oficial de identificación del organizador u organizadores o de su representante, caso de personas jurídicas, consignando también la denominación, naturaleza y domicilio de éstas.» «Lugar, fecha, hora y duración prevista.» «Objeto de la misma.» «Itinerario proyectado, cuando se prevea la circulación por las vías públicas.» «Medidas de seguridad previstas por los organizadores o que se soliciten de la autoridad gubernativa.» -/
def Notice.complete (n : Notice) : Bool :=
  n.inWriting && n.organiserIdentified && n.placeDateHourDuration && n.purpose && (!n.movesAlongTheStreet || n.route) && n.security

theorem route_only_when_moving (n : Notice) (h : n.movesAlongTheStreet = false) : n.complete = { n with route := true }.complete := by
  simp [Notice.complete, h]

/-- First and last day for the ordinary notice.
    [LO:1983:9 art. 8] «con una antelación de diez días naturales, como mínimo y treinta como máximo» -/
def firstNoticeDay (event : Date) : Date := event.addDays (-30)
def lastNoticeDay (event : Date) : Date := event.addDays (-10)
def ordinaryNoticeInTime (event notified : Date) : Bool := decide (firstNoticeDay event ≤ notified) && decide (notified ≤ lastNoticeDay event)

theorem may_day : firstNoticeDay ⟨2027, 5, 1⟩ = ⟨2027, 4, 1⟩ ∧ lastNoticeDay ⟨2027, 5, 1⟩ = ⟨2027, 4, 21⟩ := by decide

/-- A notice can also be too early. -/
theorem forty_days_before_is_too_early : ordinaryNoticeInTime ⟨2027, 5, 1⟩ ⟨2027, 3, 22⟩ = false ∧ ordinaryNoticeInTime ⟨2027, 5, 1⟩ ⟨2027, 4, 10⟩ = true := by decide

/-- Is the notice in time? Shorter notice only for extraordinary and grave causes, which have to be judged.
    [LO:1983:9 art. 8] «Cuando existan causas extraordinarias y graves que justifiquen la urgencia de convocatoria y celebración de reuniones en lugares de tránsito público o manifestaciones, la comunicación, a que hace referencia el párrafo anterior, podrá hacerse con una antelación mínima de veinticuatro horas.» -/
def noticeInTime (event notified : Date) (hoursBefore : Nat) (graveCauses : Finding) : Option Bool :=
  if ordinaryNoticeInTime event notified then some true
  else if decide (notified < firstNoticeDay event) || decide (hoursBefore < 24) then some false
  else graveCauses.decide true false

theorem under_a_day_never (event notified : Date) (hours : Nat) (f : Finding) (h1 : ordinaryNoticeInTime event notified = false) (h2 : hours < 24) :
    noticeInTime event notified hours f = some false := by
  simp [noticeInTime, h1, h2]

/-- The town reports within a day; silence is a favourable report, and no report binds. An urgent notice is not sent to the town.
    [LO:1983:9 art. 9] «excepto cuando se trate de una convocatoria urgente de las previstas en el párrafo segundo del artículo anterior, a fin de que éste informe en un plazo de veinticuatro horas» «En caso de no recibirse el informe en dicho plazo, el mismo se entenderá favorable.» «el informe no tendrá carácter vinculante y deberá ser motivado» -/
def townReport (urgent : Bool) (favourableReceivedInTime : Option Bool) : Option Bool := if urgent then none else some (favourableReceivedInTime.getD true)

theorem silent_town_is_favourable : townReport false none = some true := rfl

/-! ## Prohibition and changes -/

/-- The authority; for campaign acts the provincial electoral board. The town as such has no power to prohibit.
    [LO:1985:5 art. 54] «La celebración de actos públicos de campaña electoral se rige por lo dispuesto en la legislación reguladora del derecho de reunión.» «Las atribuciones encomendadas en esta materia a la autoridad gubernativa se entienden asumidas por las Juntas Electorales Provinciales, sin perjuicio de la potestad de la Junta Electoral Central de unificación de criterios interpretativos.» «Se mantienen, en todo caso, las atribuciones de la autoridad gubernativa respecto al orden público» -/
inductive Decider where
  | governmentAuthority | provincialElectoralBoard | townHall
  deriving DecidableEq, Repr
def competent (campaignAct : Bool) : Decider := if campaignAct then .provincialElectoralBoard else .governmentAuthority

/-- The town reserves places for the campaign without charge. [LO:1985:5 art. 54] «Los Ayuntamientos deberán reservar locales oficiales y lugares públicos de uso gratuito para la celebración de actos de campaña electoral.» -/
def campaignPlaceFeeAllowed : Bool := false

/-- A decision that prohibits, or proposes another date, place, duration or route. -/
structure Decision where
  by_ : Decider
  campaignAct : Bool
  /-- Founded reasons to expect disorder with danger to persons or property. -/
  disorderWithDanger : Finding
  reasoned : Bool
  hoursFromNoticeToNotification : Nat
  deriving DecidableEq, Repr

/-- Only the danger counts, not the aim of the meeting, and only within 72 hours of the notice.
    [LO:1983:9 art. 10] «Si la autoridad gubernativa considerase que existen razones fundadas de que puedan producirse alteraciones del orden público, con peligro para personas o bienes, podrá prohibir la reunión o manifestación o, en su caso, proponer la modificación de la fecha, lugar, duración o itinerario de la reunión o manifestación. La resolución deberá adoptarse en forma motivada y notificarse en el plazo máximo de setenta y dos horas desde la comunicación prevista en el artículo 8»
    [CE art. 21] «que sólo podrá prohibirlas cuando existan razones fundadas de alteración del orden público, con peligro para personas o bienes» -/
def Decision.lawful (d : Decision) : Option Bool :=
  if d.by_ == .townHall || (d.by_ == .provincialElectoralBoard && !d.campaignAct) || !d.reasoned || decide (72 < d.hoursFromNoticeToNotification) then some false
  else if d.disorderWithDanger == .denied then some false
  else if d.by_ != competent d.campaignAct then none
  else d.disorderWithDanger.decide true false

/-- For a campaign act the text does not say whether the governmental authority may still prohibit on grounds of public order (article 54.2 of the electoral act keeps its powers there, 54.1 gives those of the right of assembly to the board): no answer. -/
theorem campaign_act_and_government : (Decision.mk .governmentAuthority true .established true 24).lawful = none ∧
    (Decision.mk .provincialElectoralBoard true .established true 24).lawful = some true ∧ (Decision.mk .provincialElectoralBoard false .established true 24).lawful = some false := by decide

theorem after_72_hours_unlawful (d : Decision) (h : 72 < d.hoursFromNoticeToNotification) : d.lawful = some false := by simp [Decision.lawful, h]
theorem no_danger_no_prohibition (d : Decision) (h : d.disorderWithDanger = .denied) : d.lawful = some false := by simp [Decision.lawful, h]
theorem town_hall_cannot_prohibit (d : Decision) (h : d.by_ = .townHall) : d.lawful = some false := by simp [Decision.lawful, h]

/-! ## Appeal -/

/-- Hours to appeal, from the notification; the promoters also send a registered copy to the authority.
    [LO:1983:9 art. 11] «De no ser aceptada por los organizadores o promotores la prohibición u otras modificaciones propuestas, podrán interponer recurso contencioso-administrativo ante la Audiencia competente, en el plazo de cuarenta y ocho horas»
    [L:1998:29 art. 122] «El recurso se interpondrá dentro de las cuarenta y ocho horas siguientes a la notificación de la prohibición o modificación, trasladándose por los promotores copia debidamente registrada del escrito del recurso a la autoridad gubernativa» -/
def appealHours : Nat := 48
def appealInTime (hoursFromNotification : Nat) : Bool := decide (hoursFromNotification ≤ appealHours)

inductive Ruling where
  | upholds | revokes
  /-- The court writes a route of its own. -/
  | setsAnother
  deriving DecidableEq, Repr

/-- The court keeps or quashes; there is no further appeal.
    [L:1998:29 art. 122] «en el plazo improrrogable de cuatro días» «resolverá sin ulterior recurso» «La decisión que se adopte únicamente podrá mantener o revocar la prohibición o las modificaciones propuestas.» -/
def Ruling.allowed : Ruling → Bool
  | .setsAnother => false
  | _ => true

/-- Hours from the notice until the hearing is called, at the latest: decision, appeal, four days. -/
def longestWayToHearing : Nat := 72 + appealHours + 4 * 24

/-- With ordinary notice, ten days, the decision, the appeal and the summons fit before the event, with one day over. -/
theorem ordinary_notice_leaves_time : longestWayToHearing + 24 = 10 * 24 := by decide

/-- FINDING: the terms of the decision were not shortened for the urgent notice. A meeting announced 24 hours before, for grave causes, is over before the 72 hours of the authority have passed: a prohibition can be in time by the wording and reach the organisers after the event, when an appeal can no longer be heard before it. -/
theorem prohibition_after_the_event : noticeInTime ⟨2027, 5, 2⟩ ⟨2027, 5, 1⟩ 24 .established = some true ∧
    (Decision.mk .governmentAuthority false .established true 71).lawful = some true ∧ 24 < 71 := by decide

/-- FINDING: article 11 sends the appeal to article 7.6 of Ley 62/1978, no longer in force; the procedure is now article 122 of Ley 29/1998, whose own reference is to the meetings of the act of 1983. The two agree on the 48 hours, so nothing is lost but the reference. In the same way article 10 still names Ley 30/1992.
    [LO:1983:9 art. 11] «de conformidad con lo establecido en el artículo 7.6 de la Ley 62/1978» [LO:1983:9 art. 10] «de acuerdo con los requisitos establecidos en la Ley 30/1992»
    [L:1998:29 art. 122] «previstas en la Ley Orgánica Reguladora del Derecho de Reunión que no sean aceptadas por los promotores» -/
theorem both_acts_give_48_hours : appealInTime 48 = true ∧ appealInTime 49 = false := by decide

/-! ## Order, dissolution, damage -/

inductive Trouble where
  | crimeByItsNature | disorderWithDanger | paramilitaryUniforms | calledByForbiddenMilitaryOrGuards
  /-- Missing or late notice, by itself. -/
  | lackOfNotice
  deriving DecidableEq, Repr

/-- The list of the act has no letter for a missing notice. The breach is fined (`PublicSecurity`).
    [LO:1983:9 art. 5] «Cuando se consideren ilícitas de conformidad con las Leyes penales.» «Cuando se produzcan alteraciones del orden público, con peligro para personas o bienes.» «Cuando se hiciere uso de uniformes paramilitares por los asistentes.» «Cuando fueran organizadas por miembros de las Fuerzas Armadas o de la Guardia Civil infringiendo las limitaciones impuestas»
    [LO:1983:9 art. 1] «Son reuniones ilícitas las así tipificadas por las Leyes penales.» -/
def Trouble.dissolves : Trouble → Bool
  | .lackOfNotice => false
  | _ => true

/-- Who pays for damage done by participants: first they, then the organisers, unless these used all reasonable means; the organisers then have recourse against the participants. Nothing is said of damage done by outsiders.
    [LO:1983:9 art. 4] «Los participantes en reuniones o manifestaciones, que causen un daño a terceros, responderán directamente de él. Subsidiariamente, las personas naturales o jurídicas organizadoras o promotoras de reuniones o manifestaciones responderán de los daños que los participantes causen a terceros, sin perjuicio de que puedan repetir contra aquéllos, a menos que hayan puesto todos los medios razonables a su alcance para evitarlos.» -/
structure Damage where
  amount : Nat
  paidByParticipants : Nat
  allReasonableMeans : Finding
  deriving DecidableEq, Repr
def Damage.organisersOwe (d : Damage) : Option Nat := d.allReasonableMeans.decide 0 (d.amount - d.paidByParticipants)

theorem all_means_frees (d : Damage) (h : d.allReasonableMeans = .established) : d.organisersOwe = some 0 := by simp [Damage.organisersOwe, h, Finding.decide]
theorem only_what_is_left (d : Damage) (n : Nat) (h : d.organisersOwe = some n) : n ≤ d.amount - d.paidByParticipants := by
  cases hf : d.allReasonableMeans <;> simp [Damage.organisersOwe, hf, Finding.decide] at h <;> omega

/-- A permit or contract for a hall cannot make the organisers of a meeting first debtors for damage by participants on the strength of this act: their duty is subsidiary. -/
theorem participants_first (amount : Nat) : (Damage.mk amount amount .denied).organisersOwe = some 0 := by simp [Damage.organisersOwe, Finding.decide]

end SpanishLaw.Public.RightOfAssembly
