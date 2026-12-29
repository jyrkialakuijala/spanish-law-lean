import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Associations and volunteers

Associations without profit: who can found one, when it is a legal person, what the registry adds, majorities in the assembly, who answers for the debts, attack on
resolutions, end. Volunteers: who can be one and what the organisation owes them.

COVERS LO:2002:1 1-24
COVERS LO:2002:1 28, 30, 32, 34, 38, 40
COVERS LO:2002:1 da-5, df-1
COVERS L:2015:45 1-16
LEFT OUT LO:2002:1 da-5: conduct that lets a court dissolve an association for praise of the dictatorship; it is a final judgment here
LEFT OUT LO:2002:1 df-1: rank and grounds of competence of the other articles
LEFT OUT LO:2002:1 1: parties, unions, churches, sports federations and others follow acts of their own; an input here
LEFT OUT LO:2002:1 2, 4: freedom and aid by the state; associations that discriminate or promote hatred
LEFT OUT LO:2002:1 3: soldiers, judges, public bodies, and associations as members
LEFT OUT LO:2002:1 6-9: contents of deed and statutes, see `Civil/AssociationStatutes.lean`; name and seat
LEFT OUT LO:2002:1 11, 12: further conditions for the board and powers of the board set by the statutes
LEFT OUT LO:2002:1 24: right to be registered
LEFT OUT LO:2002:1 13, 14: accounts and books
LEFT OUT LO:2002:1 15: liability towards the state and penal liability
LEFT OUT LO:2002:1 18: other liquidators named by statutes, assembly or court
LEFT OUT LO:2002:1 19, 22: that membership is free, and duties of members
LEFT OUT LO:2002:1 28: entries in the registry
LEFT OUT LO:2002:1 30: defects of the application and suspicion of crime, which stop the time
LEFT OUT LO:2002:1 32: pay of the board for other services, see `Civil/AssociationStatutes.lean`; federations
LEFT OUT L:2015:45 1, 2, 5-7: aims, scope between the state and the regions, values, fields and programmes
LEFT OUT L:2015:45 3: volunteers sent by companies and universities
LEFT OUT L:2015:45 9: reduced working time by agreement with the employer
LEFT OUT L:2015:45 14: internal rules, evaluation, part in public policies, programmes for people with a criminal record
LEFT OUT L:2015:45 15, 16: quality of the programmes, information, other duties of those helped
LEFT OUT L:2015:45 13: when an organisation counts as one of volunteers; paid staff is allowed
-/

namespace SpanishLaw.Civil.Associations

open SpanishLaw.Core

/-! ## Reach of the act -/

/-- Articles of the act used below, by where they hold. -/
inductive Rule where
  /-- Capacity, foundation, registration, liability, end, court protection, attack on resolutions. -/
  | wholeState
  /-- Rules on the assembly if the statutes are silent (12), accounts (14), change of the statutes (16), liquidators (18), passing of membership
      (20), money back on leaving (23.2). -/
  | stateWideAssociationsOnly
  deriving DecidableEq, Repr

/-- Whether a rule governs an association. One that works mainly in a single region follows the act of that region for the second kind, if there
    is one. The Constitutional Court (judgment 133/2006) annulled the general reach of art. 7.1.i, on accounts in the statutes, and of the words of
    art. 11.2 that bind to regulations; neither is used here. [LO:2002:1 art. df-1] «Los restantes preceptos de la Ley serán de aplicación a las asociaciones de ámbito estatal.» -/
def Rule.governs (r : Rule) (stateWide : Bool) : Bool := r == .wholeState || stateWide

/-! ## Foundation of an association -/

/-- Whether a natural person can found or join one. `age`: completed years; who has completed fourteen counts as older than fourteen. `guardiansConsent`: documented consent of those who complete his capacity. Associations of
    children, young people and pupils have rules of their own, where minors may even sit on the board.
    [LO:2002:1 art. 3] «a) Las personas físicas necesitan tener la capacidad de obrar y no estar sujetas a ninguna condición legal para el
    ejercicio del derecho. b) Los menores no emancipados de más de catorce años con el consentimiento, documentalmente acreditado, de las
    personas que deban suplir su capacidad, sin perjuicio del régimen previsto para las asociaciones infantiles, juveniles o de alumnos en el
    artículo 7.2 de la Ley Orgánica 1/1996» -/
def mayJoin (age : Nat) (emancipated guardiansConsent youthAssociation : Bool) : Bool :=
  decide (18 ≤ age) || emancipated || (decide (14 ≤ age) && guardiansConsent) || youthAssociation

/-- A girl of fourteen and a half joins with her parents' written consent, and not without it. -/
theorem fourteen_with_consent : mayJoin 14 false true false = true ∧ mayJoin 14 false false false = false ∧ mayJoin 13 false true false = false := by decide

/-- When there is a legal person: three founders, a lawful aim, statutes, and a deed, public or private. The registry is not needed for it.
    [LO:2002:1 art. 5] «Las asociaciones se constituyen mediante acuerdo de tres o más personas físicas o jurídicas legalmente constituidas, que
    se comprometen a poner en común conocimientos, medios y actividades para conseguir unas finalidades lícitas, comunes, de interés general o
    particular» «habrá de formalizarse mediante acta fundacional, en documento público o privado. Con el otorgamiento del acta adquirirá la
    asociación su personalidad jurídica y la plena capacidad de obrar, sin perjuicio de la necesidad de su inscripción a los efectos del artículo
    10.» -/
def isLegalPerson (founders : Nat) (lawfulAim statutesInDeed _registered : Bool) : Bool := decide (3 ≤ founders) && lawfulAim && statutesInDeed

/-- The registry gives publicity, not life. [LO:2002:1 art. 10] «Las asociaciones reguladas en la presente Ley deberán inscribirse en el
    correspondiente Registro, a los solos efectos de publicidad.» -/
theorem registry_does_not_create (n : Nat) (a s : Bool) : isLegalPerson n a s true = isLegalPerson n a s false := rfl

/-- When an application for registration counts as granted because nobody answered. `stopped`: defects or a similar name were pointed out, and
    the time stands still.
    [LO:2002:1 art. 30] «El plazo de inscripción en el correspondiente Registro será, en todo caso, de tres meses desde la recepción de la
    solicitud en el órgano competente. Transcurrido el plazo de inscripción señalado en el párrafo anterior sin que se haya notificado resolución
    expresa, se podrá entender estimada la solicitud de inscripción.» -/
def grantedBySilence (p : Place) (received today : Date) (answered stopped : Bool) : Bool :=
  !answered && !stopped && decide (adminExpiry p received (.months 3) < today)

/-! ## Who answers for debts -/

inductive Person where
  | association
  | founder
  | member
  /-- Member who dealt with the third person in the name of the association. -/
  | actingMember
  /-- Member of the board, or another who acts for it. -/
  | officer
  deriving DecidableEq, Repr

/-- Who answers to a third person for an ordinary debt, no fault of the board being shown.
    [LO:2002:1 art. 15] «Las asociaciones inscritas responden de sus obligaciones con todos sus bienes presentes y futuros. 2. Los asociados no
    responden personalmente de las deudas de la asociación.»
    [LO:2002:1 art. 10] «Sin perjuicio de la responsabilidad de la propia asociación, los promotores de asociaciones no inscritas responderán,
    personal y solidariamente, de las obligaciones contraídas con terceros. En tal caso, los asociados responderán solidariamente por las
    obligaciones contraídas por cualquiera de ellos frente a terceros, siempre que hubieran manifestado actuar en nombre de la asociación.» -/
def answersForDebt (registered : Bool) (debtMadeByMemberInItsName : Bool) : Person → Bool
  | .association => true
  | .founder => !registered
  | .member | .actingMember => !registered && debtMadeByMemberInItsName
  | .officer => false

/-- FINDING: art. 15 says that members do not answer for debts under the title of registered associations; in one that is not registered a member
    who did nothing answers with all he has for what another member signed in its name. Registration, which gives publicity only, decides on the
    property of the members. [LO:2002:1 art. 10] «a los solos efectos de publicidad» -/
theorem registration_shields_members :
    answersForDebt true true .member = false ∧ answersForDebt false true .member = true := ⟨rfl, rfl⟩

/-- Damage by the board. `knownAuthor`: the act can be put down to one or some of them; whoever voted for a resolution is an author of it. `tookNoPartOrOpposed`: he proves that he did not take part, or
    that he expressly opposed it.
    [LO:2002:1 art. 15] «responderán ante ésta, ante los asociados y ante terceros por los daños causados y las deudas contraídas por actos
    dolosos, culposos o negligentes.» «Cuando la responsabilidad no pueda ser imputada a ningún miembro o titular de los órganos de gobierno y
    representación, responderán todos solidariamente por los actos y omisiones a que se refieren los apartados 3 y 4 de este artículo, a menos
    que puedan acreditar que no han participado en su aprobación y ejecución o que expresamente se opusieron a ellas.» -/
def boardMemberAnswers (fault : Fault) (knownAuthor isAuthor tookNoPartOrOpposed : Bool) : Bool :=
  fault != .none && (if knownAuthor then isAuthor else !tookNoPartOrOpposed)

/-- Silence at the vote does not free a member of the board when nobody knows who did it. -/
theorem passive_member_answers (f : Fault) (h : f ≠ .none) : boardMemberAnswers f false false false = true := by
  cases f <;> simp_all [boardMemberAnswers]

/-! ## Assembly -/

/-- Who can be on the board. [LO:2002:1 art. 11] «Sólo podrán formar parte del órgano de representación los asociados.» «ser mayor de edad, estar
    en pleno uso de los derechos civiles y no estar incurso en los motivos de incompatibilidad establecidos en la legislación vigente.» -/
def mayBeOnBoard (isMember ofAge fullCivilRights incompatible : Bool) : Bool := isMember && ofAge && fullCivilRights && !incompatible

/-- Ordinary meetings: one a year at least. [LO:2002:1 art. 11] «deberá reunirse, al menos, una vez al año.» By the rules that hold if the
    statutes are silent a tenth of the members can force one: [LO:2002:1 art. 12] «cuando lo solicite un número de asociados no inferior al 10
    por 100.» -/
def mustCallMeeting (members asking : Nat) : Bool := decide (members ≤ asking * 10)

inductive Matter where
  | ordinary | dissolution | changeOfStatutes | disposalOfGoods | payOfBoard
  deriving DecidableEq, Repr

/-- A vote. `present`: present or represented. -/
structure Vote where
  members : Nat
  present : Nat
  yes : Nat
  no : Nat
  daysOfNotice : Nat
  deriving DecidableEq, Repr

/-- Whether a resolution is carried by the rules that hold if the statutes set no others, in an association that works in the whole state.
    [LO:2002:1 art. 12] «Si los Estatutos no lo disponen de otro modo, el régimen interno de las asociaciones será el siguiente» «c) La Asamblea
    General se constituirá válidamente, previa convocatoria efectuada- quince días antes de la reunión, cuando concurran a ella, presentes o
    representados, un tercio de los asociados» «d) Los acuerdos de la Asamblea General se adoptarán por mayoría simple de las personas presentes
    o representadas, cuando los votos afirmativos superen a los negativos. No obstante, requerirán mayoría cualificada de las personas presentes
    o representadas, que resultará cuando los votos afirmativos superen la mitad, los acuerdos relativos a disolución de la asociación,
    modificación de los Estatutos, disposición o enajenación de bienes y remuneración de los miembros del órgano de representación.»
    Reading adopted: the half is that of those present or represented. -/
def Vote.carried (v : Vote) (m : Matter) : Bool :=
  decide (15 ≤ v.daysOfNotice) && decide (v.members ≤ 3 * v.present) && match m with
    | .ordinary => decide (v.no < v.yes)
    | _ => decide (v.present < 2 * v.yes)

/-- FINDING (on the reading that the half is counted of those present or represented, not of the votes cast; by the votes cast still fewer would
    do): a little more than a sixth of the members can dissolve a state-wide association if the statutes are silent. Of 300 members 100 make a
    meeting, and 51 votes end it. -/
theorem sixth_can_dissolve : (Vote.mk 300 100 51 49 15).carried .dissolution = true ∧ (Vote.mk 300 100 50 0 15).carried .dissolution = false := by decide

/-- Less than a sixth never can. -/
theorem at_least_a_sixth (v : Vote) (h : v.carried .dissolution = true) : v.members < 6 * v.yes := by
  simp [Vote.carried] at h; omega

/-- From when a change of the statutes has effect. `coreMatter`: it touches what the statutes must contain; then it needs the registry even among
    members.
    [LO:2002:1 art. 16] «deberá ser objeto de inscripción en el plazo de un mes y sólo producirá efectos, tanto para los asociados como para los
    terceros, desde que se haya procedido a su inscripción en el Registro de Asociaciones correspondiente» «Las restantes modificaciones
    producirán efectos para los asociados desde el momento de su adopción con arreglo a los procedimientos estatutarios, mientras que para los
    terceros será necesaria, además, la inscripción en el Registro correspondiente.» -/
def changeHolds (coreMatter againstThird registered : Bool) : Bool := registered || (!coreMatter && !againstThird)

/-! ## Members -/

/-- Member who leaves: always free to do so; what he brought in comes back only if the statutes say so and no third person is harmed, and never
    the fees.
    [LO:2002:1 art. 23] «Los asociados tienen derecho a separarse voluntariamente de la asociación en cualquier tiempo.» «éste pueda percibir la
    participación patrimonial inicial u otras aportaciones económicas realizadas, sin incluir las cuotas de pertenencia a la asociación que
    hubiese abonado» «Ello se entiende siempre que la reducción patrimonial no implique perjuicios a terceros.» -/
def paidBackOnLeaving (contributions _fees : NatCents) (statutesAllow harmsThird : Bool) : NatCents := if statutesAllow && !harmsThird then contributions else 0

/-- Whether membership passes to an heir or donee. [LO:2002:1 art. 20] «La condición de asociado es intransmisible, salvo que los Estatutos
    dispongan otra cosa, por causa de muerte o a título gratuito.» -/
def membershipPasses (statutesAllow : Bool) : Bool := statutesAllow

/-- Whether a sanction against a member stands as to its form. [LO:2002:1 art. 21] «A ser oído con carácter previo a la adopción de medidas
    disciplinarias contra él y a ser informado de los hechos que den lugar a tales medidas, debiendo ser motivado el acuerdo que, en su caso,
    imponga la sanción.» -/
def sanctionFormOk (heardBefore toldOfFacts reasoned : Bool) : Bool := heardBefore && toldOfFacts && reasoned

/-- Profit never goes to members, nor to spouses, partners or relatives. [LO:2002:1 art. 13] «deberán destinarse, exclusivamente, al cumplimiento
    de sus fines, sin que quepa en ningún caso su reparto entre los asociados ni entre sus cónyuges o personas que convivan con aquéllos con
    análoga relación de afectividad, ni entre sus parientes» -/
def profitForMembers (_profit : NatCents) : NatCents := 0

inductive Flaw where
  | againstLaw | againstStatutes
  deriving DecidableEq, Repr

/-- Whether a resolution can still be attacked by the civil courts. Against the law: any member or person with a lawful interest, and the article
    names no term, so the general terms are to be asked. Against the statutes: members only, within forty days of the resolution.
    [LO:2002:1 art. 40] «2. Los acuerdos y actuaciones de las asociaciones podrán ser impugnados por cualquier asociado o persona que acredite un
    interés legítimo, si los estimase contrarios al ordenamiento jurídico, por los trámites del juicio que corresponda. 3. Los asociados podrán
    impugnar los acuerdos y actuaciones de la asociación que estimen contrarios a los Estatutos dentro del plazo de cuarenta días, a partir de la
    fecha de adopción de los mismos» -/
def mayAttack (f : Flaw) (isMember lawfulInterest : Bool) (adopted today : Date) : Option Bool := match f with
  | .againstStatutes => some (isMember && decide (today ≤ civilExpiry adopted (.days 40)))
  | .againstLaw => if isMember || lawfulInterest then none else some false

/-- FINDING: for a breach of the statutes only, the forty days run from the resolution and not from the day on which the member heard of it; a
    member who was not told is late on the forty-first day. [LO:2002:1 art. 40] «a partir de la fecha de adopción de los mismos» -/
theorem ignorance_does_not_help : mayAttack .againstStatutes true true ⟨2026, 3, 1⟩ ⟨2026, 4, 11⟩ = some false ∧ mayAttack .againstStatutes true true ⟨2026, 3, 1⟩ ⟨2026, 4, 10⟩ = some true := by decide

/-! ## End -/

/-- Who can end or suspend it. [LO:2002:1 art. 38] «Salvo los supuestos de disolución por voluntad de los asociados, las asociaciones sólo podrán
    ser suspendidas en sus actividades, o disueltas, por resolución motivada de la autoridad judicial competente.»
    [LO:2002:1 art. 17] «Las asociaciones se disolverán por las causas previstas en los Estatutos y, en su defecto, por la voluntad de los
    asociados expresada en Asamblea General convocada al efecto, así como por las causas determinadas en el artículo 39 del Código Civil y por
    sentencia judicial firme.» -/
inductive Ending where
  | causeInStatutes | assembly | aimFulfilledOrImpossible | finalJudgment | administrativeOrder
  deriving DecidableEq, Repr

def Ending.works : Ending → Bool
  | .administrativeOrder => false
  | _ => true

/-- Until the liquidation is over it stays a legal person, and the last board liquidates. [LO:2002:1 art. 18] «hasta el fin del cual la entidad
    conservará su personalidad jurídica.» -/
def stillLegalPerson (dissolved liquidated : Bool) : Bool := !(dissolved && liquidated)

/-- Declaration of public utility: conditions. [LO:2002:1 art. 32] «Que su actividad no esté restringida exclusivamente a beneficiar a sus
    asociados» «al menos durante los dos años inmediatamente anteriores a la presentación de la solicitud.» Accounts every year:
    [LO:2002:1 art. 34] «en el plazo de los seis meses siguientes a su finalización» -/
def publicUtilityOpen (generalInterest openToOthers boardPaidFromPublicFunds suitableMeans : Bool) (registeredAndActiveSince applied : Date) : Bool :=
  generalInterest && openToOthers && !boardPaidFromPublicFunds && suitableMeans && decide (civilExpiry registeredAndActiveSince (.years 2) ≤ applied)

/-! ## Volunteers -/

/-- What an activity rests on. -/
structure Activity where
  ofGeneralInterest : Bool
  /-- It has the character of solidarity (*carácter solidario*). -/
  inSolidarity : Bool
  free : Bool
  /-- Money or goods for the work; repayment of costs does not count. -/
  paid : Bool
  throughVolunteerOrganisation : Bool
  /-- For family, friendship or as a good neighbour. -/
  privateGround : Bool
  /-- Employment, public service, grant, internship or a like relation. -/
  otherRelation : Bool
  deriving DecidableEq, Repr

/-- [L:2015:45 art. 3] «b) Que su realización sea libre, sin que tengan su causa en una obligación personal o deber jurídico y sea asumida
    voluntariamente. c) Que se lleven a cabo sin contraprestación económica o material, sin perjuicio del abono de los gastos reembolsables que
    el desempeño de la acción voluntaria ocasione a los voluntarios» «d) Que se desarrollen a través de entidades de voluntariado con arreglo a
    programas concretos» «b) Las ejecutadas por razones familiares, de amistad o de buena vecindad.» -/
def Activity.isVolunteering (a : Activity) : Bool :=
  a.ofGeneralInterest && a.inSolidarity && a.free && !a.paid && a.throughVolunteerOrganisation && !a.privateGround && !a.otherRelation

/-- Whether a person can be a volunteer. `bestInterest`: his interest as a minor is respected. `offenceBar`: final judgment for sexual offences,
    trafficking or exploitation of minors, with a task in regular contact with minors, or a record for violence at home and the other listed
    crimes with victims of them among those helped.
    [L:2015:45 art. 8] «a) Los mayores de 16 y menores de 18 años deberán contar con el consentimiento de sus progenitores, tutores o
    representantes legales. b) Los menores de 16 años y mayores de 12 podrán llevar a cabo acciones de voluntariado si cuentan con la
    autorización expresa de sus progenitores, tutores o representantes legales en la que se valorará si aquellas perjudican o no su desarrollo y
    formación integral.» «no haber sido condenadas por sentencia firme por delitos contra la libertad e indemnidad sexual, trata y explotación de
    menores.» -/
def mayVolunteer (age : Nat) (consent expressAuthorisationWithAssessment bestInterest offenceBar : Bool) : Bool :=
  !offenceBar && (decide (18 ≤ age) || (bestInterest && ((decide (16 ≤ age) && consent) || (decide (12 ≤ age) && expressAuthorisationWithAssessment))))

/-- The agreement of incorporation must be in writing, in two copies. [L:2015:45 art. 12] «El acuerdo de incorporación debe formalizarse por
    escrito, en duplicado ejemplar, e ir acompañado, cuando proceda, de la certificación negativa del Registro Central de Penados o de la
    declaración responsable» -/
def agreementFormOk (inWriting twoCopies certificateIfNeeded : Bool) : Bool := inWriting && twoCopies && certificateIfNeeded

/-- What the organisation owes. [L:2015:45 art. 10] «e) Estar cubiertos, a cargo de la entidad de voluntariado, de los riesgos de accidente y
    enfermedad derivados directamente del ejercicio de la acción voluntaria y de responsabilidad civil en los casos en los que la legislación
    sectorial lo exija, a través de un seguro u otra garantía financiera. f) Ser reembolsadas por la entidad de voluntariado de los gastos
    realizados en el desempeño de sus actividades, de acuerdo con lo previsto en el acuerdo de incorporación» -/
inductive Benefit where
  | wage | costs | accidentAndSicknessCover | liabilityCover (sectorLawAsks : Bool) | training
  deriving DecidableEq, Repr

def Benefit.owed : Benefit → Bool
  | .wage => false
  | .liabilityCover a => a
  | _ => true

/-- FINDING: the act has a volunteer covered for his own accidents and sickness but not for the harm that he does to others, unless an act on the
    sector asks for it. [L:2015:45 art. 10] «en los casos en los que la legislación sectorial lo exija» -/
theorem no_general_liability_cover : (Benefit.liabilityCover false).owed = false ∧ Benefit.accidentAndSicknessCover.owed = true := ⟨rfl, rfl⟩

/-- Employees: only outside working hours, also in their own organisation, and volunteering is no ground to end an employment.
    [L:2015:45 art. 9] «sólo podrán realizar actividades de voluntariado fuera de la jornada laboral» «La condición de trabajador por cuenta
    ajena es compatible con la del voluntariado en la misma entidad de voluntariado en las condiciones que se establezcan en el acuerdo de
    incorporación, con el mismo límite que en el supuesto anterior.»
    [L:2015:45 art. 4] «La realización de actividades de voluntariado no podrá ser causa justificativa de extinción del contrato de trabajo.» -/
def employeeMayVolunteer (duringWorkingHours employerAgreedOnTime : Bool) : Bool := !duringWorkingHours || employerAgreedOnTime

/-! ### Duties, conflicts, liability -/

/-- What a volunteer does that may break his duties. -/
inductive Conduct where
  /-- Against the agreement of incorporation, or the ends and statutes. -/
  | commitmentBroken
  | confidenceBroken
  /-- Takes money or a thing from those helped or others linked with the work. -/
  | giftTaken
  | trainingRefused
  /-- `aboutTheWork`: the instruction has to do with the work entrusted. -/
  | instructionIgnored (aboutTheWork : Bool)
  | badgeMisused
  | goodsNeglected
  | safetyRulesBroken
  | personalDataMishandled
  | rightsOfThoseHelpedViolated
  /-- Without due care, or not in solidarity. -/
  | careless
  deriving DecidableEq, Repr

/-- [L:2015:45 art. 11] «a) Cumplir los compromisos adquiridos con las entidades de voluntariado en las que se integren, reflejados en el acuerdo de incorporación, respetando los fines y estatutos de las mismas. b) Guardar la debida confidencialidad de la información recibida y conocida en el desarrollo de su acción voluntaria. c) Rechazar cualquier contraprestación material o económica que pudieran recibir bien de las personas destinatarias de la acción voluntaria, bien de otras personas relacionadas con su acción voluntaria.»
    [L:2015:45 art. 11] «e) Actuar con la diligencia debida y de forma solidaria.» «f) Participar en las tareas formativas previstas por la entidad de voluntariado para las actividades y funciones confiadas» «g) Seguir las instrucciones de la entidad de voluntariado que tengan relación con el desarrollo de las actividades encomendadas. h) Utilizar debidamente la acreditación personal y los distintivos de la entidad de voluntariado. i) Respetar y cuidar los recursos materiales que ponga a su disposición la entidad de voluntariado. j) Cumplir las medidas de seguridad y salud existentes en la entidad de voluntariado.» -/
def Conduct.breaksDuty : Conduct → Bool
  | .instructionIgnored about => about
  | _ => true

/-- Not even a small present may be taken, and those helped may not offer one: [L:2015:45 art. 16] «No ofrecer satisfacción económica o material alguna a los voluntarios o a las entidades de voluntariado.» -/
theorem no_presents : Conduct.giftTaken.breaksDuty = true := rfl

/-- Whether the organisation may suspend him. [L:2015:45 art. 14] «Suspender la actividad de los voluntarios cuando se vea perjudicada gravemente la calidad o los fines de los programas de la entidad por su causa, o infrinjan gravemente el acuerdo de incorporación.» How he leaves for good is a matter of the agreement: [L:2015:45 art. 12] «así como las causas y forma de desvinculación por ambas partes» -/
def maySuspend (gravelyHarmsProgrammes gravelyBreaksAgreement : Finding) : Option Bool :=
  if gravelyHarmsProgrammes = .established ∨ gravelyBreaksAgreement = .established then some true
  else if gravelyHarmsProgrammes = .denied ∧ gravelyBreaksAgreement = .denied then some false else none

/-- Who decides a conflict between volunteer and organisation. -/
inductive Decider where
  | arbitration | courts
  deriving DecidableEq, Repr

/-- [L:2015:45 art. 12] «Los conflictos que surjan entre los voluntarios y las entidades de voluntariado en el ejercicio de las actividades propias de voluntariado, se dirimirán por vía arbitral de conformidad con lo dispuesto en la Ley 60/2003, de 23 de diciembre, de Arbitraje, si así se ha pactado en el acuerdo de incorporación y, en defecto de pacto, por la jurisdicción competente, de acuerdo con lo establecido en las normas procesales.» The agreement must anyway say how conflicts are settled: [L:2015:45 art. 12] «g) El régimen para dirimir los conflictos entre los voluntarios y la entidad de voluntariado.» -/
def conflictGoesTo (arbitrationInAgreement : Bool) : Decider := if arbitrationInAgreement then .arbitration else .courts

/-- Without a clause in the agreement there is no arbitration by law alone. -/
theorem arbitration_needs_a_clause (b : Bool) : conflictGoesTo b = .arbitration ↔ b = true := by cases b <;> decide

/-- Whether the organisation answers to a third person for harm done by a volunteer. [L:2015:45 art. 14] «Las entidades de voluntariado responderán frente a terceros por los daños y perjuicios causados por los voluntarios que participen en sus programas, como consecuencia de la realización de actuaciones de voluntariado, de acuerdo con lo establecido en el Código Civil y demás normativa de aplicación, pudiendo suscribir a tal efecto una póliza de seguro, u otra garantía financiera que cubra la responsabilidad civil, que será obligatorio cuando la normativa sectorial lo exija.» The conditions of the Civil Code are the second input (`Civil/Torts`). -/
def organisationAnswers (harmInVolunteerWork : Bool) (liableUnderGeneralLaw : Finding) : Option Bool :=
  if harmInVolunteerWork then liableUnderGeneralLaw.decide true false else some false

/-- Choice of volunteers. [L:2015:45 art. 14] «Seleccionar a los voluntarios, sin discriminación alguna por razón de sexo, identidad sexual, orientación sexual, nacionalidad, origen racial o étnico, religión, convicciones ideológicas o sindicales, discapacidad, edad, o cualquier otra condición o circunstancia personal o social, de acuerdo con los fines u objetivos de la entidad, la naturaleza y características del cometido a desarrollar y las normas establecidas en su estatuto de funcionamiento interno.» The act itself bars some by age or by a criminal record: `mayVolunteer` comes first. -/
def refusalOfVolunteerLawful (groundIsPersonalCondition fitsEndsAndTask : Bool) : Bool := !groundIsPersonalCondition && fitsEndsAndTask

/-- What the organisation must hand over or keep. [L:2015:45 art. 14] «k) Expedir a los voluntarios un certificado indicando la duración y las actividades efectuadas en los programas en los que ha participado. l) Llevar un registro de acuerdos de incorporación y de altas y bajas de los voluntarios.» [L:2015:45 art. 14] «i) Facilitar a los voluntarios una acreditación que les habilite e identifique para el desarrollo de su actividad» -/
def papersInOrder (certificateIssued registerKept badgeGiven : Bool) : Bool := certificateIssued && registerKept && badgeGiven

/-- The person helped may do without the volunteer at any time. [L:2015:45 art. 16] «A prescindir o rechazar en cualquier momento la acción voluntaria, mediante renuncia por escrito o por cualquier otro procedimiento que deje constancia de su decisión.» He is to tell the organisation in good time, a duty for which the act names no sanction: [L:2015:45 art. 16] «Notificar a la entidad de voluntariado con antelación suficiente su decisión de prescindir de los servicios de un determinado programa de voluntariado.» Another volunteer he gets only with reasons and if the organisation can: [L:2015:45 art. 16] «siempre que existan razones que así lo justifiquen y la entidad de voluntariado pueda atender dicha solicitud» -/
def replacementOwed (justifiedReasons organisationCan : Bool) : Bool := justifiedReasons && organisationCan

end SpanishLaw.Civil.Associations
