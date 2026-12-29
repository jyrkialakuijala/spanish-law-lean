import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Elections: calendar, polls, campaign, publicity, polling stations and time off, postal vote, money, incompatibilities

General rules of Ley Orgánica 5/1985, with Real Decreto 605/1999 on time off and Ley 29/2005 on publicity of the State. Town councils are in `LocalElections`, seats in `Constitution/Parliament`, meetings in `RightOfAssembly`, donations and overspending in `PoliticalParties`.
All terms run in calendar days and cannot be lengthened: [LO:1985:5 art. 119] «Los plazos a los que se refiere esta Ley son improrrogables y se entienden referidos, siempre, en días naturales.»

COVERS LO:1985:5 2, 3, 5-7, 26-28, 42, 44-bis, 45, 47, 49-53, 55, 58, 58-bis, 60, 64, 69, 72, 73, 76, 78, 84, 119, 125, 128-131, 133, 143, 145, 153, 155-160, 175, 176, 193, 210, 227
COVERS RD:1999:605 13
COVERS L:2005:29 1, 3, 4, 7, 10
LEFT OUT LO:1985:5 6: the closed list of high offices is shortened to groups; seat of candidates of a party declared unlawful, with its declaration of separation
LEFT OUT LO:1985:5 6: for deputies and senators articles 154 and 155 add offices under a foreign State and posts of the governments of the communities
LEFT OUT LO:1985:5 7: candidates who are not on the register, service status of judges and police
LEFT OUT LO:1985:5 26: number of substitutes, reading and schooling of the president
LEFT OUT LO:1985:5 27: manual, notice to the courts, competence of the central board
LEFT OUT LO:1985:5 44-bis: other systems of the communities, lists for the Senate
LEFT OUT LO:1985:5 49: appeals on parties declared unlawful
LEFT OUT LO:1985:5 64: groups of electors that join; the share of constituencies in local elections has a rule of its own
LEFT OUT LO:1985:5 72, 73: sailors, soldiers and voters abroad have rules of their own
LEFT OUT LO:1985:5 78: papers of the *interventor*
LEFT OUT LO:1985:5 84: interruption of the vote
LEFT OUT LO:1985:5 133: advances on the subsidy
LEFT OUT LO:1985:5 155: closed list of offices; senators sent by the communities
LEFT OUT LO:1985:5 160: contents of the register of interests
LEFT OUT LO:1985:5 175, 193, 227: subsidies
LEFT OUT RD:1999:605 13: leave of public employees who stand for election, schools on the day of the vote
LEFT OUT L:2005:29 1: commercial campaigns and publications ordered by law
LEFT OUT L:2005:29 7: powers of the commission during the procedure
-/

namespace SpanishLaw.Public.Elections

open SpanishLaw.Core

/-! ## Who votes and who can be elected -/

/-- Only a criminal judgment takes the vote away; since December 2018 no civil judgment on capacity does. Residents who are not Spanish vote in local and European elections by rules of their own (`foreignerWithVoteHere`; for the towns see `LocalElections`).
    [LO:1985:5 art. 2] «El derecho de sufragio corresponde a los españoles mayores de edad que no estén comprendidos en ninguno de los supuestos previstos en el artículo siguiente.» «Para su ejercicio es indispensable la inscripción en el censo electoral vigente.»
    [LO:1985:5 art. 3] «Los condenados por sentencia judicial firme a la pena principal o accesoria de privación del derecho de sufragio durante el tiempo de su cumplimiento.» «cualquiera que sea su forma de comunicarlo y con los medios de apoyo que requiera»
    [LO:1985:5 art. 176] «Sin perjuicio de lo regulado en el Título I, capítulo I, de esta Ley, gozan del derecho de sufragio activo en las elecciones municipales los residentes extranjeros en España cuyos respectivos países permitan el voto a los españoles en dichas elecciones, en los términos de un tratado»
    [LO:1985:5 art. 210] «Sin perjuicio de lo dispuesto en el capítulo I del Título I de esta Ley, gozan del derecho de sufragio activo en las elecciones al Parlamento Europeo todas las personas residentes en España que, sin haber adquirido la nacionalidad española» -/
structure Voter where
  spanish : Bool
  /-- Has the vote in the election at hand by article 176 or 210. -/
  foreignerWithVoteHere : Bool
  age : Nat
  onRegister : Bool
  servingLossOfSuffrage : Bool
  supportMeasuresByCourt : Bool
  deriving DecidableEq, Repr
def Voter.mayVote (v : Voter) : Bool := (v.spanish || v.foreignerWithVoteHere) && decide (18 ≤ v.age) && v.onRegister && !v.servingLossOfSuffrage

theorem support_measures_do_not_matter (v : Voter) (b : Bool) : { v with supportMeasuresByCourt := b }.mayVote = v.mayVote := rfl

/-- A clause or an order that makes someone vote, or say what was voted, has no force. [LO:1985:5 art. 5] «Nadie puede ser obligado o coaccionado bajo ningún pretexto en el ejercicio de su derecho de sufragio, ni a revelar su voto.» -/
def dutyToVoteOrToReveal : Bool := false

/-- Reasons that keep a voter from being elected, in groups. -/
inductive Bar where
  /-- Royal family; heads and members of the constitutional organs, the ombudsman and the prosecutor general; high posts of the ministries, public bodies, social security, central bank. -/
  | highOffice
  | judgeProsecutorSoldierOrPoliceInService
  | electoralBoard
  /-- Final sentence to loss of liberty, for as long as the sentence lasts. -/
  | servingPrisonSentence
  /-- Sentence not yet final for rebellion, terrorism, crimes against the administration or the institutions of the State, with disqualification or suspension from office. -/
  | notFinalForListedCrimesWithDisqualification
  /-- Territorial post of a ministry, a regional body of the State, regional television, the social security or the register, standing in a constituency inside the area of the post. Elsewhere the holder can stand. -/
  | territorialPostInItsOwnArea
  | territorialPostElsewhere
  /-- Sentence not yet final for another crime. -/
  | notFinalForOtherCrime
  deriving DecidableEq, Repr

/-- [LO:1985:5 art. 6] «Los Magistrados, Jueces y Fiscales que se hallen en situación de activo.» «Los militares profesionales y de complemento y miembros de las Fuerzas y Cuerpos de Seguridad y Policía, en activo.» «Los condenados por sentencia firme, a pena privativa de libertad, en el período que dure la pena.» «Los condenados por sentencia, aunque no sea firme, por delitos de rebelión, de terrorismo, contra la Administración Pública o contra las Instituciones del Estado cuando la misma haya establecido la pena de inhabilitación para el ejercicio del derecho de sufragio pasivo o la de inhabilitación absoluta o especial o de suspensión para empleo o cargo público» «Durante su mandato no serán elegibles por las circunscripciones electorales comprendidas en todo o en parte en el ámbito territorial de su jurisdicción» «Las causas de inelegibilidad lo son también de incompatibilidad.» -/
def Bar.bars : Bar → Bool
  | .notFinalForOtherCrime | .territorialPostElsewhere => false
  | _ => true

/-- The bar counts from the day the candidacy is presented until the election; one that ended before does no harm.
    [LO:1985:5 art. 7] «La calificación de inelegible procederá respecto de quienes incurran en alguna de las causas mencionadas en el artículo anterior, el mismo día de la presentación de su candidatura, o en cualquier momento posterior hasta la celebración de las elecciones.» -/
def eligible (b : Bar) (barEnded presented : Date) : Bool := !b.bars || decide (barEnded < presented)

theorem resign_before_presenting : eligible .highOffice ⟨2027, 4, 10⟩ ⟨2027, 4, 12⟩ = true ∧ eligible .highOffice ⟨2027, 4, 12⟩ ⟨2027, 4, 12⟩ = false := by decide

/-! ## Calendar -/

/-- Days added one after the other. -/
theorem addDays_twice (d : Date) (m n : Int) (h : -719468 ≤ d.toEpochDays + m) : (d.addDays m).addDays n = d.addDays (m + n) := by
  rw [show (d.addDays m).addDays n = Date.ofEpochDays ((d.addDays m).toEpochDays + n) from rfl, toEpochDays_addDays d m h,
    show d.addDays (m + n) = Date.ofEpochDays (d.toEpochDays + (m + n)) from rfl, Int.add_assoc]

/-- Days after the call, which is the day the decree is published and comes into force.
    [LO:1985:5 art. 42] «Los decretos de convocatoria señalan la fecha de las elecciones que habrán de celebrarse el día quincuagésimo cuarto posterior a la convocatoria.» «Entran en vigor el mismo día de su publicación.» «Las elecciones se realizan el cuarto domingo de mayo del año que corresponda»
    [LO:1985:5 art. 51] «La campaña electoral comienza el día trigésimo octavo posterior a la convocatoria.» «Dura quince días.» «Termina, en todo caso, a las cero horas del día inmediatamente anterior a la votación.»
    [LO:1985:5 art. 45] «entre el decimoquinto y el vigésimo día posteriores a la convocatoria»
    [LO:1985:5 art. 47] «Las candidaturas presentadas deben ser publicadas el vigésimo segundo día posterior a la convocatoria» «la proclamación de candidatos el vigésimo séptimo día posterior a la convocatoria» «El plazo para subsanación es de cuarenta y ocho horas.» -/
def voteDay (call : Date) : Date := call.addDays 54
def campaignFirstDay (call : Date) : Date := call.addDays 38
def campaignLastDay (call : Date) : Date := call.addDays 52
def candidacyInTime (call presented : Date) : Bool := decide (call.addDays 15 ≤ presented) && decide (presented ≤ call.addDays 20)

/-- The three rules on the campaign agree: fifteen whole days from the 38th end at the midnight on which the day before the vote begins. -/
theorem campaign_adds_up (call : Date) (h : Modern call) : campaignLastDay call = (campaignFirstDay call).addDays 14 ∧ (campaignLastDay call).addDays 2 = voteDay call := by
  unfold Modern at h
  constructor <;> simp only [campaignLastDay, campaignFirstDay, voteDay] <;> rw [addDays_twice _ _ _ (by omega)] <;> rfl

/-- Local elections of 23 May 2027: called on 30 March, campaign from 7 to 21 May. -/
theorem year_2027 : voteDay ⟨2027, 3, 30⟩ = ⟨2027, 5, 23⟩ ∧ (⟨2027, 5, 23⟩ : Date).dayOfWeek = .sunday ∧
    campaignFirstDay ⟨2027, 3, 30⟩ = ⟨2027, 5, 7⟩ ∧ campaignLastDay ⟨2027, 3, 30⟩ = ⟨2027, 5, 21⟩ := by decide

/-- Appeal against the proclamation of candidates: two days from its publication, then two for the judge, whose decision is final but for the *amparo*, asked for within two days.
    [LO:1985:5 art. 49] «disponen de un plazo de dos días para interponer recurso contra los acuerdos de proclamación de las Juntas Electorales, ante el Juzgado de lo Contencioso-Administrativo» «discurre a partir de la publicación de los candidatos proclamados, sin perjuicio de la preceptiva notificación al representante» «tiene carácter firme e inapelable, sin perjuicio del procedimiento de amparo ante el Tribunal Constitucional» «El amparo debe solicitarse en el plazo de dos días» -/
def proclamationAppealLastDay (published : Date) : Date := published.addDays 2

/-- Lists of the Congress, the towns, the islands and the European Parliament: men and women in turn through the whole list, substitutes included. For calls after 22 August 2024.
    [LO:1985:5 art. 44-bis] «deberán tener una composición paritaria de mujeres y hombres, integrándose las listas por personas de uno y otro sexo ordenados de forma alternativa» «La regla anterior se aplicará en el conjunto de las listas, sin separar titulares y suplentes.»
    `true` for a woman. -/
def alternates : List Bool → Bool
  | a :: b :: rest => (a != b) && alternates (b :: rest)
  | _ => true

/-- What alternation buys: men and women differ by one at most. The invariant has the first name in it. -/
theorem alternation_is_parity (l : List Bool) (h : alternates l = true) :
    l.count true ≤ l.count false + 1 ∧ l.count false ≤ l.count true + 1 := by
  have key : ∀ (l : List Bool) (a : Bool), alternates (a :: l) = true →
      ((a :: l).count a = (a :: l).count (!a) ∨ (a :: l).count a = (a :: l).count (!a) + 1) := by
    intro l
    induction l with
    | nil => intro a _; cases a <;> simp
    | cons b t ih =>
      intro a h
      simp only [alternates, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have hb : b = !a := by cases a <;> cases b <;> simp_all
      subst hb
      have := ih (!a) h.2
      cases a <;> simp at this ⊢ <;> omega
  cases l with
  | nil => simp
  | cons a t =>
    have := key t a h
    cases a <;> simp at this ⊢ <;> omega

/-! ## Polls -/

/-- What has to go with a poll. [LO:1985:5 art. 69] «Los realizadores de todo sondeo o encuesta deben, bajo su responsabilidad, acompañarla de las siguientes especificaciones, que asimismo debe incluir toda publicación de las mismas» «así como de la que haya encargado su realización» «sistema de muestreo, tamaño de la muestra, margen de error de la misma, nivel de representatividad, procedimiento de selección de los encuestados y fecha de realización del trabajo de campo» «Texto íntegro de las cuestiones planteadas y número de personas que no han contestado a cada una de ellas.» -/
structure PollSheet where
  pollsterNameAndAddress : Bool
  clientNameAndAddress : Bool
  /-- All six technical data: sampling, size, error, representativeness, selection, dates of the field work. -/
  technicalData : Bool
  fullQuestions : Bool
  countWithoutAnswer : Bool
  deriving DecidableEq, Repr
def PollSheet.complete (s : PollSheet) : Bool :=
  s.pollsterNameAndAddress && s.clientNameAndAddress && s.technicalData && s.fullQuestions && s.countWithoutAnswer

/-- May an electoral poll be published on this day? Before the call the act does not speak (`none`). In the last five days before the vote nobody may publish, spread or repeat one, however complete the sheet.
    [LO:1985:5 art. 69] «Entre el día de la convocatoria y el de la celebración de cualquier tipo de elecciones se aplica el siguiente régimen» «Durante los cinco días anteriores al de la votación queda prohibida la publicación y difusión o reproducción de sondeos electorales por cualquier medio de comunicación.» -/
def pollMayAppear (call vote day : Date) (s : PollSheet) : Option Bool :=
  if day < call ∨ vote < day then none
  else if vote.addDays (-5) ≤ day ∧ day < vote then some false
  else some s.complete

theorem last_poll_monday (s : PollSheet) (h : s.complete = true) :
    pollMayAppear ⟨2027, 3, 30⟩ ⟨2027, 5, 23⟩ ⟨2027, 5, 17⟩ s = some true ∧ pollMayAppear ⟨2027, 3, 30⟩ ⟨2027, 5, 23⟩ ⟨2027, 5, 18⟩ s = some false := by
  simp [pollMayAppear, h]; decide

/-- A clause that keeps the client's name out of the published poll fails. -/
theorem client_cannot_stay_hidden (call vote day : Date) (s : PollSheet) (h : s.clientNameAndAddress = false) : pollMayAppear call vote day s ≠ some true := by
  simp only [pollMayAppear, PollSheet.complete, h]; split <;> simp

/-- FINDING: the ban covers the five days before the day of the vote and not the day itself. By the words a poll with its sheet may be published while the stations are open, after five days of silence. This rests on the letter of paragraph 7; that such a publication also spreads propaganda is another question. -/
theorem day_of_the_vote_is_outside_the_ban (s : PollSheet) (h : s.complete = true) : pollMayAppear ⟨2027, 3, 30⟩ ⟨2027, 5, 23⟩ ⟨2027, 5, 23⟩ s = some true := by
  simp [pollMayAppear, h]; decide

/-- Correction in the same place within three days, as the central board demands. [LO:1985:5 art. 69] «están obligados a publicar y difundir en el plazo de tres días las rectificaciones requeridas por la Junta Electoral Central» «en los mismos espacios o páginas que la información rectificada» -/
def rectificationLastDay (demanded : Date) : Date := demanded.addDays 3

/-- Hours a public body has to hand its polls on voting intention to the competing parties that ask. [LO:1985:5 art. 69] «los resultados de las mismas, cuando así lo soliciten, deben ser puestos en conocimiento de las entidades políticas concurrentes a las elecciones en el ámbito territorial de la encuesta en el plazo de cuarenta y ocho horas desde la solicitud» -/
def publicPollHours : Nat := 48

/-! ## Campaign and publicity -/

inductive Phase where
  | beforeCall | callToCampaign | campaign
  /-- The day before the vote and the day of the vote. -/
  | afterCampaign
  deriving DecidableEq, Repr

def phase (call vote day : Date) : Phase :=
  if day < call then .beforeCall else if day < campaignFirstDay call then .callToCampaign else if day < vote.addDays (-1) then .campaign else .afterCampaign

inductive Medium where
  | commercialPosterSite | freePublicSite
  /-- *Pancartas* and *banderolas* outside the free places of the town. -/
  | bannerOutsideFreeSite
  | privatePress | privateRadio | paidDigital | directMessages | privateTelevision | publicMedia
  deriving DecidableEq, Repr

/-- May a party buy or place electoral advertising? `none` before the call, where these articles are silent, and for messages to people from the call to the campaign: the text forbids posters, commercial supports and insertions, also in digital media, and does not name messages sent to people. `freePublicSite` is never bought, and `publicMedia` means bought time: free time is in `freeMinutes`. The ordinary work of the parties goes on, but it cannot justify these advertisements.
    [LO:1985:5 art. 53] «No puede difundirse propaganda electoral ni realizarse acto alguno de campaña electoral una vez que ésta haya legalmente terminado.» «La obtención gratuita de medios proporcionados por las Administraciones Públicas quedará limitada al periodo estricto de campaña electoral.» «No obstante lo anterior, desde la convocatoria de las elecciones hasta el inicio legal de la campaña, queda prohibida la realización de publicidad o propaganda electoral mediante carteles, soportes comerciales o inserciones en prensa, radio u otros medios digitales, no pudiendo justificarse dichas actuaciones por el ejercicio de las actividades ordinarias de los partidos» «sin perjuicio de las actividades realizadas por los partidos, coaliciones y federaciones en el ejercicio de sus funciones constitucionalmente reconocidas»
    [LO:1985:5 art. 55] «sólo pueden colocar carteles y otras formas de propaganda electoral en los espacios comerciales autorizados» «La propaganda a través de las pancartas y banderolas sólo podrá colocarse en los lugares reservados como gratuitos por los Ayuntamientos.»
    [LO:1985:5 art. 58] «Las candidaturas tendrán derecho a realizar publicidad en la prensa periódica y en las emisoras de radio de titularidad privada»
    [LO:1985:5 art. 60] «No pueden contratarse espacios de publicidad electoral en los medios de comunicación de titularidad pública ni en las emisoras de televisión privada.»
    [LO:1985:5 art. 58-bis] «la contratación de propaganda electoral en redes sociales o medios equivalentes no tendrán la consideración de actividad o comunicación comercial» -/
def advertisingLawful (m : Medium) : Phase → Option Bool
  | .beforeCall => if m == .privateTelevision || m == .publicMedia then some false else none
  | .callToCampaign => if m == .directMessages then none else some false
  | .campaign => some (m != .privateTelevision && m != .publicMedia && m != .bannerOutsideFreeSite)
  | .afterCampaign => some false

theorem television_never (p : Phase) : advertisingLawful .privateTelevision p = some false := by cases p <;> rfl
/-- What can be lawful is lawful only during the fifteen days. -/
theorem only_in_campaign (m : Medium) (p : Phase) (h : advertisingLawful m p = some true) : p = .campaign := by
  cases p <;> cases m <;> simp [advertisingLawful] at h ⊢

/-- Terms of a contract for advertising in the private press or radio. The price may not exceed that of commercial advertising, all candidacies are treated alike, and the piece says what it is.
    [LO:1985:5 art. 58] «Las tarifas para esta publicidad electoral no serán superiores a las vigentes para la publicidad comercial y no podrá producirse discriminación alguna entre las candidaturas en cuanto a la inclusión, tarifas y ubicación de esos espacios de publicidad, en los que deberá constar expresamente su condición.» -/
structure Insertion where
  price : NatCents
  commercialTariff : NatCents
  sameTermsForAll : Bool
  markedAsElectoral : Bool
  deriving DecidableEq, Repr
def Insertion.lawful (i : Insertion) : Bool := decide (i.price ≤ i.commercialTariff) && i.sameTermsForAll && i.markedAsElectoral

theorem no_election_surcharge (i : Insertion) (h : i.commercialTariff < i.price) : i.lawful = false := by simp [Insertion.lawful, Nat.not_le.mpr h]

/-- Messages by electronic means: no commercial communication, but marked and with a free way to object. Paragraph 1, which let the parties collect political opinions, was annulled by judgment 76/2019 of the Constitutional Court: the act gives no ground for such files.
    [LO:1985:5 art. 58-bis] «identificarán de modo destacado su naturaleza electoral» «Se facilitará al destinatario un modo sencillo y gratuito de ejercicio del derecho de oposición.» «podrán utilizar datos personales obtenidos en páginas web y otras fuentes de acceso público» -/
def electronicMessageLawful (marked freeWayToObject : Bool) : Bool := marked && freeWayToObject

/-- Who may campaign once the election is called. Of a private person who is no candidate the text says nothing, so nothing forbids it. Another legal person may not, so it cannot pay for a campaign of its own either; opinion under article 20 of the Constitution stays free, and whether an act is opinion or campaign is judged.
    [LO:1985:5 art. 50] «el conjunto de actividades licitas llevadas a cabo por los candidatos, partidos, federaciones, coaliciones o agrupaciones en orden a la captación de sufragios» «Salvo lo dispuesto en el apartado 1 de este artículo, ninguna persona jurídica distinta de las mencionadas en el apartado anterior podrá realizar campaña electoral a partir de la fecha de la convocatoria de las elecciones, sin perjuicio de lo establecido en el artículo 20 de la Constitución.»
    [LO:1985:5 art. 52] «Se prohíbe a todo miembro en activo de las Fuerzas Armadas o de los Cuerpos y Fuerzas de Seguridad del Estado, de las Policías de las Comunidades Autónomas o Municipales, a los Jueces, Magistrados y Fiscales en activo y a los miembros de las Juntas Electorales, difundir propaganda electoral» -/
inductive Campaigner where
  | candidateOrParty | otherLegalPerson | soldierPoliceJudgeOrBoardMember | citizen
  deriving DecidableEq, Repr
def mayCampaign (c : Campaigner) (isCampaignNotOpinion : Finding) : Option Bool :=
  match c with
  | .candidateOrParty | .citizen => some true
  | .soldierPoliceJudgeOrBoardMember => some false
  | .otherLegalPerson => isCampaignNotOpinion.decide false true

/-! ### What authorities may do -/

inductive PublicAct where
  /-- Date, procedure and postal vote, without bearing on the choice. -/
  | votingInformation
  | boastOfAchievements | imageryOfAParty | inauguration
  /-- A work or service begins to be used, without ceremony. -/
  | putIntoUse
  | campaignEssentialForPublicServices
  | otherInstitutionalCampaign
  deriving DecidableEq, Repr

/-- From the call to the vote. `calledTheElection`: the authority that called it by its own competence, the only one to which 50.1 gives the campaign on how to vote; for another authority the text gives neither leave nor ban, except for a body of the State (`none` for the others). `stateBody`: the State administration or its public sector, the only ones bound by Ley 29/2005; for a town or a community another campaign without achievements is not forbidden by article 50.
    [LO:1985:5 art. 50] «Los poderes públicos que en virtud de su competencia legal hayan convocado un proceso electoral pueden realizar durante el período electoral una campaña de carácter institucional destinada a informar a los ciudadanos sobre la fecha de la votación, el procedimiento para votar y los requisitos y trámite del voto por correo, sin influir, en ningún caso, en la orientación del voto» «Desde la convocatoria de las elecciones y hasta la celebración de las mismas queda prohibido cualquier acto organizado o financiado, directa o indirectamente, por los poderes públicos que contenga alusiones a las realizaciones o a los logros obtenidos, o que utilice imágenes o expresiones coincidentes o similares a las utilizadas en sus propias campañas por alguna de las entidades políticas concurrentes a las elecciones» «queda prohibido realizar cualquier acto de inauguración de obras o servicios públicos o proyectos de éstos, cualquiera que sea la denominación utilizada, sin perjuicio de que dichas obras o servicios puedan entrar en funcionamiento en dicho periodo»
    [L:2005:29 art. 1] «promovidas o contratadas por la Administración General del Estado y por las demás entidades integrantes del sector público estatal»
    [L:2005:29 art. 10] «se abstendrán de realizar campañas institucionales en período electoral» «Sin perjuicio de lo previsto en el párrafo anterior» «Las que puedan resultar imprescindibles para la salvaguarda del interés público o para el correcto desenvolvimiento de los servicios públicos.» -/
def allowedFromCallToVote (stateBody calledTheElection : Bool) : PublicAct → Option Bool
  | .votingInformation => if calledTheElection then some true else if stateBody then some false else none
  | .putIntoUse | .campaignEssentialForPublicServices => some true
  | .boastOfAchievements | .imageryOfAParty | .inauguration => some false
  | .otherInstitutionalCampaign => some (!stateBody)

/-- For the State praise of its own management is forbidden all the year round; by these two acts the others are bound only once the election is called; the communities can have laws of their own on institutional publicity.
    [L:2005:29 art. 4] «Que tengan como finalidad destacar los logros de gestión o los objetivos alcanzados» «Que incluyan mensajes discriminatorios, sexistas o contrarios a los principios, valores y derechos constitucionales.» «no podrán inducir a confusión con los símbolos, ideas, expresiones, diseños o imágenes empleadas por cualquier formación política»
    [L:2005:29 art. 3] «Solo se podrán promover o contratar campañas institucionales de publicidad y de comunicación cuando tengan alguno de los siguientes objetivos» «Informar a los ciudadanos sobre la existencia de procesos electorales y consultas populares.» -/
def mayBoast (stateBody callToVote : Bool) : Bool := !stateBody && !callToVote

theorem state_never_boasts (b : Bool) : mayBoast true b = false := rfl
theorem opening_without_ribbon (s c : Bool) : allowedFromCallToVote s c .putIntoUse = some true ∧ allowedFromCallToVote s c .inauguration = some false := by cases s <;> cases c <;> decide

/-- Whoever is affected can ask the State commission to stop the campaign while it runs, or to correct it until seven days after its end.
    [L:2005:29 art. 7] «cualquier persona física o jurídica afectada en sus derechos o intereses legítimos podrá solicitar la cesación inmediata o la rectificación» «La cesación podrá ser solicitada desde el comienzo hasta el fin de la actividad publicitaria. La rectificación podrá solicitarse desde el inicio de la actividad publicitaria hasta siete días después de finalizada la misma.» «Sin perjuicio de las vías de recurso previstas en el ordenamiento» -/
def rectificationMayBeAsked (first last asked : Date) : Bool := decide (first ≤ asked) && decide (asked ≤ last.addDays 7)

/-- Free minutes on public media, by the last like election. `inMostConstituencies`: lists in more than 75 % of the constituencies of the medium; without them only fifteen minutes, on national media and for one community, if the party had 20 % there. `share`: basis points of the valid votes. At exactly 20 % the wording of both upper steps fits; the higher is taken, which says “at least”.
    [LO:1985:5 art. 64] «Diez minutos para los partidos, federaciones y coaliciones que no concurrieron o no obtuvieron representación en las anteriores elecciones equivalentes.» «hubieran alcanzado entre el 5 y el 20 por l00 del total de votos» «hubieran alcanzado, al menos, un 20 por 100 del total de votos» «presenten candidaturas en más del 75 por 100 de las circunscripciones» «derecho a quince minutos de emisión en la programación general de los medios nacionales si hubieran obtenido en las anteriores elecciones equivalentes el 20 por 100 de los votos emitidos en el ámbito de una Comunidad Autónoma» -/
def freeMinutes (inMostConstituencies twentyPercentInACommunity hadSeats : Bool) (share : Nat) : Nat :=
  if !inMostConstituencies then (if twentyPercentInACommunity then 15 else 0)
  else if !hadSeats then 10 else if share < 500 then 15 else if share < 2000 then 30 else 45

theorem more_votes_more_minutes (m r s : Bool) (a b : Nat) (h : a ≤ b) : freeMinutes m r s a ≤ freeMinutes m r s b := by
  unfold freeMinutes; cases m <;> cases s <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, Nat.le_refl]
  repeat' split
  all_goals omega

/-! ## Polling stations and time off work -/

/-- Must a person drawn by lot serve? A candidate cannot; from 65 one may renounce within seven days; anyone may show a justified reason within the same time, and being ineligible is always one.
    [LO:1985:5 art. 26] «sean menores de setenta años, si bien a partir de los sesenta y cinco años podrán manifestar su renuncia en el plazo de siete días»
    [LO:1985:5 art. 27] «Los cargos de Presidente y Vocal de las Mesas Electorales son obligatorios. No pueden ser desempeñados por quienes se presenten como candidatos.» «disponen de un plazo de siete días para alegar ante la Junta Electoral de Zona causa justificada y documentada» «En todo caso, se considera causa justificada el concurrir la condición de inelegible» -/
structure Drawn where
  age : Nat
  candidate : Bool
  ineligible : Bool
  /-- Any other documented reason the board has accepted. -/
  otherReasonAccepted : Bool
  daysFromNotification : Nat
  renouncesOrPleads : Bool
  deriving DecidableEq, Repr
def Drawn.mustServe (d : Drawn) : Bool :=
  decide (d.age < 70) && !d.candidate &&
    !(d.renouncesOrPleads && decide (d.daysFromNotification ≤ 7) && (decide (65 ≤ d.age) || d.ineligible || d.otherReasonAccepted))

/-- Being 66 frees nobody by itself. -/
theorem sixty_six : (Drawn.mk 66 false false false 5 true).mustServe = false ∧ (Drawn.mk 66 false false false 8 true).mustServe = true ∧
    (Drawn.mk 66 false false false 5 false).mustServe = true ∧ (Drawn.mk 64 false false false 5 true).mustServe = true := by decide

/-- A later impediment: told at least 72 hours before; if it arises within them, at once and before the station is formed.
    [LO:1985:5 art. 27] «al menos setenta y dos horas antes del acto al que debiera concurrir» «Si el impedimento sobreviene después de ese plazo, el aviso a la Junta habrá de realizarse de manera inmediata y, en todo caso, antes de la hora de constitución de la mesa.» -/
def lateNoticeInTime (arisesHoursBefore toldHoursBefore : Nat) (atOnce : Bool) : Bool :=
  if 72 ≤ arisesHoursBefore then decide (72 ≤ toldHoursBefore) else atOnce && decide (0 < toldHoursBefore)

/-- Not coming without lawful cause is a crime, for substitutes too. [LO:1985:5 art. 143] «El Presidente y los Vocales de las Mesas Electorales así como sus respectivos suplentes que dejen de concurrir o desempeñar sus funciones, las abandonen sin causa legítima» «incurrirán en la pena de prisión de tres meses a un año o multa de seis a veinticuatro meses» -/
def absenceIsCrime (causeOrNoticeInOrder : Bool) : Bool := !causeOrNoticeInOrder

inductive Role where
  | voter
  | boardMember
  /-- *Interventor* of a candidacy at one station. -/
  | interventor
  /-- *Apoderado*, agent of a candidacy. -/
  | apoderado
  deriving DecidableEq, Repr

/-- Paid time off on the day of the vote, in minutes, for an employee who would have worked `shift` minutes that day (0 on the weekly rest). For a mere voter the four hours are the most the labour authority can order, in proportion for part-time work, so this is a ceiling and `full` is the full working day.
    [LO:1985:5 art. 28] «tienen derecho a un permiso retribuido de jornada completa durante el día de la votación, si es laboral»
    [LO:1985:5 art. 76] «tienen derecho a un permiso retribuido durante el día de la votación»
    [LO:1985:5 art. 78] «tienen derecho durante el día de la votación y el día inmediatamente posterior, a los permisos que el artículo 28 de esta Ley establece para los miembros de las Mesas Electorales»
    [RD:1999:605 art. 13] «puedan disponer en su horario laboral de hasta cuatro horas libres para el ejercicio del derecho del voto, que serán retribuidas. Cuando el trabajo se preste en jornada reducida, se efectuará la correspondiente reducción proporcional del permiso.» «si no disfrutan en tal fecha del descanso semanal» -/
def paidMinutesOnVoteDay (r : Role) (shift full : Nat) : Nat :=
  match r with
  | .voter => min shift (min 240 (240 * shift / full))
  | _ => shift

/-- Minutes off on the next day, whether or not the day of the vote was worked. The agent of a candidacy has none.
    [LO:1985:5 art. 28] «En todo caso, tienen derecho a una reducción de su jornada de trabajo de cinco horas el día inmediatamente posterior.»
    [RD:1999:605 art. 13] «a una reducción de su jornada de trabajo de cinco horas el día inmediatamente posterior» -/
def minutesOffNextDay (r : Role) (shiftNextDay : Nat) : Nat :=
  match r with
  | .boardMember | .interventor => min 300 shiftNextDay
  | _ => 0

/-- An office worker who served on a Sunday of rest leaves five hours early on Monday; the agent of a party goes on as usual. -/
theorem monday_after : paidMinutesOnVoteDay .boardMember 0 480 = 0 ∧ minutesOffNextDay .boardMember 480 = 300 ∧ minutesOffNextDay .apoderado 480 = 0 := by decide
theorem never_more_than_the_shift (r : Role) (s f : Nat) : paidMinutesOnVoteDay r s f ≤ s := by cases r <;> simp [paidMinutesOnVoteDay]; omega
theorem half_day_two_hours : paidMinutesOnVoteDay .voter 240 480 = 120 := by decide

/-- For those who work far from home the same four hours serve for asking and posting the postal vote. [RD:1999:605 art. 13] «así como para la remisión del voto por correo» «personas que por estar realizando funciones lejos de su domicilio habitual» -/
def postalVoteCeilingMinutes : Nat := 240

/-! ## Postal vote -/

/-- Last day to ask; to send the papers (from the 34th day after the call); to post the vote.
    [LO:1985:5 art. 72] «a partir de la fecha de la convocatoria y hasta el décimo día anterior a la votación» «Los servicios de Correos remitirán en el plazo de tres días toda la documentación»
    [LO:1985:5 art. 73] «a partir del trigésimo cuarto día posterior a la convocatoria y antes del sexto día anterior al de la votación» «en todo caso antes del tercer día previo al de la celebración de las elecciones» -/
def postalRequestLastDay (vote : Date) : Date := vote.addDays (-10)
def postalPapersLastDay (vote : Date) : Date := vote.addDays (-7)
def postalVoteLastDay (vote : Date) : Date := vote.addDays (-4)

/-- A request on the last day leaves no spare day: the three days of the post service end on the last day for sending the papers, and three days later the vote must be posted. -/
theorem no_spare_day (vote : Date) (h : Modern vote) : (postalRequestLastDay vote).addDays 3 = postalPapersLastDay vote ∧ (postalPapersLastDay vote).addDays 3 = postalVoteLastDay vote := by
  unfold Modern at h
  constructor <;> simp only [postalRequestLastDay, postalPapersLastDay, postalVoteLastDay] <;> rw [addDays_twice _ _ _ (by omega)] <;> rfl

theorem postal_2027 : postalRequestLastDay ⟨2027, 5, 23⟩ = ⟨2027, 5, 13⟩ ∧ postalVoteLastDay ⟨2027, 5, 23⟩ = ⟨2027, 5, 19⟩ := by decide

/-- Asked for in person with the identity card; by another only on proof of illness or incapacity, with a power before notary or consul for that one voter. A commercial agent who collects requests of many voters fails on each.
    [LO:1985:5 art. 72] «La solicitud deberá formularse personalmente.» «En caso de enfermedad o incapacidad que impida la formulación personal de la solicitud, cuya existencia deberá acreditarse por medio de certificación médica oficial y gratuita, aquélla podrá ser efectuada en nombre del elector por otra persona autorizada notarial o consularmente» «ni una misma persona representar a más de un elector» -/
def postalRequestValid (inPerson medicalCertificate notarialPower : Bool) (votersRepresented : Nat) : Bool :=
  inPerson || (medicalCertificate && notarialPower && decide (votersRepresented ≤ 1))

theorem collector_fails (c p : Bool) (n : Nat) (h : 1 < n) : postalRequestValid false c p n = false := by simp [postalRequestValid]; omega

/-- Voting from nine to twenty hours. [LO:1985:5 art. 84] «se iniciará a las nueve horas la votación, que continuará sin interrupción hasta las veinte horas» «Sólo por causas de fuerza mayor podrá no iniciarse o suspenderse» «No obstante lo dispuesto en el párrafo dos de este artículo» -/
def votingHours : Nat × Nat := (9, 20)

/-! ## Money of the campaign -/

inductive Election where
  | general | local_ | european
  deriving DecidableEq, Repr

/-- Hundredths of a cent for each inhabitant, as printed. These are constant euros: the ministry fixes the updated sums within five days of the call, and those count.
    [LO:1985:5 art. 175] «el que resulte de multiplicar por 0,37 euros el número de habitantes correspondientes a la población de derecho de las circunscripciones donde presente sus candidaturas» «Por Orden del Ministerio de Economía y Hacienda se fijan las cantidades actualizadas en los cinco días siguientes a la convocatoria.»
    [LO:1985:5 art. 193] «multiplicar por 0,11 euros el número de habitantes correspondientes a las poblaciones de derecho de las circunscripciones donde presente sus candidaturas»
    [LO:1985:5 art. 227] «multiplicar por 0,19 euros el número de habitantes» «donde se haya solicitado que se efectúe la difusión de las papeletas» -/
def printedRate : Election → Nat
  | .general => 3700
  | .local_ => 1100
  | .european => 1900

/-- The limit in cents. `rate` in hundredths of a cent, `perProvince` in cents: the sums in force for the election at hand. The second counts only in local elections, for each province where the party stands in half of the towns.
    [LO:1985:5 art. 193] «Por cada provincia, aquellos que concurran a las elecciones en, al menos, el 50 por 100 de sus municipios, podrán gastar, además, otros 150.301,11 euros por cada una de las provincias en las que cumplan la referida condición.»
    [LO:1985:5 art. 131] «no podrá» […] «realizar gastos electorales que superen los límites establecidos en las disposiciones especiales de esta Ley, que se entenderán siempre referidos en euros constantes» -/
def spendingLimit (e : Election) (rate inhabitants provincesWithHalf : Nat) (perProvince : NatCents) : NatCents :=
  rate * inhabitants / 100 + (if e == .local_ then provincesWithHalf * perProvince else 0)

theorem printed_limit_100000 : spendingLimit .local_ (printedRate .local_) 100000 1 15030111 = 1100000 + 15030111 := by decide
theorem limit_grows (e : Election) (r a b p : Nat) (c : NatCents) (h : a ≤ b) : spendingLimit e r a p c ≤ spendingLimit e r b p c := by
  unfold spendingLimit; exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left r h)) _

/-- Inside the limit posters may take a fifth, and advertising in press and private radio another fifth. Money for envelopes and mail that the State subsidises is outside the limit when proved.
    [LO:1985:5 art. 55] «no podrá exceder del 20 por ciento del límite de gastos» [LO:1985:5 art. 58] «puedan superar el 20 por 100 del límite de gasto»
    [LO:1985:5 art. 175] «La cantidad subvencionada no estará incluida dentro del límite previsto en el apartado 2 de este artículo, siempre que se haya justificado la realización efectiva de la actividad» -/
def withinShares (limit posters pressAndRadio : NatCents) : Bool := decide (5 * posters ≤ limit) && decide (5 * pressAndRadio ≤ limit)

/-- When elections by direct vote coincide, the most that may be spent on top. Reading adopted of an awkward sentence: the addition is at most a quarter of the most allowed for general elections. [LO:1985:5 art. 131] «no podrán realizar gastos electorales suplementarios en cuantía superior en un 25 por 100 de los máximos permitidos para las elecciones a Cortes Generales» -/
def coincidenceExtra (generalLimit : NatCents) : NatCents := applyBpsFloor generalLimit 2500

/-- Spending counts as electoral from the call to the proclamation of those elected. [LO:1985:5 art. 130] «desde el día de la convocatoria hasta el de la proclamación de electos» «Alquiler de locales para la celebración de actos de campaña electoral.» «Remuneraciones o gratificaciones al personal no permanente que presta sus servicios a las candidaturas.» -/
def isElectoralSpending (call proclaimed day : Date) (listed : Bool) : Bool := listed && decide (call ≤ day) && decide (day ≤ proclaimed)

/-- Interest on the campaign loan goes on counting until the subsidy is received, after the proclamation. [LO:1985:5 art. 130] «Intereses de los créditos recibidos para la campaña electoral, devengados hasta la fecha de percepción de la subvención correspondiente.» -/
def interestIsElectoralSpending (call subsidyReceived accrued : Date) : Bool := decide (call ≤ accrued) && decide (accrued ≤ subsidyReceived)

inductive Contributor where
  | person | companyWithoutPublicContracts | companyWithPublicContract | publicBody | foreigner
  /-- Citizen of a State whose nationals may vote in local elections. -/
  | foreignerWithLocalVote
  deriving DecidableEq, Repr

/-- Who may pay into an electoral account, and up to how much for one party and one election: 10.000 euros. This is the answer of the electoral act alone, not the final one: the act on the finance of parties, groups of voters included, forbids all gifts of legal persons and of natural persons with a public contract (`PoliticalParties`).
    [LO:1985:5 art. 129] «Ninguna persona, física o jurídica, puede aportar más de 10.000 euros a las cuentas abiertas por un mismo partido, federación, coalición o agrupación para recaudar fondos en las elecciones convocadas.»
    [LO:1985:5 art. 128] «así como de las empresas que, mediante contrato vigente, prestan servicios o realizan suministros u obras para alguna de las Administraciones Públicas» «Queda igualmente prohibida la aportación a estas cuentas de fondos procedentes de Entidades o personas extranjeras, excepto los otorgados en el Presupuesto de los órganos de las Comunidades Europeas» «en el supuesto de elecciones municipales, únicamente con relación a las personas para quienes sea aplicable lo dispuesto en el artículo 13.2 de la Constitución» -/
def ceilingOfElectoralActAlone (c : Contributor) (e : Election) : NatCents :=
  match c with
  | .person | .companyWithoutPublicContracts => euros 10000
  | .foreignerWithLocalVote => if e == .local_ then euros 10000 else 0
  | .companyWithPublicContract | .publicBody | .foreigner => 0

/-- A supplier's claim must reach the administrator of the candidacy within sixty days of the vote or is void, unless the board admits a justified exception. The accounts pay debts made before for ninety days.
    [LO:1985:5 art. 125] «Toda reclamación por gastos electorales que no sea notificada a los correspondientes administradores en los sesenta días siguientes al de la votación se considerará nula y no pagadera. Cuando exista causa justificada, las Juntas Electorales Provinciales o, en su caso, la Junta Central, pueden admitir excepciones a esta regla.» «sólo se podrá disponer de los saldos de estas cuentas para pagar, en los noventa días siguientes al de la votación, gastos electorales previamente contraídos» -/
def claimPayable (vote notified : Date) (exceptionAdmitted : Bool) : Bool := decide (notified ≤ vote.addDays 60) || exceptionAdmitted
def accountsPayUntil (vote : Date) : Date := vote.addDays 90

theorem printer_in_august : claimPayable ⟨2027, 5, 23⟩ ⟨2027, 7, 22⟩ false = true ∧ claimPayable ⟨2027, 5, 23⟩ ⟨2027, 7, 23⟩ false = false ∧
    accountsPayUntil ⟨2027, 5, 23⟩ = ⟨2027, 8, 21⟩ := by decide

/-- Accounts of the campaign go to the Court of Auditors between the hundredth and the 125th day; suppliers with more than 10.000 euros and lenders report too. This binds parties that earned a subsidy of the State or asked for an advance on it.
    [LO:1985:5 art. 133] «Entre los cien y los ciento veinticinco días posteriores a las elecciones» «por gastos electorales superiores a 10.000 euros» «Las Entidades financieras de cualquier tipo que hubieran concedido crédito» -/
def accountsInTime (vote presented : Date) : Bool := decide (vote.addDays 100 ≤ presented) && decide (presented ≤ vote.addDays 125)
def supplierReports (invoiced : NatCents) : Bool := decide (euros 10000 < invoiced)

/-! ## Breaches -/

inductive Author where
  | authorityOrOfficial | privateParty
  deriving DecidableEq, Repr

/-- Least and most fine, in cents, of the electoral board for a breach that is no crime. Not for a party that passes its limit of spending: that has the fines of Ley Orgánica 8/2007 (`PoliticalParties`).
    [LO:1985:5 art. 153] «Toda infracción de las normas obligatorias establecidas en la presente Ley que no constituya delito será sancionada por la Junta Electoral competente. La multa será de 300 a 3.000 euros si se trata de autoridades o funcionarios y de 100 a 1.000 si se realiza por particulares.» «sobre régimen de encuestas electorales serán sancionadas con multa de 3.000 a 30.000 de euros» «A las infracciones electorales consistentes en la superación por los partidos políticos de los límites de gastos electorales les será de aplicación lo previsto en la Ley Orgánica 8/2007» -/
def fineRange (a : Author) (onPolls : Bool) : NatCents × NatCents :=
  if onPolls then (euros 3000, euros 30000) else if a == .authorityOrOfficial then (euros 300, euros 3000) else (euros 100, euros 1000)

/-- FINDING: on polls the crime and the fine have the same definition. Article 145 makes a crime of any breach of the rules on electoral polls, without degree or intent of its own, and article 153.2 fines the same breaches, while 153.1 keeps the fines for what is no crime. The text gives no line between a missing margin of error with a fine of 3.000 euros and prison.
    [LO:1985:5 art. 145] «Quienes infrinjan la normativa vigente en materia de encuestas electorales serán castigados con la pena de prisión de tres meses a un año, multa de doce a veinticuatro meses e inhabilitación especial»
    [LO:1985:5 art. 153] «Las infracciones de lo dispuesto en esta Ley sobre régimen de encuestas electorales» -/
def pollBreachIsCrime (breach : Bool) : Bool := breach
def pollBreachIsFined (breach : Bool) : Bool := breach
theorem poll_crime_and_fine_coincide (b : Bool) : pollBreachIsCrime b = pollBreachIsFined b := rfl

/-! ## Deputies and senators: what else they may do -/

inductive Activity where
  /-- Any public post or work paid by a public body or company. -/
  | publicPost
  /-- Extraordinary teaching or research in their own university, by a university professor, without running services, for the allowances of the rules. -/
  | ownUniversityExtraordinary
  /-- Board of a public body or company, chosen by the chamber or a parliament, for allowances only. -/
  | publicBoardElectedByChamber
  /-- A third seat on such boards: two are the most. -/
  | thirdPublicBoard
  /-- Lobbying or advice before public bodies on matters they decide, that touch a public service or seek public grants or guarantees. Not meant: the member's own affairs by right, and grants that a general rule gives automatically. -/
  | actingBeforePublicBodies
  /-- Contractor or guarantor of contracts paid with public funds, or post in such a company; the same in a company that leases or runs a monopoly. -/
  | publicContractor
  /-- Advice or any other service to public bodies or companies. -/
  | servicesToPublicSector
  /-- Chair, director, manager or services in a bank, insurer or company that calls on savings or credit. -/
  | creditOrInsurance
  /-- Holding above 10 % in a company with public contracts, bought after the election and not inherited. -/
  | newHoldingAboveTenPercentInContractor
  /-- Running of one's own or the family's assets. -/
  | ownAssets
  /-- The same, when the member with spouse or partner and minor children holds above 10 % of a business with public contracts. -/
  | ownAssetsWithTenPercentInContractor
  /-- Literary, scientific, artistic or technical work and its publication, as long as it is not at the same time one of the forbidden cases (such as a service to a public body). -/
  | creativeWork
  /-- An activity that the rules of the chamber declare incompatible with the duties of a member. -/
  | namedByRulesOfTheChamber
  /-- Any other private activity. -/
  | otherPrivate
  deriving DecidableEq, Repr

inductive Answer where
  | allowed | withLeaveOfTheChamber | incompatible
  deriving DecidableEq, Repr

/-- [LO:1985:5 art. 157] «será incompatible con el desempeño, por sí o mediante sustitución, de cualquier otro puesto, profesión o actividad, públicos o privados, por cuenta propia o ajena, retribuidos» «No obstante lo dispuesto en el apartado anterior, los parlamentarios que reúnan la condición de Profesores Universitarios podrán colaborar, en el seno de la propia Universidad, en actividades de docencia o investigación de carácter extraordinario»
    [LO:1985:5 art. 156] «cuando su elección corresponda a las respectivas Cámaras, a las Cortes Generales o a las Asambleas Legislativas de las Comunidades Autónomas» «En ningún caso, se podrá pertenecer a más de dos órganos colegiados de dirección»
    [LO:1985:5 art. 155] «Las causas de inelegibilidad de los Diputados y Senadores lo son también de incompatibilidad.» «Nadie podrá ser miembro de las dos Cámaras simultáneamente, ni acumular el acta de una Asamblea de Comunidad Autónoma con la de Diputado al Congreso.»
    [LO:1985:5 art. 158] «no podrán percibir más de una remuneración con cargo a los presupuestos» «sin perjuicio de las dietas e indemnizaciones que en cada caso corresponda por los compatibles»
    [LO:1985:5 art. 159] «es en todo caso incompatible la realización de las conductas siguientes» «Se exceptúan las actividades particulares que, en ejercicio de un derecho reconocido, realicen los directamente interesados» «La actividad de contratista o fiador de obras, servicios, suministros» «La participación superior al 10 por 100, adquirida en todo o en parte con posterioridad a la fecha de su elección como Diputado o Senador, salvo que fuere por herencia» «se exceptúan tan sólo» «La mera administración del patrimonio personal o familiar. Sin embargo, en ningún caso tendrán esta consideración las actividades privadas cuando el interesado, su cónyuge o persona vinculada a aquél en análoga relación de convivencia afectiva y descendientes menores de edad, conjunta o separadamente, tengan participación superior al 10 por 100» «La producción y creación literaria, científica, artística o técnica, así como las publicaciones derivadas de ellas, siempre que no se incurra en ninguno de los supuestos del artículo 157.2 o de los apartados 1 y 2 del presente artículo.» «Y cualesquiera otras actividades que por su naturaleza sean incompatibles con la dedicación y las obligaciones parlamentarias contenidas en los respectivos Reglamentos.» «Las actividades privadas distintas de las recogidas en el apartado 2 de este artículo que serán autorizadas por la respectiva Comisión de cada Cámara, previa petición expresa de los interesados.» -/
def Activity.answer : Activity → Answer
  | .ownUniversityExtraordinary | .publicBoardElectedByChamber | .ownAssets | .creativeWork => .allowed
  | .otherPrivate => .withLeaveOfTheChamber
  | _ => .incompatible

theorem leave_cannot_cover_lobbying : Activity.answer .actingBeforePublicBodies = .incompatible ∧ Activity.answer .otherPrivate = .withLeaveOfTheChamber := by decide

/-- A member who does not choose within the procedure gives up the seat, not the other post. The former post is kept in reserve. `goesOnAfterDeclaration`: the full chamber has declared that lobbying or services to the public sector were repeated or continued, and they go on; then the seat is lost whatever is chosen.
    [LO:1985:5 art. 160] «el parlamentario deberá optar entre el escaño y el cargo, actividad, percepción o participación incompatible. En el caso de no ejercitarse la opción, se entiende que renuncia al escaño.» «la realización ulterior de las actividades o servicios indicados llevará consigo la renuncia al escaño»
    [LO:1985:5 art. 157] «deberá garantizarse la reserva de puesto o plaza y de destino» -/
def keepsSeat (choosesSeat : Option Bool) (goesOnAfterDeclaration : Bool) : Bool := choosesSeat.getD false && !goesOnAfterDeclaration

theorem silence_costs_the_seat (g : Bool) : keepsSeat none g = false := rfl

/-- No public pension beside the seat; the right comes back when the seat ends. [LO:1985:5 art. 158] «no pueden percibir pensiones de derechos pasivos o de cualquier régimen de Seguridad Social público y obligatorio. El derecho al devengo por dichas pensiones se recuperará automáticamente desde el mismo momento de extinción de la condición de Diputado o Senador.» -/
def pensionPaid (memberNow : Bool) (pension : NatCents) : NatCents := if memberNow then 0 else pension

end SpanishLaw.Public.Elections
