import SpanishLaw.Business.Advertising

/-!
# Audiovisual advertising: kinds, what counts in the time limits, breaks, screen, radio and on demand

Goes on from `Business/Advertising`, which has the subjects and hours (tobacco, alcohol, gambling), the totals, influencers and fines. Here: which kind a message is, what it must show, whether its minutes count, where it may stand, and which rules bind which service. Also the public broadcaster and the hours of programmes unfit for minors.

COVERS L:2022:13 85, 99, 121-142
COVERS L:2009:8 7
LEFT OUT L:2022:13 122, 123: hours and forbidden subjects (`Business/Advertising`, `Business/GamblingAdvertising`)
LEFT OUT L:2022:13 124: what advertising must not do to minors (`Advertising.minorsRespected`)
LEFT OUT L:2022:13 98: codes of co-regulation and ratings by age
LEFT OUT L:2022:13 141: decree on transparencies, overlays and split screen, which the act only announces
LEFT OUT L:2022:13 143-145: exclusive rights and short news extracts are no rules on advertising
LEFT OUT L:2009:8 7: other income of the public broadcaster
-/

namespace SpanishLaw.Business.AudiovisualAdvertising

open SpanishLaw.Core SpanishLaw.Business.Advertising

/-! ## Services and the rules that bind them -/

inductive Service where
  | linearTelevision
  | televisionOnDemand
  | radio
  | audioOnDemand
  /-- Messages that the platform itself sells or organizes. -/
  | videoPlatform
  deriving DecidableEq, Repr

/-- Groups of rules: section 1 (arts. 121-125), section 2 (126-134), section 3 (135-141) without the totals, and the totals of art. 137. -/
inductive Rules where
  | contentAndMinors
  | kinds
  | formAndBreaks
  | totals
  deriving DecidableEq, Repr

/-- [L:2022:13 art. 135] «Los prestadores del servicio de comunicación audiovisual televisivo lineal tienen derecho a emitir comunicaciones comerciales audiovisuales de acuerdo con los límites previstos en la sección 1.ª y sección 2.ª y los artículos siguientes.»
    [L:2022:13 art. 142] «tienen derecho a emitir comunicaciones comerciales audiovisuales de acuerdo con los límites previstos en la sección 1.ª, sección 2.ª y sección 3.ª, salvo lo previsto en el artículo 137»
    [L:2022:13 art. 85] «tienen derecho a emitir comunicaciones comerciales audiovisuales de acuerdo con los límites previstos en la sección 1.ª y 2.ª del capítulo IV del título VI, salvo la limitación horaria establecida en el apartado 5 del artículo 123, que no les será de aplicación»
    [L:2022:13 art. 91] «cumplen lo establecido en la sección 1.ª del capítulo IV del título VI, salvo la limitación horaria establecida en los apartados 4 y 5 del artículo 123, que no les será de aplicación» -/
def Service.bound (s : Service) (r : Rules) : Bool :=
  match s, r with
  | _, .contentAndMinors => true
  | .videoPlatform, .kinds => false
  | _, .kinds => true
  | .linearTelevision, .formAndBreaks | .televisionOnDemand, .formAndBreaks => true
  | _, .formAndBreaks => false
  | .linearTelevision, .totals => true
  | _, .totals => false

/-- Only linear television has a greatest quantity of advertising; radio could carry nothing but advertisements. -/
theorem totals_only_for_linear (s : Service) : s.bound .totals = true ↔ s = .linearTelevision := by cases s <;> decide

/-- Each group of rules that binds the radio binds television too. -/
theorem television_has_all (s : Service) (r : Rules) (h : s.bound r = true) : Service.linearTelevision.bound r = true := by cases r <;> rfl

/-! ## Kinds of commercial message -/

/-- Whether a message falls under these rules. [L:2022:13 art. 121] «las imágenes o sonidos destinados a promocionar, de manera directa o indirecta, los bienes, servicios o imagen de una persona física o jurídica dedicada a una actividad económica, que acompañan o se incluyen en un programa o en un vídeo generado por el usuario a cambio de una remuneración o contraprestación similar a favor del prestador del servicio de comunicación audiovisual, o bien con fines de autopromoción» -/
def isCommercial (promotes economicActivity paid selfPromotion : Bool) : Bool := promotes && ((economicActivity && paid) || selfPromotion)

/-- Kinds, and other things on the screen that art. 137 names. -/
inductive Message where
  /-- [L:2022:13 art. 126] «toda forma de comunicación comercial audiovisual de una persona física o jurídica, pública o privada, relacionada con su actividad comercial, industrial, artesanal o profesional, con objeto de promocionar el suministro de bienes o prestación de servicios» -/
  | spot
  /-- [L:2022:13 art. 127] «la comunicación comercial audiovisual que informa sobre el servicio de comunicación audiovisual, la programación, el contenido del catálogo del prestador del servicio de comunicación audiovisual» `foreignMessage`: something in it has nothing to do with the programmes or the goods derived from them. -/
  | selfPromotion (foreignMessage : Bool)
  | sponsorship
  /-- [L:2022:13 art. 129] «toda forma de comunicación comercial audiovisual que incluya, muestre o se refiera a un producto, servicio o marca comercial de manera que figure en un programa o en un vídeo generado por usuarios, a cambio de una remuneración o contraprestación similar» -/
  | productPlacement
  /-- [L:2022:13 art. 130] «el presentador o cualquiera de los participantes del programa, utilizando el escenario, la ambientación y el atrezo del programa, expone las características de un bien o servicio, de manera que dicho fragmento no puede ser emitido de manera independiente al programa correspondiente» -/
  | telepromotion
  /-- [L:2022:13 art. 131] «la comunicación comercial audiovisual de ofertas directas al público con miras al suministro de bienes o la prestación de servicios» Length without interruption in minutes. -/
  | teleshopping (minutes : Nat)
  /-- Neutral frames between programme and advertising and between advertisements. -/
  | neutralFrame
  /-- [L:2022:13 art. 133] «la información audiovisual sobre obras audiovisuales en cuya financiación haya participado el prestador del servicio de comunicación audiovisual para dar cumplimiento a la obligación de financiación anticipada» `shownAsSuch`: apart from the advertising and with the words *cultura europea*. -/
  | europeanCulture (shownAsSuch : Bool)
  /-- [L:2022:13 art. 134] «el que se difunde gratuitamente por un prestador del servicio de comunicación audiovisual con un objetivo de interés general, por afectar a un bien público que requiera especial protección o promoción» -/
  | publicService (freeOfCharge : Bool)
  /-- Hybrid, interactive or over connected television. -/
  | hybrid
  /-- Overlay that cannot be taken out of a sports broadcast; `broadcasterPaid`: the broadcaster gets something for it. -/
  | inseparableOverlay (broadcasterPaid : Bool)
  /-- A kind that the act does not define. -/
  | undefined
  deriving DecidableEq, Repr

/-- Whether its minutes count for the 144 and 72 of art. 137. [L:2022:13 art. 137] «Se excluyen expresamente del cómputo previsto en el apartado anterior los siguientes tipos de comunicaciones comerciales y contenidos audiovisuales: a) Marcos neutrales presentes entre el contenido editorial y los anuncios publicitarios o de televenta, y entre los propios anuncios publicitarios. b) Autopromoción. c) Patrocinio. d) Emplazamiento de producto. e) Espacios de promoción de apoyo a la cultura europea. f) Anuncios de servicio público o de carácter benéfico. g) Espacios de televenta. h) Publicidad híbrida, interactiva o prestada mediante televisión conectada.
    i) Sobreimpresiones que formen parte indivisible de la retransmisión de acontecimientos deportivos y por las que el prestador del servicio de comunicación audiovisual televisivo lineal no perciba contraprestación alguna.» «Cualquier otro tipo de comunicación comercial audiovisual no definida en la sección 2.ª se someterá al límite cuantitativo previsto en el apartado 1 de este artículo.»
    [L:2022:13 art. 127] «Los mensajes audiovisuales o locuciones verbales ajenos a la programación o a los productos accesorios directamente derivados de programas incluidos en las autopromociones se considerarán anuncios publicitarios a todos los efectos.»
    Readings adopted: telepromotion is defined in section 2 and not among the exceptions, so number 1 holds and it counts; an offer shorter than the fifteen minutes of a teleshopping window is no *espacio de televenta* and counts; a notice for the public good that is paid, or a European window without its marks, is an ordinary advertisement. -/
def Message.counts : Message → Bool
  | .spot | .telepromotion | .undefined => true
  | .selfPromotion foreign => foreign
  | .teleshopping n => decide (n < 15)
  | .europeanCulture asSuch => !asSuch
  | .publicService free => !free
  | .inseparableOverlay paid => paid
  | .sponsorship | .productPlacement | .neutralFrame | .hybrid => false

/-- Two ways to show a product in a programme: placement does not count, telepromotion does. -/
theorem placement_free_telepromotion_counts : Message.productPlacement.counts = false ∧ Message.telepromotion.counts = true := ⟨rfl, rfl⟩

/-- An item of a broadcasting day: first minute since midnight, length, kind. -/
structure Item where
  start : Minute
  minutes : Nat
  message : Message
  deriving DecidableEq, Repr

/-- Minutes that an item has from `a` up to `b`. -/
def Item.within (i : Item) (a b : Minute) : Nat := min (i.start + i.minutes) b - max i.start a

/-- Counted minutes of a day in a block. -/
def countedIn (day : List Item) (a b : Minute) : Nat := ((day.filter fun i => i.message.counts).map fun i => i.within a b).sum

/-- Whether the day keeps to the limits. [L:2022:13 art. 137] «a) Máximo de ciento cuarenta y cuatro minutos entre las 6:00 y las 18:00 horas. b) Máximo de setenta y dos minutos entre las 18:00 y las 24:00 horas.» An item over the hour is divided. -/
def dayAllowed (day : List Item) : Bool := quantityAllowed (countedIn day 360 1080) (countedIn day 1080 1440)

/-- Seventy minutes of spots in the evening leave room for any amount of teleshopping windows and self-promotion, but not for three minutes of telepromotion. -/
theorem day_examples :
    dayAllowed [⟨1200, 70, .spot⟩, ⟨1320, 60, .teleshopping 60⟩, ⟨1290, 20, .selfPromotion false⟩] = true ∧
    dayAllowed [⟨1200, 70, .spot⟩, ⟨1320, 3, .telepromotion⟩] = false ∧
    dayAllowed [⟨1200, 70, .spot⟩, ⟨1320, 3, .selfPromotion true⟩] = false ∧
    dayAllowed [⟨1070, 20, .spot⟩, ⟨1200, 62, .spot⟩] = true := by decide

/-- What does not count never breaks the limit. -/
theorem uncounted_is_free (day : List Item) (i : Item) (h : i.message.counts = false) : dayAllowed (i :: day) = dayAllowed day := by
  simp [dayAllowed, countedIn, List.filter, h]

/-- A channel or catalogue of nothing but advertising has no limit. [L:2022:13 art. 132] «Se considera servicio de comunicación comercial audiovisual la programación dedicada en exclusiva a emitir anuncios publicitarios y de televenta.» «tienen derecho a crear servicios de comunicación comercial audiovisual y catálogos de comunicación comercial previstos en el apartado primero y segundo, respectivamente, sin ninguna limitación cuantitativa» -/
def quantityLimited (s : Service) (onlyAdvertising : Bool) : Bool := s.bound .totals && !onlyAdvertising

/-! ## Form -/

/-- Loudness. [L:2022:13 art. 121] «El nivel sonoro de las comunicaciones comerciales audiovisuales no puede ser superior al nivel medio del programa que le precede.» In any one unit of level. -/
def loudnessAllowed (advertisement meanOfProgrammeBefore : Nat) : Bool := decide (advertisement ≤ meanOfProgrammeBefore)

/-- Word *publicidad* on the screen, for a message that viewers may take for something else. [L:2022:13 art. 136] «La comunicación comercial audiovisual cuyas características de emisión puedan confundir al espectador sobre su carácter publicitario incluirá una sobreimpresión permanente y legible con la indicación «publicidad».» «sin perjuicio de que se puedan utilizar otras técnicas publicitarias distintas del anuncio publicitario dentro de un programa cumpliendo siempre con los otros preceptos del presente capítulo» -/
def markedCorrectly (mayConfuse : Finding) (permanentReadableWord : Bool) : Option Bool := if permanentReadableWord then some true else mayConfuse.decide false true

/-- [L:2022:13 art. 131] «Los espacios de televenta deberán ser fácilmente identificables como tales por medios ópticos y acústicos y tendrán una duración mínima ininterrumpida de quince minutos. 3. Se prohíbe insertar televenta durante los programas infantiles.» -/
def teleshoppingAllowed (minutes : Nat) (opticalMark acousticMark duringChildrensProgramme : Bool) : Bool := decide (15 ≤ minutes) && opticalMark && acousticMark && !duringChildrensProgramme

/-- [L:2022:13 art. 133] «Los espacios promocionales de apoyo a la cultura europea estarán separados gráfica y acústicamente de los bloques publicitarios y en ellos deberán aparecer necesariamente las palabras «cultura europea».» -/
def europeanWindow (separateInPictureAndSound wordsShown broadcasterFinancedWork : Bool) : Message := .europeanCulture (separateInPictureAndSound && wordsShown && broadcasterFinancedWork)

theorem trailer_without_words_counts : (europeanWindow true false true).counts = true ∧ (europeanWindow true true true).counts = false := by decide

/-! ## Sponsorship and product placement -/

/-- When something is shown: at the start, after each break, at the end. -/
structure Notices where
  atStart : Bool
  afterEachBreak : Bool
  atEnd : Bool
  deriving DecidableEq, Repr

def Notices.all (n : Notices) : Bool := n.atStart && n.afterEachBreak && n.atEnd

structure SponsoredProgramme where
  content : Content
  /-- Contributor who runs no audiovisual or platform service and makes no audiovisual works. -/
  sponsorOutsideTheTrade : Bool
  named : Notices
  affectsContentOrSchedule : Finding
  /-- Direct appeal to buy, in particular by promotional references. -/
  appealsToBuy : Bool

/-- [L:2022:13 art. 128] «Se podrá patrocinar toda la programación, salvo los noticiarios y los programas de contenido informativo de actualidad.» On radio and audio on demand [L:2022:13 art. 85] «podrán patrocinar toda la programación, salvo los noticiarios»
    [L:2022:13 art. 128] «cualquier contribución que una persona física o jurídica, pública o privada, no vinculada a la prestación del servicio de comunicación audiovisual o del servicio de intercambio de vídeos a través de plataforma, ni a la producción de obras audiovisuales, haga a la financiación» «a) Incluir el nombre, el logotipo, o cualquier otro símbolo, producto o servicio del patrocinador al principio, al inicio de cada reanudación posterior a una interrupción y al final del programa. b) No afectar al contenido del programa o comunicación audiovisual patrocinados ni a su horario de emisión o presencia en el catálogo de manera que se vea afectada la responsabilidad editorial del prestador del servicio de comunicación audiovisual.
    c) No incitar directamente a la compra o arrendamiento de bienes o servicios, en particular, mediante referencias de promoción concretas a éstos.» `none`: money of a broadcaster, platform or producer is no *patrocinio* by the definition, so these conditions do not judge it. -/
def SponsoredProgramme.allowed (p : SponsoredProgramme) (radio : Bool) : Option Bool :=
  if !p.sponsorOutsideTheTrade then none
  else if p.content.maySponsor radio && p.named.all && !p.appealsToBuy then p.affectsContentOrSchedule.decide false true else some false

/-- A placement in a programme. -/
structure Placement where
  content : Content
  affectsIndependence : Finding
  appealsToBuyOrPromotes : Bool
  undueProminence : Finding
  /-- Made or ordered by the broadcaster or one of its subsidiaries. -/
  ownProduction : Bool
  identified : Notices

/-- [L:2022:13 art. 129] «Se podrá realizar el emplazamiento de producto con carácter general en toda la programación salvo en los noticiarios y los programas de contenido informativo de actualidad, los programas relacionados con la protección del consumidor, los programas religiosos y los programas infantiles.» On radio [L:2022:13 art. 85] «salvo en los noticiarios, los programas relacionados con la protección del consumidor, los programas religiosos y los programas infantiles»
    [L:2022:13 art. 129] «a) No influir en el contenido editorial ni en la organización del horario de programación ni en la del catálogo de una manera que afecte a la responsabilidad e independencia editorial del prestador del servicio de comunicación audiovisual. b) No incitar directamente a la compra o arrendamiento de bienes o servicios ni incluir referencias de promoción concretas a dichos bienes o servicios. c) No conceder una prominencia indebida a los productos de que se trate.
    d) Identificar que se trata de un emplazamiento de producto al principio, al inicio de cada reanudación posterior a una interrupción y al final del programa cuando dichos programas hayan sido producidos o encargados por el prestador del servicio de comunicación audiovisual o por una de sus filiales.» -/
def Placement.allowed (p : Placement) (radio : Bool) : Option Bool :=
  if !p.content.mayPlaceProducts radio || p.appealsToBuyOrPromotes || (p.ownProduction && !p.identified.all) then some false
  else if p.affectsIndependence = .established ∨ p.undueProminence = .established then some false
  else if p.affectsIndependence = .denied ∧ p.undueProminence = .denied then some true else none

/-- A sponsor must be named whoever made the programme; a placement in a bought film need not be shown. This holds for a paid placement too. -/
theorem bought_film_needs_no_notice :
    (Placement.mk .other .denied false .denied false ⟨false, false, false⟩).allowed false = some true ∧
    (Placement.mk .other .denied false .denied true ⟨true, false, true⟩).allowed false = some false ∧
    (SponsoredProgramme.mk .other true ⟨true, false, true⟩ .denied false).allowed false = some false := by decide

/-! ## Breaks and the screen -/

/-- Programmes in which breaks have a rule. Series, serials and documentaries made for television are outside the limit for films: [L:2022:13 art. 138] «La transmisión de películas realizadas para televisión (con exclusión de las series, los seriales y los documentales), películas cinematográficas y noticiarios podrá ser interrumpida para emitir comunicaciones comerciales audiovisuales una vez por cada periodo previsto de treinta minutos como mínimo.»
    «La emisión de comunicaciones comerciales audiovisuales debe respetar la integridad del programa en el que se inserta y de las unidades que lo conforman.» `Programme.breaks` counts whole periods of thirty scheduled minutes. -/
def breaksAllowed (p : Programme) (scheduledMinutes breaks : Nat) (integrityKept : Finding) : Option Bool :=
  match p.breaks scheduledMinutes with
  | some most => if breaks ≤ most then (if breaks = 0 then some true else integrityKept.decide true false) else some false
  | none => if breaks = 0 then some true else integrityKept.decide true false

/-- Four breaks in a film of 110 minutes are one too many; in an episode of a series of the same length nothing but its integrity sets a bound. -/
theorem film_and_series : breaksAllowed .film 110 4 .established = some false ∧ breaksAllowed .film 110 3 .established = some true ∧ breaksAllowed .seriesOrDocumentary 110 9 .established = some true := by decide

/-- In a sports broadcast. [L:2022:13 art. 139] «únicamente podrán ser interrumpidas para emitir comunicaciones comerciales audiovisuales aisladas cuando el acontecimiento se encuentre detenido y siempre y cuando permitan seguir el desarrollo del acontecimiento» -/
def sportsBreakAllowed (eventStopped canStillBeFollowed : Bool) : Bool := eventStopped && canStillBeFollowed

/-- Advertising beside the programme on the same screen. [L:2022:13 art. 141] «podrán difundir comunicaciones comerciales audiovisuales simultánea o paralelamente a los programas a través del uso de la misma pantalla, salvo en noticiarios y servicios religiosos»
    [L:2022:13 art. 139] «siempre y cuando su tamaño no dificulte el visionado del acontecimiento deportivo y de conformidad con el desarrollo reglamentario» [L:2022:13 art. 141] «sin perjuicio de lo previsto en el artículo 139 para acontecimientos deportivos» -/
def splitScreenAllowed (p : Content) (sports : Bool) (sizeHampersView : Bool) : Bool := decide (p ≠ .news) && decide (p ≠ .religious) && (!sports || !sizeHampersView)

/-- Whose leave an overlay needs. [L:2022:13 art. 140] «requerirá el consentimiento expreso del prestador del servicio de comunicación audiovisual responsable de dicho servicio, con excepción de aquellas superposiciones que sean iniciadas por los usuarios en el ejercicio de sus derechos legítimos» For a network or set maker that puts its own messages over the signal. -/
def overlayAllowed (expressConsentOfBroadcaster startedByLawfulUser : Bool) : Bool := expressConsentOfBroadcaster || startedByLawfulUser

/-- FINDING: a children's programme may be a place for split-screen advertising at any moment, within the totals of the day, although it can be interrupted only once in thirty minutes and not at all if it is no longer than that: art. 141 keeps free only news and religious services. -/
theorem children_split_screen (m : Nat) (h : m ≤ 30) : splitScreenAllowed .children false false = true ∧ Programme.children.breaks m = some 0 := by
  refine ⟨by decide, ?_⟩
  simp [Programme.breaks, h]

/-- Hybrid and interactive advertising needs the consent of the user to the use of his data as the law on data protection asks it. [L:2022:13 art. 141] «En el caso de que los prestadores de servicios de comunicación audiovisual empleen técnicas basadas en publicidad hibrida o interactiva, se deberá respetar las disposiciones establecidas en el Reglamento (UE) 2016/679 del Parlamento Europeo y del Consejo, de 27 de abril de 2016, y en la Ley Orgánica 3/2018, de 5 de diciembre, respecto al consentimiento de los usuarios y el tratamiento de sus datos personales.» -/
def hybridAllowed (dataProtectionKept : Finding) : Option Bool := dataProtectionKept.decide true false

/-- Special rules come besides. [L:2022:13 art. 125] «Sin perjuicio de lo establecido en esta ley, se aplicará la normativa específica a las comunicaciones comerciales audiovisuales relativas, entre otras cuestiones, a: a) Publicidad institucional. b) Protección del medio ambiente. c) La seguridad de las personas. d) Servicios bancarios y financieros. e) Productos alimenticios. f) Participación política y propaganda electoral.» The list is open. -/
def enoughToKeepThisAct (specialRulesExist specialRulesKept : Bool) : Bool := !specialRulesExist || specialRulesKept

/-! ## Programmes unfit for minors -/

/-- Hours of free linear television for programmes rated for eighteen and over, for esoteric programmes with the audience and for gambling. [L:2022:13 art. 99] «Los programas cuya calificación por edad «No recomendada para menores de dieciocho años» solo podrán emitirse entre las 22:00 y las 6:00 horas.»
    «solo podrán emitir programas relacionados con el esoterismo y las paraciencias, basados en la participación activa de los usuarios, entre la 1:00 y las 5:00 horas» «solo podrán emitir programas de actividades de juegos de azar y apuestas entre la 1:00 y las 5:00 horas, salvo los sorteos de modalidades o productos de lotería cuya comercialización está reservada en exclusiva a los operadores designados al efecto» «Quedan igualmente excluidos de la limitación sobre franjas horarias establecida en el párrafo anterior los juegos de concursos» -/
inductive AdultProgramme where
  | ratedEighteen
  | esotericWithAudience
  /-- `reservedLotteryOrContest`: a draw of the reserved lotteries, or a contest that belongs to the ordinary work of the broadcaster and promotes no gambling. -/
  | gambling (reservedLotteryOrContest : Bool)
  deriving DecidableEq, Repr

/-- `conditionalAccess`: subscribers only. The hours for the rating of eighteen hold for free television; the other two for both. -/
def AdultProgramme.mayRun (p : AdultProgramme) (conditionalAccess : Bool) (t : Minute) : Bool :=
  match p with
  | .ratedEighteen => conditionalAccess || between 1320 360 t
  | .esotericWithAudience => between 60 300 t
  | .gambling exempt => exempt || between 60 300 t

/-- FINDING: programmes rated for adults may start at 22:00 and advertising of wine and beer at 20:30, so that for an hour and a half alcohol is advertised while the programmes must still fit those under eighteen. -/
theorem alcohol_before_the_watershed (t : Minute) (h : 1230 ≤ t) (k : t < 1320) :
    (Subject.lightAlcohol false).mayRun .television t = true ∧ AdultProgramme.ratedEighteen.mayRun false t = false := by
  have a : ¬ t < 360 := Nat.not_lt.mpr (Nat.le_trans (by decide) h)
  have b : ¬ 1320 ≤ t := Nat.not_le.mpr k
  simp [Subject.mayRun, AdultProgramme.mayRun, between, h, a, b]

/-! ## The public broadcaster -/

/-- What the state broadcaster (RTVE) may carry. [L:2009:8 art. 7] «siempre que los ingresos no procedan de actividades de publicidad, ni se trate de ingresos derivados de la prestación del servicio de comunicación audiovisual de acceso condicional, salvo por lo indicado en los apartados siguientes»
    «a) Comunicaciones comerciales audiovisuales excluidas del cómputo del límite cuantitativo recogidas en el artículo 137.2.a), b), c), d), e), f), g) e i) de la Ley 13/2022, de 7 de julio, General de Comunicación Audiovisual.» Letter h, hybrid advertising, is not among them. `otherLetter`: the message falls under one of the other three permissions: «b) Emisión de programas y retransmisiones deportivas y culturales con contrato de patrocinio u otras formas de comunicación comercial asociadas a dichos patrocinios, que se enmarquen dentro de la misión de servicio público de la Corporación de Radio y Televisión Española, S.A., y limitados a la financiación de su adquisición o producción. c) Comunicaciones comerciales audiovisuales procedentes de la explotación del servicio de comunicación audiovisual en el ámbito internacional. d) Explotación de los contenidos en el ámbito digital.» -/
def stateBroadcasterMay (m : Message) (otherLetter : Bool) : Bool := otherLetter || (!m.counts && decide (m ≠ .hybrid))

/-- No spots and no telepromotion on the state channels outside those permissions, but sponsors, placements and teleshopping windows. -/
theorem state_broadcaster_examples :
    stateBroadcasterMay .spot false = false ∧ stateBroadcasterMay .telepromotion false = false ∧ stateBroadcasterMay .hybrid false = false ∧
    stateBroadcasterMay .sponsorship false = true ∧ stateBroadcasterMay .productPlacement false = true ∧ stateBroadcasterMay (.teleshopping 20) false = true ∧
    stateBroadcasterMay .spot true = true := by decide

end SpanishLaw.Business.AudiovisualAdvertising
