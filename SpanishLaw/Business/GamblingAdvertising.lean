import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Advertising of gambling

RD 958/2020: what operators with a state licence may advertise, when and where, sponsorship, promotions. The Supreme Court annulled several parts in 2024; annulled rules are not in force and are not here. The licences themselves are in `Public/Gambling.lean`.

COVERS RD:2020:958 2, 5, 7, 11-13, 17-27, 37
COVERS L:2011:13 7
COVERS L:2022:13 91, 123
LEFT OUT RD:2020:958 3: definitions
LEFT OUT RD:2020:958 6, 8, 9, 10, 14, 16: earlier authorization, truth, social responsibility and safe gambling, free games, exclusion lists
LEFT OUT RD:2020:958 5: general advertising law applies besides, see `Advertising.lean`
LEFT OUT RD:2020:958 7: trade marks of groups, comparison with other operators
LEFT OUT RD:2020:958 13: information owed on the conditions of a promotion, loyalty schemes
LEFT OUT RD:2020:958 15: annulled, as are 13.1, 13.3, 23.1, 25.3, 26.2 and 26.3 (judgments of the Supreme Court of April 2024)
LEFT OUT L:2022:13 91: other duties of platforms, see `Advertising.lean`
LEFT OUT RD:2020:958 17: rules of the Autonomous Communities for posters
LEFT OUT RD:2020:958 21: contests, information on the price
LEFT OUT RD:2020:958 23, 26: technical marks, search engines
LEFT OUT RD:2020:958 28-36: self-regulation, information, supervision
LEFT OUT RD:2020:958 37: liability of the media
LEFT OUT L:2011:13 7: advice of self-regulation bodies
LEFT OUT L:2022:13 123: other subjects, see `Advertising.lean`
-/

namespace SpanishLaw.Business.GamblingAdvertising

open SpanishLaw.Core

/-- Only operators whose licence allows advertising may advertise; media must check this. [L:2011:13 art. 7] «queda prohibida la publicidad, patrocinio o promoción, bajo cualquier forma, de los juegos de suerte, envite o azar y la publicidad o promoción de los operadores de juego, cuando se carezca de la correspondiente autorización para la realización de publicidad contenida en el título habilitante» «deberá constatar que quien solicite la inserción de los anuncios o reclamos publicitarios dispone del correspondiente título habilitante» [RD:2020:958 art. 5] «Se considerarán prohibidas las comunicaciones comerciales que infrinjan las normas vigentes que les sean de aplicación» [RD:2020:958 art. 2] «Difundan comunicaciones comerciales de las
    actividades de juego o de sus operadores a través de cualquier medio o soporte» -/
def mayAdvertise (licenceAllowsAdvertising : Bool) : Bool := licenceAllowsAdvertising

/-! ## Hours in audiovisual media -/

inductive Game where
  /-- Bets, casino, slot machines and all that has no special rule. -/
  | betsAndCasino
  | mutualBets | instantLottery | bingo
  | contest | deferredLottery | raffle
  deriving DecidableEq, Repr

/-- Where the advertisement stands. -/
structure Slot where
  /-- Minutes since midnight. -/
  minute : Nat
  /-- During a live broadcast of a sports or other competition. -/
  duringLiveEvent : Bool
  /-- In the block just before or after a programme for children. -/
  nextToChildrensProgramme : Bool
  /-- Within the hours of reinforced protection of minors, which the decree takes from the older act of 2010; an input. -/
  protectedHours : Bool
  /-- A contest that is part of a programme rated as not recommended under eighteen. -/
  insideProgrammeFor18 : Bool
  deriving DecidableEq, Repr

/-- `alsoHeavyLicence`: the operator also holds licences for games of the first kind. Art. 19 leaves out only contests, deferred lotteries and raffles from the rule on live events, so for the middle group it applies. The protected hours are named by reference to the audiovisual act of 2010, which the act of 2022 replaced.
    [RD:2020:958 art. 18] «únicamente podrán emitirse entre la 01:00 y las 05:00 horas, sin perjuicio de las reglas especiales establecidas en los artículos 19 a 22» [RD:2020:958 art. 19] «durante las retransmisiones en directo de acontecimientos deportivos, hípicos u otros de naturaleza competitiva, únicamente podrán emitirse entre la 01:00 y las 05:00 horas, sin perjuicio de las reglas especiales establecidas en los artículos 21 y 22» «que resulten capturadas por la retransmisión audiovisual» [RD:2020:958 art. 20] «no podrán emitirse dentro de las franjas horarias de protección reforzada» «Estas franjas horarias únicamente serán aplicables cuando el operador no ostente licencias singulares asociadas a las modalidades de juegos a las que resultan de
    aplicación las reglas de difusión audiovisual recogidas en el artículo 18.» [RD:2020:958 art. 21] «no podrán emitirse en los bloques publicitarios inmediatamente anteriores o posteriores a programas dirigidos específica o principalmente al público infantil» [RD:2020:958 art. 22] «así como las relativas a rifas, no podrán emitirse en los bloques publicitarios inmediatamente anteriores o posteriores a programas dirigidos específica o principalmente al público infantil»
    [L:2022:13 art. 123] «se podrá emitir excepcionalmente fuera del horario establecido en el apartado anterior siempre que así se determine en la normativa sectorial» «En cualquier caso, se prohíbe» A contest inside a programme for adults has hours of its own: [RD:2020:958 art. 21] «únicamente podrán emitirse entre las 22:00 horas y las 6:00 horas del día siguiente» -/
def Game.mayRun (g : Game) (alsoHeavyLicence : Bool) (s : Slot) : Bool :=
  let night := decide (60 ≤ s.minute) && decide (s.minute < 300)
  match g with
  | .betsAndCasino => night && !s.nextToChildrensProgramme
  | .mutualBets | .instantLottery | .bingo =>
    if alsoHeavyLicence || s.duringLiveEvent then night && !s.nextToChildrensProgramme else !s.protectedHours && !s.nextToChildrensProgramme
  | .contest => !s.nextToChildrensProgramme && (!s.insideProgrammeFor18 || decide (1320 ≤ s.minute) || decide (s.minute < 360))
  | .deferredLottery | .raffle => !s.nextToChildrensProgramme

theorem hours_examples :
    Game.betsAndCasino.mayRun false ⟨120, false, false, false, false⟩ = true ∧ Game.betsAndCasino.mayRun false ⟨1290, true, false, false, false⟩ = false ∧ Game.deferredLottery.mayRun false ⟨1290, true, false, false, false⟩ = true ∧ Game.bingo.mayRun true ⟨1290, false, false, false, false⟩ = false ∧ Game.bingo.mayRun false ⟨1290, false, false, false, false⟩ = true ∧
    Game.contest.mayRun false ⟨1290, false, false, false, true⟩ = false ∧ Game.contest.mayRun false ⟨1320, false, false, false, true⟩ = true ∧ Game.betsAndCasino.mayRun false ⟨120, false, true, false, false⟩ = false := by decide

/-- A bookmaker's board seen in the broadcast of an evening match counts as an advertisement of that hour. -/
theorem stadium_board : Game.betsAndCasino.mayRun true ⟨1290, true, false, false, false⟩ = false := by decide

/-! ## Sponsorship, minors, promotions -/

inductive Sponsorship where
  | shirt | stadiumName | teamOrCompetitionName | eventForMinors
  /-- Boards and the like within the hours above. -/
  | boardsWithinHours
  | other
  deriving DecidableEq, Repr

/-- [RD:2020:958 art. 12] «No será admisible el patrocinio en camisetas o equipaciones deportivas.» «No podrán realizarse actividades de patrocinio que consistan en la utilización del nombre, marca o denominación comercial de un operador para identificar a una instalación deportiva o a cualquier centro de entretenimiento.» «sustituir o añadir al nombre de un equipo o competición deportiva» «cuya participación esté restringida en exclusiva a menores de edad» «deberá ajustarse a las limitaciones horarias» -/
def Sponsorship.allowed : Sponsorship → Bool
  | .shirt | .stadiumName | .teamOrCompetitionName | .eventForMinors => false
  | .boardsWithinHours | .other => true

theorem no_shirts : Sponsorship.shirt.allowed = false := rfl

/-- Every advertisement needs: recognizable as such, the operator's name, the warning for minors, and nothing that appeals to them. [RD:2020:958 art. 7] «deben ser claramente identificables y reconocibles como tales» «deberá indicarse con claridad la denominación social o el nombre o imagen comercial del operador de juego» [RD:2020:958 art. 11] «Las comunicaciones comerciales deberán incluir la advertencia de que las personas menores de edad no podrán participar en actividades de juego» «Resulten, por su contenido o diseño, racional y objetivamente aptas para atraer la atención o el interés particular de las personas menores de edad» -/
def formInOrder (recognizable operatorNamed warningMinors appealsToMinors : Bool) : Bool := recognizable && operatorNamed && warningMinors && !appealsToMinors

/-- To whom a promotion (bonus) may be directed. New customers are no longer excluded: that rule was annulled. [RD:2020:958 art. 13] «Queda prohibida cualquier clase de actividad promocional de un operador dirigida específicamente, además de a las personas prohibidas o autoexcluidas de conformidad con lo dispuesto en el artículo 10.2.g), a aquellos de sus clientes que hayan sido catalogados como jugadores con un comportamiento de juego de riesgo» «no podrán recibir ningún tipo de promoción personalizada en los 30 días siguientes a aquel en que esos nuevos límites económicos hayan entrado en vigor» «no podrán recibir ningún tipo de promoción personalizada mientras puedan cancelar dicha retirada» -/
structure Player where
  bannedOrSelfExcluded : Bool
  riskBehaviour : Bool
  /-- Day on which higher limits of deposit took effect. -/
  higherLimitsFrom : Option Date
  withdrawalStillCancellable : Bool
  deriving DecidableEq, Repr

def Player.mayGetPersonalPromotion (p : Player) (today : Date) : Bool :=
  !p.bannedOrSelfExcluded && !p.riskBehaviour && !p.withdrawalStillCancellable && (match p.higherLimitsFrom with | none => true | some d => !(decide (d < today) && decide (today ≤ d.addDays 30)))

theorem promotion_examples :
    Player.mayGetPersonalPromotion ⟨false, false, none, false⟩ ⟨2026, 5, 1⟩ = true ∧ Player.mayGetPersonalPromotion ⟨false, false, some ⟨2026, 4, 1⟩, false⟩ ⟨2026, 5, 1⟩ = false ∧ Player.mayGetPersonalPromotion ⟨false, false, some ⟨2026, 4, 1⟩, false⟩ ⟨2026, 5, 2⟩ = true := by decide

/-- What the advertisement of a promotion may not do. [RD:2020:958 art. 13] «No podrán trasladar la percepción falsa o equívoca de gratuidad o de falta de onerosidad de la promoción, ni inducir a confusión respecto a la naturaleza del juego.» «No incluirán testimonios de personas beneficiarias previas, reales o figurados, de la promoción.» «No podrán basarse en la habilidad del jugador.» -/
def promotionContentAllowed (falselyFree testimonials basedOnSkill : Bool) : Bool := !falselyFree && !testimonials && !basedOnSkill

/-! ## Mail, internet, platforms -/

inductive Medium where
  | post
  /-- Electronic mail or the like. -/
  | email (consent bannedSelfExcludedOrAtRisk : Bool)
  /-- Covering most of a page unasked, which only the operator's own portal may do; it must always be easy to close. -/
  | overlay (onOwnPortal easyToClose : Bool)
  /-- A page that also promotes operators without a Spanish licence to residents, or infringes intellectual property. -/
  | unlawfulSite
  /-- Social network; `tools`: see `toolsPresent`. -/
  | network (tools : Bool)
  /-- Video platform that has means to keep it from minors, to block advertisements, and to set hours. -/
  | videoPlatform (keepFromMinors blockAdvertisements setHours : Bool)
  deriving DecidableEq, Repr

/-- [RD:2020:958 art. 17] «Se prohíben las comunicaciones comerciales remitidas a través de correo postal.» [RD:2020:958 art. 24] «sólo podrá realizarse con el consentimiento de la persona interesada» «Personas que hayan ejercitado su facultad de autoexclusión.» «Estas prohibiciones no se aplicarán desde el día siguiente a aquel en que estas personas dejen de estar inscritas en el Registro General de Interdicciones de Acceso al Juego» [RD:2020:958 art. 23] «no se superpondrán al contenido principal de la página o aplicación, bloqueando la mayor parte de dicho contenido, sin que exista una acción previa de la persona, con excepción de aquellas que se desarrollen exclusivamente en el propio portal del operador» «deberán poder ser cerradas o detener su ejecución con facilidad» «páginas web o aplicaciones que, a su vez, promocionen actividades de juego de entidades sin título habilitante en España» [RD:2020:958 art. 25] «Instrumentos para evitar que esas comunicaciones se dirijan a
    menores de edad.» [RD:2020:958 art. 26] «Mecanismos de bloqueo u ocultación de anuncios emergentes por parte de sus usuarios.» [RD:2020:958 art. 25] «Herramientas que permitan establecer modelos de control de franjas horarias» The ban on mail to a person begins at midnight of the second day after the entry, self-exclusion or detection. -/
def Medium.allowed : Medium → Bool
  | .post | .unlawfulSite => false
  | .overlay own easy => own && easy
  | .email consent excluded => consent && !excluded
  | .network tools => tools
  | .videoPlatform a b c => a && b && c

/-- Advertisements for non-customers on social networks are allowed again, if the network has the tools. -/
theorem networks : (Medium.network true).allowed = true ∧ (Medium.email true true).allowed = false := by decide

/-- Whether a user's own channel on a video platform may carry gambling advertisements, at any hour; what the platform itself sells keeps the hours above. [L:2022:13 art. 91] «tengan como actividad principal el ofrecimiento de información o contenidos sobre las actividades de juego» «mecanismos de control de acceso a personas menores de edad disponibles en la plataforma, así como la difusión periódica de mensajes sobre juego seguro o responsable» «no tendrán que ajustarse al régimen de franjas horarias previsto en los apartados 7 y 8 del artículo 123» -/
def userChannelMayAdvertise (mainlyAboutGambling ageControl saferGamblingMessages : Bool) : Bool := mainlyAboutGambling && ageControl && saferGamblingMessages

/-- A football channel may not advertise a bookmaker, at no hour. -/
theorem football_channel (a m : Bool) : userChannelMayAdvertise false a m = false := rfl

/-- Whether a social network has the tools; `segmentingByAnnulledModels`: the third condition, see below. -/
def toolsPresent (keepFromMinors blockAdvertisements : Bool) (segmentingByAnnulledModels : Option Bool) : Option Bool :=
  if !keepFromMinors || !blockAdvertisements then some false else segmentingByAnnulledModels

/-- FINDING: the annulment left empty references. Art. 26.1.c asks for tools to choose the public by the models of paragraph 2, but paragraph 2 was annulled; so a network cannot be measured against that condition any more, and `tools` rests on the other two. [RD:2020:958 art. 26] «Herramientas que permitan segmentar el público al que se dirigen esas comunicaciones comerciales en alguno de los modelos previstos en el apartado 2.» -/
theorem annulled_model : toolsPresent true true none = none := rfl

/-- Tipsters: only those who publish all their results, never persons known for something else; after a breach no new contract for three years. The bar on famous persons in advertisements in general was annulled, this one stands. [RD:2020:958 art. 27] «no podrán, en ningún caso, ser suscritos con personas que hubieran adquirido relevancia o notoriedad pública como consecuencia de actividades distintas de la pronosticación de apuestas» «la imposibilidad de suscribir un nuevo contrato con esta en los tres años siguientes a contar desde dicha resolución» -/
def tipsterContractAllowed (publishesAllResults knownForSomethingElse : Bool) (lastTermination : Option Date) (today : Date) : Bool :=
  publishesAllResults && !knownForSomethingElse && (match lastTermination with | none => true | some d => decide (civilExpiry d (.years 3) < today))

theorem footballer_as_tipster (d : Date) : tipsterContractAllowed true true none d = false := by simp [tipsterContractAllowed]

/-- The operator answers for what others run on his order. [RD:2020:958 art. 37] «los operadores de juego serán responsables del cumplimiento de las disposiciones en materia de comunicaciones comerciales previstas en el Título I de este Real Decreto cuando esas comunicaciones se difundan, emplacen o realicen por su cuenta o encargo» -/
def operatorAnswers (onHisAccountOrOrder : Bool) : Bool := onHisAccountOrOrder

end SpanishLaw.Business.GamblingAdvertising
