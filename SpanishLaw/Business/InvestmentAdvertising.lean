import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Business.ClientClassification

/-!
# Advertising of investment products and services

What is advertising, what it must show, the house policy, the register of campaigns, orders to stop or correct and their days, and the duty of search engines and
social networks to check the advertiser.

COVERS L:2023:6 200, 246-247
COVERS BOE-A-2010-10314 2-6
COVERS BOE-A-2020-14107 norma-3, norma-4, norma-5, norma-6, norma-7, norma-8, norma-9
LEFT OUT L:2023:6 200: information that is not advertising (see ClientInformation)
LEFT OUT L:2023:6 246: which advertising could be put under authorisation
LEFT OUT BOE-A-2010-10314 2, 3: takeover communications, issuers exempt from the prospectus rules
LEFT OUT BOE-A-2010-10314 4: articles of repealed acts to which it still refers
LEFT OUT BOE-A-2010-10314 6: sanctions, warnings of the commission through its own media
LEFT OUT BOE-A-2020-14107 norma-5: only refers to other laws and to the annex
LEFT OUT BOE-A-2020-14107 norma-3, norma-4: the full list of products, tests of interest for alternative funds, persons exempt from the prospectus rules
LEFT OUT BOE-A-2020-14107 norma-9: administrative appeal and sanctions, which stay open besides the order
LEFT OUT BOE-A-2020-14107 norma-6, norma-7, norma-8: contents of the policy, of the register and of the request for a report
Scope: residents in Spain are addressed. Which rules bind whom depends on the kind of advertiser, see `Advertiser`; national advice firms are not named, so READING: they fall under the last group, any other entity.
The annex of the circular with the detailed principles for messages (past returns, warnings, size of letters) is not in the consolidated text that is stored here.
Telephone and electronic marketing to consumers is in the modules on distance marketing.
-/

namespace SpanishLaw.Business.InvestmentAdvertising

open SpanishLaw.Core

/-! ## Who is bound -/

/-- [BOE-A-2020-14107 art. norma-4] the persons to whom the circular applies. -/
inductive Advertiser where
  | investmentFirm
  /-- `usesBankRegister`: it applies the procedures, controls and register of the circular 4/2020 of the Banco de España to these products too. -/
  | bank (usesBankRegister : Bool)
  | fundManager
  | crowdfundingPlatform
  /-- Branch, or agent settled in Spain, of a foreign firm, bank or manager. -/
  | foreignThroughBranchOrAgent
  /-- From the Union in free provision of services, or from a third State without a branch. -/
  | foreignWithoutEstablishment
  /-- Interested party in a takeover bid or a public offer, not an intermediary. -/
  | offerParty
  /-- Anybody else, on own initiative or by commission. -/
  | anyOther
  deriving DecidableEq, Repr

/-- Whether the policy, the inside controls and the register (rules six and seven) are owed. [BOE-A-2020-14107 art. norma-4] «que deberán ajustarse a lo previsto en las normas 5, 8 y 9 y en el anexo de esta Circular» for the last three. A bank owes them as well, but may meet them by the circular of its own supervisor, see `houseDutiesMet`. -/
def Advertiser.owesHouseRules : Advertiser → Bool
  | .foreignWithoutEstablishment | .offerParty | .anyOther => false
  | _ => true

/-! ## What is advertising -/

inductive Communication where
  /-- To the public, to promote a contract on a service or instrument, in any medium. [BOE-A-2010-10314 art. 2] «circulares y cartas que formen parte de una campaña de difusión, llamadas telefónicas, visitas a domicilio o cualquier otro sistema de divulgación» -/
  | promotion
  /-- Only generic facts on the firm. [BOE-A-2010-10314 art. 2] «siempre que no se encuentren relacionadas con una oferta pública de valores o instrumentos financieros ni supongan una apelación a la adquisición de los mismos» -/
  | corporate (linkedToOffer callToBuy : Bool)
  /-- Presentations to analysts or institutional investors in the placing period. -/
  | institutionalPresentation
  /-- Periodical research of analysts. -/
  | periodicalResearch
  /-- Information needed for a contract, as the law obliges to give it. -/
  | contractInformation
  /-- Objective data of an instrument, or a letter to clients on the state of the markets. `opinionIncluded`: subjective elements or value judgements. -/
  | objectiveData (opinionIncluded : Bool)
  /-- To draw attention to the management or marketing of funds by an entity, even with no fund named. [BOE-A-2010-10314 art. 2] «aunque la comunicación no se refiera de forma individualizada a una institución concreta» -/
  | fundActivityInGeneral
  deriving DecidableEq, Repr

/-- [BOE-A-2010-10314 art. 2] «No se consideran actividades publicitarias, y por tanto quedan excluidas de esta orden: a) Las campañas publicitarias corporativas» [BOE-A-2020-14107 art. norma-3] «Los contenidos informativos precisos para la contratación de productos o servicios sujetos a esta Circular» «que no incluyan elementos subjetivos o juicios de valor sobre el mismo» -/
def Communication.isAdvertising : Communication → Bool
  | .promotion => true
  | .corporate offer call => offer || call
  | .objectiveData opinion => opinion
  | .fundActivityInGeneral => true
  | _ => false

/-! ## The message -/

structure Message where
  /-- [BOE-A-2010-10314 art. 4] «clara, suficiente, objetiva y no engañosa y deberá quedar explícito y patente el carácter publicitario del mensaje» -/
  clearAndSufficient : Bool
  misleading : Bool
  identifiedAsAdvertising : Bool
  /-- A prospectus must be drawn up for the product. -/
  prospectusRequired : Bool
  /-- [BOE-A-2010-10314 art. 4] «la publicidad deberá declarar que se ha publicado o se publicará un folleto e indicará dónde pueden, o podrán, obtenerlo los inversores» -/
  saysWhereProspectusIs : Bool
  consistentWithProspectus : Bool
  /-- Units of an investment fund. -/
  fundUnits : Bool
  fundRegistered : Bool
  /-- To retail clients or the public. -/
  toRetailOrPublic : Bool
  /-- The product or service may not be sold to retail clients. -/
  productBarredForRetail : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 200] «Toda información dirigida a la clientela, incluida la de carácter publicitario, deberá ser imparcial, clara y no engañosa. Las comunicaciones publicitarias deberán ser identificables con claridad como tales.» [BOE-A-2010-10314 art. 5] «no se podrán iniciar antes de que tales instituciones estén inscritas en los registros oficiales de la CNMV» [BOE-A-2020-14107 art. norma-3] «En ningún caso se podrá realizar actividad
    publicitaria dirigida a inversores minoristas o al público en general referida a cualquier producto o servicio cuya venta o prestación esté prohibida» for them. -/
def Message.lawful (m : Message) : Bool :=
  m.clearAndSufficient && !m.misleading && m.identifiedAsAdvertising && (!m.prospectusRequired || (m.saysWhereProspectusIs && m.consistentWithProspectus)) &&
    (!m.fundUnits || m.fundRegistered) && !(m.toRetailOrPublic && m.productBarredForRetail)

/-- No leave of the commission is needed before a campaign. [BOE-A-2020-14107 art. norma-9] «no requerirá autorización previa de la CNMV» Crypto-assets shown as an investment may be put under control: [L:2023:6 art. 247] «La CNMV podrá someter a autorización u otras modalidades de control administrativo» «aunque no se trate de actividades o productos previstos en esta ley» -/
def authorisationNeeded (cryptoUnderSpecialControl : Bool) : Bool := cryptoUnderSpecialControl

/-! ## In the house -/

structure House where
  /-- [BOE-A-2020-14107 art. norma-6] «El órgano de administración será el responsable de aprobar la política de comunicación comercial, que deberá contar con el informe favorable de la función de cumplimiento normativo» -/
  policyApprovedByBoard : Bool
  complianceReportFavourable : Bool
  everyPieceReviewed : Bool
  registerKept : Bool
  /-- [BOE-A-2020-14107 art. norma-6] «retirar en un plazo razonable la publicidad de productos o servicios que ya no estén disponibles para el público» -/
  staleAdvertisingWithdrawn : Bool
  /-- An influencer or other provider canvasses clients. [BOE-A-2020-14107 art. norma-6] «salvo que se trate de entidades autorizadas a prestar tales servicios» -/
  providersCanvass : Bool
  providersAuthorised : Bool
  /-- Member of a system of self-regulation. -/
  selfRegulation : Bool
  /-- [BOE-A-2020-14107 art. norma-8] «obtendrán al menos un informe de consulta previa positivo sobre cada pieza publicitaria con contenido diferencial antes de proceder a su difusión» «Sin perjuicio de lo dispuesto en la norma 6, y en particular de la obligación de la entidad de llevar a cabo una revisión interna de las piezas publicitarias» -/
  positivePriorReport : Bool
  deriving DecidableEq, Repr

def House.lawful (h : House) : Bool :=
  h.policyApprovedByBoard && h.complianceReportFavourable && h.everyPieceReviewed && h.registerKept && h.staleAdvertisingWithdrawn && (!h.providersCanvass || h.providersAuthorised) && (!h.selfRegulation || h.positivePriorReport)

/-- The duties inside the house by kind of advertiser. The prior report of a self-regulation system is owed by every member of one, because rule eight binds all. A bank that applies the circular of the Banco de España is taken to comply with rules six and seven, but not as to providers who canvass: [BOE-A-2020-14107 art. norma-4]
    «En todo caso, deberán incluir procedimientos para dar cumplimiento a lo previsto en la norma 6.ª2.d) vi de esta Circular.» Its membership of a self-regulation system follows the terms of that other circular. -/
def houseDutiesMet (a : Advertiser) (h : House) : Bool :=
  match a with
  | .bank true => !h.providersCanvass || h.providersAuthorised
  | _ => if a.owesHouseRules then h.lawful else !h.selfRegulation || h.positivePriorReport

/-- Whether the board may choose a simplified policy and register. [BOE-A-2020-14107 art. norma-6] «entidades de reducida dimensión y cuya actividad publicitaria sea limitada y se refiera principalmente a productos de inversión no complejos» -/
def simplifiedPolicyAllowed (small limitedAdvertising mainlyNonComplex reasonedBoardDecision : Bool) : Bool := small && limitedAdvertising && mainlyNonComplex && reasonedBoardDecision

/-- Last day of the register of a campaign. [BOE-A-2020-14107 art. norma-7] «durante cinco años desde el inicio de la campaña publicitaria» -/
def keepRegisterUntil (campaignStart : Date) : Date := civilExpiry campaignStart (.years 5)

/-! ## Orders of the commission -/

/-- What the commission may demand. [BOE-A-2010-10314 art. 6] «respecto de las que se haya registrado o se vaya a registrar un folleto o en las que intervenga una entidad habilitada para prestar servicios de inversión» it may demand that the advertising stop or be corrected; [BOE-A-2010-10314 art. 6] «respecto de las que no se haya registrado ni se vaya a registrar un folleto informativo y en las que no intervenga una entidad
    habilitada» only generic warnings. The order speaks of offers of instruments; article 246.2 of the law gives the action to stop in general. -/
inductive Demand where
  | stopOrCorrect
  | genericWarnings
  deriving DecidableEq, Repr

def demandByOrder (prospectus authorisedEntityTakesPart : Bool) : Demand := if prospectus || authorisedEntityTakesPart then .stopOrCorrect else .genericWarnings

/-- Form of the demand. [BOE-A-2010-10314 art. 6] «otorgando, en todo caso, un plazo mínimo de audiencia a la entidad» «Cuando las medidas contempladas en este artículo se ejerzan sobre entidades sujetas a la supervisión del Banco de España, deberán ser notificadas con carácter previo al citado organismo.» -/
def demandInForm (heard underBankSupervisor bankSupervisorToldBefore : Bool) : Bool := heard && (!underBankSupervisor || bankSupervisorToldBefore)

/-- Diligence in a sanction case on the message. [BOE-A-2020-14107 art. norma-9] «se entenderá que la entidad actuó diligentemente si la pieza publicitaria se hubiese ajustado al contenido del informe de consulta previa positivo» «salvo que dicho informe contradiga manifiestamente lo dispuesto en esta Circular» Without that report the text presumes nothing: `none`. -/
def diligencePresumed (followsPositiveReport reportPlainlyAgainstCircular : Bool) : Option Bool := if followsPositiveReport && !reportPlainlyAgainstCircular then some true else none

/-- Last day to answer a demand for information, to comply or object, and to carry out a confirmed order. Another time may be fixed for the last two; for a demand for information the circular gives only the three days. [BOE-A-2020-14107 art. norma-9] «en un plazo de tres días hábiles, bien acreditar su cumplimiento ante la CNMV, bien objetarlo» «deberá cumplirlo en el plazo máximo de tres días hábiles, salvo que la CNMV establezca un plazo distinto en la notificación» -/
def answerBy (p : Place) (notified : Date) (otherDays : Option Nat) : Date := adminDaysExpiry p notified (otherDays.getD 3)

/-- Last day on which a correction may be ordered. [BOE-A-2010-10314 art. 6] «en cualquier momento desde el comienzo hasta el fin de la actividad publicitaria y, en caso de rectificación hasta seis meses después de finalizada la misma» -/
def correctionOrderedBy (campaignEnd : Date) : Date := civilExpiry campaignEnd (.months 6)

/-- [BOE-A-2010-10314 art. 6] «la rectificación se efectuará por los mismos medios empleados para la difusión de la campaña y con idéntico alcance» -/
def correctionLawful (sameMedia sameReach : Bool) : Bool := sameMedia && sameReach

/-! ## Search engines and networks -/

/-- [L:2023:6 art. 246] «Los buscadores de internet, redes sociales y medios de comunicación recabarán información que indique que los anunciantes de instrumentos financieros o servicios de inversión al público general que pretenden anunciarse en sus sistemas cuentan con la correspondiente autorización» «comprobarán que dichos anunciantes no se encuentran incluidos en la relación de entidades advertidas» -/
def platformMayPublish (askedForAuthorisation advertiserAuthorised onWarningList : Bool) : Bool := askedForAuthorisation && advertiserAuthorised && !onWarningList

/-! ## Theorems -/

/-- A corporate campaign becomes advertising as soon as it invites to buy. -/
theorem corporate_turns (b : Bool) : (Communication.corporate b true).isAdvertising = true := by cases b <;> rfl

/-- A product closed to retail clients cannot be advertised to the public, however clear the message. -/
theorem barred_product (m : Message) (h1 : m.toRetailOrPublic = true) (h2 : m.productBarredForRetail = true) : m.lawful = false := by simp [Message.lawful, h1, h2]

/-- Somebody who is no financial entity needs no policy and no register, but answers for the message. -/
theorem outsider_no_register (h : House) (hs : h.selfRegulation = false) : houseDutiesMet .anyOther h = true := by simp [houseDutiesMet, Advertiser.owesHouseRules, hs]

/-- A positive report of the self-regulation body does not replace the review inside the house. -/
theorem outside_report_not_enough (h : House) (hr : h.everyPieceReviewed = false) : h.lawful = false := by simp [House.lawful, hr]

/-- A platform that did not ask is at fault even if the advertiser is in order. -/
theorem platform_must_ask (a w : Bool) : platformMayPublish false a w = false := rfl

/-! ## Worked cases -/

/-- A campaign from 1 March 2026: register until 1 March 2031, five years from the start and not from the end. -/
example : keepRegisterUntil ⟨2026, 3, 1⟩ = ⟨2031, 3, 1⟩ := by decide

/-- Order notified on Thursday 5 March 2026: answer by Tuesday 10 March. -/
example : answerBy .plain ⟨2026, 3, 5⟩ none = ⟨2026, 3, 10⟩ := by decide

/-- Fund units advertised before the fund is registered. -/
example : (Message.mk true false true true true true true false true false).lawful = false := by decide

end SpanishLaw.Business.InvestmentAdvertising
