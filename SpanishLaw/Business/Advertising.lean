import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Advertising

Unlawful advertising and advertising contracts (Ley 34/1988); advertising in television, on demand, radio and video platforms, with its hours and limits (Ley 13/2022); who counts as an influencer (RD 444/2024).

COVERS L:1988:34 2-9, 11-12, 14-16, 18-19, 21-22
COVERS L:2022:13 85, 91, 94, 121-124, 128-129, 131, 136-139, 142, 157-161
COVERS RD:2024:444 2-4
LEFT OUT L:1988:34 5: special rules for medicines and other goods; prohibitions by decree for alcohol; places where it may not be sold or drunk
LEFT OUT L:1988:34 6-bis: repealed; comparative advertising is in the act on unfair competition, see `UnfairCompetition.Comparison`
LEFT OUT L:2022:13 136: other techniques within a programme (`Business/AudiovisualAdvertising`)
LEFT OUT L:1988:34 10, 13, 17, 20: control of circulation, definitions of the contracts
LEFT OUT L:2022:13 86-93: duties of video platforms besides advertising
LEFT OUT L:2022:13 122-124: discrimination, body image, food for children, medicines, in the words of the text
LEFT OUT L:2022:13 125-127, 130, 132-135, 140-141: kinds of message, what counts, breaks and screen (`Business/AudiovisualAdvertising`)
LEFT OUT L:2022:13 159: light infringements that have nothing to do with advertising
LEFT OUT L:2022:13 160: withdrawal of licences
LEFT OUT L:2022:13 162: enforcement of fines
-/

namespace SpanishLaw.Business.Advertising

open SpanishLaw.Core

/-! ## Unlawful advertising -/

/-- Advertising is any communication in a trade or profession to promote contracts. [L:1988:34 art. 2] «con el fin de promover de forma directa o indirecta la contratación de bienes muebles o inmuebles, servicios, derechos y obligaciones» -/
def isAdvertising (inTradeOrProfession promotesContracts : Bool) : Bool := inTradeOrProfession && promotesContracts

/-- Grounds. [L:1988:34 art. 3] «La publicidad que atente contra la dignidad de la persona o vulnere los valores y derechos reconocidos en la Constitución Española» «como mero objeto desvinculado del producto que se pretende promocionar» «la que promueva la prostitución» «la publicidad que promueva las prácticas comerciales para la gestación por sustitución» «La publicidad dirigida a menores que les incite a la compra de un bien o de un servicio, explotando su inexperiencia o credulidad, o en la que aparezcan persuadiendo de la compra a padres o tutores.» «La publicidad engañosa, la publicidad desleal y la publicidad agresiva» [L:1988:34 art. 4] «pueda actuar sobre el público destinatario sin ser conscientemente percibida» -/
structure Grounds where
  /-- Against dignity or constitutional rights, degrading or stereotyped images of women, violence or discrimination against minors, sexist, racist or like stereotypes. -/
  againstDignity : Finding
  promotesProstitution : Bool
  promotesCommercialSurrogacy : Bool
  exploitsMinors : Finding
  subliminal : Bool
  breaksSpecialRules : Bool
  /-- Misleading, unfair or aggressive under the act on unfair competition. -/
  unfair : Finding
  deriving DecidableEq, Repr

def Grounds.unlawful (g : Grounds) : Option Bool :=
  if g.againstDignity = .established ∨ g.promotesProstitution ∨ g.promotesCommercialSurrogacy ∨ g.exploitsMinors = .established ∨ g.subliminal ∨ g.breaksSpecialRules ∨ g.unfair = .established then some true
  else if g.againstDignity = .denied ∧ g.exploitsMinors = .denied ∧ g.unfair = .denied then some false else none

/-- Actions are those of the act on unfair competition, see `UnfairCompetition.lean`. Against degrading images of women, and commercial surrogacy, also equality bodies, women's associations and the public prosecutor may ask for declaration, cessation, removal and rectification. A contract can be avoided and money claimed back together with cessation. [L:1988:34 art. 6] «serán las establecidas con carácter general para las acciones derivadas de la competencia desleal» «frente a la publicidad ilícita por utilizar de forma discriminatoria o vejatoria la imagen de la mujer o por promover las prácticas comerciales para la gestación por sustitución, están legitimados» -/
def womensBodiesMaySue (degradingImageOfWomen commercialSurrogacy : Bool) : Bool := degradingImageOfWomen || commercialSurrogacy

/-- Advertising must show that it is. [L:1988:34 art. 9] «Los anunciantes deberán asimismo desvelar inequívocamente el carácter publicitario de sus anuncios.» -/
def disclosureOwed : Bool := true

/-! ## Contracts -/

inductive Clause where
  /-- Shifts or limits liability towards third persons. -/
  | limitsLiabilityToThirdPersons
  /-- Guarantees the economic result of the campaign, or liability for it. -/
  | guaranteesResult
  | other
  deriving DecidableEq, Repr

/-- [L:1988:34 art. 11] «no podrán incluirse cláusulas de exoneración, imputación o limitación de la responsabilidad frente a terceros en que puedan incurrir las partes como consecuencia de la publicidad» [L:1988:34 art. 12] «Se tendrá por no puesta cualquier cláusula por la que, directa o indirectamente, se garantice el rendimiento económico o los resultados comerciales de la publicidad, o se prevea la exigencia de responsabilidad por esta causa.» [L:1988:34 art. 7] «Los contratos publicitarios se regirán por las normas contenidas en el presente Título, y en su defecto por las reglas generales del Derecho Común.» -/
def Clause.allowed : Clause → Bool
  | .other => true | _ => false

/-- A promise of ten per cent more sales does not bind the agency. -/
theorem guarantee_of_sales_void : Clause.guaranteesResult.allowed = false := rfl

/-- What the advertiser gets. -/
structure Remedies where
  terminate : Bool
  moneyBack : Bool
  repetition : Bool
  priceReduction : Bool
  damages : Bool
  deriving DecidableEq, Repr

inductive AgencyBreach where
  /-- Essential elements differ from contract or express instructions. -/
  | notAsAgreed
  /-- Not done, or late, without justification. -/
  | notDoneOrLate
  deriving DecidableEq, Repr

/-- [L:1988:34 art. 15] «éste podrá exigir una rebaja de la contraprestación o la repetición total o parcial de la publicidad en los términos pactados, y la indemnización, en uno y otro caso, de los perjuicios» [L:1988:34 art. 16] «el anunciante podrá resolver el contrato y exigir la devolución de lo pagado, así como la indemnización de daños y perjuicios» Reduction and repetition are alternatives. [L:1988:34 art. 8] «Es anunciante la persona natural o jurídica en cuyo interés se realiza la publicidad.» -/
def AgencyBreach.remedies : AgencyBreach → Remedies
  | .notAsAgreed => ⟨false, false, true, true, true⟩
  | .notDoneOrLate => ⟨true, true, false, false, true⟩

/-- The same for the agency: the advertiser who ends or breaks the contract alone and without justification owes damages, and what was advertised before is paid. [L:1988:34 art. 16] «si el anunciante resolviere o incumpliere injustificada y unilateralmente el contrato con la agencia sin que concurran causas de fuerza mayor o lo cumpliere sólo de forma parcial o defectuosa, la agencia podrá exigir la indemnización por daños y perjuicios» «La extinción del contrato no afectará a los derechos de la agencia por la publicidad realizada antes del cumplimiento.» -/
def advertiserOwesDamages (endedOrBroken justified forceMajeure : Bool) : Bool := endedOrBroken && !justified && !forceMajeure

/-- Price that is still owed to the medium when the advertisement did not run. If the medium is the cause, the advertiser or agency chooses: a later broadcast at the agreed terms, for the price, or the end of the contract with the money back; damages come besides in both cases. If they are the cause, they owe damages and the whole price; when the medium has filled the space with other advertising the text only says that the full price is not due, so the amount left is `none`; so is the case of force majeure, which the article only excepts. Sponsorship follows these rules as far as they fit: [L:1988:34 art. 22] «se regirá por las normas del contrato de difusión publicitaria en cuanto le sean aplicables»
    [L:1988:34 art. 19] «Salvo caso de fuerza mayor, cuando el medio no difunda la publicidad, el anunciante o a la agencia podrán optar entre exigir una difusión posterior en las mismas condiciones pactadas o denunciar el contrato con devolución de lo pagado por la publicidad no difundida.» «a satisfacerle íntegramente el precio, salvo que el medio haya ocupado total o parcialmente con otra publicidad las unidades de tiempo o espacio contratadas» [L:1988:34 art. 18] «vendrá obligado a ejecutar de nuevo la publicidad en los términos pactados» -/
def priceWhenNotRun (price : NatCents) (forceMajeure advertisersFault laterBroadcastChosen spaceRefilled : Bool) : Option NatCents :=
  if forceMajeure then none
  else if !advertisersFault then some (if laterBroadcastChosen then price else 0)
  else if spaceRefilled then none else some price

theorem not_run_examples : priceWhenNotRun (euros 5000) false false false false = some 0 ∧ priceWhenNotRun (euros 5000) false false true false = some (euros 5000) ∧ priceWhenNotRun (euros 5000) false true false false = some (euros 5000) := by decide

/-- Rights in the creations: presumed given exclusively to the advertiser or agency, for the purposes of the contract, unless agreed otherwise. This is the opposite of the general rule for authors in `CopyrightContracts.lean`. [L:1988:34 art. 21] «No obstante lo dispuesto en el párrafo anterior, los derechos de explotación de las creaciones publicitarias se presumirán, salvo pacto en contrario, cedidos en exclusiva al anunciante o agencia, en virtud del contrato de creación publicitaria y para los fines previstos en el mismo.» -/
def creationRightsPass (agreedOtherwise withinPurposes : Bool) : Bool := !agreedOtherwise && withinPurposes

/-- Neither side may use for other ends what the other supplied. [L:1988:34 art. 14] «El anunciante deberá abstenerse de utilizar para fines distintos de los pactados cualquier idea, información o material publicitario suministrado por la agencia.» Sponsorship: [L:1988:34 art. 22] «a cambio de una ayuda económica para la realización de su actividad deportiva, benéfica, cultural, científica o de otra índole, se compromete a colaborar en la publicidad del patrocinador» -/
def mayUseMaterial (agreedPurpose : Bool) : Bool := agreedPurpose

/-! ## Hours in audiovisual services -/

/-- Minutes since midnight of the broadcast. -/
abbrev Minute := Nat

/-- From `a` up to but not including `b`, also over midnight. The text says *entre … y …*; the last minute itself is taken as outside. -/
def between (a b t : Minute) : Bool := if a ≤ b then decide (a ≤ t) && decide (t < b) else decide (a ≤ t) || decide (t < b)

inductive Subject where
  | tobacco
  | strongAlcohol  -- over 20 degrees
  /-- Up to 20 degrees; `inseparableFromSignal`: part of rights acquired together with a signal, such as boards in a stadium abroad. -/
  | lightAlcohol (inseparableFromSignal : Bool)
  | esoteric
  /-- Gambling; exceptions for lotteries and lighter games are in `GamblingAdvertising.lean`. -/
  | gambling
  | ordinary
  deriving DecidableEq, Repr

inductive Channel where
  | television | radioOrAudioOnDemand
  /-- Advertising that the video platform itself sells or organizes; behind an age check. -/
  | videoPlatform
  deriving DecidableEq, Repr

/-- Whether the advertisement may run at that minute. [L:2022:13 art. 123] «Se prohíbe la comunicación comercial audiovisual de cigarrillos y demás productos de tabaco, incluidos los cigarrillos electrónicos y sus envases de recarga» «con un nivel superior a veinte grados, excepto cuando sea emitida entre la 1:00 y las 5:00 horas» «excepto cuando sea emitida entre las 20:30 horas y las 5:00 horas y fuera de ese horario cuando dichas comunicaciones comerciales audiovisuales formen parte indivisible de la adquisición de derechos y de la producción de la señal a difundir» «relacionada con el esoterismo y las paraciencias solo se podrá emitir entre la 1:00 horas y las 5:00 horas» «relacionada con los juegos de azar y apuestas solo
    podrá emitirse entre la 1:00 y las 5:00 horas, sin perjuicio de lo previsto en el apartado 8» [L:2022:13 art. 85] «salvo la limitación horaria establecida en el apartado 5 del artículo 123, que no les será de aplicación» [L:2022:13 art. 91] «salvo la limitación horaria establecida en los apartados 4 y 5 del artículo 123, que no les será de aplicación» [L:2022:13 art. 142] «salvo lo previsto en el artículo 137»
    The act on advertising forbids spirits outside 1:00 to 5:00 in any audiovisual advertising ([L:1988:34 art. 5] «Se prohíbe la comunicación comercial audiovisual de bebidas alcohólicas con un nivel superior a veinte grados, excepto cuando sea emitida entre la 1:00 y las 5:00 horas.») and has no exception for platforms. Reading adopted: the exception for platforms, which speaks of them alone, goes before. -/
def Subject.mayRun (s : Subject) (c : Channel) (t : Minute) : Bool :=
  match s with
  | .tobacco => false
  | .strongAlcohol => decide (c = .videoPlatform) || between 60 300 t
  | .lightAlcohol inseparable => decide (c ≠ .television) || inseparable || between 1230 300 t
  | .esoteric | .gambling => between 60 300 t
  | .ordinary => true

theorem alcohol_examples :
    Subject.strongAlcohol.mayRun .television 120 = true ∧ Subject.strongAlcohol.mayRun .television 1320 = false ∧ (Subject.lightAlcohol false).mayRun .television 1229 = false ∧ (Subject.lightAlcohol false).mayRun .television 1230 = true ∧ (Subject.lightAlcohol false).mayRun .radioOrAudioOnDemand 600 = true ∧ Subject.strongAlcohol.mayRun .radioOrAudioOnDemand 600 = false := by decide

/-- Beer and wine may be advertised whenever spirits may. -/
theorem light_whenever_strong (c : Channel) (i : Bool) (t : Minute) (h : Subject.strongAlcohol.mayRun c t = true) : (Subject.lightAlcohol i).mayRun c t = true := by
  cases c <;> cases i <;> simp_all [Subject.mayRun, between] <;> omega

/-- What makes any advertisement for alcohol forbidden at every hour. [L:2022:13 art. 123] «Se dirija específicamente a menores, o presenten a menores consumiendo dichas bebidas.» «Asocie el consumo a la mejora del rendimiento físico o a la conducción de vehículos.» «Dé la impresión de que su consumo contribuye al éxito social o sexual» «No incluya un mensaje de consumo moderado y de bajo riesgo.» -/
def alcoholContentAllowed (minors performanceOrDriving socialSuccess healthOrRemedy immoderate strengthPraised moderationMessage : Bool) : Bool :=
  !minors && !performanceOrDriving && !socialSuccess && !healthOrRemedy && !immoderate && !strengthPraised && moderationMessage

/-! ## Form and quantity -/

/-- Hidden and subliminal advertising is forbidden; where viewers may be confused the word *publicidad* must stand on the screen. [L:2022:13 art. 122] «Se prohíbe la comunicación comercial audiovisual encubierta que, mediante la presentación verbal o visual, directa o indirecta, de bienes, servicios, nombres, marcas o actividades, tenga de manera intencionada un propósito publicitario y pueda inducir al público a error en cuanto a la naturaleza de dicha presentación.» [L:2022:13 art. 136] «incluirá una sobreimpresión permanente y legible con la indicación «publicidad»» [L:2022:13 art. 121] «deben estar claramente diferenciadas del contenido editorial mediante mecanismos ópticos y/o acústicos y/o espaciales» -/
def labelNeeded (mayConfuse : Bool) : Bool := mayConfuse

/-- Minutes of advertising in linear television: 144 from 6 to 18, 72 from 18 to 24. Self-promotion, sponsorship, product placement, teleshopping, public service and some others do not count. [L:2022:13 art. 137] «Máximo de ciento cuarenta y cuatro minutos entre las 6:00 y las 18:00 horas.» «Máximo de setenta y dos minutos entre las 18:00 y las 24:00 horas.» «Se excluyen expresamente del cómputo previsto en el apartado anterior» -/
def quantityAllowed (minutes6to18 minutes18to24 : Nat) : Bool := decide (minutes6to18 ≤ 144) && decide (minutes18to24 ≤ 72)

/-- FINDING: both limits are a fifth of the time, but they are sums over the whole block, not per hour, so prime time can be filled much more densely; and nothing at all is said of the hours from midnight to six. -/
theorem a_fifth_of_the_block : 144 * 5 = (18 - 6) * 60 ∧ 72 * 5 = (24 - 18) * 60 ∧ quantityAllowed 0 72 = true := by decide

/-- Most breaks of a film or news programme of so many scheduled minutes: one for each full half hour. For children's programmes only if longer than thirty minutes. None in religious services. [L:2022:13 art. 138] «una vez por cada periodo previsto de treinta minutos como mínimo» «si el programa dura más de treinta minutos» «Se prohíbe insertar comunicaciones comerciales audiovisuales durante la emisión de los servicios religiosos.» In sports only while play is stopped: [L:2022:13 art. 139] «cuando el acontecimiento se encuentre detenido y siempre y cuando permitan seguir el desarrollo del acontecimiento» `none`: no limit in number. -/
inductive Programme where
  | film | news | children | religious | seriesOrDocumentary
  deriving DecidableEq, Repr
def Programme.breaks (p : Programme) (minutes : Nat) : Option Nat :=
  match p with
  | .film | .news => some (minutes / 30)
  | .children => some (if minutes ≤ 30 then 0 else minutes / 30)
  | .religious => some 0
  | .seriesOrDocumentary => none

theorem breaks_examples : Programme.film.breaks 95 = some 3 ∧ Programme.children.breaks 30 = some 0 ∧ Programme.news.breaks 30 = some 1 := by decide

/-- Where sponsorship and product placement are forbidden, on television and on radio. [L:2022:13 art. 128] «Se podrá patrocinar toda la programación, salvo los noticiarios y los programas de contenido informativo de actualidad.» [L:2022:13 art. 129] «salvo en los noticiarios y los programas de contenido informativo de actualidad, los programas relacionados con la protección del consumidor, los programas religiosos y los programas infantiles» [L:2022:13 art. 85] «podrán patrocinar toda la programación, salvo los noticiarios» «salvo en los noticiarios, los programas relacionados con la protección del consumidor, los programas religiosos y los programas infantiles» [L:2022:13 art. 131] «Se prohíbe insertar televenta durante los programas infantiles.» -/
inductive Content where
  | news | currentAffairs | consumerProtection | religious | children | other
  deriving DecidableEq, Repr
def Content.maySponsor (p : Content) (radio : Bool) : Bool := decide (p ≠ .news) && (radio || decide (p ≠ .currentAffairs))
def Content.mayPlaceProducts (p : Content) (radio : Bool) : Bool := match p with
  | .other => true | .currentAffairs => radio | _ => false

/-- A children's programme can have a sponsor, but no product placement. -/
theorem children_sponsor_yes_placement_no (r : Bool) : Content.children.maySponsor r = true ∧ Content.children.mayPlaceProducts r = false := by cases r <;> decide

/-- Minors: no direct appeal to buy or to persuade their parents. [L:2022:13 art. 124] «Incitar directamente a los menores a la compra o arrendamiento de productos o servicios aprovechando su inexperiencia o credulidad.» «Animar directamente a los menores a que persuadan a sus padres o terceros para que compren bienes o servicios publicitados.» -/
def minorsRespected (directAppealExploiting persuadeParents exploitsTrust dangerWithoutReason : Bool) : Bool := !directAppealExploiting && !persuadeParents && !exploitsTrust && !dangerWithoutReason

/-! ## Influencers -/

/-- A user of video platforms, by the figures of the calendar year before. -/
structure Creator where
  /-- Gross income of the year from the activity on all platforms: advertising in money or kind, payments of platforms and audience, subsidies. -/
  grossIncome : NatCents
  /-- Highest number of followers at any time of the year on one platform, and on all together. -/
  followersOnOne : Nat
  followersOnAll : Nat
  videos : Nat
  editoriallyResponsible : Bool
  informsEntertainsOrEducates : Bool
  establishedInSpain : Bool
  /-- School, museum, public body, party, association with its own ends, a business promoting only its own goods, or a broadcaster entered in the first section of the register. -/
  exempt : Bool
  deriving DecidableEq, Repr

/-- User of special relevance (*usuario de especial relevancia*): all conditions together.
    [L:2022:13 art. 94] «cumplan de forma simultánea los siguientes requisitos» «El usuario de especial relevancia es el responsable editorial de los contenidos audiovisuales puestos a disposición del público en su servicio.» «Empresas y trabajadores por cuenta propia con el fin de promocionar los bienes y servicios producidos o distribuidos por ellas.» [RD:2024:444 art. 3] «los ingresos brutos devengados en el año natural anterior, iguales o superiores a 300.000 euros, derivados exclusivamente de la actividad de los usuarios en el conjunto de los servicios de intercambio de vídeos a través de plataforma que empleen» [RD:2024:444 art. 4] «un número de seguidores igual o superior a 1.000.000 en
    un único servicio de intercambio de vídeos a través de plataforma; o un número de seguidores igual o superior a 2.000.000, de forma agregada» «un número de vídeos igual o superior a 24 en el año natural anterior, con independencia de su duración» [RD:2024:444 art. 2] «este real decreto no resultará de aplicación a los sujetos recogidos en dicho precepto» «tampoco resultará de aplicación a los prestadores del servicio de comunicación audiovisual inscritos en la sección primera del Registro estatal» -/
def Creator.specialRelevance (c : Creator) : Bool :=
  !c.exempt && c.editoriallyResponsible && c.informsEntertainsOrEducates && c.establishedInSpain && decide (euros 300000 ≤ c.grossIncome) && (decide (1000000 ≤ c.followersOnOne) || decide (2000000 ≤ c.followersOnAll)) && decide (24 ≤ c.videos)

theorem creator_examples :
    Creator.specialRelevance ⟨euros 300000, 1000000, 1000000, 24, true, true, true, false⟩ = true ∧ Creator.specialRelevance ⟨euros 299999, 5000000, 9000000, 300, true, true, true, false⟩ = false ∧
    Creator.specialRelevance ⟨euros 500000, 900000, 1900000, 300, true, true, true, false⟩ = false ∧ Creator.specialRelevance ⟨euros 500000, 900000, 1900000, 23, true, true, true, false⟩ = false := by decide

/-- Duties of such a user: register, protection of minors, and the rules on audiovisual advertising above for what he sells. [L:2022:13 art. 94] «deberán inscribirse en el Registro estatal de Prestadores de Servicios de Comunicación Audiovisual» «cuando comercialicen, vendan u organicen las comunicaciones comerciales que acompañen o se inserten en sus contenidos audiovisuales» Others are not free: hidden advertising is unfair to consumers whoever does it, see `UnfairCompetition.BlackListed.hiddenAdvertising`. -/
def mustRegister (c : Creator) : Bool := c.specialRelevance

/-! ## Fines -/

inductive Gravity where
  | light | serious | verySerious
  deriving DecidableEq, Repr

/-- Highest fine for television and video platforms by the income of the service in the Spanish audiovisual market in the year before. [L:2022:13 art. 160] «De hasta 60.000 euros para aquellos servicios cuyos ingresos devengados conforme a lo dispuesto en el apartado 4, sean inferiores a dos millones de euros» «De hasta 300.000 euros» «De hasta 600.000 euros» «De hasta el tres por ciento de los ingresos devengados en el ejercicio inmediatamente anterior al de la imposición de la multa conforme a su cuenta de explotación, con un máximo de 1.500.000 euros» «De hasta 30.000 euros» «De hasta 150.000 euros» «De hasta el uno coma cinco por ciento» «con un máximo de 750.000 euros» «De hasta 10.000 euros» «De hasta 25.000 euros» «De hasta 50.000
    euros» «De hasta el cero coma cinco por ciento» «con un máximo de 150.000 euros» -/
def fineCeiling (g : Gravity) (income : NatCents) : NatCents :=
  let band := if income < euros 2000000 then 0 else if income < euros 10000000 then 1 else if income < euros 50000000 then 2 else 3
  match g, band with
  | .verySerious, 0 => euros 60000 | .verySerious, 1 => euros 300000 | .verySerious, 2 => euros 600000
  | .verySerious, _ => min (income * 3 / 100) (euros 1500000)
  | .serious, 0 => euros 30000 | .serious, 1 => euros 150000 | .serious, 2 => euros 300000
  | .serious, _ => min (income * 15 / 1000) (euros 750000)
  | .light, 0 => euros 10000 | .light, 1 => euros 25000 | .light, 2 => euros 50000
  | .light, _ => min (income * 5 / 1000) (euros 150000)

/-- FINDING: the percentages of the last band never matter: at 50 million, where it begins, 3 % is already the cap of 1.5 million, 1.5 % the cap of 750,000, and 0.5 % is 250,000 euros, above its cap of 150,000. The fines in this band are in fact fixed ceilings. -/
theorem percentage_never_matters (income : Nat) (h : 5000000000 ≤ income) :
    fineCeiling .verySerious income = euros 1500000 ∧ fineCeiling .serious income = euros 750000 ∧ fineCeiling .light income = euros 150000 := by
  have a : ¬ income < euros 2000000 := by simp [euros]; omega
  have b : ¬ income < euros 10000000 := by simp [euros]; omega
  have c : ¬ income < euros 50000000 := by simp [euros]; omega
  have x : (min (income * 3 / 100) 150000000 : Nat) = 150000000 := by omega
  have y : (min (income * 15 / 1000) 75000000 : Nat) = 75000000 := by omega
  have z : (min (income * 5 / 1000) 15000000 : Nat) = 15000000 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> simp only [fineCeiling, a, b, c, ite_false]
  · exact x
  · exact y
  · exact z

/-- Radio and audio on demand: 200,000, 100,000 and 50,000 euros; the second amount holds for other persons with duties under the act too. [L:2022:13 art. 160] «En el caso de los servicios de comunicación audiovisual radiofónico y sonoro a petición, con multa de hasta 200.000 euros.» «y de otros agentes que tengan obligaciones de acuerdo con lo previsto en esta ley, con multa de hasta 100.000 euros» -/
def radioCeiling : Gravity → NatCents
  | .verySerious => euros 200000 | .serious => euros 100000 | .light => euros 50000

inductive Offender where
  | televisionOrPlatform | radioOrAudio
  /-- Another person with duties under the act. Influencers are taken as such: the act treats them as audiovisual providers only for certain duties, not for the amounts of the fines. -/
  | otherAgent
  deriving DecidableEq, Repr

/-- `none`: the text names no amount. -/
def Offender.ceiling (o : Offender) (g : Gravity) (income : NatCents) : Option NatCents :=
  match o, g with
  | .televisionOrPlatform, g => some (fineCeiling g income)
  | .radioOrAudio, g => some (radioCeiling g)
  | .otherAgent, .serious => some (euros 100000)
  | .otherAgent, _ => none

/-- Which breaches are how grave: attacks on dignity and degrading images of women are very serious, hidden advertising, hours, minors, quantity, labels, sponsorship, placement and breaks serious. [L:2022:13 art. 157] «El incumplimiento de las prohibiciones absolutas de las comunicaciones comerciales audiovisuales previstas en los apartados 1 y 2 del artículo 122» [L:2022:13 art. 158] «previstas en los apartados 3 y 4 del artículo 122» «El incumplimiento en un período ininterrumpido de un mes de las obligaciones establecidas en el artículo 94 por parte de los usuarios de especial relevancia.» «La emisión de patrocinios sin cumplir lo previsto en el artículo 128.» [L:2022:13 art. 159] «que no constituyan infracción grave» -/
inductive Breach where
  | dignityOrWomen | hiddenOrSubliminal | harmfulSubjectOrHours | minors | quantity | label | sponsorshipOrPlacement | breaks | influencerForAMonth | influencerShorter
  deriving DecidableEq, Repr
def Breach.gravity : Breach → Gravity
  | .dignityOrWomen => .verySerious
  | .influencerShorter => .light
  | _ => .serious

/-- FINDING: an infringement without a fine. The breach of art. 94 by an influencer that lasts less than a month is classed as light, but for light infringements the act names amounts only for television, platforms and radio, while it adds the other persons with duties for the serious ones alone. -/
theorem light_breach_of_influencer_has_no_fine (i : NatCents) : Offender.ceiling .otherAgent (Breach.gravity .influencerShorter) i = none ∧ Offender.ceiling .otherAgent (Breach.gravity .influencerForAMonth) i = some (euros 100000) := ⟨rfl, rfl⟩

/-- Last day for the infringement, from the act or, if continued, its end. [L:2022:13 art. 161] «prescribirán, las muy graves, a los tres años; las graves, a los dos años, y las leves, al año» «aquella en que deje de realizarse la actividad infractora» -/
def Gravity.limitationYears : Gravity → Nat | .verySerious => 3 | .serious => 2 | .light => 1
def fineUntil (b : Breach) (ceased : Date) : Date := civilExpiry ceased (.years b.gravity.limitationYears)

theorem hidden_advertising_limitation : fineUntil .hiddenOrSubliminal ⟨2026, 6, 1⟩ = ⟨2028, 6, 1⟩ := by decide

end SpanishLaw.Business.Advertising
