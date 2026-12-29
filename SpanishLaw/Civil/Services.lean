import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Hire of services and the professions

Contract for services outside employment, membership of a professional college, fees, advertising of lawyers, companies of professionals.

COVERS CC 1583, 1586, 1964, 1967, 1969
COVERS L:1974:2 2, 3, 5, 13, 14, da-4
COVERS L:2009:25 dt-4
COVERS L:2009:17 22, 23, 24
COVERS L:2007:2 1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, da-2, da-8
COVERS RD:2021:135 19, 20, 26, 27, 48, 50, 52
COVERS L:2015:4 8
LEFT OUT CC 1584, 1585, 1587: domestic staff and wage earners, for whom labour law is special
LEFT OUT CC 1964: action on a mortgage
LEFT OUT CC 1967: price of goods sold by merchants, food and lodging, suppliers of servants
LEFT OUT L:1974:2 5: the other tasks of a college
LEFT OUT L:2009:25 dt-4: the bill that the Government had to present
LEFT OUT L:2007:2 6: use of the name of a former member
LEFT OUT L:2007:2 8: contents of the entries and their publicity
LEFT OUT L:2007:2 da-8: independence of lawyer and *procurador* in one company
LEFT OUT RD:2021:135 48: reports on the prospects of a case, and data of the firm
-/

namespace SpanishLaw.Civil.Services

open SpanishLaw.Core

/-! ## The contract -/

inductive Duration where
  | noFixedTime | fixedTime | forOneWork | forLife
  deriving DecidableEq, Repr

/-- [CC art. 1583] «Puede contratarse esta clase de servicios sin tiempo fijo, por cierto tiempo, o para una obra determinada. El arrendamiento hecho por toda la vida es nulo.» -/
def Duration.valid : Duration → Bool
  | .forLife => false
  | _ => true

/-- Whether the parties can leave before the end. `none` for whoever labour law governs, for contracts without fixed time and for services that are not wage work: on these this section
    of the Code is silent. So its rule is left with hardly a case.
    [CC art. 1586] «Los criados de labranza, menestrales, artesanos y demás trabajadores asalariados por cierto término para cierta obra, no pueden despedirse ni ser despedidos antes del cumplimiento del contrato, sin
    justa causa.» The article is on wage earners; for other services its words do not reach. -/
def mayLeaveEarly (codeWageEarner underLabourLaw fixed justCause : Bool) : Option Bool :=
  if codeWageEarner && fixed && !underLabourLaw then some justCause else none

/-- FINDING: the Code has hardly a rule on the independent services of today: its section on services speaks of servants and wage earners, who now have labour law, and says nothing of the end of a contract with a
    consultant or a designer. Works have a rule on withdrawal (art. 1594), services have none. -/
theorem code_is_silent_on_independents (l f j : Bool) : mayLeaveEarly false l f j = none := rfl

/-- Who asks for his fee. -/
inductive Creditor where
  /-- Judges, lawyers, registrars, notaries, experts, agents and court officers. -/
  | lawyerNotaryExpertAgent
  | pharmacist
  /-- Teachers for their teaching, or for the exercise of their profession, art or trade. -/
  | teacher
  /-- Craftsmen (*menestrales*), servants and day labourers for their services. -/
  | craftsman
  /-- Whoever art. 1967 does not name; not for merchants and innkeepers, whom its number 4 names. -/
  | other
  deriving DecidableEq, Repr

/-- Years after which the claim for the fee is prescribed.
    [CC art. 1967] «Por el transcurso de tres años prescriben las acciones para el cumplimiento de las obligaciones siguientes: 1.ª La de pagar a los Jueces, Abogados, Registradores, Notarios, Escribanos, peritos, agentes y
    curiales sus honorarios y derechos, y los gastos y desembolsos que hubiesen realizado en el desempeño de sus cargos u oficios en los asuntos a que las obligaciones se refieran. 2.ª La de satisfacer a los Farmacéuticos
    las medicinas que suministraron; a los Profesores y Maestros sus honorarios y estipendios por la enseñanza que dieron, o por el ejercicio de su profesión, arte u oficio. 3.ª La de pagar a los menestrales, criados y jornaleros el importe de sus
    servicios, y el de los suministros o desembolsos que hubiesen hecho concernientes a los mismos.»
    [CC art. 1964] «Las acciones personales que no tengan plazo especial prescriben a los cinco años desde que pueda exigirse el cumplimiento de la obligación.» -/
def Creditor.years : Creditor → Nat
  | .other => 5
  | _ => 3

/-- Last day for the claim, not interrupted. For the three-year group from the end of the services: [CC art. 1967] «El tiempo para la prescripción de las acciones a que se refieren los tres párrafos
    anteriores se contará desde que dejaron de prestarse los respectivos servicios.», for the others from the day on which payment could be asked.
    For lawyers, notaries and the others of the first number the text does not settle which day counts (`three_paragraphs_of_four`): `none` if the two days differ;
    `Limitation.lastDaysByReading` gives the days that are safe under both readings. -/
def feeClaimEnds (c : Creditor) (servicesEnded payable : Date) : Option Date :=
  match c with
  | .other => some (civilExpiry payable (.years c.years))
  | .lawyerNotaryExpertAgent => if servicesEnded = payable then some (civilExpiry payable (.years c.years)) else none
  | _ => some (civilExpiry servicesEnded (.years c.years))

/-- Paragraphs of art. 1967 that name creditors, and those to which its last sentence sends for the start. -/
def paragraphsWithCreditors : Nat := 4
def paragraphsWithStart : Nat := 3

/-- FINDING: art. 1967 has four numbered cases, and its last sentence fixes the start of the three years only for "the three paragraphs before". By the letter the first number (lawyers, notaries,
    experts) is left out, and its time would run by the general rule: [CC art. 1969] «se contará desde el día en que pudieron ejercitarse». Against the letter: the words on
    services do not fit the merchants of the fourth number. The day is open where the work ended before the fee could be asked for. -/
theorem three_paragraphs_of_four :
    paragraphsWithStart < paragraphsWithCreditors ∧ feeClaimEnds .lawyerNotaryExpertAgent ⟨2023, 3, 1⟩ ⟨2023, 6, 1⟩ = none := by decide

/-- An architect is not in the list, unless he acted as an expert (*perito*): his bill lives two years longer than the lawyer's. -/
theorem lawyer_and_architect :
    feeClaimEnds .lawyerNotaryExpertAgent ⟨2023, 5, 10⟩ ⟨2023, 5, 10⟩ = some ⟨2026, 5, 10⟩ ∧ feeClaimEnds .other ⟨2023, 5, 10⟩ ⟨2023, 5, 10⟩ = some ⟨2028, 5, 10⟩ := by decide

/-! ## Information before the contract -/

/-- What a provider said before the contract. The act does not govern financial, health, transport services and others that its art. 2 lists. -/
structure Offer where
  identityAndContact : Bool
  generalTerms : Bool
  mainFeatures : Bool
  /-- He fixes the price of this kind of service beforehand. -/
  fixedPrice : Bool
  priceWithTaxesStated : Bool
  /-- The client asked for the price. -/
  priceAsked : Bool
  /-- He gave the price, the way to compute it, or a detailed estimate. -/
  priceMethodOrEstimate : Bool
  deriving DecidableEq, Repr

/-- [L:2009:17 art. 22] «Sin perjuicio de las obligaciones de información establecidas en la legislación de protección de los consumidores y usuarios que resulte de aplicación, los prestadores de servicios, con la debida antelación, pondrán a disposición de los destinatarios toda la información exigida en el presente artículo de forma clara e inequívoca, antes de la celebración
    del contrato, o en su caso, antes de la prestación del servicio» «g) El precio completo del servicio, incluidos los impuestos, cuando el prestador fije previamente un precio para un determinado tipo de servicio.» «A petición del
    destinatario, los prestadores pondrán a disposición de aquél la siguiente información complementaria: a) Cuando el precio no lo fije previamente el prestador, el precio del servicio o, si no se puede indicar aquél, el
    método para calcularlo; o un presupuesto suficientemente detallado.» Only the main items are in the model. -/
def Offer.informs (o : Offer) : Bool :=
  o.identityAndContact && o.generalTerms && o.mainFeatures && (if o.fixedPrice then o.priceWithTaxesStated else !o.priceAsked || o.priceMethodOrEstimate)

/-- Who has no fixed price need speak of it only if asked: the general act on services does not make an estimate compulsory. -/
theorem no_estimate_unasked : (⟨true, true, true, false, false, false, false⟩ : Offer).informs = true ∧ (⟨true, true, true, false, false, true, false⟩ : Offer).informs = false := by decide

/-- Last day to answer a complaint is the day before a month has passed; consumer law has its own rules beside this: [L:2009:17 art. 23] «Sin perjuicio de lo dispuesto en el artículo 21 del Real Decreto Legislativo 1/2007, de 16 de noviembre»
    [L:2009:17 art. 23] «deberán dar respuesta a las reclamaciones a las que se refiere el apartado anterior en el plazo más breve posible y en cualquier caso antes de un
    mes desde que las mismas se hayan recibido por el prestador»
    The same for lawyers: [RD:2021:135 art. 52] «en todo caso, antes de un mes contado desde que se hayan recibido» -/
def answeredInTime (received answered : Date) : Bool := decide (answered < civilExpiry received (.months 1))

theorem before_a_month_is_not_within : answeredInTime ⟨2026, 3, 10⟩ ⟨2026, 4, 9⟩ = true ∧ answeredInTime ⟨2026, 3, 10⟩ ⟨2026, 4, 10⟩ = false := by decide

/-! ## Colleges and fees -/

/-- Whether someone must be a member of a college to practise. [L:1974:2 art. 3] «Será requisito indispensable para el ejercicio de las profesiones hallarse incorporado al Colegio Profesional correspondiente cuando así lo establezca una ley
    estatal.»
    [L:2009:25 art. dt-4] «Hasta la entrada en vigor de la mencionada Ley se mantendrán las obligaciones de colegiación vigentes.» The law on the professions announced there is not among the texts of this project, so duties older than
    27 December 2009 go on, whatever their rank. -/
def membershipNeeded (stateLaw dutyOlderThan2009 : Bool) : Bool := stateLaw || dutyOlderThan2009

/-- Membership of one college opens all of Spain. [L:1974:2 art. 3] «Cuando una profesión se organice por colegios territoriales, bastará la incorporación a uno solo de ellos, que será el del domicilio profesional único o principal, para
    ejercer en todo el territorio español.» -/
def mayPractise (needed memberOfHomeCollege : Bool) : Bool := !needed || memberOfHomeCollege

/-- What a college does about fees. -/
inductive FeeAct where
  /-- Scale or recommendation for the members. -/
  | guidance
  /-- Criteria for the assessment of costs, or for the fast claim of lawyers' fees (*jura de cuentas*). -/
  | criteriaForCosts
  /-- Compulsory stamp (*visado*) that also checks the fee. -/
  | stampOnFee
  /-- Collection of the fee, freely asked for by the member. -/
  | collection
  deriving DecidableEq, Repr

/-- [L:1974:2 art. 14] «Los Colegios Profesionales y sus organizaciones colegiales no podrán establecer baremos orientativos ni cualquier otra orientación, recomendación, directriz, norma o regla sobre honorarios profesionales, salvo lo
    establecido en la Disposición adicional cuarta.»
    [L:1974:2 art. da-4] «Los Colegios podrán elaborar criterios orientativos a los exclusivos efectos de la tasación de costas y de la jura de cuentas de los abogados.»
    [L:1974:2 art. 5] «Encargarse del cobro de las percepciones, remuneraciones u honorarios profesionales cuando el colegiado lo solicite libre y expresamente»
    [L:1974:2 art. 13] «En ningún caso comprenderá los honorarios ni las demás condiciones contractuales, cuya determinación queda sujeta al libre acuerdo entre las partes» -/
def FeeAct.lawful : FeeAct → Bool
  | .guidance => false
  | .criteriaForCosts => true
  | .stampOnFee => false
  | .collection => true

/-- The fee of a lawyer is what was agreed. [RD:2021:135 art. 26] «La cuantía de los honorarios será libremente convenida entre el cliente y el profesional de la Abogacía con respeto a las normas deontológicas y sobre defensa de la competencia y
    competencia desleal.» Without agreement the text gives no number: `none`. -/
def lawyerFee (agreed : Option NatCents) : Option NatCents := agreed

/-- What a lawyer must do before he begins, with whatever client. [RD:2021:135 art. 48] «Asimismo, le informará sobre los honorarios y costes de su actuación, mediante la presentación de la hoja de encargo o medio equivalente. También le hará saber
    las consecuencias que puede tener una condena en costas y su cuantía aproximada.»
    [RD:2021:135 art. 48] «El profesional de la Abogacía tiene la obligación de informar a su cliente sobre la viabilidad del asunto que se le confía»
    [RD:2021:135 art. 27] «Antes de iniciar su actuación profesional, el profesional de la Abogacía proporcionará a su cliente la información a que se refiere el artículo 48 del presente Estatuto General, preferentemente mediante la utilización de
    hojas de encargo.» -/
structure Engagement where
  feesAndCosts : Bool
  riskOfCosts : Bool
  viability : Bool
  /-- By an engagement letter (*hoja de encargo*). -/
  engagementLetter : Bool
  /-- By an equivalent means. -/
  equivalentMeans : Bool
  deriving DecidableEq, Repr

def Engagement.compliant (e : Engagement) : Bool := e.feesAndCosts && e.riskOfCosts && e.viability && (e.engagementLetter || e.equivalentMeans)

/-- The engagement letter is the preferred way, not the only one. -/
theorem letter_is_not_compulsory : (⟨true, true, true, false, true⟩ : Engagement).compliant = true := by decide

/-- Whether a lawyer may give up the defence in court. [RD:2021:135 art. 50] «El profesional de la Abogacía podrá renunciar a la defensa procesal que le haya sido confiada en cualquier fase del procedimiento, siempre que no se cause indefensión al
    cliente, estando obligado a despachar los trámites procesales urgentes.» The files of the client cannot be kept for an unpaid fee: [RD:2021:135 art. 48] «En ningún caso el profesional de la Abogacía podrá retener documentación del
    cliente, sin perjuicio de que pueda conservar copia.» -/
def mayGiveUpDefence (leavesDefenceless urgentStepsDone writtenNotice : Bool) : Bool := !leavesDefenceless && urgentStepsDone && writtenNotice

/-! ## Advertising -/

/-- A total ban on advertising by a regulated profession is itself forbidden; a limit needs an overriding reason, equality and proportion.
    [L:2009:17 art. 24] «No podrán establecerse prohibiciones totales a las comunicaciones comerciales en las profesiones reguladas. Las limitaciones que se puedan imponer no podrán ser discriminatorias, habrán de estar siempre justificadas por una razón
    imperiosa de interés general y serán proporcionadas.»
    Practice in the form of a company cannot be limited by the colleges at all: [L:1974:2 art. 2] «En ningún caso los colegios profesionales ni sus organizaciones colegiales podrán, por sí mismos o través de sus estatutos o el resto de la normativa colegial,
    establecer restricciones al ejercicio profesional en forma societaria.» -/
def limitOnAdvertisingLawful (total discriminatory : Bool) (overridingReason proportionate : Finding) : Option Bool :=
  if total || discriminatory then some false
  else match overridingReason, proportionate with
    | .denied, _ => some false
    | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- An advertisement of a lawyer. -/
structure Advert where
  revealsSecrets : Bool
  incitesToSue : Bool
  promisesResultNotInHisHands : Bool
  namesClientsWithoutLeave : Bool
  usesOfficialEmblems : Bool
  mentionsIncompatibleActivity : Bool
  claimsSpecialization : Bool
  /-- By a specific degree, an approved course or practice that supports it. -/
  specializationBacked : Bool
  deriving DecidableEq, Repr

/-- [RD:2021:135 art. 20] «La publicidad no podrá suponer: a) La revelación directa o indirecta de hechos, datos o situaciones amparados por el secreto profesional. b) La incitación genérica o concreta al pleito o conflicto.» «d) La promesa de obtener
    resultados que no dependan exclusivamente de la actividad del profesional de la Abogacía. e) La referencia a clientes del propio profesional de la Abogacía sin su autorización, salvo lo previsto en el artículo 54. f) La utilización de emblemas o
    símbolos institucionales o colegiales y de aquéllos otros que por su similitud pudieran generar confusión. g) La mención de actividades realizadas por el profesional de la Abogacía que sean incompatibles con el ejercicio de la Abogacía.»
    Otherwise it is free: [RD:2021:135 art. 19] «El profesional de la Abogacía podrá realizar libremente publicidad de sus servicios» -/
def Advert.lawful (a : Advert) : Bool :=
  !a.revealsSecrets && !a.incitesToSue && !a.promisesResultNotInHisHands && !a.namesClientsWithoutLeave && !a.usesOfficialEmblems && !a.mentionsIncompatibleActivity &&
    (!a.claimsSpecialization || a.specializationBacked)

/-- Whether a lawyer may offer himself to a victim on day `on`. [RD:2021:135 art. 20] «c) La oferta de servicios profesionales, por sí o mediante terceros, a víctimas directas o indirectas de accidentes o desgracias, así como de catástrofes, calamidades públicas u
    otros sucesos que hubieran producido un número elevado de víctimas, sean o no delito, en momentos o circunstancias que condicionen la elección libre de profesional de la Abogacía, y en todo caso hasta transcurridos 45 días desde el hecho» «Esta
    prohibición quedará sin efecto en el caso de que la prestación de estos servicios profesionales haya sido solicitada expresamente por la víctima.» -/
def mayOfferToVictim (event on : Date) (freeChoiceImpaired victimAsked : Bool) : Bool :=
  victimAsked || (decide (event.addDays 45 < on) && !freeChoiceImpaired)

/-- The ban of the statute of victims: only events with many victims that can be a crime. [L:2015:4 art. 8] «Los Abogados y Procuradores no podrán dirigirse a las víctimas directas o indirectas de catástrofes, calamidades públicas u otros sucesos que hubieran
    producido un número elevado de víctimas que cumplan los requisitos que se determinen reglamentariamente y que puedan constituir delito, para ofrecerles sus servicios profesionales hasta transcurridos 45 días desde el hecho.» «El incumplimiento de esta prohibición dará lugar a responsabilidad disciplinaria por infracción muy grave, sin perjuicio de las demás
    responsabilidades que procedan.» -/
def victimStatuteForbids (event on : Date) (manyVictims mayBeCrime victimAsked : Bool) : Bool :=
  manyVictims && mayBeCrime && !victimAsked && decide (on ≤ event.addDays 45)

/-- FINDING: the decree says that its ban holds "in the same terms" as art. 8.2 of the statute of victims, but the ban there is in art. 8.1 (8.2 is on discipline), and the terms are not the same: a road accident with one victim is under the ban of the decree
    and not under that of the act. -/
theorem decree_bans_more :
    mayOfferToVictim ⟨2026, 3, 1⟩ ⟨2026, 3, 20⟩ false false = false ∧ victimStatuteForbids ⟨2026, 3, 1⟩ ⟨2026, 3, 20⟩ false true false = false := by decide

/-! ## Companies of professionals -/

/-- Whether a company must take the form of a *sociedad profesional*. [L:2007:2 art. 1] «Las sociedades que tengan por objeto social el ejercicio en común de una actividad profesional deberán constituirse como sociedades profesionales en los términos de la presente
    Ley. A los efectos de esta Ley, es actividad profesional aquélla para cuyo desempeño se requiere titulación universitaria oficial, o titulación profesional para cuyo ejercicio sea necesario acreditar una titulación universitaria oficial, e inscripción en
    el correspondiente Colegio Profesional.» -/
def mustBeProfessionalCompany (degreeNeeded collegeNeeded doneUnderCompanyName rightsAndDutiesOfCompany : Bool) : Bool :=
  degreeNeeded && collegeNeeded && doneUnderCompanyName && rightsAndDutiesOfCompany

/-- Composition of a professional company with capital. Shares and votes in basis points. -/
structure Company where
  professionalCapitalBps : Nat
  professionalVotesBps : Nat
  boardMembers : Nat
  professionalBoardMembers : Nat
  /-- The sole administrator or every managing director is a professional member; `true` if there are none. -/
  soleOrDelegatesProfessional : Bool
  deriving DecidableEq, Repr

/-- [L:2007:2 art. 4] «Como mínimo, la mayoría del capital y de los derechos de voto, o la mayoría del patrimonio social y del número de socios en las sociedades no capitalistas, habrán de pertenecer a socios profesionales. 3. Igualmente habrán de ser socios
    profesionales como mínimo la mitad más uno de los miembros de los órganos de administración, en su caso, de las sociedades profesionales. Si el órgano de administración fuere unipersonal, o si existieran consejeros delegados, dichas funciones habrán de ser
    desempeñadas necesariamente por un socio profesional.» "Half plus one" is taken as written: twice the number less one is at least the board. -/
def Company.compositionOk (c : Company) : Bool :=
  decide (5000 < c.professionalCapitalBps) && decide (5000 < c.professionalVotesBps) && c.soleOrDelegatesProfessional &&
    (decide (c.boardMembers ≤ 1) || decide (c.boardMembers + 2 ≤ 2 * c.professionalBoardMembers))

/-- FINDING: for a board with an odd number "half plus one" is more than a majority: of five members three are a majority, but half plus one is three and a half, so four are needed if the words are taken as arithmetic. For even boards the two agree. -/
theorem half_plus_one_is_more_than_majority :
    (⟨6000, 6000, 5, 3, true⟩ : Company).compositionOk = false ∧ (⟨6000, 6000, 5, 4, true⟩ : Company).compositionOk = true ∧
    (⟨6000, 6000, 4, 3, true⟩ : Company).compositionOk = true := by decide

/-- Exactly half of the capital is not enough. -/
theorem half_is_not_majority (c : Company) (h : c.professionalCapitalBps ≤ 5000) : c.compositionOk = false := by
  have : ¬ 5000 < c.professionalCapitalBps := by omega
  simp [Company.compositionOk, this]

/-- Last day to put the composition right before the company must be dissolved. [L:2007:2 art. 4] «constituyendo causa de disolución obligatoria su incumplimiento sobrevenido, a no ser que la situación se regularice en el plazo máximo de seis meses contados desde el
    momento en que se produjo el incumplimiento» -/
def cureDeadline (breach : Date) : Date := civilExpiry breach (.months 6)

/-- Several professions in one company. [L:2007:2 art. 3] «Las sociedades profesionales podrán ejercer varias actividades profesionales, siempre que su desempeño no se haya declarado incompatible por norma de rango legal.»
    [L:2007:2 art. da-8] «Como excepción a lo previsto en el artículo 3 de esta Ley, las sociedades profesionales podrán ejercer simultáneamente las actividades profesionales de la abogacía y de la procura de los tribunales.» -/
def mayCombine (incompatibleByAct lawyersAndProcuradores : Bool) : Bool := !incompatibleByAct || lawyersAndProcuradores

/-- A company exists as a person from the entry in the *Registro Mercantil*; it is entered in the college too.
    [L:2007:2 art. 8] «Con la inscripción adquirirá la sociedad profesional su personalidad jurídica.» -/
def isLegalPerson (deed registeredInMercantile : Bool) : Bool := deed && registeredInMercantile

/-- A debt of the company. -/
inductive Debt where
  /-- From a professional act: the lost lawsuit, the wrong calculation. -/
  | professionalAct
  /-- Rent, suppliers, wages. -/
  | ordinary
  deriving DecidableEq, Repr

inductive Debtor where
  | company
  /-- The professional who acted, member or employee. -/
  | actingProfessional
  /-- Another professional of the firm who took no part. -/
  | otherProfessional
  deriving DecidableEq, Repr

/-- Who answers without limit when the company has a form with limited liability.
    [L:2007:2 art. 11] «De las deudas sociales responderá la sociedad con todo su patrimonio. La responsabilidad de los socios se determinará de conformidad con las reglas de la forma social adoptada. 2. No obstante, de las deudas sociales que se deriven de los actos
    profesionales propiamente dichos responderán solidariamente la sociedad y los profesionales, socios o no, que hayan actuado, siéndoles de aplicación las reglas generales sobre la responsabilidad contractual o extracontractual que correspondan.» -/
def liableInLimitedCompany : Debt → Debtor → Bool
  | _, .company => true
  | .professionalAct, .actingProfessional => true
  | _, _ => false

/-- Who answers when two or more practise together without a company. [L:2007:2 art. da-2] «Si el ejercicio colectivo a que se refiere esta disposición no adoptara forma societaria, todos los profesionales que lo desarrollen responderán solidariamente de las deudas y
    responsabilidades que encuentren su origen en el ejercicio de la actividad profesional.» A common name is enough to presume it: [L:2007:2 art. da-2] «Se presumirá que concurre esta circunstancia cuando el ejercicio de la actividad se desarrolle públicamente bajo una
    denominación común o colectiva, o se emitan documentos, facturas, minutas o recibos bajo dicha denominación.» Whether rent and wages of the common office come from that exercise is left open: `none`. -/
def liableInLooseGroup (commonPractice : Bool) (d : Debt) (who : Debtor) : Option Bool :=
  match d, who with
  | .ordinary, _ => none
  | .professionalAct, .company => some false
  | .professionalAct, .actingProfessional => some true
  | .professionalAct, .otherProfessional => some commonPractice

/-- FINDING: the colleague down the corridor is safer in a company: in a limited company he does not answer for another's malpractice, in a group with a common letterhead and no company he does. -/
theorem letterhead_makes_debtors :
    liableInLimitedCompany .professionalAct .otherProfessional = false ∧ liableInLooseGroup true .professionalAct .otherProfessional = some true := ⟨rfl, rfl⟩

/-- Leaving: a professional member may leave a company for an indefinite time at any moment, one for a fixed time only for a ground of company law or of the contract or just cause.
    [L:2007:2 art. 13] «Los socios profesionales podrán separarse de la sociedad constituida por tiempo indefinido en cualquier momento.» «sólo podrán separarse, además de en los supuestos previstos en la legislación mercantil para la forma societaria de que se trate, en
    los supuestos previstos en el contrato social o cuando concurra justa causa» -/
def mayLeaveCompany (indefinite groundOfLawOrContract justCause : Bool) : Bool := indefinite || groundOfLawOrContract || justCause

/-- Transfer of the position of a professional member: all of them must consent, or the majority if the contract says so.
    [L:2007:2 art. 12] «La condición de socio profesional es intransmisible, salvo que medie el consentimiento de todos los socios profesionales. No obstante, podrá establecerse en el contrato social que la transmisión pueda ser autorizada por la mayoría de dichos
    socios.» -/
def transferAllowed (contractAllowsMajority : Bool) (consenting professionals : Nat) : Bool :=
  decide (professionals ≤ consenting) || (contractAllowsMajority && decide (professionals < 2 * consenting))

/-- Whether exclusion is compulsory, that is, on being disqualified; and leaving does not free anybody of past acts.
    [L:2007:2 art. 14] «Todo socio profesional deberá ser excluido cuando haya sido inhabilitado para el ejercicio de la actividad profesional, sin perjuicio de su posible continuación en la sociedad con el carácter de socio no profesional si así lo prevé el contrato
    social.» «La pérdida de la condición de socio o la separación, cualquiera que sea su causa, no liberará al socio profesional de la responsabilidad que pudiera serle exigible de conformidad con el artículo 11.2 de esta Ley.»
    [L:2007:2 art. 9] «Las causas de incompatibilidad o de inhabilitación para el ejercicio de la profesión que afecten a cualquiera de los socios se harán extensivas a la sociedad y a los restantes socios profesionales, salvo exclusión del socio inhabilitado o
    incompatible en los términos que se establece en la presente Ley.» «Sin perjuicio de la responsabilidad personal del profesional actuante, la sociedad profesional también podrá ser sancionada» -/
def firmMayGoOn (aMemberDisqualified excluded : Bool) : Bool := !aMemberDisqualified || excluded

/-- The work is done through members of the college, and the name carries the word or a p. [L:2007:2 art. 5] «únicamente podrá ejercer las actividades profesionales constitutivas de su objeto social a través de personas colegiadas en el Colegio Profesional correspondiente para el
    ejercicio de las mismas» «Los derechos y obligaciones de la actividad profesional desarrollada se imputarán a la sociedad, sin perjuicio de la responsabilidad personal de los profesionales contemplada en el artículo 11 de esta Ley.»
    [L:2007:2 art. 6] «En la denominación social deberá figurar, junto a la indicación de la forma social de que se trate, la expresión “profesional”.»
    [L:2007:2 art. 11] «Las sociedades profesionales deberán estipular un seguro que cubra la responsabilidad en la que éstas puedan incurrir en el ejercicio de la actividad o
    actividades que constituyen el objeto social.» -/
def actsLawfully (actingIsCollegiate nameSaysProfessional insured : Bool) : Bool := actingIsCollegiate && nameSaysProfessional && insured

end SpanishLaw.Civil.Services
