import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Sport: athletes and their contracts, minors, licences, clubs and their shares, sale of grounds, organisers, sanctions

Ley 39/2022, in force since 1 January 2023, as far as contracts and clauses turn on it. The labour contract of professionals is in `Labour/SportsWork`, doping in `AntiDoping`.

COVERS L:2022:39 4, 7, 20-23, 27, 49, 64, 66-71, 73, 74, 77, 79, 86, 87, 97, 104-110, 112, 119, da-3, da-4, dt-3
LEFT OUT L:2022:39 4: public policies, yearly reports and plans of the federations
LEFT OUT L:2022:39 7: data of minors under the law of data protection
LEFT OUT L:2022:39 49: agreements between federations, statistics
LEFT OUT L:2022:39 64: accounts by sections and audits
LEFT OUT L:2022:39 67: groups and concerted holders, whose shares are added up in the input
LEFT OUT L:2022:39 68: holdings that may distort the competition, which is a matter of proof; suspension of rights by the Council, registers of shares
LEFT OUT L:2022:39 71: election of the independent director
LEFT OUT L:2022:39 86: use of the other official language, protection of the environment
LEFT OUT L:2022:39 97: review by the administration of sanctions that end a licence for good
LEFT OUT L:2022:39 104, 105, 106: most of the lists of infringements, chiefly of officers of federations
LEFT OUT L:2022:39 107: overlap with the securities market
LEFT OUT L:2015:39 30: terms in hours, months and years
LEFT OUT L:2022:39 119: standing of the Council, annulment of awards
-/

namespace SpanishLaw.Public.Sport

open SpanishLaw.Core

/-! ## Athletes -/

inductive Status where
  /-- Works for a club for pay: special employment relation. -/
  | employedProfessional
  /-- Works for own account, paid by others than the club, and is or should be registered with social security. -/
  | selfEmployedProfessional
  | nonProfessional
  /-- None of the three fits, such as pay without a regular relation. -/
  | outsideTheKinds
  deriving DecidableEq, Repr

structure Athlete where
  regular : Bool
  underDirectionOfClub : Bool
  paidByClubBeyondExpenses : Bool
  /-- Paid for the activity by others than the club; expenses made good and prizes of competitions do not count. -/
  paidByThirdParties : Bool
  shouldBeInSocialSecurityForIt : Bool
  deriving DecidableEq, Repr

/-- What the contract calls the athlete does not count, nor whether the competition is professional.
    [L:2022:39 art. 21] «se dedican voluntariamente a la práctica deportiva por cuenta y dentro del ámbito de organización y dirección de un club o entidad deportiva a cambio de una retribución» «Esta condición es personal e independiente de la calificación de la competición respectiva.» «por cuenta propia, sin perjuicio de su pertenencia a cualesquiera entidades deportivas recogidas en esta ley» «procedentes de terceros diferentes a las entidades deportivas a las que pertenezcan no destinadas a la compensación de los gastos derivados de su práctica deportiva o premios por la participación en competiciones» «estén o deban estar afiliadas y de alta» «que no tienen relación laboral con la misma y que perciben de esta, a lo sumo, la compensación de los gastos derivados de su práctica deportiva. Estas percepciones exigen ser justificadas documentalmente.» -/
def Athlete.status (a : Athlete) : Status :=
  if a.regular && a.underDirectionOfClub && a.paidByClubBeyondExpenses then .employedProfessional
  else if a.regular && !a.paidByClubBeyondExpenses && a.paidByThirdParties && a.shouldBeInSocialSecurityForIt then .selfEmployedProfessional
  else if !a.paidByClubBeyondExpenses then .nonProfessional
  else .outsideTheKinds

/-- A club that pays more than proven expenses has no amateur, in whatever league. -/
theorem pay_beyond_expenses_is_no_amateur (a : Athlete) (h : a.paidByClubBeyondExpenses = true) : a.status ≠ .nonProfessional := by
  unfold Athlete.status; simp only [h]; split <;> (try split) <;> simp

/-- The Workers' Statute: for the employed, but not in a national team, nor for the self-employed.
    [L:2022:39 art. 21] «No será de aplicación lo dispuesto en el texto refundido de la Ley del Estatuto de los Trabajadores» «ni a aquellas mencionadas en el apartado 1 cuando estén integradas en equipos, representaciones o selecciones organizadas por las federaciones deportivas españolas» -/
def workersStatuteApplies (a : Athlete) (inNationalTeam : Bool) : Bool := a.status == .employedProfessional && !inNationalTeam

/-- Employed professionals may strike, bargain together, and leave when the club is gravely in breach. Every professional may name a representative. [L:2022:39 art. 27] «la negociación colectiva, la huelga y la rescisión unilateral de su relación laboral cuando exista incumplimiento grave y culpable de la entidad deportiva a que pertenezca» «A nombrar personas que representen sus intereses frente a clubes y organizadores de las competiciones» -/
def mayEndForBreach (a : Athlete) (graveAndCulpable : Finding) : Option Bool :=
  if a.status == .employedProfessional then graveAndCulpable.decide true false else none

/-! ### Clauses -/

inductive Clause where
  /-- The club may end the contract if the player becomes pregnant or a mother, or is favoured in doing so. -/
  | endOnPregnancy
  /-- The club manages the image rights of the athlete in sport, by the rules of the club and without the athlete's assignment. -/
  | clubManagesImageWithoutAssignment
  /-- The federation uses the image of members of the national team in it. -/
  | imageInNationalTeam
  /-- The athlete gives up naming a representative. -/
  | noRepresentative
  /-- The former club keeps the licence of a minor until paid for the training. -/
  | licenceOfMinorHeldForTraining
  /-- The first professional club pays the cost of training to the former one. -/
  | trainingCostAtFirstContract
  /-- Lower prizes for women in an event organised, commissioned or financed, even in part, by a public body. -/
  | lowerPrizesForWomen
  /-- Arbitration in the rules of the federation without the athlete's own express consent. -/
  | arbitrationByRulesOnly
  deriving DecidableEq, Repr

inductive Effect where
  | void
  /-- Against a right or duty of the act, which does not say that it is void. -/
  | contraryToAct
  | allowed
  deriving DecidableEq, Repr

/-- [L:2022:39 art. 4] «En todo caso, se consideran nulas de pleno derecho las cláusulas contractuales tendentes a permitir o favorecer la rescisión unilateral del contrato por razón de embarazo o maternidad de las mujeres deportistas.» «se garantizará la igualdad de premios entre ambos sexos siempre que los eventos deportivos se organicen o se encomienden a un tercero por una Administración Pública, o se financien total o parcialmente a través de fondos públicos»
    [L:2022:39 art. 22] «La gestión propia y autónoma de sus derechos de imagen en el ámbito de su actividad deportiva respecto de las entidades deportivas a las que pertenezcan, a excepción de cuando aquellos se integren en equipos, representaciones o selecciones nacionales de las federaciones deportivas.»
    [L:2022:39 art. 49] «Finalizada la vigencia de una licencia entre un club y un deportista menor de edad, las federaciones deportivas no podrán negarse a expedir licencias a deportistas, aun cuando la entidad de origen pretenda hacer valer derechos de formación con base en lo estipulado en la normativa federativa o en los contratos celebrados entre aquellas» «que deberá ser ajustada al coste en que la entidad formadora haya incurrido»
    [L:2022:39 art. 119] «Tendrá en todo caso carácter voluntario y gratuito para las personas deportistas, que deberán manifestar su aceptación expresa.» «Los tribunales del orden civil serán competentes para conocer de las cuestiones relativas a cualesquiera actuaciones previstas en el artículo 117, salvo las relativas a la prevención de la insolvencia.» -/
def Clause.effect : Clause → Effect
  | .endOnPregnancy => .void
  | .clubManagesImageWithoutAssignment | .noRepresentative | .licenceOfMinorHeldForTraining | .lowerPrizesForWomen | .arbitrationByRulesOnly => .contraryToAct
  | .imageInNationalTeam | .trainingCostAtFirstContract => .allowed

/-- Only one clause is void by the words of the act; the rest depends on the general rules on contracts against the law. -/
theorem void_by_words (c : Clause) (h : c.effect = .void) : c = .endOnPregnancy := by cases c <;> simp [Clause.effect] at h ⊢

/-- What the club that trained a minor can claim, from the club of the first professional contract and never by holding back the licence: its cost.
    [L:2022:39 art. 49] «Lo anterior no obstará a que se pueda reclamar una compensación económica a la entidad deportiva que celebre el primer contrato de trabajo como profesional de la persona deportista» -/
def trainingCompensation (firstProfessionalContract : Bool) (agreed cost : NatCents) : NatCents := if firstProfessionalContract then min agreed cost else 0

theorem no_penalty_above_cost (b : Bool) (a c : Nat) : @LE.le Nat _ (trainingCompensation b a c) c := by
  unfold trainingCompensation; split
  · exact Nat.min_le_right a c
  · exact Nat.zero_le c

/-! ### Minors -/

/-- The image of a minor may be used for profit only with the express consent of those with parental authority or guardianship; on the net, for those who are not professionals (`minorImageOnline`), only what is of sporting interest and does the child no harm.
    [L:2022:39 art. 7] «quedando prohibida la explotación económica de su imagen salvo consentimiento expreso de las personas que ejerzan la patria potestad o la tutela» «Será objeto de especial protección la publicación y/o difusión de imágenes y/o videos de menores deportistas no profesionales a través de internet» «deberán descartarse aquellos contenidos que no revistan interés deportivo y/o que puedan resultar contrarios al interés del menor»
    [L:2022:39 art. 7] «La práctica deportiva profesional por parte de menores de edad estará sujeta a las normas laborales de protección del trabajo de los menores» -/
def minorImageForProfit (expressParentalConsent : Bool) : Bool := expressParentalConsent
def minorImageOnline (sportingInterest harmful : Finding) : Option Bool :=
  match sportingInterest, harmful with
  | .denied, _ | _, .established => some false
  | .established, .denied => some true
  | _, _ => none

/-! ### High level -/

/-- Last day of the effects of recognition as an athlete of high level. [L:2022:39 art. 20] «se extenderá por un periodo de cinco años desde la publicación de la resolución en el “Boletín Oficial del Estado”, salvo cuando se trate de personas medallistas olímpicas o paralímpicas, en cuyo caso dichas medidas se extenderán por un periodo de siete años» -/
def highLevelUntil (published : Date) (medallist : Bool) : Date := published.addYears (if medallist then 7 else 5)

/-! ## Licence, insurance, national team -/

/-- Needed for official competitions of the State. Fifteen working days to answer a complete request; silence, with no justified cause, is an unjustified refusal, that is an infringement and no licence.
    [L:2022:39 art. 49] «Para la participación en actividades o competiciones deportivas oficiales de ámbito estatal e internacional será preciso estar en posesión de una licencia expedida por la correspondiente federación deportiva española» «excepto cuando participen federaciones autonómicas en los términos del artículo 48.2 de esta ley» «en el plazo de quince días hábiles desde su solicitud cuando en la misma se incluyan todos los requisitos válidamente requeridos para su expedición. El incumplimiento de este plazo, salvo por causa debidamente justificada, será considerado como una negativa injustificada a la expedición de licencias.» «Sin perjuicio de lo dispuesto en el apartado anterior, las licencias expedidas por las federaciones de ámbito autonómico habilitarán para la participación en competiciones de carácter no profesional» -/
def licenceAnswerLastDay (p : Place) (completeRequest : Date) : Date := adminDaysExpiry p completeRequest 15
inductive LicenceAnswer where
  | granted | refusedWithCause | unjustifiedRefusal | pending
  deriving DecidableEq, Repr
def licenceState (p : Place) (request today : Date) (answer : Option LicenceAnswer) (delayJustified : Bool) : LicenceAnswer :=
  match answer with
  | some a => a
  | none => if licenceAnswerLastDay p request < today && !delayJustified then .unjustifiedRefusal else .pending

theorem silence_gives_no_licence (p : Place) (r t : Date) (j : Bool) : licenceState p r t none j ≠ .granted := by
  unfold licenceState; simp only; split <;> simp

/-- Who may not have one: a person who serves a sanction for doping. For foreigners with legal residence no restriction. A minor's change of club cannot be blocked.
    [L:2022:39 art. 49] «mientras se encuentren cumpliendo la sanción respectiva» «En ningún caso se podrán imponer restricciones a la expedición de licencias a personas extranjeras que tengan residencia legal en España, sin perjuicio de lo dispuesto en la aplicación de la normativa federativa nacional o internacional en cada caso aplicable, cuando esta haya sido reconocida por los organismos internacionales conformados por Estados» -/
def licenceBarred (servingDopingSanction : Bool) : Bool := servingDopingSanction

/-- Federated athletes in official competitions of the State must be insured for the risks to health of their sport. The least sums are left to a regulation; the act gives none.
    [L:2022:39 art. 23] «deberán estar en posesión de un seguro obligatorio que cubra los riesgos para la salud derivados de la práctica de la modalidad deportiva correspondiente» «La cuantía de las prestaciones mínimas del seguro obligatorio deportivo (SOD)» «se establecerá mediante reglamento»
    [L:2022:39 art. 22] «La cobertura, a través del seguro correspondiente, de los accidentes que puedan ocurrir en el desarrollo y práctica de la actividad deportiva, incluyendo los viajes y desplazamientos organizados en el seno de la federación deportiva» -/
def insuranceEnough (cover leastByRegulation : Option NatCents) : Option Bool :=
  match cover, leastByRegulation with
  | none, _ => some false
  | some _, none => none
  | some c, some l => some (decide (l ≤ c))

/-- A clause that keeps a player from the national team is against the act for club and player, and staying away without cause a very serious infringement.
    [L:2022:39 art. 66] «Las entidades deportivas deberán poner a disposición de la federación deportiva española que corresponda los miembros de su plantilla para la formación de las selecciones nacionales»
    [L:2022:39 art. 23] «Acudir a las convocatorias de las selecciones deportivas cuando sean debidamente citadas»
    [L:2022:39 art. 104] «La falta de asistencia no justificada a las convocatorias de las selecciones deportivas nacionales, así como la no puesta a disposición de las selecciones nacionales de las personas deportistas» -/
def clubMayHoldBackPlayer : Bool := false

/-! ## Clubs in professional competitions -/

/-- Purchase of votes or shares in such a club. `before`, `after`: share of the votes of the buyer with the group and all who act in concert, in basis points. -/
structure Purchase where
  before : BasisPoints
  after : BasisPoints
  /-- Leave of the *Consejo Superior de Deportes*. The act speaks of an express or presumed one (article 104.3) but not of how long its silence takes to give it. -/
  authorised : Bool
  /-- Largest share of the same person in another club of the same competition or the same sport, in basis points. -/
  otherClubShare : BasisPoints
  deriving DecidableEq, Repr

inductive PurchaseEffect where
  /-- Null from the start. -/
  | void
  /-- No effect until the leave is there. -/
  | withoutEffectYet
  | effective
  deriving DecidableEq, Repr

/-- Leave is asked here for every purchase that ends at a quarter or above, also by one who had a quarter before; the text can be read as only the first crossing. A sale needs none. The nullity reaches the holding as well as the purchase, so one who only reduces and still has five per cent in both is not cured.
    [L:2022:39 art. 68] «Ninguna persona física o jurídica» «igual o superior a dicho cinco por ciento» «en otra entidad deportiva que participe en la misma competición o, siendo distinta, pertenezca a la misma modalidad o especialidad deportiva» «Toda adquisición o tenencia de derechos de voto en los órganos de representación, acciones, participaciones o valores que den derecho a su suscripción o adquisición que se haga incumpliendo lo establecido en los apartados anteriores será nula de pleno derecho.»
    [L:2022:39 art. 67] «igual o superior al veinticinco por ciento, deberá obtener autorización previa del Consejo Superior de Deportes» «no surtirá efectos en tanto no se obtenga la preceptiva autorización» -/
def Purchase.effect (p : Purchase) : PurchaseEffect :=
  if decide (500 ≤ p.after) && decide (500 ≤ p.otherClubShare) then .void
  else if decide (2500 ≤ p.after) && decide (p.before < p.after) && !p.authorised then .withoutEffectYet
  else .effective

/-- Told to the Council when the purchase or sale crosses five per cent, up or down. [L:2022:39 art. 67] «de manera que el adquirente pase o deje de tener, junto con los que ya posea, una participación en la entidad igual o superior al cinco por ciento» «deberá comunicar» -/
def Purchase.toBeTold (p : Purchase) : Bool := decide (500 ≤ p.before) != decide (500 ≤ p.after)

/-- The leave does not cure the second club: 24 % needs no leave, 25 % does, and with 5 % of a rival even an authorised 5 % is void. -/
theorem steps : (Purchase.mk 0 2400 false 0).effect = .effective ∧ (Purchase.mk 0 2500 false 0).effect = .withoutEffectYet ∧
    (Purchase.mk 0 500 true 500).effect = .void ∧ (Purchase.mk 0 500 true 499).effect = .effective := by decide
theorem leave_does_not_cure (p : Purchase) (h1 : (500 : Nat) ≤ p.after) (h2 : (500 : Nat) ≤ p.otherClubShare) (b : Bool) : { p with authorised := b }.effect = .void := by
  have a1 : decide (500 ≤ p.after) = true := decide_eq_true h1
  have a2 : decide (500 ≤ p.otherClubShare) = true := decide_eq_true h2
  simp only [Purchase.effect, a1, a2, Bool.and_self, ite_true]

/-- One team in each class of a professional competition; and a club may hold nothing at all in another club of the same competition or sport. [L:2022:39 art. 64] «podrá mantener más de un equipo en la misma categoría de la competición»
    [L:2022:39 art. 68] «no podrán participar, directa o indirectamente, en el capital de otra sociedad ni ser socio o miembro de cualesquiera otras entidades deportivas que tomen parte en la misma competición o, siendo distinta, pertenezca a la misma modalidad o especialidad deportiva» -/
def clubMayHold (sharesInOtherClubOfSameSport : BasisPoints) : Bool := sharesInOtherClubOfSameSport == 0

/-- Founding of a *sociedad anónima deportiva*, a form the club may choose and no longer must. Capital at least that of a common public company, or more if a regulation says so; that least capital is paid in whole and in money. For what the statutes put above it the act asks nothing special (reading of “El capital mínimo”), so the common rules of companies hold. Registered shares, name with SAD, one kind of sport.
    [L:2022:39 art. 69] «podrán adoptar la forma de sociedades anónimas deportivas» «En la denominación social de estas sociedades se incluirá la abreviatura “SAD”.» «siempre referidas a una única modalidad o especialidad deportiva»
    [L:2022:39 art. 70] «en ningún caso podrá ser inferior al establecido en la normativa mercantil para las sociedades anónimas» «El capital mínimo de estas sociedades habrá de desembolsarse íntegramente y mediante aportaciones dinerarias.» «estará representado por acciones nominativas» -/
structure SportsCompany where
  capital : NatCents
  leastCapital : NatCents
  /-- Paid in, in money only. -/
  moneyPaidIn : NatCents
  /-- The part above the least capital is paid as company law asks. -/
  restAsCompanyLaw : Bool
  registeredShares : Bool
  nameWithSAD : Bool
  oneSport : Bool
  independentDirectors : Nat
  deriving DecidableEq, Repr
/-- [L:2022:39 art. 71] «será un consejo de administración compuesto por el número de miembros que determinen los estatutos, debiendo ser al menos uno de ellos un consejero independiente» -/
def SportsCompany.regular (c : SportsCompany) : Bool :=
  decide (c.leastCapital ≤ c.capital) && decide (c.leastCapital ≤ c.moneyPaidIn) && c.restAsCompanyLaw && c.registeredShares && c.nameWithSAD && c.oneSport && decide (1 ≤ c.independentDirectors)

/-- Less money than the least capital is not enough, whatever else is brought in. -/
theorem part_payment_fails (c : SportsCompany) (h : ¬ c.leastCapital ≤ c.moneyPaidIn) : c.regular = false := by simp [SportsCompany.regular, h]

/-- Capital of 100 000 euros where the least is 60 000: with 60 000 in money, the rest may follow the common rules, as with a training ground brought in. -/
theorem only_the_least_in_money : SportsCompany.regular ⟨euros 100000, euros 60000, euros 60000, true, true, true, true, 1⟩ = true := by decide

/-- `publicStaffInSport`: also one who holds high office of the State in the field now; `leftHighOfficeInSport`: the day it ended; `officeOrFivePercentInRival`: also through linked persons, in a club of the same professional competition or of the same sport. Who cannot sit on the board, besides those barred from any company. [L:2022:39 art. 71] «Quienes, en los últimos cinco años, hayan sido sancionados por una infracción muy grave en materia deportiva.» «siempre que la actividad del órgano o unidad a la que estén adscritos esté relacionada con la de las sociedades de capital deportivas» «Quienes tengan o hayan tenido en los dos últimos años la condición de alto cargo» «ni por sí ni mediante personas vinculadas» «ejercer cargo alguno ni ostentar la titularidad de una participación significativa en otra entidad deportiva que participe en la misma competición profesional o, siendo distinta, pertenezca a la misma modalidad o especialidad deportiva» -/
def directorBarred (appointed : Date) (barredByCompanyLaw : Bool) (sanctionedVerySerious leftHighOfficeInSport : Option Date) (publicStaffInSport officeOrFivePercentInRival : Bool) : Bool :=
  barredByCompanyLaw || publicStaffInSport || officeOrFivePercentInRival ||
    (match sanctionedVerySerious with | some d => decide (appointed ≤ d.addYears 5) | none => false) ||
    (match leftHighOfficeInSport with | some d => decide (appointed ≤ d.addYears 2) | none => false)

/-- A members' club decides in its statutes whether its board gives guarantees; the act asks for none. [L:2022:39 art. 74] «deberán establecer en sus estatutos libremente los requisitos para ser miembro de sus juntas directivas, tales como avales o antigüedad» «será exigible y ejecutable anualmente» -/
def boardGuaranteeByLaw : Bool := false

/-! ### Sale of the ground of a sports company -/

/-- Rights of first refusal, in this order: town, community, Council. The latest day, if each body uses all its time. The twenty days of the Council are not called calendar days, unlike all others in the article: `freeToSell` reads them as calendar days, `freeToSellCautious` as working days, the rule of administrative procedure where a text is silent. A sale before the later date runs a risk.
    [L:2015:39 art. 30] «Siempre que por Ley o en el Derecho de la Unión Europea no se exprese otro cómputo, cuando los plazos se señalen por días, se entiende que éstos son hábiles»
    [L:2022:39 art. 73] «corresponden los derechos de tanteo y de retracto, con carácter preferente, al Ayuntamiento del lugar donde radiquen las instalaciones o, en el caso de no ejercitarlo éste, a la Comunidad Autónoma respectiva y, subsidiariamente, al Consejo Superior de Deportes» «Los efectos de esta notificación caducarán a los ciento ochenta días naturales siguientes a la misma.» «en el plazo de cuarenta y cinco días naturales, a contar desde la notificación» «dentro de los cuarenta y cinco días naturales siguientes» «dentro del plazo de otros veinte días» -/
def freeToSell (notified : Date) : Date := notified.addDays (45 + 45 + 20 + 1)
def freeToSellCautious (p : Place) (notified : Date) : Date := (adminDaysExpiry p (notified.addDays (45 + 45)) 20).addDays 1
def noticeLapses (notified : Date) : Date := notified.addDays 180

/-- The seller has a window: at the latest from day 111, to day 180. Later a new notice is needed. -/
theorem window_to_sell : freeToSell ⟨2027, 1, 11⟩ = ⟨2027, 5, 2⟩ ∧ noticeLapses ⟨2027, 1, 11⟩ = ⟨2027, 7, 10⟩ := by decide
/-- The two readings are ten days apart in this case. -/
theorem readings_differ : freeToSell ⟨2027, 1, 11⟩ < freeToSellCautious Place.plain ⟨2027, 1, 11⟩ ∧ freeToSellCautious Place.plain ⟨2027, 1, 11⟩ < noticeLapses ⟨2027, 1, 11⟩ := by decide
theorem window_exists (n : Date) (h : Modern n) : freeToSell n < noticeLapses n := addDays_lt_addDays n _ _ h (by decide) (by decide)

/-- When the public bodies may take the ground from the buyer after the sale, and until when: thirty calendar days from the buyer's notice of the deed. While the buyer gives no notice the time does not run.
    [L:2022:39 art. 73] «cuando no se le hubiere hecho la notificación o se hubiere omitido en ella cualquiera de los requisitos exigidos, resultare inferior el precio o contraprestación, o menos onerosas las restantes condiciones esenciales de ésta, o si la transmisión se realiza a persona distinta de la consignada en la notificación» «El derecho de retracto caducará a los treinta días naturales, contados desde el siguiente a la notificación fehaciente, que, en todo caso, el adquirente deberá hacer al Consejo Superior de Deportes» -/
structure GroundSale where
  noticeComplete : Bool
  priceTold : NatCents
  pricePaid : NatCents
  otherTermsEasier : Bool
  sameBuyer : Bool
  buyersNotice : Option Date
  deriving DecidableEq, Repr
def GroundSale.mayBeTaken (s : GroundSale) (today : Date) : Bool :=
  (!s.noticeComplete || decide (s.pricePaid < s.priceTold) || s.otherTermsEasier || !s.sameBuyer) &&
    match s.buyersNotice with
    | none => true
    | some d => decide (today ≤ d.addDays 30)

theorem silent_buyer_never_safe (s : GroundSale) (t : Date) (h1 : s.noticeComplete = false) (h2 : s.buyersNotice = none) : s.mayBeTaken t = true := by
  simp [GroundSale.mayBeTaken, h1, h2]

/-! ## Names, organisers -/

/-- Signs only the Spanish Olympic (Paralympic) Committee may use or license, for trade or not; names of official competitions; “Campeonato de España” and the like, of the federations alone.
    [L:2022:39 art. 77] «queda reservada en exclusiva al Comité Olímpico Español. Ninguna persona jurídica, pública o privada, podrá utilizar dichos emblemas y denominaciones sin autorización expresa del Comité Olímpico Español.» «queda reservada en exclusiva al Comité Paralímpico Español»
    [L:2022:39 art. 79] «no podrá ser utilizada para la celebración de cualesquiera otras actividades salvo autorización expresa de la entidad a la que le corresponda la organización de aquellas» «Solo las federaciones deportivas españolas podrán organizar y utilizar el nombre de Campeonato de España, Campeonato Nacional o Estatal, Liga Nacional, Copa de España, o cualquier otro análogo o similar» -/
inductive Sign where
  | olympic | nameOfOfficialCompetition | championshipOfSpain | other
  deriving DecidableEq, Repr
def signLawful (s : Sign) (expressLeaveOfHolder isFederation : Bool) : Bool :=
  match s with
  | .olympic | .nameOfOfficialCompetition => expressLeaveOfHolder
  | .championshipOfSpain => isFederation
  | .other => true

/-- A sponsor cannot buy the name “Copa de España” for its own tournament, whoever consents. -/
theorem championship_name_not_for_sale (leave : Bool) : signLawful .championshipOfSpain leave false = false := rfl

/-- Duties of the organiser, also of a competition that is not official: medical care, licensed grounds, safety, prevention of violence and hatred, insurance for accidents of the athletes and liability towards spectators and third persons, means to recover prizes after an infringement. Only in an official one must the organiser see that participants have a title to take part and provide for doping controls; elsewhere titles of its own are open to it. The act puts these duties on the organiser; what an entry form can shift it does not say.
    [L:2022:39 art. 86] «mediante la suscripción de los correspondientes seguros de accidentes y asistencia sanitaria, así como de responsabilidad civil para los espectadores y terceras personas» «La utilización de instalaciones deportivas que cuenten con las preceptivas licencias de apertura y funcionamiento» «El control y la asistencia sanitaria»
    [L:2022:39 art. 87] «La celebración de competiciones no oficiales exige a su organizador la adopción, con carácter previo, de las medidas de control necesarias, relativas a la participación y a la asistencia sanitaria durante la misma, así como la cobertura de los riesgos previstos en el artículo anterior.» «el organizador velará por el cumplimiento de las reglas esenciales de la organización de la competición en cuestión y de lo dispuesto en el artículo 86.d), e), f), g) y h)» «podrán establecer títulos habilitantes de carácter temporal o puntual» -/
structure Event where
  official : Bool
  medicalCare : Bool
  licensedGround : Bool
  safetyMeasures : Bool
  accidentInsurance : Bool
  liabilityInsurance : Bool
  preventionOfViolenceAndHatred : Bool
  meansToRecoverPrizes : Bool
  /-- Participants hold the licence or other title the act asks for. -/
  titleToTakePart : Bool
  meansForDopingControl : Bool
  deriving DecidableEq, Repr
def Event.dutiesMet (e : Event) : Bool := e.medicalCare && e.licensedGround && e.safetyMeasures && e.accidentInsurance && e.liabilityInsurance &&
  e.preventionOfViolenceAndHatred && e.meansToRecoverPrizes && (!e.official || (e.titleToTakePart && e.meansForDopingControl))

theorem fun_run_needs_insurance_too (e : Event) (h : e.accidentInsurance = false) : e.dutiesMet = false := by simp [Event.dutiesMet, h]

/-- A town race without licences or doping controls can be in order; a championship cannot. -/
theorem title_only_when_official : Event.dutiesMet ⟨false, true, true, true, true, true, true, true, false, false⟩ = true ∧
    Event.dutiesMet ⟨true, true, true, true, true, true, true, true, false, false⟩ = false := by decide

/-! ## Sanctions -/

/-- FINDING: the scale of sanctions of the act does not yet apply by its own date. The former disciplinary regime goes on until a regulation develops the voluntary, out-of-court system of article 119, another subject than the scale; the six months the act gave for it ended with June 2023. All that follows in this section is the new regime. Whether the regulation is there has to be known; none is among the acts read here.
    [L:2022:39 art. dt-3] «El régimen sancionador y disciplinario previo a la entrada en vigor de la presente ley continuará rigiendo hasta que el nuevo sistema común de carácter extrajudicial de solución de conflictos mencionado en el artículo 119 se desarrolle reglamentariamente.» «en el plazo de seis meses desde la entrada en vigor de esta ley»
    `regulationInForce`: its first day, if there is one. -/
def newScaleApplies (regulationInForce : Option Date) (act : Date) : Bool :=
  match regulationInForce with
  | none => false
  | some d => decide (d ≤ act)
theorem old_regime_goes_on (act : Date) : newScaleApplies none act = false := rfl

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Fine in cents under the new scale. `professionalClub`: very serious infringements of article 104.3. Athletes, coaches and referees pay a fine only if they are paid for their work, also under the statutes of federations. The Government may bring the sums up to date with prices ([L:2022:39 art. da-4] «podrá ser actualizada por el Gobierno»).
    [L:2022:39 art. 108] «Multa, no inferior a 3.000,01 ni superior a 30.000 euros.» «Multa no inferior a 3.000,01 ni superior a 450.000 euros.»
    [L:2022:39 art. 109] «Multa, no inferior a 600,01 ni superior a 3.000 euros.» [L:2022:39 art. 110] «Multa de hasta 600 euros.»
    [L:2022:39 art. 107] «Solo cabrá imponer sanciones de carácter económico en los casos en que las personas deportistas, entrenadores, jueces o árbitros perciban retribución por su labor. Esta disposición también será de aplicación para aquellas que se fijen en los estatutos y reglamentos de las entidades deportivas» -/
def fineRange (g : Gravity) (professionalClub unpaidPerson : Bool) : NatCents × NatCents :=
  if unpaidPerson then (0, 0) else
    match g with
    | .minor => (0, 60000)
    | .serious => (60001, 300000)
    | .verySerious => (300001, if professionalClub then 45000000 else 3000000)

theorem scales_do_not_overlap : (fineRange .minor false false).2 < (fineRange .serious false false).1 ∧ (fineRange .serious false false).2 < (fineRange .verySerious true false).1 := by decide

/-- Limitation in months: infringement from the act, or the end of a lasting one; sanction from when it can be carried out.
    [L:2022:39 art. 112] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis meses.» «Las sanciones impuestas por infracciones muy graves prescribirán a los tres años, las impuestas por infracciones graves a los dos años y las impuestas por infracciones leves al año.» -/
def limitationMonths : Gravity → Nat × Nat
  | .minor => (6, 12) | .serious => (24, 24) | .verySerious => (36, 36)

/-- Infringements that contracts and events meet most. [L:2022:39 art. 104] «Las actuaciones dirigidas a predeterminar, mediante precio, intimidación o simples acuerdos, el resultado de una prueba o competición» «La no suscripción de los seguros obligatorios previstos en esta ley o en su normativa de desarrollo.» «sin obtener la autorización expresa o presunta del Consejo Superior de Deportes»
    [L:2022:39 art. 105] «El uso sin autorización de los emblemas y símbolos» «El uso sin autorización del nombre de las competiciones con reserva de denominación» [L:2022:39 art. 106] «desatendiendo las obligaciones establecidas en los artículos 86 y 87 cuando los incumplimientos no revistan especial gravedad» -/
inductive Offence where
  | matchFixing | noCompulsoryInsurance | absenceFromNationalTeam | controlOfClubWithoutLeave | useOfOlympicSigns | useOfReservedName | organisersNeglectNotGrave
  deriving DecidableEq, Repr
def Offence.gravity : Offence → Gravity
  | .matchFixing | .noCompulsoryInsurance | .absenceFromNationalTeam | .controlOfClubWithoutLeave => .verySerious
  | .useOfOlympicSigns | .useOfReservedName => .serious
  | .organisersNeglectNotGrave => .minor

/-- What a club imposes on its members for breach of its house rules is no sports discipline: the way is the civil courts, not the sports tribunal. Doping and violence have acts of their own.
    [L:2022:39 art. 97] «El régimen disciplinario deportivo no se extiende a las sanciones impuestas por los clubes deportivos, las ligas profesionales, federaciones deportivas o demás entidades deportivas a sus socios, miembros o afiliados por incumplimiento de sus normas sociales o de régimen interior.»
    [L:2022:39 art. da-3] «será el establecido en la Ley Orgánica 11/2021, de 28 de diciembre, de lucha contra el dopaje en el deporte, y en la Ley 19/2007, de 11 de julio» -/
inductive Regime where
  | sportsDiscipline | houseRulesOfTheClub | antiDopingAct | violenceAct
  deriving DecidableEq, Repr
inductive Matter where
  | rulesOfTheGame | houseRules | doping | violenceOrRacism
  deriving DecidableEq, Repr
def Matter.regime : Matter → Regime
  | .rulesOfTheGame => .sportsDiscipline
  | .houseRules => .houseRulesOfTheClub
  | .doping => .antiDopingAct
  | .violenceOrRacism => .violenceAct

end SpanishLaw.Public.Sport
