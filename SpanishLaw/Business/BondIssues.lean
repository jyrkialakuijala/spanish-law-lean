import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Months
import SpanishLaw.Business.Resolutions

/-!
# Bonds: issue, convertible bonds, syndicate of bondholders, repayment

Title XI of the companies act for S.A., S.L. and partnerships by shares, with the act on securities markets for the question when a syndicate is compulsory.

COVERS RDLEG:2010:1 401-433, 510, 511
COVERS L:2023:6 41
COVERS L:2015:5 da-5
COVERS L:2015:15 130, 131
LEFT OUT RDLEG:2010:1 402, 408, 410: repealed in 2015
LEFT OUT RDLEG:2010:1 412: bonds kept as book entries follow the law of the securities market
LEFT OUT L:2023:6 41: when a prospectus is needed (`Business/SecuritiesOffers`)
LEFT OUT L:2015:15 131: hearing before the clerk of the court, beyond the month for the call
-/

namespace SpanishLaw.Business.BondIssues

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Who may issue, and how much -/

/-- Security for an issue. [RDLEG:2010:1 art. 404] «La total emisión podrá garantizarse a favor de los titulares presentes y futuros de los valores, especialmente: a) Con hipoteca mobiliaria o inmobiliaria. b) Con prenda de valores, que deberán ser depositados en entidad de crédito. c) Con prenda sin desplazamiento.
    d) Con garantía del Estado, de comunidad autónoma, provincia o municipio. e) Con aval solidario de entidad de crédito. f) Con el aval solidario de una sociedad de garantía recíproca inscrita en el registro especial del Ministerio de Economía y Hacienda.» The list is open. -/
inductive Security where
  | mortgage
  | pledgeOfSecurities
  | nonPossessoryPledge
  | publicGuarantee
  | bankGuarantee
  | mutualGuaranteeSociety
  /-- Another security, or none at all. -/
  | otherOrNone
  deriving DecidableEq, Repr

/-- The four securities that free from the limit of the S.L. and from the consent to reductions. [RDLEG:2010:1 art. 401] «salvo que la emisión esté garantizada con hipoteca, con prenda de valores, con garantía pública o con un aval solidario de entidad de crédito»
    [RDLEG:2010:1 art. 411] «Salvo que la emisión estuviera garantizada con hipoteca, con prenda de valores, con garantía pública o con aval solidario de entidad de crédito» -/
def Security.strong : Security → Bool
  | .mortgage | .pledgeOfSecurities | .publicGuarantee | .bankGuarantee => true
  | .nonPossessoryPledge | .mutualGuaranteeSociety | .otherOrNone => false

/-- A security never narrows the claim to the thing given. [RDLEG:2010:1 art. 404] «Además de las garantías mencionadas, los obligacionistas podrán hacer efectivos los créditos sobre los demás bienes, derechos y acciones de la entidad deudora.» -/
def recourseToAllAssets (_s : Security) : Bool := true

/-- Kind of bond. The same rules hold for other securities that create a debt. [RDLEG:2010:1 art. 401] «Salvo lo establecido en leyes especiales, los valores que reconozcan o creen una deuda emitidos por sociedad anónima y sociedad de responsabilidad limitada quedarán sometidos al régimen establecido para las obligaciones en el presente título.» -/
inductive Bond where
  | plain
  | convertible
  /-- With a share in the profits of the company. -/
  | profitSharing
  deriving DecidableEq, Repr

/-- Whether the company may issue or guarantee such bonds at all. [RDLEG:2010:1 art. 401] «Las sociedades de capital podrán emitir y garantizar series numeradas de obligaciones u otros valores que reconozcan o creen una deuda.» «La sociedad de responsabilidad limitada no podrá en ningún caso emitir ni garantizar obligaciones convertibles en participaciones sociales.»
    [RDLEG:2010:1 art. 414] «La sociedad podrá emitir obligaciones convertibles en acciones» -/
def mayIssue (k : Kind) (b : Bond) : Bool := k.stockRules || decide (b ≠ .convertible)

/-- Whether the sum is within the limit. [RDLEG:2010:1 art. 401] «El importe total de las emisiones de la sociedad limitada no podrá ser superior al doble de sus recursos propios» `none` with the guarantee of a mutual guarantee society: «el límite y demás condiciones del aval quedarán determinados por la capacidad de garantía de la sociedad en el momento de prestarlo, de acuerdo con su normativa específica».
    `otherIssues` is what must be added to the new issue; whether earlier issues that are secured or already repaid count, the text does not say. -/
def withinLimit (k : Kind) (s : Security) (issue otherIssues ownFunds : NatCents) : Option Bool :=
  if k.stockRules then some true
  else match s with
    | .mutualGuaranteeSociety => none
    | s => some (s.strong || decide (issue + otherIssues ≤ 2 * ownFunds))

/-- Issuers that are no companies with capital. [L:2015:5 art. da-5] «El importe total de las emisiones de obligaciones tendrá como límite máximo el capital desembolsado, si se trata de sociedades distintas de las sociedades de capital, o la cifra de valoración de sus bienes cuando se trate de asociaciones o de otras personas jurídicas.»
    «En los casos de que la emisión está garantizada con hipoteca, con prenda de valores, con garantía pública o con aval solidario de entidad de crédito no será aplicable la limitación establecida en el párrafo anterior.» `base` is the paid-up capital or the value of the goods. For the rest «resultará de aplicación supletoria, con las modificaciones que resulten necesarias, el título XI». -/
def otherIssuerWithinLimit (s : Security) (total base : NatCents) : Option Bool :=
  match s with
  | .mutualGuaranteeSociety => none
  | s => some (s.strong || decide (total ≤ base))

/-- A pledge without delivery is on the list of securities, but does not lift the limit; an S.A. has no limit. -/
theorem weak_pledge_keeps_limit (i o f : NatCents) (h : 2 * f < i + o) :
    withinLimit .limited .nonPossessoryPledge i o f = some false ∧ withinLimit .limited .pledgeOfSecurities i o f = some true ∧ withinLimit .stock .otherOrNone i o f = some true := by
  have : ¬ i + o ≤ 2 * f := Nat.not_le.mpr h
  simp [withinLimit, Kind.stockRules, Security.strong, this]

theorem limit_example : withinLimit .limited .otherOrNone (euros 200000) 0 (euros 100000) = some true ∧ withinLimit .limited .otherOrNone (euros 200000) (euros 1) (euros 100000) = some false := by decide

/-- Whether the rules on the value of contributions in kind (arts. 67-72, written for the S.A.) hold for an increase of capital.
    [RDLEG:2010:1 art. 401] «Las obligaciones previstas en los artículos 67 a 72 resultarán de aplicación a los aumentos de capital mediante aportaciones no dinerarias que se realicen por sociedades limitadas que tengan obligaciones u otros valores que reconozcan o creen deuda en circulación.» -/
def contributionReportNeeded (k : Kind) (inKind bondsOutstanding : Bool) : Bool := inKind && (k.stockRules || bondsOutstanding)

/-! ## Decision and deed -/

inductive Organ where
  | directors
  | generalMeeting
  deriving DecidableEq, Repr

/-- Who decides. [RDLEG:2010:1 art. 406] «Salvo disposición contraria de los Estatutos y sin perjuicio de lo previsto en el apartado siguiente, el órgano de administración será competente para acordar la emisión y la admisión a negociación de obligaciones, así como para acordar el otorgamiento de garantías de la emisión de obligaciones.»
    «La junta general de accionistas será competente para acordar la emisión de obligaciones convertibles en acciones o de obligaciones que atribuyan a los obligacionistas una participación en las ganancias sociales.» `statutesReserve`: the statutes give the plain issue to the meeting. Reading adopted: bonds with a share in the profits need the meeting in an S.L. too. -/
def competentOrgan (b : Bond) (statutesReserve : Bool) : Organ :=
  match b with
  | .plain => if statutesReserve then .generalMeeting else .directors
  | .convertible | .profitSharing => .generalMeeting

/-- The statutes can take the plain issue from the directors but cannot give them the other two. -/
theorem statutes_only_move_up (b : Bond) (s : Bool) : competentOrgan b false = .generalMeeting → competentOrgan b s = .generalMeeting := by
  cases b <;> cases s <;> decide

/-- When the meeting of an S.A. decides on bonds it needs the raised quorum. [RDLEG:2010:1 art. 194] «la emisión de obligaciones» For the S.L. no majority of art. 199 names them, so the ordinary one holds; the suppression of the right of preference is a matter of its own. -/
def stockMatter : Resolutions.StockMatter := .special
def limitedMatter : Resolutions.LimitedMatter := .other

/-- The same votes, 40 of 100 with 20 against, pass an issue of bonds in an S.L. but no increase of capital. -/
theorem bonds_easier_than_capital :
    (Resolutions.LimitedVote.mk 40 20 100 0).adopted limitedMatter.majority = true ∧ (Resolutions.LimitedVote.mk 40 20 100 0).adopted (Resolutions.LimitedMatter.capitalOrAmendment).majority = false := by decide

/-- What the deed must say. [RDLEG:2010:1 art. 407] «a) La identidad, el objeto social y el capital de la sociedad emisora, con expresión de si está íntegramente desembolsado. Si tuviera obligaciones en circulación, se harán constar aquellas emisiones de obligaciones que estén total o parcialmente pendientes de amortización, de conversión o de canje, con expresión del importe.
    b) La expresión del órgano que hubiera acordado la emisión y la fecha en que se hubiera adoptado el acuerdo. c) El importe total de la emisión y el número de obligaciones que la integran, con expresión de si se representan por medio de títulos, por medio de anotaciones en cuenta o mediante sistemas basados en tecnología de registros distribuidos.
    d) El valor nominal de las obligaciones que se emiten, así como los intereses que devenguen o la fórmula para determinar el tipo, las primas, los lotes y demás ventajas si los tuviere. e) El reglamento de organización y funcionamiento del sindicato de obligacionistas y de sus relaciones con la sociedad emisora. f) El régimen de amortización de las obligaciones, con expresión de las condiciones y de los plazos en que tenga lugar.» -/
inductive DeedItem where
  | issuerAndEarlierIssues
  | organAndDate
  | amountNumberAndForm
  | nominalAndInterest
  | syndicateRules
  | repayment
  /-- [RDLEG:2010:1 art. 407] «Si se emitieran obligaciones especialmente garantizadas, la escritura expresará, además, las garantías de la emisión.» For a real security also the thing and the register or the depositary. -/
  | securities
  deriving DecidableEq, Repr

def requiredDeedItems (secured : Bool) : List DeedItem :=
  [.issuerAndEarlierIssues, .organAndDate, .amountNumberAndForm, .nominalAndInterest, .syndicateRules, .repayment] ++ if secured then [.securities] else []

/-- Who signs. [RDLEG:2010:1 art. 407] «La emisión de obligaciones se hará constar en escritura pública que será otorgada por representante de la sociedad y por una persona que, con el nombre de comisario, represente a los futuros obligacionistas.» «Si las garantías fueran personales, el garante deberá concurrir al otorgamiento de la escritura de emisión.» -/
def deedComplete (company commissioner : Bool) (personalSecurity guarantorSigns : Bool) (secured : Bool) (items : List DeedItem) : Bool :=
  company && commissioner && (!personalSecurity || guarantorSigns) && (requiredDeedItems secured).all items.contains

/-- What a paper bond must show. [RDLEG:2010:1 art. 413] «Los títulos de una emisión deberán ser iguales y contener: a) Su designación específica. b) Las características de la sociedad emisora y, en especial, el lugar en que ésta ha de pagar. c) La fecha de la escritura de emisión y la designación del notario y protocolo respectivo. d) El importe de la emisión, en euros.
    e) El número, valor nominal, intereses, vencimientos, primas y lotes del título, si los tuviere. f) Las garantías de la emisión. g) La firma por lo menos, de un administrador.» -/
structure Paper where
  designation : Bool
  issuerAndPlaceOfPayment : Bool
  deedAndNotary : Bool
  amountInEuros : Bool
  numberNominalInterest : Bool
  securitiesOfIssue : Bool
  signaturesOfDirectors : Nat

def Paper.complete (p : Paper) : Bool :=
  p.designation && p.issuerAndPlaceOfPayment && p.deedAndNotary && p.amountInEuros && p.numberNominalInterest && p.securitiesOfIssue && decide (1 ≤ p.signaturesOfDirectors)

/-- Paper bonds, to a name or to bearer, can be enforced at once. [RDLEG:2010:1 art. 412] «Las obligaciones representadas por medio de títulos podrán ser nominativas o al portador, tendrán fuerza ejecutiva y serán transferibles con sujeción a las disposiciones del Código de Comercio y a las leyes aplicables.» For book entries the article sends to other law: `none`. -/
def enforceableTitle (paper : Bool) : Option Bool := if paper then some true else none

/-- Law of an issue abroad. [RDLEG:2010:1 art. 405] «La ley española determinará la capacidad, el órgano competente y las condiciones de adopción del acuerdo de emisión.» «La ley a la cual se haya sometido la emisión regirá los derechos de los obligacionistas frente al emisor, sus formas de organización colectiva y el régimen del reembolso y amortización de las obligaciones.»
    «En el caso de obligaciones convertibles, el contenido del derecho de conversión se regirá por la ley extranjera que rija la emisión, pero siempre dentro de los límites establecidos por la sociedad española como ley rectora de la sociedad. La ley española determinará el valor al que se pueden emitir obligaciones, los límites a la conversión y el régimen de exclusión del derecho de suscripción preferente.» -/
inductive Question where
  | capacityAndOrgan
  | rightsAgainstIssuer
  | collectiveOrganisation
  | repayment
  | contentOfConversion
  | issuePriceAndLimitsOfConversion
  | exclusionOfPreference
  deriving DecidableEq, Repr

/-- Whether Spanish law answers although the issue abroad is subject to another law. -/
def spanishLawAnswers : Question → Bool
  | .capacityAndOrgan | .issuePriceAndLimitsOfConversion | .exclusionOfPreference => true
  | .rightsAgainstIssuer | .collectiveOrganisation | .repayment | .contentOfConversion => false

/-- A foreign law chosen for the issue does not open to an S.L. what Spanish law forbids it. -/
theorem foreign_law_opens_nothing : spanishLawAnswers .capacityAndOrgan = true ∧ mayIssue .limited .convertible = false := by decide

/-! ## Convertible bonds -/

/-- Proposal of an issue of convertible bonds. -/
structure ConvertibleIssue where
  /-- The meeting fixes the bases of the conversion. -/
  basesFixed : Bool
  /-- The meeting increases the capital as far as needed. -/
  capitalIncreased : Bool
  /-- Report of the directors, written before the call. -/
  directorsReport : Bool
  /-- Report of an auditor who is not that of the company, named by the register. -/
  expertReport : Bool
  /-- Longest time for the conversion fixed. -/
  lastDayFixed : Bool
  nominal : NatCents
  issuePrice : NatCents

/-- Whether the report of the expert can be missing. [RDLEG:2010:1 art. 510] «En las sociedades cotizadas, la emisión de obligaciones convertibles en acciones no exigirá los informes de experto independiente contemplados en el apartado 2 del artículo 414 y en la letra b) del apartado 2 del artículo 417 cuando esta no alcance el veinte por ciento del capital.»
    The company may still ask for the reports, «podrá, no obstante, obtener voluntariamente dichos informes», and the directors must show in theirs that conditions and ratio are reasonable.
    Reading adopted: `shares` is the capital into which the bonds can be converted. -/
def expertFree (listed : Bool) (shares capital : NatCents) : Bool := listed && decide (5 * shares < capital)

/-- Whether the issue meets the act. [RDLEG:2010:1 art. 414] «siempre que la junta general determine las bases y las modalidades de la conversión y acuerde aumentar el capital en la cuantía necesaria» «Los administradores deberán redactar con anterioridad a la convocatoria de la junta un informe que explique las bases y modalidades de la conversión, que deberá ser acompañado por otro de un auditor de cuentas, distinto al auditor de la sociedad, designado a tal efecto por el Registro Mercantil.»
    [RDLEG:2010:1 art. 415] «Las obligaciones convertibles no pueden emitirse por una cifra inferior a su valor nominal.»
    [RDLEG:2010:1 art. 418] «En cualquier caso, la junta general deberá señalar el plazo máximo para que pueda llevarse a efecto la conversión.» -/
def ConvertibleIssue.valid (c : ConvertibleIssue) (k : Kind) (expertFree : Bool) : Bool :=
  mayIssue k .convertible && c.basesFixed && c.capitalIncreased && c.directorsReport && (c.expertReport || expertFree) && c.lastDayFixed && decide (c.nominal ≤ c.issuePrice)

theorem no_convertible_below_nominal (c : ConvertibleIssue) (k : Kind) (e : Bool) (h : c.issuePrice < c.nominal) : c.valid k e = false := by
  have : ¬ c.nominal ≤ c.issuePrice := Nat.not_le.mpr h
  simp [ConvertibleIssue.valid, this]

/-- [RDLEG:2010:1 art. 415] «Las obligaciones convertibles no pueden ser convertidas en acciones cuando el valor nominal de aquéllas sea inferior al de éstas.» Nominal value of the bonds given and of the shares received. -/
def conversionAllowed (bondsNominal sharesNominal : NatCents) : Bool := decide (sharesNominal ≤ bondsNominal)

/-- The two bans together keep the capital covered: what was paid for the bonds is never less than the nominal value of the shares they become. -/
theorem capital_covered (c : ConvertibleIssue) (k : Kind) (e : Bool) (shares : NatCents) (h : c.valid k e = true) (g : conversionAllowed c.nominal shares = true) : shares ≤ c.issuePrice := by
  simp only [ConvertibleIssue.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [conversionAllowed, decide_eq_true_eq] at g
  exact Nat.le_trans g h.2

/-- Exclusion of the preference of the shareholders. [RDLEG:2010:1 art. 416] «Los accionistas de la sociedad tendrán derecho de suscripción preferente de las obligaciones convertibles.» The term and the transfer of the right follow arts. 304-306 (`CapitalChanges.preemptionTermAllowed`).
    [RDLEG:2010:1 art. 417] «Con los requisitos establecidos para la modificación de los estatutos sociales, la junta general, al decidir la emisión de obligaciones convertibles, podrá acordar la supresión total o parcial del derecho de preferencia de los socios en los casos en que el interés de la sociedad así lo exija.» «a) Que en el informe de los administradores se justifique detalladamente la propuesta.
    b) Que en el informe del experto independiente se contenga un juicio técnico sobre la razonabilidad de los datos contenidos en el informe de los administradores y sobre la idoneidad de la relación de conversión, y, en su caso, de sus fórmulas de ajuste, para compensar una eventual dilución de la participación económica de los accionistas. c) Que en la convocatoria de la junta se hayan hecho constar la propuesta de supresión del derecho de preferencia.» -/
def preferenceExcluded (byAmendmentRules justifiedByDirectors judgedByExpert expertFree inNotice : Bool) (companyInterest : Finding) : Option Bool :=
  if byAmendmentRules && justifiedByDirectors && (judgedByExpert || expertFree) && inNotice then companyInterest.decide true false else some false

/-- Power of the directors of a listed company to exclude the preference when the meeting lets them issue convertible bonds. [RDLEG:2010:1 art. 511] «cuando la junta general delegue en los administradores la facultad de emitir obligaciones convertibles, podrá atribuirles también la facultad de excluir el derecho de suscripción preferente en relación a las emisiones de obligaciones convertibles que sean objeto de delegación si el interés de la sociedad así lo exigiera.»
    «sumado al de las acciones emitidas por los administradores al amparo de la delegación prevista en el artículo 506, no podrá exceder del veinte por ciento del número de acciones integrantes del capital social en el momento de la autorización» «En el anuncio de convocatoria de la junta general en el que figure la propuesta de delegar en los administradores la facultad de emitir obligaciones convertibles también deberá constar expresamente la propuesta de exclusión del derecho de suscripción preferente.
    Desde la convocatoria de junta general se pondrá a disposición de los accionistas un informe de los administradores en el que se justifique la propuesta de exclusión.» The text speaks of listed companies only: `none` for others. -/
def delegatedExclusion (listed proposalInNotice reportAvailable : Bool) (sharesByConversion sharesByOtherDelegation sharesAtAuthorisation : Nat) (companyInterest : Finding) : Option Bool :=
  if !listed then none
  else if proposalInNotice && reportAvailable && decide (5 * (sharesByConversion + sharesByOtherDelegation) ≤ sharesAtAuthorisation) then companyInterest.decide true false
  else some false

/-- FINDING: at exactly one fifth of the capital the two rules for listed companies part. An issue that reaches twenty per cent needs the expert (art. 510: *no alcance*), while the directors may still exclude the preference (art. 511: *no podrá exceder*). -/
theorem exactly_one_fifth : expertFree true 20 100 = false ∧ delegatedExclusion true true true 20 0 100 .established = some true := by decide

/-- When the shares come for a request made in month `month` of `year`: first and last day of the issue, and the last day for the register. [RDLEG:2010:1 art. 418] «Salvo que la junta general hubiere establecido otro procedimiento al acordar la emisión, los obligacionistas podrán solicitar en cualquier momento la conversión. En este caso, dentro del primer mes de cada semestre los administradores emitirán las acciones que correspondan a los obligacionistas que hayan solicitado la conversión durante el semestre anterior e inscribirán durante el siguiente mes en el Registro Mercantil el aumento de capital correspondiente a las acciones emitidas.»
    Reading adopted: half-years of the calendar. -/
def conversionCalendar (requested : Date) : Date × Date × Date :=
  if requested.month ≤ 6 then (⟨requested.year, 7, 1⟩, ⟨requested.year, 7, 31⟩, ⟨requested.year, 8, 31⟩)
  else (⟨requested.year + 1, 1, 1⟩, ⟨requested.year + 1, 1, 31⟩, ⟨requested.year + 1, 2, daysInMonth (requested.year + 1) 2⟩)

/-- Who asks on 2 January waits for seven months, who asks on 30 June for one. -/
theorem conversion_waits : conversionCalendar ⟨2026, 1, 2⟩ = conversionCalendar ⟨2026, 6, 30⟩ ∧ (conversionCalendar ⟨2026, 7, 1⟩).1 = ⟨2027, 1, 1⟩ ∧ (conversionCalendar ⟨2027, 9, 1⟩).2.2 = ⟨2028, 2, 29⟩ := by decide

/-- Change of capital while bonds can still be converted. -/
inductive CapitalEvent where
  | increaseFromReserves
  | reductionForLosses
  /-- Repayment of contributions or release from the unpaid part. -/
  | reductionToMembers
  | other
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 418] «En tanto ésta sea posible, si se produce un aumento de capital con cargo a reservas o se reduce el capital por pérdidas, deberá modificarse la relación de cambio de las obligaciones por acciones, en proporción a la cuantía del aumento o de la reducción de forma que afecte de igual manera a los accionistas y a los obligacionistas.» -/
def ratioAdjusted (e : CapitalEvent) (conversionOpen : Bool) : Bool := conversionOpen && (decide (e = .increaseFromReserves) || decide (e = .reductionForLosses))

/-- Shares for one lot of bonds after the change: `shares * after / before`, rounded down. Reading adopted: the capital changes by the number of shares. If it changes by their nominal value the holder keeps his part with the same number, and it is the nominal value that moves. -/
def adjustedShares (shares capitalBefore capitalAfter : Nat) : Nat := shares * capitalAfter / capitalBefore

/-- The share of a bondholder in the capital stays what it was: the adjusted number is to the new capital as the old to the old. -/
theorem adjustment_neutral (shares before factor : Nat) (h : 0 < before) : adjustedShares shares before (before * factor) = shares * factor := by
  unfold adjustedShares
  rw [← Nat.mul_assoc, Nat.mul_right_comm]
  exact Nat.mul_div_cancel _ h

/-- `conversionOfferedBefore`: offered beforehand and with enough security, both. [RDLEG:2010:1 art. 418] «La junta general no podrá acordar la reducción de capital mediante restitución de sus aportaciones a los accionistas o condonación de los dividendos pasivos, en tanto existan obligaciones convertibles, a no ser que, con carácter previo y suficientes garantías, se ofrezca a los obligacionistas la posibilidad de realizar la conversión.» -/
def reductionAllowed (e : CapitalEvent) (convertibleOutstanding conversionOfferedBefore : Bool) : Bool :=
  decide (e ≠ .reductionToMembers) || !convertibleOutstanding || conversionOfferedBefore

/-! ## Reduction of capital and reserves -/

/-- Whether the syndicate must agree: the cover of the bonds, capital and reserves over the sum still to be repaid, falls below what it was at first. [RDLEG:2010:1 art. 411] «se precisará el consentimiento del sindicato de obligacionistas para reducir la cifra del capital social o el importe de las reservas, de modo que se disminuya la proporción inicial entre la suma de éstos y la cuantía de las obligaciones pendientes de amortizar»
    «El consentimiento del sindicato de obligacionistas no será necesario cuando simultáneamente se aumente el capital de la sociedad con cargo a las cuentas de regularización y actualización de balances o a las reservas.» -/
def syndicateMustAgree (s : Security) (fundsAtIssue bondsAtIssue fundsAfter bondsNow : NatCents) (increasedFromReservesAtOnce : Bool) : Bool :=
  !s.strong && !increasedFromReservesAtOnce && decide (fundsAfter * bondsAtIssue < fundsAtIssue * bondsNow)

/-- The measure is the first proportion, not the present one: repaying half of the bonds frees half of the capital and reserves. -/
theorem repayment_frees_funds (s : Security) (f b : NatCents) (i : Bool) : syndicateMustAgree s (2 * f) (2 * b) f b i = false := by
  have : f * (2 * b) = 2 * f * b := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  simp [syndicateMustAgree, this]

theorem reduction_example : syndicateMustAgree .otherOrNone 100 50 99 50 false = true ∧ syndicateMustAgree .mortgage 100 50 10 50 false = false ∧ syndicateMustAgree .nonPossessoryPledge 100 50 99 50 false = true := by decide

/-! ## Syndicate and commissioner -/

/-- Public offer of bonds. -/
structure Offer where
  /-- A public offer that needs a prospectus. -/
  prospectus : Bool
  /-- A public offer free from the prospectus only by letters b) or c) of art. 35.2 of the act on securities markets. -/
  exemptOnlyByLettersBOrC : Bool
  /-- Terms under Spanish law, or under that of a state outside both the Union and the OECD. -/
  spanishOrNonOecdLaw : Bool
  /-- Made in Spain, or admitted to a Spanish regulated market or multilateral trading facility. -/
  inSpainOrSpanishMarket : Bool

/-- Whether the chapter on the syndicate must be followed. [RDLEG:2010:1 art. 403] «En los supuestos que prevea la legislación especial aplicable a las emisiones de obligaciones u otros valores que reconozcan o creen deuda, será necesaria la constitución de una asociación de defensa o sindicato de obligacionistas y la designación, por la sociedad, de una persona que, con el nombre de comisario, concurra al otorgamiento del contrato de emisión en nombre de los futuros obligacionistas»
    [L:2023:6 art. 41] «será de aplicación a las emisiones de obligaciones u otros valores negociables que reconozcan o creen deuda y que tengan la condición de oferta pública de suscripción sujetas a la obligación de elaborar un folleto» «a) sus términos y condiciones estén regidos por el ordenamiento jurídico español o por el ordenamiento jurídico de un Estado que no sea miembro de la Unión Europea ni perteneciente a la Organización para la Cooperación y Desarrollo Económicos, y
    b) tengan lugar en territorio español o su admisión a negociación se produzca en un mercado regulado español o en un sistema multilateral de negociación establecido en España.» «resultará de aplicación a las ofertas públicas de obligaciones u otros valores negociables que reconozcan o creen deuda que se exceptúen de la obligación de publicar un folleto únicamente en virtud de lo previsto en las letras b) y c) del apartado segundo del artículo 35 de esta ley» -/
def syndicateCompulsory (o : Offer) : Bool := (o.prospectus && o.spanishOrNonOecdLaw && o.inSpainOrSpanishMarket) || o.exemptOnlyByLettersBOrC

/-- FINDING: arts. 403 and 407 do not fit. The first asks for syndicate and commissioner only where a special act says so; the second makes the commissioner sign the deed of every issue and the rules of the syndicate a part of every deed. A private issue that needs no syndicate has no complete deed without them. -/
theorem private_issue_needs_no_syndicate_but_a_commissioner :
    syndicateCompulsory ⟨false, false, true, true⟩ = false ∧ (∀ items, deedComplete true false false false false items = false) ∧ DeedItem.syndicateRules ∈ requiredDeedItems false := by
  refine ⟨by decide, fun _ => rfl, by decide⟩

/-- The syndicate exists only after the entry of the deed, and a holder belongs to it once he has his bond. [RDLEG:2010:1 art. 419] «El sindicato de obligacionistas quedará constituido, una vez que se inscriba la escritura de emisión, entre los adquirentes de las obligaciones a medida que vayan recibiendo los títulos o practicándose las anotaciones.»
    [RDLEG:2010:1 art. 409] «La suscripción de las obligaciones implica para cada obligacionista la ratificación plena del contrato de emisión y, en su caso, su adhesión al sindicato.» -/
def inSyndicate (deedRegistered bondReceived : Bool) : Bool := deedRegistered && bondReceived

/-- Greatest sum of the normal costs that the company bears in a year. [RDLEG:2010:1 art. 420] «Los gastos normales que ocasione el sostenimiento del sindicato correrán a cargo de la sociedad emisora, sin que en ningún caso puedan exceder del dos por ciento de los intereses anuales devengados por las obligaciones emitidas.» -/
def costsBorne (normalCosts yearlyInterest : NatCents) : NatCents := min normalCosts (applyBpsFloor yearlyInterest 200)

theorem costs_capped (c i : NatCents) : costsBorne c i ≤ applyBpsFloor i 200 := Nat.min_le_right _ _

/-- Bonds without interest leave the syndicate without money from the company. -/
theorem zero_coupon_pays_nothing (c : NatCents) : costsBorne c 0 = 0 := by simp [costsBorne, applyBpsFloor]

/-- Whether a person can be commissioner. [RDLEG:2010:1 art. 421] «la sociedad emisora procederá al nombramiento de comisario, que deberá ser persona física o jurídica con reconocida experiencia en materias jurídicas o económicas. La sociedad emisora fijará la retribución del comisario.» Later the assembly can replace him: [RDLEG:2010:1 art. 424] «destituir o nombrar al comisario» -/
def commissionerQualified (experience : Finding) : Option Bool := experience.decide true false

/-- What the commissioner can do. [RDLEG:2010:1 art. 421] «El comisario será el representante legal del sindicato de obligacionistas, así como el órgano de relación entre la sociedad y los obligacionistas. Como tal, podrá asistir, con voz y sin voto, a las deliberaciones de la junta general de la sociedad emisora, informar a ésta de los acuerdos del sindicato y requerir de la misma los informes que, a su juicio, o al de la asamblea de obligacionistas, interesen a éstos.»
    «El comisario presenciará los sorteos que hubieren de celebrarse» «y vigilará el reembolso del nominal y el pago de los intereses» «El comisario podrá ejercitar en nombre del sindicato las acciones que correspondan contra la sociedad emisora, contra los administradores o liquidadores y contra quienes hubieran garantizado la emisión.» -/
inductive Act where
  | speakInGeneralMeeting
  | voteInGeneralMeeting
  | askForReports
  | sueIssuerDirectorsGuarantors
  /-- Sell the thing pledged or mortgaged. -/
  | enforceRealSecurity
  | proposeSuspensionOfDirector
  deriving DecidableEq, Repr

/-- State of the payments. -/
structure Delay where
  interestSince : Option Date
  principalSince : Option Date

/-- More than six months late on `today`. -/
def late (since : Option Date) (today : Date) : Bool := match since with | none => false | some d => decide (civilExpiry d (.months 6) < today)

/-- [RDLEG:2010:1 art. 428] «Cuando la sociedad haya retrasado en más de seis meses el pago de los intereses vencidos o la amortización del principal, el comisario podrá proponer al consejo la suspensión de cualquiera de los administradores y convocar la junta general de accionistas, si aquéllos no lo hicieren cuando estimen que deben ser sustituidos.»
    [RDLEG:2010:1 art. 429] «Si la emisión se hubiera garantizado con hipoteca o con prenda y la sociedad hubiera demorado el pago de intereses por más de seis meses, el comisario, previo acuerdo de la asamblea general de obligacionistas, podrá ejecutar los bienes que constituyan la garantía para hacer pago del principal con los intereses vencidos.» -/
def commissionerMay (a : Act) (d : Delay) (today : Date) (mortgageOrPledge assemblyAgreed : Bool) : Bool :=
  match a with
  | .speakInGeneralMeeting | .askForReports | .sueIssuerDirectorsGuarantors => true
  | .voteInGeneralMeeting => false
  | .enforceRealSecurity => mortgageOrPledge && assemblyAgreed && late d.interestSince today
  | .proposeSuspensionOfDirector => late d.interestSince today || late d.principalSince today

/-- FINDING: art. 428 opens the remedy against the directors for late interest and late principal alike; art. 429 opens the enforcement of the security for late interest only. If the interest is paid and the capital is a year late, this article does not let the commissioner turn to the security; he is left with the actions of art. 421. -/
theorem late_principal_opens_no_enforcement (p : Date) (today : Date) (m a : Bool) :
    commissionerMay .enforceRealSecurity ⟨none, some p⟩ today m a = false ∧
    commissionerMay .proposeSuspensionOfDirector ⟨none, some ⟨2025, 1, 15⟩⟩ ⟨2026, 1, 15⟩ true true = true := by
  refine ⟨by simp [commissionerMay, late], by decide⟩

/-- [RDLEG:2010:1 art. 421] «El comisario responderá frente a los obligacionistas y, en su caso, frente a la sociedad de los daños que cause por los actos realizados en el desempeño de su cargo sin la diligencia profesional con que debe ejercerlo.» -/
def commissionerLiable (lackOfProfessionalCare : Finding) : Option Bool := lackOfProfessionalCare.decide true false

/-! ## Assembly of bondholders -/

/-- Whether the commissioner must call the assembly. [RDLEG:2010:1 art. 422] «La asamblea general de obligacionistas podrá ser convocada por los administradores de la sociedad o por el comisario. Éste, además, deberá convocarla siempre que lo soliciten obligacionistas que representen, por los menos, la vigésima parte de las obligaciones emitidas y no amortizadas.» -/
def mustCall (askedBy outstanding : Nat) : Bool := decide (0 < askedBy) && decide (outstanding ≤ 20 * askedBy)

/-- Who calls it if he does not: [RDLEG:2010:1 art. 422] «podrá realizarse la convocatoria, previa audiencia del comisario, por el Secretario judicial o por el Registrador mercantil del domicilio social» The clerk of the court has a month from the request and may name another commissioner.
    [L:2015:15 art. 131] «El Secretario judicial convocará la asamblea en el plazo de un mes desde que hubiera sido formulada la solicitud» «pudiendo designar un nuevo comisario en sustitución del que no hubiera cumplido con su obligación de convocar la asamblea»
    [L:2015:15 art. 130] «Para la actuación en este expediente será preceptiva la intervención de Abogado y Procurador.» -/
def clerkCallsBy (requested : Date) : Date := civilExpiry requested (.months 1)
/-- [RDLEG:2010:1 art. 422] «Contra el decreto o resolución por la que se acuerde la convocatoria de la asamblea general de obligacionistas no cabrá recurso alguno.» A refusal is not named. -/
def callOpenToAppeal : Bool := false

/-- [RDLEG:2010:1 art. 423] «La convocatoria de la asamblea general de obligacionistas se hará en la forma prevista en el reglamento del sindicato, que debe asegurar su conocimiento por los obligacionistas.» -/
def callInOrder (asInRules : Bool) (rulesEnsureKnowledge : Finding) : Option Bool := if asInRules then rulesEnsureKnowledge.decide true false else some false

/-- Who comes for a bondholder. [RDLEG:2010:1 art. 424-bis] «Los obligacionistas podrán asistir personalmente o hacerse representar por medio de otro obligacionista. En ningún caso podrán hacerse representar por los administradores de la sociedad, aunque sean obligacionistas.» «El comisario deberá asistir a la asamblea general de obligacionistas, aunque no la hubiera convocado.» -/
def proxyAllowed (isBondholder isDirectorOfIssuer : Bool) : Bool := isBondholder && !isDirectorOfIssuer

/-- A lawyer or relative who holds no bond cannot come for a bondholder; a director cannot even if he holds some. -/
theorem outsiders_and_directors_out (d b : Bool) : proxyAllowed false d = false ∧ proxyAllowed b true = false := by simp [proxyAllowed]

/-- Votes, counted in cents of nominal value not yet repaid. [RDLEG:2010:1 art. 424-ter] «Cada obligación conferirá al obligacionista un derecho de voto proporcional al valor nominal no amortizado de las obligaciones de que sea titular.» -/
def votesOf (bonds nominalOfEach repaidOnEach : Nat) : Nat := bonds * (nominalOfEach - repaidOnEach)

/-- Repayment in equal parts to all changes nobody's weight in the vote. -/
theorem equal_repayment_keeps_weights (a b n r : Nat) : votesOf a n r * b = votesOf b n r * a := by
  unfold votesOf; rw [Nat.mul_right_comm, Nat.mul_right_comm b, Nat.mul_comm a b]

/-- What the assembly decides on. [RDLEG:2010:1 art. 424] «se presume facultada para acordar lo necesario a la mejor defensa de los legítimos intereses de los obligacionistas frente a la sociedad emisora, modificar, de acuerdo con la misma, las garantías establecidas, destituir o nombrar al comisario, ejercer, cuando proceda, las acciones judiciales correspondientes y aprobar los gastos ocasionados por la defensa de los intereses comunes» -/
inductive Matter where
  /-- Term or conditions of the repayment of the nominal value. -/
  | repaymentOfNominal
  | conversion
  | exchange
  /-- Rate or dates of the interest. -/
  | interest
  | securities
  | commissioner
  | courtAction
  | costs
  deriving DecidableEq, Repr

def Matter.reserved : Matter → Bool
  | .repaymentOfNominal | .conversion | .exchange => true
  | _ => false

/-- [RDLEG:2010:1 art. 425] «Los acuerdos se adoptarán por mayoría absoluta de los votos emitidos. Por excepción, las modificaciones del plazo o de las condiciones del reembolso del valor nominal, de la conversión o del canje requerirán el voto favorable de las dos terceras partes de las obligaciones en circulación.» Reading adopted: a change of the interest alone is no change of the repayment of the nominal value.
    All three numbers in the same measure (`votesOf`). The text measures the first majority in votes cast and the second in bonds in circulation, whether they vote or not. -/
def assemblyAdopts (m : Matter) (inFavour votesCast outstanding : Nat) : Bool :=
  if m.reserved then decide (2 * outstanding ≤ 3 * inFavour) else decide (votesCast < 2 * inFavour)

/-- No quorum is asked: a single bond out of a thousand, alone in the assembly, can give up the security, but nothing less than 667 can put off the repayment. -/
theorem no_quorum_for_the_rest (m : Matter) :
    (m.reserved = false → assemblyAdopts m 1 1 1000 = true) ∧ (m.reserved = true → assemblyAdopts m 666 666 1000 = false ∧ assemblyAdopts m 667 1000 1000 = true) := by
  cases m <;> decide

theorem reserved_is_harder (m m' : Matter) (f v o : Nat) (hm : m.reserved = true) (hm' : m'.reserved = false) (h : v ≤ o) (p : 0 < o) (a : assemblyAdopts m f v o = true) : assemblyAdopts m' f v o = true := by
  simp only [assemblyAdopts, hm, ↓reduceIte, decide_eq_true_eq] at a
  simp only [assemblyAdopts, hm', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  omega

/-- [RDLEG:2010:1 art. 425] «Los acuerdos adoptados por la asamblea general de obligacionistas vincularán a todos los obligacionistas, incluso a los no asistentes y a los disidentes.» -/
def bound (_attended _votedAgainst : Bool) : Bool := true

/-- Whether one bondholder may act alone. [RDLEG:2010:1 art. 426] «Las acciones judiciales o extrajudiciales que correspondan a los obligacionistas podrán ser ejercitadas individual o separadamente cuando no contradigan los acuerdos del sindicato, dentro de su competencia y sean compatibles con las facultades que al mismo se hubiesen conferido.» -/
def mayActAlone (contradictsResolution compatibleWithPowersOfSyndicate : Bool) : Bool := !contradictsResolution && compatibleWithPowersOfSyndicate

/-- Last day to challenge a resolution of the assembly, `none`: never lost. [RDLEG:2010:1 art. 427] «Los acuerdos de la asamblea general de obligacionistas podrán ser impugnados por los obligacionistas conforme a lo dispuesto en esta Ley, para la impugnación de los acuerdos sociales.» Whether the three months of listed companies hold for bondholders too is not said; `threeMonths` is an input. How large a part a bondholder must hold is not said either. -/
def challengeUntil (a : Resolutions.Adopted) (threeMonths againstPublicOrder : Bool) : Option Date := Resolutions.challengeUntil a threeMonths againstPublicOrder

/-! ## Repayment -/

/-- Ways to take bonds back. [RDLEG:2010:1 art. 430] «La sociedad podrá rescatar las obligaciones emitidas: a) Por amortización o por pago anticipado, de acuerdo con las condiciones de la escritura de emisión. b) Como consecuencia de los convenios celebrados entre la sociedad y el sindicato de obligacionistas. c) Por adquisición en bolsa, al efecto de amortizarlas. d) Por conversión en acciones, de acuerdo con los titulares.» -/
inductive Redemption where
  | asInDeed (deedAllows : Bool)
  | agreementWithSyndicate (agreed : Bool)
  | boughtOnExchange (toCancel : Bool)
  | conversion (holdersAgree : Bool)
  deriving DecidableEq, Repr

def Redemption.allowed : Redemption → Bool
  | .asInDeed a | .agreementWithSyndicate a | .boughtOnExchange a | .conversion a => a

/-- Early repayment at will, which the deed does not foresee, is no way: it needs the syndicate. -/
theorem no_call_without_clause : (Redemption.asInDeed false).allowed = false ∧ (Redemption.agreementWithSyndicate true).allowed = true := ⟨rfl, rfl⟩

/-- What is due at the end. [RDLEG:2010:1 art. 432] «La sociedad deberá satisfacer el importe de las obligaciones en el plazo convenido, con las primas, lotes y ventajas que en la escritura de emisión se hubiesen fijado.» -/
def dueAtMaturity (nominal premiumsAndLots : NatCents) : NatCents := nominal + premiumsAndLots

/-- Whether the creditors may claim repayment at once. [RDLEG:2010:1 art. 432] «Igualmente estará obligada a celebrar los sorteos periódicos en los términos y forma previstos por el cuadro de amortización, con intervención del comisario y siempre en presencia de notario, que levantará el acta correspondiente. La falta de cumplimiento de esta obligación autorizará a los acreedores para reclamar el reembolso anticipado de las obligaciones.» Reading adopted: a draw without commissioner or notary counts as none. -/
def earlyRepaymentByMissedDraw (drawDue held withCommissioner withNotary : Bool) : Bool := drawDue && !(held && withCommissioner && withNotary)

/-- Interest paid on bonds already redeemed. [RDLEG:2010:1 art. 431] «Los intereses de las obligaciones amortizadas que el obligacionista cobre de buena fe no podrán ser objeto de repetición por la sociedad emisora.» Bad faith is outside the article: `none`. -/
def interestReclaimable (goodFaith : Finding) : Option Bool := if goodFaith = .established then some false else none

/-- Whether the securities can be cancelled. [RDLEG:2010:1 art. 433] «Para cancelar total o parcialmente las garantías de la emisión, si las obligaciones se hallan representadas por medio de títulos, será necesario presentar y estampillar aquellos o inutilizarlos, sustituyéndolos por otros, de acuerdo con lo establecido para la sustitución de los títulos en el artículo 117, cuando subsista el crédito sin la garantía. Si se hallan representadas por medio de anotaciones en cuenta será preciso devolver los certificados expedidos por las entidades encargadas de los registros contables de anotaciones en cuenta y practicar el consiguiente asiento de modificación en el correspondiente registro.»
    «Exceptúase el caso de que el rescate hubiera sido realizado como consecuencia de los convenios celebrados entre la sociedad y el sindicato de obligacionistas, si el acuerdo de cancelación hubiera sido válidamente adoptado por mayoría y el sindicato no pudiera presentar todos los títulos.» -/
def cancellationOfSecurities (formalitiesForAllBonds redeemedByAgreement cancellationValidlyVoted papersMissing : Bool) : Bool :=
  formalitiesForAllBonds || (redeemedByAgreement && cancellationValidlyVoted && papersMissing)

/-- When old papers are replaced (art. 433 sends here): time to bring them, not under a month, and the time after which those deposited for unknown holders can be sold.
    [RDLEG:2010:1 art. 117] «Ese plazo no podrá ser inferior a un mes.» «Transcurridos tres años desde el día de la constitución del depósito, los títulos emitidos en lugar de los anulados podrán ser vendidos por la sociedad por cuenta y riesgo de los interesados» -/
def exchangeTermAllowed (published ends : Date) : Bool := decide (civilExpiry published (.months 1) ≤ ends)
def unclaimedSaleAllowed (deposited today : Date) : Bool := decide (civilExpiry deposited (.years 3) < today)

end SpanishLaw.Business.BondIssues
