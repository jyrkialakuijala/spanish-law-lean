import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Companies owned by their workers (*sociedades laborales*)

S.A. or S.L. with the qualification of *laboral*; what this act does not say is in the modules on companies.

COVERS L:2015:44 1-20
LEFT OUT L:2015:44 2, 3, 4: qualification, name and registers
LEFT OUT L:2015:44 7, 10: value of the shares, succession by death
LEFT OUT L:2015:44 11, 13, 17: issue of shares by classes, directors, tax benefits
LEFT OUT L:2015:44 18, 19, 20: companies with participation of workers, principles without duties
-/

namespace SpanishLaw.Business.WorkerCompanies

open SpanishLaw.Core

/-! ## Conditions of the qualification -/

inductive Holder where
  /-- Works for pay under a contract without term. -/
  | worker
  | other
  /-- Public body, non-profit body or body of the social economy. -/
  | publicOrSocial
  /-- Own shares of the company. -/
  | company
  deriving DecidableEq, Repr

structure Share where
  holder : Holder
  capital : NatCents
  deriving DecidableEq, Repr

/-- Capital, with or without own shares. [L:2015:44 art. 12] «no computarán a los efectos de determinar si se cumple el requisito del artículo 1.2.a) de la presente ley» -/
def total (s : List Share) : NatCents := (s.map Share.capital).sum
def workersCapital (s : List Share) : NatCents := ((s.filter (fun x => decide (x.holder = .worker))).map Share.capital).sum

/-- [L:2015:44 art. 1] «Que al menos la mayoría del capital social sea propiedad de trabajadores que presten en ellas servicios retribuidos de forma personal y directa, en virtud de una relación laboral por tiempo indefinido.» -/
def workersMajority (s : List Share) : Bool := decide (total (s.filter (fun x => decide (x.holder ≠ .company))) < 2 * workersCapital s)

/-- Limit of one member. [L:2015:44 art. 1] «Que ninguno de los socios sea titular de acciones o participaciones sociales que representen más de la tercera parte del capital social, salvo que: La sociedad laboral se constituya inicialmente por dos socios trabajadores» «en cuyo caso la participación podrá superar dicho límite, sin alcanzar el cincuenta por ciento del capital social» -/
def Share.withinLimit (x : Share) (all : NatCents) : Bool :=
  match x.holder with
  | .publicOrSocial => decide (2 * x.capital < all)
  | .company => true
  | _ => decide (3 * x.capital ≤ all)

/-- [L:2015:44 art. 1] «La sociedad laboral se constituya inicialmente por dos socios trabajadores con contrato por tiempo indefinido, en la que tanto el capital social como los derechos de voto estarán distribuidos al cincuenta por ciento, con la obligación de que en el plazo máximo de 36 meses se ajusten al límite establecido en este apartado.» Companies formed from 2017 to 2019 had 24 months more (RDL 8/2021 art. 11); not modelled, these terms have all run out. -/
def twoFoundersException (s : List Share) (formed today : Date) : Bool :=
  match s with
  | [a, b] => decide (a.holder = .worker) && decide (b.holder = .worker) && decide (a.capital = b.capital) && decide (today ≤ civilExpiry formed (.months 36))
  | _ => false

/-- Hours in a year of workers without term who are not members, against those of the members who work. Hours of workers with a disability of 33 per cent or more are not counted among the first. [L:2015:44 art. 1] «no sea superior al cuarenta y nueve por ciento del cómputo global de horas-año trabajadas en la sociedad laboral por el conjunto de los socios trabajadores» -/
def hoursWithinLimit (nonMembers members : Nat) : Bool := decide (100 * nonMembers ≤ 49 * members)

def qualifies (s : List Share) (nonMemberHours memberHours : Nat) (formed today : Date) : Bool :=
  workersMajority s && (s.all (fun x => x.withinLimit (total s)) || twoFoundersException s formed today) && hoursWithinLimit nonMemberHours memberHours

theorem Share.third (x : Share) (all : NatCents) (n : x.holder ≠ .publicOrSocial ∧ x.holder ≠ .company) (h : x.withinLimit all = true) : 3 * x.capital ≤ all := by
  cases x with
  | mk ho c => cases ho <;> simp_all [Share.withinLimit]

/-- Two workers can begin, but not go on, alone: with the ordinary limit there must be a third member. -/
theorem at_least_three_members (s : List Share) (hn : ∀ x ∈ s, x.holder ≠ .publicOrSocial ∧ x.holder ≠ .company) (h : ∀ x ∈ s, x.withinLimit (total s) = true) (p : 0 < total s) : 3 ≤ s.length := by
  match s with
  | [] => simp [total] at p
  | [a] =>
      have h1 := a.third _ (hn a (by simp)) (h a (by simp))
      simp only [total, List.map, List.sum_cons, List.sum_nil] at h1 p; unfold NatCents at *; omega
  | [a, b] =>
      have h1 := a.third _ (hn a (by simp)) (h a (by simp))
      have h2 := b.third _ (hn b (by simp)) (h b (by simp))
      simp only [total, List.map, List.sum_cons, List.sum_nil] at h1 h2 p; unfold NatCents at *; omega
  | _ :: _ :: _ :: _ => simp

theorem qualification_example :
    let two := [Share.mk .worker (euros 1500), ⟨.worker, euros 1500⟩]
    qualifies two 0 3600 ⟨2026, 1, 15⟩ ⟨2029, 1, 15⟩ = true ∧ qualifies two 0 3600 ⟨2026, 1, 15⟩ ⟨2029, 1, 16⟩ = false ∧
    qualifies [⟨.worker, euros 1000⟩, ⟨.worker, euros 1000⟩, ⟨.other, euros 1000⟩] 2000 3600 ⟨2026, 1, 15⟩ ⟨2026, 2, 1⟩ = false ∧
    qualifies [⟨.worker, euros 1000⟩, ⟨.worker, euros 1000⟩, ⟨.other, euros 1000⟩] 1764 3600 ⟨2026, 1, 15⟩ ⟨2026, 2, 1⟩ = true ∧
    qualifies [⟨.worker, euros 510⟩, ⟨.worker, euros 510⟩, ⟨.publicOrSocial, euros 980⟩] 0 3600 ⟨2026, 1, 15⟩ ⟨2026, 2, 1⟩ = true := by decide

/-- Which limit was overstepped later. -/
inductive Excess where
  | capital
  | hours
  /-- Workers taken over with a business. -/
  | hoursByTakeover
  deriving DecidableEq, Repr

/-- Months to come back within the limits; for hours the register can add up to two extensions of twelve months. [L:2015:44 art. 1] «en el plazo de dieciocho meses a contar desde el primer incumplimiento» «en el plazo máximo de doce meses» «hasta dos prórrogas, por un plazo máximo de doce meses cada una» «El plazo de adaptación en los casos de subrogación legal o convencional de trabajadores será de treinta y seis meses, pudiendo solicitarse igualmente las prórrogas previstas» -/
def monthsToAdapt (e : Excess) (extensions : Nat) : Nat :=
  match e with
  | .capital => 18
  | .hours => 12 + 12 * min extensions 2
  | .hoursByTakeover => 36 + 12 * min extensions 2

/-- [L:2015:44 art. 15] «cuando no se haya comunicado conforme al apartado 3 del artículo 1, o en el caso de comunicación cuando hayan transcurrido los plazos de adaptación previstos en dicho artículo» «La falta de dotación, la dotación insuficiente o la aplicación indebida de la reserva especial.» «La sociedad también perderá la calificación de laboral por acuerdo de la Junta General, adoptado con los requisitos y las mayorías establecidas para la modificación de los estatutos.» «sin perjuicio de las excepciones previstas en el mismo»
    The excess must be told to the register within a month. The company loses the qualification only by a decision of the authority after a procedure; this says whether there is ground for it. An extension needs proof of progress. -/
def groundForLoss (e : Excess) (since : Date) (told : Option Date) (extensions : Nat) (today : Date) : Bool :=
  (match told with | none => decide (civilExpiry since (.months 1) < today) | some t => decide (civilExpiry since (.months 1) < t)) || decide (civilExpiry since (.months (monthsToAdapt e extensions)) < today)

/-- Silence costs seventeen of the eighteen months. -/
theorem tell_the_register :
    groundForLoss .capital ⟨2026, 1, 10⟩ none 0 ⟨2026, 2, 11⟩ = true ∧ groundForLoss .capital ⟨2026, 1, 10⟩ (some ⟨2026, 2, 10⟩) 0 ⟨2027, 7, 10⟩ = false ∧ groundForLoss .capital ⟨2026, 1, 10⟩ (some ⟨2026, 2, 10⟩) 0 ⟨2027, 7, 11⟩ = true := by decide

/-- [L:2015:44 art. 5] «sin que sea válida la creación de acciones o participaciones privadas del derecho de voto» «La primera clase se denominará “clase laboral” y la segunda “clase general”. La sociedad laboral podrá ser titular de acciones y participaciones de ambas clases.» So for own shares `none`: either class. -/
def classOf (h : Holder) : Option String :=
  match h with
  | .worker => some "laboral"
  | .company => none
  | .other | .publicOrSocial => some "general"
def nonVotingSharesAllowed : Bool := false

/-! ## Transfer -/

/-- Who asks to buy shares offered to others than workers without term. Order of preference. [L:2015:44 art. 6] «1.º Trabajadores indefinidos no socios, en relación directa a su antigüedad en la empresa. 2.º Socios trabajadores, en relación inversa al número de acciones o participaciones que posean. 3.º Socios de la clase general, a prorrata de su participación en el capital social. 4.º Sociedad.» «se seguirá sin perjuicio de lo establecido en el apartado tres de este artículo» -/
inductive Buyer where
  | workerNotMember
  | workerMember
  | generalMember
  | company
  deriving DecidableEq, Repr

def Buyer.rank : Buyer → Nat
  | .workerNotMember => 1
  | .workerMember => 2
  | .generalMember => 3
  | .company => 4

/-- [L:2015:44 art. 6] «Las acciones y participaciones, salvo previsión estatutaria en contra, podrán transmitirse libremente a los socios trabajadores y trabajadores no socios con contrato por tiempo indefinido.» -/
def freeTransfer (acquirerIsPermanentWorker statutesAgainst : Bool) : Bool := acquirerIsPermanentWorker && !statutesAgainst

/-- Latest day on which the seller hears who buys: ten days to pass the offer on, twenty to answer, ten to tell. [L:2015:44 art. 6] «en el plazo máximo de diez días» «en un plazo máximo de 20 días contados desde que les fue notificada la transmisión proyectada» «los administradores dispondrán de 10 días para comunicar al vendedor la identidad del o de los adquirentes» «Si el socio no procediera a la transmisión de las mismas en el plazo de dos meses, deberá iniciar de nuevo los trámites» -/
def sellerKnowsBy (offered : Date) : Date := ((offered.addDays 10).addDays 20).addDays 10
def freeSaleUntil (freeSince : Date) : Date := civilExpiry freeSince (.months 2)

/-- Consent of the company. [L:2015:44 art. 6] «quedará sometida al consentimiento de la sociedad si con la misma se pueden superar los límites previstos en el artículo 1 de esta ley» «sólo podrá denegarse si se propone, por parte de dicho órgano, la identidad de una o varias personas que adquieran las acciones o participaciones que sobrepasen los límites» Within a month. -/
def refusalValid (limitsAtRisk otherBuyerNamed : Bool) : Bool := limitsAtRisk && otherBuyerNamed

/-- Clause that forbids the transfer. [L:2015:44 art. 8] «Solo serán válidas las cláusulas que prohíban la transmisión voluntaria de las acciones o participaciones sociales por actos “inter vivos” si los estatutos reconocen al socio el derecho a separarse de la sociedad en cualquier momento. La incorporación de estas cláusulas a los estatutos sociales exigirá el consentimiento de todos los socios.» «No obstante lo establecido en el apartado anterior, los estatutos podrán impedir la transmisión voluntaria de las acciones o participaciones por actos “inter vivos”, o el
    ejercicio del derecho de separación, durante un período de tiempo no superior a cinco años a contar desde la constitución de la sociedad» For shares of an increase the five years run from the deed of its execution. -/
def prohibitionValid (exitAtAnyTime allConsented : Bool) (monthsFromFormation : Option Nat) : Bool :=
  (exitAtAnyTime && allConsented) || (match monthsFromFormation with | none => false | some m => decide (m ≤ 60))

/-- End of the employment of a member. [L:2015:44 art. 9] «éste habrá de ofrecer la adquisición de sus acciones o participaciones en el plazo de un mes desde la firmeza de la extinción de la relación laboral» «y si nadie ejercita su derecho de adquisición, conservará la cualidad de socio, si bien las acciones o participaciones que no haya transmitido pasarán a ser de la clase general» Statutes may have other rules for retirement and incapacity. -/
inductive AfterJob where
  | sold
  | memberOfGeneralClass
  deriving DecidableEq, Repr

def offerBy (final : Date) : Date := civilExpiry final (.months 1)
def afterJob (someoneBuys : Bool) : AfterJob := if someoneBuys then .sold else .memberOfGeneralClass

/-! ## Own shares and special reserve -/

/-- Whether own shares must be cancelled. [L:2015:44 art. 12] «en el plazo máximo de tres años a contar desde la fecha de su adquisición» «deberán ser amortizadas mediante reducción del capital social, salvo que en su conjunto las acciones o participaciones propias no excedan del veinte por ciento del capital social» -/
def mustCancel (acquired today : Date) (own capital : NatCents) : Bool := decide (civilExpiry acquired (.years 3) < today) && decide (capital < 5 * own)

/-- Loans and guarantees to workers without term who are not members, for buying shares of the company. [L:2015:44 art. 12] «podrán anticipar fondos, conceder créditos o préstamos, prestar garantías o facilitar asistencia financiera para la adquisición de sus propias acciones o participaciones por los trabajadores de la sociedad con contrato por tiempo indefinido que no sean socios» An exception for the S.L., to which art. 143 of the companies act forbids all such help (`OwnShares.limitedMayHelp`). -/
def mayFinancePurchase (buyerIsPermanentWorker buyerIsMember : Bool) : Bool := buyerIsPermanentWorker && !buyerIsMember

/-- [L:2015:44 art. 14] «Además de las reservas legales o estatutarias que procedan, las sociedades laborales están obligadas a constituir una reserva especial que se dotará con el diez por ciento del beneficio líquido de cada ejercicio, hasta que alcance al menos una cifra superior al doble del capital social.» For losses that no other free reserve covers, and to buy own shares for the workers. -/
def specialReserveDue (capital reserve profit : NatCents) : NatCents := if reserve ≤ 2 * capital then (profit + 9) / 10 else 0

/-- The reserve must reach a sum *above* twice the capital: at exactly twice the duty goes on, and since each year asks for a tenth of the whole profit, not only for what is missing, a company one cent short puts in the full tenth. -/
theorem double_is_not_enough : specialReserveDue (euros 3000) (euros 6000) (euros 50000) = euros 5000 ∧ specialReserveDue (euros 3000) (euros 6000 + 1) (euros 50000) = 0 := by decide

/-- Together with the legal reserve of art. 274 of the companies act a fifth of the profit is tied up until the legal reserve is full, a tenth from then until the special one is. An S.L. below 3 000 euros of capital sets aside more (`AnnualAccounts.toReserveOfLimited`). -/
def tiedUp (capital legal special profit : NatCents) : NatCents := min ((profit + 9) / 10) ((capital + 4) / 5 - legal) + specialReserveDue capital special profit

theorem tied_up_example : tiedUp (euros 60000) 0 0 (euros 50000) = euros 10000 ∧ tiedUp (euros 60000) (euros 12000) (euros 30000) (euros 50000) = euros 5000 ∧ tiedUp (euros 60000) (euros 12000) (euros 120001) (euros 50000) = 0 := by decide

/-! ## Withdrawal and exclusion -/

/-- Who may leave when the qualification is lost. [L:2015:44 art. 16] «La pérdida de la calificación de la sociedad como laboral podrá ser causa legal de separación por parte del socio. Si la descalificación fuera consecuencia de un acuerdo adoptado en Junta General, el derecho de separación corresponderá a los socios que no votaron a favor del acuerdo.» -/
def mayLeaveOnLoss (byResolution votedInFavour : Bool) : Bool := !byResolution || !votedInFavour

/-- [L:2015:44 art. 16] «El derecho de separación en caso de falta de distribución de dividendos previsto en el artículo 348 bis» «no será de aplicación a los socios trabajadores de la sociedad laboral» Members of the general class keep it (`Withdrawal.mayWithdrawForDividends`). -/
def dividendExitAvailable (h : Holder) : Bool := decide (h ≠ .worker)

/-- [L:2015:44 art. 16] «podrá excluir al socio que incumpla las obligaciones previstas en esta ley en materia de transmisión de acciones y participaciones, o realice actividades perjudiciales para los intereses de la sociedad y por las que hubiera sido condenado por sentencia firme a indemnizar» -/
def exclusionGround (breachedTransferDuties harmfulActs finalJudgmentToPay : Bool) : Bool := breachedTransferDuties || (harmfulActs && finalJudgmentToPay)

/-- [L:2015:44 art. 16] «En el plazo máximo de cuatro meses a partir de la recepción del escrito por el que el socio comunica que ejercita su derecho de separación» or of the resolution or judgment of exclusion. -/
def valuePaidBy (letterReceived : Date) : Date := civilExpiry letterReceived (.months 4)

theorem worker_waits_for_dividends : dividendExitAvailable .worker = false ∧ dividendExitAvailable .other = true := by decide

end SpanishLaw.Business.WorkerCompanies
