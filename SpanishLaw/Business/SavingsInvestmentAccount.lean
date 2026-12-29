import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# The savings and investment account "Financia Europa"

The rules stand in the statute since 8 October 2026, but no account may be offered or signed before a ministerial order is in force. Then: one account a person, 150 000 euros,
eligible assets, idle cash, loss of eligibility, moving the account; the second kind of account for the price of a home sold to a public body.

COVERS L:2023:6 341-356, da-10
COVERS L:2006:35 da-65, da-66
COVERS RDL:2026:29 df-11
LEFT OUT L:2023:6 342: definitions without a rule
LEFT OUT L:2023:6 345: details for a decree
LEFT OUT L:2023:6 352, 353, 355: the special rule for index funds, application papers for the register
LEFT OUT RDL:2026:29 df-11: housing and mortgage rules, the insurance product of the same name
LEFT OUT L:2006:35 95-ter, da-65, da-66: taxation of the account, conditions of the exemption; see `Tax/SavingsIncome`
-/

namespace SpanishLaw.Business.SavingsInvestmentAccount

open SpanishLaw.Core

/-! ## The start -/

/-- State of the measures on which the start hangs. The dates were not known when this was written (December 2026): none of the orders is in the store. -/
structure Preconditions where
  /-- Entry into force of the ministerial order on the information for the tax authority (article 95 ter.10 of the income tax act). -/
  informationOrder : Option Date
  /-- Entry into force of the ministerial order on moving accounts (article 347). -/
  movingOrder : Option Date
  /-- Opening of the register of eligible funds. -/
  registerOpen : Option Date
  deriving DecidableEq, Repr

/-- In force on a day. -/
def reached (d : Option Date) (today : Date) : Bool := match d with
  | some x => decide (x ≤ today)
  | none => false

/-- [RDL:2026:29 art. df-11] «La Cuenta de Ahorro e Inversión Financia Europa no podrá ser objeto de comercialización ni de contratación hasta la entrada en vigor de la orden ministerial» -/
def mayOfferOrSign (p : Preconditions) (today : Date) : Bool := reached p.informationOrder today

/-- [RDL:2026:29 art. df-11] «No podrán efectuarse movilizaciones de Cuentas de Ahorro e Inversión Financia Europa entre entidades proveedoras hasta la entrada en vigor de la orden ministerial» -/
def mayMoveBetweenProviders (p : Preconditions) (today : Date) : Bool := reached p.movingOrder today

/-- Funds come in only once the register works and holds them. [RDL:2026:29 art. df-11] «que únicamente podrán incluirse una vez hayan sido inscritas en dicho Registro» -/
def fundMayEnter (p : Preconditions) (today : Date) (fundRegistered : Bool) : Bool := mayOfferOrSign p today && reached p.registerOpen today && fundRegistered

/-! ## Provider and contract -/

inductive Provider where
  | bankWithInvestmentServices
  /-- *Sociedad de valores* or *agencia de valores*. -/
  | securitiesFirm
  /-- Branch in Spain of a foreign bank or securities firm. -/
  | branchInSpain
  /-- Portfolio management company, financial advice firm, fund manager, foreign firm without a branch. -/
  | other
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 343] «las empresas de servicios de inversión a que se refieren las letras a) y b) del artículo 128.1» [L:2023:6 art. 343] «que actúen en España a través de sucursal» -/
def Provider.allowed : Provider → Bool
  | .other => false
  | _ => true

/-- The two kinds of account. -/
inductive AccountKind where
  | ordinary
  /-- *Cuenta … Reinversión*, only for the price of a home sold to a public housing body. [L:2006:35 art. da-66] «que se destinen exclusivamente a la reinversión de cantidades procedentes de la transmisión de viviendas» -/
  | reinvestment
  deriving DecidableEq, Repr

/-- A holder at the opening. -/
structure Opening where
  kind : AccountKind
  naturalPerson : Bool
  /-- Taxpayer of the Spanish personal income tax. -/
  incomeTaxpayer : Bool
  /-- Another account of the same kind; one of each kind may stand side by side: [L:2006:35 art. da-66] «Esta titularidad será compatible con la de una Cuenta de Ahorro e Inversión Financia Europa que no tenga la consideración de» -/
  hasAnotherOfKind : Bool
  /-- Signed declaration that there is no other account (reading adopted for who has one of the other kind: no other of the same kind), asked beforehand. -/
  declarationBefore : Bool
  /-- Written contract, on paper or electronic. -/
  writtenContract : Bool
  /-- One account only, limit, eligible assets, tax reference, guarantee if any: said expressly and prominently. -/
  prominentStatements : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 342] «persona física contribuyente por el Impuesto sobre la Renta de las Personas Físicas» [L:2023:6 art. 341] «únicamente podrá ser titular, de forma simultánea, de una Cuenta» [L:2023:6 art. 345] «requerirá la celebración de un contrato escrito, en soporte papel o electrónico» [L:2023:6 art. 345] «con carácter previo a la apertura» [L:2023:6 art. 345] «de forma expresa y destacada» -/
def openingLawful (p : Preconditions) (today : Date) (v : Provider) (o : Opening) : Bool :=
  mayOfferOrSign p today && v.allowed && o.naturalPerson && o.incomeTaxpayer && !o.hasAnotherOfKind && o.declarationBefore && o.writtenContract && o.prominentStatements

/-- [L:2023:6 art. 346] «no podrán conceder créditos o préstamos a los titulares para realizar operaciones con valores dentro de la cuenta» -/
def creditForAccountLawful : Bool := false

/-- The usual tests stay due. [L:2023:6 art. 346] «realizarán las evaluaciones de idoneidad y conveniencia» See `SuitabilityAppropriateness`. -/
def conductRulesApply : Bool := true

/-! ## Contributions and cash -/

/-- Greatest sum of contributions not yet recovered. [L:2023:6 art. 350] «no podrán exceder de 150.000 euros en total» [L:2023:6 art. da-10] «se ampliará hasta 800.000 euros en los supuestos de reinversión de los importes procedentes de la transmisión de vivienda» -/
def contributionLimit : AccountKind → NatCents
  | .ordinary => euros 150000
  | .reinvestment => euros 800000

/-- A contribution comes in cash from the holder's own linked account, within the limit. [L:2023:6 art. 350] «exclusivamente desde la cuenta de contrapartida» [L:2023:6 art. 350] «Las entidades proveedoras no podrán aceptar aportaciones que excedan del límite» -/
def contributionLawful (outstanding new : NatCents) (cashFromLinkedAccount : Bool) : Bool := cashFromLinkedAccount && decide (outstanding + new ≤ contributionLimit .ordinary)

/-- A contribution to the account for reinvestment: only the price of the home, in time, and here every contribution ever made counts (`everPaid`), also what was taken out again. [L:2006:35 art. da-66] «Las disposiciones totales o parciales no minorarán el importe acumulado de las aportaciones a efectos de este límite» [L:2006:35 art. da-66] «deberán efectuarse dentro del plazo de reinversión que resulte aplicable» -/
def reinvestmentLawful (everPaid new : NatCents) (priceOfHome inTime cashFromLinkedAccount : Bool) : Bool :=
  priceOfHome && inTime && cashFromLinkedAccount && decide (everPaid + new ≤ contributionLimit .reinvestment)

/-- Last day to pay the price in: six months from the sale, or from the start of the order if it was not yet in force at the sale. `none`: the order is still missing. [L:2006:35 art. da-65] «en el plazo de 6 meses desde la transmisión» [L:2006:35 art. da-65] «el plazo de seis meses para efectuar la reinversión se computará desde la fecha de entrada en vigor de dicha orden» -/
def reinvestBy (p : Preconditions) (sold : Date) : Option Date :=
  p.informationOrder.map (fun order => civilExpiry (if order ≤ sold then sold else order) (.months 6))

/-- Money that is no contribution: sales and corporate actions inside the account. [L:2023:6 art. 350] «siempre que permanezca dentro de la misma» -/
def countsAsContribution (fromSaleInside fromCorporateAction : Bool) : Bool := !fromSaleInside && !fromCorporateAction

/-- Dividends and interest go out to the linked account. [L:2023:6 art. 344] «se abonarán en la cuenta de contrapartida» -/
def dividendStaysInside : Bool := false

/-- Cash in the operating part. [L:2023:6 art. 344] «no podrá ser superior a 1.500 euros, salvo cuando se produzcan los abonos previstos en el apartado 2» [L:2023:6 art. 344] «un plazo de tres meses, contado desde la fecha de cada abono» In the account for reinvestment: [L:2023:6 art. da-10] «se ampliará hasta 8.000 euros» -/
def excessCash (k : AccountKind) (balance : NatCents) : NatCents := balance - (match k with | .ordinary => euros 1500 | .reinvestment => euros 8000)

/-- What the provider must pay out to the linked account on a day: the excess, once three months from the credit have run. [L:2023:6 art. 344] «se entenderá producida una disposición parcial por una cuantía equivalente al exceso» -/
def forcedWithdrawal (k : AccountKind) (credited today : Date) (balance : NatCents) : NatCents := if civilExpiry credited (.months 3) < today then excessCash k balance else 0

/-! ## Assets -/

inductive Asset where
  /-- Share listed on a regulated market or a multilateral system; seat, central administration or main centre of activity in the European Economic Area or not. -/
  | listedShare (seatInArea realEstateCompany : Bool)
  /-- Units of a fund, inscribed in the register or not; variable capital companies are out. -/
  | fundUnits (registered variableCapitalCompany : Bool)
  /-- Preferential subscription right that comes from an eligible share. -/
  | subscriptionRight (ofEligibleShare : Bool)
  | derivative
  | bond
  | unlistedShare
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 348] «Únicamente podrán integrarse en la Cuenta de Ahorro e Inversión Financia Europa los siguientes activos» [L:2023:6 art. 348] «los derechos de suscripción preferentes derivados de dichas acciones» [L:2023:6 art. 348] «con excepción de las acciones emitidas por sociedades reguladas en la Ley 11/2009» [L:2023:6 art. 348] «con excepción de las Sociedades de Inversión de Capital Variable» [L:2023:6 art. 348] «En ningún caso podrán integrarse en la cuenta contratos de derivados»
    [L:2023:6 art. 352] «debidamente inscritas en el Registro de IIC Elegibles» -/
def Asset.eligible : Asset → Bool
  | .listedShare area realEstate => area && !realEstate
  | .fundUnits registered variableCapital => registered && !variableCapital
  | .subscriptionRight ofEligible => ofEligible
  | _ => false

/-- Shares of the portfolio of a fund by its prospectus, in basis points: European area, equity, European equity. It holds no real estate companies, real estate funds or variable capital companies, but to copy an index (`noBarredHoldings`): [L:2023:6 art. 352] «No invertir, directa o indirectamente, en acciones o participaciones de Sociedades Anónimas Cotizadas de Inversión en el Mercado Inmobiliario» [L:2023:6 art. 355] «al menos, el 70 % del valor total de su cartera» [L:2023:6 art. 356] «Al menos el 50 % del valor total de su cartera» [L:2023:6 art. 356] «Al menos el 35 % del valor total de su cartera» -/
def fundQualifies (inArea equity equityInArea : BasisPoints) (noBarredHoldings : Bool) : Bool := noBarredHoldings && decide (7000 ≤ inArea) && decide (5000 ≤ equity) && decide (3500 ≤ equityInArea)

/-- An asset that lost its eligibility: the holder must be told without delay, with cause, cure, period and consequence. [L:2023:6 art. 349] «la entidad proveedora deberá comunicarlo al titular sin demora» Last day to cure: [L:2023:6 art. 349] «un plazo de subsanación de tres meses desde la comunicación del incumplimiento» After it the provider sells: [L:2023:6 art. 349] «deberá proceder a la transmisión de los activos» -/
def cureBy (told : Date) : Date := civilExpiry told (.months 3)

/-- A fund struck off the register. [L:2023:6 art. 354] «un período transitorio de tres meses desde la notificación» -/
def leaveFundBy (notified : Date) : Date := civilExpiry notified (.months 3)

/-! ## Moving and closing -/

/-- [L:2023:6 art. 347] «no siendo posible una movilización parcial» [L:2023:6 art. 347] «únicamente podrá efectuar una movilización en cada año natural» Only to an account of the same kind, and the moves of each kind are counted apart: [L:2006:35 art. da-66] «Las movilizaciones únicamente podrán efectuarse entre cuentas de la misma modalidad.» -/
def moveLawful (p : Preconditions) (today : Date) (sameKind sameProvider whole alreadyMovedThisYear : Bool) : Bool :=
  sameKind && (sameProvider || mayMoveBetweenProviders p today) && whole && !alreadyMovedThisYear

/-- [L:2023:6 art. 347] «En el plazo máximo de un día hábil desde la recepción de la comunicación» [L:2023:6 art. 347] «salvo causa de fuerza mayor, en el plazo máximo de diez días hábiles» -/
def informationBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 1
def moveDoneBy (p : Place) (informationVerified : Date) : Date := adminDaysExpiry p informationVerified 10

/-- A fee for moving: in the contract and within the ceiling of the order; without the order there is no ceiling, hence no lawful fee can be told. For funds none under this rule. [L:2023:6 art. 347] «siempre que dicha comisión esté prevista en el contrato celebrado con el titular y se ajuste al límite máximo que se establezca mediante orden» -/
def movingFeeLawful (fee : NatCents) (inContract : Bool) (ceiling : Option NatCents) : Option Bool :=
  if fee = 0 then some true else if !inContract then some false else ceiling.map (fun c => decide (fee ≤ c))

inductive Closing where
  | askedByHolder
  /-- Limit of contributions passed, or an asset not cured. -/
  | breach
  | death
  | noLongerTaxpayer
  | contractCause
  deriving DecidableEq, Repr

/-- Whether the assets must be sold. [L:2023:6 art. 351] «conllevará la disposición total y deberán liquidarse los activos integrados en la misma» [L:2023:6 art. 351] «podrá seguir vigente sin que resulte necesaria la liquidación de los activos» -/
def mustLiquidate : Closing → Bool
  | .death | .noLongerTaxpayer => false
  | _ => true

/-! ## Theorems -/

/-- Though the articles are in force since 8 October 2026, no account can be opened while the order is missing, whoever asks. -/
theorem no_order_no_account (m r : Option Date) (today : Date) (v : Provider) (o : Opening) : openingLawful ⟨none, m, r⟩ today v o = false := by
  simp [openingLawful, mayOfferOrSign, reached]

/-- Nor on any day before the order starts. -/
theorem not_before_order (d today : Date) (m r : Option Date) (h : ¬ d ≤ today) : mayOfferOrSign ⟨some d, m, r⟩ today = false := by
  simp [mayOfferOrSign, reached, h]

/-- The account may start without funds: the register is a further condition for them only. -/
theorem shares_before_funds (d today : Date) (h : d ≤ today) (b : Bool) : mayOfferOrSign ⟨some d, none, none⟩ today = true ∧ fundMayEnter ⟨some d, none, none⟩ today b = false := by
  simp [mayOfferOrSign, fundMayEnter, reached, h]

/-- Withdrawing makes room again: what counts is the sum not yet recovered. -/
theorem room_returns (outstanding back new : NatCents) (h : contributionLawful outstanding new true = true) : contributionLawful (outstanding - back) new true = true := by
  simp only [contributionLawful, Bool.true_and, decide_eq_true_eq] at *
  unfold NatCents at *
  omega

/-- FINDING: the securities act lets a taxpayer hold one account only and has him declare that he has no other; the income tax act, in the provision on reinvestment, says that one of each kind go together, but declares only its own requirement met. By the letter the holder of an ordinary account cannot sign the declaration for the second one.
    [L:2023:6 art. 341] «únicamente podrá ser titular, de forma simultánea, de una Cuenta» [L:2023:6 art. 345] «que no dispone de otra Cuenta de Ahorro e Inversión Financia Europa con esa u otra entidad» [L:2006:35 art. da-66] «sin que ello determine el incumplimiento del requisito previsto en el artículo 95 ter.1.c)» -/
def secondAccountByLetter (hasOrdinary hasReinvestment : Bool) : Bool := !hasOrdinary && !hasReinvestment
def secondAccountByTaxAct (_hasOrdinary hasReinvestment : Bool) : Bool := !hasReinvestment

theorem second_account_conflict : secondAccountByLetter true false = false ∧ secondAccountByTaxAct true false = true := by decide

/-- FINDING: the 800 000 euros are reckoned in two ways. The securities act widens the limit of article 350, which counts only what has not been recovered; the income tax act counts all that was ever paid in. After 800 000 paid in and 100 000 recovered the provider may take 100 000 by the first and nothing by the second.
    [L:2023:6 art. da-10] «El límite de aportaciones a que se refiere el artículo 350 se ampliará hasta 800.000 euros» [L:2023:6 art. 350] «Las aportaciones pendientes de recuperación» [L:2006:35 art. da-66] «El importe total acumulado de las aportaciones» -/
theorem two_reckonings : decide (euros 700000 + euros 100000 ≤ contributionLimit .reinvestment) = true ∧ reinvestmentLawful (euros 800000) (euros 100000) true true true = false := by decide

/-- Without the order the six months of the reinvestment do not even begin. -/
theorem reinvestment_waits (m r : Option Date) (sold : Date) : reinvestBy ⟨none, m, r⟩ sold = none := rfl

/-- Moving within the same provider does not wait for the order. -/
theorem same_provider_free (p : Preconditions) (t : Date) : moveLawful p t true true true false = true := by simp [moveLawful]

/-! ## Worked cases -/

/-- 140 000 euros outstanding: 10 000 more fit, 10 000.01 do not. -/
example : contributionLawful (euros 140000) (euros 10000) true = true ∧ contributionLawful (euros 140000) (euros 10000 + 1) true = false := by decide

/-- 9 000 euros from a sale on 10 March 2027, untouched on 11 June: 7 500 go out. On 10 June nothing yet. -/
example : forcedWithdrawal .ordinary ⟨2027, 3, 10⟩ ⟨2027, 6, 11⟩ (euros 9000) = euros 7500 ∧ forcedWithdrawal .ordinary ⟨2027, 3, 10⟩ ⟨2027, 6, 10⟩ (euros 9000) = 0 := by decide

end SpanishLaw.Business.SavingsInvestmentAccount
