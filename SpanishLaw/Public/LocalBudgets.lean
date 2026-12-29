import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Budgets of towns and provinces: approval, extension, spending rule, surplus, debt

Local entities under the budget stability act (Ley Orgánica 2/2012) and the act on local finances (Real Decreto Legislativo 2/2004). Local taxes are in `Tax.LocalTaxes`.

COVERS LO:2012:2 11, 12, 13, 18, 21, 23, 32, da-6
COVERS RDLEG:2004:2 50-53, 165, 168-173, 177, 191, 193
COVERS RDL:2011:20 da-14
COVERS RDL:2026:13 4, 5
LEFT OUT LO:2012:2 11, 13: rules for the State, the regions and social security; limits as shares of the domestic product
LEFT OUT LO:2012:2 12: what the European accounts count as non-financial uses
LEFT OUT LO:2012:2 18: late payment of suppliers and what the regions and the ministry do about it
LEFT OUT LO:2012:2 21: contents of the plan
LEFT OUT LO:2012:2 23: which body approves the plans of large towns
LEFT OUT LO:2012:2 da-6: the years 2013 and 2014; for the surplus of 2026 the BOE notes an extension by a decree-law that is not among the texts read, so the year is an input
LEFT OUT RDLEG:2004:2 48-bis: conditions of prudence set by the treasury
LEFT OUT RDLEG:2004:2 50: credits for public works under article 149
LEFT OUT RDLEG:2004:2 52: contracts law for loans; changes of the budget to allow a loan
LEFT OUT RDLEG:2004:2 53: savings of companies and of bodies that build housing, loans secured by mortgage; abroad and by issue of bonds the ministry must always authorize; towns above 200,000 people with a scenario of their own
LEFT OUT RDLEG:2004:2 165: income bound to a purpose; receipts and payments are entered in full
LEFT OUT RDLEG:2004:2 168: papers enclosed with the draft
LEFT OUT RDLEG:2004:2 171: effect of the appeal, opinion of the Court of Audit
LEFT OUT RDLEG:2004:2 172: levels at which a credit binds
LEFT OUT RDLEG:2004:2 173: judgments against the town and what of its property can be seized
LEFT OUT RDLEG:2004:2 da-16: the programmes an investment may belong to, leave of the ministry for very large ones, the report on its effects, money passed on by provinces
LEFT OUT RDL:2026:5 1-29, 31-46: other measures after the floods of 2026, such as repairs that count as sustainable investments without the usual tests; article 30 now holds for every local entity
LEFT OUT RDLEG:2004:2 177: proof that forecast income comes in; credits of dependent bodies
LEFT OUT L:1985:7 47: other matters that need an absolute majority
LEFT OUT RDL:2026:13 1-3: money of the systems of finance
-/

namespace SpanishLaw.Public.LocalBudgets

open SpanishLaw.Core

/-! ## Approval -/

/-- Dates of the yearly cycle for the budget of `year`: the mayor sends it to the council; the council approves it finally; the accounts are closed and sent.
    [RDLEG:2004:2 art. 168] «al Pleno de la corporación antes del día 15 de octubre para su aprobación, enmienda o devolución»
    [RDLEG:2004:2 art. 169] «habrá de realizarse antes del día 31 de diciembre del año anterior al del ejercicio en que deba aplicarse»
    [RDLEG:2004:2 art. 191] «antes del día primero de marzo del ejercicio siguiente»
    [RDLEG:2004:2 art. 193] «antes de finalizar el mes de marzo del ejercicio siguiente al que corresponda» -/
def toCouncilBy (year : Int) : Date := ⟨year - 1, 10, 14⟩
def finalApprovalBy (year : Int) : Date := ⟨year - 1, 12, 30⟩
def accountsClosedBy (year : Int) : Date := (⟨year + 1, 3, 1⟩ : Date).addDays (-1)
def accountsSentBy (year : Int) : Date := ⟨year + 1, 3, 31⟩

/-- Last day on which residents and others concerned may claim. [RDLEG:2004:2 art. 169] «se expondrá al público, previo anuncio en el boletín oficial de la provincia» «por 15 días, durante los cuales los interesados podrán examinarlos y presentar reclamaciones ante el Pleno» -/
def claimsUntil (p : Place) (announced : Date) : Date := adminDaysExpiry p announced 15

inductive Claimant where
  | resident | directlyAffected
  /-- Chamber, union or association for professional, economic or neighbourhood interests. -/
  | body (defendsItsOwnInterests : Bool)
  | anyoneElse
  deriving DecidableEq, Repr
/-- [RDLEG:2004:2 art. 170] «Los habitantes en el territorio de la respectiva entidad local.» «Los que resulten directamente afectados, aunque no habiten en el territorio de la entidad local.» «cuando actúen en defensa de los que les son propios» -/
def Claimant.mayClaim : Claimant → Bool
  | .resident | .directlyAffected => true
  | .body own => own
  | .anyoneElse => false

inductive ClaimGround where
  | procedure | dueSpendingLeftOut
  /-- Income clearly too low for the spending, or the spending for the needs. -/
  | clearlyInsufficient
  /-- The money should go to something better. -/
  | politicalDisagreement
  deriving DecidableEq, Repr
/-- [RDLEG:2004:2 art. 170] «Únicamente podrán entablarse reclamaciones contra el presupuesto: a) Por no haberse ajustado su elaboración y aprobación a los trámites establecidos en esta ley. b) Por omitir el crédito necesario para el cumplimiento de obligaciones exigibles a la entidad local, en virtud de precepto legal o de cualquier otro título legítimo. c) Por ser de manifiesta
    insuficiencia los ingresos con relación a los gastos presupuestados o bien de estos respecto a las necesidades para las que esté previsto.» -/
def ClaimGround.admitted : ClaimGround → Bool
  | .politicalDisagreement => false | _ => true

/-- One year's budget. -/
structure Budget where
  income : NatCents
  spending : NatCents
  initiallyApproved : Bool
  claimsMade : Bool
  claimsDecidedByCouncil : Bool
  /-- Day of the publication in full or by chapters after the final approval. -/
  published : Option Date
  deriving DecidableEq, Repr

/-- [RDLEG:2004:2 art. 169] «El presupuesto se considerará definitivamente aprobado si durante el citado plazo no se hubiesen presentado reclamaciones; en caso contrario, el Pleno dispondrá de un plazo de un mes para resolverlas.» -/
def Budget.finallyApproved (b : Budget) : Bool := b.initiallyApproved && (!b.claimsMade || b.claimsDecidedByCouncil)

/-- Each budget must be approved without a deficit. [RDLEG:2004:2 art. 165] «deberá aprobarse sin déficit inicial» -/
def Budget.balanced (b : Budget) : Bool := decide (b.spending ≤ b.income)

/-- In force. [RDLEG:2004:2 art. 169] «entrará en vigor, en el ejercicio correspondiente, una vez publicado» -/
def Budget.inForce (b : Budget) (today : Date) : Bool := b.finallyApproved && match b.published with
  | none => false
  | some d => decide (d ≤ today)

inductive Running where
  | new
  /-- Last year's, with its first credits. -/
  | extended
  deriving DecidableEq, Repr
/-- There is always a budget: that of last year goes on by itself.
    [RDLEG:2004:2 art. 169] «se considerará automáticamente prorrogado el del anterior, con sus créditos iniciales, sin perjuicio de las modificaciones que se realicen conforme a lo dispuesto en los artículos 177, 178 y 179 de esta ley y hasta la entrada en vigor del nuevo presupuesto» -/
def running (b : Budget) (today : Date) : Running := if b.inForce today then .new else .extended

/-- Approval without publication changes nothing. -/
theorem unpublished_budget_does_not_run (i s : NatCents) (a c d : Bool) (t : Date) : running ⟨i, s, a, c, d, none⟩ t = .extended := by simp [running, Budget.inForce]

/-- What of a credit goes on in the extended budget: nothing for services that ended, or that a loan or earmarked income paid. [RDLEG:2004:2 art. 169] «no afectará a los créditos para servicios o programas que deban concluir en el ejercicio anterior o que estén financiados con crédito u otros ingresos específicos o afectados» -/
def extendedCredit (first : NatCents) (endedOrPaidByLoanOrEarmarked : Bool) : NatCents := if endedOrPaidByLoanOrEarmarked then 0 else first

/-! ## Spending -/

/-- A commitment beyond the credit is void. [RDLEG:2004:2 art. 173] «No podrán adquirirse compromisos de gastos por cuantía superior al importe de los créditos autorizados en los estados de gastos, siendo nulos de pleno derecho los acuerdos, resoluciones y actos administrativos que infrinjan la expresada norma»
    Nor may it serve another purpose: [RDLEG:2004:2 art. 172] «exclusivamente a la finalidad específica para la cual hayan sido autorizados» The credit counts only as far as promised gifts and authorized loans stand behind it: [RDLEG:2004:2 art. 173] «No obstante lo previsto en el apartado anterior, la disponibilidad de los créditos presupuestarios quedará
    condicionada» -/
def commitmentValid (available amount : NatCents) (samePurpose : Bool) : Bool := decide (amount ≤ available) && samePurpose

/-- How a new or larger credit during the year is paid. -/
inductive Funding where
  /-- *Remanente líquido de tesorería.* -/
  | cashSurplus
  | incomeAboveForecast
  | cutOfOtherCredits
  | loanForInvestment
  | loanForCurrentSpending
  deriving DecidableEq, Repr
/-- A loan for current spending in need. -/
structure NeedLoan where
  declaredNecessaryAndUrgent : Bool
  absoluteMajority : Bool
  loansOfYear : NatCents
  /-- Yearly burden of all loans, these included. -/
  burden : NatCents
  currentIncome : NatCents
  repaidBeforeNextElection : Bool
  deriving DecidableEq, Repr
/-- [RDLEG:2004:2 art. 177] «se considerarán recursos efectivamente disponibles para financiar nuevos o mayores gastos, por operaciones corrientes, que expresamente sean declarados necesarios y urgentes, los procedentes de operaciones de crédito en que se den conjuntamente las siguientes condiciones: Que su importe total anual no supere el cinco por ciento de los recursos por operaciones
    corrientes del presupuesto de la entidad. Que la carga financiera total de la entidad, incluida la derivada de las operaciones proyectadas, no supere el 25 por ciento de los expresados recursos. Que las operaciones queden canceladas antes de que se proceda a la renovación de la Corporación que las concierte.» -/
def NeedLoan.allowed (l : NeedLoan) : Bool :=
  l.declaredNecessaryAndUrgent && l.absoluteMajority && decide (100 * l.loansOfYear ≤ 5 * l.currentIncome) && decide (100 * l.burden ≤ 25 * l.currentIncome) && l.repaidBeforeNextElection

/-- FINDING (rests on a reading of a dead reference): the article on these loans asks for the quorum of an article 47.3 of the act on local government that since 2003 speaks of something else. Reading adopted above: the absolute majority, since the list of that act names the same loans by their number in the older act on local finances.
    [RDLEG:2004:2 art. 177] «por acuerdos adoptados con el quórum establecido por el artículo 47.3 de la Ley 7/1985»
    [L:1985:7 art. 47] «así como las operaciones de crédito previstas en el artículo 158.5 de la Ley 39/1988» «3. Las normas relativas a adopción de acuerdos en los municipios señalados en el artículo 121 de esta ley, son las contenidas en el apartado 2 del artículo 123.» -/
theorem simple_majority_is_not_enough (d r : Bool) (a b c : NatCents) : (NeedLoan.mk d false a b c r).allowed = false := by simp [NeedLoan.allowed]

/-- An extraordinary credit (no credit yet) or a supplement (too little), for spending that cannot wait for the next year. Reading adopted: a loan may pay for an investment although paragraph 4 does not list it, since the rules on loans take it for granted.
    [RDLEG:2004:2 art. 50] «Operaciones de crédito a largo plazo para la financiación de inversiones vinculadas directamente a modificaciones de crédito tramitadas en la forma prevista en los apartados 1, 2, 3 y 6 del artículo 177.»
    [RDLEG:2004:2 art. 177] «que no pueda demorarse hasta el ejercicio siguiente» «con cargo al remanente líquido de tesorería, con nuevos o mayores ingresos recaudados sobre los totales previstos en el presupuesto corriente, y mediante anulaciones o bajas de créditos de gastos de otras partidas del presupuesto vigente no comprometidos» -/
def extraCreditPossible (cannotWait councilApproves : Bool) (f : Funding) (l : NeedLoan) : Bool :=
  cannotWait && councilApproves && match f with
  | .loanForCurrentSpending => l.allowed
  | _ => true

/-- After a public calamity the decision works at once, and a claim that is not answered in eight days is dismissed. [RDLEG:2004:2 art. 177] «serán inmediatamente ejecutivos, sin perjuicio de las reclamaciones que contra ellos se promovieran, las cuales deberán sustanciarse dentro de los ocho días siguientes a la presentación, entendiéndose desestimadas de no notificarse su
    resolución al recurrente dentro de dicho plazo» -/
def calamityClaimDecidedBy (p : Place) (claimed : Date) : Date := adminDaysExpiry p claimed 8

/-- What the council must do when the year closed with a negative cash balance: cut, else borrow under the conditions above, else approve the next budget with a surplus as large.
    [RDLEG:2004:2 art. 193] «a la reducción de gastos del nuevo presupuesto por cuantía igual al déficit producido» «Si la reducción de gastos no resultase posible, se podrá acudir al concierto de operación de crédito por su importe, siempre que se den las condiciones señaladas en el artículo 177.5 de esta ley.» «habrá de aprobarse con un superávit inicial de cuantía no inferior al repetido
    déficit» -/
inductive Repair where
  | cut (amount : NatCents) | borrow (amount : NatCents) | nextBudgetSurplus (atLeast : NatCents)
  deriving DecidableEq, Repr
def repair (deficit : NatCents) (cutPossible loanAllowed : Bool) : Repair := if cutPossible then .cut deficit else if loanAllowed then .borrow deficit else .nextBudgetSurplus deficit

/-! ## The spending rule -/

/-- Spending of a year that counts. What the special rules for the surplus paid is taken out too: [LO:2012:2 art. da-6] «no se considerará como gasto computable a efectos de la aplicación de la regla de gasto»
    [LO:2012:2 art. 12] «excluidos los intereses de la deuda, el gasto no discrecional en prestaciones por desempleo, la parte del gasto financiado con fondos finalistas procedentes de la Unión Europea o de otras Administraciones Públicas y las transferencias a las Comunidades Autónomas y a las Corporaciones Locales vinculadas a los sistemas de
    financiación» -/
def countedSpending (nonFinancial interest earmarked surplusInvestments : NatCents) : NatCents := nonFinancial - interest - earmarked - surplusInvestments

/-- Most that may count this year. `rate`: the reference rate of growth that the ministry publishes, in basis points; `lasting`: change of revenue by new rules in the year: a rise only if it is permanent, a fall in any case. Not for an entity with a plan in force, which follows the path of the plan.
    [LO:2012:2 art. 12] «no podrá superar la tasa de referencia de crecimiento del Producto Interior Bruto de medio plazo de la economía española. No obstante, cuando exista un desequilibrio estructural en las cuentas públicas o una deuda pública superior al objetivo establecido, el crecimiento del gasto público computable se ajustará a la senda establecida en los respectivos planes»
    «podrá aumentar en la cuantía equivalente» «deberá disminuirse en la cuantía equivalente» -/
def spendingLimit (lastYear : NatCents) (rate : BasisPoints) (lasting : Int) : Int := (lastYear + applyBpsFloor lastYear rate : Nat) + lasting

/-- To lower a tax lowers what the town may spend, by the same amount. -/
theorem tax_cut_cuts_spending (y : NatCents) (r : BasisPoints) (l c : Int) : spendingLimit y r (l - c) = spendingLimit y r l - c := by unfold spendingLimit; omega

/-- Income above the forecast pays debt; it may not be spent. [LO:2012:2 art. 12] «Los ingresos que se obtengan por encima de lo previsto se destinarán íntegramente a reducir el nivel de deuda pública.» -/
def windfallToDebt (forecast obtained : NatCents) : NatCents := obtained - forecast

/-- FINDING: the act on local finances lets income above the forecast pay for new spending during the year, while the later organic act wants every euro of it for the debt. Neither names the other. The code gives each rule by itself; both cannot be kept while there is debt. -/
theorem windfall_is_promised_twice (l : NeedLoan) (forecast obtained : NatCents) (h : forecast < obtained) :
    extraCreditPossible true true .incomeAboveForecast l = true ∧ 0 < windfallToDebt forecast obtained := by
  refine ⟨rfl, ?_⟩
  unfold windfallToDebt; dsimp only [NatCents] at *; omega

/-- Local entities must be in balance; the exceptions for catastrophes and recessions name the State and the regions only.
    [LO:2012:2 art. 11] «Las Corporaciones Locales deberán mantener una posición de equilibrio o superávit presupuestario.» «Excepcionalmente, el Estado y las Comunidades Autónomas podrán incurrir en déficit estructural en caso de catástrofes naturales» «No obstante, en caso de reformas estructurales con efectos presupuestarios a largo plazo» -/
inductive Government where
  | state | region | localEntity
  deriving DecidableEq, Repr
def Government.catastropheDeficit : Government → Bool
  | .localEntity => false | _ => true

/-- FINDING: the town that a flood destroys may not run a deficit for it, though the State and the region may. The decree-law on the floods of 2026 had to say that such spending is looked at apart: [RDL:2026:5 art. 29] «se considerarán de forma diferenciada los gastos excepcionales». -/
theorem flooded_town_has_no_exception : Government.localEntity.catastropheDeficit = false ∧ Government.region.catastropheDeficit = true := ⟨rfl, rfl⟩

/-! ## Plan after a breach -/

/-- Last days for the plan to be put forward, approved and started, all counted from dates on which the breach was found or the plan put forward. Where the independent fiscal authority must report, the time it takes is added to the first month.
    [LO:2012:2 art. 21] «que permita en el año en curso y el siguiente el cumplimiento de los objetivos o de la regla de gasto»
    [LO:2012:2 art. 23] «en el plazo máximo de un mes desde que se constate el incumplimiento» «en el plazo máximo de dos meses desde su presentación y su puesta en marcha no podrá exceder de tres meses desde la constatación del incumplimiento» «deberán estar aprobados por el Pleno de la Corporación» -/
def planPresentedBy (p : Place) (found : Date) : Date := adminExpiry p found (.months 1)
def planApprovedBy (p : Place) (presented : Date) : Date := adminExpiry p presented (.months 2)
def planStartedBy (p : Place) (found : Date) : Date := adminExpiry p found (.months 3)

/-- A breach found when the accounts of a year are closed. -/
structure Breach where
  /-- Year whose accounts show it. -/
  accountsOf : Nat
  /-- Amount by which balance or the spending rule was missed. -/
  amount : NatCents
  /-- Part of it that comes only from using the cash surplus or earmarked money of the year before. -/
  fromSurplusSpent : NatCents
  debtTargetMissed : Bool
  /-- By the figure published at the end of the month for putting the plan forward. -/
  paysSuppliersInTime : Bool
  deriving DecidableEq, Repr
/-- Whether a plan is due. For the accounts of 2025 and 2026 the part of the breach that comes only from spending the cash surplus or earmarked money of the year before is forgiven to every local entity that pays its suppliers in time; a missed debt target never is. In February 2026 this was given to the towns hit by the floods, in June to all.
    [LO:2012:2 art. 21] «En caso de incumplimiento del objetivo de estabilidad presupuestaria, del objetivo de deuda pública o de la regla de gasto»
    [RDL:2026:13 art. 4] «en los ejercicios 2026 y 2027, no será de aplicación lo dispuesto en los artículos 21 y 23 de la Ley Orgánica 2/2012» «por las Entidades Locales que incumplan en las liquidaciones de presupuestos de 2025 o de 2026 el objetivo de estabilidad presupuestaria o la regla de gasto como consecuencia de la utilización del remanente de tesorería para gastos generales o del exceso de financiación afectada» «en la parte que se derive exclusivamente del empleo de dichos recursos» «que supere el importe de aquellos recursos» «no supere el plazo máximo de pago previsto en la normativa sobre morosidad»
    [RDL:2026:5 art. 30] «Excepcionalmente, en los ejercicios 2026 y 2027, no será de aplicación lo dispuesto en los artículos 21 y 23 de la Ley Orgánica 2/2012, de 27 de abril, por las entidades locales que, cumpliendo las condiciones establecidas en el apartado 9 del artículo 23 del presente real decreto-ley» -/
def Breach.planDue (b : Breach) : Bool :=
  b.debtTargetMissed || if (b.accountsOf = 2025 ∨ b.accountsOf = 2026) ∧ b.paysSuppliersInTime then decide (b.fromSurplusSpent < b.amount) else decide (0 < b.amount)

/-- The same breach, all from spending the old surplus: forgiven for 2025, not for 2024, and not to a town that pays its suppliers late. -/
theorem forgiven_for_two_years :
    (Breach.mk 2025 (euros 50000) (euros 50000) false true).planDue = false ∧ (Breach.mk 2024 (euros 50000) (euros 50000) false true).planDue = true ∧
    (Breach.mk 2025 (euros 50000) (euros 50000) false false).planDue = true := by decide

/-! ## The surplus -/

/-- A local entity at the closing of its accounts. -/
structure Closing where
  /-- Surplus by the European accounts. -/
  surplus : NatCents
  /-- *Remanente de tesorería para gastos generales*, if positive. -/
  cash : NatCents
  netDebt : NatCents
  /-- Within the debt limits of the act on local finances. -/
  withinDebtLimits : Bool
  /-- Bills not yet entered in the budget, and other bills unpaid at the end of the year. -/
  unpaidBills : NatCents
  paysSuppliersInTime : Bool
  deriving DecidableEq, Repr

/-- General rule: the surplus pays debt, as far as there is any. [LO:2012:2 art. 32] «a reducir el nivel de endeudamiento neto siempre con el límite del volumen de endeudamiento si éste fuera inferior al importe del superávit a destinar a la reducción de deuda» -/
def Closing.toDebt (c : Closing) : NatCents := min c.surplus c.netDebt

/-- Whether the special rules may be used in a year. They must be prolonged for each year; for 2026 that was done. `prolonged`: an act prolongs them for the year.
    [LO:2012:2 art. da-6] «a) Cumplan o no superen los límites que fije la legislación reguladora de las Haciendas Locales en materia de autorización de operaciones de endeudamiento. b) Que presenten en el ejercicio anterior simultáneamente superávit en términos de contabilidad nacional y remanente de tesorería positivo para gastos generales» «se podrá habilitar, atendiendo a la coyuntura
    económica, la prórroga del plazo de aplicación previsto en este artículo»
    [RDL:2026:13 art. 5] «Sin perjuicio de lo dispuesto en el apartado anterior, en relación con el destino del superávit presupuestario de las Entidades Locales correspondiente al año 2025, se aplican en 2026 las reglas contenidas en la disposición adicional sexta de la Ley Orgánica 2/2012» -/
def Closing.special (c : Closing) (prolonged : Bool) : Bool := prolonged && c.withinDebtLimits && decide (0 < c.surplus) && decide (0 < c.cash)

/-- Whether the special rules are prolonged for the surplus of a year, by the texts read: for all investments of 2026 (surplus of 2025), and for housing in 2026 and the four years after it. `none`: it takes another act; for the surplus of 2026 see the note above.
    [RDL:2026:13 art. 5] «se prorrogan para 2026 y para los cuatro ejercicios siguientes la aplicación de las reglas recogidas en el apartado anterior, en relación con el destino del superávit o del remanente de tesorería para gastos generales del ejercicio inmediato anterior a cada uno de aquéllos» -/
def prolongedForSurplusOf (year : Nat) (housing : Bool) : Option Bool :=
  if year = 2025 ∨ (housing ∧ 2025 ≤ year ∧ year ≤ 2029) then some true else none

/-- Most that can go to investments that carry their own cost, by the special rules: what is left of the smaller of surplus and cash after the bills and the debt repayment that keeps the year without deficit; nothing if suppliers wait too long.
    [LO:2012:2 art. da-6] «deberán destinar, en primer lugar, el superávit en contabilidad nacional o, si fuera menor, el remanente de tesorería para gastos generales a atender las obligaciones pendientes de aplicar a presupuesto» «y a cancelar, con posterioridad, el resto de obligaciones pendientes de pago con proveedores» «para amortizar operaciones de endeudamiento que estén vigentes que sea
    necesario para que la Corporación Local no incurra en déficit» «éste se podrá destinar a financiar inversiones siempre que a lo largo de la vida útil de la inversión ésta sea financieramente sostenible» «además será necesario que el período medio de pago a los proveedores de la Corporación Local, de acuerdo con los datos publicados, no supere el plazo máximo de pago» -/
def Closing.toInvest (c : Closing) (prolonged : Bool) (repaymentNeeded : NatCents) : NatCents :=
  if c.special prolonged && c.paysSuppliersInTime then min c.surplus c.cash - c.unpaidBills - repaymentNeeded else 0

theorem invest_never_above_surplus (c : Closing) (p : Bool) (r : NatCents) : c.toInvest p r ≤ min c.surplus c.cash := by
  unfold Closing.toInvest; dsimp only [NatCents]; split <;> omega

/-- Without a prolongation nothing goes to investments: the general rule for the debt holds. -/
theorem no_prolongation_no_investment (c : Closing) (r : NatCents) : c.toInvest false r = 0 := by simp [Closing.toInvest, Closing.special]

/-- What such an investment must be. [RDLEG:2004:2 art. da-16] «al corriente en el cumplimiento de sus obligaciones tributarias y frente a la Seguridad Social» «Quedan excluidas tanto las inversiones que tengan una vida útil inferior a cinco años como las que se refieran a mobiliario y enseres, salvo que se destinen a la prestación de servicios asociados a los grupos de programas» «También quedan
    excluidas las inversiones en vehículos, salvo que se destinen a la prestación de los servicios públicos de recogida, eliminación y tratamiento de residuos, seguridad y orden público, protección civil, prevención y extinción de incendios, y de transporte de viajeros.» The part not carried out in the year may follow in the next one: «No obstante, en el supuesto de que un proyecto de inversión no pueda
    ejecutarse íntegramente en aquel ejercicio, la parte restante del gasto autorizado se podrá comprometer y reconocer en el siguiente ejercicio» -/
structure Investment where
  taxesAndContributionsPaid : Bool
  listedProgramme : Bool
  lifeInYears : Nat
  furniture : Bool
  vehicle : Bool
  /-- The vehicle serves waste, police, civil protection, fire or passenger transport. -/
  vehicleForListedService : Bool
  deriving DecidableEq, Repr
/-- Reading adopted: the exception for services of the listed programmes covers furniture, not a short life. -/
def Investment.sustainable (i : Investment) : Bool := i.taxesAndContributionsPaid && i.listedProgramme && decide (5 ≤ i.lifeInYears) && (!i.vehicle || i.vehicleForListedService)

/-- For 2026 only: sound entities may spend the surplus of 2025 on any non-financial purpose. Debt, income, spending rule and surplus are those of 2024, the time of payment is the last one published.
    [RDL:2026:13 art. 5] «Excepcionalmente, durante el ejercicio 2026, se exceptúa la aplicación de lo dispuesto en el artículo 32 de la Ley Orgánica 2/2012» «no haya superado el 65 por ciento de sus ingresos corrientes liquidados en el ejercicio de 2024» «Que hayan cumplido con la regla de gasto en el ejercicio de 2024.» «simultáneamente superávit en términos de contabilidad nacional y remanente de tesorería positivo para gastos generales» «no supere el plazo máximo de pago previsto en la normativa sobre morosidad» «a financiar gastos no
    financieros, siempre que su ejecución permita cumplir con el objetivo de estabilidad presupuestaria y con la regla de gasto en el ejercicio 2026» -/
def freeUseIn2026 (debt2024 currentIncome2024 : NatCents) (keptRule2024 surplusAndCash2024 paysSuppliersInTime keepsTargets2026 : Bool) : Bool :=
  decide (100 * debt2024 ≤ 65 * currentIncome2024) && keptRule2024 && surplusAndCash2024 && paysSuppliersInTime && keepsTargets2026

/-! ## Debt -/

/-- Loans of at most a year for passing needs. `income`: current income of the last closed year.
    [RDLEG:2004:2 art. 51] «que no exceda de un año, siempre que en su conjunto no superen el 30 por ciento de sus ingresos liquidados por operaciones corrientes en el ejercicio anterior, salvo que la operación haya de realizarse en el primer semestre del año sin que se haya producido la liquidación del presupuesto de tal ejercicio, en cuyo caso se tomará en consideración la liquidación del ejercicio
    anterior a este último» -/
def shortLoanAllowed (allShortLoans income : NatCents) (signed due : Date) : Bool := decide (due ≤ signed.addYears 1) && decide (100 * allShortLoans ≤ 30 * income)

inductive Organ where
  | mayor | council
  deriving DecidableEq, Repr
/-- Who decides on a loan. The mayor only on long loans that the budget foresees.
    [RDLEG:2004:2 art. 52] «Los presidentes de las corporaciones locales podrán concertar las operaciones de crédito a largo plazo previstas en el presupuesto» «no supere el 10 por ciento de los recursos de carácter ordinario previstos en dicho presupuesto» «no supere el 15 por ciento de los recursos corrientes liquidados en el ejercicio anterior» «Una vez superados dichos límites, la aprobación corresponderá al Pleno de la corporación local.» -/
def longLoanBy (foreseenInBudget : Bool) (loansOfYear ordinaryResources : NatCents) : Organ := if foreseenInBudget ∧ 100 * loansOfYear ≤ 10 * ordinaryResources then .mayor else .council
def shortLoanBy (liveShortLoans income : NatCents) : Organ := if 100 * liveShortLoans ≤ 15 * income then .mayor else .council

/-- With last year's budget extended there are no new long loans, save for investments by an extraordinary credit; short ones if the earlier are repaid.
    [RDLEG:2004:2 art. 50] «requerirá que la corporación o entidad correspondiente disponga del presupuesto aprobado para el ejercicio en curso» «siempre que las concertadas sean reembolsadas» «para la financiación de inversiones vinculadas directamente a modificaciones de crédito tramitadas en la forma prevista en los apartados 1, 2, 3 y 6 del artículo 177» -/
def loanUnderExtension (long investmentByExtraCredit earlierShortRepaid : Bool) : Bool := if long then investmentByExtraCredit else earlierShortRepaid

/-- Net savings: current income less current spending (without what the cash surplus paid), less a theoretical yearly instalment of all loans, interest and the new loan included. [RDLEG:2004:2 art. 53] «no se incluirán las obligaciones reconocidas, derivadas de modificaciones de créditos, que hayan sido financiadas con remanente líquido de tesorería»
    What it starts from:
    [RDLEG:2004:2 art. 53] «la diferencia entre los derechos liquidados por los capítulos uno a cinco, ambos inclusive, del estado de ingresos, y de las obligaciones reconocidas por los capítulos uno, dos y cuatro del estado de gastos, minorada en el importe de una anualidad
    teórica de amortización de la operación proyectada y de cada uno de los préstamos» -/
def netSavings (income currentSpending instalments : NatCents) : Int := (income : Int) - currentSpending - instalments

inductive LongLoan where
  | free
  /-- Only with leave of the authority that watches over local finances. -/
  | withAuthorization
  /-- With leave, and a plan of at most three years to bring the savings back to zero. -/
  | withAuthorizationAndPlan
  | forbidden
  deriving DecidableEq, Repr

/-- By the act on local finances alone. [RDLEG:2004:2 art. 53] «sin previa autorización de los órganos competentes» «se deduzca un ahorro neto negativo» «deberá aprobar un plan de saneamiento financiero a realizar en un plazo no superior a tres años» «exceda del 110 por ciento de los ingresos corrientes liquidados o devengados» -/
def longLoanByAct (savings : Int) (liveDebt income : NatCents) : LongLoan :=
  if savings < 0 then .withAuthorizationAndPlan else if 110 * income < 100 * liveDebt then .withAuthorization else .free

/-- As the decree-law of 2011, of unlimited duration since 2013, has it. It speaks of loans for investments. Savings of exactly zero with debt up to 75 per cent are named by none of its sentences: `none`; with more debt the second sentence, which does not look at the savings, asks for leave.
    [RDL:2011:20 art. da-14] «que liquiden el ejercicio inmediato anterior con ahorro neto positivo» «podrán concertar nuevas operaciones de crédito a largo plazo para la financiación de inversiones, cuando el volumen total del capital vivo no exceda del 75 por ciento de los ingresos corrientes» «que, excediendo al citado en el párrafo anterior, no supere al establecido en el artículo 53» «podrán concertar
    operaciones de endeudamiento previa autorización» «Las entidades que presenten ahorro neto negativo o un volumen de endeudamiento vivo superior al recogido en el artículo 53» «no podrán concertar operaciones de crédito a largo plazo» -/
def longLoan (savings : Int) (liveDebt income : NatCents) : Option LongLoan :=
  if savings < 0 ∨ 110 * income < 100 * liveDebt then some .forbidden
  else if 75 * income < 100 * liveDebt then some .withAuthorization
  else if savings = 0 then none else some .free

/-- FINDING: where the act on local finances would let a town with negative savings or with debt above 110 per cent of its income borrow with leave, the later decree-law forbids it. Every case that needs leave under the act is now forbidden, and the leave belongs to towns that the act would have let borrow freely. -/
theorem leave_of_the_act_is_dead (s : Int) (d i : NatCents) (h : longLoanByAct s d i ≠ .free) : longLoan s d i = some .forbidden := by
  unfold longLoanByAct at h; unfold longLoan
  by_cases a : s < 0
  · simp [a]
  · by_cases b : 110 * i < 100 * d
    · simp [b]
    · simp [a, b] at h

/-- Income of ten million euros: up to 7.5 million of debt no leave is needed, up to 11 million leave, above it no loan. -/
theorem debt_steps :
    longLoan 1 (euros 7500000) (euros 10000000) = some .free ∧ longLoan 1 (euros 7500001) (euros 10000000) = some .withAuthorization ∧ longLoan 1 (euros 11000000) (euros 10000000) = some .withAuthorization ∧
    longLoan 1 (euros 11000001) (euros 10000000) = some .forbidden ∧ longLoan (-1) 0 (euros 10000000) = some .forbidden ∧ longLoan 0 0 (euros 10000000) = none ∧ longLoan 0 (euros 8000000) (euros 10000000) = some .withAuthorization := by decide

/-- Above the limit of public debt no net borrowing at all; near it, cash loans only. [LO:2012:2 art. 13] «no podrá realizar operaciones de endeudamiento neto»
    [LO:2012:2 art. 18] «por encima del 95 % de los límites establecidos en el artículo 13.1 de esta Ley para cada Administración Pública, las únicas operaciones de endeudamiento permitidas a la Administración Pública correspondiente serán las de tesorería» -/
def onlyCashLoans (debt limit : NatCents) : Bool := decide (95 * limit < 100 * debt)

end SpanishLaw.Public.LocalBudgets
