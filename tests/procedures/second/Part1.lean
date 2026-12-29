import SpanishLaw.Business.MoneyLaundering
import SpanishLaw.Business.MoneyLaunderingInformation
import SpanishLaw.Business.ClientInformation
import SpanishLaw.Business.SecuritiesOffers
import SpanishLaw.Business.SavingsInvestmentAccount
import SpanishLaw.Business.TakeoverBids
import SpanishLaw.Business.SuitabilityAppropriateness
import SpanishLaw.Business.Inducements
import SpanishLaw.Business.OrderExecution
import SpanishLaw.Business.PensionPlans
import SpanishLaw.Business.DistanceFinancialServices
import SpanishLaw.Business.BankAccounts
import SpanishLaw.Business.ClientAssets
import SpanishLaw.Business.InvestmentFunds
import SpanishLaw.Civil.Interest
import SpanishLaw.Tax.EstateHandover

namespace SpanishLaw.Tests.ProceduresSecond.Part1

open SpanishLaw.Core
open SpanishLaw.Business

/-! Q001: Archivo de expedientes de antiguos partícipes -/

theorem q001_kept_ten_years_then_erased :
    MoneyLaundering.keepUntil ⟨2020, 5, 15⟩ = ⟨2030, 5, 15⟩ ∧ (⟨2030, 5, 15⟩ : Date).addDays 1 = ⟨2030, 5, 16⟩ := by decide

theorem q001_access_as_the_act_says :
    MoneyLaundering.mayRead .otherStaff ⟨2020, 5, 15⟩ ⟨2025, 5, 15⟩ = true ∧ MoneyLaundering.mayRead .otherStaff ⟨2020, 5, 15⟩ ⟨2025, 5, 16⟩ = false ∧
    MoneyLaundering.mayRead .controlBody ⟨2020, 5, 15⟩ ⟨2030, 5, 15⟩ = true ∧ MoneyLaundering.mayRead .legalDefence ⟨2020, 5, 15⟩ ⟨2030, 5, 15⟩ = true := by decide

/-! Q002: Alta de clientes con responsabilidad pública y de sus familiares -/

/-- Clause 4: the account manager himself opens the account; the director of the office only hears of it afterwards. -/
def q002AuthorisedByNextManagementLevel : Bool := false

theorem q002_authorisation_of_management_missing :
    ¬ (MoneyLaundering.politicianMeasures (.localCouncil 72000 false) .spouse none ⟨2026, 2, 17⟩ = true → q002AuthorisedByNextManagementLevel = true) := by decide

/-! Q003: Información de costes en órdenes telefónicas -/

theorem q003_costs_may_follow :
    (ClientInformation.DistanceSale.mk true true true true true).costsMayFollow .securitiesAgency = some true ∧
    ClientInformation.telephoneOrderAllowed .securitiesAgency true true = some true := by decide

theorem q003_professional_who_only_transmits :
    ClientInformation.costsOwed .securitiesAgency .professional .receptionTransmission = false ∧
    ClientInformation.costsOwed .securitiesAgency .professional .advice = true ∧
    ClientInformation.costsOwed .securitiesAgency .professional .portfolioManagement = true := by decide

theorem q003_aggregate_with_breakdown_on_request (c : ClientInformation.Costs) (asked : Bool) :
    (ClientInformation.CostNotice.mk c.total true asked asked).lawful c .securitiesAgency = some true := by
  cases asked <;> simp [ClientInformation.CostNotice.lawful, ClientClassification.ProviderKind.decreeBinds]

theorem q003_paper_free (t : NatCents) : ClientInformation.paperCharge .retail true t = 0 := by
  simp [ClientInformation.paperCharge, ClientInformation.paperOwed]

/-! Q004: Agrupación de inversores en proyectos de capital -/

theorem q004_later_grouping_foreseen :
    SecuritiesOffers.laterGroupingLawful true = true ∧ SecuritiesOffers.laterGroupingLawful false = false ∧
    SecuritiesOffers.limitedCompanySharesOnPlatform = true ∧ SecuritiesOffers.Sheet.author .project = .promoter := by decide

/-! Q005: Apertura de cuentas de ahorro por internet -/

theorem q005_first_deposit_from_own_account :
    (MoneyLaundering.RemoteCustomer.mk false false true false false).accepted = true ∧
    (MoneyLaundering.RemoteCustomer.mk false false true false true).accepted = false := by decide

theorem q005_copy_within_a_month :
    MoneyLaundering.identityCopyDue ⟨2026, 11, 2⟩ false = some ⟨2026, 12, 2⟩ ∧
    MoneyLaundering.course true .measuresImpossible = .endAndExamine := by decide

/-! Q006: Ingresos de efectivo en ventanilla: not covered (value date) -/

/-! Q007: Testamentarías -/

theorem q007_nothing_before_the_tax :
    Tax.EstateHandover.mayHandOver .financialIntermediary .nothing = some false ∧
    Tax.EstateHandover.mayHandOver .financialIntermediary .paid = some true ∧
    Tax.EstateHandover.mayHandOver .financialIntermediary .exemptionDeclared = some true ∧
    Tax.EstateHandover.mayHandOver .financialIntermediary .authorisedByOffice = some true := by decide

theorem q007_cheque_for_the_tax :
    (Tax.EstateHandover.ForTheTax.mk true true true (euros 4318) (euros 4318)).free = true := by decide

theorem q007_balances_on_the_day_of_death (d : Date) : BankAccounts.heirMayAsk true d d = true := by
  simp [BankAccounts.heirMayAsk]

/-! Q008: Cuenta de Ahorro e Inversión Financia Europa -/

theorem q008_signed_before_the_order (m r : Option Date) (o : SavingsInvestmentAccount.Opening) :
    SavingsInvestmentAccount.mayOfferOrSign ⟨none, m, r⟩ ⟨2026, 12, 14⟩ = false ∧
    SavingsInvestmentAccount.openingLawful ⟨none, m, r⟩ ⟨2026, 12, 14⟩ .securitiesFirm o = false :=
  ⟨rfl, SavingsInvestmentAccount.no_order_no_account m r _ _ o⟩

/-! Q009: Oferta pública de adquisición -/

/-- Clause 4 forbids any revocation; by the rule every day before the last is open for it. -/
theorem q009_acceptance_stays_revocable (today : Date) (h : today < ⟨2026, 12, 21⟩) :
    TakeoverBids.acceptanceRevocable today ⟨2026, 12, 21⟩ = true := by simp [TakeoverBids.acceptanceRevocable, h]

/-! Q010: Órdenes sobre acciones cotizadas sin asesoramiento -/

theorem q010_execution_only :
    SuitabilityAppropriateness.testFor .retail .execution ⟨true, true, true, true, true, true, true⟩ = .none ∧
    SuitabilityAppropriateness.testFor .retail .execution ⟨true, false, false, true, true, true, true⟩ = .none ∧
    (SuitabilityAppropriateness.Instrument.listedShares false).nonComplex = some true := by decide

/-! Q011: Retribución variable de los asesores -/

theorem q011_bonus_for_one_fund : (Inducements.StaffScheme.mk true true false).lawful = false := by decide

/-! Q012: Nueva política de ejecución de órdenes -/

theorem q012_silence_is_no_express_consent :
    OrderExecution.mayExecute .securitiesCompany ⟨true, true, true, true, false⟩ false = some false := by decide

/-! Q013: Protección de los fondos de los usuarios: not covered -/

/-! Q014: Comisiones de fondos incluidos en carteras gestionadas -/

theorem q014_set_off_against_the_fee (x surplus : NatCents) (h : 0 < x) (told prompt : Bool) :
    (Inducements.Receipt.mk (x + surplus) surplus x prompt told).lawful .portfolioManager = some false := by
  have : x ≠ 0 := Nat.pos_iff_ne_zero.mp h
  simp [Inducements.Receipt.lawful, ClientClassification.ProviderKind.decreeBinds, this]

/-! Q015: Colocación de obligaciones subordinadas de capital de nivel 2 -/

theorem q015_fifteen_per_cent_too_much (total : NatCents) :
    SuitabilityAppropriateness.mayMarketToRetail ⟨.tier2, euros 1000, total, total * 60 / 100, 74, ⟨2026, 9, 1⟩⟩ true .sale
      ⟨euros 200000, euros 30000, euros 30000, .established⟩ = false := by
  have h : (SuitabilityAppropriateness.RetailPurchase.mk (euros 200000) (euros 30000) (euros 30000) .established).meetsRequirement = false := by decide
  have d : ¬ ((⟨2026, 9, 1⟩ : Date) < SuitabilityAppropriateness.lawStart) := by decide
  have u : ¬ euros 100000 ≤ euros 1000 := by decide
  have o : (SuitabilityAppropriateness.Offer.sale == .exchangeOrCompensation true) = false := by decide
  simp [SuitabilityAppropriateness.mayMarketToRetail, h, d, u, o]

/-! Q016: Revisión de clientes tratados como profesionales a petición propia -/

/-- 310 000 euros and fewer operations than the average of ten a quarter: at most the experience is left. -/
theorem q016_no_longer_two_of_three (ops : Fin 4 → Nat) (months : Nat) (h : ops 0 + ops 1 + ops 2 + ops 3 < 40) :
    (ClientClassification.Assessment.mk ops (euros 310000) months).twoOfThree = false := by
  have a : (ClientClassification.Assessment.mk ops (euros 310000) months).active = false := by
    simp only [ClientClassification.Assessment.active, decide_eq_false_iff_not]; omega
  have w : (ClientClassification.Assessment.mk ops (euros 310000) months).wealthy = false := by
    show decide (euros 500000 < euros 310000) = false
    decide
  simp [ClientClassification.Assessment.twoOfThree, a, w]

theorem q016_retail_at_once (s : ClientClassification.Service) (subject : Nat) :
    (ClientClassification.Client.mk .naturalPerson (some .general) true false false false).classFor s subject = .retail ∧
    ClientClassification.reclassificationDue (some .ownRecords) = true :=
  ⟨ClientClassification.ceased_is_retail _ s subject rfl rfl, rfl⟩

/-! Q017: Solicitudes de cambio a cliente profesional -/

theorem q017_wealth_alone (f : Finding) :
    (ClientClassification.Request.mk true true .general true true true ⟨fun _ => 2, euros 612000, 0⟩ f).mayBeAccepted = false := by
  cases f <;> decide

/-! Q018: Descubiertos tácitos en cuentas de particulares -/

theorem q018_three_times_the_legal_rate :
    Civil.Interest.legalRate ⟨2026, 11, 30⟩ = some 325 ∧ Civil.Interest.overdraftRateAllowed (3 * 325) ⟨2026, 11, 30⟩ = some false := by decide

/-! Q019: Compra de acciones con financiación de la sociedad -/

theorem q019_new_loan_needs_the_test :
    SuitabilityAppropriateness.testFor .retail .execution ⟨true, true, false, true, true, true, true⟩ = .appropriateness := by decide

/-! Q020: Contratación a distancia de planes individuales -/

theorem q020_no_withdrawal_from_pension_plans (performed notary : Bool) :
    DistanceFinancialServices.mayWithdraw .pensionPlan performed notary = false := by simp [DistanceFinancialServices.mayWithdraw]

theorem q020_sale_and_later_move :
    PensionPlans.saleLawful true true true true true false false = true ∧ PensionPlans.mayMove .individualOrAssociated false .silent false = true ∧
    DistanceFinancialServices.paperOnRequest true = true := by decide

/-! Q021: Solicitudes de cuenta de pago básica -/

theorem q021_who_gets_a_basic_account :
    BankAccounts.mustOpenBasic .lawfulResident true true false false = true ∧ BankAccounts.mustOpenBasic .asylumSeeker true true false false = true ∧
    BankAccounts.mustOpenBasic .cannotBeExpelled true true false false = true := by decide

theorem q021_grounds_of_refusal (s : BankAccounts.Status) :
    BankAccounts.mustOpenBasic s true true false true = false ∧ BankAccounts.mustOpenBasic s true false false false = false := by
  cases s <;> decide

set_option maxRecDepth 4000 in
theorem q021_answer_within_ten_working_days :
    BankAccounts.refusalToldBy .plain ⟨2026, 5, 4⟩ = ⟨2026, 5, 18⟩ := by decide

/-! Q022: Información a depositantes sobre el Fondo de Garantía -/

theorem q022_couple_wholly_covered (day : Date) :
    ClientAssets.depositFundPays .ordinary (euros 200000 / 2) [] 0 day = euros 100000 := by
  simp [ClientAssets.depositFundPays, ClientAssets.Depositor.covered, ClientAssets.guaranteeLimit, euros]

theorem q022_price_of_a_home_three_months :
    ClientAssets.depositFundPays .ordinary 0 [⟨euros 400000, ⟨2026, 2, 2⟩⟩] 0 ⟨2026, 5, 2⟩ = euros 400000 ∧
    ClientAssets.depositFundPays .ordinary 0 [⟨euros 400000, ⟨2026, 2, 2⟩⟩] 0 ⟨2026, 5, 3⟩ = euros 100000 := by decide

theorem q022_securities_apart_and_exclusions :
    ClientAssets.bankSecuritiesGuarantee .ordinary (euros 150000) = euros 100000 ∧ ClientAssets.Product.isDeposit .promissoryNoteOfBank = false ∧
    ClientAssets.Depositor.covered .financialEntity = false := by decide

/-! Q023: Control de aportaciones anuales -/

theorem q023_employer_does_not_use_up_the_limit :
    PensionPlans.contributionAcceptable ⟨euros 1500, euros 2400, 0, 0, false⟩ = true ∧
    PensionPlans.contributionAcceptable ⟨euros 1500, euros 8500, 0, 0, false⟩ = true ∧
    PensionPlans.contributionAcceptable ⟨euros 1501, 0, 0, 0, false⟩ = false := by decide

theorem q023_excess_back_before_30_june (over : NatCents) :
    PensionPlans.excessBackInTime 2026 ⟨2027, 6, 29⟩ = true ∧ PensionPlans.excessBackInTime 2026 ⟨2027, 6, 30⟩ = false ∧
    PensionPlans.refund over = over := ⟨by decide, by decide, rfl⟩

/-! Q024: Movilización de derechos a otras gestoras -/

theorem q024_no_charge_for_moving :
    PensionPlans.movingChargeLawful .individualOrAssociated false (euros 15) 0 true = false := by decide

/-! Q025: Reembolsos del fondo Pasarela Asia Emergente -/

theorem q025_cut_off_hours :
    InvestmentFunds.distributorCutOffLawful (13 * 60) (15 * 60) = true ∧ InvestmentFunds.pricedAfterDays (15 * 60 - 1) (15 * 60) = 0 ∧
    InvestmentFunds.pricedAfterDays (15 * 60 + 1) (15 * 60) = 1 := by decide

theorem q025_five_days_for_special_investments (p : Place) (d : Date) :
    InvestmentFunds.payBy p d (decide (500 < 3800)) = adminDaysExpiry p d 5 := by simp [InvestmentFunds.payBy]

theorem q025_notice_above_300000 (amount : NatCents) (h : euros 300000 < amount) :
    InvestmentFunds.noticeMayBeAsked true amount 0 false .unassessed = true := by simp [InvestmentFunds.noticeMayBeAsked, h]

end SpanishLaw.Tests.ProceduresSecond.Part1
