import SpanishLaw.Business.SuitabilityAppropriateness
import SpanishLaw.Business.ClientAssets
import SpanishLaw.Business.ClientInformation
import SpanishLaw.Business.OrderExecution
import SpanishLaw.Business.Inducements
import SpanishLaw.Business.FinancialGuarantees
import SpanishLaw.Business.PaymentServices
import SpanishLaw.Business.MoneyLaundering
import SpanishLaw.Business.Leasing
import SpanishLaw.Business.DistanceContracts
import SpanishLaw.Public.DataProtection
import SpanishLaw.Public.Telecommunications
import SpanishLaw.Family.ActsForOthers
import SpanishLaw.Tax.FinancialReporting

namespace SpanishLaw.Tests.Procedures.Part3

open SpanishLaw.Core
open SpanishLaw.Business
open SpanishLaw.Business.ClientClassification (ClientClass ProviderKind Client)

/-! P051 Banco Cimarrona: channel without evaluation -/

/-- The order of step 2 for a convertible bond, every other condition of the exemption being met. -/
def p051_order (i : SuitabilityAppropriateness.Instrument) : SuitabilityAppropriateness.ExecutionOnly :=
  ⟨true, false, false, i.nonComplex == some true, true, true, true⟩

/-- A convertible bond is not non-complex, so the test of appropriateness is due; the bank does not make it. -/
theorem p051_convertible_needs_test :
    SuitabilityAppropriateness.Instrument.nonComplex .rightToSecurities = some false ∧
    (p051_order .rightToSecurities).exempt = false ∧
    SuitabilityAppropriateness.testFor .retail .execution (p051_order .rightToSecurities) = .appropriateness ∧
    ProviderKind.creditInstitution.lawBinds 205 = some true := by decide

/-! P052 Cala Bermeja: money of clients -/

/-- 35 % in the bank of the group with the disproportion demonstrated and the assessment notified. -/
theorem p052_group_deposit_lawful :
    ClientAssets.groupDepositLawful .securitiesAgency (euros 49000) (euros 140000) true true = some true ∧
    ClientAssets.depositLawful .securitiesAgency .euBank true false false false = some true := by decide

/-- A balance that is no longer transitory goes back, without an order of the client. -/
theorem p052_balance_goes_back : ClientAssets.balanceMustGoBack .securitiesAgency false false = true := by decide

/-! P053 Balcón del Tormes: portfolios of minors -/

/-- Steps 2 to 5: subscription rights, reinvestment, consent at sixteen in a public deed, and the court for the rest. -/
theorem p053_steps_match_article_166 :
    Family.ActsForOthers.parentsNeed false false (.sellOrCharge .subscriptionRight) = .alone ∧
    Family.ActsForOthers.parentsNeed false true (.sellOrCharge .listedSecurities) = .alone ∧
    Family.ActsForOthers.parentsNeed true false (.sellOrCharge .listedSecurities) = .alone ∧
    Family.ActsForOthers.parentsNeed false false (.sellOrCharge .listedSecurities) = .court ∧
    Family.ActsForOthers.Matter.representative ⟨0, true, false, false⟩ = .bothParents := by decide

/-! P054 Banco Cala Cerrada: declaration of tax residence -/

/-- An account asked for on 8 January 2026, without declaration, must be blocked from 9 April, not six months later. -/
theorem p054_must_be_blocked_after_ninety_days :
    Tax.FinancialReporting.accountBlocked ⟨2026, 1, 8⟩ ⟨2026, 4, 8⟩ none = false ∧
    Tax.FinancialReporting.accountBlocked ⟨2026, 1, 8⟩ ⟨2026, 4, 9⟩ none = true ∧
    Tax.FinancialReporting.accountBlocked ⟨2026, 1, 8⟩ ⟨2026, 9, 1⟩ none = true := by decide

/-! P055 Banco Salinas del Mar: change of account contracts -/

/-- Two months of notice and silence bind; a rejection keeps the change away; a lower fee works at once. -/
theorem p055_change_lawful :
    PaymentServices.changeBinds ⟨2026, 5, 4⟩ ⟨2026, 7, 4⟩ false false false true = true ∧
    PaymentServices.changeBinds ⟨2026, 5, 4⟩ ⟨2026, 7, 4⟩ false false true true = false ∧
    PaymentServices.changeBinds ⟨2026, 5, 4⟩ ⟨2026, 5, 4⟩ true false false false = true := by decide

/-! P056 Valdelomar: confirmation of operations -/

/-- The venue is not told to the retail client. -/
theorem p056_venue_not_told :
    (OrderExecution.Afterwards.mk false false false).lawful .retail = false ∧
    OrderExecution.orderRuleApplies .securitiesCompany .retail 219 = some true := by decide

/-! P057 Solana del Eresma: sales calls -/

/-- With prior consent the call is allowed and the exclusion lists need not be consulted. -/
theorem p057_calls_with_consent :
    Public.Telecommunications.salesCallAllowed false true .unassessed = some true ∧
    Public.DataProtection.marketingNotBarred true false true = true := by decide

/-- First and last hour of a working day of the campaign; the holiday of 12 October is out. -/
theorem p057_hours :
    DistanceContracts.callTimeOk .plain ⟨2026, 10, 5⟩ 600 = true ∧ DistanceContracts.callTimeOk .plain ⟨2026, 10, 30⟩ 1200 = true ∧
    DistanceContracts.callTimeOk .plain ⟨2026, 10, 12⟩ 600 = false := by decide

/-! P058 Alcotán Directo: execution only -/

/-- Listed shares and Treasury bills, own initiative, warning, no credit: no test is due. -/
theorem p058_execution_only_lawful :
    SuitabilityAppropriateness.Instrument.nonComplex (.listedShares false) = some true ∧
    SuitabilityAppropriateness.Instrument.nonComplex (.moneyMarket false false) = some true ∧
    SuitabilityAppropriateness.testFor .retail .execution ⟨true, false, false, true, true, true, true⟩ = .none := by decide

/-! P059 Quejigal: telephone orders -/

/-- The first order is taken before the client was told of the recording. -/
theorem p059_first_order_without_notice : ClientInformation.telephoneOrderAllowed .securitiesCompany false true = some false := by decide

/-! P060 Riberalta: data for advice -/

/-- Without the financial situation nothing may be recommended, whatever the client signs. -/
theorem p060_no_financial_data_no_advice (suitable : Finding) :
    SuitabilityAppropriateness.mayRecommend ⟨true, false, true⟩ .retail suitable = false := by
  cases suitable <;> decide

/-! P061 Prestacomún Meseta: crowdfunding for consumers -/

/-- Projects of consumers belong to the national regime, which does not reach across borders. -/
theorem p061_national_platform_across_borders :
    Leasing.platformFor true (euros 25000) = .national ∧ (Leasing.platformFor true (euros 25000)).acrossBorders = false := by decide

/-! P062 Cantil Blanco: queue of orders -/

/-- The general order received first (10.01) is executed after the equal one of private banking (10.05). -/
theorem p062_private_banking_first :
    OrderExecution.inTurn ⟨1001, 2, 0, false⟩ ⟨1005, 1, 0, false⟩ = false ∧
    OrderExecution.orderRuleApplies .creditInstitution .retail 218 = some true := by decide

/-! P063 Collado Real: enforcement of pledges -/

/-- A valid pledge of securities by a company; sale without prior notice or auction is allowed. -/
theorem p063_sale_allowed :
    (FinancialGuarantees.Collateral.mk .legalPerson .financial .securities .pledge true true true).valid = true ∧
    FinancialGuarantees.mayEnforceBy .sale .securities false false = true ∧
    FinancialGuarantees.hurdleBinds .priorNotice = false ∧ FinancialGuarantees.hurdleBinds .publicAuction = false := by decide

/-- 53 000 euros of proceeds for a debt of 50 000: 3 000 are owed to the client, whom the bank gives nothing. -/
theorem p063_small_surplus_kept :
    FinancialGuarantees.surplus (euros 53000) (euros 50000) = euros 3000 ∧
    (0 : NatCents) ≠ FinancialGuarantees.surplus (euros 53000) (euros 50000) := by decide

/-! P064 Puente Serrano: suspicious orders -/

/-- Abstention, execution with a report at once when abstention fails, sharing in the group in Spain, silence to the client. -/
theorem p064_instruction_lawful :
    MoneyLaundering.execution true false false = .abstain ∧
    MoneyLaundering.execution true true false = .executeAndReportAtOnce ∧
    MoneyLaundering.execution true false true = .executeAndReportAtOnce ∧
    MoneyLaundering.mayTell .sameGroup .unionOrEquivalent = true ∧
    MoneyLaundering.mayTell .client .unionOrEquivalent = false := by decide

/-! P065 Laguna Verde: appropriateness on the platform -/

/-- A copy of the evaluation is owed whenever one was made; the agency sends none. -/
theorem p065_copy_owed :
    SuitabilityAppropriateness.copyDue true = true ∧ ProviderKind.securitiesAgency.lawBinds 205 = some true := by decide

/-! P066 Hoz del Moro: consent outside trading venues -/

/-- Thirty days of silence are no express consent. -/
theorem p066_silence_no_consent :
    OrderExecution.mayExecute .securitiesCompany ⟨true, true, true, true, false⟩ false = some false := by decide

/-! P067 Estero Grande: common orders -/

/-- Allocation on the same day, in proportion, the firm behind its clients. That it is fair and harms nobody is assessed here. -/
theorem p067_allocation_lawful :
    OrderExecution.allocationLawful true true false = true ∧
    8000 * 6000 / 10000 = 4800 ∧ 8000 * 4000 / 10000 = 3200 := by decide

/-! P068 Serralta: professionals on request -/

/-- Once the firm knows, the client is retail at once, for every service, not in December. -/
theorem p068_retail_at_once (s : ClientClassification.Service) (subject : Nat) :
    (Client.mk .naturalPerson (some .general) true false false false).classFor s subject = .retail ∧
    ClientClassification.reclassificationDue (some .ownRecords) = true :=
  ⟨ClientClassification.ceased_is_retail _ s subject rfl rfl, rfl⟩

/-! P069 Loma Clara: commissions on funds -/

/-- Two funds of third parties in each of three categories, 6 of 30 in all. -/
def p069_shelf : Inducements.Shelf := ⟨[2, 2, 2], 6, 30⟩

/-- A fifth is less than a quarter: the range does not justify the commissions. -/
theorem p069_range_does_not_justify :
    p069_shelf.appropriate = false ∧
    (Inducements.Inducement.mk (.adviceOnWideRange p069_shelf) true false true true false).raisesQuality .securitiesCompany = some false ∧
    (Inducements.Payment.mk false false false true true).lawful = false := by decide

/-! P070 Ordesa Norte: listed warrants -/

/-- Negative result for a complex instrument: warning and the handwritten words of the document; then the order may be taken. -/
theorem p070_duties_met :
    SuitabilityAppropriateness.Instrument.nonComplex .rightToSecurities = some false ∧
    (SuitabilityAppropriateness.SpecialKind.otherDerivative true false false).hard = false ∧
    SuitabilityAppropriateness.duties .notAppropriate true false = ⟨true, false, false, [.notAppropriate]⟩ ∧
    SuitabilityAppropriateness.captureLawful .paper .writtenByHand = true ∧
    SuitabilityAppropriateness.copyDue true = true := by decide

/-! P072 Río Salobre: title transfer -/

/-- With professionals, assessed, told and proportionate; never with retail clients, who may pledge for their own debts. -/
theorem p072_title_transfer_lawful :
    (ClientAssets.TitleTransfer.mk true true .established).lawful .securitiesCompany .professional = some true ∧
    ClientAssets.Collateral.allowed .titleTransfer .securitiesCompany .professional = some true ∧
    ClientAssets.Collateral.allowed .forOwnDebts .securitiesCompany .retail = some true ∧
    (FinancialGuarantees.Collateral.mk .legalPerson .financial .securities .titleTransfer true true true).valid = true := by decide

/-! P073 Peña Tajada: recordings -/

/-- Notice once, no telephone without it, minutes of meetings, own devices barred, five or seven years. -/
theorem p073_recordings_lawful :
    ClientInformation.telephoneOrderAllowed .securitiesAgency true true = some true ∧
    ClientInformation.orderProofOk .securitiesAgency .meeting false false true = some true ∧
    ClientInformation.orderProofOk .securitiesAgency .email false false false = some true ∧
    ClientInformation.deviceAllowed true false = false ∧
    ClientInformation.recordKeptUntil ⟨2027, 1, 4⟩ false = ⟨2032, 1, 4⟩ ∧
    ClientInformation.recordKeptUntil ⟨2027, 1, 4⟩ true = ⟨2034, 1, 4⟩ := by decide

/-! P074 Marjal: paper for retail clients -/

/-- Paper that a retail client asked for is free; the firm takes 4 euros. -/
theorem p074_paper_is_free :
    ClientInformation.paperOwed .retail true = true ∧ ClientInformation.paperCharge .retail true (euros 4) = 0 ∧ euros 4 ≠ 0 := by decide

/-! P075 Brisamar: quarterly report -/

/-- The periodic report of a managed retail portfolio must say how the investment fits; here it is left out. -/
theorem p075_fit_must_be_in_report :
    SuitabilityAppropriateness.periodicFitReport .portfolioManagement false (SuitabilityAppropriateness.reportsOwed .retail false) = true := by decide

end SpanishLaw.Tests.Procedures.Part3
