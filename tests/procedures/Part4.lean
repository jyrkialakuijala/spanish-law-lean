import SpanishLaw.Business.ClientAssets
import SpanishLaw.Business.ClientClassification
import SpanishLaw.Business.ClientInformation
import SpanishLaw.Business.ConflictsAndControl
import SpanishLaw.Business.FinancialGuarantees
import SpanishLaw.Business.Inducements
import SpanishLaw.Business.InvestmentFunds
import SpanishLaw.Business.InvestmentServices
import SpanishLaw.Business.MoneyLaundering
import SpanishLaw.Business.MoneyLaunderingControl
import SpanishLaw.Business.PensionPlans
import SpanishLaw.Business.PrivateEquity
import SpanishLaw.Business.SecuritiesOffers
import SpanishLaw.Business.SuitabilityAppropriateness
import SpanishLaw.Family.ActsForOthers
import SpanishLaw.Family.CapacitySupport
import SpanishLaw.Labour.Whistleblowing
import SpanishLaw.Tax.CashPayments
import SpanishLaw.Tax.InheritanceAndGift

namespace SpanishLaw.Tests.Procedures.Part4

open SpanishLaw.Core
open SpanishLaw.Business

-- P076 Information on the investor guarantee fund (illegal, clause 3)
/-- The client is told of 100 000 euros for each account; two such accounts of one investor are paid 100 000 in all. The information is therefore misleading. -/
theorem p076_cover_is_per_investor_not_per_account :
    ClientAssets.investorFundPays .ordinary [⟨euros 100000, 1⟩, ⟨euros 100000, 1⟩] = euros 100000 ∧
    ClientAssets.investorFundPays .ordinary [⟨euros 100000, 1⟩, ⟨euros 100000, 1⟩] ≠ euros 200000 ∧
    (ClientInformation.Message.mk false false false).lawful = false := by decide

-- P077 Inheritance, payment of the tax with the portfolio (legal)
/-- Only a cheque for the tax leaves the bank before payment is proved: the bank does not answer for the tax. -/
theorem p077_only_cheque_for_the_tax : Tax.InheritanceAndGift.bankAnswers true true = false ∧ Tax.InheritanceAndGift.bankAnswers false false = false := by decide

-- P078 Cash desk, cash meant for investment (legal)
/-- 12 000 euros in cash paid in at a bank: no ceiling, identified, and through the account not in the monthly report whatever the amount. -/
theorem p078_cash_deposit_lawful :
    (Tax.CashPayments.Operation.mk .private_ .business false (euros 12000) (euros 12000) true).forbidden = false ∧
    MoneyLaundering.mustIdentify .ordinary (euros 12000) false = true ∧
    (∀ a, MoneyLaundering.monthlyReport .bank (.cash true) a = false) ∧
    MoneyLaundering.monthlyReport .bank (.cash false) (euros 30000 + 1) = true ∧
    MoneyLaundering.monthlyReport .bank .declaredCash (euros 10000) = true := by
  refine ⟨by decide, by decide, fun a => by simp [MoneyLaundering.monthlyReport], by decide, by decide⟩

-- P079 Placing of transitory cash in a money market fund (illegal, clause 4)
/-- Silence for fifteen days is no express prior consent. -/
theorem p079_silence_is_no_consent :
    ClientAssets.depositLawful .securitiesCompany .qualifyingMoneyMarketFund true false true false = some false := by decide

-- P080 Special examination of operations (illegal, clause 4)
/-- The client may not be told that the order was reported. -/
theorem p080_client_told_of_report (s : MoneyLaundering.Seat) : MoneyLaundering.mayTell .client s = false := rfl

-- P081 Internal reporting channel (illegal, clause 2)
/-- Fund manager with 84 workers that files anonymous reports away unhandled. -/
theorem p081_anonymous_reports_refused (s : Labour.Whistleblowing.System) (h : s.has .anonymousReportsTaken = false) :
    (Labour.Whistleblowing.Body.privateEmployer 84).mustHaveSystem = true ∧ s.lawful = false ∧
    MoneyLaunderingControl.internalChannelProper false true true = false :=
  ⟨by decide, Labour.Whistleblowing.anonymous_reports_must_be_taken s h, by decide⟩

-- P082 Large redemptions of fund units (legal)
/-- Notice for more than 300 000 euros, and for 500 euros after 300 000 within ten days; none for an ordinary redemption; cut-off at 15:00; payment in three working days. -/
theorem p082_notice_and_payment_lawful :
    InvestmentFunds.noticeMayBeAsked true (euros 300000 + 1) 0 false .denied = true ∧
    InvestmentFunds.noticeMayBeAsked true (euros 500) (euros 300000) false .denied = true ∧
    InvestmentFunds.pricedAfterDays 901 900 = 1 ∧
    InvestmentFunds.payBy Place.plain ⟨2026, 2, 9⟩ false = adminDaysExpiry Place.plain ⟨2026, 2, 9⟩ 3 := by decide

-- P083 Yearly bonus of investment advisers (legal)
/-- The scheme pushes no instrument. A bonus of 30 % of the fixed pay, up to 50 000 euros, needs neither deferral nor instruments in any firm. -/
theorem p083_bonus_lawful (f : Inducements.PayingFirm) (fixed : Nat) (h : fixed * 30 / 100 ≤ euros 50000) :
    (Inducements.StaffScheme.mk false true false).lawful = true ∧
    (Inducements.VariablePay.mk (fixed * 30 / 100) (fixed + fixed * 30 / 100) 0 0 0 false).structureLawful f = true := by
  refine ⟨by decide, ?_⟩
  have h2 : fixed * 30 / 100 * 4 ≤ fixed + fixed * 30 / 100 := by omega
  simp only [Inducements.VariablePay.structureLawful, Inducements.exemptFromInstrumentsAndDeferral, decide_eq_true h, decide_eq_true h2,
    Bool.and_self, Bool.or_true, Bool.true_or]

-- P084 Admission of investors to a private equity fund (legal)
/-- The three routes: 100 000 euros with the paper apart, 18 000 of 180 000 euros on advice, employee with 3 000 euros. -/
theorem p084_investors_admitted :
    PrivateEquity.mayBeMarketed .privateEquity ⟨false, euros 100000, true, false, 0, true, false, false, false⟩ = true ∧
    PrivateEquity.mayBeMarketed .privateEquity ⟨false, euros 18000, false, true, euros 180000, true, false, false, false⟩ = true ∧
    PrivateEquity.mayBeMarketed .privateEquity ⟨false, euros 3000, false, false, 0, true, true, false, false⟩ = true ∧
    PrivateEquity.papersComplete false true true = true ∧ PrivateEquity.reportBy 2027 = ⟨2027, 6, 30⟩ := by decide

-- P085 Funds at the initiative of the client (legal)
/-- Non-structured UCITS, client's initiative, warning, credit only within the existing limit: no test is due. -/
theorem p085_execution_only :
    SuitabilityAppropriateness.testFor .retail .receptionTransmission ⟨true, true, true, true, true, true, true⟩ = .none ∧
    (SuitabilityAppropriateness.Instrument.ucits false).nonComplex = some true ∧ euros 15000 + euros 20000 ≤ euros 60000 := by decide

-- P086 From retail to professional on request (illegal, clause 3)
/-- 345 000 euros and two years in a post, without the operations: only one requirement of three. -/
theorem p086_portfolio_below_500000 :
    (ClientClassification.Assessment.mk (fun _ => 0) (euros 345000) 24).wealthy = false ∧
    (ClientClassification.Assessment.mk (fun _ => 0) (euros 345000) 24).twoOfThree = false := by decide

-- P087 Payments of third parties in portfolio management (legal)
/-- Everything received is handed over, nothing is set off, the client is told; seminars and a small lunch are acceptable, travel is not. -/
theorem p087_all_handed_over (x : NatCents) :
    (Inducements.Receipt.mk x x 0 true true).lawful .securitiesCompany = some true ∧
    Inducements.Benefit.acceptable .training .securitiesCompany true true = some true ∧
    Inducements.Benefit.acceptable .smallHospitality .securitiesCompany true true = some true ∧
    Inducements.Benefit.acceptable .large .securitiesCompany true true = some false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [Inducements.Receipt.lawful, ClientClassification.ProviderKind.decreeBinds]

-- P088 Moving a pension plan out (illegal, clause 4)
/-- Request received on 2 March 2026: a transfer on the twentieth working day is after the last day for an individual plan. -/
theorem p088_twenty_days_too_late :
    PensionPlans.managerAnswersForDelay (PensionPlans.movedBy Place.plain ⟨2026, 3, 2⟩ .individualOrAssociated false none)
      (adminDaysExpiry Place.plain ⟨2026, 3, 2⟩ 20) = true := by decide

-- P089 Clients with judicial support measures (legal)
/-- A representative curator sells listed shares without the court, unlisted ones only with it; gifts need it too. -/
theorem p089_curator_sales :
    Family.CapacitySupport.Act.needsCourt (.sellOrCharge .listedSecurities) = some false ∧
    Family.CapacitySupport.Act.needsCourt (.sellOrCharge .businessOrPreciousOrUnlisted) = some true ∧
    Family.CapacitySupport.Act.needsCourt (.gift false false) = some true := by decide

-- P090 Securities accounts of minors (illegal, clause 4)
/-- Child under sixteen, price not reinvested: the parents need the court to sell shares or bonds. Subscription rights are free. -/
theorem p090_sale_without_court :
    Family.ActsForOthers.parentsNeed false false (.sellOrCharge .listedSecurities) = .court ∧
    Family.ActsForOthers.parentsNeed false false (.sellOrCharge .unlistedSecurities) = .court ∧
    Family.ActsForOthers.parentsNeed false false (.sellOrCharge .subscriptionRight) = .alone := by decide

-- P091 Issue and sale of commercial paper (illegal, clause 4)
/-- Paper of 270 days, six million euros, advertised in press and radio, no authorised firm; whatever the number of persons approached. -/
theorem p091_no_authorised_firm (n : Nat) (p v s : Bool) :
    SecuritiesOffers.offerLawful ⟨false, true, 270, euros 6000000, false, false, n, euros 1000, false, true, false⟩ false p false v s = false :=
  SecuritiesOffers.advertised_paper_needs_firm _ (by simp [SecuritiesOffers.Offer.shortPaper]) rfl rfl p v s

-- P092 Placing of tier 2 bonds with retail clients (legal)
/-- 55 % for 62 professionals; 90 000 of 640 000 euros; and a tenth with 10 000 euros at least below the threshold. Example total: 100 million euros. -/
theorem p092_tier2_to_retail :
    let issue : SuitabilityAppropriateness.Issue := ⟨.tier2, euros 1000, euros 100000000, euros 55000000, 62, ⟨2026, 11, 2⟩⟩
    SuitabilityAppropriateness.mayMarketToRetail issue true .sale ⟨euros 640000, euros 90000, euros 90000, .established⟩ = true ∧
    SuitabilityAppropriateness.mayMarketToRetail issue true .sale ⟨euros 500000, euros 50000, euros 10000, .established⟩ = true ∧
    (∀ e, SuitabilityAppropriateness.testForSale .retail .execution e true = .suitability) :=
  ⟨by decide, by decide, fun e => SuitabilityAppropriateness.article209_beats_execution_only _ e⟩

-- P093 Loans to employees to buy listed shares (legal)
/-- A securities company authorised for it may lend to investors; a new credit means that appropriateness is tested and a copy given. -/
theorem p093_loan_and_test :
    (InvestmentServices.Provider.mk .securitiesCompany true [.execution, .creditToInvestors]).mayProvide .creditToInvestors = true ∧
    SuitabilityAppropriateness.testFor .retail .execution ⟨true, true, false, true, true, true, true⟩ = .appropriateness ∧
    SuitabilityAppropriateness.copyDue true = true := by decide

-- P094 Lending of securities of clients (legal)
/-- Common account, not all co-holders consent, but only the securities of those who signed are used, with controls, records and collateral. -/
theorem p094_lending_lawful :
    (ClientAssets.Use.mk true true true false true true true true).lawful .securitiesCompany = some true := by decide

-- P095 Personal dealing of the staff (illegal, clause 2)
/-- The senior managers are under no rule on personal dealing: the conflict with clients meets no measure, and a declaration of values changes nothing. -/
theorem p095_managers_without_measures (c : ConflictsAndControl.Conflict) (ho : c.opposite = .managersOrEmployees) (h : c.measuresTaken = false) :
    c.mayAct .securitiesAgency = some false := by
  simp [ConflictsAndControl.Conflict.mayAct, ConflictsAndControl.Opposite.relevant, ho, h, ClientClassification.ProviderKind.decreeBinds]

-- P096 Enforcement of pledges over listed bonds (legal)
/-- Pledge by a company to a bank; sale or agreed appropriation without notice, also in insolvency; the surplus of 42 000 euros goes back. -/
theorem p096_appropriation_lawful :
    (FinancialGuarantees.Collateral.mk .legalPerson .financial .securities .pledge true true true).valid = true ∧
    FinancialGuarantees.mayEnforceBy .appropriation .securities true true = true ∧ FinancialGuarantees.mayEnforceBy .sale .securities true true = true ∧
    FinancialGuarantees.hurdleBinds .priorNotice = false ∧ FinancialGuarantees.hurdleBinds .publicAuction = false ∧
    FinancialGuarantees.enforcementStopped .insolvencyDeclared false = false ∧
    FinancialGuarantees.surplus (euros 310000) (euros 268000) = euros 42000 := by decide

-- P097 Admission of non-financial enterprises (legal)
/-- 23 million of assets, 17 of sales, 2.6 of own funds: professional by law, with notice that more protection can be asked for. -/
theorem p097_large_enterprise :
    (ClientClassification.Nature.enterprise ⟨euros 23000000, euros 17000000, euros 2600000⟩).professionalByLaw = true ∧
    ClientClassification.mustTellOfHigherProtection (.enterprise ⟨euros 23000000, euros 17000000, euros 2600000⟩) = true ∧
    (ClientClassification.Client.mk (.enterprise ⟨euros 23000000, euros 17000000, euros 2600000⟩) none false true false false).classFor .execution 0 = .retail ∧
    (ClientClassification.Enterprise.mk (euros 20000000) 0 0).large = false := by decide

-- P098 Beneficial owners of legal persons (legal)
/-- Four equal partners: the directors; declaration and register suffice at average risk, not above it; unknown structure: no account. -/
theorem p098_beneficial_owner :
    MoneyLaundering.companyOwners false (List.replicate 4 ⟨2500, 2500, false⟩) = .theDirectors ∧
    MoneyLaunderingControl.ownerProved (MoneyLaunderingControl.ownerProof false false false) true true false = true ∧
    MoneyLaunderingControl.ownerProof true false false = .documents ∧ MoneyLaunderingControl.ownerProof false true false = .documents ∧
    MoneyLaunderingControl.ownerProof false false true = .documents ∧
    MoneyLaundering.course false .structureUnknown = .refuseAndExamine := by decide

-- P099 From paper to electronic form (legal)
/-- Notice on 4 January 2027, first electronic information on 15 March: more than eight weeks. Who asks for paper keeps it, free. -/
theorem p099_eight_weeks_kept :
    ClientInformation.mayStopPaper .securitiesCompany (some ⟨2027, 1, 4⟩) true true false ⟨2027, 3, 15⟩ = some true ∧
    ClientInformation.mayStopPaper .securitiesCompany (some ⟨2027, 1, 4⟩) true true true ⟨2027, 3, 15⟩ = some false ∧
    ClientInformation.paperOwed .retail true = true ∧ ClientInformation.paperCharge .retail true (euros 5) = 0 := by decide

-- P100 Estates, deposited securities: not covered (only the liability of the agency for the tax is in the project, no ban on handing over)

end SpanishLaw.Tests.Procedures.Part4
