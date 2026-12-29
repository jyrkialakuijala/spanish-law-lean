import SpanishLaw.Business.ClientClassification
import SpanishLaw.Business.ClientInformation
import SpanishLaw.Business.ClientAssets
import SpanishLaw.Business.InvestmentFunds
import SpanishLaw.Business.PensionPlans
import SpanishLaw.Business.FinancialGuarantees
import SpanishLaw.Business.Inducements
import SpanishLaw.Business.SuitabilityAppropriateness
import SpanishLaw.Business.OrderExecution
import SpanishLaw.Business.MoneyLaundering
import SpanishLaw.Business.SecuritiesOffers
import SpanishLaw.Business.InvestmentAdvertising
import SpanishLaw.Business.InvestmentServices
import SpanishLaw.Business.ComplaintsHandling
import SpanishLaw.Labour.Whistleblowing
import SpanishLaw.Public.DataProtection

namespace SpanishLaw.Tests.Procedures.Part2

open SpanishLaw.Core
open SpanishLaw.Business

/-! P026 Linde Alta: professional on request, the declaration is clause 9 of the contract -/

theorem p026_declaration_inside_contract (a : ClientClassification.Assessment) (f : Finding) :
    (ClientClassification.Request.mk true true (.only 1) true true false a f).mayBeAccepted = false :=
  ClientClassification.declaration_in_contract_fails _ rfl

/-! P027 Sierra Quebrada: recordings of conversations without an order erased after 90 days -/

/-- A client asked for a price or began an order that was never placed, over the firm's lines. -/
def p027Call : ClientInformation.Conversation := ⟨true, true, false, true⟩

theorem p027_unplaced_order_calls_erased_too_early :
    p027Call.mustBeRecorded = true ∧
    (⟨2027, 2, 1⟩ : Date).addDays 90 < ClientInformation.recordKeptUntil ⟨2027, 2, 1⟩ false := by decide

/-! P028 Alameda del Pisuerga: investor guarantee fund -/

theorem p028_joint_account_fully_covered :
    ClientAssets.guaranteeLimit = euros 100000 ∧
    ClientAssets.investorFundPays .ordinary [⟨15000000, 2⟩] = euros 75000 := by decide

theorem p028_insiders_not_covered (as : List ClientAssets.Account) :
    ClientAssets.investorFundPays .insiderOfFirm as = 0 := by
  simp [ClientAssets.investorFundPays, ClientAssets.Investor.coveredByInvestorFund]

/-! P029 Cumbre Baja: redemptions paid on the tenth working day -/

theorem p029_redemption_paid_late :
    InvestmentFunds.payBy .plain ⟨2026, 2, 2⟩ false < adminDaysExpiry .plain ⟨2026, 2, 2⟩ 10 ∧
    InvestmentFunds.payBy .plain ⟨2026, 2, 2⟩ true < adminDaysExpiry .plain ⟨2026, 2, 2⟩ 10 := by decide

/-! P030 Almaden Prevision: contributions ten years old -/

theorem p030_ten_year_withdrawal_allowed :
    PensionPlans.payable .individualOrAssociated .tenYears ⟨2016, 1, 15⟩ ⟨2026, 1, 15⟩ = true ∧
    PensionPlans.payable .individualOrAssociated .tenYears ⟨2016, 1, 15⟩ ⟨2026, 1, 14⟩ = false ∧
    PensionPlans.payable .individualOrAssociated .tenYears ⟨2018, 1, 15⟩ ⟨2026, 1, 15⟩ = false ∧
    PensionPlans.mayContributeMeanwhile .tenYears false false false = some true := by decide

theorem p030_paid_in_time (p : Place) (papers : Date) :
    adminDaysExpiry p papers 7 = PensionPlans.payBy p papers none := rfl

/-! P031 Banco Pena Trevinca: pledge of listed shares by a company -/

theorem p031_pledge_valid_and_appropriation_allowed :
    (FinancialGuarantees.Collateral.mk .legalPerson .financial .securities .pledge true true true).valid = true ∧
    FinancialGuarantees.mayEnforceBy .appropriation .securities true true = true ∧
    FinancialGuarantees.mayEnforceBy .sale .securities true true = true ∧
    FinancialGuarantees.hurdleBinds .priorNotice = false ∧ FinancialGuarantees.hurdleBinds .approval = false ∧
    FinancialGuarantees.hurdleBinds .publicAuction = false ∧
    FinancialGuarantees.collateralCovered .naturalPerson .financial = false := by decide

theorem p031_surplus_back_and_rest_owed (v d : NatCents) :
    (v - FinancialGuarantees.surplus v d) + FinancialGuarantees.stillOwed v d = d :=
  FinancialGuarantees.appropriation_is_neutral v d

/-! P032 Dehesa Mayor: residence for tax purposes. Not covered. -/

/-! P033 Banco Ladera Sur: persons with public responsibility. Not covered. -/

/-! P034 Orvallo Valores: professional on request for options on shares (subject 1) -/

/-- Irene Salcedo: four operations in the year, 330 000 + 210 000 euros, three years as derivatives trader. -/
def p034Irene : ClientClassification.Assessment := ⟨fun _ => 1, euros (330000 + 210000), 36⟩

theorem p034_client_may_be_accepted :
    (ClientClassification.Request.mk true true (.only 1) true true true p034Irene .established).mayBeAccepted = true ∧
    p034Irene.active = false := by decide

theorem p034_retail_for_other_products (s : ClientClassification.Service) :
    (ClientClassification.Client.mk .naturalPerson (some (.only 1)) false false false false).classFor s 2 = .retail :=
  ClientClassification.partial_request_is_partial _ s 1 2 (by decide) rfl rfl

/-! P035 Farallon: research account -/

def p035Account : Inducements.ResearchAccount :=
  { fundedByClientCharge := true, budgetSetAndReviewed := true, linkedToVolume := false, qualityAssessed := true
    writtenPolicyGivenToClients := true, budget := euros 120000, charged := euros 120000, spentOnInternalResearch := 0
    toldBudgetAndChargeBefore := true, toldTotalYearly := true, chargeAgreedInContract := true, surplusReturnedOrOffset := true }

theorem p035_research_account_allowed (j : Inducements.JointPayment) :
    Inducements.researchIsNoInducement .securitiesCompany .account p035Account j = some true := by
  have h : p035Account.lawful = true := by decide
  simp [Inducements.researchIsNoInducement, h, ClientClassification.ProviderKind.decreeBinds]

/-! P036 Banco Penaflorida: tier 2 bonds to retail clients, up to 15 % of the portfolio -/

/-- The bank's own example: portfolio of 200 000 euros, 30 000 in such instruments. Tranche of 60 % with 71 professionals. -/
theorem p036_fifteen_per_cent_too_much :
    SuitabilityAppropriateness.mayMarketToRetail
      ⟨.tier2, euros 1000, euros 100, euros 60, 71, ⟨2026, 10, 1⟩⟩ true .sale
      ⟨euros 200000, euros 30000, euros 30000, .established⟩ = false := by decide

/-! P037 Banco Marisma Alta: execution policy for corporate bonds -/

theorem p037_general_express_consent_suffices :
    OrderExecution.mayExecute .creditInstitution ⟨true, true, true, true, true⟩ false = some true ∧
    OrderExecution.mayExecute .creditInstitution ⟨true, true, true, true, false⟩ true = some true := by decide

/-- The instruction of the client prevails, also when the venue is dearer. -/
theorem p037_instruction_followed (c : ClientClassification.ClientClass) (s : OrderExecution.Side)
    (o : OrderExecution.Offer) (os : List OrderExecution.Offer) :
    OrderExecution.bestResult .creditInstitution ⟨c, s, some o.venue⟩ o os = some true := by
  have h : ClientClassification.ProviderKind.lawBinds .creditInstitution 222 = some true := by decide
  cases c <;> simp [OrderExecution.bestResult, h]

theorem p037_afterwards_and_review :
    (OrderExecution.Afterwards.mk true true true).lawful .retail = true ∧
    OrderExecution.noticeOfChangeDue true true = true ∧ OrderExecution.policyWatched true false false = true := by decide

/-! P038 Gestora Llano de Haro: files destroyed after seven years -/

/-- Relation ended on 1 March 2026. -/
theorem p038_destroyed_before_ten_years :
    civilExpiry ⟨2026, 3, 1⟩ (.years 7) < MoneyLaundering.keepUntil ⟨2026, 3, 1⟩ := by decide

/-! P039 Bahia Plana: staff must tell the firm before they report to the CNMV, or pay 3 000 euros -/

/-- READING: the notice, the disciplinary offence and the payment limit the rights of who reports outside the firm. -/
theorem p039_prior_notice_clause_not_allowed :
    Labour.Whistleblowing.clauseAllowed true = false ∧
    Labour.Whistleblowing.Route.externalChannel.proper = true ∧
    Labour.Whistleblowing.isRetaliation true true true false = true := by decide

/-! P040 Lomas de Urbion: advertised commercial paper of 364 days -/

def p040Offer (total : NatCents) : SecuritiesOffers.Offer :=
  { admissionToRegulatedMarket := false, commercialPaper := true, maturityDays := 364, totalTwelveMonths := total
    notifiedAbroad := false, byCreditInstitution := false, nonQualifiedPerState := 5000, minimumInvestment := euros 1000
    exemptUnderRegulation := false, advertisedToPublic := true, crowdfunding := false }

theorem p040_no_prospectus_and_firm_takes_part (total : NatCents) :
    SecuritiesOffers.prospectusRequired (p040Offer total) false = false ∧
    SecuritiesOffers.offerLawful (p040Offer total) false false true true true = true := by
  simp [SecuritiesOffers.offerLawful, SecuritiesOffers.prospectusRequired, SecuritiesOffers.Offer.shortPaper,
    SecuritiesOffers.firmsWorkDone, p040Offer]

theorem p040_advertising_allowed :
    (InvestmentAdvertising.Message.mk true false true false false true false false true false).lawful = true := by decide

/-! P041 Atalaya: reports in portfolio management. Not covered. -/

/-! P042 Encinar Mayor: commissions kept in non-independent advice -/

/-- 12 of 40 funds from third parties, at least two in each category. -/
def p042Shelf : Inducements.Shelf := ⟨[2], 12, 40⟩

theorem p042_commission_may_be_kept :
    p042Shelf.appropriate = true ∧
    (Inducements.Inducement.mk (.adviceOnWideRange p042Shelf) true false true true false).raisesQuality .securitiesCompany = some true ∧
    (Inducements.Inducement.mk .adviceWithYearlyReview true false true true false).raisesQuality .securitiesCompany = some true ∧
    Inducements.moneyBarred .advice false = false ∧
    (Inducements.Payment.mk false false true true true).lawful = true ∧
    Inducements.proofComplete .securitiesCompany true true = some true := by decide

theorem p042_all_notices_given :
    Inducements.noticesOwed .securitiesCompany false true = [.before, .exactAmountAfter, .yearlyIndividually] := by decide

/-! P043 Umbria Larga: data of dead clients refused to the heirs too -/

/-- An heir who asks for positions and movements, although the client forbade access. -/
theorem p043_heir_keeps_access_to_patrimonial_data :
    Public.DataProtection.mayAccessDataOfDeceased false true true true false = true := by decide

/-! P044 Arenales del Sur: commissions of fund managers set off against the management fee -/

/-- 250 euros received and set off against a fee of 900. -/
theorem p044_set_off_not_allowed :
    (Inducements.Receipt.mk (euros 250) 0 (euros 250) true true).lawful .securitiesCompany = some false := by decide

/-! P045 Garganta Honda: one agent for two firms of a group, pay over two levels -/

/-- An agent named after the checks; nothing in the text lets employees or advice firms be agents. -/
def p045Agent (c : InvestmentServices.FirmClass) : InvestmentServices.Agent :=
  { principal := c, principalNaturalPerson := false, agentIsAdviceFirm := false, employeeOfInvestmentFirm := false
    actsForOtherGroup := false, honourableAndCompetent := true, legalPersonFits := true, checkedBefore := true
    powerInMercantileRegister := true, inSupervisorsRegister := true, writtenContract := true }

theorem p045_agent_for_both_firms :
    (p045Agent .securitiesCompany).mayStart = some true ∧ (p045Agent .portfolioManager).mayStart = some true := by decide

theorem p045_two_levels_and_no_client_money :
    InvestmentServices.levelPayLawful 1 = true ∧ InvestmentServices.levelPayLawful 2 = true ∧
    (InvestmentServices.AgentAct.mk false false false false false true false false).lawful = true ∧
    InvestmentServices.FirmClass.securitiesCompany.mayHoldClientAssets = true ∧
    InvestmentServices.FirmClass.portfolioManager.mayHoldClientAssets = false := by decide

/-! P046 Robledal: breakdown of costs refused to smaller portfolios -/

theorem p046_breakdown_refused (c : ClientInformation.Costs) :
    (ClientInformation.CostNotice.mk c.total true true false).lawful c .securitiesCompany = some false := by
  simp [ClientInformation.CostNotice.lawful, ClientClassification.ProviderKind.decreeBinds]

/-! P047 Almenara Privada: custody in an unregulated third country -/

theorem p047_custody_abroad :
    (ClientAssets.Custodian.mk true false false false true).lawful .securitiesCompany .professional = some true ∧
    (ClientAssets.Custodian.mk true false false false true).lawful .securitiesCompany .retail = some false ∧
    (ClientAssets.Custodian.mk true false false true false).lawful .securitiesCompany .retail = some true := by decide

/-! P048 Costa Abrigo: listed shares by telephone, costs told afterwards -/

theorem p048_costs_may_follow :
    (ClientInformation.DistanceSale.mk true true true true true).costsMayFollow .securitiesAgency = some true ∧
    ClientInformation.telephoneOrderAllowed .securitiesAgency true true = some true ∧
    ClientInformation.paperCharge .retail true (euros 5) = 0 := by decide

/-- Execution only, provided that the rules on conflicts of interest are kept (not said in the text). -/
theorem p048_no_appropriateness_test :
    (SuitabilityAppropriateness.Instrument.listedShares false).nonComplex = some true ∧
    SuitabilityAppropriateness.testFor .retail .receptionTransmission ⟨true, false, false, true, true, true, true⟩ = .none := by decide

/-! P049 Encinar Real: bonus for selling the house fund although another product fits better -/

theorem p049_bonus_for_one_fund :
    (Inducements.StaffScheme.mk true true false).lawful = false := by decide

/-! P050 Ribera Honda: commercial offer with every decision on a complaint -/

theorem p050_offer_with_complaint_decision :
    ComplaintsHandling.boundByComplaintRules .securitiesCompany = some true ∧
    ComplaintsHandling.offerDuringComplaintAllowed false true = false := by decide

end SpanishLaw.Tests.Procedures.Part2
