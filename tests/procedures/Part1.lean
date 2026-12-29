import SpanishLaw.Family.CapacitySupport
import SpanishLaw.Business.ClientClassification
import SpanishLaw.Business.MoneyLaundering
import SpanishLaw.Business.InvestmentFunds
import SpanishLaw.Business.ComplaintsHandling
import SpanishLaw.Labour.Whistleblowing
import SpanishLaw.Business.SuitabilityAppropriateness
import SpanishLaw.Business.ClientInformation
import SpanishLaw.Public.DataProtection
import SpanishLaw.Public.Telecommunications
import SpanishLaw.Business.PaymentServices
import SpanishLaw.Business.InvestmentServices
import SpanishLaw.Business.PrivateEquity
import SpanishLaw.Business.ClientAssets
import SpanishLaw.Civil.Security

namespace SpanishLaw.Tests.Procedures.Part1

open SpanishLaw.Core
open SpanishLaw.Business

/-! P001: clients with a curator with powers of representation. Clause 4 sells unlisted shares on the curator's signature. -/
theorem p001_unlisted_shares_need_court :
    Family.CapacitySupport.Act.needsCourt (.sellOrCharge .businessOrPreciousOrUnlisted) = some true ∧
    Family.CapacitySupport.Act.needsCourt (.sellOrCharge .listedSecurities) = some false := by decide

/-! P002: municipalities as professional clients on request. -/
def p002Request : ClientClassification.Request where
  writtenRequestOfClient := true
  beforehand := true
  extent := .general
  writtenWarning := true
  writtenDeclaration := true
  declarationApartFromContract := true
  assessment := ⟨fun _ => 12, euros 3100000, 0⟩
  understandsRisks := .established

/-- Retail at first, accepted with two of the three requirements, assessed in the right person, no presumption of knowledge, retail again once the requirements are known to have ceased. -/
theorem p002_town_on_request_lawful :
    ClientClassification.Nature.professionalByLaw .localEntity = false ∧
    p002Request.mayBeAccepted = true ∧
    ClientClassification.assessedPerson true true = .personAuthorisedToDeal ∧
    ClientClassification.assessedPerson true false = .seniorManagement ∧
    ClientClassification.knowledgePresumed .localEntity true = false ∧
    ClientClassification.Client.classFor ⟨.localEntity, some .general, false, false, false, false⟩ .execution 0 = .professional ∧
    ClientClassification.Client.classFor ⟨.localEntity, some .general, true, false, false, false⟩ .execution 0 = .retail := by decide

/-! P003: persons with public responsibility. Clause 2 sends the parents through the ordinary procedure. -/
theorem p003_parents_need_enhanced_measures :
    MoneyLaundering.politicianMeasures .memberOfParliament .parent none ⟨2026, 1, 12⟩ = true ∧
    MoneyLaundering.politicianMeasures .memberOfParliament .brotherOrSister none ⟨2026, 1, 12⟩ = false := by decide

/-! P004: fees of investment funds. Clause 3: 1.90 % on capital together with 9 % on results. -/
theorem p004_mixed_fee_too_high :
    (InvestmentFunds.ManagementFee.mk 190 900).withinCap = false ∧ (InvestmentFunds.ManagementFee.mk 225 0).withinCap = true := by decide

/-! P005: admission of complaints at a fund manager. -/
theorem p005_admission_lawful :
    ComplaintsHandling.boundByComplaintRules .fundManager = some true ∧
    ComplaintsHandling.Channel.valid .telephone = false ∧ ComplaintsHandling.Channel.valid .paperAtAnyBranch = true ∧
    ComplaintsHandling.Channel.valid .emailOfFirm = true ∧
    (ComplaintsHandling.Receipt.mk true true true false).lawful = true ∧
    ComplaintsHandling.completionBy ⟨2027, 1, 11⟩ = ⟨2027, 1, 21⟩ ∧
    ComplaintsHandling.refusalLawful .prescribedOrFiveYears true true = true ∧
    ComplaintsHandling.refusalLawful .pendingOrDecidedElsewhere true true = true ∧
    ComplaintsHandling.Decision.lawful ⟨true, true, false, false, false, true, true, true, ⟨2027, 2, 11⟩, ⟨2027, 2, 21⟩⟩
      .general ⟨2027, 1, 11⟩ = true := by decide

/-! P006: internal reporting system of a securities company with 130 employees. -/
/-- `has` is true for what the procedure says and for what it is silent on; the numbers are those of clauses 1, 3 and 5. -/
def p006System : Labour.Whistleblowing.System := ⟨fun _ => true, some 7, 7, 3, some 3, true⟩

theorem p006_reporting_system_lawful :
    (Labour.Whistleblowing.Body.privateEmployer 130).mustHaveSystem = true ∧ p006System.lawful = true ∧
    Labour.Whistleblowing.Recipient.personConcerned.mayLearnIdentity true = false ∧
    Labour.Whistleblowing.Route.proper .externalChannel = true := by decide

/-! P007: complaints on payments at a bank. -/
theorem p007_payment_terms_lawful (p : Place) (d : Date) :
    ComplaintsHandling.paymentAnswerBy p d false = adminDaysExpiry p d 15 ∧
    ComplaintsHandling.paymentAnswerBy p d true = civilExpiry d (.months 1) := ⟨rfl, rfl⟩

theorem p007_example_lawful :
    ComplaintsHandling.Decision.lawful ⟨true, true, false, false, false, true, true, true, ⟨2026, 6, 4⟩, ⟨2026, 6, 4⟩⟩
      (.paymentService .plain true) ⟨2026, 5, 4⟩ = true := by decide

/-! P008: advice to insurers and pension funds, professional by law. -/
theorem p008_professional_advice_lawful :
    ClientClassification.Nature.professionalByLaw .regulatedFinancialEntity = true ∧
    ClientClassification.Client.classFor ⟨.regulatedFinancialEntity, none, false, false, false, false⟩ .advice 0 = .professional ∧
    SuitabilityAppropriateness.mayRecommend ⟨false, true, true⟩ .professional .established = true ∧
    SuitabilityAppropriateness.omittableInDescription true false = ⟨true, true, false⟩ ∧
    SuitabilityAppropriateness.reportsOwed .professional false = false ∧
    SuitabilityAppropriateness.reportsOwed .professional true = true ∧
    SuitabilityAppropriateness.Statement.lawful ⟨false, false, false, false, false, false, false⟩
      (SuitabilityAppropriateness.reportsOwed .professional false) = true ∧
    SuitabilityAppropriateness.Switch.lawful ⟨true, true, false⟩ .advice
      (SuitabilityAppropriateness.reportsOwed .professional false) = true ∧
    ClientInformation.costsOwed .securitiesCompany .professional .advice = true := by decide

/-! P009: telephone campaign without consent. Clause 3 consults the exclusion lists only after the campaign. -/
theorem p009_lists_not_consulted_before (onList : Bool) :
    Public.DataProtection.marketingNotBarred false false onList = false ∧
    Public.Telecommunications.salesCallAllowed false false .established = some true := by cases onList <;> decide

/-! P010: payments not authorised. Clause 4 refunds only after an analysis of ten working days. -/
theorem p010_refund_too_late :
    PaymentServices.refundBy .plain ⟨2026, 2, 2⟩ false = some ⟨2026, 2, 3⟩ ∧
    (⟨2026, 2, 3⟩ : Date) < adminDaysExpiry .plain (adminDaysExpiry .plain ⟨2026, 2, 2⟩ 10) 1 := by decide

/-! P011: defender of the member of pension plans: not covered (who pays the defender). -/
/-! P012: crowdfunding of limited companies: not covered (days to reflect, tests of the investor). -/

/-! P013: agents. Clause 4 passes the client's money through the agent's account. -/
theorem p013_money_through_agent :
    (InvestmentServices.AgentAct.mk true false false false false true false false).lawful = false ∧
    (InvestmentServices.AgentAct.mk false false false false false true false false).lawful = true := by decide

/-! P014: derivatives for retail clients at the branch. Clause 5 replaces the handwritten words by a printed text with a box. -/
theorem p014_ticked_box_is_not_handwriting :
    SuitabilityAppropriateness.Instrument.nonComplex .derivative = some false ∧
    (SuitabilityAppropriateness.duties .notAppropriate true false).handwriting = [.notAppropriate] ∧
    SuitabilityAppropriateness.captureLawful .paper .tickedBox = false ∧
    SuitabilityAppropriateness.captureLawful .paper .filledInByFirm = false := by decide

/-! P015: opening of accounts at a distance. -/
theorem p015_remote_opening_lawful :
    (MoneyLaundering.RemoteCustomer.mk false false true false false).accepted = true ∧
    (MoneyLaundering.RemoteCustomer.mk false false true false true).accepted = false ∧
    (MoneyLaundering.RemoteCustomer.mk false false false false false).accepted = false ∧
    MoneyLaundering.identityCopyDue ⟨2026, 1, 19⟩ false = some ⟨2026, 2, 19⟩ ∧
    MoneyLaundering.course true .measuresImpossible = .endAndExamine ∧
    MoneyLaundering.keepUntil ⟨2026, 1, 19⟩ = ⟨2036, 1, 19⟩ := by decide

/-! P016: private equity fund for clients who are not professional. Clause 3 puts the declaration on the risks inside the contract. -/
theorem p016_risk_declaration_inside_contract :
    PrivateEquity.mayBeMarketed .privateEquity ⟨false, euros 100000, false, false, 0, true, false, false, false⟩ = false ∧
    PrivateEquity.mayBeMarketed .privateEquity ⟨false, euros 100000, true, false, 0, true, false, false, false⟩ = true := by decide

/-! P017: listed shares bought with a new loan of the firm. Clause 5 leaves out the appropriateness test. -/
theorem p017_new_loan_needs_test :
    (SuitabilityAppropriateness.ExecutionOnly.mk true true false true true true true).exempt = false ∧
    SuitabilityAppropriateness.testFor .retail .execution ⟨true, true, false, true, true, true, true⟩ = .appropriateness := by decide

/-! P018: collateral of small companies, retail clients. Clause 3 transfers the ownership. -/
theorem p018_title_transfer_barred :
    ClientAssets.Collateral.allowed .titleTransfer .securitiesCompany .retail = some false := by decide

/-! P019: complaints at a bank. Clause 5 gives two months for securities, funds and advice. -/
theorem p019_two_months_too_long :
    ComplaintsHandling.Matter.decisionBy .general ⟨2027, 1, 11⟩ = ⟨2027, 2, 11⟩ ∧
    ComplaintsHandling.Decision.lawful ⟨true, true, false, false, false, true, true, true, ⟨2027, 3, 11⟩, ⟨2027, 3, 21⟩⟩
      .general ⟨2027, 1, 11⟩ = false := by decide

/-! P020: personal transactions of the staff: not covered. -/

/-! P021: custody at the place chosen by the client. Clause 4 allows an unregulated third country to retail clients. -/
theorem p021_unregulated_custody_for_retail :
    (ClientAssets.Custodian.mk true false false false false).lawful .securitiesCompany .retail = some false := by decide

/-! P022: advice at the branches of a cooperative bank. Clause 5 sends the statement of suitability after the purchase. -/
theorem p022_statement_after_face_to_face_sale :
    ClientClassification.ProviderKind.lawBinds .creditInstitution 204 = some true ∧
    SuitabilityAppropriateness.Statement.lawful ⟨true, true, false, false, false, true, false⟩
      (SuitabilityAppropriateness.reportsOwed .retail false) = false := by decide

/-! P023: loans to natural persons with a pledge of listed shares. In clause 4 the bank keeps the shares. -/
theorem p023_forfeiture_clause_void :
    Civil.Security.forfeitureClauseStands .pledge = false ∧
    (∀ appropriation valuation : Bool, Civil.Security.forfeitureClauseStands
      (.financial ⟨Civil.Security.financialCollateralReaches true false true false, .securities, true, true, appropriation, valuation⟩) = false) := by
  decide

/-! P024: advice by telephone to retail clients of a securities company. -/
theorem p024_telephone_advice_lawful :
    ClientInformation.telephoneOrderAllowed .securitiesCompany true true = some true ∧
    SuitabilityAppropriateness.mayRecommend ⟨true, true, true⟩ .retail .established = true ∧
    SuitabilityAppropriateness.Statement.lawful ⟨true, true, false, true, true, true, true⟩ true = true ∧
    (ClientInformation.DistanceSale.mk true true true true true).costsMayFollow .securitiesCompany = some true ∧
    SuitabilityAppropriateness.Statement.lawful ⟨true, true, true, false, false, false, false⟩ true = true := by decide

/-! P025: fees of an equity fund. -/
theorem p025_fees_lawful :
    (InvestmentFunds.ManagementFee.mk 135 900).withinCap = true ∧ (InvestmentFunds.ManagementFee.mk 80 0).withinCap = true ∧
    InvestmentFunds.resultsFeePayable true 5 = true ∧
    InvestmentFunds.entryExitWithinCap 200 0 = true ∧ InvestmentFunds.entryExitWithinCap 300 0 = true ∧
    InvestmentFunds.noticeThirtyDaysAhead .feeSetOrRaised false = true ∧
    InvestmentFunds.separationRight .feeSetOrRaised true = true ∧
    InvestmentFunds.leaveFreeUntil ⟨2026, 3, 2⟩ = ⟨2026, 4, 1⟩ ∧
    InvestmentFunds.changeMayEnterFrom ⟨2026, 3, 2⟩ = ⟨2026, 4, 2⟩ := by decide

end SpanishLaw.Tests.Procedures.Part1
