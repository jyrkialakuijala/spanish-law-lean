import SpanishLaw.Business.ClientInformation
import SpanishLaw.Business.ComplaintsHandling
import SpanishLaw.Business.SuitabilityAppropriateness
import SpanishLaw.Business.BankAccounts
import SpanishLaw.Business.ClientAssets
import SpanishLaw.Business.InvestmentFunds
import SpanishLaw.Business.PaymentServices
import SpanishLaw.Business.PensionPlans
import SpanishLaw.Business.InvestmentServices
import SpanishLaw.Business.PrivateEquity
import SpanishLaw.Business.DistanceFinancialServices
import SpanishLaw.Business.Inducements
import SpanishLaw.Business.MoneyLaundering
import SpanishLaw.Labour.OralReportsAndSupervisors
import SpanishLaw.Public.DataProtection

namespace SpanishLaw.Tests.ProceduresSecond.Part2

open SpanishLaw.Core
open SpanishLaw.Business

/-! ## Q026 Recording of conversations with clients (S.V.) -/

/-- Clauses 1 to 5: calls recorded also without an operation, one notice beforehand, no telephone order without it, post and e-mail as other ways, written notes of meetings, telephones that can be recorded. -/
theorem q026_recording_lawful :
    (ClientInformation.Conversation.mk true true false true).mustBeRecorded = true ∧
    ClientInformation.telephoneOrderAllowed .securitiesCompany true true = some true ∧
    ClientInformation.telephoneOrderAllowed .securitiesCompany false true = some false ∧
    ClientInformation.orderProofOk .securitiesCompany .post false false false = some true ∧
    ClientInformation.orderProofOk .securitiesCompany .email false false false = some true ∧
    ClientInformation.orderProofOk .securitiesCompany .meeting true false true = some true ∧
    ClientInformation.deviceAllowed false true = true := by decide

/-- Clauses 6 to 8: five years, seven when the commission asks. -/
theorem q026_kept_five_or_seven_years (made : Date) :
    ClientInformation.recordKeptUntil made false = made.addYears 5 ∧ ClientInformation.recordKeptUntil made true = made.addYears 7 := ⟨rfl, rfl⟩

/-! ## Q027 Complaints (S.V.) -/

/-- Clause 4: the client must present the complaint again before the ombudsman. -/
theorem q027_repetition_demanded : (ComplaintsHandling.Receipt.mk true true true true).lawful = false := by decide

/-! ## Q028 Recommendation and order in one call (A.V.) -/

/-- Clauses 3, 4 and 6: statement at once after the contract, delay offered, consent given. Clauses 5 and 7: without consent, and in the office, beforehand. -/
theorem q028_later_statement_lawful :
    (SuitabilityAppropriateness.Statement.mk true true false true true true true).lawful (SuitabilityAppropriateness.reportsOwed .retail false) = true ∧
    (SuitabilityAppropriateness.Statement.mk true true true false false false false).lawful (SuitabilityAppropriateness.reportsOwed .retail false) = true ∧
    ClientInformation.telephoneOrderAllowed .securitiesAgency true true = some true := by decide

/-! ## Q029 Basic payment accounts (bank) -/

/-- Clause 3: an applicant who fulfils the legal conditions has a right to the account; the insurance is no condition of it, and none of its services. -/
theorem q029_account_due_without_insurance : BankAccounts.mustOpenBasic .lawfulResident true true false false = true := by decide

/-! ## Q030 Deposit of the money of clients (A.V.) -/

/-- Clauses 1 to 4: 144 000 of 240 000 euros with the bank of the group, over a fifth, but with the documented and notified assessment. -/
theorem q030_group_deposit_with_assessment :
    ClientAssets.groupDepositLawful .securitiesAgency (euros 144000) (euros 240000) false false = some false ∧
    ClientAssets.groupDepositLawful .securitiesAgency (euros 144000) (euros 240000) true true = some true ∧
    ClientAssets.depositLawful .securitiesAgency .euBank true false false false = some true := by decide

/-! ## Q031 Transfers from other fund managers (S.G.I.I.C.) -/

/-- Clause 2: request of Monday 6 July 2026; the law gives one working day, the procedure three. -/
theorem q031_forwarded_too_late :
    InvestmentFunds.destinationForwardsBy .plain ⟨2026, 7, 6⟩ = ⟨2026, 7, 7⟩ ∧
    InvestmentFunds.destinationForwardsBy .plain ⟨2026, 7, 6⟩ < adminDaysExpiry .plain ⟨2026, 7, 6⟩ 3 := by decide

/-! ## Q032 Reports of breaches (A.V.) -/

/-- Clause 4: compensation for going to the commission without telling the firm first. -/
theorem q032_no_compensation_for_report :
    Labour.OralReportsAndSupervisors.reproachHolds .cnmv .compensationForSkippingTheFirm .established = some false := by decide

/-! ## Q033 Collateral of futures and options accounts (S.V.) -/

/-- Clause 2: title transfer with retail clients. -/
theorem q033_title_transfer_retail : ClientAssets.Collateral.allowed .titleTransfer .securitiesCompany .retail = some false := by decide

/-! ## Q034 Insurers in portfolio management (S.G.C.) -/

/-- Clause 2: an insurer, whatever it confirms, is no eligible counterparty in portfolio management. -/
theorem q034_no_counterparty_in_portfolio_management (c : ClientClassification.Client) (subject : Nat) :
    c.classFor .portfolioManagement subject ≠ .eligibleCounterparty :=
  ClientClassification.no_counterparty_in_advice c subject .portfolioManagement rfl

/-! ## Q035 Changes of framework contracts (payment institution) -/

/-- Clauses 1 to 5: notice of 15 October 2026 for 1 January 2027, silence agreed as consent; the favourable change at once. The immediate change of the reference exchange rate (clause 6) is only in a comment of the module. -/
theorem q035_two_months_kept :
    PaymentServices.changeBinds ⟨2026, 10, 15⟩ ⟨2027, 1, 1⟩ false false false true = true ∧
    PaymentServices.changeBinds ⟨2026, 10, 15⟩ ⟨2027, 1, 1⟩ false false true true = false ∧
    PaymentServices.changeBinds ⟨2026, 10, 15⟩ ⟨2026, 10, 15⟩ true false false false = true := by decide

/-! ## Q036 Pension plan: contributions of ten years -/

/-- Clauses 1 to 4: March 2016 (even its last day) is free in April 2026, March 2019 (even its first) is not; contributions up to 2015 are free. -/
theorem q036_ten_years :
    PensionPlans.payable .individualOrAssociated .tenYears ⟨2016, 3, 31⟩ ⟨2026, 4, 1⟩ = true ∧
    PensionPlans.payable .individualOrAssociated .tenYears ⟨2019, 3, 1⟩ ⟨2026, 4, 30⟩ = false ∧
    PensionPlans.payable .individualOrAssociated .tenYears ⟨2015, 12, 31⟩ ⟨2026, 3, 30⟩ = true := by decide

/-- Clauses 5 and 7: seven working days, and contributions may go on. -/
theorem q036_payment_and_contributions (p : Place) (d : Date) :
    PensionPlans.payBy p d none = adminDaysExpiry p d 7 ∧ PensionPlans.mayContributeMeanwhile .tenYears false false false = some true := ⟨rfl, rfl⟩

/-! ## Q037 Network of agents (A.V.) -/

/-- Clause 4: cash of clients in the hands of the agent until the next working day, everything else in order. -/
theorem q037_agent_takes_cash : (InvestmentServices.AgentAct.mk true false false false false true true true).lawful = false := by decide

/-! ## Q038 Private equity fund (S.G.E.I.C.) -/

/-- Clause 3: the declaration on the risks stands in the contract; 150 000 euros do not help. The wealth plays no part without advice. -/
theorem q038_no_paper_apart (wealth : NatCents) :
    PrivateEquity.mayBeMarketed .privateEquity ⟨false, euros 150000, false, false, wealth, true, false, false, false⟩ = false := by
  simp [PrivateEquity.mayBeMarketed, PrivateEquity.Investor.byAmount, PrivateEquity.Investor.byAdvice, PrivateEquity.Investor.special]

/-! ## Q039 Account contracted in the application (bank) -/

/-- Clause 4: waiver of the right to withdraw from a distance contract. -/
theorem q039_waiver_void :
    (DistanceFinancialServices.Deal.mk true true true false).governed = true ∧
    DistanceFinancialServices.mayWithdraw .other false false = true ∧ DistanceFinancialServices.waiverValid = false := by decide

/-! ## Q040 Lending of securities of clients (S.V.) -/

/-- Clauses 1 to 6: express signed consent on precise terms, collateral watched daily, individual accounts. -/
theorem q040_lending_lawful : (ClientAssets.Use.mk true true false false true true true true).lawful .securitiesCompany = some true := by decide

/-! ## Q041 Questionnaire before advice (E.A.F.) -/

/-- Clause 3: recommendation without the financial situation of the client, whatever he signs. -/
theorem q041_recommendation_without_financial_situation (f : Finding) :
    SuitabilityAppropriateness.mayRecommend ⟨true, false, true⟩ .retail f = false := by cases f <;> decide

/-! ## Q043 Replacement of the depositary within the group (S.G.I.I.C.) -/

/-- Clauses 2 and 3: same group and continuity, so neither notice of thirty days nor right to leave free, although there is an exit fee of 1 per cent, itself within the cap. -/
theorem q043_no_separation_right :
    InvestmentFunds.noticeThirtyDaysAhead (.managerOrDepositaryReplaced true true) false = false ∧
    InvestmentFunds.separationRight (.managerOrDepositaryReplaced true true) true = false ∧ InvestmentFunds.entryExitWithinCap 100 0 = true := by decide

/-- Clause 6: the group is no obstacle with the procedure against conflicts. -/
theorem q043_group_depositary_with_procedure :
    InvestmentFunds.depositaryLawful true true false true true = true ∧ InvestmentFunds.depositaryLawful true true false true false = false := by decide

/-! ## Q045 Complaints on payment services (payment institution) -/

/-- Clauses 3 and 4: fifteen working days, or a month with a provisional answer in time. -/
theorem q045_answer_in_time (p : Place) (d : Date) :
    ComplaintsHandling.paymentAnswerBy p d false = adminDaysExpiry p d 15 ∧ ComplaintsHandling.paymentAnswerBy p d true = civilExpiry d (.months 1) := ⟨rfl, rfl⟩

/-- Clause 2: receipt with date, hour, content and key. -/
theorem q045_receipt_lawful : (ComplaintsHandling.Receipt.mk true true true false).lawful = true := by decide

/-! ## Q046 Transfers under analysis (bank) -/

/-- Clause 4: the client is told that the operation is being examined. Clause 3 (group in Spain) is allowed. -/
theorem q046_client_told_of_examination :
    MoneyLaundering.mayTell .client .unionOrEquivalent = false ∧ MoneyLaundering.mayTell .sameGroup .unionOrEquivalent = true := by decide

/-! ## Q047 Independent advice and third-party benefits (A.V.) -/

/-- Clauses 2 to 4: any commission is handed over whole, not netted, and told. -/
theorem q047_commission_handed_over (c : NatCents) :
    (Inducements.Receipt.mk c c 0 true true).lawful .securitiesAgency = some true := by
  simp [Inducements.Receipt.lawful, ClientClassification.ProviderKind.decreeBinds]

/-- Clauses 1 and 5 to 8: small benefits told beforehand; trips, tickets and equipment refused. -/
theorem q047_minor_benefits :
    Inducements.Benefit.acceptable .training .securitiesAgency true true = some true ∧
    Inducements.Benefit.acceptable .smallHospitality .securitiesAgency true true = some true ∧
    Inducements.Benefit.acceptable .information .securitiesAgency true true = some true ∧
    Inducements.Benefit.acceptable .large .securitiesAgency true true = some false ∧
    (Inducements.IndependentAdviser.mk true false false true).mayCallItselfIndependent = true := by decide

/-! ## Q048 Personal data in an account for minors (bank) -/

/-- Clause 4: a child of twelve cannot consent alone to the commercial profile. -/
theorem q048_consent_at_twelve : Public.DataProtection.consentOfMinor ⟨2014, 6, 1⟩ ⟨2026, 9, 1⟩ false = .parentsOrGuardian := by decide

/-! ## Q049 Card payments that were not authorised (bank) -/

/-- Clause 3: told on Monday 9 March 2026, refund due on the 10th; the procedure takes ten working days. No agreement with a consumer changes it. -/
theorem q049_refund_too_late :
    PaymentServices.refundBy .plain ⟨2026, 3, 9⟩ false = some ⟨2026, 3, 10⟩ ∧ (⟨2026, 3, 10⟩ : Date) < adminDaysExpiry .plain ⟨2026, 3, 9⟩ 10 ∧
    PaymentServices.mayDepart .consumer .refundUnauthorised = false := by decide

/-! ## Q050 Management fee of a fund (S.G.I.I.C.) -/

/-- Clause 3: a reference period of three years, under the least of five. The rates of clauses 1 and 6 are within the caps. -/
theorem q050_reference_period_too_short :
    InvestmentFunds.resultsFeePayable true 3 = false ∧ (InvestmentFunds.ManagementFee.mk 135 900).withinCap = true ∧
    InvestmentFunds.depositaryWithinCap .financialFund 10 false = true := by decide

/-! ## Q042, Q044: not covered, see the list of results. -/

end SpanishLaw.Tests.ProceduresSecond.Part2
