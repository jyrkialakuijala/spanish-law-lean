import SpanishLaw.Public.AdministrativeCourts
import SpanishLaw.Criminal.Procedure
import SpanishLaw.Business.Avoidance
import SpanishLaw.Business.Restructuring
import SpanishLaw.Public.Animals
import SpanishLaw.Public.Telecommunications
import SpanishLaw.Civil.Condominium
import SpanishLaw.Business.CopyrightContracts
import SpanishLaw.Labour.Whistleblowing
import SpanishLaw.Public.ProcurementPerformance
import SpanishLaw.Civil.LatePayment
import SpanishLaw.Family.Wills
import SpanishLaw.Public.RegionalCivilStatus
import SpanishLaw.Labour.SeniorManagers
import SpanishLaw.Civil.AcquisitionByPossession
import SpanishLaw.Business.CustomerService
import SpanishLaw.Public.Subsidies
import SpanishLaw.Business.DebtRelief
import SpanishLaw.Civil.Carriage
import SpanishLaw.Civil.Associations
import SpanishLaw.Public.Arbitration
import SpanishLaw.Business.Copyright
import SpanishLaw.Tax.CashPayments

namespace SpanishLaw.Tests.Diverse.Part4

open SpanishLaw.Core

-- V076 Admission of a claim for the protection of fundamental rights
open SpanishLaw.Public.AdministrativeCourts in
/-- Notified on 24 July 2026: August counts, the ten days ended on 7 August; the claim came on 8 September, long after the day of grace. -/
theorem v076_rights_claim_late :
    RightsOccasion.lastDay .plain (.direct ⟨2026, 7, 24⟩) = ⟨2026, 8, 7⟩ ∧
    ¬ (⟨2026, 9, 8⟩ : Date) ≤ fileUntil .plain (RightsOccasion.lastDay .plain (.direct ⟨2026, 7, 24⟩)) ∧
    admissible true true (.act true true) false
      (decide ((⟨2026, 9, 8⟩ : Date) ≤ fileUntil .plain (RightsOccasion.lastDay .plain (.direct ⟨2026, 7, 24⟩)))) = false := by decide

-- V077 Order in preliminary criminal proceedings
open SpanishLaw.Criminal.Procedure in
/-- The expert report was ordered in time, the hearing of the witness was not. -/
theorem v077_report_valid_witness_not :
    investigationEnds ⟨2025, 2, 3⟩ [] = ⟨2026, 2, 3⟩ ∧ measureValid ⟨2025, 2, 3⟩ [] ⟨2026, 1, 29⟩ ∧
    ¬ measureValid ⟨2025, 2, 3⟩ [] ⟨2026, 2, 16⟩ := by decide

-- V078 Judgment on the avoidance of a gift in insolvency
/-- The notice of negotiations reaches back to the gift of April 2023. -/
def v078Case : SpanishLaw.Business.Avoidance.Case :=
  { acted := ⟨2023, 4, 20⟩, applied := ⟨2026, 1, 20⟩, declared := ⟨2026, 2, 2⟩,
    notice := some ⟨⟨2025, 3, 10⟩, ⟨2025, 9, 10⟩, false⟩, act := .gift, shield := .nothing, plan := none,
    detrimentProven := false, detrimentDisproven := true, fraudProven := false }

open SpanishLaw.Business.Avoidance in
theorem v078_gift_rescinded :
    v078Case.rescinded = true ∧ inPeriod ⟨2023, 4, 20⟩ ⟨2026, 1, 20⟩ ⟨2026, 2, 2⟩ none = false ∧
    v078Case.act.detriment = .conclusive := by decide

/-- The extension by three months ends on the day that the judgment gives. -/
theorem v078_extension_end :
    civilExpiry (SpanishLaw.Business.Restructuring.Notice.firstEnd ⟨⟨2025, 3, 10⟩, none⟩) (.months 3) = ⟨2025, 9, 10⟩ := by decide

-- V079 Sale of a dog
open SpanishLaw.Public.Animals in
/-- Sold from another centre than that of its birth at three months: four are needed. -/
theorem v079_puppy_too_young (buyerChecked : Bool) :
    (Sale.mk .registeredBreeder .dog true true true false ⟨2026, 8, 2⟩ ⟨2026, 11, 5⟩ false buyerChecked).lawful = false ∧
    (⟨2026, 8, 2⟩ : Date).addMonths 4 = ⟨2026, 12, 2⟩ := by cases buyerChecked <;> decide

-- V080 Internet access and laying of a duct
open SpanishLaw.Public.Telecommunications in
/-- First term of 24 months, free leaving after the extension, separate instalments of 36 months for the connection only. -/
theorem v080_terms_allowed :
    effective true false false true = some true ∧ termAllowed .consumer 24 false = true ∧
    freeToLeave .consumer .will true = some true ∧ termAllowed .consumer 36 true = true ∧ 36 * euros 35 = euros 1260 := by decide

-- V081 Note on the avoidance of a gift of land
def v081Case : SpanishLaw.Business.Avoidance.Case :=
  { acted := ⟨2023, 4, 10⟩, applied := ⟨2025, 5, 28⟩, declared := ⟨2025, 6, 16⟩,
    notice := some ⟨⟨2025, 2, 3⟩, ⟨2025, 5, 3⟩, false⟩, act := .gift, shield := .nothing, plan := none,
    detrimentProven := false, detrimentDisproven := false, fraudProven := false }

theorem v081_gift_rescinded :
    v081Case.rescinded = true ∧
    SpanishLaw.Business.Restructuring.Notice.effectsEnd ⟨⟨2025, 2, 3⟩, none⟩ = ⟨2025, 5, 3⟩ := by decide

-- V082 Meeting of a condominium on a porter
/-- Three owners in arrears with 14 per cent are left out of all numbers. -/
def v082Vote : SpanishLaw.Civil.Condominium.Vote := ⟨17, 86, 17, 86, 11, 52, 6, 34, 0, 0⟩

open SpanishLaw.Civil.Condominium in
theorem v082_porter_approved :
    Topic.commonService.requirement = .threeFifths ∧ Topic.commonService.passes false false v082Vote ∧
    firstCallQuorum v082Vote ∧ calledInTime true ⟨2026, 5, 8⟩ ⟨2026, 5, 19⟩ .unassessed = some true := by decide

-- V083 Publishing contract
open SpanishLaw.Business.CopyrightContracts in
/-- Ten years and six more pass the fifteen years from the delivery of the text. -/
theorem v083_term_beyond_fifteen_years :
    let agreedEnd := (⟨2026, 11, 12⟩ : Date).addYears 16
    publishingEnds ⟨2026, 11, 12⟩ ⟨2026, 11, 12⟩ (some agreedEnd) false false = some ⟨2041, 11, 12⟩ ∧
    (⟨2041, 11, 12⟩ : Date) < agreedEnd := by decide

-- V084 Shared internal reporting system
open SpanishLaw.Labour.Whistleblowing in
theorem v084_sharing_and_terms_allowed :
    mayShare false true [248, 61] = true ∧ outsourcingAllowed false false true true true true = some true ∧
    receiptDue ⟨2026, 10, 1⟩ = (⟨2026, 10, 1⟩ : Date).addDays 7 ∧
    answerDue ⟨2026, 10, 1⟩ true false = (⟨2026, 10, 1⟩ : Date).addMonths 3 ∧
    answerDue ⟨2026, 10, 1⟩ false false = ((⟨2026, 10, 1⟩ : Date).addDays 7).addMonths 3 ∧
    answerDue ⟨2026, 10, 1⟩ true true = (⟨2026, 10, 1⟩ : Date).addMonths 6 ∧
    storage ⟨2026, 10, 1⟩ ⟨2027, 1, 2⟩ false false false true = .onlyAnonymousTrace := by decide

-- V085 Bond issue of a private limited company: not covered

-- V086 Second change of a municipal contract
open SpanishLaw.Public.ProcurementPerformance in
/-- Both foreseen changes together are 128,000 euros, more than 20 per cent of the initial 600,000. -/
theorem v086_changes_above_a_fifth (threshold : Nat) :
    changeAllowed (.foreseen true false) false false true (euros 600000) (euros 72000 + euros 56000) threshold = false := by
  simp [changeAllowed, euros]

-- V087 Supply of a press
open SpanishLaw.Civil.LatePayment in
/-- Verification within 28 days, payment 30 days after the acceptance; shown for acceptance on the last day. -/
theorem v087_payment_terms_allowed :
    applies .business .business .priceOfGoodsOrServices = true ∧
    verificationAllowed ⟨⟨2027, 1, 11⟩, some (28, ⟨2027, 2, 8⟩), some 30⟩ = true ∧
    lastDay ⟨⟨2027, 1, 11⟩, some (28, ⟨2027, 2, 8⟩), some 30⟩ = some ⟨2027, 3, 10⟩ ∧
    ceiling .otherBusiness .ordinary false = some (.days 60) ∧
    invoiceSentInTime ⟨2027, 1, 11⟩ ⟨2027, 1, 21⟩ = true ∧
    collectionCosts true false 0 = euros 40 := by decide

-- V088 Joint will of an Aragonese and a spouse under common law
open SpanishLaw.Public.RegionalCivilStatus in
/-- Four silent years in Zaragoza and the marriage leave her under the Civil Code, which forbids the joint will. -/
theorem v088_joint_will_void :
    acquired ⟨2022, 9, 1⟩ ⟨2026, 10, 8⟩ .nothing = false ∧
    afterMarriage .common (.special 1) false false = .common ∧
    SpanishLaw.Family.Wills.jointWillValid .common 2 false = some false := by decide

-- V089 Senior manager
open SpanishLaw.Labour.SeniorManagers in
/-- With a term of four years no more than three months of notice can be agreed; the clause asks for six. -/
theorem v089_notice_too_long : noticeMonths (some 6) (some 4) = 3 ∧ noticeMonths (some 6) (some 4) < 6 := by decide

-- V090 Ownership by possession
open SpanishLaw.Civil.AcquisitionByPossession in
/-- Six years of absence count for three, seven of presence make ten; a letter does not interrupt. -/
theorem v090_acquired_on_1_april_2026 :
    immovableAcquired ⟨true, true, true, true, false⟩ ⟨false, true⟩ ⟨84, [72]⟩ false = true ∧
    immovableAcquired ⟨true, true, true, true, false⟩ ⟨false, true⟩ ⟨83, [72]⟩ false = false ∧
    completeOn ⟨2013, 4, 1⟩ 6 = ⟨2019, 4, 1⟩ ∧ completeOn ⟨2019, 4, 1⟩ 7 = ⟨2026, 4, 1⟩ ∧
    interruptsPossession .letter = some false := by decide

-- V091 Emphyteusis: not covered

-- V092 Outsourced customer service
open SpanishLaw.Business.CustomerService in
/-- Complaints about bills are due in five days, not in eight working days; example of one received on 11 January 2027. -/
theorem v092_billing_answer_too_late (turnover balance : NatCents) :
    Company.covered ⟨none, true, 1400, turnover, balance⟩ = true ∧ adaptationEnds < (⟨2027, 1, 4⟩ : Date) ∧
    answerDue true none .billing = some (.days 5) ∧
    lastDay .plain ⟨2027, 1, 11⟩ (.days 5) = some ⟨2027, 1, 16⟩ ∧
    lastDay .plain ⟨2027, 1, 11⟩ (.workingDays 8) = some ⟨2027, 1, 21⟩ := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  simp [Company.covered, Company.large]

-- V093 Help to die: not covered (steps of the deliberation)

-- V094 Subcontract of a subsidised project
open SpanishLaw.Public.Subsidies in
/-- 24,000 euros are more than 20 per cent of the subsidy of 90,000, and that is above 60,000: prior authorisation is needed. -/
theorem v094_authorisation_needed : writtenAndAuthorised (euros 24000) (euros 90000) = true := by decide

-- V095 Discharge of debts
open SpanishLaw.Business.DebtRelief in
/-- Of 14,000 euros of tax 9,500 are discharged, not 10,000. -/
theorem v095_tax_discharge_too_high :
    Debt.discharged .nationalTax (euros 14000) true false = euros 9500 ∧
    Debt.discharged .nationalTax (euros 14000) true false < euros 10000 := by decide

-- V096 Framework agreement with monthly invoices
open SpanishLaw.Civil.LatePayment in
/-- A whole month cannot be put into one summary invoice; example of March 2026. -/
theorem v096_monthly_grouping_not_allowed :
    applies .business .business .priceOfGoodsOrServices = true ∧ summaryInvoiceDue ⟨2026, 3, 1⟩ 31 45 = none ∧
    (∀ m ∈ [28, 29, 30, 31], summaryInvoiceDue ⟨2026, 3, 1⟩ m 45 = none) := by decide

-- V097 Waiting money in road haulage
open SpanishLaw.Civil.Carriage in
/-- From 8:00 to 19:20 are 680 minutes; ten hours count at most. -/
theorem v097_waiting_money_right : hoursCounted 680 true = 10 ∧ waitingMoney (euros 20) 1 680 = euros 400 := by decide

-- V098 Volunteer of fourteen
open SpanishLaw.Civil.Associations in
theorem v098_minor_may_volunteer :
    completedAgeYears ⟨2012, 3, 11⟩ ⟨2026, 10, 6⟩ = 14 ∧ mayVolunteer 14 true true true false = true ∧
    agreementFormOk true true true = true ∧ Benefit.wage.owed = false ∧ Benefit.costs.owed = true ∧
    Benefit.accidentAndSicknessCover.owed = true ∧
    SpanishLaw.Public.Arbitration.arbitrable true false = true := by decide

-- V099 Sale of a painting by a gallery
open SpanishLaw.Business.Copyright in
theorem v099_no_resale_share :
    (⟨2026, 11, 10⟩ : Date) ≤ (⟨2024, 2, 12⟩ : Date).addYears 3 ∧
    Resale.share ⟨euros 9900, true, decide ((⟨2026, 11, 10⟩ : Date) ≤ (⟨2024, 2, 12⟩ : Date).addYears 3)⟩ = 0 ∧
    SpanishLaw.Business.CopyrightContracts.ownerMayReproduce = false := by decide

-- V100 Bathroom paid in cash
open SpanishLaw.Tax.CashPayments in
/-- Three payments of 900 euros are one operation of 2,700. -/
theorem v100_cash_forbidden :
    (Operation.mk .private_ .business false (euros 2700) (euros 2700) false).forbidden = true := by decide

end SpanishLaw.Tests.Diverse.Part4
