import SpanishLaw.Civil.Foundations
import SpanishLaw.Public.AdministrativeProcedure
import SpanishLaw.Public.AdministrativeReview
import SpanishLaw.Labour.DomesticWork
import SpanishLaw.Civil.Repurchase
import SpanishLaw.Public.Coasts
import SpanishLaw.Tax.VATDeduction
import SpanishLaw.Civil.Services
import SpanishLaw.Civil.LatePayment
import SpanishLaw.Business.FoodChain
import SpanishLaw.Public.RoadTraffic
import SpanishLaw.Business.CapitalChanges
import SpanishLaw.Business.Withdrawal
import SpanishLaw.Labour.ParentsAndLeave
import SpanishLaw.Labour.WageAttachment
import SpanishLaw.Criminal.Suspension
import SpanishLaw.Civil.Timeshare
import SpanishLaw.Business.Agency
import SpanishLaw.Business.WorkerCompanies
import SpanishLaw.Public.CivilService

namespace SpanishLaw.Tests.Diverse.Part1

open SpanishLaw.Core

section
open SpanishLaw.Civil.Foundations

-- V001 Deed of a foundation: a quarter paid at once, last payment on the last day of the five years
theorem v001_foundation_deed_in_order :
    endowmentEnough (euros 40000) false = true ∧
    paymentsInOrder (euros 40000) (euros 10000) (euros 10000) ⟨2026, 11, 18⟩ ⟨2031, 11, 18⟩ = true ∧
    boardComplete 3 = true ∧ Acceptance.publicDocument.valid = true ∧ mayBePaid true false true = true ∧
    dueToAims (euros 100) 0 0 0 = euros 70 ∧ spendBy ⟨2027, 12, 31⟩ = ⟨2031, 12, 31⟩ ∧
    Heir.otherFoundationOrLikeEntity.mayReceive true = true := by decide

-- V014 Minutes of a foundation: 195,000 of the 210,000 euros due were spent in time, the rest is to be spent in September 2026
theorem v014_income_of_2021_spent_too_late :
    dueToAims (euros 400000) (euros 100000) 0 0 = euros 210000 ∧ euros 195000 < euros 210000 ∧
    spendBy ⟨2021, 12, 31⟩ = ⟨2025, 12, 31⟩ ∧ ¬ (⟨2026, 9, 1⟩ : Date) ≤ spendBy ⟨2021, 12, 31⟩ := by decide
end

section
open SpanishLaw.Public.AdministrativeProcedure SpanishLaw.Public.AdministrativeReview

-- V002 Hierarchical appeal granted by a second silence and confirmed late
theorem v002_second_silence_confirmed :
    Request.silence (.application .other) true = .refused ∧
    lastDayToNotify .plain (.onRequest ⟨2026, 1, 14⟩) 3 0 0 = ⟨2026, 4, 14⟩ ∧
    appealInTime .plain (.silence ⟨2026, 4, 14⟩) ⟨2026, 5, 4⟩ = true ∧ Remedy.monthsToDecide .hierarchical = some 3 ∧
    lastDayToNotify .plain (.onRequest ⟨2026, 5, 4⟩) 3 0 0 = ⟨2026, 8, 4⟩ ∧
    lateDecisionLawful (Request.silence (.hierarchicalAppealAgainstSilence .other) true) true = true ∧
    lateDecisionLawful (Request.silence (.hierarchicalAppealAgainstSilence .other) true) false = false := by decide

-- V012 Traffic fine: only the thirty days of the criminal case stop the year; it ended on 12 March 2026
theorem v012_traffic_proceeding_lapsed :
    (⟨2025, 5, 5⟩ : Date).daysBetween ⟨2025, 6, 4⟩ = 30 ∧
    lastDayToNotify .plain (.exOfficio ⟨2025, 2, 10⟩) SpanishLaw.Public.RoadTraffic.lapseMonths 30 0 = ⟨2026, 3, 12⟩ ∧
    lastDayToNotify .plain (.exOfficio ⟨2025, 2, 10⟩) SpanishLaw.Public.RoadTraffic.lapseMonths 30 0 < ⟨2026, 3, 27⟩ ∧
    ExOfficio.burdensome.silence = .lapsed ∧ lateDecisionLawful ExOfficio.burdensome.silence false = false := by decide
end

section
open SpanishLaw.Labour.DomesticWork

-- V004 Live-in domestic work: 510 of 1,700 euros in kind leave 1,190 in cash, below the minimum wage of 2026 (1,221 euros)
theorem v004_cash_below_minimum_wage :
    monthlyPayValid (euros 1700) (euros 510) (euros 1221) = false ∧ 100 * euros 510 ≤ 30 * euros 1700 ∧
    euros 1700 - euros 510 < euros 1221 := by decide
end

section
open SpanishLaw.Civil.Repurchase

-- V005 Sale of a plot with a right to buy back for eight years and four more by silence
theorem v005_buy_back_beyond_ten_years :
    civilExpiry ⟨2026, 5, 15⟩ (.months (96 + 48)) = ⟨2038, 5, 15⟩ ∧ ends ⟨2026, 5, 15⟩ (some (96 + 48)) = ⟨2036, 5, 15⟩ ∧
    ends ⟨2026, 5, 15⟩ (some (96 + 48)) < civilExpiry ⟨2026, 5, 15⟩ (.months (96 + 48)) := by decide
end

section
open SpanishLaw.Public.Coasts

-- V006 Building licence by the sea: town land in 1988, 34 metres from the shore, outside the twenty metres
theorem v006_outside_protection_zone :
    Coastline.protectionWidth ⟨true, 0, none⟩ = 20 ∧ ruleAt ⟨true, 0, none⟩ 34 .dwelling = none ∧ passageKept 34 20 = true := by decide
end

section
open SpanishLaw.Tax.VATDeduction

/-- Facts of V007. -/
def v007Claim : UnpaidClaim :=
  ⟨⟨2025, 1, 10⟩, ⟨2025, 1, 10⟩, euros 30000, true, false, euros 3800000, true, true, 0, false, true, none⟩

-- V007 Unpaid invoice: the corrective invoice of 22 September 2026 comes after both windows (last day 10 July 2026)
theorem v007_corrective_invoice_too_late :
    small (euros 4000000) = true ∧ v007Claim.qualifies = true ∧ v007Claim.badDebtRelief ⟨2026, 7, 10⟩ = true ∧
    v007Claim.badDebtRelief ⟨2026, 9, 22⟩ = false ∧ ({ v007Claim with sellerTurnover := euros 4000000 }).badDebtRelief ⟨2026, 9, 22⟩ = false := by decide
end

section
open SpanishLaw.Civil.Services

-- V008 Professional company: two professionals among four directors, three are needed
theorem v008_board_without_professional_majority :
    (⟨7000, 7000, 4, 2, true⟩ : Company).compositionOk = false ∧ (⟨7000, 7000, 4, 3, true⟩ : Company).compositionOk = true := by decide
end

section
open SpanishLaw.Civil.LatePayment

-- V009 Supply of lettuce: a fortnight's invoice (1 to 15 November) paid 25 days after its close, on 10 December.
-- Too late from the first delivery (2 November) and also from the middle of the period.
theorem v009_fresh_food_paid_too_late :
    SpanishLaw.Business.FoodChain.governed .primaryProducer .distributor = true ∧
    ceiling .trader .freshOrPerishableFood false = some (.days 30) ∧ ceiling .trader .freshOrPerishableFood true = some (.days 30) ∧
    (⟨2026, 11, 15⟩ : Date).addDays 25 = ⟨2026, 12, 10⟩ ∧ (⟨2026, 11, 2⟩ : Date).daysBetween ⟨2026, 12, 10⟩ = 38 ∧
    (Ceiling.days 30).permits 38 = false ∧
    summaryInvoiceDue ⟨2026, 11, 1⟩ 15 30 = some ⟨2026, 12, 8⟩ ∧ (⟨2026, 12, 8⟩ : Date) < ⟨2026, 12, 10⟩ := by decide
end

section
open SpanishLaw.Business.CapitalChanges

-- V013 Reduction of capital for losses that leaves a legal reserve of 45,000 above a tenth of 300,000 euros
theorem v013_reserve_above_a_tenth :
    lossReductionAllowed .stock ⟨euros 600000, 30000000, euros 45000, 0⟩ (euros 300000) = false ∧
    lossReductionAllowed .stock ⟨euros 600000, 30000000, euros 30000, 0⟩ (euros 300000) = true := by decide
end

section
open SpanishLaw.Business.Withdrawal

/-- Facts of V016: a year with 200,000 euros of distributable profit and this dividend in euros. -/
def v016Year (dividend : Nat) : Year := ⟨euros 200000, euros 200000, euros dividend⟩

-- V016 No withdrawal for lack of dividends: 270,000 of 1,000,000 euros in five years are above a quarter
theorem v016_withdrawal_rightly_refused :
    mayWithdrawForDividends none false 17 true [v016Year 20000, v016Year 40000, v016Year 60000, v016Year 70000, v016Year 80000] = false ∧
    4 * euros 20000 < euros 200000 ∧ (⟨2026, 7, 6⟩ : Date) ≤ dividendWithdrawalUntil ⟨2026, 6, 12⟩ ∧ euros 1000000 ≤ 4 * euros 270000 := by decide
end

section
open SpanishLaw.Labour.ParentsAndLeave

-- V018 Birth of twins to a single mother: 34 weeks and two more for the second child; the firm grants 34
theorem v018_two_weeks_missing :
    birthWeeks ⟨2026, 12, 2⟩ true = some ⟨6, 22, 6⟩ ∧ (⟨6, 22, 6⟩ : BirthWeeks).total + extraWeeks 2 false true = 36 ∧
    ¬ clauseHolds ((⟨6, 22, 6⟩ : BirthWeeks).total + extraWeeks 2 false true) 34 := by decide
end

section
open SpanishLaw.Labour.WageAttachment

-- V019 Attachment of a wage and a pension: they are added and the minimum wage is left free once, 670.30 and not 182.40 euros
theorem v019_incomes_must_be_added :
    base [euros 1650, euros 1400] [] true = euros 3050 ∧ attachable .plain (euros 1221) (14 * euros 1221) 0 (euros 3050) = 67030 ∧
    attachable .plain (euros 1221) (14 * euros 1221) 0 (euros 1650) + attachable .plain (euros 1221) (14 * euros 1221) 0 (euros 1400) = 18240 ∧
    attachable .plain (euros 1221) (14 * euros 1221) 0 (base [euros 1650, euros 1400] [] true) ≠ 18240 := by decide
end

section
open SpanishLaw.Criminal.Punishment SpanishLaw.Criminal.Suspension

/-- Facts of V020. -/
def v020Case : Case :=
  ⟨[years 1 + months 10, years 1 + months 6], [], false, .established, .established, .established, .denied, false, .denied, .denied⟩

-- V020 Exceptional suspension of two sentences, 260 days of community work, three years
theorem v020_exceptional_suspension_in_order :
    ¬ v020Case.ordinary ∧ v020Case.exceptional ∧ v020Case.maySuspend ∧ minExceptionalWork v020Case.sum = 240 ∧
    minExceptionalWork v020Case.sum ≤ 260 ∧ 260 ≤ maxWorkDays v020Case.sum ∧
    (termMonths false false).1 ≤ 36 ∧ 36 ≤ (termMonths false false).2 ∧ (Breach.conduct .established).revokes = true := by decide
end

section
open SpanishLaw.Civil.Timeshare

/-- Facts of V021. -/
def v021Papers : Papers := ⟨⟨2026, 9, 2⟩, ⟨2026, 9, 2⟩, some ⟨2026, 9, 2⟩, some ⟨2026, 8, 24⟩⟩

-- V021 Timeshare with exchange: the joining fee is charged on 9 September, before the end of the withdrawal time on the 16th
theorem v021_exchange_fee_paid_in_advance :
    exchangeEndsWith true v021Papers v021Papers = ⟨2026, 9, 16⟩ ∧ advanceBanned .exchange v021Papers none ⟨2026, 9, 9⟩ = true ∧
    advanceBanned .timeshare v021Papers none ⟨2026, 9, 28⟩ = false := by decide
end

section
open SpanishLaw.Business.Agency

-- V022 End of an agency of five years: five months of notice, not before 31 August 2026
theorem v022_notice_too_short :
    indefinite true true = true ∧ civilExpiry ⟨2021, 3, 1⟩ (.months 60) ≤ ⟨2026, 3, 9⟩ ∧ noticeMonths 60 = 5 ∧
    endAfterNotice ⟨2026, 3, 9⟩ (noticeMonths 60) = ⟨2026, 8, 31⟩ ∧ (⟨2026, 5, 31⟩ : Date) < endAfterNotice ⟨2026, 3, 9⟩ (noticeMonths 60) := by decide

-- V023 Agency for three years with two years without competition
theorem v023_agency_contract_in_order :
    competitionClauseValid true true true 24 (some 36) = true ∧ mayAlsoWorkOn false false false = true ∧ mayAlsoWorkOn true false false = false ∧
    acceptanceDue ⟨2026, 5, 4⟩ = ⟨2026, 5, 19⟩ ∧ paymentDue ⟨2026, 5, 4⟩ = ⟨2026, 7, 31⟩ := by decide
end

section
open SpanishLaw.Business.WorkerCompanies

/-- Facts of V024: two founders with half each. -/
def v024Founders : List Share := [⟨.worker, euros 3000⟩, ⟨.worker, euros 3000⟩]

-- V024 Worker-owned company of two founders, who go down to a third within 36 months; one half-time employee against two full-time members
theorem v024_worker_company_in_order :
    qualifies v024Founders 900 3600 ⟨2026, 3, 9⟩ ⟨2029, 3, 1⟩ = true ∧
    qualifies [⟨.worker, euros 2000⟩, ⟨.worker, euros 2000⟩, ⟨.worker, euros 2000⟩] 900 3600 ⟨2026, 3, 9⟩ ⟨2030, 3, 1⟩ = true ∧
    classOf .worker = some "laboral" ∧ freeTransfer true false = true ∧ specialReserveDue (euros 6000) 0 (euros 1000) = euros 100 := by decide
end

section
open SpanishLaw.Public.CivilService

-- V025 Interim official: call within the three years, so she may stay until it is decided, at most until 20 December 2027
theorem v025_interim_may_stay :
    InterimGround.vacancy.maximumMonths = some 36 ∧
    mayStayUntil ⟨2023, 2, 14⟩ (some ⟨2026, 1, 20⟩) (some ⟨2024, 12, 20⟩) none = ⟨2027, 12, 20⟩ ∧
    (⟨2026, 2, 23⟩ : Date) ≤ mayStayUntil ⟨2023, 2, 14⟩ (some ⟨2026, 1, 20⟩) (some ⟨2024, 12, 20⟩) none ∧
    interimCompensation ⟨2023, 2, 14⟩ false true .coveredByCareerOfficial 45 (euros 80) (euros 2400) = 0 := by decide
end

end SpanishLaw.Tests.Diverse.Part1
