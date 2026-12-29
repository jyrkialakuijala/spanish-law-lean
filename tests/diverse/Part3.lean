import SpanishLaw.Business.TradeMarks
import SpanishLaw.Business.PackageTravel
import SpanishLaw.Business.DistanceContracts
import SpanishLaw.Public.Arbitration
import SpanishLaw.Public.PreliminaryNegotiation
import SpanishLaw.Public.AdministrativeReview
import SpanishLaw.Public.LegalAid
import SpanishLaw.Public.Reproduction
import SpanishLaw.Public.LocalElections
import SpanishLaw.Public.Environment
import SpanishLaw.Labour.WorkingTime
import SpanishLaw.Labour.CollectiveDismissal
import SpanishLaw.Labour.Dismissal
import SpanishLaw.Family.CapacitySupport
import SpanishLaw.Family.PropertyRegime
import SpanishLaw.Family.Gifts
import SpanishLaw.Civil.MortgageCredit
import SpanishLaw.Civil.Timeshare
import SpanishLaw.Tax.InheritanceAndGift
import SpanishLaw.Tax.CorporateTax

/-! Blind matching, diverse set, part 3 (V051-V075). Only facts of the documents are defined here. -/

namespace SpanishLaw.Tests.Diverse.Part3

open SpanishLaw SpanishLaw.Core

-- V051 Renewal of a trade mark
/-- The mark expired on 8 April 2026; the request of 21 September is in the second three months, with the surcharge of 50 % that was paid. -/
theorem v051_renewal_late_but_good :
    Business.TradeMarks.expires ⟨2016, 4, 8⟩ 0 = ⟨2026, 4, 8⟩ ∧
    Business.TradeMarks.renewalAt ⟨2025, 10, 8⟩ (Business.TradeMarks.expires ⟨2016, 4, 8⟩ 0) ⟨2026, 9, 21⟩ = .late 50 ∧
    Business.TradeMarks.expires ⟨2016, 4, 8⟩ 1 = ⟨2036, 4, 8⟩ := by decide

theorem v051_appeal_one_month (p : Place) (n : Date) :
    Public.AdministrativeReview.lastDayOfAppeal p (.express n) = some (adminExpiry p n (.months 1)) := rfl

-- V052 Admission of an action to annul an award
/-- Award in the extended time; action within two months of the notice of the clarification; the ground is one of the act; it stops no enforcement. -/
theorem v052_annulment_in_time :
    (⟨2026, 5, 4⟩ : Date) ≤ Public.Arbitration.awardBy ⟨2025, 9, 29⟩ 2 false none ∧
    (⟨2026, 5, 14⟩ : Date) ≤ Public.Arbitration.expiry .plain ⟨2026, 5, 5⟩ (.days 10) ∧
    (⟨2026, 5, 22⟩ : Date) ≤ Public.Arbitration.expiry .plain ⟨2026, 5, 14⟩ (Public.Arbitration.Request.answerTime false .clarification) ∧
    Public.Arbitration.annulmentUntil .plain ⟨2026, 5, 5⟩ (some (.clarification, ⟨2026, 5, 22⟩)) = some ⟨2026, 7, 22⟩ ∧
    (⟨2026, 7, 17⟩ : Date) ≤ ⟨2026, 7, 22⟩ ∧
    Public.Arbitration.Ground.beyondSubmission.annuls = true := by decide

theorem v052_enforcement_goes_on (c d : NatCents) (h : 0 < c) : Public.Arbitration.enforcementStays true 0 c d = false :=
  Public.Arbitration.asking_alone_stops_nothing c d h

theorem v052_attempt_made :
    Public.PreliminaryNegotiation.attemptValid ⟨.conciliation, .certificateOfThirdPerson, true, none, some ⟨2026, 6, 30⟩⟩ ⟨2026, 7, 17⟩ = some true := by decide

-- V053 Free legal aid
/-- Three members and a recognised large family: three times the index, and not two and a half times. -/
theorem v053_within_the_limit :
    Public.LegalAid.Applicant.person.test = some .household ∧
    Public.LegalAid.withinLimit (euros 7200) (euros 20700) (.family 3 true) = true ∧
    Public.LegalAid.withinLimit (euros 7200) (euros 20700) (.family 3 false) = false ∧
    Public.LegalAid.means (euros 7200) (euros 20700) (.family 3 true) .denied = some .qualifies ∧
    Public.LegalAid.daysToChallenge = 10 := by decide

-- V054 Overtime of a year
/-- 45 hours made good by rest in time do not count; 75 paid ones are below eighty; the price is above the ordinary hour. -/
theorem v054_overtime_within_eighty :
    (⟨2026, 4, 14⟩ : Date) ≤ Labour.WorkingTime.restBy ⟨2026, 2, 1⟩ ∧
    (Labour.WorkingTime.Overtime.mk 0 (Labour.WorkingTime.hours 45) (Labour.WorkingTime.hours 75)).within
      (Labour.WorkingTime.hours 1760) (Labour.WorkingTime.hours 1760) = true ∧
    Labour.WorkingTime.overtimeHour 1560 (some 1950) = 1950 ∧
    Labour.WorkingTime.dailyMax false none = Labour.WorkingTime.hours 9 := by decide

-- V055 Sale of a common flat by a married minor
/-- The husband is nineteen, so the consent of the two spouses is enough. -/
theorem v055_parents_not_needed :
    Family.CapacitySupport.marriedMinorNeedsParents (decide (18 ≤ 19)) = false ∧
    Family.Gifts.mayMarry 17 true = true ∧
    Family.PropertyRegime.CommonAct.saleOrMortgage.needsBoth = true := by decide

-- V057 Rise of the price of a package
/-- Nine per cent, told 26 days before departure: the traveller had the choice, and accepted. -/
theorem v057_rise_accepted :
    Business.PackageTravel.Rise.effect ⟨true, true, ⟨2026, 10, 5⟩, euros 2400, euros 216⟩ ⟨2026, 10, 31⟩ = .choice ∧
    Business.PackageTravel.stays .accepts = true ∧ Business.PackageTravel.stays .silent = false := by decide

theorem v057_reduction (fall costs : NatCents) : Business.PackageTravel.reductionOwed true fall costs = fall - costs := rfl

-- V058 Refusal of a withdrawal from a distance sale
/-- Never informed: twelve months after the end of the first fourteen days, so until 24 November 2026. The refusal is wrong. -/
theorem v058_withdrawal_was_in_time :
    Business.DistanceContracts.hasRight .distance none .none = true ∧
    Business.DistanceContracts.withdrawalEnds (Business.DistanceContracts.withdrawalDays .distance)
      (Business.DistanceContracts.Object.inParts ⟨2025, 11, 10⟩).start none = ⟨2026, 11, 24⟩ ∧
    Business.DistanceContracts.inTime (Business.DistanceContracts.withdrawalDays .distance)
      (Business.DistanceContracts.Object.inParts ⟨2025, 11, 10⟩).start none ⟨2026, 11, 20⟩ = true := by decide

-- V060 Insemination after the death of the husband
/-- 10 March 2026 is more than twelve months after 3 February 2025. -/
theorem v060_after_the_twelve_months :
    Public.Reproduction.useAfterDeath ⟨2025, 2, 3⟩ ⟨2026, 3, 10⟩ true true false false = false ∧
    Public.Reproduction.useAfterDeath ⟨2025, 2, 3⟩ ⟨2026, 2, 3⟩ true true false false = true := by decide

-- V061 Extension of the time for the inheritance tax
/-- Asked before 10 August, granted by silence, so the declaration of 18 December comes in time. -/
theorem v061_extension_by_silence :
    Tax.InheritanceAndGift.extensionInTime ⟨2026, 3, 10⟩ ⟨2026, 8, 3⟩ = true ∧
    Tax.InheritanceAndGift.extensionGranted ⟨2026, 8, 3⟩ ⟨2026, 12, 18⟩ none = true ∧
    Tax.InheritanceAndGift.lastDayGranted .plain ⟨2026, 3, 10⟩ = ⟨2027, 3, 10⟩ ∧
    (⟨2026, 12, 18⟩ : Date) ≤ ⟨2027, 3, 10⟩ := by decide

-- V062 Frozen embryos given to research
/-- The renewal of 2024 was signed: only one renewal in a row was missed. -/
theorem v062_not_two_in_a_row : Public.Reproduction.embryosAtDisposalOfCentre 1 true = false :=
  Public.Reproduction.one_missed_renewal true

-- V063 Motion of censure
/-- One signer had signed the processed motion of 2024. -/
theorem v063_signer_signed_another :
    Public.LocalElections.Motion.faults ⟨21, 11, 0, ⟨2026, 10, 19⟩, true, true, true, false, none⟩ = [.signerSignedAnother] := by decide

-- V064 Early maturity of a mortgage loan
def v064Default : Civil.MortgageCredit.Default := ⟨euros 200000, 8 * euros 800, 8, true⟩

/-- 6,400 euros are more than three per cent of 200,000; more than a month was given. -/
theorem v064_acceleration_allowed :
    (Civil.MortgageCredit.Loan.mk true true true true true none ⟨2022, 3, 14⟩ none).governed = true ∧
    Civil.MortgageCredit.mayAccelerate v064Default true (some ⟨⟨2026, 10, 7⟩, ⟨2026, 11, 10⟩, true⟩) ⟨2026, 11, 12⟩ = true := by decide

theorem v064_default_interest (ordinary : BasisPoints) (principal interest notDue : NatCents) :
    Civil.MortgageCredit.defaultRate true true true ordinary (some (ordinary + 300)) = some (ordinary + 300) ∧
    Civil.MortgageCredit.defaultInterestBase principal interest notDue = principal := ⟨rfl, rfl⟩

-- V066 Six objective dismissals beside four unfair ones
/-- Four other ends are fewer than five and do not count: six are below ten. Fifteen days of notice were given. -/
theorem v066_not_collective :
    (Labour.CollectiveDismissal.Ends.mk 90 6 4 false).counted = 6 ∧
    (Labour.CollectiveDismissal.Ends.mk 90 6 4 false).isCollective = false ∧
    (Labour.Dismissal.Objective.economicAndLike true).open_ ⟨2026, 9, 22⟩ = some true ∧
    (⟨2026, 9, 7⟩ : Date).daysBetween ⟨2026, 9, 22⟩ = 15 ∧ Labour.Dismissal.jobSearchHours 1 = 6 := by decide

theorem v066_no_notice_pay (daily : NatCents) : Labour.Dismissal.missingNoticePay daily ⟨2026, 9, 7⟩ ⟨2026, 9, 22⟩ = 0 := by
  have h : 15 - ((⟨2026, 9, 7⟩ : Date).daysBetween ⟨2026, 9, 22⟩).toNat = 0 := by decide
  unfold Labour.Dismissal.missingNoticePay
  rw [h, Nat.mul_zero]

-- V067 Begin of the works of a wind farm
/-- Extension asked within the four years; works begun within the six. Assumes an assessment by the State. -/
theorem v067_declaration_in_force :
    Public.Environment.declarationUntil true ⟨2022, 3, 10⟩ false = some ⟨2026, 3, 10⟩ ∧ (⟨2026, 2, 24⟩ : Date) ≤ ⟨2026, 3, 10⟩ ∧
    Public.Environment.declarationUntil true ⟨2022, 3, 10⟩ true = some ⟨2028, 3, 10⟩ ∧ (⟨2026, 10, 5⟩ : Date) ≤ ⟨2028, 3, 10⟩ := by decide

-- V070 Purifier sold on an unsolicited visit
/-- Thirty days and twelve months more without information: until 19 February 2027. The refusal is wrong. -/
theorem v070_withdrawal_was_in_time :
    Business.DistanceContracts.hasRight .unsolicitedVisitOrExcursion none .none = true ∧
    Business.DistanceContracts.withdrawalEnds (Business.DistanceContracts.withdrawalDays .unsolicitedVisitOrExcursion)
      ⟨2026, 1, 20⟩ none = ⟨2027, 2, 19⟩ ∧
    Business.DistanceContracts.inTime (Business.DistanceContracts.withdrawalDays .unsolicitedVisitOrExcursion)
      ⟨2026, 1, 20⟩ none ⟨2026, 12, 14⟩ = true := by
  have d : Business.DistanceContracts.withdrawalDays .unsolicitedVisitOrExcursion = 30 := by decide
  rw [d]
  exact ⟨by decide, by decide, by decide⟩

-- V071 Old losses in the corporate income tax
/-- A million can always be used, though seventy per cent of the base would be 840,000. The return is filed in July. -/
theorem v071_million_of_losses :
    Tax.CorporateTax.lossesUsed (euros 1200000) (euros 1850000) (euros 14000000) false = euros 1000000 ∧
    Tax.CorporateTax.returnWindow ⟨2025, 12, 31⟩ = (⟨2026, 7, 1⟩, ⟨2026, 7, 25⟩) ∧
    (⟨2026, 7, 1⟩ : Date) ≤ ⟨2026, 7, 20⟩ ∧ (⟨2026, 7, 20⟩ : Date) ≤ ⟨2026, 7, 25⟩ := by decide

theorem v071_same_shareholders (a c d e : Bool) (s : BasisPoints) :
    (Tax.CorporateTax.Takeover.mk false s a c d e).lossesGone = false := by simp [Tax.CorporateTax.Takeover.lossesGone]

-- V073 Gift with a waiver of revocation for children
/-- The waiver is void; the return to the donor would be good. -/
theorem v073_waiver_void :
    Family.Gifts.waivableInAdvance .children = some false ∧ Family.Gifts.ReturnTo.donor.valid = true := by decide

-- V074 Timeshare with money kept by an agency
def v074Papers : Civil.Timeshare.Papers := ⟨⟨2026, 9, 21⟩, ⟨2026, 9, 21⟩, some ⟨2026, 9, 21⟩, some ⟨2026, 9, 7⟩⟩

/-- 900 euros handed over on the day of the contract, before the end of the withdrawal on 5 October. -/
theorem v074_advance_banned :
    v074Papers.withdrawalEnds = ⟨2026, 10, 5⟩ ∧
    Civil.Timeshare.advanceBanned .timeshare v074Papers none ⟨2026, 9, 21⟩ = true ∧
    Civil.Timeshare.claimForAdvance (Civil.Timeshare.advanceBanned .timeshare v074Papers none ⟨2026, 9, 21⟩) (euros 900) = euros 1800 := by decide

-- V075 Two fees for early repayment of a variable loan
/-- Neither choice for a variable loan allows both 0.25 % in the second year and 0.15 % in the fourth. -/
theorem v075_fees_exclude_each_other (r : Civil.MortgageCredit.Regime) (h : r = .variableFiveYears ∨ r = .variableThreeYears) :
    ¬ (25 ≤ r.capBps ⟨2026, 9, 14⟩ ⟨2028, 3, 1⟩ ∧ 15 ≤ r.capBps ⟨2026, 9, 14⟩ ⟨2030, 3, 1⟩) := by
  rcases h with rfl | rfl <;> decide

end SpanishLaw.Tests.Diverse.Part3
