import SpanishLaw.Civil.DwellingLeases
import SpanishLaw.Civil.DwellingRent
import SpanishLaw.Civil.FarmLeases
import SpanishLaw.Civil.Carriage
import SpanishLaw.Civil.LifeInsurance
import SpanishLaw.Civil.Settlement
import SpanishLaw.Tax.InheritanceAndGift
import SpanishLaw.Tax.GeneralTax
import SpanishLaw.Tax.TaxPenalties
import SpanishLaw.Labour.Trial
import SpanishLaw.Labour.FixedTerm
import SpanishLaw.Labour.ArtistsWork
import SpanishLaw.Labour.SportsWork
import SpanishLaw.Labour.SelfEmployed
import SpanishLaw.Labour.PartTime
import SpanishLaw.Labour.EqualityPlans
import SpanishLaw.Public.CulturalHeritage
import SpanishLaw.Public.Energy
import SpanishLaw.Public.ConflictsOfInterest
import SpanishLaw.Public.Citizenship
import SpanishLaw.Business.Competition
import SpanishLaw.Business.TradeMarks
import SpanishLaw.Family.ForcedHeirship
import SpanishLaw.Family.Support
import SpanishLaw.Family.Parenthood
import SpanishLaw.Family.Separation
import SpanishLaw.Family.CapacitySupport

namespace SpanishLaw.Tests.Diverse.Part2

open SpanishLaw.Core

-- V026 Temporary dwelling lease, Zaragoza: a further guarantee of two rents
def v026Lease : Civil.DwellingLeases.Lease :=
  ⟨.temporaryDwelling, true, none, ⟨2026, 10, 26⟩, 242, false, true, .established, .denied, 1⟩

theorem v026_guarantee_too_high :
    Civil.DwellingLeases.regime none v026Lease = some .temporary ∧
    Civil.DwellingRent.guaranteesAllowed .temporary .naturalPerson 8 (euros 780) (euros 1560) false = false := by decide

-- V027 Second gift within three years, taxed without the first
theorem v027_first_gift_counts :
    Tax.InheritanceAndGift.countsTogether ⟨2023, 2, 12⟩ ⟨2026, 2, 10⟩ false = true ∧
    Tax.InheritanceAndGift.stateScale.eval (euros 90000) <
      Tax.InheritanceAndGift.scaleTaxWithEarlier Tax.InheritanceAndGift.stateScale (euros 60000) (euros 90000) := by decide

-- V028 Lost load of cheese: the lawsuit is in time
theorem v028_lawsuit_in_time :
    let a := Civil.Carriage.Action.totalLoss (some ⟨2025, 3, 10⟩) ⟨2025, 3, 6⟩
    a.until_ false (some ⟨⟨2026, 2, 2⟩, some ⟨2026, 2, 27⟩⟩) = some ⟨2026, 4, 24⟩ ∧
    (⟨2026, 4, 16⟩ : Date) ≤ ⟨2026, 4, 24⟩ := by decide

/-- The sum asked is the limit itself, a third of the daily index for each kilogram, and the price comes back whole. -/
theorem v028_sum_within_limit (index price : Nat) :
    Civil.Carriage.goodsLimit index 900 none = index * 900 / 3 ∧ Civil.Carriage.refunds price 900 900 0 = price := by
  constructor
  · simp [Civil.Carriage.goodsLimit]
  · simp [Civil.Carriage.refunds]

-- V030 Farm El Carrascal: notice less than a year before the end
theorem v030_lease_extended :
    Civil.FarmLeases.minimumYears ⟨2020, 10, 1⟩ = some 5 ∧
    Civil.FarmLeases.endOnNotice 5 ⟨2024, 11, 20⟩ 10 ⟨2025, 9, 30⟩ = some ⟨2030, 9, 30⟩ := by decide

-- V032 Fixed-term contract of four months: a month of trial is too long
theorem v032_trial_too_long :
    Labour.Trial.longestUntil (.fixedTerm ⟨2026, 12, 1⟩ ⟨2027, 3, 31⟩) false 62 none ⟨2026, 12, 1⟩ = some (some ⟨2026, 12, 20⟩) ∧
    ¬ Labour.Trial.lastDay ⟨2026, 12, 1⟩ (.months 1) ≤ ⟨2026, 12, 20⟩ := by decide

-- V033 Parish sells an inventoried monstrance to the town
theorem v033_sale_valid :
    Public.CulturalHeritage.transferValid .church .administration .inventory ⟨2026, 10, 30⟩ = some true ∧
    Public.CulturalHeritage.preemption .plain .inventory false (some ⟨2026, 8, 24⟩) none = .beforeSaleUntil ⟨2026, 10, 26⟩ ∧
    (⟨2026, 10, 26⟩ : Date) < ⟨2026, 10, 30⟩ := by decide

-- V034 Actor: twelve days a year for a contract of twenty months
theorem v034_twenty_days_due :
    Labour.ArtistsWork.daysPerYear ⟨2025, 3, 1⟩ ⟨2026, 10, 31⟩ = 20 ∧ 12 < Labour.ArtistsWork.daysPerYear ⟨2025, 3, 1⟩ ⟨2026, 10, 31⟩ := by decide

-- V035 Purchase of Bisagras Arce without notification
theorem v035_not_notifiable :
    Business.Competition.Merger.notifiable
      ⟨3400, 3400, euros 9200000, euros 205000000, [euros 195800000, euros 9200000], false⟩ = false := by decide

-- V036 Loan of a footballer: share taken on the first payment only
theorem v036_share_too_low :
    (Labour.SportsWork.Loan.forMoney (euros 300000) (some (euros 36000))).playerGets = euros 45000 ∧ euros 36000 < euros 45000 := by decide

-- V037 Collective own consumption at 4,600 metres
theorem v037_plant_is_near :
    Public.Energy.near false false false true 4600 1800 = true ∧ Public.Energy.near false false false true 4150 1800 = true ∧
    40 + 25 + 20 + 15 = 100 := by decide

-- V038 Dependent self-employed courier: 500 extra hours on 1,600
theorem v038_too_many_extra_hours :
    Labour.SelfEmployed.extraTimeValid (1600 * 60) (500 * 60) none true = false := by decide

-- V039 Will in favour of the son with a disability
theorem v039_strict_portion_to_disabled_son :
    Family.ForcedHeirship.allowedOnStrictPortion (.forDisabledHeir true false) = true ∧
    Family.ForcedHeirship.favouredHeirMayDispose false true = false := by decide

-- V040 Pact of complementary hours, 20 of 39 hours a week
theorem v040_hours_within_limits :
    let c : Labour.PartTime.Contract := ⟨1200, 2340, 1200, true⟩
    c.pactMax (some 360) none = 360 ∧ c.voluntaryMax 360 none = 180 ∧ Labour.PartTime.noticeDays none = 3 ∧
    Labour.PartTime.freeFromPact ⟨2026, 5, 4⟩ ⟨2027, 5, 4⟩ .familyDuties = some ⟨2027, 5, 20⟩ := by decide

-- V041 Arrears of support: waiver and set-off
theorem v041_arrears_may_be_waived_and_set_off :
    Family.Support.allowed .waive .arrears = true ∧ Family.Support.allowed .setOff .arrears = true ∧
    Civil.Settlement.Subject.pastMaintenance.canBeSettled = true ∧ 12 * 350 = 2700 + 1500 ∧
    Family.Support.adjustable true false = true := by decide

-- V042 Former high official joins a company of the group
theorem v042_two_years_not_over :
    Public.ConflictsOfInterest.mayServe ⟨2025, 2, 28⟩ ⟨2026, 10, 1⟩ ⟨false, true, false, false, true⟩ = false := by decide

-- V043 Joint adoption of a child of eight
/-- The document gives ages only; the birthdays are examples that fit them. -/
def v043Adoption : Family.Parenthood.Adoption :=
  ⟨⟨1964, 3, 1⟩, some ⟨1979, 3, 1⟩, true, ⟨2018, 3, 1⟩, false, false, false, false, false, false, false, false, false, true, false⟩

theorem v043_adoption_possible :
    v043Adoption.possible ⟨2026, 10, 2⟩ = some true ∧
    (⟨2026, 6, 1⟩ : Date) < Family.Parenthood.proposalBefore ⟨2026, 3, 10⟩ false ∧
    Family.Parenthood.AdoptionConsents.complete ⟨true, false, false, false, false, false, false⟩ = true := by decide

/-- Extreme birthdays that fit the ages of the wife (47) and the child (8): the difference is below forty-five years all the same. -/
theorem v043_any_birthdays : ((⟨2018, 10, 2⟩ : Date) ≤ (⟨1978, 10, 3⟩ : Date).addYears 45) ∧
    ((⟨1979, 10, 2⟩ : Date).addYears 16 ≤ ⟨2017, 10, 3⟩) := by decide

-- V044 Divorce before a notary with an emancipated son
theorem v044_notary_may_act :
    Family.Separation.Body.open .notary .joint ⟨false, false⟩ = true ∧
    Family.Separation.inTime .notary .joint false ⟨2005, 7, 9⟩ ⟨2026, 9, 21⟩ = true ∧
    Family.Separation.Deed.complete ⟨true, true, true, true, [true]⟩ = true ∧
    Family.Separation.notaryCompetent true false = true ∧
    Family.Separation.notaryGoesOn ⟨.none, .none, false⟩ = true := by decide

/-- Seventeen on the day of the divorce, the son was sixteen at least when he was emancipated, even if his birthday were the day before the deed of divorce or the day after it. -/
theorem v044_emancipation_valid :
    Family.CapacitySupport.emancipated ⟨2009, 9, 21⟩ ⟨2026, 3, 3⟩ (.byParents true true) = true ∧
    Family.CapacitySupport.emancipated ⟨2008, 9, 22⟩ ⟨2026, 3, 3⟩ (.byParents true true) = true := by decide

-- V046 Citizenship by residence: time as a student is no residence
theorem v046_residence_too_short :
    Public.Citizenship.residenceEnough [.iberoAmericanOrSephardi] ⟨2025, 3, 3⟩ ⟨2026, 11, 10⟩ = false ∧
    Public.Citizenship.mayBeGranted (Public.Citizenship.residenceEnough [.iberoAmericanOrSephardi] ⟨2025, 3, 3⟩ ⟨2026, 11, 10⟩)
      .established .established .denied = some false := by decide

-- V047 Life insurance on a girl of twelve that returns the premium at death
theorem v047_cover_allowed :
    Civil.LifeInsurance.DeathCover.valid ⟨false, true, false, 12, false, true, decide (euros 5000 ≤ euros 5000)⟩ = true ∧
    Civil.LifeInsurance.mayRevoke false = true ∧
    Civil.LifeInsurance.maySurrender .wholeLifeOrMixed 1 false true = true := by decide

-- V048 Tax penalty with both reductions
theorem v048_amount_right :
    Tax.TaxPenalties.toPay (euros 10000) true .accepted ⟨true, false, false⟩ = euros 4200 ∧
    (⟨2026, 7, 17⟩ : Date) ≤ Tax.GeneralTax.voluntaryDeadline .plain ⟨2026, 6, 9⟩ ∧
    Tax.TaxPenalties.toPay (euros 10000) true .accepted ⟨true, true, false⟩ = euros 10000 := by decide

-- V049 Renewal of a mark in the sixth month after its end
theorem v049_late_renewal_with_half_surcharge :
    Business.TradeMarks.expires ⟨2016, 5, 14⟩ 0 = ⟨2026, 5, 14⟩ ∧
    Business.TradeMarks.renewalAt ⟨2025, 11, 14⟩ ⟨2026, 5, 14⟩ ⟨2026, 10, 20⟩ = .late 50 ∧
    Business.TradeMarks.expires ⟨2016, 5, 14⟩ 1 = ⟨2036, 5, 14⟩ := by decide

-- V050 Count of staff for the equality plan
theorem v050_no_plan_needed :
    Labour.EqualityPlans.Staff.count ⟨44, [90, 90, 90]⟩ = 47 ∧
    Labour.EqualityPlans.planNeeded ⟨44, [90, 90, 90]⟩ false false = false ∧
    Labour.EqualityPlans.countDay ⟨2026, 6, 30⟩ = true := by decide

end SpanishLaw.Tests.Diverse.Part2
