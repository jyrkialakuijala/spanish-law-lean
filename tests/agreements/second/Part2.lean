import SpanishLaw.Public.Procurement
import SpanishLaw.Public.ProcurementPerformance
import SpanishLaw.Public.Jurisdiction
import SpanishLaw.Public.Telecommunications
import SpanishLaw.Business.Directors
import SpanishLaw.Business.Retail
import SpanishLaw.Business.Consumers
import SpanishLaw.Business.DistanceContracts
import SpanishLaw.Business.CopyrightContracts
import SpanishLaw.Business.ConsumerCredit
import SpanishLaw.Business.ConsumerCreditDefault
import SpanishLaw.Family.Separation
import SpanishLaw.Family.Gifts
import SpanishLaw.Family.Partition
import SpanishLaw.Labour.Trial
import SpanishLaw.Labour.PartTime
import SpanishLaw.Civil.LatePayment
import SpanishLaw.Civil.DwellingLeases
import SpanishLaw.Civil.DwellingRent
import SpanishLaw.Civil.OtherLeases
import SpanishLaw.Civil.LifeInsurance
import SpanishLaw.Civil.RealRights
import SpanishLaw.Civil.Security
import SpanishLaw.Civil.MortgageCredit
import SpanishLaw.Civil.Associations
import SpanishLaw.Civil.AssociationStatutes
import SpanishLaw.Civil.Sale
import SpanishLaw.Civil.Condominium
import SpanishLaw.Civil.RealEstate

/-! Blind matching of the documents B026 to B050 with the rules. The definitions here state facts only. -/

namespace SpanishLaw.Tests.AgreementsSecond.Part2

open SpanishLaw.Core

-- B026: Public works contract (street lighting and pavements)
section
open SpanishLaw.Public
theorem b026_guarantee_and_signature :
    Procurement.finalGuarantee .works false false false false 0 (euros 480000) = some (euros 24000) ∧
    Procurement.classificationNeeded .works (euros 480000) false = false ∧
    ProcurementPerformance.specialAppealOpen (.works (euros 480000)) false = false ∧
    ⟨2026, 12, 18⟩ ≤ ProcurementPerformance.signBy .plain ⟨2026, 12, 1⟩ := by decide
theorem b026_performance_clauses_allowed :
    Civil.LatePayment.administrationTermAllowed 30 = true ∧
    ProcurementPerformance.subcontractRegular true false false false false false 0 = true ∧
    ProcurementPerformance.changeAllowed (.foreseen true false) true false false (euros 480000) (euros 96000) 0 = true ∧
    ProcurementPerformance.delayPenalty (euros 1000) 1 = 60 ∧
    ProcurementPerformance.transferValid true true false true true false 2000 = true := by decide

-- B027: Agreement on jurisdiction between two companies
theorem b027_express_submission_valid :
    Jurisdiction.expressValid ⟨.general, .other, some (euros 240000), false, false, true⟩ = true ∧
    Jurisdiction.choiceEffective (.district true) = true := by decide

-- B028: Statutes of a cooperative. Not covered: no rule on the presidency kept for the founding members (clause 6).

-- B029: Mobile telephone contract with handset
theorem b029_term_and_exit_allowed (g : Telecommunications.Ground) :
    Telecommunications.termAllowed .consumer 24 false = true ∧ Telecommunications.freeToLeave .consumer g true = some true :=
  ⟨rfl, rfl⟩
/-- A change told on 1 March 2027 for 1 April 2027; half of the stay left. -/
theorem b029_change_handset_and_penalty_allowed :
    Telecommunications.changeEffective true true true ⟨2027, 3, 1⟩ ⟨2027, 4, 1⟩ = true ∧
    Telecommunications.handset true (euros 360) 24 12 2190 = euros 180 ∧
    Business.Consumers.permanencePenalty (euros 120) 730 365 = euros 60 := by decide
end

-- B030: Statutes of a public limited company
theorem b030_unequal_terms_of_directors :
    Business.Directors.termAllowed .stock (some 72) false = false ∧ Business.Directors.termAllowed .stock (some 72) true = true := by decide

-- B031: Divorce before a notary with a child of nine
theorem b031_notary_cannot_divorce_with_minor_child : Family.Separation.Body.open .notary .joint ⟨true, false⟩ = false := by decide

-- B032: Franchise contract
theorem b032_information_too_late :
    Business.Retail.disclosedInTime .plain (some ⟨2026, 12, 1⟩) ⟨2026, 12, 18⟩ = false ∧
    ¬ civilExpiry ⟨2026, 12, 1⟩ (.days 20) ≤ ⟨2026, 12, 18⟩ := by decide

-- B033: Lease of a shop
section
open SpanishLaw.Civil
theorem b033_waivers_stand :
    OtherLeases.governs false (.exclusion true) = .contract ∧
    DwellingLeases.clauseStands (.otherUseTitle true true) true false = true ∧
    ∀ s : OtherLeases.ShopEnds, s.compensation true = 0 := by
  refine ⟨by decide, by decide, fun s => by simp [OtherLeases.ShopEnds.compensation]⟩
theorem b033_deposit_and_guarantee_allowed :
    DwellingRent.LeaseKind.otherUse.deposit false * euros 1100 = euros 2200 ∧
    DwellingRent.guaranteesAllowed .otherUse .naturalPerson 36 (euros 1100) (euros 6600) false = true := by decide
end

-- B034: Acceptance of a gift with a charge after the donor's death
def giftOfFlat : Family.Gifts.LandGift where
  publicDeed := true
  goodsAndChargesStated := true
  acceptedOn := some ⟨2026, 9, 9⟩
  acceptanceInDeed := true
  sameDeed := false
  notifiedAndNoted := true
  donorDied := some ⟨2026, 6, 12⟩
theorem b034_accepted_after_donors_death :
    giftOfFlat.valid = false ∧ Family.Gifts.governedBy (.charged 36000) 130000 = .gifts := by decide

-- B035: Non-competition, exclusivity and stay of an engineer
section
open SpanishLaw.Labour.Trial
theorem b035_non_competition_valid :
    (NonCompete.mk true (.years 2) .established .established).valid = some true ∧
    (NonCompete.mk true (.years 2) .established .established).withinTerm ⟨2028, 12, 31⟩ = true := by decide
theorem b035_exclusivity_and_stay_valid :
    restrictionAllowed true true none = some true ∧
    (Permanence.mk .established true (.years 2)).binds ⟨2026, 12, 9⟩ = some true := by decide
end

-- B036: Life insurance on a child of twelve
def childCover : Civil.LifeInsurance.DeathCover where
  policyholderIsInsured := false
  insuredConsents := false
  interestPresumed := true
  insuredAge := 12
  representedForDisability := false
  representativeAuthorises := true
  onlyReturnsPremium := false
theorem b036_no_death_cover_under_fourteen : childCover.valid = false := by decide

-- B037: Usufruct for a company
section
open SpanishLaw.Civil.RealRights
theorem b037_term_allowed :
    usufructEnd ⟨2026, 12, 4⟩ (some ⟨2056, 12, 4⟩) (.entity none) = some ⟨2056, 12, 4⟩ ∧
    usufructEnd ⟨2026, 12, 4⟩ none (.entity none) = some ⟨2056, 12, 4⟩ := by decide
theorem b037_other_clauses_allowed :
    securityDue .other true = false ∧ RightKind.usufruct.transferable = true ∧
    Cost.ordinaryRepair.borneBy = .usufructuary ∧ Cost.yearlyCharge.borneBy = .usufructuary ∧
    Cost.extraordinaryRepair.borneBy = .owner := by decide
end

-- B038: Pledge of a sculpture by a third person
section
open SpanishLaw.Civil.Security
theorem b038_pledge_valid : (Pledge.mk true true true true true true false).againstThirdPersons true = true := by decide
theorem b038_keeping_after_two_auctions (claim : NatCents) :
    Sale.firstAuctionFailed.next = .secondAuctionOnly ∧ Sale.secondAuctionFailed.next = .mayTakeThing ∧ owedAfter claim .taken = 0 :=
  ⟨rfl, rfl, rfl⟩
end

-- B039: Mortgage loan signed on the day of the notary's advice
theorem b039_advice_on_the_day_of_signing :
    (Civil.MortgageCredit.Preparation.mk ⟨2026, 11, 20⟩ none (some ⟨2026, 12, 14⟩) true).mayAuthorise ⟨2026, 12, 14⟩ = false :=
  Civil.MortgageCredit.never_same_day _ _ rfl

-- B040: Conditions of an online shop
section
open SpanishLaw.Business.DistanceContracts
/-- Order confirmed on 1 December 2026, goods in hand on 11 December: the clause ends on 15 December, the act gives until 25 December. -/
theorem b040_withdrawal_counted_from_confirmation :
    withdrawalEnds (withdrawalDays .distance) (Object.goods ⟨2026, 12, 11⟩).start (some ⟨2026, 12, 1⟩) = ⟨2026, 12, 25⟩ ∧
    civilExpiry ⟨2026, 12, 1⟩ (.days 14) = ⟨2026, 12, 15⟩ ∧
    inTime (withdrawalDays .distance) (Object.goods ⟨2026, 12, 11⟩).start (some ⟨2026, 12, 1⟩) ⟨2026, 12, 20⟩ = true := by decide
end

-- B041: Lease of a home
section
open SpanishLaw.Civil
theorem b041_term_and_need_allowed :
    DwellingLeases.securedMonths .naturalPerson (some 24) = 60 ∧
    (DwellingLeases.Need.mk .naturalPerson true .firstDegree true ⟨2026, 12, 10⟩ ⟨2028, 10, 10⟩ true ⟨2028, 12, 10⟩).mayRecover := by decide
theorem b041_money_clauses_allowed :
    DwellingRent.LeaseKind.habitual.deposit false * euros 780 = euros 780 ∧
    DwellingRent.guaranteesAllowed .habitual .naturalPerson 24 (euros 780) (euros 1560) false = true ∧
    DwellingRent.Charge.communityCosts.onTenant true = true ∧ DwellingRent.Charge.metered.onTenant true = true := by decide
theorem b041_update_never_above_irav (consumerPrices irav : BasisPoints) :
    (DwellingRent.UpdateClause.byIndex consumerPrices).rise irav ≤ irav := Nat.min_le_right _ _
end

-- B042: Partition with a guardian and no approval by the court
theorem b042_guardian_needs_courts_approval : Family.Partition.Representative.guardian.needsApproval = true := by decide

-- B043: Statutes of a music association
section
open SpanishLaw.Civil
theorem b043_members_and_assembly_allowed :
    Associations.mayJoin 14 false true false = true ∧ Associations.mayBeOnBoard true true true false = true ∧
    Associations.sanctionFormOk true true true = true ∧ Associations.mustCallMeeting 100 10 = true ∧
    (Associations.Vote.mk 90 30 16 14 15).carried .payOfBoard = true ∧ (Associations.Vote.mk 90 30 15 0 15).carried .payOfBoard = false := by decide
theorem b043_pay_of_president_lawful : (AssociationStatutes.Pay.mk .office true true false .unassessed).lawful = true := by decide
end

-- B044: Publishing contract without a lowest number of copies
theorem b044_lowest_print_run_missing :
    Business.CopyrightContracts.PublishingContract.valid ⟨true, false, true, some 18, false, .notMusic⟩ = false := by decide

-- B045: Supply between companies, August not counted in the term of payment
theorem b045_holidays_left_out_of_term (legal : BasisPoints) : Civil.LatePayment.verdict .leavesOutHolidays legal = .void := rfl

-- B046: Part-time contract of nine hours a week with agreed additional hours
theorem b046_no_additional_hours_below_ten (full : Nat) (agreement : Option Nat) :
    (Labour.PartTime.Contract.mk 540 full 540 true).pactMax (some 120) agreement = 0 := by simp [Labour.PartTime.Contract.pactMax]

-- B047: Sale of a flat between private persons
section
open SpanishLaw.Civil
theorem b047_exclusion_of_unknown_defects_stands (serious visible : Bool) :
    (Sale.Defect.mk serious visible false false true).warranted = false := by cases serious <;> cases visible <;> decide
theorem b047_other_clauses_allowed :
    Condominium.deedMayBeSigned false true = true ∧ Sale.costOn (some .buyer) .deed = .buyer ∧
    Sale.deliveredByDeed true false = true ∧ Sale.lumpSumPrice (euros 118000) false 90 80 = euros 118000 := by decide
end

-- B048: Sale of a home under construction
section
open SpanishLaw.Civil.RealEstate
theorem b048_guarantee_without_interest (interest : NatCents) (h : 0 < interest) :
    ¬ mayTakeMoney ⟨true, true, false⟩ ⟨.bankGuarantee, euros 46200, true, true, true⟩ ⟨0, euros 42000, euros 4200, interest⟩ := by
  intro m
  have c := (m rfl).2.1
  simp only [Advance.toGuarantee, euros, NatCents] at c h
  omega
end

-- B049: Consumer loan
section
open SpanishLaw.Business
theorem b049_governed_and_figures_right :
    (ConsumerCredit.Credit.mk true true (euros 6000) false false false .no 68916 false false false).governed = true ∧
    ConsumerCreditDefault.monthlyInstalment (euros 6000) 720 36 = 18581 ∧ 36 * 18581 = 668916 ∧
    ConsumerCredit.yearlyFromMonthly 60 = 744 := by decide
theorem b049_withdrawal_and_early_repayment_allowed :
    ConsumerCredit.withdrawalEnds ⟨2026, 12, 11⟩ (some ⟨2026, 12, 11⟩) = some ⟨2026, 12, 25⟩ ∧
    ConsumerCredit.Repayment.fee ⟨euros 3000, true, true, false, false, euros 200, euros 50, none⟩ = euros 30 ∧
    ConsumerCredit.Repayment.fee ⟨euros 1000, false, true, false, false, euros 30, euros 50, none⟩ = euros 5 := by decide
/-- The clause on default taken as not unfair, which a court assesses. -/
theorem b049_default_rate_owed :
    ConsumerCreditDefault.rateOwed ⟨⟨2026, 12, 11⟩, 720, some 920, .denied, true⟩ ⟨2027, 1, 11⟩ 325 = some 920 ∧
    ConsumerCreditDefault.rateOwed ⟨⟨2026, 12, 11⟩, 720, some 920, .denied, true⟩ ⟨2028, 1, 11⟩ 325 = some 920 := by decide
end

-- B050: Work in a home, contract after an unrequested visit
section
open SpanishLaw.Business.DistanceContracts
theorem b050_thirty_days_after_unrequested_visit :
    withdrawalDays .unsolicitedVisitOrExcursion = 30 ∧
    withdrawalEnds (withdrawalDays .unsolicitedVisitOrExcursion) (Object.serviceOrSupply ⟨2026, 12, 9⟩).start (some ⟨2026, 12, 9⟩) = ⟨2027, 1, 8⟩ ∧
    civilExpiry ⟨2026, 12, 9⟩ (.days 14) = ⟨2026, 12, 23⟩ := by decide
end

end SpanishLaw.Tests.AgreementsSecond.Part2
