import SpanishLaw.Civil.Security
import SpanishLaw.Business.PackageTravel
import SpanishLaw.Business.FoodChain
import SpanishLaw.Civil.DwellingLeases
import SpanishLaw.Civil.DwellingRent
import SpanishLaw.Civil.LeaseClauses
import SpanishLaw.Civil.Sale
import SpanishLaw.Family.SuccessionAgreements
import SpanishLaw.Family.PropertyRegime
import SpanishLaw.Civil.FarmLeases
import SpanishLaw.Business.ShareholderAgreements
import SpanishLaw.Business.CivilPartnership
import SpanishLaw.Civil.Breach
import SpanishLaw.Public.Arbitration
import SpanishLaw.Business.Warranty
import SpanishLaw.Business.DistanceContracts
import SpanishLaw.Labour.Dismissal
import SpanishLaw.Labour.FinalSettlement
import SpanishLaw.Labour.Limitation
import SpanishLaw.Civil.Carriage
import SpanishLaw.Labour.Trial
import SpanishLaw.Labour.RemoteWork
import SpanishLaw.Business.Shares
import SpanishLaw.Business.Directors
import SpanishLaw.Business.Meetings
import SpanishLaw.Business.Resolutions
import SpanishLaw.Public.Subsidies
import SpanishLaw.Labour.WorkingTime
import SpanishLaw.Labour.RestAndHolidays
import SpanishLaw.Business.OwnShares
import SpanishLaw.Business.Agency
import SpanishLaw.Civil.Condominium
import SpanishLaw.Civil.Associations
import SpanishLaw.Civil.Insurance
import SpanishLaw.Civil.MotorLiability
import SpanishLaw.Labour.SeniorManagers

namespace SpanishLaw.Tests.AgreementsSecond.Part1

open SpanishLaw SpanishLaw.Core

-- B001 Contrato de fianza: future debts of the company, capped, joint, benefits waived
def b001Position : Civil.Security.Position := ⟨true, true, false, false, false, false⟩

theorem b001_suretyship_stands :
    (Civil.Security.Promise.mk true true true .valid).stands = true ∧ b001Position.excussion = false ∧
    Civil.Security.claimableAgainstSurety true true = true ∧ Civil.Security.claimOnCosurety (euros 60000) 1 2 true b001Position = euros 60000 ∧
    (Civil.Security.Event.extension true).frees = false := by decide

theorem b001_capped_and_not_above_debtor (d : Civil.Security.Debt) :
    d.onSurety (some (euros 60000)) ≤ euros 60000 ∧ d.onSurety (some (euros 60000)) ≤ d.onDebtor :=
  ⟨Nat.min_le_left _ _, Civil.Security.surety_owes_no_more d _⟩

-- B002 Viaje combinado «Fiordos del Norte»: 5 to 13 June 2027, nine days, 2,350 euros
def b002Departure : Date := ⟨2027, 6, 5⟩

theorem b002_package_terms_allowed :
    (Business.PackageTravel.Rise.mk true true (b002Departure.addDays (-20)) (euros 2350) (euros 188)).effect b002Departure = .binds ∧
    (Business.PackageTravel.Rise.mk true true (b002Departure.addDays (-20)) (euros 2350) (euros 189)).effect b002Departure = .choice ∧
    Business.PackageTravel.cancelsWithoutDamages true 9 b002Departure (b002Departure.addDays (-20)) false = true ∧
    Business.PackageTravel.transferNoticeBy b002Departure = b002Departure.addDays (-7) ∧
    Business.PackageTravel.penalty (some (euros 235)) (euros 2350) 0 0 false false = euros 235 ∧
    Business.PackageTravel.penalty (some (euros 1410)) (euros 2350) 0 0 true false = 0 ∧
    Business.PackageTravel.refundDue ⟨2027, 5, 1⟩ = ⟨2027, 5, 15⟩ ∧
    Business.PackageTravel.securityOwed .organizer .spain true = true := by decide

-- B003 Contrato alimentario de fresa: a confirmed order of fresh fruit may be cancelled until ten days before delivery
theorem b003_cancelling_ten_days_before_forbidden :
    Business.FoodChain.governed .primaryProducer .distributor = true ∧
    (Business.FoodChain.Practice.cancelsPerishable 10).lawful true = false ∧ Business.FoodChain.cancellationGravity 10 = some .serious := by decide

-- B004 Arrendamiento temporal de habitación, Valladolid, 1 December 2026 to 31 August 2027
def b004Lease : Civil.DwellingLeases.Lease :=
  ⟨.temporaryDwelling, false, none, ⟨2026, 12, 1⟩, 274, false, true, .established, .unassessed, 1⟩
def b004Rent : Civil.DwellingRent.NewLease := ⟨false, false, some (euros 980), false, none, false⟩

theorem b004_temporary_room_lease_allowed :
    Civil.DwellingLeases.regime none b004Lease = some .temporary ∧ Civil.DwellingLeases.temporaryLengthAllowed b004Lease = true ∧
    Civil.DwellingLeases.temporaryExtensionAllowed true true false 12 = true ∧
    Civil.DwellingRent.roomRentsAllowed b004Rent [euros 310, euros 310, euros 310] (some (euros 980)) = some true ∧
    Civil.DwellingRent.LeaseKind.deposit false .temporary = 1 ∧
    Civil.DwellingRent.guaranteesAllowed .temporary .naturalPerson 9 (euros 310) (euros 310) false = true ∧
    Civil.DwellingLeases.mayWithdraw true ⟨2026, 12, 1⟩ ⟨2026, 12, 22⟩ ⟨2027, 1, 1⟩ ∧
    Civil.DwellingLeases.withdrawalFeeValid ⟨2026, 12, 1⟩ 9 = some false ∧
    Civil.DwellingRent.Charge.agencyOrContract.onTenant true = false := by decide

-- B005 Contrato de arras: garage, 3,000 euros of earnest money
theorem b005_earnest_money_allowed :
    Civil.Sale.mayBuyOut .earnest false = some true ∧ Civil.Sale.sellerHandsOver .seller (euros 3000) = euros 6000 ∧
    Civil.Sale.sellerHandsOver .buyer (euros 3000) = 0 ∧ Civil.Sale.costOn (some .buyer) .deed = .buyer ∧
    Civil.Sale.mayBuy .none .ordinary = true := by decide

-- B006 Capitulaciones matrimoniales with a promise to improve
def b006Settlement : Family.PropertyRegime.Settlement := ⟨⟨2026, 12, 4⟩, true, .chooses .separation⟩

theorem b006_settlement_and_promise_valid :
    Family.PropertyRegime.regime .common (some b006Settlement) ⟨2027, 2, 20⟩ = some .separation ∧
    Family.SuccessionAgreements.Pact.promiseToImproveOrNot.valid .common (.marriageSettlement true true) false = some true ∧
    Family.SuccessionAgreements.marriageUntil ⟨2026, 12, 4⟩ = ⟨2027, 12, 4⟩ ∧
    Family.PropertyRegime.changeValid true [false] = false ∧ Family.PropertyRegime.changeValid true [true] = true := by decide

-- B007 Arrendamiento rústico «Los Pradales»
def b007Assignment : Civil.FarmLeases.Sublease := ⟨true, true, euros 4100, false, true, ⟨2028, 3, 1⟩, ⟨2028, 4, 3⟩⟩

theorem b007_farm_lease_allowed :
    Civil.FarmLeases.minimumYears ⟨2026, 9, 30⟩ = some 5 ∧ Civil.FarmLeases.firstTermYears 5 (some 5) = 5 ∧
    Civil.FarmLeases.revision ⟨2026, 9, 30⟩ false false = .none ∧ Civil.FarmLeases.huntingIncluded false = false ∧
    Civil.FarmLeases.endOnNotice 5 ⟨2030, 9, 30⟩ 3 ⟨2031, 9, 30⟩ = some ⟨2031, 9, 30⟩ ∧
    Civil.FarmLeases.endOnNotice 5 ⟨2030, 10, 1⟩ 3 ⟨2031, 9, 30⟩ = some ⟨2036, 9, 30⟩ ∧
    Civil.FarmLeases.tenantMayLeaveAt ⟨2027, 9, 30⟩ ⟨2028, 9, 30⟩ ∧
    b007Assignment.valid .plain (euros 4100) = true := by decide

-- B008 Pacto de socios, S.L. not listed, agreement kept reserved
theorem b008_member_agreement_allowed :
    (∀ c, Business.ShareholderAgreements.bindsCompany .reserved c = some false) ∧
    (∀ p d, Business.ShareholderAgreements.effective .votingInMeetings false false p d = true ∧
      Business.ShareholderAgreements.effective .transferOfShares false false p d = true) ∧
    (Business.ShareholderAgreements.ExitTerm.mk .dragAlong .limited true true true false true false).inStatutes = some true ∧
    (Business.ShareholderAgreements.ExitTerm.mk .tagAlong .limited true true true false true false).inStatutes = some true ∧
    (Business.Shares.TransferClause.temporaryProhibition 48).valid = true ∧
    (Business.CivilPartnership.Exclusion.mk false false false).valid = true ∧
    Civil.Breach.owedForBreach ⟨euros 40000, false, false, false⟩ 0 = euros 40000 :=
  ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide⟩

-- B009 Convenio arbitral: two arbitrators
theorem b009_two_arbitrators_not_allowed : Public.Arbitration.number (some 2) = none := by decide

-- B010 Compraventa de vehículo usado, delivered on 15 December 2026
theorem b010_used_car_terms_allowed :
    Business.Warranty.governed .secondHandGoods = true ∧ (Business.Warranty.Supply.secondHand (some 12)).months = 12 ∧
    Business.Warranty.liableUntil (.secondHand (some 12)) ⟨2026, 12, 15⟩ 0 = ⟨2027, 12, 15⟩ ∧
    Business.Warranty.presumptionMonths (.secondHand (some 12)) (some 12) = 12 ∧
    (Business.Warranty.Assessment.mk .established .established true true false).conforms = some true ∧
    Business.DistanceContracts.governed .onPremises none = false := by decide

-- B011 Conciliación con avenencia: 80 euros a day, 1 March 2021 to 30 November 2026
theorem b011_full_compensation_agreed :
    Labour.Dismissal.unfairCompensationFor (80 * 100 * 365) false ⟨2021, 3, 1⟩ ⟨2026, 11, 30⟩ = euros 15180 ∧
    Labour.Dismissal.unfairCompensationFor (80 * 100 * 365) true ⟨2021, 3, 1⟩ ⟨2026, 11, 30⟩ = euros 15180 ∧
    Labour.FinalSettlement.holidayPay (80 * 100 * 365) 900 = euros 720 ∧
    2 * euros 7950 = euros 15180 + euros 720 ∧
    Labour.FinalSettlement.instalmentsAllowed true = true ∧ Labour.Dismissal.wagesMeanwhile .unfair .money false = false ∧
    (⟨2026, 12, 9⟩ : Date) ≤ Labour.Limitation.twentyDays .plain ⟨2026, 11, 30⟩ := by decide +kernel

-- B012 Transporte continuado: price fixed whatever the price of fuel
theorem b012_no_fuel_revision_void (generalTerms better : Bool) :
    Civil.Carriage.Part.fuelRevision.maySetAside generalTerms better = false := by cases generalTerms <;> cases better <;> decide

theorem b012_revised_price_due (agreed revised change : Nat) (t : Option BasisPoints) :
    Civil.Carriage.priceDue agreed revised change t true = revised := by simp [Civil.Carriage.priceDue]

-- B013 Formación en alternancia: trial of fifteen days
theorem b013_no_trial_in_dual_training :
    Labour.Trial.legalMax .dualTraining false 10 = none ∧ Labour.Trial.longestUntil .dualTraining false 10 none ⟨2027, 1, 11⟩ = some none := by decide

-- B014 Trabajo a distancia since 5 October 2026, signed on 14 December 2026
theorem b014_agreement_signed_too_late :
    (Labour.RemoteWork.Work.mk false true 2 5).governed none = true ∧
    Labour.RemoteWork.inOrder (some ⟨2026, 12, 14⟩) true ⟨2026, 10, 5⟩ Labour.RemoteWork.Clause.all = some false := by decide

-- B015 Estatutos de Bodegas La Solanilla, S.L.
theorem b015_statutes_allowed :
    Business.Companies.deedAllowed .limited (euros 12000) false = true ∧ Business.Shares.Privilege.votes.allowed .limited = true ∧
    (Business.Shares.TransferClause.temporaryProhibition 60).valid = true ∧
    Business.Shares.heirStaysMember true ⟨2028, 1, 10⟩ (some ⟨2028, 4, 10⟩) true = false ∧
    Business.Meetings.Notice.formRight .individual false true true = true ∧
    Business.Meetings.noticeLongEnough .limited ⟨2027, 5, 3⟩ ⟨2027, 5, 18⟩ = true ∧
    Business.Resolutions.majorityClauseAllowed .limited 5000 8500 = true ∧
    (Business.Directors.Management.several 2).allowed .limited = true ∧ Business.Directors.termAllowed .limited none true = true ∧
    Business.Directors.payAllowed .limited ⟨true, some (euros 10000), euros 10000, euros 100000, 0, euros 12000⟩ (euros 10000) = true ∧
    Business.Companies.financialYearEnd (some (8, 31)) = (8, 31) := by decide

-- B016 Subvención nominativa: advance of 60 % to an association that has applied for voluntary insolvency
theorem b016_advance_after_insolvency_petition_forbidden :
    Public.Subsidies.advancePayable (some true) true true true false = false := Public.Subsidies.no_advance_in_insolvency _ _ _ _

-- B017 Cesión de crédito: the lawyer in the case buys the claim in litigation
theorem b017_lawyer_buys_litigated_claim_void : Civil.Sale.purchaseIsVoid .lawyerInTheCase .ordinary = true := by decide

-- B018 Acuerdo de empresa sobre tiempo de trabajo (yearly hours: 1,760 as an example, the shares do not depend on them)
theorem b018_working_time_agreement_allowed :
    (∀ yearly, Labour.WorkingTime.irregularMinutes yearly (some (yearly * 22 / 100)) = yearly * 22 / 100) ∧
    (∀ weeks, Labour.WorkingTime.withinYear (Labour.WorkingTime.hours 40 * weeks) weeks = true) ∧
    Labour.WorkingTime.irregularNoticeBy ⟨2027, 3, 15⟩ = ⟨2027, 3, 10⟩ ∧
    Labour.WorkingTime.dailyMax false (some (Labour.WorkingTime.hours 10)) = Labour.WorkingTime.hours 10 ∧
    Labour.WorkingTime.dailyRestOk (Labour.WorkingTime.hours 20) (Labour.WorkingTime.hours 32) = true ∧
    Labour.RestAndHolidays.fortnightRestOk false 0 6 = true ∧
    Labour.WorkingTime.breakDue false (Labour.WorkingTime.hours 8) ≤ 20 ∧
    Labour.WorkingTime.restBy ⟨2027, 3, 1⟩ = ⟨2027, 7, 1⟩ ∧
    (Labour.WorkingTime.Overtime.mk 0 0 (Labour.WorkingTime.hours 80)).within (Labour.WorkingTime.hours 1760) (Labour.WorkingTime.hours 1760) = true ∧
    Labour.WorkingTime.keepRegisterUntil ⟨2027, 1, 4⟩ = ⟨2031, 1, 4⟩ :=
  ⟨fun _ => rfl, fun _ => decide_eq_true (Nat.le_refl _), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- B019 Préstamo: an S.L. lends the price of its own participations
theorem b019_financial_assistance_forbidden :
    Business.OwnShares.mayHelp .limited .financePurchase ⟨true, false, false, false, false, false⟩ = false := by decide

-- B020 Agencia for one year, clause against competition of 24 months
theorem b020_competition_clause_too_long :
    Business.Agency.competitionCeiling (some 12) = 12 ∧ Business.Agency.competitionClauseValid true true true 24 (some 12) = false := by decide

-- B021 Vivienda habitual: the tenant must take out insurance against unpaid rent
theorem b021_rent_insurance_void :
    Civil.DwellingLeases.wordingOn ⟨2026, 12, 1⟩ = .of2026 ∧ Civil.LeaseClauses.Clause.rentInsurance.verdict = .void ∧
    Civil.DwellingRent.guaranteesAllowed .habitual .naturalPerson 60 (euros 690) 0 true = false := by decide

-- B022 Estatutos del edificio calle del Horno, 14: president who need not be an owner
theorem b022_president_must_be_owner :
    Civil.Condominium.mayBePresident false = false ∧ Civil.Condominium.statuteClauseStands true false = false := by decide

-- B023 Incorporación de voluntario, born on 3 August 2009
theorem b023_volunteer_agreement_allowed :
    completedAgeYears ⟨2009, 8, 3⟩ ⟨2026, 12, 9⟩ = 17 ∧ Civil.Associations.mayVolunteer 17 true true true false = true ∧
    (Civil.Associations.Activity.mk true true true false true false false).isVolunteering = true ∧
    Civil.Associations.agreementFormOk true true true = true ∧ Civil.Associations.Benefit.wage.owed = false ∧
    Civil.Associations.Benefit.costs.owed = true ∧ Civil.Associations.Benefit.accidentAndSicknessCover.owed = true ∧
    Civil.Associations.conflictGoesTo true = .arbitration := by decide

-- B024 Póliza de seguro de automóvil, 1 January to 31 December 2027
theorem b024_motor_policy_allowed :
    Civil.Insurance.termsOk 1 1 = true ∧
    Civil.Insurance.oppositionInTime false false ⟨2027, 11, 30⟩ ⟨2027, 12, 31⟩ = true ∧
    Civil.Insurance.oppositionInTime true false ⟨2027, 10, 31⟩ ⟨2027, 12, 31⟩ = true ∧
    Civil.Insurance.changeAnnouncedInTime ⟨2027, 10, 31⟩ ⟨2027, 12, 31⟩ = true ∧
    Civil.MotorLiability.coverPersons false = euros 70000000 ∧ Civil.MotorLiability.coverThings false = euros 15000000 ∧
    Civil.MotorLiability.Loss.driverInjury.covered = false ∧ Civil.MotorLiability.Loss.vehicleOrCargo.covered = false ∧
    Civil.MotorLiability.RecourseGround.alcoholOrDrugs.allowed = true ∧
    (Civil.Insurance.Presentation.mk true true true false).binds true = true ∧
    Civil.Insurance.agreedTextHolds ⟨2026, 12, 3⟩ (some ⟨2027, 1, 3⟩) = true := by decide

-- B025 Alta dirección: director general of Astilleros Punta Herminia, S.A.
theorem b025_senior_manager_terms_allowed :
    (Labour.SeniorManagers.Work.mk .established .established .established false).senior = some true ∧
    Labour.SeniorManagers.longestTrial true = some 9 ∧ Labour.SeniorManagers.noticeMonths (some 6) none = 6 ∧
    Labour.SeniorManagers.mayWorkElsewhere false false false false = false ∧
    Labour.SeniorManagers.End.withdrawal.compensation (some (Labour.Severance.capped (euros 110000) 10 24 8)) (euros 110000) 24 =
      Labour.Severance.capped (euros 110000) 10 24 8 ∧
    Labour.SeniorManagers.nonCompetition 24 .established .established = some true := by decide

end SpanishLaw.Tests.AgreementsSecond.Part1
