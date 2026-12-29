import SpanishLaw.Business.CopyrightContracts
import SpanishLaw.Public.Telecommunications
import SpanishLaw.Civil.LatePayment
import SpanishLaw.Business.Directors
import SpanishLaw.Business.Companies
import SpanishLaw.Business.Shares
import SpanishLaw.Business.Meetings
import SpanishLaw.Family.Partition
import SpanishLaw.Family.ActsForOthers
import SpanishLaw.Family.Acceptance
import SpanishLaw.Public.ProcurementPerformance
import SpanishLaw.Civil.Condominium
import SpanishLaw.Civil.FarmLeases
import SpanishLaw.Business.DistanceContracts
import SpanishLaw.Labour.WorkingTime
import SpanishLaw.Family.Separation
import SpanishLaw.Public.Subsidies
import SpanishLaw.Business.Agency
import SpanishLaw.Civil.RealRights
import SpanishLaw.Civil.Security
import SpanishLaw.Civil.Insurance
import SpanishLaw.Business.Leasing
import SpanishLaw.Civil.Claims
import SpanishLaw.Civil.OtherLeases
import SpanishLaw.Civil.Mortgage
import SpanishLaw.Civil.MortgageCredit
import SpanishLaw.Civil.Interest
import SpanishLaw.Civil.Sale
import SpanishLaw.Civil.Obligations
import SpanishLaw.Labour.PartTime

namespace SpanishLaw.Tests.Agreements.Part1

open SpanishLaw SpanishLaw.Core

-- A001 Contrato de cesión de una fotografía
def a001_transfer : Business.CopyrightContracts.Transfer := ⟨true, some 15, true, true, true, false⟩
theorem a001_transfer_valid_and_exclusive :
    Business.CopyrightContracts.futureWorksValid a001_transfer.allFutureWorks = true ∧ a001_transfer.duration = 15 ∧
    a001_transfer.kind = .exclusive ∧ a001_transfer.kind.authorMayStillExploit = false ∧
    a001_transfer.kind.mayLicenseOthers true = false := by decide
theorem a001_lump_sum_allowed_for_ornament :
    (Business.CopyrightContracts.LumpSumCase.mk false true false false false).allowed = true := by decide

-- A002 Contrato de fibra y telefonía móvil
theorem a002_two_months_notice_not_free :
    Public.Telecommunications.termAllowed .consumer 24 false = true ∧
    Public.Telecommunications.freeToLeave .consumer .will true = some true ∧
    ∀ days perDay, Public.Telecommunications.billedAfterNotice days perDay ≤ 2 * perDay := by
  refine ⟨by decide, by decide, fun d p => ?_⟩
  unfold Public.Telecommunications.billedAfterNotice
  exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)

-- A003 Contrato de suministro
theorem a003_august_left_out_is_void (legal : BasisPoints) :
    Civil.LatePayment.verdict .leavesOutHolidays legal = .void := rfl

-- A004 Estatutos de Posada Huécar, S.L.
theorem a004_removal_majority_too_high : Business.Directors.removalClauseAllowed .limited 3 4 = false := by decide

-- A005 Escritura de aceptación y partición de herencia
theorem a005_father_needs_no_court :
    Family.Acceptance.permissionNeeded (.parents 13 false) (.accepts .pure) = .none ∧
    Family.ActsForOthers.parentsNeed false false .partition = .alone ∧
    Family.ActsForOthers.Matter.representative ⟨0, false, false, false⟩ = .bothParents ∧
    Family.Partition.Representative.needsApproval .parents = false := by decide
theorem a005_heirs_may_divide_and_shares_equal :
    (Family.Partition.Divider.heirs true true false).mayDivide = true ∧
    euros 120000 + euros 8000 = euros 128000 ∧ euros 117000 + euros 11000 = euros 128000 ∧
    ¬ Family.Partition.lesion (euros 128000) (euros 128000) := by decide

-- A006 Estatutos de Códice Tajo, S.L.
theorem a006_capital_and_shares_allowed :
    Business.Companies.deedAllowed .limited (euros 1000) false = true ∧
    Business.Companies.smallCapitalReserve (euros 1000) 0 (euros 5000) = euros 1000 ∧
    Business.Shares.Privilege.allowed .votes .limited = true ∧
    Business.Shares.Privilege.allowed .preferredDividend .limited = true ∧
    (Business.Shares.TransferClause.temporaryProhibition 48).valid = true := by decide
theorem a006_meeting_and_directors_allowed :
    Business.Meetings.Notice.formRight .individual false true true = true ∧
    Business.Meetings.noticeLongEnough .limited ⟨2027, 3, 1⟩ ⟨2027, 3, 16⟩ = true ∧
    (Business.Directors.Management.several 2).allowed .limited = true ∧
    Business.Directors.termAllowed .limited none true = true ∧
    Business.Directors.removalClauseAllowed .limited 2 3 = true := by decide

-- A007 Contrato administrativo de servicios
theorem a007_six_years_too_long :
    ∃ m, (Public.ProcurementPerformance.Lasting.successive false false).maxYears = some m ∧ ¬ 3 + 3 ≤ m :=
  ⟨5, by decide, by decide⟩

-- A008 Acta de la junta extraordinaria, comunidad de propietarios
theorem a008_resolutions_pass :
    (Civil.Condominium.Topic.touristSurcharge 20).passes false false ⟨20, 100, 20, 100, 12, 61, 8, 39, 0, 0⟩ ∧
    Civil.Condominium.Topic.accessibilityOrLift.passes false false ⟨20, 100, 20, 100, 11, 54, 9, 46, 0, 0⟩ ∧
    Civil.Condominium.Topic.chargingPoint.requirement = .none := by decide
theorem a008_all_pay_the_lift (share monthly : NatCents) :
    Civil.Condominium.dissenterPays .accessibilityOrLift share monthly = true := rfl
theorem a008_minutes_signed_in_time :
    Civil.Condominium.minutesSignedInTime ⟨2026, 10, 15⟩ ⟨2026, 10, 20⟩ := by
  unfold Civil.Condominium.minutesSignedInTime; decide

-- A009 Contrato de arrendamiento rústico (Úbeda)
theorem a009_four_years_too_short :
    Civil.FarmLeases.minimumYears ⟨2026, 9, 11⟩ = some 5 ∧ Civil.FarmLeases.firstTermYears 5 (some 4) = 5 := by decide

-- A010 Condiciones de venta en línea
/-- With delivery on the tenth day the clause ends the right on 21 December, the rules on 31 December. -/
theorem a010_withdrawal_counted_from_order :
    Business.DistanceContracts.withdrawalDays .distance = 14 ∧
    Business.DistanceContracts.withdrawalEnds 14 (Business.DistanceContracts.Object.goods ⟨2026, 12, 17⟩).start (some ⟨2026, 12, 7⟩) = ⟨2026, 12, 31⟩ ∧
    civilExpiry ⟨2026, 12, 7⟩ (.days 14) = ⟨2026, 12, 21⟩ ∧
    Business.DistanceContracts.departureValid false = false := by decide

-- A011 Anexo de jornada
theorem a011_overtime_above_eighty_hours :
    (Labour.WorkingTime.Overtime.mk 0 0 (Labour.WorkingTime.hours 110)).within 1 1 = false := by decide

-- A012 Escritura de divorcio con convenio regulador
theorem a012_divorce_before_three_months :
    Family.Separation.inTime .notary .joint false ⟨2026, 10, 3⟩ ⟨2026, 12, 18⟩ = false := by decide

-- A013 Convenio de subvención nominativa
/-- The purpose in the budget line is supplied: the document names only sum and beneficiary. -/
theorem a013_direct_grant_and_subcontract_allowed :
    (Public.Subsidies.DirectGround.namedInBudget false true true true).holds = some true ∧
    Public.Subsidies.subcontractingAllowed (some (some 6000)) (euros 100000) (euros 55000) true = true ∧
    Public.Subsidies.writtenAndAuthorised (euros 55000) (euros 90000) = true ∧
    (Public.Subsidies.Partner.linked true true).allowed = true ∧
    Public.Subsidies.threeOffers false (euros 55000) false false = true ∧
    Public.Subsidies.excess (euros 100000) (euros 90000) 0 = 0 := by decide

-- A014 Contrato de agencia
theorem a014_non_competition_too_long :
    Business.Agency.competitionCeiling (some 18) = 12 ∧
    Business.Agency.competitionClauseValid true true true 18 (some 18) = false := by decide

-- A015 Contrato de arrendamiento rústico (Trujillo)
theorem a015_term_and_rent_allowed :
    Civil.FarmLeases.minimumYears ⟨2026, 9, 4⟩ = some 5 ∧ Civil.FarmLeases.firstTermYears 5 (some 5) = 5 ∧
    Civil.FarmLeases.revision ⟨2026, 9, 4⟩ false false = .none ∧
    Civil.FarmLeases.tenantMayLeaveAt ⟨2027, 9, 30⟩ ⟨2028, 9, 30⟩ := by decide

-- A016 Escritura de constitución de usufructo
theorem a016_company_usufruct_thirty_years :
    Civil.RealRights.usufructEnd ⟨2026, 6, 18⟩ (some ⟨2061, 6, 18⟩) (.entity none) = some ⟨2056, 6, 18⟩ := by decide

-- A017 Contrato de fianza
theorem a017_surety_owes_more_than_debtor :
    Civil.Security.burdenOnSurety 400 700 = 400 ∧ ¬ 700 ≤ Civil.Security.burdenOnSurety 400 700 := by decide

-- A018 Condiciones particulares, seguro de hogar
theorem a018_insurer_notice_too_short :
    Civil.Insurance.termsOk 1 1 = true ∧
    Civil.Insurance.oppositionInTime true false ⟨2027, 8, 30⟩ ⟨2027, 9, 30⟩ = false ∧
    Civil.Insurance.oppositionInTime false false ⟨2027, 8, 30⟩ ⟨2027, 9, 30⟩ = true := by decide

-- A019 Contrato de factoring
def a019_assignment : Business.Leasing.Assignment := ⟨true, true, true, ⟨2026, 2, 11⟩, true, true, false, true⟩
theorem a019_future_claims_covered :
    a019_assignment.covered ⟨2027, 2, 10⟩ = true ∧
    a019_assignment.effectiveFrom ⟨2027, 2, 10⟩ true = some ⟨2026, 2, 11⟩ := by decide
theorem a019_assignor_answers_for_existence_only :
    (Civil.Claims.Assignment.mk .commercial false false false false).answers .claimDidNotExist = true ∧
    (Civil.Claims.Assignment.mk .commercial false false false false).answers .debtorInsolvent = false := by decide

-- A020 Contrato de ejecución de obra
theorem a020_ninety_days_void (legal : BasisPoints) :
    Civil.LatePayment.verdict (.term 90) legal = .void ∧
    (Civil.LatePayment.ceiling .otherBusiness .service false).map (·.permits 90) = some false := ⟨rfl, by decide⟩

-- A021 Contrato de arrendamiento de oficina
theorem a021_deposit_one_month_instead_of_two :
    Civil.DwellingRent.LeaseKind.otherUse.deposit false * euros 1200 = euros 2400 ∧
    ¬ euros 1200 = Civil.DwellingRent.LeaseKind.otherUse.deposit false * euros 1200 ∧
    Civil.OtherLeases.governs true .ownRule = .statute := by decide

-- A022 Escritura de préstamo con hipoteca
theorem a022_default_interest_above_fixed_rate :
    Civil.MortgageCredit.defaultRate true true true 400 (some 900) = some 700 ∧
    Civil.Interest.defaultRate (.residentialMortgage 400 (some 900)) 325 = some 700 := by decide

-- A023 Escritura de prenda
theorem a023_pledge_by_third_person_valid :
    (Civil.Security.Pledge.mk true true true true true true false).againstThirdPersons true = true := by decide
theorem a023_creditor_may_take_after_second_auction :
    Civil.Security.Sale.next .firstAuctionFailed = .secondAuctionOnly ∧
    Civil.Security.Sale.next .secondAuctionFailed = .mayTakeThing ∧
    Civil.Security.owedAfter (euros 15000) .taken = 0 := by decide

-- A024 Contrato de compraventa con arras
theorem a024_exit_by_earnest_money :
    Civil.Sale.mayBuyOut .earnest false = some true ∧
    Civil.Sale.sellerHandsOver .buyer (euros 24000) = 0 ∧
    Civil.Sale.sellerHandsOver .seller (euros 24000) = euros 48000 := by decide
theorem a024_loan_condition_and_costs :
    Civil.Obligations.conditionEffect .thirdPersonOrChance .possibleAndLawful = .operates ∧
    Civil.Sale.costOn (some .buyer) .deed = .buyer ∧ Civil.Sale.costOn none .laterThanSale = .buyer := by decide

-- A025 Pacto de horas complementarias
theorem a025_no_pact_below_ten_hours :
    (Labour.PartTime.Contract.mk 540 2400 540 true).pactMax (some 120) none = 0 := by decide

end SpanishLaw.Tests.Agreements.Part1
