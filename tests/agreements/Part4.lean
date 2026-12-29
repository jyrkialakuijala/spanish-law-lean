import SpanishLaw.Labour.FixedTerm
import SpanishLaw.Labour.Contracts
import SpanishLaw.Labour.Trial
import SpanishLaw.Labour.Wages
import SpanishLaw.Labour.Dismissal
import SpanishLaw.Labour.WorkingTime
import SpanishLaw.Labour.RestAndHolidays
import SpanishLaw.Civil.Associations
import SpanishLaw.Civil.Breach
import SpanishLaw.Civil.Carriage
import SpanishLaw.Civil.Condominium
import SpanishLaw.Civil.CoOwnership
import SpanishLaw.Civil.DwellingLeases
import SpanishLaw.Civil.DwellingRent
import SpanishLaw.Civil.LatePayment
import SpanishLaw.Civil.MortgageCredit
import SpanishLaw.Civil.RealEstate
import SpanishLaw.Civil.Sale
import SpanishLaw.Civil.Security
import SpanishLaw.Family.Gifts
import SpanishLaw.Public.Arbitration
import SpanishLaw.Public.Procurement
import SpanishLaw.Public.ProcurementPerformance
import SpanishLaw.Public.Subsidies
import SpanishLaw.Business.Competition
import SpanishLaw.Business.CustomerService
import SpanishLaw.Business.DistanceContracts
import SpanishLaw.Business.Meetings
import SpanishLaw.Business.OwnShares
import SpanishLaw.Business.PackageTravel
import SpanishLaw.Business.Patents
import SpanishLaw.Business.Resolutions
import SpanishLaw.Business.ShareholderAgreements
import SpanishLaw.Business.Shares
import SpanishLaw.Business.UnfairTerms
import SpanishLaw.Business.Warranty
import SpanishLaw.Tax.CashPayments
import SpanishLaw.Tax.TaxPacts

namespace SpanishLaw.Tests.Agreements.Part4

open SpanishLaw.Core
open SpanishLaw

/-! A076 Contrato de duración determinada por sustitución -/

theorem a076_substitution_justified :
    (Labour.FixedTerm.FixedContract.mk (.substitution true) true .established false).justified = some true := by decide

/-- The overlap begins on 11 January 2027; the earliest day for an absence from 25 January is the 10th. -/
theorem a076_overlap_allowed : Labour.FixedTerm.overlapFrom ⟨2027, 1, 25⟩ ≤ (⟨2027, 1, 11⟩ : Date) := by decide

theorem a076_no_end_compensation_and_no_last_day (days : Nat) :
    Labour.FixedTerm.endCompensation .substitution ⟨2026, 12, 14⟩ (euros 25200) days none = 0 ∧
    Labour.FixedTerm.longestUntil (.substitution true) ⟨none, none⟩ ⟨2027, 1, 11⟩ = none := ⟨rfl, rfl⟩

theorem a076_wage_above_minimum : Labour.Wages.minimum2026.year ≤ euros 25200 := by decide

/-! A077 Acuerdo de incorporación de voluntariado -/

/-- Clause 5 puts on the volunteer the premium of a cover that the organisation owes. -/
theorem a077_cover_is_owed_by_the_organisation : Civil.Associations.Benefit.accidentAndSicknessCover.owed = true := by decide

theorem a077_form_and_age_ok :
    Civil.Associations.agreementFormOk true true true = true ∧ Civil.Associations.mayVolunteer 18 false false false false = true := by decide

/-! A078 Convenio de subvención nominativa -/

/-- Four years agreed for premises entered in the land register; five are needed. -/
theorem a078_purpose_kept_too_short :
    Public.Subsidies.purposeYears true 4 = 5 ∧
    Public.Subsidies.purposeKept true 4 ⟨2026, 5, 4⟩ ⟨2030, 5, 4⟩ false false = false := by decide

/-! A079 Convenio arbitral -/

theorem a079_agreement_binds :
    Public.Arbitration.binds .signedDocument .negotiatedContract false = true ∧ Public.Arbitration.arbitrable true false = true := by decide

theorem a079_single_economist_in_equity :
    Public.Arbitration.number (some 1) = some 1 ∧ Public.Arbitration.juristOk 0 true true = true ∧
    Public.Arbitration.ProcedureClause.equity.valid = some true ∧ Public.Arbitration.ProcedureClause.placeOrLanguage.valid = some true ∧
    Public.Arbitration.namedBy 1 false false = .court := by decide

theorem a079_ten_months_for_the_award (answer : Date) :
    Public.Arbitration.awardBy answer 0 true (some (answer.addMonths 10)) = answer.addMonths 10 ∧
    Public.Arbitration.awardFormOk true true true false = true := ⟨rfl, rfl⟩

/-! A080 Contrato de transporte de un envío -/

theorem a080_loading_by_carrier_agreed :
    Civil.Carriage.Operation.loading.doer false true false false = .carrier ∧
    Civil.Carriage.Operation.unloading.doer false true false false = .carrier := by decide

/-- A threshold of three per cent, lower than the five of the act, holds. -/
theorem a080_lower_fuel_threshold_holds (agreed revised : NatCents) :
    Civil.Carriage.priceDue agreed revised 300 (some 300) false = revised := rfl

/-- Without a declared value the limit of clause 6 is that of the act, whatever the daily index is. -/
theorem a080_limit_is_the_legal_one (index : Nat) : Civil.Carriage.goodsLimit index 640 none = index * 640 / 3 := by
  simp [Civil.Carriage.goodsLimit]

theorem a080_payment_and_note :
    Civil.Carriage.longerTermStands 30 false false = true ∧ Civil.Carriage.contractValid true = true := by decide

/-- First hour not counted, ten hours a day at most, as in clause 5. -/
theorem a080_waiting_hours : Civil.Carriage.hoursCounted 60 true = 0 ∧ Civil.Carriage.hoursCounted 61 true = 1 ∧
    Civil.Carriage.hoursCounted 900 true = 10 := by decide

/-! A081 Anexo al contrato de trabajo sobre invenciones -/

/-- Clause 4 waives in advance what is owed for the inventions that the employer takes over. -/
theorem a081_advance_waiver_void :
    Business.Patents.EmployeeInvention.owner ⟨true, false, true, true, .established, false⟩ = some .inventorEmployerMayTake ∧
    Business.Patents.compensationDue .inventorEmployerMayTake true false false .denied = some true ∧
    Business.Patents.advanceWaiverValid = false := by decide

/-! A082 Estatutos de la Asociación Cultural La Fragua de Gredos -/

theorem a082_founded_and_members :
    Civil.Associations.isLegalPerson 3 true true false = true ∧ Civil.Associations.mayJoin 14 false true false = true ∧
    Civil.Associations.mayBeOnBoard true true true false = true := by decide

theorem a082_sanctions_and_profit (profit : NatCents) :
    Civil.Associations.sanctionFormOk true true true = true ∧ Civil.Associations.profitForMembers profit = 0 := ⟨rfl, rfl⟩

/-! A083 Convenio entre copropietarios -/

/-- Fifteen years without division are more than the ten that can be agreed. -/
theorem a083_fifteen_years_undivided_too_long : Civil.CoOwnership.pactUntil ⟨2026, 7, 30⟩ 15 = none := by decide

/-! A084 Contrato de compraventa de vivienda nueva -/

/-- Clause 5: the municipal tax on the gain in value put on a consumer who buys from a trader. -/
theorem a084_land_gain_tax_on_consumer_void :
    Tax.TaxPacts.clauseEffect (.sale true) (.urbanLandGain false false) .second = .void := by decide

theorem a084_land_gain_clause_unfair (general : Option Bool) :
    Business.UnfairTerms.unfair Business.UnfairTerms.Performance.housingTaxesOfTheBusiness.listed general = some true := by
  simp [Business.UnfairTerms.unfair, Business.UnfairTerms.Performance.listed]

/-! A085 Contrato de trabajo indefinido -/

theorem a085_trial_after_same_functions_void : Labour.Trial.pactValid true true false = false := by decide

/-! A086 Contrato de transporte continuado por carretera -/

/-- In continuing haulage every change of the fuel price counts, whatever threshold is agreed; the rule cannot be set aside. -/
theorem a086_ten_per_cent_threshold_void (agreed revised : NatCents) (change : BasisPoints) :
    Civil.Carriage.priceDue agreed revised change (some 1000) true = revised ∧
    Civil.Carriage.Part.fuelRevision.maySetAside false false = false := by
  constructor
  · simp [Civil.Carriage.priceDue]
  · rfl

/-! A087 Condiciones de venta en línea -/

theorem a087_guarantee_of_one_year_second_hand : (Business.Warranty.Supply.secondHand (some 12)).months = 12 := by decide

/-- 260 € with free ordinary delivery; the 9 € for express delivery are not given back. -/
theorem a087_refund_without_express_supplement :
    (Business.DistanceContracts.Order.mk (euros 260) (euros 9) 0).refund true = euros 260 := by decide

theorem a087_withdrawal_terms (received told : Date) :
    Business.DistanceContracts.withdrawalDays .distance = 14 ∧
    Business.DistanceContracts.withdrawalEnds 14 received (some received) = civilExpiry received (.days 14) ∧
    Business.DistanceContracts.refundDue told = civilExpiry told (.days 14) ∧
    Business.DistanceContracts.returnDue told = civilExpiry told (.days 14) := by
  refine ⟨by decide, ?_, rfl, rfl⟩
  have h : received ≤ received := Int.le_refl _
  simp [Business.DistanceContracts.withdrawalEnds, h]

theorem a087_return_cost_withholding_and_order (cost : NatCents) :
    Business.DistanceContracts.returnCost cost false true = cost ∧
    Business.DistanceContracts.mayWithhold true false false false = true ∧
    Business.DistanceContracts.boundByOrder true = true ∧
    Business.DistanceContracts.withdrawalFunctionOk ⟨2026, 12, 5⟩ true false false false = true := by
  refine ⟨rfl, rfl, rfl, by decide⟩

theorem a087_complaints_answered_in_time :
    Business.CustomerService.answerDue false none .complaint = some (.days 15) ∧
    Business.CustomerService.channelsOk true true true true = true := by decide

/-! A088 Contrato de arrendamiento de vivienda temporal -/

theorem a088_lease_is_temporary :
    Civil.DwellingLeases.regime none ⟨.temporaryDwelling, true, none, ⟨2026, 12, 14⟩, 243, false, true, .established, .denied, 1⟩ = some .temporary := by
  decide

/-- Clause 4: 1.300 € besides the deposit, with a rent of 650 € for eight months. -/
theorem a088_further_guarantee_too_high :
    Civil.DwellingRent.guaranteesAllowed .temporary .naturalPerson 8 (euros 650) (euros 1300) false = false := by decide

/-! A089 Escritura de compraventa -/

/-- Between private persons the buyer can take over the tax on the gain in value. -/
theorem a089_land_gain_tax_on_buyer_binds :
    Tax.TaxPacts.clauseEffect (.sale false) (.urbanLandGain false false) .second = .binding := by decide

theorem a089_exclusion_of_hidden_defects_holds (serious visible expert : Bool) :
    (Civil.Sale.Defect.mk serious visible expert false true).warranted = false := by
  simp [Civil.Sale.Defect.warranted]

theorem a089_certificate_of_debts_waived_and_deed_costs :
    Civil.Condominium.deedMayBeSigned false true = true ∧ Civil.Sale.costOn (some .buyer) .deed = .buyer := by decide

/-- Clause 2 ends the sale only after a demand by notary or court. -/
theorem a089_resolution_after_formal_demand :
    Civil.Sale.mayStillPay true [] ⟨2029, 12, 10⟩ = true ∧
    Civil.Sale.mayStillPay true [(.notarial, ⟨2029, 12, 10⟩)] ⟨2029, 12, 11⟩ = false := by decide

theorem a089_penalty_as_agreed (loss : NatCents) : Civil.Breach.owedForBreach ⟨euros 8000, false, false, false⟩ loss = euros 8000 := rfl

/-- Supposed: the certificate annexed is still valid on the day of the deed. -/
theorem a089_energy_annex_ok (issued : Date) (classG : Bool)
    (h : (⟨2026, 12, 3⟩ : Date) ≤ Civil.RealEstate.certificateEnds issued classG) :
    Civil.RealEstate.annexOk ⟨false, false, false, false, 90, false⟩ true true true issued ⟨2026, 12, 3⟩ classG = true := by
  simp [Civil.RealEstate.annexOk, h]

/-! A090 Acuerdo en conciliación previa -/

/-- 93 months of service: 20.179,72 € are due, 20.200 € are paid. -/
theorem a090_compensation_enough :
    Labour.Dismissal.unfairCompensationFor (euros 28800) true ⟨2019, 3, 1⟩ ⟨2026, 11, 30⟩ = 2017972 ∧
    Labour.Dismissal.unfairCompensationFor (euros 28800) true ⟨2019, 3, 1⟩ ⟨2026, 11, 30⟩ ≤ euros 20200 ∧
    euros 8200 + euros 6000 + euros 6000 = euros 20200 := by decide

theorem a090_no_wages_meanwhile : Labour.Dismissal.wagesMeanwhile .unfair .money false = false := by decide

/-! A091 Contrato de fianza -/

theorem a091_surety_stands :
    (Civil.Security.Promise.mk true true false .valid).stands = true ∧
    Civil.Security.feeDue (some (euros 300)) = euros 300 := by decide

theorem a091_limit_and_time (d : Civil.Security.Debt) :
    d.onSurety (some (euros 20000)) ≤ euros 20000 ∧ Civil.Security.claimableAgainstSurety true false = false := by
  refine ⟨?_, rfl⟩
  simp only [Civil.Security.Debt.onSurety]
  exact Nat.min_le_left _ _

theorem a091_excussion_waived_and_extension_consented :
    (Civil.Security.Position.mk true true false false false false).excussion = false ∧
    (Civil.Security.Event.extension true).frees = false ∧ (Civil.Security.Event.extension false).frees = true := by decide

/-! A092 Contrato de compraventa de un reloj -/

/-- 8.700 € in cash from a private person with foreign domicile to a trader: below 10.000 €. -/
theorem a092_cash_allowed :
    (Tax.CashPayments.Operation.mk .private_ .business true (euros 8700) (euros 8700) false).forbidden = false := by decide

theorem a092_guarantee_and_receipts :
    Business.Warranty.Supply.goods.months = 36 ∧
    Tax.CashPayments.offenceLapses ⟨2026, 8, 28⟩ = ⟨2031, 8, 28⟩ := by decide

/-! A093 Contrato de distribución en exclusiva -/

theorem a093_minor_importance :
    Business.Competition.minorImportance .notCompetitors [.nonCompete (some 48), .territoryOrCustomers true, .other]
      ⟨600, 300, false, 0, false⟩ = .established := by decide

theorem a093_not_forbidden (restricts improves share indispensable competition : Finding) :
    (Business.Competition.Collusion.mk restricts false
      (Business.Competition.minorImportance .notCompetitors [.nonCompete (some 48), .territoryOrCustomers true, .other] ⟨600, 300, false, 0, false⟩)
      false improves share indispensable competition).forbidden = some false := by
  rw [a093_minor_importance]
  simp [Business.Competition.Collusion.forbidden, Finding.isEstablished]

theorem a093_fifty_days_allowed :
    (Civil.LatePayment.ceiling .trader .ordinary false).map (·.permits 50) = some true ∧
    (Civil.LatePayment.ceiling .otherBusiness .ordinary false).map (·.permits 50) = some true := by decide

/-! A094 Modificación de contrato administrativo de servicios -/

/-- 38.000 € of 200.000 € are nineteen per cent; the clause is clear and brings no new unit prices. -/
theorem a094_change_allowed (threshold : Nat) :
    Public.ProcurementPerformance.changeAllowed (.foreseen true false) false false true (euros 200000) (euros 38000) threshold = true := by
  simp [Public.ProcurementPerformance.changeAllowed, euros]

theorem a094_contractor_bound_guarantee_and_notice :
    Public.ProcurementPerformance.contractorBound (euros 200000) (euros 38000) = true ∧
    Public.Procurement.finalGuarantee .service false false false false 0 (euros 38000) = some (euros 1900) ∧
    (⟨2026, 6, 11⟩ : Date) ≤ Public.ProcurementPerformance.changeNoticeBy .plain ⟨2026, 6, 10⟩ := by decide

/-! A095 Acta de la junta ordinaria de una comunidad de propietarios -/

/-- Agreement 3: eleven of twenty owners with 57 per cent do not reach three fifths. -/
theorem a095_letting_not_carried :
    ¬ Civil.Condominium.Topic.letCommonPart.passes false false ⟨20, 10000, 20, 10000, 11, 5700, 9, 4300, 0, 0⟩ := by decide

/-! A096 Pacto de socios -/

theorem a096_loan_to_member_by_meeting :
    Business.Meetings.loanNeedsMeeting .limited true false = true ∧
    Business.Resolutions.Conflict.financialHelp.mayVote .limited false = false ∧
    (Business.Resolutions.LimitedVote.mk 80 0 100 20).adopted .ordinary = true := by decide

/-- The purchase is paid for by a member out of her own means, not by the company. -/
theorem a096_transfer_between_members :
    Business.Shares.regime .silent .member false = .free ∧
    Business.Shares.Dealing.transfer.formSuffices .publicDocument = true := by decide

theorem a096_pact_binds_the_signers_only (p : Business.ShareholderAgreements.Publicity) (day : Date) :
    Business.ShareholderAgreements.bindsCompany .reserved ⟨false, .denied⟩ = some false ∧
    (Business.ShareholderAgreements.Clause.mk false .denied).valid = some true ∧
    Business.ShareholderAgreements.effective .votingInMeetings false false p day = true := by
  refine ⟨rfl, rfl, ?_⟩
  simp [Business.ShareholderAgreements.effective, Business.ShareholderAgreements.mustBePublished]

theorem a096_penalty_as_agreed (loss : NatCents) : Civil.Breach.owedForBreach ⟨euros 30000, false, false, false⟩ loss = euros 30000 := rfl

/-! A097 Anexo de jornada al contrato de trabajo -/

/-- Of 110 hours 40 are always compensated by rest; the other 70 are below the 80 of the year. -/
theorem a097_overtime_within_limit (weekly : Nat) :
    (Labour.WorkingTime.Overtime.mk 0 (Labour.WorkingTime.hours 40) (Labour.WorkingTime.hours 70)).within weekly weekly = true ∧
    Labour.WorkingTime.overtimeDue true true false false = some true := by
  refine ⟨?_, rfl⟩
  simp [Labour.WorkingTime.Overtime.within, Labour.WorkingTime.Overtime.counted, Labour.WorkingTime.overtimeMax, Labour.WorkingTime.hours]

theorem a097_irregular_hours (yearly : Nat) (day : Date) :
    Labour.WorkingTime.irregularMinutes yearly none = applyBpsFloor yearly 1000 ∧
    Labour.WorkingTime.irregularNoticeBy day = day.addDays (-5) := ⟨rfl, rfl⟩

theorem a097_day_breaks_and_rest (finish : Nat) :
    Labour.WorkingTime.dailyMax false none = Labour.WorkingTime.hours 9 ∧
    Labour.WorkingTime.breakDue false (Labour.WorkingTime.hours 6 + 1) = 15 ∧
    Labour.WorkingTime.dailyRestOk finish (finish + Labour.WorkingTime.hours 12) = true ∧
    Labour.RestAndHolidays.fortnightRestOk false 0 6 = true := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp [Labour.WorkingTime.dailyRestOk]

/-- Paid at the ordinary hour and a fifth. -/
theorem a097_overtime_rate (hour : NatCents) :
    Labour.WorkingTime.overtimeHour hour (some (hour + hour / 5)) = hour + hour / 5 := by
  simp [Labour.WorkingTime.overtimeHour, Nat.max_eq_right]

/-! A098 Contrato de viaje combinado -/

theorem a098_minimum_group_and_transfer :
    Business.PackageTravel.tooFewNoticeBy 5 ⟨2026, 6, 17⟩ = (⟨2026, 6, 17⟩ : Date).addDays (-7) ∧
    Business.PackageTravel.cancelsWithoutDamages true 5 ⟨2026, 6, 17⟩ ⟨2026, 6, 10⟩ false = true ∧
    Business.PackageTravel.transferNoticeBy ⟨2026, 6, 17⟩ = (⟨2026, 6, 17⟩ : Date).addDays (-7) := by decide

/-- Rises told on the twentieth day before: eight per cent (71,20 €) binds, a cent more gives the choice. -/
theorem a098_revision_of_price :
    (Business.PackageTravel.Rise.mk true true ⟨2026, 5, 28⟩ (euros 890) 7120).effect ⟨2026, 6, 17⟩ = .binds ∧
    (Business.PackageTravel.Rise.mk true true ⟨2026, 5, 28⟩ (euros 890) 7121).effect ⟨2026, 6, 17⟩ = .choice ∧
    Business.PackageTravel.reductionOwed true (euros 50) 0 = euros 50 := by decide

theorem a098_limit_of_damages (damage : NatCents) :
    Business.PackageTravel.damagesOwed damage (euros 890) (some (euros 2670)) false = min damage (euros 2670) ∧
    Business.PackageTravel.damagesOwed damage (euros 890) (some (euros 2670)) true = damage := by
  constructor <;> simp [Business.PackageTravel.damagesOwed, euros]

/-! A099 Escritura de préstamo hipotecario -/

/-- Clause 4: 0,25 % during five years. In the fourth year the caps of the two alternatives are 0,15 % and nothing. -/
theorem a099_early_repayment_fee_too_high :
    Civil.MortgageCredit.Regime.variableFiveYears.capBps ⟨2026, 9, 23⟩ ⟨2030, 9, 23⟩ < 25 ∧
    Civil.MortgageCredit.Regime.variableThreeYears.capBps ⟨2026, 9, 23⟩ ⟨2030, 9, 23⟩ < 25 := by decide

/-! A100 Escritura de donación -/

/-- Clause 5: the revocation for ingratitude cannot be waived in advance. -/
theorem a100_advance_waiver_of_ingratitude_void : Family.Gifts.waivableInAdvance .ingratitude = some false := by decide

end SpanishLaw.Tests.Agreements.Part4
