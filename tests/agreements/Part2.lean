import SpanishLaw.Labour.Contributions
import SpanishLaw.Labour.Dismissal
import SpanishLaw.Labour.Trial
import SpanishLaw.Labour.RestAndHolidays
import SpanishLaw.Labour.Wages
import SpanishLaw.Labour.PartTime
import SpanishLaw.Labour.FixedTerm
import SpanishLaw.Business.Patents
import SpanishLaw.Business.Retail
import SpanishLaw.Business.Agency
import SpanishLaw.Business.PackageTravel
import SpanishLaw.Business.Warranty
import SpanishLaw.Business.Consumers
import SpanishLaw.Civil.OtherLeases
import SpanishLaw.Civil.DwellingLeases
import SpanishLaw.Civil.DwellingRent
import SpanishLaw.Civil.LatePayment
import SpanishLaw.Civil.Repurchase
import SpanishLaw.Civil.Timeshare
import SpanishLaw.Civil.Sale
import SpanishLaw.Civil.Insurance
import SpanishLaw.Civil.DamageInsurance
import SpanishLaw.Family.Separation
import SpanishLaw.Family.SuccessionAgreements
import SpanishLaw.Family.Gifts
import SpanishLaw.Family.Collation
import SpanishLaw.Public.Arbitration
import SpanishLaw.Public.Jurisdiction
import SpanishLaw.Tax.TaxPacts

namespace SpanishLaw.Tests.Agreements.Part2
open SpanishLaw.Core

/-! A026 Acuerdo en conciliación previa -/

/-- Clause 5: the worker gives up unemployment benefit for six months. -/
theorem a026_benefit_waiver_void : Labour.Contributions.Clause.workerGivesUpRight.holds = false := by decide

/-- Clause 2 is no fault: the sum reaches the compensation of the act. -/
theorem a026_compensation_enough :
    Labour.Dismissal.unfairCompensationFor (euros 26400) true ⟨2022, 2, 1⟩ ⟨2026, 11, 30⟩ ≤ euros 11600 := by decide

/-! A027 Escritura de divorcio con convenio regulador -/

/-- No minors, both in person with a lawyer, over three months married, the dependent son consents. -/
theorem a027_notarial_divorce_valid :
    Family.Separation.Body.open .notary .joint ⟨false, false⟩ = true ∧
    Family.Separation.inTime .notary .joint false ⟨2001, 6, 16⟩ ⟨2026, 12, 9⟩ = true ∧
    Family.Separation.notaryCompetent true true = true ∧
    (Family.Separation.Deed.mk true true true true [true]).complete = true ∧
    Family.Separation.missingItems [.pets, .homeUse, .burdensAndSupport, .liquidation, .pension]
      [.pets, .homeUse, .burdensAndSupport, .liquidation, .pension] = [] := by decide

/-- Assessed: no harm to the son, a spouse or the dog. -/
theorem a027_notary_goes_on : Family.Separation.notaryGoesOn ⟨.none, .none, false⟩ = true := by decide

/-! A028 Pacto de no competencia -/

theorem a028_non_compete_too_long (ended : Date) (h : ended = ⟨2027, 1, 31⟩) :
    (Labour.Trial.NonCompete.mk false (.months 12) .established .established).withinTerm ended = false := by subst h; decide

theorem a028_ceiling_is_six_months : Labour.Trial.nonCompeteMax false = .months 6 := by decide

/-! A029 Acuerdo sobre una invención -/

def inventionA029 : Business.Patents.EmployeeInvention := ⟨true, false, true, true, .established, false⟩

theorem a029_employer_took_in_time :
    inventionA029.owner = some .inventorEmployerMayTake ∧
    (⟨2026, 3, 26⟩ : Date) ≤ Business.Patents.reportUntil ⟨2026, 3, 2⟩ false ∧
    (⟨2026, 6, 12⟩ : Date) ≤ Business.Patents.employerTakesUntil ⟨2026, 3, 26⟩ ∧
    Business.Patents.compensationDue .inventorEmployerMayTake true false false .unassessed = some true := by decide

/-! A030 Contrato de franquicia -/

theorem a030_disclosure_too_late :
    Business.Retail.disclosedInTime .plain (some ⟨2026, 11, 23⟩) ⟨2026, 12, 9⟩ = false := by decide

/-- Too late also when each calendar day is counted. -/
theorem a030_too_late_in_calendar_days : ¬ civilExpiry ⟨2026, 11, 23⟩ (.days 20) ≤ ⟨2026, 12, 9⟩ := by decide

/-! A031 Contrato de arrendamiento de local de negocio -/

theorem a031_deposit_and_guarantee_allowed :
    Civil.DwellingRent.LeaseKind.otherUse.deposit false * euros 1500 = euros 3000 ∧
    Civil.DwellingRent.guaranteesAllowed .otherUse .naturalPerson 48 (euros 1500) (euros 9000) false = true := by decide

theorem a031_exclusions_by_name_stand :
    Civil.OtherLeases.governs false (.exclusion true) = .contract ∧
    Civil.DwellingLeases.clauseStands (.otherUseTitle true true) true false = true ∧
    Tax.TaxPacts.clauseEffect .otherLease .realEstate .second = .binding := by decide

/-! A032 Escritura de pacto sobre la herencia (Lugo): regional civil law, the model gives no answer; no theorem. -/

/-! A033 Contrato de trabajo indefinido -/

theorem a033_trial_allowed :
    Labour.Trial.legalMax .indefinite false 19 = some (.months 3) ∧
    Labour.Trial.pactValid true false false = true ∧
    Labour.Trial.longestUntil .indefinite false 19 none ⟨2026, 12, 14⟩ = some (some ⟨2027, 3, 13⟩) ∧
    (∀ d ∈ [1, 10, 40], Labour.Trial.daysAdded .temporaryIncapacity true d = d) := by decide

theorem a033_pay_and_holidays_enough :
    Labour.Wages.minimum2026.year ≤ euros 20400 ∧ Labour.RestAndHolidays.annualDays (some 30) = 30 := by decide

/-! A034 Contrato de servicios profesionales -/

theorem a034_payment_term_void :
    Civil.LatePayment.applies .business .business .priceOfGoodsOrServices = true ∧
    Civil.LatePayment.ceiling .otherBusiness .service false = some (.days 60) ∧
    (∀ legal, Civil.LatePayment.verdict (.term 75) legal = .void) :=
  ⟨by decide, by decide, fun _ => rfl⟩

/-! A035 Contrato de arrendamiento de vivienda habitual -/

theorem a035_guarantees_and_charges_allowed :
    Civil.DwellingRent.LeaseKind.habitual.deposit false * euros 620 = euros 620 ∧
    Civil.DwellingRent.guaranteesAllowed .habitual .naturalPerson 12 (euros 620) (euros 1240) false = true ∧
    Civil.DwellingRent.Charge.communityCosts.onTenant true = true ∧
    Civil.DwellingRent.Charge.metered.onTenant true = true := by decide

/-- The daughter needs the home from the second year on, with two months' notice. -/
theorem a035_recovery_for_daughter_allowed :
    (Civil.DwellingLeases.Need.mk .naturalPerson true .firstDegree true ⟨2027, 1, 1⟩ ⟨2027, 11, 1⟩ true ⟨2028, 1, 1⟩).mayRecover := by
  unfold Civil.DwellingLeases.Need.mayRecover Civil.DwellingLeases.Need.announced; decide

/-! A036 Escritura de compraventa -/

/-- Twelve years are cut to ten: on the last agreed day the right is gone. -/
theorem a036_repurchase_too_long :
    Civil.Repurchase.months (some 144) = 120 ∧
    Civil.Repurchase.ends ⟨2026, 11, 26⟩ (some 144) = ⟨2036, 11, 26⟩ ∧
    Civil.Repurchase.ends ⟨2026, 11, 26⟩ (some 144) < civilExpiry ⟨2026, 11, 26⟩ (.years 12) := by decide

/-! A037 Contrato de producto vacacional de larga duración -/

def papersA037 : Civil.Timeshare.Papers := ⟨⟨2026, 3, 3⟩, ⟨2026, 3, 3⟩, some ⟨2026, 3, 3⟩, some ⟨2026, 2, 16⟩⟩

theorem a037_plan_and_withdrawal_lawful :
    (Civil.Timeshare.Deal.mk .holidayProduct ⟨2026, 3, 3⟩ 60 false true true false).covered = true ∧
    papersA037.withdrawalEnds = ⟨2026, 3, 17⟩ ∧
    Civil.Timeshare.advanceBanned .holidayProduct papersA037 none ⟨2026, 4, 7⟩ = false ∧
    Civil.Timeshare.planLawful (List.replicate 5 (euros 450)) = true ∧
    Civil.Timeshare.mayQuit 2 ⟨2027, 3, 18⟩ ⟨2027, 4, 1⟩ = true := by decide

/-! A038 Pacto de horas complementarias -/

def contractA038 : Labour.PartTime.Contract := ⟨1440, 2400, 1440, true⟩

theorem a038_hours_and_notice_allowed :
    contractA038.pactMax (some 432) none = 432 ∧ contractA038.voluntaryMax 432 none = 216 ∧
    Labour.PartTime.noticeDays none = 3 := by decide

theorem a038_exit_allowed (r : Labour.PartTime.Reason) (h : r ≠ .other) :
    (Labour.PartTime.freeFromPact ⟨2026, 12, 9⟩ ⟨2027, 12, 9⟩ r).isSome = true := by
  revert h; cases r <;> decide

/-! A039 Contrato de agencia -/

theorem a039_agency_clauses_allowed :
    Business.Agency.delCredereValid true true = true ∧
    Business.Agency.paymentDue ⟨2027, 2, 15⟩ = ⟨2027, 4, 30⟩ ∧
    Business.Agency.competitionClauseValid true true true 24 none = true := by decide

/-- One month for each year, at least three and at most six, on both sides. -/
theorem a039_notice_long_enough :
    ∀ years ∈ List.range 12, Business.Agency.agreedNoticeValid (max 3 (min 6 years)) (max 3 (min 6 years)) (12 * years) = true := by decide

/-! A040 Convenio arbitral -/

theorem a040_two_arbitrators_not_allowed : Public.Arbitration.number (some 2) = none := by decide

/-! A041 Contrato de compraventa de vivienda usada -/

theorem a041_taxes_and_costs_allowed :
    Tax.TaxPacts.clauseEffect (.sale false) (.urbanLandGain false false) .second = .binding ∧
    Tax.TaxPacts.clauseEffect (.sale false) .transfer .second = .idle ∧
    Tax.TaxPacts.clauseEffect (.sale false) .realEstate .second = .binding ∧
    Tax.TaxPacts.pursued (.urbanLandGain false false) (some .second) = .first ∧
    Tax.TaxPacts.saleCost .originalDeed (some .second) false = .second := by decide

/-! A042 Contrato de viaje combinado -/

theorem a042_cancellation_notice_too_late :
    Business.PackageTravel.tooFewNoticeBy 8 ⟨2026, 6, 12⟩ = ⟨2026, 5, 23⟩ ∧
    Business.PackageTravel.cancelsWithoutDamages true 8 ⟨2026, 6, 12⟩ ⟨2026, 6, 2⟩ false = false := by decide

/-! A043 Escritura de pacto sobre la herencia (Burgos) -/

theorem a043_sale_of_future_inheritance_void :
    Family.SuccessionAgreements.Pact.valid .common .saleOfExpectedInheritance .anyContract false = some false := by decide

/-! A044 Contrato de cesión de crédito -/

theorem a044_lawyer_may_not_buy :
    Civil.Sale.mayBuy .lawyerInTheCase .ordinary = false ∧ Civil.Sale.purchaseIsVoid .lawyerInTheCase .ordinary = true := by decide

/-! A045 Condiciones generales de alquiler de máquinas de café -/

theorem a045_imposed_forum_clause_void (value : Option NatCents) :
    Public.Jurisdiction.expressValid ⟨.general, .other, value, true, false, true⟩ = false := by
  simp [Public.Jurisdiction.expressValid]

/-! A046 Escritura de donación -/

theorem a046_gift_valid :
    (Family.Gifts.LandGift.mk true true (some ⟨2027, 1, 30⟩) true false true none).valid = true ∧
    (Family.Gifts.Extent.mk false true false).allowed = true ∧
    Family.Gifts.ReturnTo.donor.valid = true ∧
    (Family.Collation.Receiver.mk true true false false false).collates = false := by decide

/-! A047 Contrato de aprovechamiento por turno -/

def papersA047 : Civil.Timeshare.Papers := ⟨⟨2026, 6, 10⟩, ⟨2026, 6, 10⟩, some ⟨2026, 6, 10⟩, some ⟨2026, 5, 25⟩⟩

theorem a047_advance_banned :
    papersA047.withdrawalEnds = ⟨2026, 6, 24⟩ ∧
    Civil.Timeshare.advanceBanned .timeshare papersA047 none ⟨2026, 6, 10⟩ = true := by decide

/-! A048 Contrato de duración determinada por sustitución -/

theorem a048_selection_cover_too_long :
    Labour.FixedTerm.longestUntil .selection ⟨none, none⟩ ⟨2026, 12, 16⟩ = some ⟨2027, 3, 15⟩ ∧
    (⟨2027, 3, 15⟩ : Date) < ⟨2027, 4, 15⟩ := by decide

/-! A049 Seguro de responsabilidad civil profesional -/

theorem a049_term_and_claims_clause_stand :
    Civil.Insurance.termsOk 10 1 = true ∧
    Civil.Insurance.oppositionInTime false false ⟨2036, 1, 29⟩ ⟨2036, 2, 29⟩ = true ∧
    Civil.Insurance.oppositionInTime true false ⟨2035, 12, 29⟩ ⟨2036, 2, 29⟩ = true ∧
    (Civil.DamageInsurance.TimeClause.claimDuringPolicy 24).stands true = true ∧
    (Civil.Insurance.Presentation.mk true true true false).binds true = true := by decide

/-! A050 Contrato de compraventa de vehículo usado -/

theorem a050_warranty_and_delivery_allowed :
    (Business.Warranty.Supply.secondHand (some 12)).months = 12 ∧
    Business.Warranty.presumptionMonths (.secondHand (some 12)) (some 12) = 12 ∧
    Business.Consumers.deliveryDue ⟨2026, 12, 9⟩ (some ⟨2027, 1, 23⟩) = ⟨2027, 1, 23⟩ := by decide

end SpanishLaw.Tests.Agreements.Part2
