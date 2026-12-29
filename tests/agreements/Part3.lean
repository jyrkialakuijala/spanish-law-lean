import SpanishLaw.Business.ConsumerCredit
import SpanishLaw.Business.CopyrightContracts
import SpanishLaw.Business.FoodChain
import SpanishLaw.Business.OwnShares
import SpanishLaw.Business.Resolutions
import SpanishLaw.Business.UnfairTerms
import SpanishLaw.Business.Warranty
import SpanishLaw.Civil.Associations
import SpanishLaw.Civil.Breach
import SpanishLaw.Civil.CommercialSale
import SpanishLaw.Civil.DwellingRent
import SpanishLaw.Civil.Interest
import SpanishLaw.Civil.LatePayment
import SpanishLaw.Civil.Loan
import SpanishLaw.Civil.MortgageCredit
import SpanishLaw.Civil.RealRights
import SpanishLaw.Civil.Sale
import SpanishLaw.Civil.Works
import SpanishLaw.Labour.Trial
import SpanishLaw.Public.Arbitration
import SpanishLaw.Public.DataProtection
import SpanishLaw.Public.Jurisdiction
import SpanishLaw.Public.PrivateSecurity
import SpanishLaw.Public.Telecommunications
import SpanishLaw.Tax.CashPayments

/-! Agreements A051 to A075, judged with the definitions of the project. -/

namespace SpanishLaw.Tests.Agreements.Part3

open SpanishLaw SpanishLaw.Core

-- A051 Sale of a used printing press between companies
theorem a051_sale_of_press_valid :
    Civil.LatePayment.ceiling .otherBusiness .ordinary false = some (.days 60) ∧
    (Civil.LatePayment.lastDay ⟨⟨2026, 3, 16⟩, none, some 30⟩).isSome = true ∧
    Civil.Breach.waiverVoid .gross = false ∧
    Public.Jurisdiction.expressValid ⟨.general, .other, some (euros 15000 + 1), false, false, true⟩ = true := by decide

-- A052 Shareholders' agreement: the S.L. lends the price of its own participations
theorem a052_financial_assistance_forbidden :
    Business.OwnShares.mayHelp .limited .financePurchase ⟨true, false, false, false, false, false⟩ = false := by decide

-- A053 Temporary lease of a dwelling
def a053Lease : Civil.DwellingLeases.Lease :=
  ⟨.temporaryDwelling, true, none, ⟨2026, 12, 11⟩, 304, false, true, .established, .denied, 1⟩

theorem a053_temporary_lease_valid :
    Civil.DwellingLeases.regime none a053Lease = some .temporary ∧ Civil.DwellingLeases.temporaryLengthAllowed a053Lease = true ∧
    Civil.DwellingLeases.temporaryExtensionAllowed true true true 14 = true ∧
    Civil.DwellingRent.LeaseKind.temporary.deposit false * euros 700 = euros 700 ∧
    Civil.DwellingRent.guaranteesAllowed .temporary .naturalPerson 10 (euros 700) (euros 700) false = true ∧
    Civil.DwellingLeases.mayWithdraw true ⟨2026, 12, 11⟩ ⟨2027, 1, 1⟩ ⟨2027, 1, 11⟩ ∧
    Civil.DwellingRent.landlordRepairs true .ordinaryWear = true ∧ Civil.DwellingRent.Charge.metered.onTenant true = true := by decide

-- A054 Cameras in a garage: images kept for 45 days
theorem a054_images_kept_too_long :
    ∃ d, Public.DataProtection.imagesUntil .plain ⟨2026, 6, 1⟩ false = some d ∧ d < (⟨2026, 6, 1⟩ : Date).addDays 45 :=
  ⟨⟨2026, 7, 1⟩, by decide, by decide⟩

-- A055 Consumer loan: 1 % for early repayment also in the last year (1,000 euros repaid, high justified cost)
theorem a055_early_repayment_fee_too_high :
    (Business.ConsumerCredit.Credit.mk true true (euros 7500) false false false .no (euros 864 + 60) false false false).has .earlyRepayment = true ∧
    Business.ConsumerCredit.Repayment.fee ⟨euros 1000, false, true, false, false, euros 40, euros 40, none⟩ = euros 5 ∧
    euros 5 < applyBpsFloor (euros 1000) 100 := by decide

-- A056 Supply of valves with summary invoices
theorem a056_summary_invoices_valid :
    Civil.LatePayment.summaryInvoiceDue ⟨2027, 1, 1⟩ 15 60 = some ((⟨2027, 1, 8⟩ : Date).addDays 60) ∧
    Civil.LatePayment.summaryInvoiceDue ⟨2027, 1, 16⟩ 15 60 = some ((⟨2027, 1, 23⟩ : Date).addDays 60) ∧
    Civil.LatePayment.summaryInvoiceDue ⟨2027, 2, 16⟩ 13 60 = some ((⟨2027, 2, 22⟩ : Date).addDays 60) ∧
    (Civil.LatePayment.lastDay ⟨⟨2027, 1, 31⟩, none, some 60⟩).isSome = true ∧
    Civil.LatePayment.verdict (.rate 900) (Civil.LatePayment.legalDefaultRate 200) = .openToReview ∧
    Civil.CommercialSale.visibleDefectAction .packed ⟨2027, 1, 4⟩ ⟨2027, 1, 8⟩ false = some true := by decide

-- A057 Right of superficies for 99 years
theorem a057_superficies_valid :
    (Civil.RealRights.Superficies.mk true true (some 99) true).valid = true ∧
    Civil.RealRights.compensationForBuilding none = 0 ∧ Civil.RealRights.landownerMayBuyFirst true = true := by decide

-- A058 Used van: liability 18 months, presumption cut to 12
theorem a058_presumption_too_short :
    (Business.Warranty.Supply.secondHand (some 18)).months = 18 ∧
    Business.Warranty.presumptionMonths (.secondHand (some 18)) (some 12) = 24 ∧
    Business.Warranty.proofOn (.secondHand (some 18)) (some 12) ⟨2026, 12, 11⟩ ⟨2028, 1, 11⟩ 0 false = .business ∧
    Business.UnfairTerms.RightsLimited.conformityRulesWorsened.listed = some true := by decide

-- A059 Mortgage loan at a fixed rate
theorem a059_mortgage_clauses_valid :
    (Civil.MortgageCredit.Preparation.mk ⟨2026, 9, 24⟩ none (some ⟨2026, 10, 14⟩) true).mayAuthorise ⟨2026, 10, 16⟩ = true ∧
    Civil.MortgageCredit.noticeClauseOk (.months 1) = true ∧
    Civil.MortgageCredit.Regime.fixedRate.capBps ⟨2026, 10, 16⟩ ⟨2036, 10, 16⟩ = 200 ∧
    Civil.MortgageCredit.Regime.fixedRate.capBps ⟨2026, 10, 16⟩ ⟨2036, 10, 17⟩ = 150 ∧
    Civil.MortgageCredit.defaultRate true true true 290 (some 590) = some 590 ∧
    (Civil.MortgageCredit.Default.mk (euros 180000) (euros 5400) 1 true).largeEnough = true ∧
    (Civil.MortgageCredit.Default.mk (euros 180000) (euros 12600) 1 false).largeEnough = true ∧
    Civil.MortgageCredit.TiedProduct.propertyDamageInsurance.mayBeDemanded = true ∧
    (Civil.MortgageCredit.Reaction.mk false false false).lawful true = true ∧
    Civil.MortgageCredit.Cost.appraisal.payer = .borrower ∧ Civil.MortgageCredit.Cost.agency.payer = .lender ∧
    Civil.MortgageCredit.Cost.notaryDeed.payer = .lender ∧ Civil.MortgageCredit.Cost.landRegistry.payer = .lender := by decide

-- A060 Transfer of copyright: the author promises to create no other marine characters for four years
theorem a060_promise_not_to_create_void : Business.CopyrightContracts.promiseNotToCreateValid = false := by decide

-- A061 Engineering services between businesses
theorem a061_services_valid :
    Civil.LatePayment.ceiling .otherBusiness .service false = some (.days 60) ∧
    (Civil.LatePayment.lastDay ⟨⟨2026, 5, 29⟩, none, some 60⟩).isSome = true ∧
    Civil.LatePayment.invoiceSentInTime ⟨2026, 5, 29⟩ ⟨2026, 6, 3⟩ = true ∧
    Civil.Breach.waiverVoid .slight = false ∧ Civil.Breach.waiverVoid .gross = false := by decide

-- A062 Volunteer of sixteen with the consent of both parents
theorem a062_volunteer_agreement_valid :
    Civil.Associations.mayVolunteer 16 true false true false = true ∧ Civil.Associations.agreementFormOk true true true = true ∧
    Civil.Associations.Benefit.wage.owed = false ∧ Civil.Associations.Benefit.costs.owed = true ∧
    Civil.Associations.Benefit.accidentAndSicknessCover.owed = true ∧
    Public.Arbitration.binds .signedDocument .negotiatedContract false = true := by decide

-- A063 Loan that states 24,000 euros received when 21,000 were handed over
def a063Facts : Civil.Interest.UsuryFacts :=
  ⟨.unassessed, .unassessed, .unassessed, .unassessed, decide (euros 21000 < euros 24000), false⟩

theorem a063_overstated_loan_void (r : Civil.Interest.Reading) :
    Civil.Interest.usuryActCovers .loan = some true ∧ Civil.Interest.usurious r a063Facts = some true :=
  ⟨rfl, Civil.Interest.overstated_loan_is_always_void r a063Facts (by decide)⟩

-- A064 Renovation of a kitchen at a fixed price
theorem a064_works_contract_valid :
    Civil.Works.mayRaiseLumpSum false false false false = false ∧ Civil.Works.mayRaiseLumpSum true true true false = true ∧
    Civil.Breach.creditorMayAskBoth ⟨euros 50, false, false, true⟩ = true ∧
    Civil.Works.contractorAnswers false true = true ∧
    (∀ e w p : NatCents, Civil.Works.withdrawalCost e w p = e + w + p) :=
  ⟨by decide, by decide, by decide, by decide, fun _ _ _ => rfl⟩

-- A065 Lease of a home: property tax put on the tenant
theorem a065_property_tax_on_tenant_void :
    Civil.DwellingLeases.wordingOn ⟨2026, 12, 10⟩ = .of2026 ∧ (Civil.DwellingRent.Charge.tax false).onTenant true = false ∧
    Civil.DwellingLeases.clauseStands .dwellingTitle true ((Civil.DwellingRent.Charge.tax false).onTenant true) = false := by decide

-- A066 Statutes of an association: treasurer who is no member
theorem a066_outsider_on_board : Civil.Associations.mayBeOnBoard false true true false = false := by decide

-- A067 Supply of tinned vegetables to a wholesaler
theorem a067_food_supply_valid :
    Civil.LatePayment.ceiling .trader .otherFood false = some (.days 60) ∧ (Civil.LatePayment.Ceiling.days 60).permits 60 = true ∧
    Business.FoodChain.priceOk .processor 135 109 = true ∧
    Business.FoodChain.extraPaymentByArticle12 true false true = true ∧
    Business.FoodChain.Practice.listingOrShelfFee.lawful true = true ∧
    Business.FoodChain.Practice.returnsUnsoldWithoutPaying.lawful true = true ∧
    Public.Jurisdiction.expressValid ⟨.general, .other, some (euros 15000 + 1), false, false, true⟩ = true := by decide

-- A068 Sale of a dwelling to a consumer: earnest money lost by her, only given back by the seller
theorem a068_earnest_money_without_mirror :
    Business.UnfairTerms.unfair (Business.UnfairTerms.OneSided.keepsPaymentsOnWithdrawal false).listed none = some true ∧
    Civil.Sale.sellerHandsOver .seller (euros 6000) = euros 12000 := by decide

-- A069 Consumer loan
theorem a069_consumer_loan_valid :
    (Business.ConsumerCredit.Credit.mk true true (euros 9000) false false false .no (euros 1317 + 96) false false false).has .withdrawal = true ∧
    Business.ConsumerCredit.withdrawalEnds ⟨2026, 12, 10⟩ (some ⟨2026, 12, 10⟩) = some ((⟨2026, 12, 10⟩ : Date).addDays 14) ∧
    Business.ConsumerCredit.Repayment.fee ⟨euros 1000, true, true, false, false, euros 100, euros 100, none⟩ = applyBpsFloor (euros 1000) 100 ∧
    Business.ConsumerCredit.Repayment.fee ⟨euros 1000, false, true, false, false, euros 100, euros 100, none⟩ = applyBpsFloor (euros 1000) 50 ∧
    Business.ConsumerCredit.defencesAgainstAssignee = true ∧
    (Business.UnfairTerms.ByWill.damagesForBreach .denied).listed = some false := by decide

-- A070 Loan between friends, half of it in cash
theorem a070_private_cash_loan_valid :
    (Tax.CashPayments.Operation.mk .private_ .private_ false (euros 18000) (euros 9000) false).forbidden = false ∧
    Civil.Loan.owesInterest false .written = true ∧
    Civil.Interest.defaultRate (.general .civil (some 700) (some 500)) 325 = some 700 := by decide

-- A071 Bathroom works for 1,950 euros paid in cash in three parts
theorem a071_cash_payment_forbidden :
    (Tax.CashPayments.Operation.mk .private_ .business false (3 * euros 650) (3 * euros 650) false).forbidden = true := by decide

-- A072 Fresh lettuce paid after 45 days
theorem a072_fresh_food_paid_late :
    Civil.LatePayment.ceiling .otherBusiness .freshOrPerishableFood false = some (.days 30) ∧
    (Civil.LatePayment.Ceiling.days 30).permits 45 = false := by decide

-- A073 Video surveillance of a gas store, with sound in the valve room
theorem a073_surveillance_with_sound_valid :
    (Public.DataProtection.Monitoring.mk .workArea true true true true true .established).allowed = some true ∧
    Public.PrivateSecurity.Service.guarding.allowed .securityFirm = true ∧
    Public.PrivateSecurity.cameraLawful false false false false false = true ∧
    (∃ d, Public.DataProtection.imagesUntil .plain ⟨2026, 7, 1⟩ false = some d ∧ (⟨2026, 7, 1⟩ : Date).addDays 20 ≤ d) ∧
    (Civil.LatePayment.lastDay ⟨⟨2026, 7, 1⟩, none, some 30⟩).isSome = true :=
  ⟨by decide, by decide, by decide, ⟨⟨2026, 8, 3⟩, by decide, by decide⟩, by decide⟩

-- A074 Full dedication and non-competition of an engineer
def a074Clause : Labour.Trial.NonCompete := ⟨true, .years 2, .established, .established⟩

theorem a074_non_compete_valid :
    Labour.Trial.restrictionAllowed true true none = some true ∧ a074Clause.valid = some true ∧
    a074Clause.withinTerm ⟨2027, 6, 30⟩ = true ∧ Labour.Trial.freeAgainFrom ⟨2027, 3, 1⟩ = (⟨2027, 3, 1⟩ : Date).addDays 31 := by decide

-- A075 Fibre and telephone for a very small firm that waived the limit of 24 months
theorem a075_term_of_36_months_waived :
    Public.Telecommunications.termAllowed (.smallFirmOrAssociation true) 36 false = true ∧
    Public.Telecommunications.termAllowed (.smallFirmOrAssociation false) 36 false = false ∧
    Public.Telecommunications.changeEffective true true true ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ = true ∧
    Public.Telecommunications.freeToLeave (.smallFirmOrAssociation true) .adverseChange false = some true := by decide

end SpanishLaw.Tests.Agreements.Part3
