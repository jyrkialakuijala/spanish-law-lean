import SpanishLaw.Labour.Contracts
import SpanishLaw.Labour.WorkingTime
import SpanishLaw.Public.Education
import SpanishLaw.Public.AdministrativeReview
import SpanishLaw.Business.UnfairCompetition
import SpanishLaw.Tax.LocalTaxes

namespace SpanishLaw.Tests.DiverseSecond.Part1

open SpanishLaw.Core

-- W002 Contrato de suministro de cristalería. Lot B: 21.6 % of lead oxide by the annexed analysis, sold as "Cristal al plomo 24%" on box and shop leaflet.
/-- Lead oxide in tenths of a per cent: measured in lot B, and stated on its box. -/
def w002_measured : Nat := 216
def w002_stated : Nat := 240
/-- The statement is false if the measured content is below the stated one. -/
def w002_statement : Finding := if w002_measured < w002_stated then .established else .denied

/-- Assessed by the matcher: composition is one of the listed aspects, and it can alter the decision of a buyer in the shop. -/
theorem w002_lot_b_name_misleads_consumers :
    w002_statement = .established ∧
    Business.UnfairCompetition.unfairToConsumers none
      [Business.UnfairCompetition.misleading w002_statement .established .established] .unassessed .unassessed = some true := by decide

-- W005 Resolución de admisión a ciclo formativo. Middle-grade technician, 20 years old, no Bachiller, no test, asks for a higher-grade cycle.
def w005_applicant : Public.Education.Applicant where
  secondaryTitle := false
  basicTechnician := false
  technician := true
  bachiller := false
  higherTechnician := false
  universityDegree := false
  courseOrTest := false
  ageInYear := 20
  thirdOrExceptionallySecond := false
  proposedByTeam := false

theorem w005_technician_may_enter_higher_cycle : Public.Education.mayEnter w005_applicant .higherVocational = some true := by decide

/-- The title alone opens the cycle: without it he could not enter. -/
theorem w005_title_is_what_counts : Public.Education.mayEnter { w005_applicant with technician := false } .higherVocational = some false := by decide

/-- The month for the *alzada* that the decision names; example of a notice on 1 July 2026 (the document gives no day). -/
theorem w005_appeal_within_a_month :
    Public.AdministrativeReview.lastDayOfAppeal .plain (.express ⟨2026, 7, 1⟩) = some ⟨2026, 8, 3⟩ := by decide

-- W007 Contrato de actuación musical. Employee born on 30 March 2009, show on 17 July 2026 from 21:15, ninety minutes without a break.
def w007_show : Labour.WorkingTime.Stretch := ⟨21 * 60 + 15, 21 * 60 + 15 + 90⟩

theorem w007_minor_on_the_day : (⟨2026, 7, 17⟩ : Date) < (⟨2009, 3, 30⟩ : Date).addYears 18 ∧ (⟨2009, 3, 30⟩ : Date).addYears 17 ≤ ⟨2026, 7, 17⟩ := by decide

/-- Forty-five minutes lie after ten in the evening, and at seventeen night work is forbidden, though the show itself needs no permit. -/
theorem w007_night_work_of_minor_forbidden :
    Labour.WorkingTime.nightMinutes w007_show = 45 ∧ Labour.Contracts.mayWork 17 .night = false ∧
    Labour.Contracts.mayWork 17 (.publicShow false) = true := by decide

-- W021 Impuesto sobre Actividades Económicas. The gymnasium is run on her own account by a natural person, who is charged the full quota.
/-- A natural person is exempt whatever her turnover and however long she has been in business, so no quota can be charged to her. -/
theorem w021_natural_person_is_exempt (turnover : NatCents) (periodsBefore : Nat) (takenOver : Bool) :
    Tax.LocalTaxes.businessTaxExempt .naturalPerson turnover periodsBefore takenOver = true := by
  simp [Tax.LocalTaxes.businessTaxExempt]

end SpanishLaw.Tests.DiverseSecond.Part1
