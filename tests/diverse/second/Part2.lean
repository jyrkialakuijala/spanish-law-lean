import SpanishLaw.Business.TradeSecrets
import SpanishLaw.Civil.CoOwnership
import SpanishLaw.Labour.HealthAndSafety

namespace SpanishLaw.Tests.DiverseSecond.Part2

open SpanishLaw.Core

/-! W029: ACUERDO DE COTITULARIDAD DE SECRETO EMPRESARIAL -/

/-- Clause 1: known only to the two, valuable because secret, kept encrypted with logged access. -/
def w029Formula : Business.TradeSecrets.Information := ⟨.established, .established, .established⟩

/-- Clauses 4 and 5: exclusive licence, use reserved for the co-owners, sublicences agreed. -/
def w029Exclusive : Business.TradeSecrets.Licence := ⟨true, true, true⟩

/-- Clauses 1-3: a trade secret; each may exploit it after notice; one may license because both agreed to it. -/
theorem w029_exploitation_and_licence_allowed :
    w029Formula.isTradeSecret = some true ∧ Business.TradeSecrets.coOwnerMayExploit true = true ∧
    Business.TradeSecrets.coOwnerMayLicense true false = true := by decide

/-- Clauses 4 and 5: the co-owners keep their use, and the licensee may grant sublicences. -/
theorem w029_exclusive_licence_keeps_use :
    w029Exclusive.licensorMayUse = true ∧ w029Exclusive.mayPassOn = true := by decide

/-- Clause 6: liability for lack of title can be excluded, but not in bad faith, as the clause says. -/
theorem w029_exclusion_of_liability_stands :
    Business.TradeSecrets.answersForTitle true true true false = false ∧
    Business.TradeSecrets.answersForTitle true true true true = true := by decide

/-- Clause 7: costs by shares, 60 and 40 per cent (of 1000 euros, as an example). -/
theorem w029_costs_by_share :
    Civil.CoOwnership.partOf (euros 1000) 2 (some 6000) = euros 600 ∧
    Civil.CoOwnership.partOf (euros 1000) 2 (some 4000) = euros 400 := by decide

/-! W045: ACUERDO DE ACTIVIDADES PREVENTIVAS PARA 2027 -/

/-- Clause 3: although the service is contracted out, the employer still answers when the measures fail; an agreement that lowers the duties does not hold. -/
theorem w045_employer_not_relieved :
    Labour.HealthAndSafety.employerAnswers false false true false = some true ∧
    Labour.HealthAndSafety.Agreement.lowersOrWaives.holds = false := by decide

end SpanishLaw.Tests.DiverseSecond.Part2
