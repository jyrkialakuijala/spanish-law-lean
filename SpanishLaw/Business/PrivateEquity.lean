import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Private equity: who may invest and what the fund may hold

Marketing of private equity (*entidades de capital-riesgo*, ECR) and other closed-ended vehicles (EICC) to clients who are not professional, papers, capital, compulsory ratio, concentration.

COVERS L:2014:22 13-17, 21, 23-24, 26, 31, 38, 75, 93, 96-100
LEFT OUT L:2014:22 9, 19: which companies are a proper object of the fund, listed companies to be taken private
LEFT OUT L:2014:22 23: definition of the group
LEFT OUT L:2014:22 13, 14, 15, 17: composition of the ratio in detail, foreign funds, exemptions by the commission
LEFT OUT L:2014:22 16: procedure against conflicts in investments within the group
LEFT OUT L:2014:22 21: which companies count for the funds for small business
LEFT OUT L:2014:22 26: company law
LEFT OUT L:2014:22 75: what counts as advertising campaign
LEFT OUT RD:2012:1082 73: hedge funds, in `InvestmentFunds`
LEFT OUT L:2014:22 38: other rules of the closed-ended vehicles
LEFT OUT L:2014:22 93, 94, 95: the other infringements
LEFT OUT L:2014:22 96-100: the penalties that are not fines
LEFT OUT L:2014:22 101: criteria for the penalty
-/

namespace SpanishLaw.Business.PrivateEquity

open SpanishLaw.Core

inductive Vehicle where
  | privateEquity
  /-- Other closed-ended collective investment. -/
  | otherClosedEnded
  deriving DecidableEq, Repr

structure Investor where
  professional : Bool
  commitment : NatCents
  /-- Declared in a paper apart from the contract that he knows the risks. -/
  riskPaperApart : Bool
  /-- Follows a personal recommendation of a firm that gives him advice. -/
  personalRecommendation : Bool
  financialWealth : NatCents
  /-- The investment is kept (the text asks it in the advice route). -/
  kept : Bool
  directorOrEmployeeOfManager : Bool
  /-- The vehicle is listed on a stock exchange. -/
  vehicleListed : Bool
  /-- Proven experience in managing or advising like vehicles. -/
  experienced : Bool
  deriving DecidableEq, Repr

/-- The route of the amount. [L:2014:22 art. 75] «se comprometan a invertir como mínimo 100.000 euros, y declaren por escrito, en un documento distinto del contrato relativo al compromiso de inversión, que son conscientes de los riesgos» -/
def Investor.byAmount (i : Investor) : Bool := decide (euros 100000 ≤ i.commitment) && i.riskPaperApart

/-- The route of advice. [L:2014:22 art. 75] «atendiendo una recomendación personalizada de un intermediario que les preste el servicio de asesoramiento, siempre que, en el caso de que su patrimonio financiero no supere los 500.000 euros, la inversión sea como mínimo de 10.000 euros, y se mantenga, y no represente a su vez más del 10 % de dicho patrimonio» -/
def Investor.byAdvice (i : Investor) : Bool :=
  i.personalRecommendation && (decide (euros 500000 < i.financialWealth) || (decide (euros 10000 ≤ i.commitment) && i.kept && decide (10 * i.commitment ≤ i.financialWealth)))

/-- [L:2014:22 art. 75] «sin necesidad de que concurran los requisitos previstos en las letras a) y b) del apartado 2» -/
def Investor.special (i : Investor) : Bool := i.directorOrEmployeeOfManager || i.vehicleListed || i.experienced

/-- Whether the vehicle may be marketed to the person. For other closed-ended vehicles only professionals: [L:2014:22 art. 75] «se comercializarán exclusivamente entre inversores considerados clientes profesionales» -/
def mayBeMarketed (v : Vehicle) (i : Investor) : Bool :=
  i.professional || match v with
    | .privateEquity => i.byAmount || i.byAdvice || i.special
    | .otherClosedEnded => false

/-- On his own initiative also the other vehicles are open to him. [L:2014:22 art. 75] «podrán suscribirse o adquirirse por parte de los inversores que no tengan la consideración de profesionales, siempre que cumplan los requisitos establecidos en las letras a) y b) del apartado anterior» Paragraph 2 joins its letters by "any of the conditions"; so is it read here too (see `literal_and_is_absurd`). -/
def maySubscribe (v : Vehicle) (i : Investor) : Bool := mayBeMarketed v i || i.byAmount || i.byAdvice

/-- Papers before the subscription by a person who is not professional. [L:2014:22 art. 75] «se deberá entregar con carácter previo a la suscripción o adquisición el folleto informativo» [L:2014:22 art. 75] «se les deberá entregar gratuitamente el documento de datos fundamentales para el inversor» -/
def papersComplete (professional prospectusBefore keyDocumentInTimeAndFree : Bool) : Bool := professional || (prospectusBefore && keyDocumentInTimeAndFree)

/-- Last day to send the yearly report to such investors. [L:2014:22 art. 75] «en los seis primeros meses de cada ejercicio» For a year that is the calendar year. -/
def reportBy (year : Nat) : Date := ⟨year, 6, 30⟩

/-! ## The vehicle -/

/-- [L:2014:22 art. 26] «El capital social suscrito mínimo será de 1.200.000 euros (900.000 euros en el caso de las ECR-Pyme)» [L:2014:22 art. 31] «será de 1.650.000 euros» Other closed-ended vehicles have none: [L:2014:22 art. 38] «No serán de aplicación a las SICC y a los FICC, respectivamente, los requisitos de capital mínimo» -/
def minimumCapital (v : Vehicle) (fund smallBusiness : Bool) : NatCents := if v = .otherClosedEnded then 0 else if fund then euros 1650000 else if smallBusiness then euros 900000 else euros 1200000

/-- Payment of the shares: a quarter at once, the rest later. [L:2014:22 art. 26] «25 por ciento del capital social suscrito» [L:2014:22 art. 26] «en un periodo de 12 meses desde su registro en la CNMV» -/
def fullyPaidBy (registered : Date) : Date := civilExpiry registered (.months 12)

/-- Compulsory ratio of the computable assets. [L:2014:22 art. 13] «como mínimo, el 60 por ciento de su activo computable» [L:2014:22 art. 21] «al menos el 75 por ciento de su activo computable» -/
def compulsoryRatio (smallBusiness : Bool) : BasisPoints := if smallBusiness then 7500 else 6000

/-- Whether the ratio is in order at the end of a business year, the only time at which it is measured: [L:2014:22 art. 13] «deberá cumplirse al finalizar cada ejercicio social» It may be missed for three years from the registration, for 24 months from a sale that broke it, and for three years from new money, if it was kept before. [L:2014:22 art. 17] «Durante los tres primeros años a partir de su inscripción» [L:2014:22 art. 17] «Durante veinticuatro meses, a contar desde que se produzca una desinversión» [L:2014:22 art. 17] «durante los tres años siguientes a la ampliación o a la nueva aportación, si bien se exigirá el cumplimiento del coeficiente con anterioridad»
    The same for the small business vehicles: [L:2014:22 art. 24] «les serán de aplicación las reglas contenidas en el artículo 17» `soldOn`, `newMoneyOn`: only if the ratio was kept just before. -/
def ratioKept (yearEnd registered : Date) (soldOn newMoneyOn : Option Date) (smallBusiness : Bool) (ratio : BasisPoints) : Bool :=
  decide (compulsoryRatio smallBusiness ≤ ratio) || decide (yearEnd ≤ civilExpiry registered (.years 3)) ||
    (match soldOn with
    | some d => decide (yearEnd ≤ civilExpiry d (.months 24))
    | none => false) ||
    match newMoneyOn with
    | some d => decide (yearEnd ≤ civilExpiry d (.years 3))
    | none => false

/-- Concentration at the time of the investment. [L:2014:22 art. 16] «más del 25 por ciento de su activo invertible en el momento de la inversión en una misma empresa, ni más del 35 por ciento en empresas pertenecientes al mismo grupo» Small business vehicles: [L:2014:22 art. 23] «no podrán invertir más del 40 por ciento de su activo invertible en el momento de la inversión en una misma empresa, ni más del 40 por ciento en empresas pertenecientes al mismo grupo»
    Not bound in the first three years: [L:2014:22 art. 17] «El porcentaje previsto en el artículo 16 podrá ser incumplido por las ECR durante los primeros tres años, a partir de la fecha de inicio de operaciones» (`firstThreeYears`). -/
def concentrationLawful (smallBusiness firstThreeYears : Bool) (inCompany inItsGroup : BasisPoints) : Bool :=
  firstThreeYears || if smallBusiness then decide (inCompany ≤ 4000) && decide (inItsGroup ≤ 4000) else decide (inCompany ≤ 2500) && decide (inItsGroup ≤ 3500)

/-- Investment of an ordinary vehicle in its own group or that of its manager: a quarter, if foreseen in the rules, watched by an independent body and disclosed. The first three years free from the quarter, not from those conditions. For the small business vehicles the text is silent. [L:2014:22 art. 16] «Que los estatutos o reglamentos contemplen estas inversiones.» [L:2014:22 art. 16] «una comisión independiente» -/
def ownGroupLawful (firstThreeYears : Bool) (inOwnGroup : BasisPoints) (foreseenWatchedDisclosed : Bool) : Bool :=
  inOwnGroup == 0 || (foreseenWatchedDisclosed && (firstThreeYears || decide (inOwnGroup ≤ 2500)))

/-! ## Selling to the wrong person -/

/-- Greatest fine of the manager. Selling to an investor who is not fit is always very grave: [L:2014:22 art. 93] «La comercialización de los fondos y sociedades previstos en esta Ley a inversores no aptos» The act says nothing on the validity of the subscription.
    [L:2014:22 art. 96] «multa de hasta 300.000 euros» only if the gain cannot be measured, else [L:2014:22 art. 96] «superior al tanto y hasta el quíntuplo del beneficio bruto obtenido» For grave ones [L:2014:22 art. 97] «hasta el tanto del beneficio bruto» or [L:2014:22 art. 97] «multa de hasta 150.000 euros» -/
def managerFineCap (veryGrave : Bool) (grossGain : Option NatCents) : NatCents :=
  match veryGrave, grossGain with
  | true, some g => 5 * g
  | true, none => euros 300000
  | false, some g => g
  | false, none => euros 150000

/-- Fine for a light breach. [L:2014:22 art. 98] «multa por importe de hasta 60.000 euros» -/
def lightFineCap : NatCents := euros 60000

/-- Fine for each director. [L:2014:22 art. 99] «no superior a 300.000 euros» [L:2014:22 art. 100] «no superior a 150.000 euros» -/
def directorFineCap (veryGrave : Bool) : NatCents := if veryGrave then euros 300000 else euros 150000

/-! ## Theorems -/

/-- The advice route turns at 500 000 euros of wealth: up to it a client may put in at most a tenth (50 000 euros); one cent above it the text sets neither a least nor a greatest amount. -/
theorem cliff_at_half_million (i : Investor) (h : euros 500000 < i.financialWealth) (hr : i.personalRecommendation = true) : i.byAdvice = true := by
  simp [Investor.byAdvice, hr, h]

/-- Up to that wealth no more than 50 000 euros on advice. -/
theorem at_most_fifty_thousand (i : Investor) (h : i.financialWealth ≤ euros 500000) (ha : i.byAdvice = true) : i.commitment ≤ euros 50000 := by
  simp only [Investor.byAdvice, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  unfold euros NatCents at *
  omega

/-- Paragraph 3 taken by its letter, with both conditions at once. -/
def ownInitiativeLiteral (i : Investor) : Bool := i.byAmount && i.byAdvice

/-- FINDING: paragraph 3 asks of who comes on his own initiative the requirements of letters a "and" b, where paragraph 2 is content with any one of them; by its letter it would be harder to buy unasked than when solicited. The like rule for hedge funds has "or".
    [L:2014:22 art. 75] «en las letras a) y b) del apartado anterior» [L:2014:22 art. 75] «cuando reúnan alguna de las condiciones siguientes» [RD:2012:1082 art. 73] «siempre que cumplan los requisitos establecidos en la letra a) o b) del apartado anterior» -/
theorem literal_and_is_absurd : ∃ i : Investor, mayBeMarketed .privateEquity i = true ∧ ownInitiativeLiteral i = false :=
  ⟨⟨false, euros 100000, true, false, euros 900000, true, false, false, false⟩, by decide⟩

/-- FINDING: a grave breach with a small measurable gain is capped by that gain, so that it may be punished less than a light one; the text sets no least sum.
    [L:2014:22 art. 97] «hasta el tanto del beneficio bruto obtenido» [L:2014:22 art. 98] «hasta 60.000 euros» -/
theorem grave_cheaper_than_light (g : NatCents) (h : g < lightFineCap) : managerFineCap false (some g) < lightFineCap := h

/-- What may be marketed may also be subscribed; the converse fails for closed-ended vehicles that are not private equity. -/
theorem subscription_wider (v : Vehicle) (i : Investor) (h : mayBeMarketed v i = true) : maySubscribe v i = true := by simp [maySubscribe, h]

theorem own_initiative_matters : ∃ i : Investor, mayBeMarketed .otherClosedEnded i = false ∧ maySubscribe .otherClosedEnded i = true :=
  ⟨⟨false, euros 100000, true, false, euros 900000, true, false, false, false⟩, by decide⟩

/-- 100 000 euros without the paper apart do not help. -/
theorem paper_needed (i : Investor) (h : i.riskPaperApart = false) : i.byAmount = false := by simp [Investor.byAmount, h]

/-! ## Worked cases -/

/-- Advised, 20 000 euros of a wealth of 150 000: more than a tenth. With a wealth of 200 000: lawful. -/
example : mayBeMarketed .privateEquity ⟨false, euros 20000, true, true, euros 150000, true, false, false, false⟩ = false ∧
    mayBeMarketed .privateEquity ⟨false, euros 20000, false, true, euros 200000, true, false, false, false⟩ = true := by decide

/-- Registered on 1 February 2024 with 40 per cent invested: in order at the end of 2026, no longer at the end of 2027, but for new money of June 2025. -/
example : ratioKept ⟨2026, 12, 31⟩ ⟨2024, 2, 1⟩ none none false 4000 = true ∧ ratioKept ⟨2027, 12, 31⟩ ⟨2024, 2, 1⟩ none none false 4000 = false ∧
    ratioKept ⟨2027, 12, 31⟩ ⟨2024, 2, 1⟩ none (some ⟨2025, 6, 1⟩) false 4000 = true := by decide

end SpanishLaw.Business.PrivateEquity
