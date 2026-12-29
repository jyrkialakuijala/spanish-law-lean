import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Consumer credit

Ley 16/2011: which loans to consumers it governs and which of its rules, form and what happens when it fails, withdrawal, early repayment, credit linked to a purchase (*contrato de crédito vinculado*), overdrafts, undue charges, end of open-ended credit, and the annual rate. Default, early maturity, instalments and the annual rate by months are in `ConsumerCreditDefault.lean`. The act is
repealed from 25 January 2027 by Real Decreto-ley 44/2026, which brings limits on the cost of credit. Contracts concluded before keep the old rules, save for undue charges, default charges and renegotiation (its arts. 56, 58 and 66), for contracts
renewed with a longer term or a higher limit, and for open-ended or renewable credit, which must be adapted within three months (its first and second transitional provisions). Some articles of the old act (10, 12, 18, 19, 20, 32 and parts of 16 and 22) stay until a regulation comes.

COVERS L:2011:16 1-11, 13-14, 16, 18-32
COVERS RDL:2026:44 da-12
LEFT OUT L:2011:16 1, 6: definitions of what credit is; which costs belong to the total cost
LEFT OUT L:2011:16 3: credit by investment firms for securities, settlements in court, deferral of an existing debt free of charge, pawn, all as one input
LEFT OUT L:2011:16 4: agreements on deferred payment after default, for which another part of the act holds
LEFT OUT L:2011:16 5: choice of a foreign law
LEFT OUT L:2011:16 8, 10, 11, 13: contents of the information and explanations; suppliers who are only secondary intermediaries
LEFT OUT L:2011:16 7: duties of information under the law on data protection
LEFT OUT L:2011:16 16: the list of what the contract must state
LEFT OUT RDLEG:2007:1 110: its rule is in `DistanceContracts.lean`; here only its subject
LEFT OUT L:2011:16 9: the representative example in advertising in detail
LEFT OUT L:2011:16 14: databases on solvency
LEFT OUT L:2011:16 18, 19: information on changes of a published reference rate at intervals
LEFT OUT L:2011:16 22: contents of the agreement on changes; notice of each change
LEFT OUT L:2011:16 27: reasons to stop further draws; premiums of accessory insurance
LEFT OUT L:2011:16 28: accessory services and insurance end too
LEFT OUT L:2011:16 30: refund of insurance premiums
LEFT OUT L:2011:16 31: notice of the assignment
LEFT OUT L:2011:16 32: suppositions for the rate in Annex I, costs of accounts and cards
LEFT OUT L:2011:16 dt-unica: contracts of before 25 September 2011
-/

namespace SpanishLaw.Business.ConsumerCredit

open SpanishLaw.Core

/-! ## Scope -/

/-- Credit on a current account. -/
inductive Overdraft where
  /-- No overdraft. -/
  | no
  /-- An agreed facility to be paid back on demand. -/
  | onDemand
  /-- An agreed facility to be paid back within so many months. -/
  | within (months : Nat)
  /-- Tacitly accepted: beyond the balance, or beyond the limit of a credit account. -/
  | tacit
  deriving DecidableEq, Repr

structure Credit where
  /-- Natural person outside his business or profession. -/
  naturalPersonConsumer : Bool
  professionalLender : Bool
  total : NatCents
  mortgage : Bool
  /-- To acquire or keep land or a building. -/
  forRealProperty : Bool
  /-- Lease without a duty to buy. -/
  leaseWithoutPurchaseDuty : Bool
  overdraft : Overdraft
  /-- Interest and all costs without tax, in cents. -/
  cost : NatCents
  /-- To be paid back within three months. -/
  withinThreeMonths : Bool
  /-- It pays for goods or services of a supplier with whom it forms a unit, and the supplier pays the lender for it (presumed unless agreed otherwise). -/
  paidBySupplier : Bool
  /-- One of the other exclusions: by an employer below market rate, for securities, settlement in court, free deferral of a debt, pawn. -/
  otherExclusion : Bool
  deriving DecidableEq, Repr

/-- Free of cost, or three months with at most one per cent. -/
def Credit.costFree (c : Credit) : Bool := !c.paidBySupplier && (decide (c.cost = 0) || (c.withinThreeMonths && decide (100 * c.cost ≤ c.total)))

/-- [L:2011:16 art. 2] «se entenderá por consumidor la persona física que, en las relaciones contractuales reguladas por esta Ley, actúa con fines que están al margen de su actividad comercial o profesional» [L:2011:16 art. 3] «Quedan excluidos de la presente Ley» «Los contratos de crédito garantizados con hipoteca inmobiliaria.» «Los contratos de crédito cuyo importe total sea inferior a 200 euros.»
    «que tengan que reembolsarse en el plazo máximo de un mes, sin perjuicio de lo dispuesto en el apartado 7 del artículo 12 y en el artículo 19» «Los contratos de crédito concedidos libres de intereses y sin ningún otro tipo de gastos» «los gastos mínimos no podrán exceder en su conjunto, excluidos los impuestos, del 1 por ciento del importe total del crédito» «se presumirá, salvo pacto en contrario, que el
    prestamista y el proveedor de bienes o de servicios han pactado una retribución» «En tal caso, el contrato de crédito al consumo no se considerará gratuito.» -/
def Credit.governed (c : Credit) : Bool :=
  c.naturalPersonConsumer && c.professionalLender && decide (euros 200 ≤ c.total) && !c.mortgage && !c.forRealProperty && !c.leaseWithoutPurchaseDuty &&
    (match c.overdraft with | .within m => decide (1 < m) | _ => true) && !c.costFree && !c.otherExclusion

/-- The rules that may hold for a credit under the act. -/
inductive Rule where
  | informationBefore | solvency | writtenForm | withdrawal | linkedContract | earlyRepayment | assignment | annualRate | openEnded
  deriving DecidableEq, Repr

/-- Whether a rule is in the list for overdraft facilities on demand or up to three months. -/
def Rule.holdsForShortOverdraft : Rule → Bool
  | .withdrawal | .earlyRepayment | .openEnded => false
  | _ => true

/-- Which rules hold. [L:2011:16 art. 4] «En los contratos de crédito cuyo importe total sea superior a 75.000 euros sólo serán aplicables los artículos 1 a 11, 14, 15 y 32 a 36.» For overdraft facilities on demand or up to three months: «solo serán aplicables los artículos 1 a 7, el apartado 1 y las letras a) y b) del apartado 2 del artículo 9, los artículos 12 a 15, los apartados 1 y 4 del artículo 16 y los artículos 17, 19, 29 y 31
    a 36». For tacit overdrafts «sólo serán aplicables los artículos 1 a 7, 20 y 34 a 36»: none of the rules listed here, only the ceiling `overdraftRateOk` and the information that goes with it. The sanctions of art. 21 (`Defect.consequence`) are not in the lists for overdrafts and for credits above 75,000 euros. -/
def Credit.has (c : Credit) (r : Rule) : Bool :=
  c.governed && (decide (c.total ≤ euros 75000) || (match r with | .informationBefore | .solvency | .annualRate => true | _ => false)) &&
    (match c.overdraft with
      | .no => true
      | .tacit => false
      | .onDemand => r.holdsForShortOverdraft
      | .within m => !decide (m ≤ 3) || r.holdsForShortOverdraft)

/-- Above 75,000 euros none of the rights that let the consumer out of the credit remains. -/
theorem large_credit_has_no_exit (c : Credit) (h : euros 75000 < c.total) : c.has .withdrawal = false ∧ c.has .earlyRepayment = false ∧ c.has .linkedContract = false := by
  have g : decide (c.total ≤ euros 75000) = false := decide_eq_false (Nat.not_le.mpr h)
  simp [Credit.has, g]

/-- A card credit of 1,000 euros is governed; one of 199 euros is not; a free instalment plan is governed if the shop pays the lender for it. -/
theorem scope_examples :
    let base : Credit := ⟨true, true, euros 1000, false, false, false, .no, euros 90, false, false, false⟩
    base.governed = true ∧ ({ base with overdraft := .onDemand } : Credit).has .writtenForm = true ∧ ({ base with overdraft := .onDemand } : Credit).has .withdrawal = false ∧ ({ base with overdraft := .within 1 } : Credit).governed = false ∧ ({ base with overdraft := .tacit } : Credit).has .writtenForm = false ∧ ({ base with total := euros 199 } : Credit).governed = false ∧ ({ base with cost := 0 } : Credit).governed = false ∧ ({ base with cost := 0, paidBySupplier := true } : Credit).governed = true := by decide

/-- [L:2011:16 art. 5] «La renuncia a los derechos reconocidos por esta Ley a los consumidores y los actos contrarios a la misma son nulos.» -/
def waiverValid : Bool := false

/-! ## Before the contract, and form -/

/-- Last day on which the lender is bound by an offer that the consumer asked for. [L:2011:16 art. 8] «como oferta vinculante que deberá mantener durante un plazo mínimo de catorce días naturales desde su entrega, salvo que medien circunstancias extraordinarias o no imputables a él» -/
def offerBindsUntil (handedOver : Date) : Date := civilExpiry handedOver (.days 14)

/-- When advertising must show the full basic information. [L:2011:16 art. 9] «siempre que indiquen el tipo de interés o cualesquiera cifras relacionadas con el coste del crédito para el consumidor» «La tasa anual equivalente, salvo en el caso de los contratos en los que el crédito se conceda en forma de posibilidad de descubierto y que deban reembolsarse previa petición o en el plazo de tres meses» -/
def advertisingNeedsExample (showsRateOrCost : Bool) : Bool := showsRateOrCost

/-- [L:2011:16 art. 14] «El prestamista, antes de que se celebre el contrato de crédito, deberá evaluar la solvencia del consumidor» and again «antes de aumentar significativamente el importe total del crédito». The act does not say here what follows for the contract if he does not. -/
def solvencyCheckOwed (beforeContract significantIncrease : Bool) : Bool := beforeContract || significantIncrease

/-- Defects of the contract document. -/
inductive Defect where
  /-- Information before the contract missing. -/
  | informationBefore
  | notWritten
  /-- The annual rate is not stated. -/
  | noAnnualRate
  /-- Amount, number and times of the payments are not stated; `timesWrong`: the times are missing or wrong. -/
  | noPayments (timesWrong : Bool)
  deriving DecidableEq, Repr

inductive Consequence where
  /-- The contract can be annulled. -/
  | annullable
  /-- He pays only legal interest, at the agreed times. -/
  | legalInterestOnly
  /-- He pays only the cash price or the nominal amount. -/
  | principalOnly
  /-- The same, and not before the contract ends. -/
  | principalAtTheEnd
  deriving DecidableEq, Repr

/-- For the credits for which art. 21 holds, see `Credit.has`. [L:2011:16 art. 7] «dará lugar a la anulabilidad del contrato» [L:2011:16 art. 21] «El incumplimiento de la forma escrita a que se refiere el párrafo primero del apartado 1 del artículo 16 dará lugar a la anulabilidad del contrato.» «la obligación del consumidor se reducirá a abonar el interés legal en los plazos convenidos» «la obligación del consumidor se reducirá a pagar el precio al contado o el nominal del crédito en los
    plazos convenidos. En el caso de omisión o inexactitud de los plazos, dicho pago no podrá ser exigido al consumidor antes de la finalización del contrato.» If the data are there but wrong, the court adapts these consequences: «se modularán, en función del perjuicio que debido a tal inexactitud sufra el consumidor» [L:2011:16 art. 16] «se harán constar por escrito en papel o en otro soporte duradero» -/
def Defect.consequence : Defect → Consequence
  | .informationBefore | .notWritten => .annullable
  | .noAnnualRate => .legalInterestOnly
  | .noPayments false => .principalOnly
  | .noPayments true => .principalAtTheEnd

/-- By the scale of art. 21 leaving out the plan of payments costs the lender more than leaving out the annual rate or not writing the contract down: all interest is lost, not only the part above the legal rate. -/
theorem missing_plan_costs_all_interest : (Defect.noPayments false).consequence = .principalOnly ∧ Defect.noAnnualRate.consequence = .legalInterestOnly := by decide

/-- Changes against the consumer. [L:2011:16 art. 22] «El coste total del crédito no podrá ser modificado en perjuicio del consumidor, a no ser que esté previsto en acuerdo mutuo de las partes formalizado por escrito.» «La variación del coste del crédito se deberá ajustar, al alza o a la baja, a la de un índice de referencia objetivo, sin perjuicio de lo establecido en el artículo 85.3» The change must be told before it takes effect:
    [L:2011:16 art. 18] «antes de que el cambio entre en vigor» -/
def costIncreaseValid (writtenAgreement followsObjectiveIndex toldBefore : Bool) : Bool := writtenAgreement && followsObjectiveIndex && toldBefore

/-! ## Withdrawal -/

/-- Last day to send the notice. `termsReceived`: day on which he had the terms and the information of art. 16, `none` if never.
    [L:2011:16 art. 28] «en un plazo de catorce días naturales sin necesidad de indicar los motivos y sin penalización alguna» «se iniciará en la fecha de suscripción del contrato de crédito o bien, si fuera posterior, en la fecha en que el consumidor reciba las condiciones contractuales y la información recogida en el artículo 16» «Se considerará que se ha respetado el plazo si la notificación se ha enviado antes de la expiración del plazo» -/
def withdrawalEnds (signed : Date) (termsReceived : Option Date) : Option Date :=
  termsReceived.map fun t => civilExpiry (if t ≤ signed then signed else t) (.days 14)

/-- What he pays back, and by when; the notice is sent on paper or another durable medium. [L:2011:16 art. 28] «Pagar al prestamista el capital y el interés acumulado sobre dicho capital entre la fecha de disposición del crédito y la fecha de reembolso del capital, sin ningún retraso indebido y a más tardar a los treinta días naturales de haber enviado la notificación de desistimiento al prestamista.» «El prestamista no tendrá derecho a reclamar al consumidor ninguna otra compensación en caso de
    desistimiento, excepto la compensación de los gastos no reembolsables abonados por el prestamista a la Administración Pública.» Interest by days over a year of 365 (reading adopted, for a contract that counts so; for another count of days see `withdrawalPaymentAgreed`). -/
def withdrawalPayment (capital : NatCents) (rate : BasisPoints) (days : Nat) (publicCharges _openingFee : NatCents) : NatCents := capital + capital * rate * days / (10000 * 365) + publicCharges
/-- The same with the count of days that the contract agrees (`daysAgreed` over `yearDays`: 360 with 30-day months, 365, the real days of the year). The article names the agreed rate and no basis of days: [L:2011:16 art. 28] «Los intereses adeudados se calcularán sobre la base del tipo deudor acordado.» If the contract is silent on the days, `none`: nothing in this article fills the gap. -/
def withdrawalPaymentAgreed (capital : NatCents) (rate : BasisPoints) (count : Option (Nat × Nat)) (publicCharges : NatCents) : Option NatCents :=
  count.map fun (daysAgreed, yearDays) => capital + capital * rate * daysAgreed / (10000 * yearDays) + publicCharges

/-- `withdrawalPayment` is the case of a contract that counts real days over 365. -/
theorem withdrawal_over_365 (c : NatCents) (r : BasisPoints) (d : Nat) (p f : NatCents) :
    withdrawalPaymentAgreed c r (some (d, 365)) p = some (withdrawalPayment c r d p f) := rfl

/-- 3 600 euros at ten per cent for thirty days: 30 euros of interest over a year of 360 days, 29.58 over 365. -/
theorem day_count_matters :
    withdrawalPaymentAgreed (euros 3600) 1000 (some (30, 360)) 0 = some (euros 3630) ∧ withdrawalPaymentAgreed (euros 3600) 1000 (some (30, 365)) 0 = some 362958 ∧
    withdrawalPaymentAgreed (euros 3600) 1000 none 0 = none := by decide

def withdrawalPaymentDue (sent : Date) : Date := civilExpiry sent (.days 30)

theorem withdrawal_example :
    withdrawalEnds ⟨2026, 12, 1⟩ (some ⟨2026, 12, 1⟩) = some ⟨2026, 12, 15⟩ ∧ withdrawalEnds ⟨2026, 12, 1⟩ none = none ∧ withdrawalPayment (euros 3650) 1000 10 0 (euros 90) = euros 3660 := by decide

/-- Provisions of other acts that art. 28.4 sets aside. -/
inductive SetAside where
  | withdrawalFinancialServices
  /-- Art. 110 of the consumer code. -/
  | article110
  deriving DecidableEq, Repr

/-- What art. 110 is about today: [RDLEG:2007:1 art. 110] «En caso de no ejecución del contrato por parte del empresario por no encontrarse disponible el bien o servicio contratado» -/
def SetAside.concernsWithdrawal : SetAside → Bool
  | .withdrawalFinancialServices => true
  | .article110 => false

/-- FINDING: a dead reference. The act says that when there is a right to withdraw from the credit certain other rules on withdrawal do not apply: [L:2011:16 art. 28] «ni el artículo 110 del texto refundido de la Ley General para la Defensa de los Consumidores y Usuarios». That article speaks of goods that cannot be delivered; withdrawal is now in arts. 102 to 108. -/
theorem dead_reference : SetAside.article110.concernsWithdrawal = false := rfl

/-! ## Early repayment -/

structure Repayment where
  amount : NatCents
  /-- More than a year is left until the agreed end. -/
  moreThanAYearLeft : Bool
  /-- The rate is fixed in this period. -/
  fixedRate : Bool
  overdraftFacility : Bool
  /-- Paid by an insurance that secures the credit. -/
  byInsurance : Bool
  /-- Interest that he would have paid from now to the agreed end. -/
  interestToCome : NatCents
  /-- Loss that the lender can justify; `provedLoss`: a higher loss proved as the act defines it, by the market rate. -/
  justifiedCost : NatCents
  provedLoss : Option NatCents
  deriving DecidableEq, Repr

/-- The most that the lender can ask.
    [L:2011:16 art. 30] «El consumidor podrá liquidar anticipadamente, de forma total o parcial y en cualquier momento, las obligaciones derivadas del contrato de crédito. En tal caso, tendrá derecho a una reducción del coste total del crédito que comprenda los intereses y costes, incluso si éstos hubieran sido ya pagados, correspondientes a la duración del contrato que quede por transcurrir.» «siempre que el reembolso anticipado se produzca dentro de un período en
    el cual el tipo deudor sea fijo» «Dicha compensación no podrá ser superior al 1 por 100 del importe del crédito reembolsado anticipadamente si el período restante entre el reembolso anticipado y la terminación acordada del contrato de crédito es superior a un año.» «la compensación no podrá ser superior al 0,5 por 100» «En caso de posibilidad de descubierto.» «podrá reclamar excepcionalmente una compensación más elevada que la establecida en el apartado 2 de este
    artículo» «Ninguna compensación excederá del importe del interés que el consumidor habría pagado durante el período de tiempo comprendido entre el reembolso anticipado y la fecha pactada de finalización del contrato de crédito.» -/
def Repayment.fee (r : Repayment) : NatCents :=
  if !r.fixedRate || r.overdraftFacility || r.byInsurance then 0
  else min r.interestToCome (max (min r.justifiedCost (applyBpsFloor r.amount (if r.moreThanAYearLeft then 100 else 50))) (r.provedLoss.getD 0))

theorem fee_never_above_interest (r : Repayment) : r.fee ≤ r.interestToCome := by
  unfold Repayment.fee; split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- 5,000 euros repaid two years early cost at most 50 euros, half a year early at most 25, and nothing at a variable rate. -/
theorem fee_examples :
    Repayment.fee ⟨euros 5000, true, true, false, false, euros 600, euros 80, none⟩ = euros 50 ∧ Repayment.fee ⟨euros 5000, false, true, false, false, euros 100, euros 80, none⟩ = euros 25 ∧ Repayment.fee ⟨euros 5000, true, false, false, false, euros 600, euros 80, none⟩ = 0 := by decide

/-! ## Credit linked to a purchase -/

/-- [L:2011:16 art. 29] «aquel en el que el crédito contratado sirve exclusivamente para financiar un contrato relativo al suministro de bienes específicos o a la prestación de servicios específicos y ambos contratos constituyen una unidad comercial desde un punto de vista objetivo» -/
def linked (exclusivelyForThisPurchase commercialUnit : Bool) : Bool := exclusivelyForThisPurchase && commercialUnit

/-- Whether he can hold the defect of the goods against the lender too. [L:2011:16 art. 29] «siempre que concurran todos los requisitos siguientes» «Que los bienes o servicios objeto del contrato no hayan sido entregados en todo o en parte, o no sean conforme a lo pactado en el contrato.» «Que el consumidor haya reclamado judicial o extrajudicialmente, por cualquier medio acreditado en derecho, contra el proveedor y no haya obtenido la satisfacción a la que tiene
    derecho.» Against bills of exchange that he signed he has the same defences: [L:2011:16 art. 24] «podrán oponer al tenedor al que afecten las mencionadas circunstancias las excepciones que se basen en sus relaciones con el proveedor» -/
def againstLender (isLinked notDeliveredOrDefective claimedFromSupplier satisfied : Bool) : Bool := isLinked && notDeliveredOrDefective && claimedFromSupplier && !satisfied

/-- He must turn to the supplier first, though not in court. -/
theorem supplier_first (l n s : Bool) : againstLender l n false s = false := by simp [againstLender]

/-- What becomes of the other contract. After a withdrawal from the purchase the credit falls if the two are linked in the sense of art. 29; when the purchase is without effect for another reason, it is enough that the credit was meant to finance it. [L:2011:16 art. 29] «dejará de estar obligado por este último contrato sin penalización alguna para el consumidor» [L:2011:16 art. 26] «quedará condicionada a la efectiva obtención de ese crédito» «Sin perjuicio de lo dispuesto en el artículo 29, la ineficacia del contrato de consumo determinará también la ineficacia del contrato de crédito destinado a su financiación» -/
def purchaseStands (paymentByCreditAgreed creditObtained : Bool) : Bool := !paymentByCreditAgreed || creditObtained
def creditStands (purchaseWithdrawn purchaseWithoutEffect isLinked meantToFinance : Bool) : Bool := !((purchaseWithdrawn && isLinked) || (purchaseWithoutEffect && meantToFinance))

/-- Clauses in the purchase about the credit. -/
inductive PurchaseClause where
  /-- He must pay in cash or otherwise if the credit is not obtained. -/
  | payOtherwiseWithoutCredit
  /-- Only a certain lender may give the credit. -/
  | onlyThisLender
  deriving DecidableEq, Repr

/-- Neither binds. [L:2011:16 art. 26] «Será nulo el pacto en el contrato de consumo por el que se obligue al consumidor a un pago al contado o a otras fórmulas de pago, para el caso de que no se obtenga el crédito previsto.» «Se tendrán por no puestas las cláusulas en las que el proveedor exija que el crédito para su financiación únicamente
    pueda ser otorgado por un determinado prestamista.» -/
def PurchaseClause.binds : PurchaseClause → Bool
  | .payOtherwiseWithoutCredit | .onlyThisLender => false

/-- Settlement when goods bought on credit come back; for the side not to blame for the nullity, damage to the thing apart.
    [L:2011:16 art. 23] «El 10 por 100 del importe de los plazos pagados en concepto de indemnización por la tenencia de las cosas por el comprador.» «Una cantidad igual al desembolso inicial por la depreciación comercial del objeto. Cuando esta cantidad sea superior a la quinta parte del precio de venta, la deducción se reducirá a esta última.» -/
def backToBuyer (price downPayment instalmentsPaid : NatCents) (sellerToBlame : Bool) : NatCents :=
  if sellerToBlame then downPayment + instalmentsPaid else downPayment + instalmentsPaid - (instalmentsPaid / 10 + min downPayment (price / 5))

/-- A car for 10,000 euros, 3,000 down and 2,000 in instalments: 200 and 2,000 are kept, 2,800 come back. -/
theorem settlement_example : backToBuyer (euros 10000) (euros 3000) (euros 2000) false = euros 2800 := by decide

/-- Nine tenths of the instalments always come back. -/
theorem instalments_mostly_come_back (p d i : Nat) (b : Bool) : i - i / 10 ≤ backToBuyer p d i b := by
  have key : i - i / 10 ≤ d + i - (i / 10 + min d (p / 5)) := by
    have h : min d (p / 5) ≤ d := Nat.min_le_left _ _
    omega
  unfold backToBuyer; split
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
  · exact key

/-- After an assignment he keeps his defences, set-off included. [L:2011:16 art. 31] «el consumidor tendrá derecho a oponer contra el tercero las mismas excepciones y defensas que le hubieren correspondido contra el acreedor originario, incluida la compensación» -/
def defencesAgainstAssignee : Bool := true

/-! ## Charges, overdrafts, end of open-ended credit -/

/-- Yearly rate on money wrongly charged. [L:2011:16 art. 25] «Todo cobro indebido derivado de un contrato de crédito devengará inmediatamente el interés legal. Si el interés contractual fuese superior al legal, devengará inmediatamente el primero.» With fault or intent of the lender the damages are at least (more if more is proved): «al interés legal incrementado en cinco puntos o al del contrato, si es superior al interés legal, incrementado a su vez en cinco puntos» -/
def undueChargeRate (legal contractual : BasisPoints) (lenderAtFault : Bool) : BasisPoints := max legal contractual + if lenderAtFault then 500 else 0

theorem undue_charge_example : undueChargeRate 325 1990 true = 2490 ∧ undueChargeRate 325 0 false = 325 := by decide

/-- Whether the annual rate of a tacit overdraft or a tacit excess is lawful. [L:2011:16 art. 20] «En ningún caso podrá aplicarse a los créditos que se concedan en forma de descubiertos a los que se refiere este artículo un tipo de interés que dé lugar a una tasa anual equivalente superior a 2,5 veces el interés legal del dinero.» -/
def overdraftRateOk (legal annualRate : BasisPoints) : Bool := decide (2 * annualRate ≤ 5 * legal)

/-- At a legal rate of 3.25 % the ceiling is 8.125 %. -/
theorem overdraft_example : overdraftRateOk 325 812 = true ∧ overdraftRateOk 325 813 = false := by decide

/-- Statements of an overdraft facility. [L:2011:16 art. 19] «con una periodicidad al menos trimestral» -/
def statementEveryMonths : Nat := 3

/-- Notice to end an open-ended credit, `none` if the side cannot. [L:2011:16 art. 27] «El consumidor podrá poner fin gratuitamente y en cualquier momento» «a menos que las partes hayan convenido un plazo de notificación. El plazo de preaviso no podrá exceder de un mes.» «Si así ha sido pactado en el contrato de crédito, el prestamista podrá poner fin por el procedimiento habitual a un contrato de crédito de duración indefinida dando al consumidor un preaviso de
    dos meses como mínimo» His notice must be on paper or another durable medium. -/
def endsAfter (byConsumer : Bool) (agreedNoticeMonths : Option Nat) (notice : Date) : Option Date :=
  if byConsumer then some (match agreedNoticeMonths with | some m => civilExpiry notice (.months (min m 1)) | none => notice)
  else agreedNoticeMonths.map fun m => civilExpiry notice (.months (max m 2))

theorem notice_examples : endsAfter true none ⟨2026, 12, 29⟩ = some ⟨2026, 12, 29⟩ ∧ endsAfter true (some 3) ⟨2026, 12, 1⟩ = some ⟨2027, 1, 1⟩ ∧ endsAfter false none ⟨2026, 12, 1⟩ = none ∧ endsAfter false (some 1) ⟨2026, 12, 1⟩ = some ⟨2027, 2, 1⟩ := by decide

/-! ## The annual percentage rate -/

/-- A payment after so many whole years. -/
structure Flow where
  year : Nat
  amount : NatCents
  deriving DecidableEq, Repr

/-- Value of the flows at the end of year `last`, at a yearly rate in tenths of a per cent, times 1000 to the power `last`. -/
def valueAt (rate last : Nat) (flows : List Flow) : Nat := flows.foldl (fun s f => s + f.amount * (1000 + rate) ^ (last - f.year) * 1000 ^ f.year) 0

/-- Whether the annual rate (*tasa anual equivalente*) is not above `rate`: at that rate the payments are worth no more than what was lent. For flows at whole years, and rates in tenths of a per cent.
    [L:2011:16 art. 32] «iguala sobre una base anual el valor actual de todos los compromisos existentes o futuros asumidos por el prestamista y por el consumidor» Costs of default and those of a cash purchase are not counted: «exceptuando los gastos que éste tendría que pagar por el incumplimiento de alguna de sus obligaciones» -/
def annualRateAtMost (rate last : Nat) (drawn paid : List Flow) : Bool := decide (valueAt rate last paid ≤ valueAt rate last drawn)

/-- 1,000 euros less a fee of 50 kept at the start, 1,100 back after a year: the nominal interest is 10 %, the annual rate between 15.7 and 15.8 %. A fee counts. -/
theorem fee_raises_the_rate :
    annualRateAtMost 100 1 [⟨0, euros 1000⟩] [⟨1, euros 1100⟩] = true ∧ annualRateAtMost 99 1 [⟨0, euros 1000⟩] [⟨1, euros 1100⟩] = false ∧
    annualRateAtMost 158 1 [⟨0, euros 1000⟩] [⟨0, euros 50⟩, ⟨1, euros 1100⟩] = true ∧ annualRateAtMost 157 1 [⟨0, euros 1000⟩] [⟨0, euros 50⟩, ⟨1, euros 1100⟩] = false := by decide

/-- The yearly rate in basis points, rounded down, that a rate for each month (in basis points) amounts to when interest is added every month. -/
def yearlyFromMonthly (monthly : BasisPoints) : BasisPoints := ((10000 + monthly) ^ 12 / 10000 ^ 11) - 10000

/-- A card at 1.8 % a month is not at 21.6 but at 23.87 % a year. -/
theorem revolving_card : yearlyFromMonthly 180 = 2387 := by decide

/-! ## Usury and the new limits on cost -/

/-- Whether the interest escapes the act on usury because it keeps the new limits; `false` says only that this shelter is missing, not that the interest is usurious. The provision is in force, the limits themselves (arts. 70 to 72) only from 25 February 2027, and for credits not of high cost it
    takes effect only when a regulation on art. 71 is in force. It is for credits that the first book of that decree-law governs.
    [RDL:2026:44 art. da-12] «que cumpla con las limitaciones de coste de su capítulo III del título II y las normas que lo desarrollen, no constituirá, en todo caso, un interés notablemente superior al normal del dinero» -/
def safeFromUsury (limitsInForceAndKept : Bool) : Bool := limitsInForceAndKept

end SpanishLaw.Business.ConsumerCredit
