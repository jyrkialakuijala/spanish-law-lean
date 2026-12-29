import SpanishLaw.Labour.WageAttachment
import SpanishLaw.Core.Days
import SpanishLaw.Core.OpenTexture

/-!
# Attachment of goods

What may be seized for a debt in money, how much, in which order, what is exempt, accounts and shared accounts, goods of other persons, and rank among creditors. The scale for wages and
pensions is in `Labour.WageAttachment`; it is used here for the account into which the wage is paid.

COVERS L:2000:1 584-606, 610-615, 629
LEFT OUT L:2000:1 611: attachment of what is left over in another enforcement
LEFT OUT L:2000:1 585: payment into court after the attachment
LEFT OUT L:2000:1 586, 587: what becomes of the sum; moment of the attachment
LEFT OUT L:2000:1 589, 590: periodical fines and inquiries into the estate; warning on insolvency
LEFT OUT L:2000:1 593: notice to a third person before the attachment, dwelling bought by private document
LEFT OUT L:2000:1 594: good-faith buyer of a thing that was not the debtor's
LEFT OUT L:2000:1 598, 599-603: course of the third-party claim, its costs
LEFT OUT L:2000:1 604, 612: lifting and change of the attachment
LEFT OUT L:2000:1 613: later holders of the thing
LEFT OUT L:2000:1 607: read only for the pay of the month in an account; the scale is in `Labour.WageAttachment`
LEFT OUT L:2000:1 629: how the entry in the registry is made
-/

namespace SpanishLaw.Public.Attachment

open SpanishLaw.Core

/-- `omega` on sums of money. -/
local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents] at *); omega))

/-! ## How much, and in which order -/

/-- Whether a thing may be seized in view of its value.
    [L:2000:1 art. 584] «No se embargarán bienes cuyo previsible valor exceda de la cantidad por la que se haya despachado ejecución, salvo que en el patrimonio del ejecutado sólo existieren bienes de valor superior a esos
    conceptos y la afección de dichos bienes resultare necesaria a los fines de la ejecución.» -/
def valueAllows (value sum : NatCents) (nothingSmaller necessary : Bool) : Bool := decide (value ≤ sum) || (nothingSmaller && necessary)

/-- A house can be taken for a small debt, but only if there is nothing smaller. -/
theorem house_for_a_small_debt :
    valueAllows (euros 200000) (euros 4000) false true = false ∧ valueAllows (euros 200000) (euros 4000) true true = true := by decide

/-- [L:2000:1 art. 585] «a no ser que el ejecutado consignare la cantidad por la que ésta se hubiere despachado, en cuyo caso se suspenderá el embargo» -/
def avoided (sum paidIntoCourt : NatCents) : Bool := decide (sum ≤ paidIntoCourt)

/-- Kinds of goods in the legal order. -/
inductive Kind where
  | cashAndCurrentAccounts
  | shortTermClaimsAndListedSecurities
  | jewelsAndArt
  | incomeInMoney
  | interestAndFruits
  | movablesAndUnlistedShares
  | land
  | wagesPensionsAndSelfEmployedIncome
  | longTermClaims
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 592] «Si acreedor y deudor no hubieren pactado otra cosa, dentro o fuera de la ejecución» «procurando tener en cuenta la mayor facilidad de su enajenación y la menor onerosidad de ésta para el ejecutado»
    «Si por las circunstancias de la ejecución resultase imposible o muy difícil la aplicación de los criterios establecidos en el apartado anterior, los bienes se embargarán por el siguiente orden» -/
def rank : Kind → Nat
  | .cashAndCurrentAccounts => 1
  | .shortTermClaimsAndListedSecurities => 2
  | .jewelsAndArt => 3
  | .incomeInMoney => 4
  | .interestAndFruits => 5
  | .movablesAndUnlistedShares => 6
  | .land => 7
  | .wagesPensionsAndSelfEmployedIncome => 8
  | .longTermClaims => 9

/-- What decides on the order. -/
inductive Order where
  | agreed
  | easeOfSaleAndLeastBurden
  | legalList
  deriving DecidableEq, Repr

def orderUsed (agreement criteriaWork : Bool) : Order :=
  if agreement then .agreed else if criteriaWork then .easeOfSaleAndLeastBurden else .legalList

/-- FINDING: by the legal list the home of the debtor is taken before his wage: land has rank seven, wages rank eight. The list holds only when neither an agreement nor the general criteria give an answer. -/
theorem home_before_wage : rank .land < rank .wagesPensionsAndSelfEmployedIncome ∧ orderUsed false true ≠ .legalList := by decide

/-! ## Exempt goods -/

inductive Good where
  | companionAnimal
  | inalienable
  | accessoryRight
  | withoutValueOfItsOwn
  /-- Furniture, household goods, clothes; `superfluous` is assessed by the court. -/
  | household (superfluous : Finding)
  /-- Food, fuel and the like. -/
  | subsistence (indispensable : Finding)
  /-- Books and tools of the trade; whether their value is out of proportion to the debt. -/
  | toolsOfTrade (outOfProportionToDebt : Finding)
  | registeredWorship
  | declaredExemptByLaw
  | other
  deriving DecidableEq, Repr

/-- Whether the thing can be seized. The tools are free when their value has no proportion to the sum of the debt.
    [L:2000:1 art. 605] «No serán en absoluto embargables» «Los animales de compañía, sin perjuicio de la embargabilidad de las rentas que los mismos puedan generar.» «Los bienes que hayan sido declarados inalienables.» «Los
    derechos accesorios, que no sean alienables con independencia del principal.» «Los bienes que carezcan, por sí solos, de contenido patrimonial.» «Los bienes expresamente declarados inembargables por
    alguna disposición legal.»
    [L:2000:1 art. 606] «El mobiliario y el menaje de la casa, así como las ropas del ejecutado y de su familia, en lo que no pueda considerarse superfluo.» «resulten imprescindibles para que el ejecutado y las
    personas de él dependientes puedan atender con razonable dignidad a su subsistencia» «Los libros e instrumentos necesarios para el ejercicio de la profesión, arte u oficio a que se dedique el ejecutado,
    cuando su valor no guarde proporción con la cuantía de la deuda reclamada.» «Los bienes sacros y los dedicados al culto de las religiones legalmente registradas.» «Los bienes y cantidades declarados
    inembargables por Tratados ratificados por España.» -/
def seizable : Good → Option Bool
  | .household superfluous => superfluous.decide true false
  | .subsistence indispensable => indispensable.decide false true
  | .toolsOfTrade disproportion => disproportion.decide false true
  | .other => some true
  | _ => some false

/-- FINDING, on the reading that a value that keeps no proportion to the debt is a value far above the debt (by the letter a value far below it is out of proportion too, and then cheap tools would be free against a
    great debt): the test for the tools of a trade looks at the debt and not at the need for them. The lorry of a haulier is free against a small debt and can be taken for a large one, though he needs it as much in both cases. -/
theorem tools_free_only_against_small_debts :
    seizable (.toolsOfTrade .established) = some false ∧ seizable (.toolsOfTrade .denied) = some true := ⟨rfl, rfl⟩

/-! ## Accounts -/

/-- Share of the debtor in an account of several holders; `trueShare` when it is shown whose the money really is.
    [L:2000:1 art. 588] «Será nulo el embargo sobre bienes y derechos cuya efectiva existencia no conste.» «se determine por el Letrado de la Administración de Justicia una cantidad como límite máximo» «No obstante lo
    dispuesto en el apartado anterior» «sólo se embargará la parte correspondiente al deudor» «entendiéndose que corresponde a partes iguales a los titulares de la cuenta, salvo que conste una titularidad material
    de los fondos diferente» -/
def debtorShare (balance : NatCents) (holders : Nat) (trueShare : Option NatCents) : NatCents := min balance (trueShare.getD (balance / holders))

/-- Part of the account that can be taken. `pay` is what came in as wage or pension in the month of the attachment, or else in the month before; only the scale lets some of it go. What was saved from earlier pay has no protection.
    The scale is that of the code, without relief for family charges; it does not hold for maintenance (`Labour.WageAttachment.Creditor.boundByScale`), and the higher limit of the Workers'
    Statute for a month with an extra payment is left aside, since the article speaks of the limits of this act.
    [L:2000:1 art. 588] «deberán respetarse las limitaciones establecidas en esta Ley» «se considerará sueldo, salario, pensión, retribución o su equivalente el importe ingresado en dicha cuenta por ese concepto en el mes en el que se practique el embargo o, en su defecto, en el
    mes anterior» -/
def takenFromAccount (share pay smw limit : NatCents) : NatCents :=
  let payLeft := min pay share
  min limit (share - payLeft + Labour.WageAttachment.scale smw 0 payLeft)

theorem never_more_than_limit (s p m l : NatCents) : takenFromAccount s p m l ≤ l := Nat.min_le_left _ _

/-- Minimum wage of 2026, 1 221 euros. A wage of 1 200 in an account of 1 200: nothing; the same wage on savings of 3 000: the savings, whole. -/
theorem savings_are_not_wages :
    takenFromAccount (euros 1200) (euros 1200) (euros 1221) (euros 9000) = 0 ∧
    takenFromAccount (euros 4200) (euros 1200) (euros 1221) (euros 9000) = euros 3000 := by decide

/-- Half of a shared account is presumed the debtor's, but the wage of the other holder can be shown to be his. -/
theorem shared_account : debtorShare (euros 5000) 2 none = euros 2500 ∧ debtorShare (euros 5000) 2 (some 0) = 0 := by decide

/-! ## Goods of others -/

/-- Claim of an owner against the attachment (*tercería de dominio*).
    [L:2000:1 art. 595] «quien, sin ser parte en la ejecución, afirme ser dueño de un bien embargado como perteneciente al ejecutado y que no ha adquirido de éste una vez trabado el embargo» «deberá aportarse un principio
    de prueba por escrito»
    [L:2000:1 art. 596] «desde que se haya embargado el bien o bienes a que se refiera, aunque el embargo sea preventivo» «la que se interponga con posterioridad al momento en que, de acuerdo con lo dispuesto en la legislación
    civil, se produzca la transmisión del bien»
    [L:2000:1 art. 597] «No se permitirá, en ningún caso, segunda o ulterior tercería sobre los mismos bienes, fundada en títulos o derechos que poseyera el que la interponga al tiempo de formular la primera.» -/
structure OwnerClaim where
  partyToEnforcement : Bool
  acquiredFromDebtorAfterAttachment : Bool
  beginningOfWrittenProof : Bool
  soldAlready : Bool
  /-- A first claim was made while he already had this right. -/
  claimedBefore : Bool
  deriving DecidableEq, Repr

def OwnerClaim.admitted (c : OwnerClaim) : Bool :=
  !c.partyToEnforcement && !c.acquiredFromDebtorAfterAttachment && c.beginningOfWrittenProof && !c.soldAlready && !c.claimedBefore

/-- The decision only lifts or keeps the attachment. [L:2000:1 art. 603] «sin que produzca efectos de cosa juzgada en relación con la titularidad del bien» [L:2000:1 art. 598] «sólo suspenderá la ejecución respecto del bien
    a que se refiera» -/
def decidesOwnership : Bool := false

theorem oral_word_is_not_enough (c : OwnerClaim) (h : c.beginningOfWrittenProof = false) : c.admitted = false := by
  simp [OwnerClaim.admitted, h]

/-! ## Several creditors -/

/-- Payment of creditors who seized the same thing, in the order of their attachments.
    [L:2000:1 art. 610] «una vez satisfechos los derechos de los ejecutantes a cuya instancia se hubiesen decretado embargos anteriores»
    [L:2000:1 art. 613] «no podrán aplicarse las sumas realizadas a ningún otro objeto que no haya sido declarado preferente por sentencia dictada en tercería de mejor derecho» -/
def distribute : NatCents → List NatCents → List NatCents
  | _, [] => []
  | price, c :: rest => min price c :: distribute (price - c) rest

theorem paid_at_most_price (p : NatCents) (cs : List NatCents) : (distribute p cs).sum ≤ p := by
  induction cs generalizing p with
  | nil => simp [distribute]
  | cons c rest ih =>
    simp only [distribute, List.sum_cons]
    have h := ih (p - c)
    have a : min p c + (p - c) = p := by cents
    calc min p c + (distribute (p - c) rest).sum ≤ min p c + (p - c) := Nat.add_le_add_left h _
      _ = p := a

/-- Whoever seized first is paid in full before the next gets a cent. -/
theorem first_come : distribute (euros 10000) [euros 7000, euros 7000] = [euros 7000, euros 3000] := by decide

/-- A creditor with a better right breaks the order by a claim of his own (*tercería de mejor derecho*), until the money is handed over.
    A beginning of proof is enough, and unlike in the claim of an owner the act does not ask for it in writing.
    [L:2000:1 art. 614] «a la que habrá de acompañarse un principio de prueba del crédito que se afirma preferente» «Quien afirme que le corresponde un derecho a que su crédito sea satisfecho con preferencia al del acreedor ejecutante podrá interponer demanda de tercería de mejor derecho»
    [L:2000:1 art. 615] «No se admitirá demanda de tercería de mejor derecho después de haberse entregado al ejecutante la suma obtenida mediante la ejecución forzosa o, en
    caso de adjudicación de los bienes embargados al ejecutante, después de que éste adquiera la titularidad de dichos bienes» -/
def betterRightHeard (beginningOfProof moneyHandedOver claimedBeforeOnThisRight : Bool) : Bool :=
  beginningOfProof && !moneyHandedOver && !claimedBeforeOnThisRight

theorem too_late_after_payment (w c : Bool) : betterRightHeard w true c = false := by cases w <;> cases c <;> rfl

/-- Land and other registered goods: the attachment is entered in the registry on request of the creditor. Reading: only the entry works
    against a buyer in good faith. [L:2000:1 art. 629] «librará mandamiento para que se haga anotación preventiva de embargo en el Registro de la
    Propiedad» [L:2000:1 art. 587] «El embargo se entenderá hecho desde que se decrete por el Letrado de la Administración de Justicia» «sin perjuicio de las normas de protección del tercero de buena fe» -/
def worksAgainstBuyer (entered buyerInGoodFaith : Bool) : Bool := entered || !buyerInGoodFaith

/-- Article numbers of the references for periodical fines: paragraph that is named, and paragraph where the matter stands. -/
def finesReferences : List (Nat × Nat) := [(3, 2), (3, 4)]

/-- FINDING: two wrong references within art. 589 and from art. 591. Paragraph 4 of art. 589 speaks of the demand of the paragraph before, but the demand stands in paragraphs 1 and 2 and paragraph 3 is on insolvency; art. 591 takes the
    criteria for the fines from paragraph 3, and they stand in paragraph 4. A paragraph was put in between and the references stayed.
    [L:2000:1 art. 589] «que no respondiere debidamente al requerimiento a que se refiere el apartado anterior»
    [L:2000:1 art. 591] «tendrá en cuenta los criterios previstos en el apartado 3 del artículo 589» -/
theorem references_off_by_one : ∀ r ∈ finesReferences, r.1 ≠ r.2 := by decide

end SpanishLaw.Public.Attachment
