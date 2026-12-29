import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Credit to natural persons on real estate

Ley 5/2019: to which loans it applies, the ten days before the signature, the notary, costs, tied sales, floor clauses, foreign currency, early repayment, early
maturity, default interest, assignment. Change of lender under Ley 2/1994, and fees of the loans made before 2019. Debtors in hardship are in `Civil/MortgageDebtors.lean`.

COVERS L:2019:5 1-25
COVERS L:2019:5 25-bis, da-6, da-7, dt-1
COVERS L:1994:2 1-10
COVERS L:2007:41 7-9
COVERS RD:2019:309 6-12
LEFT OUT L:2019:5 1, 4: object and definitions; they are used in the definitions of the rules
LEFT OUT L:2019:5 2: what a reverse mortgage must look like to be outside the act
LEFT OUT L:2019:5 11: that the value of the security must not be the main ground of the check
LEFT OUT L:2019:5 15: that the visit to the notary does not free the lender from explaining the loan himself
LEFT OUT L:2019:5 20: periodical information, and another day for the exchange rate if the contract sets one
LEFT OUT L:2019:5 21: unilateral change of the rate towards consumers under the consumer act
LEFT OUT L:2019:5 5, 9, 12, 16, 18, 19: conduct, general information, staff, pay and advice; duties without a sum, a term or a sanction on the contract
LEFT OUT L:2019:5 6: contents of advertising
LEFT OUT L:2019:5 7: deposit of the general terms in their registry
LEFT OUT L:2019:5 8: formula and assumptions of the annual percentage rate; the annexes are not in the consolidated text
LEFT OUT L:2019:5 14: reimbursement of tax and costs between the lenders when the borrower changes lender
LEFT OUT L:2019:5 17: licence of the authority for other tied sales, and the information that goes with tied and combined sales
LEFT OUT L:2019:5 24, 25: that early maturity and default interest of other loans follow the agreement and the general rules
LEFT OUT L:1994:2 2: deposit with the notary and the hearing when the lender does not cooperate
LEFT OUT L:1994:2 5-9: registry, enforcement, taxes and fees of notary and registrar
LEFT OUT L:2007:41 9: market value of the loan, an input here
LEFT OUT RD:2019:309 6, 10, 11: form of notices and technical requirements
LEFT OUT RD:2019:309 12: routine of the notary; only that a correction restarts the ten days
LEFT OUT LH 114: interest secured against third persons is in Civil/Mortgage.lean
LEFT OUT RD:2019:309 8: rates set by an auction on the capital markets
LEFT OUT RDL:2026:29 df-11: commencement of the other parts of that decree-law, on savings accounts and insurance
LEFT OUT RDLEG:1993:1 29: read only for who owes the stamp duty on the deed of a mortgage loan
-/

namespace SpanishLaw.Civil.MortgageCredit

open SpanishLaw.Core

/-- `omega` on sums of money. -/
local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents, BasisPoints] at *); omega))

/-! ## Which loans -/

/-- Contracts that the act leaves out although they would fall under it. -/
inductive Exclusion where
  | employerFavour
  | freeOfInterestAndCosts
  | overdraftWithinMonth
  | courtSettlementOrMediation
  | freeDeferralNotOnHome
  | reverseMortgage
  deriving DecidableEq, Repr

structure Loan where
  /-- The lender acts in the financial market as a business, or occasionally but only to invest. -/
  professionalLender : Bool
  /-- Borrower, surety or guarantor is a natural person. -/
  naturalPerson : Bool
  consumer : Bool
  /-- Mortgage or other real security on a residential property, storeroom or garage included. -/
  securedOnHome : Bool
  /-- To acquire or keep ownership of land or buildings, built or to be built. -/
  toAcquireProperty : Bool
  exclusion : Option Exclusion
  signedOn : Date
  /-- Day of the last novation or change of party after the signature. -/
  changedOn : Option Date
  deriving DecidableEq, Repr

/-- First day of the act. [L:2019:5 art. df-16] «La presente Ley entrará en vigor a los tres meses de su publicación en el “Boletín Oficial del
    Estado”.» -/
def inForceFrom : Date := ⟨2019, 6, 16⟩

/-- Whether the act governs by its subject.
    [L:2019:5 art. 2] «Esta Ley será de aplicación a los contratos de préstamo concedidos por personas físicas o jurídicas que realicen dicha
    actividad de manera profesional, cuando el prestatario, el fiador o garante sea una persona física y dicho contrato tenga por objeto: a) La
    concesión de préstamos con garantía hipotecaria u otro derecho real de garantía sobre un inmueble de uso residencial.» «b) La concesión de
    préstamos cuya finalidad sea adquirir o conservar derechos de propiedad sobre terrenos o inmuebles construidos o por construir, siempre que
    el prestatario, el fiador o garante sea un consumidor.» «4. Esta Ley no será de aplicación a los contratos de préstamo: a) concedidos por un
    empleador a sus empleados, a título accesorio y sin intereses o cuya Tasa Anual Equivalente sea inferior a la del mercado, y que no se
    ofrezcan al público en general, b) concedidos sin intereses y sin ningún otro tipo de gastos, excepto los destinados a cubrir los costes
    directamente relacionados con la garantía del préstamo, c) concedidos en forma de facilidad de descubierto y que tengan que reembolsarse en
    el plazo de un mes» «e) relativos al pago aplazado, sin gastos, de una deuda existente, siempre que no se trate de contratos de préstamo
    garantizados por una hipoteca sobre bienes inmuebles de uso residencial» From 25 January 2027 the article also names credits on a mortgage
    for the renovation of homes to consumers. -/
def Loan.inScope (l : Loan) : Bool :=
  l.professionalLender && l.naturalPerson && (l.securedOnHome || (l.toAcquireProperty && l.consumer)) &&
    match l.exclusion with
    | none => true
    | some .freeDeferralNotOnHome => l.securedOnHome
    | some _ => false

/-- Whether it governs by its date. [L:2019:5 art. dt-1] «1. Esta Ley no será de aplicación a los contratos de préstamo suscritos con
    anterioridad a su entrada en vigor. 2. No obstante, las previsiones de esta Ley resultarán de aplicación a aquellos contratos celebrados con
    anterioridad si son objeto de novación o de subrogación con posterioridad a su entrada en vigor.»
    [L:2019:5 art. da-6] «serán de aplicación a los supuestos de subrogación de deudor en la obligación personal cuando la misma se produzca con
    ocasión de la transmisión del bien hipotecado y a los de novación modificativa del contrato de préstamo.» -/
def Loan.inTime (l : Loan) : Bool :=
  decide (inForceFrom ≤ l.signedOn) || match l.changedOn with
    | none => false
    | some d => decide (inForceFrom ≤ d)

def Loan.governed (l : Loan) : Bool := l.inScope && l.inTime

/-- A trader who mortgages his flat for his business is protected; the same trader who buys a shop with a loan is not. The home decides in one
    case, the purpose of the person in the other. -/
theorem trader_example (d : Date) :
    (Loan.mk true true false true false none d none).inScope = true ∧ (Loan.mk true true false false true none d none).inScope = false := ⟨rfl, rfl⟩

/-- A clause by which the borrower gives up his rights, or that departs from the act without being allowed to.
    [L:2019:5 art. 3] «Las disposiciones de esta Ley y las contenidas en sus normas de desarrollo tendrán carácter imperativo, no siendo
    disponibles para las partes contratantes salvo que la norma expresamente establezca lo contrario. Serán nulos de pleno derecho los actos
    realizados en fraude de lo dispuesto en esta Ley, de conformidad con lo previsto en el artículo 6 del Código Civil, y en particular la
    renuncia previa de los derechos que esta Ley reconoce al deudor, fiador, garante o hipotecante no deudor.» -/
def departureStands (ruleAllowsIt : Bool) : Bool := ruleAllowsIt

/-! ## Before the signature -/

inductive Document where
  | fein            -- Ficha Europea de Información Normalizada
  | fiae            -- Ficha de Advertencias Estandarizadas
  | rateScenarios
  | draftContract
  | costSplit
  | insuranceTerms
  | notaryNotice
  deriving DecidableEq, Repr

/-- What has to be handed over.
    [L:2019:5 art. 14] «El prestamista, intermediario de crédito o su representante designado, en su caso, deberá entregar al prestatario o
    potencial prestatario, con una antelación mínima de diez días naturales respecto al momento de la firma del contrato, la siguiente
    documentación» «c) En caso de tratarse de un préstamo a tipo de interés variable, de un documento separado con una referencia especial a las
    cuotas periódicas a satisfacer por el prestatario en diferentes escenarios de evolución de los tipos de interés. d) Una copia del proyecto de
    contrato» «f) Cuando el prestamista, intermediario de crédito o su representante, en su caso, requiera al prestatario la suscripción de una
    póliza de seguro» «g) Cuando esté previsto que el préstamo se formalice en escritura pública, la advertencia al prestatario de la obligación
    de recibir asesoramiento personalizado y gratuito del notario que elija el prestatario» -/
def Document.required (variableRate insuranceDemanded publicDeed : Bool) : Document → Bool
  | .fein | .fiae | .draftContract | .costSplit => true
  | .rateScenarios => variableRate
  | .insuranceTerms => insuranceDemanded
  | .notaryNotice => publicDeed

/-- First day on which the contract can be signed. `lastCorrected`: day on which the notary saw the last mistake or gap in the documents
    corrected.
    [L:2019:5 art. 14] «con una antelación mínima de diez días naturales respecto al momento de la firma del contrato» The offer in the form
    binds the lender as long: «como mínimo, deberá de ser de diez días.»
    [L:2019:5 art. 10] «con suficiente antelación, que nunca será inferior a diez días naturales, respecto del momento en que el prestatario
    quede vinculado por cualquier contrato u oferta de préstamo.»
    [RD:2019:309 art. 12] «no iniciándose el plazo de diez naturales a que se refiere el artículo 14 de la Ley 5/2019, de 15 de marzo, hasta que
    la incidencia quede subsanada.» -/
def firstSigningDay (allDelivered : Date) (lastCorrected : Option Date) : Date :=
  (Date.max allDelivered (lastCorrected.getD allDelivered)).addDays 10

/-- A correction can only put the signature off. -/
theorem correction_never_hastens (d c : Date) (hd : Modern d) : firstSigningDay d none ≤ firstSigningDay d (some c) := by
  simp only [firstSigningDay, Option.getD]
  have e : Date.max d d = d := by simp [Date.max]
  rw [e]
  unfold Date.max
  split
  · next h =>
      show (d.addDays 10).toEpochDays ≤ (c.addDays 10).toEpochDays
      have h' : d.toEpochDays ≤ c.toEpochDays := h
      unfold Modern at hd
      rw [toEpochDays_addDays _ _ (by omega), toEpochDays_addDays _ _ (by omega)]
      omega
  · exact Date.le_refl _

/-- What happened before the deed. -/
structure Preparation where
  allDelivered : Date
  lastCorrected : Option Date
  /-- Day on which borrower, sureties and guarantors were before the notary of the borrower and the notarial act was drawn up. -/
  visit : Option Date
  /-- The act records the terms and the advice clause by clause; the borrower answered the test. -/
  actComplete : Bool
  deriving DecidableEq, Repr

/-- Whether the notary may authorise the deed on day `d`.
    [L:2019:5 art. 15] «El prestatario, o quien le represente a estos efectos, deberá comparecer ante el notario, para que este pueda extender el
    acta, como tarde el día anterior al de la autorización de la escritura pública del contrato de préstamo.» «Si no quedara acreditado
    documentalmente el cumplimiento en tiempo y forma de las obligaciones previstas en el artículo 14.1. o si no se compareciese para recibir el
    asesoramiento en el plazo señalado en el apartado 3, el notario expresará en el acta esta circunstancia. En este caso, no podrá autorizarse
    la escritura pública de préstamo.» «La obligación de comparecencia y las normas de protección al prestatario previstas en la presente Ley se
    extenderán a toda persona física que sea fiadora o garante del préstamo.»
    [L:2019:5 art. 22] «el Notario no autorizará la escritura pública si no se hubiere otorgado el acta prevista en el artículo 15.3.» -/
def Preparation.mayAuthorise (p : Preparation) (d : Date) : Bool :=
  p.actComplete && decide (firstSigningDay p.allDelivered p.lastCorrected ≤ d) && match p.visit with
    | none => false
    | some v => decide (p.allDelivered ≤ v) && decide (v < d)

/-- Documents on 1 June 2026: deed from 11 June, if the borrower was at the notary by the day before. -/
theorem signing_example :
    (Preparation.mk ⟨2026, 6, 1⟩ none (some ⟨2026, 6, 10⟩) true).mayAuthorise ⟨2026, 6, 11⟩ = true ∧
    (Preparation.mk ⟨2026, 6, 1⟩ none (some ⟨2026, 6, 9⟩) true).mayAuthorise ⟨2026, 6, 10⟩ = false ∧
    (Preparation.mk ⟨2026, 6, 1⟩ none (some ⟨2026, 6, 11⟩) true).mayAuthorise ⟨2026, 6, 11⟩ = false := by decide

/-- Advice and signature on the same day are impossible, however long the borrower had the papers. -/
theorem never_same_day (p : Preparation) (d : Date) (h : p.visit = some d) : p.mayAuthorise d = false := by
  have : ¬ d < d := by show ¬ d.toEpochDays < d.toEpochDays; omega
  simp [Preparation.mayAuthorise, h, this]

/-- Form. [L:2019:5 art. 22] «Los contratos de préstamo regulados en esta Ley se formalizarán en papel o en otro soporte duradero. En caso de que
    estén garantizados con hipoteca constituida sobre un inmueble de uso residencial situado en territorio nacional, deberán formalizase en
    escritura pública» -/
def formOk (mortgageOnHomeInSpain publicDeed durableMedium : Bool) : Bool := if mortgageOnHomeInSpain then publicDeed else publicDeed || durableMedium

/-- Notice that a business seller owes to the lender before the buyer takes over the loan: last day for it.
    [L:2019:5 art. da-7] «debe comunicarlo al prestamista con al menos 30 días de antelación a la fecha de la firma prevista» -/
def sellerNoticeBy (signature : Date) : Date := signature.addDays (-30)

/-! ## Costs -/

inductive Cost where
  | appraisal
  | agency          -- gestoría
  | notaryDeed
  | copyAskedBy (byBorrower : Bool)
  | landRegistry
  | stampDuty
  deriving DecidableEq, Repr

inductive Payer where
  | lender
  | borrower
  deriving DecidableEq, Repr

/-- [L:2019:5 art. 14] «i. Los gastos de tasación del inmueble corresponderán a prestatario y los de gestoría al prestamista. ii. El prestamista
    asumirá el coste de los aranceles notariales de la escritura de préstamo hipotecario y los de las copias los asumirá quien las solicite. iii
    Los gastos de inscripción de las garantías en el registro de la propiedad corresponderán al prestamista. iv. El pago del impuesto de
    transmisiones patrimoniales y actos jurídicos documentados se realizará de conformidad con lo establecido en la normativa tributaria
    aplicable.» The tax law says who that is:
    [RDLEG:1993:1 art. 29] «Cuando se trate de escrituras de préstamo con garantía hipotecaria, se considerará sujeto pasivo al prestamista.» -/
def Cost.payer : Cost → Payer
  | .appraisal => .borrower
  | .agency | .notaryDeed | .landRegistry | .stampDuty => .lender
  | .copyAskedBy b => if b then .borrower else .lender

/-- Whether the lender can keep a charge that the contract puts on the borrower. The notarial act and the check of the solvency cost him nothing.
    [L:2019:5 art. 14] «Solo podrán repercutirse gastos o percibirse comisiones por servicios relacionados con los préstamos que hayan sido
    solicitados en firme o aceptados expresamente por un prestatario o prestatario potencial y siempre que respondan a servicios efectivamente
    prestados o gastos habidos que puedan acreditarse.»
    [L:2019:5 art. 15] «El acta donde conste la entrega y asesoramiento imparcial al prestatario no generará coste arancelario alguno.»
    [L:2019:5 art. 11] «cuyo coste en ningún caso podrá repercutirse al potencial prestatario» -/
def chargeStands (c : Cost) (askedOrAccepted serviceProven : Bool) : Bool :=
  c.payer != .lender && askedOrAccepted && serviceProven

/-- A clause that puts notary, registry, agency or stamp duty on the borrower never stands, even if he signed it. -/
theorem lender_costs_cannot_be_shifted (a s : Bool) :
    chargeStands .notaryDeed a s = false ∧ chargeStands .landRegistry a s = false ∧ chargeStands .agency a s = false ∧
    chargeStands .stampDuty a s = false := by
  cases a <;> cases s <;> decide

/-- What the lender can take for making the loan: one opening fee and nothing for study or handling besides it.
    [L:2019:5 art. 14] «Si se pactase una comisión de apertura, la misma se devengará una sola vez y englobará la totalidad de los gastos de
    estudio, tramitación o concesión del préstamo u otros similares inherentes a la actividad del prestamista ocasionada por la concesión del
    préstamo. En el caso de préstamos denominados en divisas, la comisión de apertura incluirá, asimismo, cualquier comisión por cambio de moneda
    correspondiente al desembolso inicial del préstamo.» -/
def openingCharges (openingFee _studyFee _handlingFee : NatCents) (_timesCharged : Nat) : NatCents := openingFee

/-! ## Appraisal and solvency -/

/-- Whether the lender may hand out the money.
    [L:2019:5 art. 11] «El prestamista solo pondrá el préstamo a disposición del prestatario si el resultado de la evaluación de la solvencia
    indica que es probable que las obligaciones derivadas del contrato de préstamo se cumplan»
    [L:2019:5 art. 13] «Los inmuebles aportados en garantía habrán de ser objeto de una tasación adecuada antes de la celebración del contrato de
    préstamo.» The appraiser is «independiente del prestamista» -/
def mayLend (repaymentProbable : Finding) (securedOnLand independentAppraisalBefore : Bool) : Option Bool :=
  if securedOnLand && !independentAppraisalBefore then some false else repaymentProbable.decide true false

/-- Whether the lender can end or change the contract because the check was wrong or the facts were incomplete.
    [L:2019:5 art. 11] «La incorrecta evaluación de la solvencia no otorgará al prestamista la facultad de resolver, rescindir o modificar
    ulteriormente el contrato de préstamo, salvo que se demuestre que el prestatario ha ocultado o falsificado conscientemente la información.» A
    new check before a further loan is due «a menos que dicho préstamo adicional estuviera considerado e incluido en la evaluación de solvencia
    inicial.» -/
def mayUndoForWrongCheck (borrowerKnowinglyHidOrForged : Finding) : Option Bool := borrowerKnowinglyHidOrForged.decide true false

/-! ## Tied sales -/

inductive TiedProduct where
  | paymentProtectionInsurance
  /-- Also the other insurances that the rules of the mortgage market provide for. -/
  | propertyDamageInsurance
  /-- A product of the list of the minister that supports or secures the loan, for the borrower, spouse, partner or relative to the second
      degree, with precise information. -/
  | listedFinancialProduct
  /-- A single practice allowed by the authority. -/
  | authorised
  | other
  deriving DecidableEq, Repr

/-- Whether the lender may make the loan depend on it.
    [L:2019:5 art. 17] «Quedan prohibidas las prácticas de venta vinculada de préstamos, con las excepciones previstas en este artículo.» «Como
    excepción a la prohibición de las prácticas de venta vinculada contenida en el apartado 1, los prestamistas o intermediarios de crédito
    inmobiliario podrán exigir al prestatario la suscripción de una póliza de seguro en garantía del cumplimiento de las obligaciones del
    contrato de préstamo, así como la suscripción de un seguro de daños respecto del inmueble objeto de hipoteca» «hasta el segundo grado de
    parentesco contrate ciertos productos financieros establecidos por orden» «Estarán permitidas, con los límites establecidos en este artículo,
    las ventas combinadas de préstamos.» A combined sale offers the loan alone too. -/
def TiedProduct.mayBeDemanded : TiedProduct → Bool
  | .other => false
  | _ => true

/-- What becomes of loan and product. [L:2019:5 art. 17] «será nulo todo contrato vinculado al préstamo que, en perjuicio del prestatario, no
    cumpla con las exigencias previstas en este artículo. La nulidad de las cláusulas del contrato de préstamo que, en su caso, afecten a
    productos vinculados no determinará la nulidad del préstamo.» `requirementsMet`: the other demands of the article are met too, such as the
    freedom to bring another policy and the information owed. The pair: the tied contract stands, the loan stands. -/
def afterTie (p : TiedProduct) (requirementsMet harmsBorrower : Bool) : Bool × Bool :=
  ((p.mayBeDemanded && requirementsMet) || !harmsBorrower, true)

/-- The loan survives every forbidden tie; insurance that may be demanded falls all the same if it was imposed against the rules. -/
theorem loan_survives (p : TiedProduct) (r h : Bool) : (afterTie p r h).2 = true ∧ (afterTie p false true).1 = false := by
  simp [afterTie]

/-- What the lender may do when the borrower brings a policy of another insurer.
    [L:2019:5 art. 17] «el prestamista deberá aceptar pólizas alternativas de todos aquellos proveedores que ofrezcan unas condiciones y un nivel
    de prestaciones equivalentes a la que aquel hubiera propuesto, tanto en la suscripción inicial como en cada una de las renovaciones. El
    prestamista no podrá cobrar comisión o gasto alguno por el análisis de las pólizas alternativas que se le presenten por el prestatario. La
    aceptación por el prestamista de una póliza alternativa, distinta de la propuesta por su parte, no podrá suponer empeoramiento en las
    condiciones de cualquier naturaleza del préstamo.» -/
structure Reaction where
  refuses : Bool
  chargesForReview : Bool
  worsensLoan : Bool
  deriving DecidableEq, Repr

def Reaction.lawful (r : Reaction) (equivalentCover : Bool) : Bool :=
  !r.chargesForReview && (if equivalentCover then !r.refuses && !r.worsensLoan else true)

/-! ## The rate -/

/-- Whether a change of the rate stands. [L:2019:5 art. 21] «El tipo de interés del préstamo no podrá ser modificado en perjuicio del prestatario
    durante la vigencia del contrato, salvo acuerdo mutuo de las partes formalizado por escrito. De existir acuerdo, la variación del coste del
    préstamo se deberá ajustar, al alza o a la baja, a la de un índice de referencia objetivo, sin perjuicio de lo establecido en el artículo
    85.3 del Texto Refundido de la Ley General para la Defensa de los Consumidores y Usuarios» -/
def rateChangeStands (worseForBorrower agreed written followsObjectiveIndex : Bool) : Bool :=
  !worseForBorrower || (agreed && written && followsObjectiveIndex)

/-- Conditions of a reference index. [L:2019:5 art. 21] «a) Ser claro, accesible, objetivo y verificable por las partes en el contrato de
    préstamo y por las autoridades competentes. b) Calcularse a coste de mercado y no ser susceptible de influencia por el propio prestamista, o
    en virtud de acuerdos con otros prestamistas o prácticas conscientemente paralelas. c) Los datos que sirvan de base al índice o tipo sean
    agregados de acuerdo con un procedimiento matemático objetivo.» -/
def indexOk (clearAndVerifiable marketCost influencedByLender objectiveMethod : Bool) : Bool :=
  clearAndVerifiable && marketCost && !influencedByLender && objectiveMethod

/-- Rate that a variable loan governed by the act bears, in basis points: index and margin, never below zero. A floor in the contract has no
    effect. (For the older loans the act says nothing on floors: `Loan.inTime`.)
    [L:2019:5 art. 21] «En las operaciones con tipo de interés variable no se podrá fijar un límite a la baja del tipo de interés. 4. El interés
    remuneratorio en dichas operaciones no podrá ser negativo.» -/
def variableRate (index margin : Int) (_floorInContract : Option Nat) : Nat := (index + margin).toNat

/-- The act forbids every floor and sets one itself: at zero. -/
theorem floor_only_at_zero (i m : Int) (f : Nat) (h : i + m ≤ 0) : variableRate i m (some f) = 0 := by
  simp only [variableRate]; omega

/-- Notice before a changed rate applies: the first day on which it may. [RD:2019:309 art. 8] «con una antelación mínima de quince días naturales
    antes de que esta se aplique.» -/
def changedRateFrom (notice : Date) : Date := notice.addDays 15

/-- Yearly account of fees, costs and rates. [RD:2019:309 art. 7] «durante el mes de enero de cada año» -/
def yearlyNoticeInTime (sent : Date) (yearReported : Int) : Bool := decide (sent.year = yearReported + 1) && sent.month == 1

/-- Heirs get the state of the loan without having accepted the inheritance. [RD:2019:309 art. 9] «En ningún caso podrá exigirse la acreditación
    de la aceptación de la herencia» -/
def heirMayAsk (showsHeir _acceptedInheritance : Bool) : Bool := showsHeir

/-! ## Foreign currency -/

/-- Whether the borrower can turn the loan into another currency. A borrower who is not a consumer can have agreed on another protection instead.
    [L:2019:5 art. 20] «En los contratos de préstamo inmobiliario que se denominen en moneda extranjera el prestatario tendrá derecho a convertir
    el préstamo a una moneda alternativa conforme a lo dispuesto en este artículo.» «Los prestatarios que no tengan la consideración de
    consumidores podrán pactar con su prestamista algún sistema de limitación del riesgo de tipo de cambio al que estén expuestos en virtud del
    contrato de préstamo, en lugar del derecho reconocido en el apartado anterior.» -/
def mayConvert (consumer otherProtectionAgreed : Bool) : Bool := consumer || !otherProtectionAgreed

/-- Currencies he can choose from. [L:2019:5 art. 20] «a) la moneda en que el prestatario perciba la mayor parte de los ingresos o tenga la
    mayoría de los activos con los que ha de reembolsar el préstamo, según lo indicado en el momento en que se realizó la evaluación de la
    solvencia más reciente relativa al contrato de préstamo, o b) la moneda del Estado miembro en el que el prestatario fuera residente en la
    fecha de celebración del contrato de préstamo o sea residente en el momento en que se solicita la conversión.» The rate is that of the day of
    the request, by the European Central Bank, «salvo que el contrato de préstamo disponga otra cosa» -/
def currencyOpen (ofMainIncome ofResidenceAtSignature ofResidenceNow : Bool) : Bool := ofMainIncome || ofResidenceAtSignature || ofResidenceNow

/-- Whether the borrower must be told of the change in value, whatever the usual times of information are. Amounts in euros at the two rates, of
    the debt or of an instalment.
    [L:2019:5 art. 20] «difiera en más del 20 por ciento del importe que habría correspondido de haberse aplicado el tipo de cambio entre la
    moneda del contrato de préstamo y el euro vigente en la fecha de celebración del contrato de préstamo.» -/
def currencyWarningDue (atRateOfSignature now : NatCents) : Bool :=
  decide (atRateOfSignature * 120 < now * 100) || decide (now * 100 < atRateOfSignature * 80)

/-- What a consumer gets if any requirement on foreign currency is broken. [L:2019:5 art. 20] «determinarán, en favor del prestatario consumidor,
    la nulidad de las cláusulas multidivisa y permitirán al prestatario solicitar la modificación del contrato de modo tal que se considere que
    el préstamo fue concedido desde el principio en la moneda en la que este percibiera la parte principal de sus ingresos.» -/
def currencyClausesVoid (anyRequirementBroken consumer : Bool) : Bool := anyRequirementBroken && consumer

/-! ## Early repayment -/

/-- Longest notice that the contract can demand, in months, and working days in which the lender must inform.
    [L:2019:5 art. 23] «El prestatario podrá en cualquier momento anterior a la expiración del término pactado reembolsar de forma anticipada
    total o parcialmente la cantidad adeudada. Las partes podrán convenir un plazo de comunicación previa que no podrá exceder de un mes.» «en el
    plazo máximo de tres días hábiles» Reading adopted: a clause in days may name 30. -/
def noticeClauseOk (asked : Span) : Bool := match asked with
  | .days n => decide (n ≤ 30)
  | .months n => decide (n ≤ 1)
  | .years n => n == 0

def informationBy (p : Place) (asked : Date) : Date := adminDaysExpiry p asked 3

/-- How the loan stands when it is paid back early. -/
inductive Regime where
  /-- Variable rate; the contract chose the fee for the first five years. -/
  | variableFiveYears
  /-- Variable rate; the contract chose the fee for the first three years. -/
  | variableThreeYears
  /-- Change of the rate, or of the lender, from variable to fixed for the rest of the loan or for three years at least. -/
  | switchToFixed
  | fixedRate
  deriving DecidableEq, Repr

/-- `start`: beginning of the contract; for a fixed part of another loan, the day on which the fixed rate applies.
    Reading adopted: the last day of the first n years is the day of the same number, as in art. 5 of the Civil Code. -/
def withinYears (start paid : Date) (n : Nat) : Bool := decide (paid ≤ civilExpiry start (.years n))

/-- Time in which no fee arose on the early repayment of variable mortgage loans, or on their change to a fixed rate.
    [RDL:2022:19 art. da-1] «A partir de la entrada en vigor de este real decreto-ley y hasta el 31 de diciembre de 2024, no se devengarán
    compensaciones o comisiones por reembolso o amortización anticipada total y parcial de los préstamos y créditos hipotecarios a tipo de
    interés variable en los supuestos de hecho contemplados en los apartados 5, y 6 del artículo 23 de la Ley 5/2019» -/
def Regime.suspended (r : Regime) (paid : Date) : Bool :=
  r != .fixedRate && decide ((⟨2022, 11, 24⟩ : Date) ≤ paid) && decide (paid ≤ ⟨2024, 12, 31⟩)

/-- Highest fee in basis points of the capital paid back early.
    [L:2019:5 art. 23] «El prestamista no podrá cobrar compensación o comisión por reembolso o amortización anticipada total o parcial en los
    préstamos en supuestos distintos de los previstos en los tres apartados siguientes.» «las partes podrán establecer contractualmente una
    compensación o comisión a favor del prestamista para alguno de los dos siguientes supuestos que serán excluyentes entre sí: a) en caso de
    reembolso o amortización anticipada total o parcial del préstamo durante los 5 primeros años de vigencia del contrato de préstamo» «con el
    límite del 0,15 por ciento del capital reembolsado anticipadamente; o b) en caso de reembolso o amortización anticipada total o parcial del
    préstamo durante los 3 primeros años de vigencia del contrato de préstamo» «con el límite del 0,25 por ciento del capital reembolsado
    anticipadamente.» «con el límite del 0,05 por ciento del capital reembolsado anticipadamente, durante los 3 primeros años de vigencia del
    contrato de préstamo.» «Transcurridos los tres primeros años de vigencia del contrato de préstamo el prestamista no podrá exigir compensación
    o comisión alguna en caso de novación del tipo de interés aplicable o de subrogación de acreedor» «con el límite del 2 por ciento del capital
    reembolsado anticipadamente; y b) en caso de reembolso o amortización anticipada total o parcial del préstamo desde el fin del período
    señalado en la letra a) hasta el final de la vida del préstamo» «con el límite del 1,5 por ciento del capital reembolsado anticipadamente.» -/
def Regime.capBps (r : Regime) (start paid : Date) : BasisPoints :=
  if r.suspended paid then 0 else
  match r with
  | .variableFiveYears => if withinYears start paid 5 then 15 else 0
  | .variableThreeYears => if withinYears start paid 3 then 25 else 0
  | .switchToFixed => if withinYears start paid 3 then 5 else 0
  | .fixedRate => if withinYears start paid 10 then 200 else 150

/-- What the lender can ask: no more than agreed, than his financial loss, and than the cap. `loss` is the difference between the capital
    outstanding and the market value of the loan, in proportion to the capital paid back.
    [L:2019:5 art. 23] «no podrá exceder del importe de la pérdida financiera que pudiera sufrir el prestamista» «Si en la novación no se
    produjera amortización anticipada de capital, no podrá cobrarse comisión alguna por este concepto.» -/
def earlyFee (r : Regime) (start paid : Date) (capital loss : NatCents) (agreed : Option NatCents) : NatCents :=
  match agreed with
  | none => 0
  | some a => min a (min loss (applyBpsFloor capital (r.capBps start paid)))

/-- No clause, no loss or no capital paid back: no fee. -/
theorem no_fee (r : Regime) (s p : Date) (c l a : NatCents) :
    earlyFee r s p c l none = 0 ∧ earlyFee r s p c 0 (some a) = 0 ∧ earlyFee r s p 0 l (some a) = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [earlyFee, applyBpsFloor]

/-- A fee is never above two per cent of the capital paid back. -/
theorem fee_at_most_two_per_cent (r : Regime) (s p : Date) (c l : NatCents) (a : Option NatCents) :
    earlyFee r s p c l a ≤ applyBpsFloor c 200 := by
  cases a with
  | none => exact Nat.zero_le _
  | some a =>
      have : r.capBps s p ≤ 200 := by
        unfold Regime.capBps
        split
        · decide
        · cases r <;> dsimp only <;> split <;> decide
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (applyBpsFloor_mono_rate c this))

/-- 100,000 euros paid back in the fourth year with a great loss for the lender: 150 euros, nothing, nothing, 2,000 euros. -/
theorem fee_example :
    let s : Date := ⟨2023, 1, 10⟩
    let p : Date := ⟨2026, 6, 1⟩
    let f := fun r => earlyFee r s p (euros 100000) (euros 9000) (some (euros 9000))
    f .variableFiveYears = euros 150 ∧ f .variableThreeYears = 0 ∧ f .switchToFixed = 0 ∧ f .fixedRate = euros 2000 := by decide

/-- The same variable loan paid back on the last day of 2024 bore no fee, one day later it did; a fixed one always did. -/
theorem suspension_example :
    Regime.variableFiveYears.capBps ⟨2023, 1, 10⟩ ⟨2024, 12, 31⟩ = 0 ∧ Regime.variableFiveYears.capBps ⟨2023, 1, 10⟩ ⟨2025, 1, 1⟩ = 15 ∧
    Regime.fixedRate.capBps ⟨2023, 1, 10⟩ ⟨2024, 12, 31⟩ = 200 := by decide

/-- Insurance sold with the loan ends with it. [L:2019:5 art. 23] «se extinguirá el contrato de seguro accesorio al de préstamo del que sea
    beneficiario el prestamista, salvo que el prestatario comunique expresamente a la compañía aseguradora su deseo de que el contrato de seguro
    mantenga su vigencia y designe para ello un nuevo beneficiario, teniendo derecho el prestatario al extorno de la parte de prima no consumida» -/
def accessoryInsuranceEnds (lenderIsBeneficiary borrowerKeepsIt newBeneficiary : Bool) : Bool := lenderIsBeneficiary && !(borrowerKeepsIt && newBeneficiary)

/-! ### Older loans -/

/-- Highest compensation for withdrawal in a mortgage loan signed after 9 December 2007 and not governed by the act of 2019, on a home to a
    natural person or to a small company. No fee for early repayment may be taken besides.
    [L:2007:41 art. 7] «En dichos contratos de crédito o préstamo hipotecario no podrá cobrarse comisión por amortización anticipada total o
    parcial.»
    [L:2007:41 art. 8] «no podrá ser superior: i) al 0,5 por ciento del capital amortizado anticipadamente cuando la amortización anticipada se
    produzca dentro de los cinco primeros años de vida del crédito o préstamo, o ii) al 0,25 por ciento del capital amortizado anticipadamente
    cuando la amortización anticipada se produzca en un momento posterior al indicado en el número anterior.» The compensation for the risk of
    rates is separate: [L:2007:41 art. 9] «La entidad acreedora no podrá percibir compensación por riesgo de tipo de interés en el caso de que la
    cancelación del crédito o préstamo genere una ganancia de capital a su favor.» -/
def withdrawalCapBps (start paid : Date) : BasisPoints := if withinYears start paid 5 then 50 else 25

/-- Whether the lender can ask something for the risk of rates: `review`: agreed length of the period between two reviews.
    [L:2007:41 art. 9] «dentro de un periodo de revisión de tipos de interés cuya duración pactada sea igual o inferior a doce meses no habrá
    derecho a percibir por la entidad acreedora cantidad alguna en concepto de compensación por riesgo de tipo de interés.» -/
def rateRiskCompensation (reviewMonths : Nat) (lenderGains : Bool) (agreed : NatCents) : NatCents := if reviewMonths ≤ 12 || lenderGains then 0 else agreed

/-- Fee on a change of lender under the act of 1994, for variable loans that no later act governs. `damage`: harm that the lender proved, other
    than lost profit.
    [L:1994:2 art. 3] «1.ª Cuando se haya pactado amortización anticipada sin fijar comisión, no habrá derecho a percibir cantidad alguna por
    este concepto. 2.ª Si se hubiese pactado una comisión de amortización anticipada igual o inferior al 1 por 100, la comisión a percibir será
    la pactada. 3.ª En los demás casos, la entidad acreedora solamente podrá percibir por comisión de amortización anticipada el 1 por 100
    cualquiera que sea la que se hubiere pactado. No obstante, si la entidad acreedora demuestra la existencia de un daño económico que no
    implique la sola pérdida de ganancias, producido de forma directa como consecuencia de la amortización anticipada, podrá reclamar aquél.» -/
inductive OldClause where
  /-- Early repayment agreed, no fee named. -/
  | repaymentWithoutFee
  | fee (bps : BasisPoints)
  /-- The contract says nothing about early repayment. -/
  | silent
  deriving DecidableEq, Repr

def OldClause.feeBps : OldClause → BasisPoints
  | .repaymentWithoutFee => 0
  | .fee b => min b 100
  | .silent => 100

/-- FINDING: under art. 3 of the act of 1994 a contract that says nothing on early repayment can cost the borrower one per cent when he changes
    the lender, a contract that allows it and names no fee costs nothing: silence is dearer than a clause without a price. Reading adopted:
    silence is one of the other cases of the third rule, since art. 1 lets such loans change the lender too. [L:1994:2 art. 3] -/
theorem silence_is_dearer : OldClause.repaymentWithoutFee.feeBps < OldClause.silent.feeBps := by decide

/-- Which cap holds for the fee itself on an early repayment of a mortgage loan on a home by a natural person, in basis points of the capital;
    the compensation for the risk of rates of the act of 2007 comes besides. `governed`: the act of 2019 governs the loan (`Loan.governed`).
    `none`: loans of 2007 or before at a fixed rate, for which the acts read here have no cap. The rule on the change to a fixed rate reaches old
    loans too: [L:2019:5 art. dt-1] «Cualquiera que sea el momento en el que se hubiera celebrado el contrato, el prestatario siempre tendrá
    derecho de reembolso anticipado en el supuesto previsto en el apartado 6 del artículo 23.»
    [L:2007:41 art. 7] «El presente Capítulo será de aplicación a los contratos de crédito o préstamo hipotecario formalizados con posterioridad
    a la entrada en vigor de esta Ley»
    [L:1994:2 art. da-1] «no podrá percibir por comisión de amortización anticipada no subrogatoria más del 1 por 100 del capital que se amortiza
    aunque estuviese pactada una comisión mayor.» -/
def feeCapByAge (r : Regime) (governed : Bool) (signedOn paid : Date) : Option BasisPoints :=
  if r = .switchToFixed ∨ governed then some (r.capBps signedOn paid)
  else if (⟨2007, 12, 9⟩ : Date) < signedOn then some (withdrawalCapBps signedOn paid)
  else if r = .fixedRate then none else some 100

/-- Whoever turns an old variable loan into a fixed one pays nothing after three years, however old the loan. -/
theorem old_loans_switch_free (g : Bool) (s p : Date) (h : withinYears s p 3 = false) : feeCapByAge .switchToFixed g s p = some 0 := by
  simp only [feeCapByAge, Regime.capBps, h, true_or, ite_true]
  split <;> rfl

/-! ## Change of lender -/

/-- The steps of the change of lender: the first lender certifies the debt within seven days and can stop the change by a novation within fifteen
    days after that.
    [L:1994:2 art. 2] «El deudor podrá subrogar a otra entidad financiera de las mencionadas en el artículo anterior sin el consentimiento de la
    entidad acreedora» «la requiera para que le entregue, en el plazo máximo de siete días naturales, certificación del importe del débito» «la
    entidad acreedora tendrá derecho a enervar la subrogación si en el plazo máximo de quince días naturales a contar desde dicha entrega,
    formaliza con el deudor novación modificativa del préstamo hipotecario.» «En ningún caso tendrá derecho la entidad acreedora a rechazar el
    pago.»
    [L:1994:2 art. 1] «aunque no conste en los mismos la posibilidad de amortización anticipada.» -/
def certificateBy (requested : Date) : Date := requested.addDays 7

def firstLenderMayStop (certificate novation : Date) (borrowerSignsNovation : Bool) : Bool := borrowerSignsNovation && decide (novation ≤ certificate.addDays 15)

/-- The first lender cannot hold the borrower against his will: his only means is a better contract that the borrower signs. -/
theorem no_veto (c n : Date) : firstLenderMayStop c n false = false := rfl

/-- What the deed of the change may alter. [L:1994:2 art. 4] «En la escritura de subrogación sólo se podrá pactar la modificación de las
    condiciones del tipo de interés, tanto ordinario como de demora, inicialmente pactado o vigente, así como la alteración del plazo del
    préstamo, o ambas.» A novation with the same lender may also change the capital, the way of repayment and personal guarantees. The mortgage
    keeps its rank, «excepto cuando impliquen un incremento de la cifra de responsabilidad hipotecaria o la ampliación del plazo del préstamo por
    este incremento o ampliación.» -/
inductive Alteration where
  | rate | term | capital | repaymentMethod | personalGuarantee
  deriving DecidableEq, Repr

def Alteration.allowed (changeOfLender : Bool) : Alteration → Bool
  | .rate | .term => true
  | _ => !changeOfLender

/-- Fee for a longer term. [L:1994:2 art. 10] «la entidad acreedora no podrá percibir por comisión de modificación de condiciones más del 0,1 por
    ciento de la cifra de capital pendiente de amortizar.» -/
def extensionFeeCap (outstanding : NatCents) : NatCents := applyBpsFloor outstanding 10

/-! ## Early maturity -/

/-- A default of the borrower. -/
structure Default where
  lent : NatCents
  overdue : NatCents
  /-- Instalments unpaid, in months of the loan. -/
  monthsUnpaid : Nat
  inFirstHalf : Bool
  deriving DecidableEq, Repr

/-- Whether the default is large enough.
    [L:2019:5 art. 24] «b) Que la cuantía de las cuotas vencidas y no satisfechas equivalgan al menos: i. Al tres por ciento de la cuantía del
    capital concedido, si la mora se produjera dentro de la primera mitad de la duración del préstamo. Se considerará cumplido este requisito
    cuando las cuotas vencidas y no satisfechas equivalgan al impago de doce plazos mensuales o un número de cuotas tal que suponga que el deudor
    ha incumplido su obligación por un plazo al menos equivalente a doce meses. ii. Al siete por ciento de la cuantía del capital concedido, si
    la mora se produjera dentro de la segunda mitad de la duración del préstamo. Se considerará cumplido este requisito cuando las cuotas
    vencidas y no satisfechas equivalgan al impago de quince plazos mensuales»
    Reading adopted: the number of months is a second way to meet the condition, so whichever comes first is enough. -/
def Default.largeEnough (d : Default) : Bool :=
  if d.inFirstHalf then decide (d.lent * 3 ≤ d.overdue * 100) || decide (12 ≤ d.monthsUnpaid)
  else decide (d.lent * 7 ≤ d.overdue * 100) || decide (15 ≤ d.monthsUnpaid)

/-- What the lender asked for. -/
structure Demand where
  madeOn : Date
  /-- Day until which he gave time to pay. -/
  graceUntil : Date
  warnsOfFullClaim : Bool
  deriving DecidableEq, Repr

/-- Whether the whole loan can be claimed on `today`, for a natural person as borrower, surety or guarantor, on a home or to acquire property for
    residential use.
    [L:2019:5 art. 24] «el prestatario perderá el derecho al plazo y se producirá el vencimiento anticipado del contrato si concurren
    conjuntamente los siguientes requisitos: a) Que el prestatario se encuentre en mora en el pago de una parte del capital del préstamo o de los
    intereses.» «c) Que el prestamista haya requerido el pago al prestatario concediéndole un plazo de al menos un mes para su cumplimiento y
    advirtiéndole de que, de no ser atendido, reclamará el reembolso total adeudado del préstamo. 2. Las reglas contenidas en este artículo no
    admitirán pacto en contrario.» The mortgage act says the same: [LH art. 129-bis] «Las reglas contenidas en este apartado no admitirán pacto
    en contrario.» -/
def mayAccelerate (d : Default) (stillInDefault : Bool) (demand : Option Demand) (today : Date) : Bool :=
  stillInDefault && d.largeEnough && match demand with
    | none => false
    | some r => r.warnsOfFullClaim && decide (civilExpiry r.madeOn (.months 1) ≤ r.graceUntil) && decide (r.graceUntil < today)

/-- Without a demand no default is large enough. -/
theorem no_acceleration_without_demand (d : Default) (s : Bool) (t : Date) : mayAccelerate d s none t = false := by simp [mayAccelerate]

/-- FINDING: the threshold more than doubles on one day. 5,000 euros unpaid of 100,000 allow the claim for the whole if the default arose on the
    last day of the first half of the loan, and not if it arose on the next. What counts is when the default arose, not when the claim is made;
    for a default that goes on over the middle of the loan the article does not say which half it belongs to. -/
theorem half_time_cliff :
    (Default.mk (euros 100000) (euros 5000) 9 true).largeEnough = true ∧ (Default.mk (euros 100000) (euros 5000) 9 false).largeEnough = false := by decide

/-- FINDING: the protection shrinks with the length of the loan. In a loan of at most 33 equal monthly instalments one unpaid instalment is
    already three per cent of the capital, so in the first half a single missed month, after the demand and its month of grace, opens the claim
    for the whole. -/
theorem short_loans_are_unprotected (lent months instalment : Nat) (h : months ≤ 33) (k : lent ≤ instalment * months) :
    (Default.mk lent instalment 1 true).largeEnough = true := by
  have : lent * 3 ≤ instalment * 100 := by
    calc lent * 3 ≤ instalment * months * 3 := Nat.mul_le_mul_right 3 k
      _ = instalment * (months * 3) := Nat.mul_assoc _ _ _
      _ ≤ instalment * 100 := Nat.mul_le_mul_left _ (by omega)
  simp [Default.largeEnough, this]

/-- Which rule on early maturity governs a contract older than the act. `clauseBetter`: the debtor pleads that his clause is better for him.
    [L:2019:5 art. dt-1] «Para los contratos anteriores a la entrada en vigor de esta Ley en los que se incluyan cláusulas de vencimiento
    anticipado, será de aplicación lo previsto en el artículo 24 de esta Ley, salvo que el deudor alegara que la previsión que contiene resulta
    más favorable para él. Sin embargo, no será de aplicación este artículo a los contratos cuyo vencimiento anticipado se hubiera producido con
    anterioridad a la entrada en vigor de esta Ley» -/
def oldContractUsesArt24 (hasClause clauseBetter acceleratedBefore : Bool) : Bool := hasClause && !clauseBetter && !acceleratedBefore

/-! ## Default interest -/

/-- The rate of default interest in basis points for a loan to a natural person secured by mortgage on a home. What the contract says does not
    matter. `naturalBorrower`: the loan was concluded by a natural person; a natural person as surety is not enough here, unlike in art. 24.
    `inTime`: see `Loan.inTime`. The lender need not be a professional, because the mortgage act has the same rule for every such loan. `none`:
    another loan, to which this rule does not apply.
    [L:2019:5 art. 25] «el interés de demora será el interés remuneratorio más tres puntos porcentuales a lo largo del período en el que aquel
    resulte exigible.» «2. Las reglas relativas al interés de demora contenidas en este artículo no admitirán pacto en contrario.»
    [LH art. 114] «En el caso de préstamo o crédito concluido por una persona física que esté garantizado mediante hipoteca sobre bienes inmuebles
    para uso residencial, el interés de demora será el interés remuneratorio más tres puntos porcentuales a lo largo del período en el que aquel
    resulte exigible.» «Las reglas relativas al interés de demora contenidas en este párrafo no admitirán pacto en contrario.»
    Readings adopted: the future tense (*será*) fixes the rate and is no mere cap; the first transitional provision of the act, which leaves older loans out, holds
    also for the wording that the act gave to art. 114. For debtors at the threshold of exclusion see `Civil/MortgageDebtors.lean`. -/
def defaultRate (naturalBorrower mortgageOnHome inTime : Bool) (ordinary : BasisPoints) (_agreed : Option BasisPoints) : Option BasisPoints :=
  if naturalBorrower && mortgageOnHome && inTime then some (ordinary + 300) else none

/-- FINDING (on the reading that *será* in art. 25 of the act and in art. 114 of the Ley Hipotecaria fixes the rate and is not only a cap): a
    clause with a milder default rate gives way like a harsher one, although the act protects the borrower, since the ban on other
    agreements makes no exception for a clause in his favour. [L:2019:5 art. 25] «no admitirán pacto en contrario» -/
theorem milder_clause_also_gives_way (ordinary milder : BasisPoints) (_ : milder < ordinary + 300) :
    defaultRate true true true ordinary (some milder) = some (ordinary + 300) := rfl

/-- On what sum it runs. [L:2019:5 art. 25] «El interés de demora sólo podrá devengarse sobre el principal vencido y pendiente de pago y no
    podrán ser capitalizados en ningún caso, salvo en el supuesto previsto en el artículo 579.2.a) de la Ley de Enjuiciamiento Civil.» -/
def defaultInterestBase (overduePrincipal _overdueInterest _principalNotYetDue : NatCents) : NatCents := overduePrincipal

/-! ## Assignment of the loan -/

/-- First day of the article on assignment; it governs assignments made since then, however old the loan.
    [RDL:2026:29 art. df-11] «Resultará de aplicación lo previsto en la disposición final primera a las cesiones de contratos de crédito
    hipotecario realizadas tras la entrada en vigor del real decreto-ley, cualquiera que sea el momento en el que se hubiera celebrado el
    contrato.» -/
def assignmentRulesFrom : Date := ⟨2026, 10, 8⟩

/-- Whether the lender may assign it on `assignedOn`. Before the article the acts read here had no such ban.
    [L:2019:5 art. 25-bis] «Está prohibida la cesión de préstamos hipotecarios vencidos cuyo deudor se encuentre acogido a las medidas previstas
    en el Real Decreto-ley 6/2012, de 9 de marzo, de medidas urgentes de protección de deudores hipotecarios sin recursos.» -/
def assignmentAllowed (assignedOn : Date) (overdue underMeasures : Bool) : Bool :=
  !(decide (assignmentRulesFrom ≤ assignedOn) && overdue && underMeasures)

/-- What the borrower keeps against the new creditor. [L:2019:5 art. 25-bis] «el prestatario podrá hacer valer ante el nuevo titular las mismas
    excepciones y defensas que ante el acreedor originario, incluida la compensación, en conformidad con lo previsto en el Código Civil.» He is
    told of it, and so are all co-borrowers and sureties, «excepto cuando el prestamista original, de común acuerdo con el nuevo titular, siga
    prestando los servicios relativos al crédito frente al consumidor.» -/
def noticeOfAssignmentDue (firstLenderStillServes : Bool) : Bool := !firstLenderStillServes

/-- Whether the assignor must take back an overdue loan on the habitual home at the price of the assignment.
    [L:2019:5 art. 25-bis] «si el deudor se encontrase en situación de acogerse a las previsiones del mencionado Real Decreto-ley 6/2012 y así lo
    acredita dentro de los seis meses siguientes desde la comunicación de la cesión, el cedente deberá readquirir el préstamo cedido por el mismo
    precio de la cesión y ofrecer las medidas solicitadas al deudor, salvo que haya acordado con el cedente que sea este el que ofrezca las
    medidas previstas en la norma.» `agreedWith`: the party with whom the assignor agreed that the other one offers the measures. -/
inductive Side where
  | assignor | assignee
  deriving DecidableEq, Repr

def mustTakeBack (assigned told proved : Date) (eligible : Bool) (agreedWith : Option Side) : Bool :=
  decide (assignmentRulesFrom ≤ assigned) && eligible && decide (proved ≤ civilExpiry told (.months 6)) && agreedWith != some .assignor

/-- FINDING: read by its words, with the assignor as the subject of the whole sentence, the exception can never be met. It frees the assignor (*cedente*) if he has agreed with the assignor, that is with
    himself; the assignee (*cesionario*), who must have been meant, is not named, and an agreement with him does not free the assignor. -/
theorem exception_names_the_wrong_party (a t p : Date) (k : assignmentRulesFrom ≤ a) (h : p ≤ civilExpiry t (.months 6)) :
    mustTakeBack a t p true (some .assignee) = true := by
  simp [mustTakeBack, h, k]

end SpanishLaw.Civil.MortgageCredit
