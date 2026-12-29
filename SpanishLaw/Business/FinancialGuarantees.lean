import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Insolvency

/-!
# Financial collateral and netting agreements

*Garantías financieras* and *acuerdos de compensación contractual* of Real Decreto-ley 5/2005: who can use them, form, appropriation, and why the insolvency of a
party does not stop them. It is special law beside the Insolvency Act.

COVERS RDL:2005:5 2-13, 15-16
COVERS RDLEG:2020:1 599, 603, 619
LEFT OUT RDL:2005:5 5: list of the financial operations
LEFT OUT RDL:2005:5 8: collateral of clearing houses by unilateral declaration; waivers of the debtor of a pledged claim
LEFT OUT RDL:2005:5 12: orders to the depositary and their contents
LEFT OUT RDL:2005:5 16: rules of the framework agreement for the calculation of the damages
LEFT OUT RDLEG:2020:1 603: enforcement of other securities, see `Business/Restructuring`
-/

namespace SpanishLaw.Business.FinancialGuarantees

open SpanishLaw.Core
open SpanishLaw.Business.Insolvency (ClaimClass)

/-! ## Who and what -/

inductive Party where
  /-- Public bodies, central banks, banks, investment firms, insurers, funds and other financial institutions (letters a to c). -/
  | financial
  /-- Letter a or b alone matters for loans to consumers and small firms: central and multilateral banks. -/
  | centralBank
  /-- Operators of markets and of clearing and settlement systems, central counterparties, and their members as such (letter d). -/
  | marketInfrastructure
  /-- Any other legal person. -/
  | legalPerson
  | naturalPerson
  deriving DecidableEq, Repr

def Party.listed : Party → Bool
  | .financial | .centralBank | .marketInfrastructure => true
  | _ => false

/-- Whether a collateral arrangement between these parties falls under the act. [RDL:2005:5 art. 4] «cuando las partes intervinientes estén incluidas en una de las categorías siguientes» «en los que una de las partes sea una
    persona jurídica no incluida en ninguna de las categorías relacionadas en el apartado 1, siempre que la otra parte pertenezca a alguna de dichas categorías.» «Este capítulo no será aplicable a los acuerdos de garantías financieras
    cuando alguna de las partes contractuales sea una persona física, excepto cuando tales acuerdos de garantías financieras se celebren por alguna de las entidades a que se refiere el apartado 1.d); en tal caso, podrán celebrarse
    cualquiera que sea la contrapartida.» -/
def collateralCovered (a b : Party) : Bool :=
  if a == .naturalPerson || b == .naturalPerson then a == .marketInfrastructure || b == .marketInfrastructure
  else a.listed || b.listed

/-- The same for netting. [RDL:2005:5 art. 4] «Por lo que concierne a los acuerdos de compensación contractual, cabe que una de las partes pueda ser persona física.» Reading adopted: the other must then be a listed one. -/
def nettingCovered (a b : Party) : Bool := a.listed || b.listed

theorem parties_symmetric (a b : Party) : collateralCovered a b = collateralCovered b a ∧ nettingCovered a b = nettingCovered b a := by
  cases a <;> cases b <;> decide

/-- Two trading companies cannot give each other financial collateral; a bank and a private customer can net and cannot use the collateral rules. -/
theorem who_is_out : collateralCovered .legalPerson .legalPerson = false ∧ collateralCovered .financial .naturalPerson = false ∧
    nettingCovered .financial .naturalPerson = true ∧ collateralCovered .marketInfrastructure .naturalPerson = true := by decide

inductive Asset where
  /-- Money credited to an account. -/
  | cash
  /-- Securities and other financial instruments. -/
  | securities
  /-- Claims from loans or credits granted by a bank. `smallDebtor`: the debtor is a consumer, a small or a micro enterprise. -/
  | bankLoan (smallDebtor : Bool)
  /-- Trade receivables, goods, land, shares that are no financial instruments. -/
  | other
  deriving DecidableEq, Repr

/-- [RDL:2005:5 art. 7] «El objeto de la garantía financiera que se aporte debe consistir exclusivamente en: a) Efectivo, entendiendo por tal el dinero abonado en cuenta en cualquier divisa. b) Valores negociables y otros
    instrumentos financieros» «Derechos de crédito, entendiéndose por tales los derechos pecuniarios derivados de un acuerdo en virtud del cual una entidad de crédito otorga un crédito» «No obstante, no podrán ser objeto de garantía financiera
    los derechos de crédito en los que el deudor sea un consumidor, una pequeña empresa o una microempresa, tal y como se definen en la normativa vigente, salvo en el caso de que el beneficiario o el prestador de la garantía sea alguna de
    las entidades enumeradas en la letra b) del apartado 1 del artículo 4» -/
def assetEligible (x : Asset) (giver taker : Party) : Bool :=
  match x with
  | .cash | .securities => true
  | .bankLoan small => !small || giver == .centralBank || taker == .centralBank
  | .other => false

/-! ## Form -/

inductive Mode where
  /-- Full ownership passes: repo, sale and buy-back. -/
  | titleTransfer
  /-- The giver stays owner. -/
  | pledge
  deriving DecidableEq, Repr

structure Collateral where
  giver : Party
  taker : Party
  asset : Asset
  mode : Mode
  /-- The secured debt is one to pay money or to deliver financial instruments, own or another's, present, future or conditional. -/
  securesMoneyOrInstruments : Bool
  /-- Agreement in writing or in an equivalent form; electronic records on a durable medium are one. -/
  written : Bool
  /-- The asset was delivered, transferred, registered or otherwise put under the control of the taker, with a written trace that identifies it. -/
  provided : Bool

/-- [RDL:2005:5 art. 8] «Los acuerdos de garantía financiera regulados en este Capítulo deberán constar por escrito o de forma jurídicamente equivalente, sin que pueda exigirse ninguna otra formalidad para su constitución, validez, eficacia
    frente a terceros, ejecutabilidad o admisibilidad como prueba.» «La constitución del derecho de garantía requerirá, además del acuerdo a que se refiere el apartado anterior, la aportación del activo objeto de la garantía y constancia
    de ello por escrito o forma jurídicamente equivalente.»
    [RDL:2005:5 art. 6] «Se entiende por obligaciones financieras principales aquellas obligaciones garantizadas mediante un acuerdo de garantía financiera que dan derecho a un pago en efectivo o a la entrega de instrumentos financieros.» «pueden realizarse mediante la transmisión de la propiedad del bien o derecho de crédito dado en garantía o mediante la pignoración de dicho bien o derecho.»
    [RDL:2005:5 art. 3] «Este capítulo será aplicable exclusivamente, siempre que reúnan los requisitos en él exigidos» -/
def Collateral.valid (c : Collateral) : Bool :=
  collateralCovered c.giver c.taker && assetEligible c.asset c.giver c.taker && c.securesMoneyOrInstruments && c.written && c.provided

/-- Without a public deed: where the pledge of the general law has no special privilege in insolvency (`CreditorsRanking.private_pledge_fails`), a pledge of securities to a bank stands. -/
example : (Collateral.mk .legalPerson .financial .securities .pledge true true true).valid = true := by decide

/-- A debtor who pays his old creditor before he hears of the pledge is free. [RDL:2005:5 art. 8] «el deudor que pague antes de ser notificado de la aportación del derecho de crédito en garantía, quedará liberado.» -/
def paymentToOldCreditorFrees (paidBeforeNotice : Bool) : Bool := paidBeforeNotice

/-- Whether the taker of a pledge may use and dispose of the asset, or the giver exchange it.
    [RDL:2005:5 art. 9] «Cuando un acuerdo de garantía financiera pignoraticia lo prevea, el beneficiario de la garantía podrá ejercer un derecho de disposición del objeto de aquella» «contraerá la obligación de aportar un objeto equivalente
    para que sustituya al inicial, no más tarde de la fecha de cumplimiento de las obligaciones financieras principales» «No será de aplicación lo previsto en este artículo respecto del derecho de disposición cuando el objeto de la
    garantía pignoraticia sea un derecho de crédito, ni lo dispuesto respecto al derecho de sustitución cuando se trate de un derecho de crédito infungible.» -/
def takerMayDispose (agreed : Bool) (x : Asset) : Bool := agreed && match x with | .cash | .securities => true | _ => false
def giverMaySubstitute (agreed sameValue nonFungibleClaim : Bool) : Bool := agreed && sameValue && !nonFungibleClaim

/-- Margin calls work only if agreed. [RDL:2005:5 art. 10] «Las partes podrán pactar que, en caso de variaciones en el precio del objeto de la garantía o de la cuantía de las obligaciones financieras principales inicialmente pactadas, habrán
    de aportarse y, en su caso, y cuando así se pacte, devolverse, nuevos valores o efectivo» «serán tratados como si hubieran sido aportados de manera simultánea a la aportación del objeto inicial» -/
def marginDay (first topUp : Date) (agreed : Bool) : Date := if agreed then first else topUp

/-! ## Enforcement -/

inductive Way where
  | sale | appropriation | setOff
  deriving DecidableEq, Repr

/-- How the taker may enforce after a breach or another agreed event.
    [RDL:2005:5 art. 11] «Si se trata de valores negociables u otros instrumentos financieros, mediante venta o apropiación» «Si se trata de efectivo, mediante compensación de su importe o utilizándolo para ejecutar las obligaciones financieras
    principales.» «Si se trata de derechos de crédito, mediante venta o apropiación» «La apropiación será posible cuando: a) Se haya previsto entre las partes en el acuerdo de garantía financiera, y b) Las partes hayan previsto en el
    acuerdo de garantía las modalidades de valoración» -/
def mayEnforceBy (w : Way) (x : Asset) (appropriationAgreed valuationAgreed : Bool) : Bool :=
  match w, x with
  | .setOff, .cash => true
  | .sale, .securities | .sale, .bankLoan _ => true
  | .appropriation, .securities | .appropriation, .bankLoan _ => appropriationAgreed && valuationAgreed
  | _, _ => false

/-- Conditions that the law forbids to put before the enforcement. [RDL:2005:5 art. 11] «no obstante las condiciones acordadas en el acuerdo de garantía financiera, pueda supeditarse a ninguna exigencia de notificación previa, ni a su aprobación por
    un tribunal, un funcionario público u otra persona, ni a que deba efectuarse mediante subasta pública o de cualquier otro modo regulado normativamente, ni que deba subordinarse al cumplimiento de cualquier plazo adicional.» -/
inductive Hurdle where
  | priorNotice | approval | publicAuction | waitingTime
  deriving DecidableEq, Repr

def hurdleBinds (_ : Hurdle) : Bool := false

/-- The general law forbids the creditor to keep the pledged thing. [CC art. 1859] «El acreedor no puede apropiarse las cosas dadas en prenda o hipoteca, ni disponer de ellas.» Within this act an agreement with a method of
    valuation opens what the Code closes. -/
def mayKeepUnderCode : Bool := false

theorem appropriation_departs_from_code :
    mayEnforceBy .appropriation .securities true true = true ∧ mayEnforceBy .appropriation .securities true false = false ∧ mayKeepUnderCode = false := by
  decide

/-- The surplus goes back in any case, and the value is that of the market.
    [RDL:2005:5 art. 13] «sin perjuicio de los procedimientos que las partes hubieran pactado, las valoraciones y cálculos necesarios se habrán de ajustar al valor actual de mercado de los valores negociables aportados como garantías. En todo
    caso, el sobrante que resulte, una vez satisfecha la deuda correspondiente, se reintegrará al garante.» -/
def surplus (marketValue debt : NatCents) : NatCents := marketValue - debt
def stillOwed (marketValue debt : NatCents) : NatCents := debt - marketValue

/-- Appropriation enriches nobody: what the taker keeps and what is still owed make up the debt. -/
theorem appropriation_is_neutral (v d : NatCents) : (v - surplus v d) + stillOwed v d = d := by
  simp only [surplus, stillOwed, NatCents] at *; omega

/-- The article that art. 11.2 a) names for the enforcement of securities, and the one that has the procedure.
    [RDL:2005:5 art. 11] «de acuerdo, cuando corresponda, con el procedimiento previsto en el artículo decimoquinto»
    [RDL:2005:5 art. 12] «la parte acreedora podrá solicitar la enajenación de los valores dados en garantía u ordenar su traspaso libre de pago a su cuenta» -/
def articleCited : Nat := 15
def articleWithProcedure : Nat := 12

/-- FINDING: a dead reference. Art. 11.2 a) sends the enforcement of securities to a procedure in art. 15, but art. 15 deals with the effects of insolvency; the procedure is that of art. 12. -/
theorem dead_reference : articleCited ≠ articleWithProcedure := by decide

/-! ## Insolvency -/

inductive Stage where
  | negotiationNotice
  /-- A restructuring plan is homologated. -/
  | restructuringPlan
  | insolvencyDeclared
  | liquidation
  deriving DecidableEq, Repr

/-- Whether enforcement of valid financial collateral can be stopped. [RDL:2005:5 art. 15] «Los acuerdos de garantía financiera no se verán limitados, restringidos o afectados en cualquier forma por la apertura de un procedimiento concursal o de liquidación
    administrativa, y podrán ejecutarse, inmediatamente, de forma separada, de acuerdo con lo pactado entre las partes y lo previsto en esta sección.»
    [RDLEG:2020:1 art. 603] «La comunicación no impedirá la ejecución de la garantía financiera sujeta al Real Decreto-ley 5/2005»
    [RDL:2005:5 art. 2] Not against measures of bank resolution: «no serán de aplicación en los supuestos en que se impida o limite la ejecución de los acuerdos sobre garantías financieras o se limite la eficacia de los acuerdos sobre activos
    pignorados, los acuerdos de liquidación por compensación o los acuerdos de compensación» «Las disposiciones del presente
    Capítulo se entenderán sin perjuicio de la normativa aplicable sobre crédito al consumo» -/
def enforcementStopped (_ : Stage) (bankResolutionMeasure : Bool) : Bool := bankResolutionMeasure

/-- A close-out clause tied to insolvency is valid here and void in other contracts.
    [RDL:2005:5 art. 16] «no podrá verse limitada, restringida o afectada en cualquier forma por la apertura de un procedimiento concursal o de liquidación administrativa.»
    [RDLEG:2020:1 art. 599] «La comunicación no afectará a la facultad de vencimiento anticipado, resolución o terminación de los acuerdos de compensación contractual sujetos al Real Decreto-ley 5/2005» «En ningún caso se podrán vencer anticipadamente,
    resolver o terminar los contratos de suministro de bienes, servicios o energía necesarios para la continuidad de la actividad empresarial o profesional del deudor, a menos que tales contratos se hubieran negociado en mercados organizados de modo que
    puedan ser sustituidos en cualquier momento por su valor de mercado.»
    [RDLEG:2020:1 art. 619] The same for plans: «Lo previsto en el artículo anterior no será aplicable a los acuerdos de compensación contractual sujetos al Real Decreto-ley 5/2005» «En ningún caso quedará afectada por un plan de reestructuración la garantía
    financiera» «a menos que tales contratos se hubieran negociado en mercados organizados». `necessarySupply`: a supply contract needed for the business and not traded on an organised market. -/
def closeOutValid (nettingUnderTheAct necessarySupply : Bool) (s : Stage) : Bool :=
  nettingUnderTheAct && !(necessarySupply && (s == .negotiationNotice || s == .restructuringPlan))

theorem close_out_is_the_exception :
    closeOutValid true false .insolvencyDeclared = true ∧ Insolvency.clauseVoid .declaration false = true := by decide

/-- Netting: only the balance goes into the insolvency. A positive number is owed to the solvent party.
    [RDL:2005:5 art. 5] «las partes sólo tendrán derecho a exigirse el saldo neto del producto de la liquidación de dichas operaciones.»
    [RDL:2005:5 art. 16] «se incluirá como crédito o deuda de la parte incursa en dichas situaciones exclusivamente el importe neto de la operación u operaciones financieras amparadas en el acuerdo» -/
def netClaim (operations : List EuroCents) : EuroCents := operations.sum

theorem netting_order_irrelevant (a b : List EuroCents) : netClaim (a ++ b) = netClaim (b ++ a) := by
  simp only [netClaim, List.sum_append]; exact Int.add_comm _ _

/-- What the solvent party would claim without netting, while it must pay its own debts in full. -/
def grossClaim (operations : List EuroCents) : EuroCents := (operations.map fun x => max x 0).sum

/-- Netting never lets a creditor claim more. -/
theorem net_le_gross (l : List EuroCents) : netClaim l ≤ grossClaim l := by
  unfold netClaim grossClaim
  induction l with
  | nil => decide
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, EuroCents] at *
    omega

inductive Cause where
  /-- The insolvency itself or a breach before the declaration. -/
  | insolvencyOrEarlierBreach
  /-- Another breach of the insolvent party after the declaration. -/
  | laterBreach
  deriving DecidableEq, Repr

/-- Class of the net balance. [RDL:2005:5 art. 16] «si el acuerdo fuese resuelto con posterioridad a la declaración de concurso y se alegara como causa de resolución dicha situación o el incumplimiento del concursado previo a dicha declaración, el importe neto calculado
    conforme a las reglas establecidas en el acuerdo de compensación contractual se incluirá en el concurso como crédito concursal.» «se satisfará con cargo a la masa.» -/
def Cause.balanceClass : Cause → ClaimClass
  | .insolvencyOrEarlierBreach => .insolvencyClaim
  | .laterBreach => .againstEstate

/-- The special law keeps the line of the general one between earlier and later breach. -/
theorem same_line_as_general_law :
    Cause.insolvencyOrEarlierBreach.balanceClass = Insolvency.claimAfterTermination true ∧ Cause.laterBreach.balanceClass = Insolvency.claimAfterTermination false := by
  decide

inductive Target where
  | collateral | netting
  deriving DecidableEq, Repr

/-- Whether the administrator can have the agreement rescinded; creditors cannot sue in his stead.
    [RDL:2005:5 art. 15] «sólo podrán rescindirse o impugnarse al amparo de lo previsto en el artículo 71 de la Ley 22/2003, de 9 de julio, Concursal, por la administración concursal, que tendrá que demostrar que se han realizado en fraude de acreedores.»
    [RDL:2005:5 art. 16] «no podrán ser objeto de las acciones de reintegración que regula el artículo 71 de la Ley 22/2003, de 9 de julio, Concursal, salvo mediante acción ejercitada por la administración concursal en la que se demuestre perjuicio en dicha contratación.»
    The provisions of the act of 2003 are now art. 226 and following of the Insolvency Act. -/
def rescindable (t : Target) (byAdministrator inPeriod fraudProven detrimentProven : Bool) : Bool :=
  byAdministrator && inPeriod && match t with
    | .collateral => fraudProven
    | .netting => detrimentProven

/-- FINDING: security weighs less heavily than the debt it secures. The netting agreement falls when the administrator proves detriment, the collateral given under it only when he proves fraud. -/
theorem collateral_safer_than_netting :
    rescindable .netting true true false true = true ∧ rescindable .collateral true true false true = false := by decide

/-- Collateral provided on the day of the declaration but after it. [RDL:2005:5 art. 15] «la garantía será jurídicamente ejecutable y vinculante para terceros en el caso de que el beneficiario pueda probar que no tenía conocimiento, ni debía tenerlo, de la apertura de
    tal procedimiento.» On a later day the article gives no protection. -/
def validAfterOpening (sameDay ignoranceProven : Bool) : Bool := sameDay && ignoranceProven

end SpanishLaw.Business.FinancialGuarantees
