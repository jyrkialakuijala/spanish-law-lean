import SpanishLaw.Public.JudicialSale
import SpanishLaw.Core.OpenTexture

/-!
# Mortgage foreclosure in court

The special procedure against mortgaged or pledged goods: when it is open, the demand, the few defences, release of the home, what the price pays, and the limits of October 2026 on purchases
by funds and large holders. The auction itself is in `JudicialSale`. Early maturity of the loans of natural persons is in `Civil.MortgageCredit`, the rest of the debt and the costs cap in
`Civil.MortgageDebtors`, the notarial sale in `Civil.Mortgage`.

COVERS L:2000:1 681-698
COVERS RDL:2026:29 1, 5
LEFT OUT RDL:2026:29 5: payment by the administration in evictions for rent, in `Eviction`
LEFT OUT L:2000:1 681: ships
LEFT OUT L:2000:1 683, 687-689: change of the address, deposit of vehicles, certificate of the registry, notices
LEFT OUT L:2000:1 684: ships, movables and pledges
LEFT OUT L:2000:1 685: other papers with the claim; claim for the rest against sureties
LEFT OUT L:2000:1 686: how the demand is served
LEFT OUT L:2000:1 690: administration by several creditors, accounts
LEFT OUT L:2000:1 691: auctions of businesses; insolvency
LEFT OUT L:2000:1 692: rest retained for another enforcement
LEFT OUT L:2000:1 694, 696: sale of pledged goods; claims of owners
LEFT OUT L:2000:1 698: court for the other claims; security against the retention
LEFT OUT RDL:2026:29 1: deeds made before; assessment of the market value
-/

namespace SpanishLaw.Public.Foreclosure

open SpanishLaw.Core

/-! ## When the procedure is open -/

/-- [L:2000:1 art. 682] «sólo serán aplicables cuando la ejecución se dirija exclusivamente contra bienes pignorados o hipotecados en garantía de la deuda por la que se proceda» «Que en la escritura de constitución de la hipoteca se determine el
    precio en que los interesados tasan la finca o bien hipotecado, para que sirva de tipo en la subasta, que no podrá ser inferior, en ningún caso, al 75 por cien del valor señalado en la tasación que, en su caso, se hubiere realizado» «Que, en
    la misma escritura, conste un domicilio, que fijará el deudor, para la práctica de los requerimientos y de las notificaciones» -/
structure MortgageDeed where
  auctionPrice : Option NatCents
  /-- Value of the official appraisal, if there was one. -/
  appraisal : Option NatCents
  addressForNotices : Bool
  deriving DecidableEq, Repr

def specialProcedureOpen (d : MortgageDeed) (onlyMortgagedGoods : Bool) : Bool :=
  onlyMortgagedGoods && d.addressForNotices && (match d.auctionPrice, d.appraisal with
    | none, _ => false
    | some _, none => true
    | some p, some a => JudicialSale.atLeast 75 p a)

/-- Without a price in the deed the creditor still has the ordinary enforcement, with an appraisal. -/
theorem price_needed (d : MortgageDeed) (o : Bool) (h : d.auctionPrice = none) : specialProcedureOpen d o = false := by
  simp [specialProcedureOpen, h]

theorem seventy_five_per_cent :
    specialProcedureOpen ⟨some (euros 150000), some (euros 200000), true⟩ true = true ∧
    specialProcedureOpen ⟨some (euros 149999), some (euros 200000), true⟩ true = false := by decide

/-- What a claim on mortgaged real estate must state, in the wording of 8 October 2026: whether it is the habitual dwelling of the debtor, whether the creditor is a large holder of dwellings, and if he
    says no, a certificate of the registry. The act does not say what follows if it is missing.
    In 2025 the Constitutional Court annulled a part of the wording of 2023, which asked large holders for proof of the vulnerability of the debtor; it is not in the text of 2026.
    [L:2000:1 art. 685] «deberá indicarse si el inmueble objeto de esta constituye la vivienda habitual del deudor, así como si concurre en la parte ejecutante la condición de gran tenedora de vivienda»
    «En el caso de indicarse que no se tiene la condición de gran tenedor, a efectos de corroborar tal extremo, se deberá adjuntar a la demanda certificación del Registro de la Propiedad» -/
def claimStatesAll (saysIfHome : Bool) (saysLargeHolder : Option Bool) (registryCertificate : Bool) : Bool :=
  saysIfHome && (match saysLargeHolder with
    | none => false
    | some true => true
    | some false => registryCertificate)

/-- The court of the land, whatever the parties agreed. [L:2000:1 art. 684] «el Juzgado de Primera Instancia del lugar en que radique la finca» «sin que sean aplicables en este caso las normas sobre sumisión expresa o tácita contenidas en la presente Ley» -/
def clauseOnCourtWorks (land : Bool) : Bool := !land

/-- Arrears that open the procedure for a debt in instalments. For the loans of natural persons on a home the whole debt falls due only under Ley 5/2019.
    [L:2000:1 art. 693] «si vencieren al menos tres plazos mensuales sin cumplir el deudor su obligación de pago o un número de cuotas tal que suponga que el deudor ha incumplido su obligación por un plazo al menos equivalente a tres meses»
    «Podrá reclamarse la totalidad de lo adeudado por capital y por intereses en los términos en los que así se hubiese convenido en la escritura de constitución y consten en el asiento respectivo.» «se estará a lo que prescriben el artículo 24 de la Ley
    5/2019» -/
def arrearsOpen (unpaidInstalments monthsPerInstalment : Nat) : Bool := decide (3 ≤ unpaidInstalments * monthsPerInstalment)

/-- Three monthly instalments, or one quarterly one. -/
theorem three_months : arrearsOpen 2 1 = false ∧ arrearsOpen 3 1 = true ∧ arrearsOpen 1 3 = true := by decide

/-- Source that decides whether the whole loan can be called in. -/
inductive Acceleration where
  | mortgageCreditAct
  | clauseInDeedAndRegistry
  | onlyOverdueInstalments
  deriving DecidableEq, Repr

def acceleration (naturalPerson dwellingMortgagedOrBought clauseRegistered : Bool) : Acceleration :=
  if naturalPerson && dwellingMortgagedOrBought then .mortgageCreditAct
  else if clauseRegistered then .clauseInDeedAndRegistry else .onlyOverdueInstalments

/-- A company cannot call on the act on mortgage credit, even for a dwelling. -/
theorem company_follows_deed (h : Bool) : acceleration false h true = .clauseInDeedAndRegistry := by cases h <;> rfl

/-! ## Demand and days -/

/-- Last of the twenty court days after the demand for payment and the notices; the auction can be called from the next day on.
    [L:2000:1 art. 691] «transcurridos veinte días desde que tuvieron lugar el requerimiento de pago y las notificaciones antes expresadas» [L:2000:1 art. 686] «en el domicilio que resulte vigente en el Registro» «no se practicará el requerimiento a que se refiere
    el apartado anterior cuando se acredite haberse efectuado extrajudicialmente» «No obstante lo anterior, será válido el requerimiento o la notificación realizada fuera del domicilio que conste en el Registro de la Propiedad siempre que se haga en la persona del
    destinatario» -/
def auctionAfter (p : Place) (demand : Date) : Date := courtDaysExpiry p false demand 20

/-- Interim administration for the creditor: from ten days after the demand, for two years on land and one on movables as a rule.
    [L:2000:1 art. 690] «Transcurrido el término de diez días desde el requerimiento de pago» «no excederá, como norma general, de dos años, si la hipoteca fuera inmobiliaria, y de un año, si fuera mobiliaria o naval» -/
def administrationEnds (start : Date) (land : Bool) : Date := civilExpiry start (.years (if land then 2 else 1))

/-! ## Defences -/

/-- [L:2000:1 art. 695] «sólo se admitirá la oposición del ejecutado cuando se funde en las siguientes causas» «Extinción de la garantía o de la obligación garantizada, siempre que se presente certificación del Registro expresiva de la cancelación de la
    hipoteca o, en su caso, de la prenda sin desplazamiento, o escritura pública de carta de pago o de cancelación de la garantía.» «Error en la determinación de la cantidad exigible, cuando la deuda garantizada sea el saldo que arroje el cierre de una cuenta
    entre ejecutante y ejecutado. El ejecutado deberá acompañar su ejemplar de la libreta en la que consten los asientos de la cuenta» «el ejecutado deberá expresar con la debida precisión los puntos en que
    discrepe de la liquidación efectuada por la entidad» «lo que habrá de acreditarse mediante la correspondiente certificación registral» «El carácter abusivo de una cláusula contractual que constituya el fundamento de la ejecución o que hubiese determinado la cantidad exigible.» -/
inductive Defence where
  | extinguished (registryCertificateOrPublicDeed : Bool)
  /-- `shown`: the debtor joins his own booklet with another balance, or for the current accounts of credit institutions says exactly where he disagrees. -/
  | wrongSum (balanceOfAccount shown : Bool)
  | earlierChargeOnMovables (registryCertificate : Bool)
  | unfairTerm (basisOrSum : Bool)
  /-- Payment shown by receipts or bank papers, limitation, nullity of the loan, and all others. -/
  | anythingElse
  deriving DecidableEq, Repr

def Defence.heard : Defence → Bool
  | .extinguished paper => paper
  | .wrongSum account shown => account && shown
  | .earlierChargeOnMovables certificate => certificate
  | .unfairTerm b => b
  | .anythingElse => false

inductive Decision where
  | caseEnds
  | sumCorrected
  | goesOnWithoutTerm
  deriving DecidableEq, Repr

/-- What a defence that succeeds brings. All those that are heard stop the enforcement until they are decided.
    [L:2000:1 art. 695] «suspenderá la ejecución y convocará a las partes a una comparecencia» «se acordará el sobreseimiento de la ejecución cuando la cláusula contractual fundamente la ejecución. En otro caso, se continuará la ejecución con la inaplicación de
    la cláusula abusiva.» -/
def onSuccess (termIsBasis : Bool) : Defence → Decision
  | .wrongSum _ _ => .sumCorrected
  | .unfairTerm _ => if termIsBasis then .caseEnds else .goesOnWithoutTerm
  | _ => .caseEnds

/-- Which decisions can be appealed. [L:2000:1 art. 695] «Contra el auto que ordene el sobreseimiento de la ejecución, la inaplicación de una cláusula abusiva o la desestimación de la oposición por la causa prevista en el apartado 1.4.º anterior, podrá interponerse
    recurso de apelación. Fuera de estos casos» -/
def appealable (d : Defence) (succeeded termIsBasis : Bool) : Bool := match d with
  | .unfairTerm _ => true
  | _ => succeeded && decide (onSuccess termIsBasis d = .caseEnds)

/-- FINDING: a debtor who has paid, and can prove it only by the bank's receipts, cannot stop the sale of his house; he must sue apart, and that suit does not stay it. In the enforcement of an ordinary deed the same paper stops everything. If the creditor loses on
    the extinction of the debt he may appeal, if the debtor loses he may not.
    [L:2000:1 art. 698] «se ventilarán en el juicio que corresponda, sin producir nunca el efecto de suspender ni entorpecer el procedimiento»
    [L:2000:1 art. 697] «sólo se suspenderán por prejudicialidad penal» «Fuera de los casos a que se refieren los dos artículos anteriores»
    [L:2000:1 art. 557] «Pago, que pueda acreditar documentalmente.» -/
theorem receipt_does_not_stop_the_sale :
    (Defence.extinguished false).heard = false ∧ Defence.anythingElse.heard = false ∧
    appealable (.extinguished true) true false = true ∧ appealable (.extinguished true) false false = false := by decide

/-- In that other suit the price can be kept back. [L:2000:1 art. 698] «con retención del todo o de una parte de la cantidad que, por el procedimiento que se regula en este capítulo, deba entregarse al acreedor» -/
def priceRetained (reasonsSufficient : Finding) (solventOrSecurity : Bool) : Option Bool :=
  if solventOrSecurity then reasonsSufficient.decide true false else some false

/-! ## Release of the home -/

/-- Whether the arrears alone save the home. Another thing is released only if the creditor agreed that the debtor be told so. The three years
    between two releases hold for both. The costs, reckoned on the arrears paid, must be paid too before the release is decreed.
    [L:2000:1 art. 693] «Si el bien hipotecado fuese la vivienda habitual, el deudor podrá, aun sin el consentimiento del acreedor, liberar el bien mediante la consignación de las cantidades expresadas en el párrafo anterior.» «antes de que se cierre la subasta»
    «siempre que, al menos, medien tres años entre la fecha de la liberación y la del requerimiento de pago judicial o extrajudicial efectuada por el acreedor» «sin perjuicio de que la ejecución se despache por la totalidad de la deuda» «se tasarán las costas, que se calcularán sobre la cuantía de las cuotas atrasadas abonadas» -/
structure Release where
  home : Bool
  creditorAgrees : Bool
  auctionClosed : Bool
  /-- What was due when the claim was filed, with the instalments unpaid since then and default interest. -/
  arrearsWithInterest : NatCents
  paidIn : NatCents
  lastRelease : Option Date
  demand : Date
  deriving DecidableEq, Repr

def Release.works (r : Release) : Bool :=
  !r.auctionClosed && decide (r.arrearsWithInterest ≤ r.paidIn) && (r.creditorAgrees || r.home) && (match r.lastRelease with
    | none => true
    | some d => decide (d.addYears 3 ≤ r.demand))

/-- The loan was called in as a whole, but a few instalments bring it back: 4 000 euros of arrears instead of the 150 000 of the debt. Not again within three years. -/
theorem home_released :
    (Release.works ⟨true, false, false, euros 4000, euros 4000, none, ⟨2026, 3, 1⟩⟩) = true ∧
    (Release.works ⟨true, false, false, euros 4000, euros 4000, some ⟨2024, 6, 1⟩, ⟨2026, 3, 1⟩⟩) = false ∧
    (Release.works ⟨false, false, false, euros 4000, euros 4000, none, ⟨2026, 3, 1⟩⟩) = false ∧
    (Release.works ⟨false, true, false, euros 4000, euros 4000, some ⟨2024, 6, 1⟩, ⟨2026, 3, 1⟩⟩) = false := by decide

/-! ## What the price pays -/

/-- The parts of the price: to the creditor within the cover of the mortgage, to later creditors, more to the creditor if the owner is the debtor himself, the rest to the owner.
    [L:2000:1 art. 692] «sin que lo entregado al acreedor por cada uno de estos conceptos exceda del límite de la respectiva cobertura hipotecaria; el exceso, si lo hubiere, se depositará a disposición de los titulares de derechos posteriores inscritos o anotados sobre
    el bien hipotecado. Satisfechos, en su caso, los acreedores posteriores, se entregará el remanente al propietario» «No obstante lo dispuesto en el párrafo anterior, cuando el propietario del bien hipotecado fuera el propio deudor» «siempre que el deudor no se
    encuentre en situación de suspensión de pagos, concurso o quiebra» -/
structure Shares where
  creditorWithinCover : NatCents
  laterCreditors : NatCents
  creditorBeyondCover : NatCents
  owner : NatCents
  deriving DecidableEq, Repr

/-- `cover` is taken for the whole claim here; the act sets it for principal, interest and costs apart. -/
def shares (price owed cover later : NatCents) (ownerIsDebtor debtorInsolvent : Bool) : Shares :=
  let a := min price (min owed cover)
  let b := min (price - a) later
  let c := if ownerIsDebtor && !debtorInsolvent then min (price - a - b) (owed - a) else 0
  ⟨a, b, c, price - a - b - c⟩

theorem all_is_given_out (p o c l : NatCents) (d i : Bool) :
    (shares p o c l d i).creditorWithinCover + (shares p o c l d i).laterCreditors + (shares p o c l d i).creditorBeyondCover + (shares p o c l d i).owner = p := by
  simp only [shares, NatCents] at *
  split <;> omega

/-- Who gave his land for the debt of another answers only up to the cover. -/
theorem third_party_owner_keeps_rest (p o c l : NatCents) (i : Bool) : (shares p o c l false i).creditorBeyondCover = 0 := by simp [shares]

theorem shares_example :
    shares (euros 200000) (euros 150000) (euros 120000) (euros 50000) true false = ⟨euros 120000, euros 50000, euros 30000, 0⟩ ∧
    shares (euros 200000) (euros 150000) (euros 120000) (euros 50000) false false = ⟨euros 120000, euros 50000, 0, euros 30000⟩ := by decide

/-! ## Purchases by funds and large holders until 2030 -/

structure Purchase where
  day : Date
  /-- An entity that buys land or unpaid loans well under their value, a legal person that is a large holder, or its group. -/
  limitedBuyer : Bool
  dwelling : Bool
  price : NatCents
  marketValue : NatCents
  /-- Destined to affordable renting, care homes, vulnerable groups or victims of violence. -/
  socialPurpose : Bool
  /-- A public body for social housing. -/
  publicHousingBody : Bool
  /-- Out of an enforcement in court. -/
  fromCourtSale : Bool
  /-- The buyer, or in a court sale who enforces, has joined the code of good practice and complies. -/
  codeJoined : Bool
  /-- The code has been approved and is in force. -/
  codeInForce : Bool
  deriving DecidableEq, Repr

/-- Whether the purchase is stopped by the limit. For a court sale the exemption goes with the code, for both kinds of court enforcement that the sentence names, as the last
    paragraph of the article confirms. The price is all that the buyer pays or takes over, charges that stay included. The article does not say what a purchase against the limit is worth.
    [RDL:2026:29 art. 1] «Desde la entrada en vigor de este real decreto-ley y hasta el 31 de diciembre de 2030» «tendrá limitada la adquisición de una vivienda, a título gratuito o a título oneroso por un valor de contraprestación inferior al setenta por ciento de su
    valor de mercado» «La limitación del apartado anterior no resultará de aplicación cuando la transmisión se produzca con las siguientes finalidades» «cuando las entidades compradoras acrediten su adhesión y cumplimiento del Código de Buenas Prácticas» «Esta condición se
    entenderá cumplida por entes públicos territoriales» «que deriven de procedimientos de ejecución tramitados ante los órganos jurisdiccionales de conformidad con lo establecido en la legislación procesal o de procedimientos de ejecución hipotecaria cuando la entidad
    que inste la ejecución acredite su adhesión y cumplimiento del Código de Buenas Prácticas» «Las excepciones previstas en el apartado 2.e) y 4 no serán de aplicación hasta la aprobación y entrada en vigor del referido Código de Buenas Prácticas y únicamente podrán
    ser invocadas por las entidades que acrediten su adhesión y efectivo cumplimiento.»
    «Se entenderá por contraprestación total efectiva la suma de todas las cantidades, deudas asumidas, prestaciones accesorias y ventajas patrimoniales satisfechas o comprometidas» -/
def barred (p : Purchase) : Bool :=
  p.limitedBuyer && p.dwelling && decide (⟨2026, 10, 8⟩ ≤ p.day) && decide (p.day ≤ ⟨2030, 12, 31⟩) && !JudicialSale.atLeast 70 p.price p.marketValue &&
  !p.socialPurpose && !(p.codeInForce && (p.codeJoined || p.publicHousingBody))

/-- FINDING: the act on civil procedure and the decree-law collide, where the value of the auction is also the market value and no earlier charge stays. A fund that forecloses a home and is owed 60 % of its value takes it at that price by art. 670; under the decree-law its purchase of a dwelling is limited to prices from 70 % of the market value, and the exemption for court
    sales sleeps until a code of good practice is approved. -/
theorem fund_cannot_take_what_art_670_gives (joined : Bool) :
    JudicialSale.finalHome (euros 1) (euros 200000) (euros 120000) true = .awardedAt (euros 120000) ∧
    barred ⟨⟨2026, 12, 1⟩, true, true, euros 120000, euros 200000, false, false, true, joined, false⟩ = true := by
  cases joined <;> decide

/-- Whether the eviction of a vulnerable person whose home such a buyer got under the exemption waits until the end of 2030.
    [RDL:2026:29 art. 1] «quedará suspendido hasta el 31 de diciembre de 2030 cualquier lanzamiento que afecte a dicha vivienda» «una vivienda que constituya la vivienda habitual de una persona en situación de vulnerabilidad y que carezca de alternativa habitacional» -/
def evictionStayed (boughtUnder70ByException vulnerable noOtherHome : Bool) (today : Date) : Bool :=
  boughtUnder70ByException && vulnerable && noOtherHome && decide (today ≤ ⟨2030, 12, 31⟩)

end SpanishLaw.Public.Foreclosure
