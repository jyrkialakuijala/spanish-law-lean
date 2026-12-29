import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Who has to pay the tax debt of another: joint and subsidiary liability, successors

Directors, buyers of a business, clients of contractors, partners of a dissolved company, heirs.

COVERS L:2003:58 35, 39-43, 174-176, 182, 188
LEFT OUT L:2003:58 35: pars. 2 to 6, list of the persons who owe tax duties; par. 7 is used
LEFT OUT L:2003:58 39: pars. 2 and 3: assessments after the death and estates without an accepting heir
LEFT OUT L:2003:58 40: par. 4, foundations and entities without personality
LEFT OUT L:2003:58 41: par. 3 on surcharges after the voluntary period of the person liable
LEFT OUT L:2003:58 188: the reductions of the infringer himself, which are in `TaxPenalties`
LEFT OUT L:2003:58 43: par. 1 e), customs agents; par. 1 f), how the certificate is asked for with the yearly return
LEFT OUT L:2003:58 174: pars. 1 to 3, organ and hearing
-/

namespace SpanishLaw.Tax.TaxLiability

open SpanishLaw.Core

/-! ## The cases -/

inductive Kind where
  /-- *responsable solidario* -/
  | joint
  /-- *responsable subsidiario* -/
  | subsidiary
  deriving DecidableEq, Repr

/-- Cases in which a person answers for the tax debt of another. What each asks for (fault, control, abuse) must be found; the quotations are
    at the definitions. -/
inductive Case where
  /-- Causes an infringement or actively helps in it, art. 42.1 a). -/
  | causesInfringement
  /-- Member of an entity without personality, art. 42.1 b). -/
  | memberOfEntity
  /-- Takes over a business, art. 42.1 c). -/
  | takesOverBusiness
  /-- Hides or transfers goods to thwart collection, or helps, art. 42.2 a). -/
  | hidesAssets
  /-- Does not carry out a seizure order, by fault, art. 42.2 b). -/
  | ignoresSeizure
  /-- Knowing of the seizure or security, helps to remove the goods, art. 42.2 c). -/
  | removesSeizedGoods
  /-- Depositary who, notified of the seizure, lets the goods go, art. 42.2 d). -/
  | depositary
  /-- Director of a legal person that committed infringements, art. 43.1 a). -/
  | directorInfringement
  /-- Director of a legal person that ceased its activity, art. 43.1 b). -/
  | directorCessation
  /-- Insolvency administrator or liquidator, for debts from before, art. 43.1 c). -/
  | liquidator
  /-- Buyer of goods bound by law to the payment, art. 43.1 d). -/
  | buyerOfBoundGoods
  /-- Client of a contractor or subcontractor, art. 43.1 f). -/
  | clientOfContractor
  /-- Controls a company created or used abusively to escape liability, art. 43.1 g). -/
  | controller
  /-- Company controlled by the debtor and used for that purpose, art. 43.1 h). -/
  | controlledCompany
  /-- Director whose company repeatedly files without paying, art. 43.2. -/
  | directorRepeatedNonPayment
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 41] «Salvo precepto legal expreso en contrario, la responsabilidad será siempre subsidiaria.»
    [L:2003:58 art. 42] «Serán responsables solidarios de la deuda tributaria las siguientes personas o entidades: a) Las que sean causantes o colaboren
    activamente en la realización de una infracción tributaria. Su responsabilidad también se extenderá a la sanción. b) Sin perjuicio de lo
    dispuesto en el párrafo a) anterior, los partícipes o cotitulares de las entidades a que se refiere el apartado 4 del artículo 35 de esta ley, en
    proporción a sus respectivas participaciones»
    [L:2003:58 art. 43] «Serán responsables subsidiarios de la deuda tributaria las siguientes personas o entidades» -/
def Case.kind : Case → Kind
  | .causesInfringement | .memberOfEntity | .takesOverBusiness | .hidesAssets | .ignoresSeizure | .removesSeizedGoods | .depositary => .joint
  | _ => .subsidiary

/-- Whether the liability reaches penalties. For the buyer of a business see `successorOwes`: only without a certificate, or as listed there.
    [L:2003:58 art. 41] «La responsabilidad no alcanzará a las sanciones, salvo las excepciones que en esta u otra ley se establezcan.»
    [L:2003:58 art. 182] «Responderán solidariamente del pago de las sanciones tributarias, derivadas o no de una deuda tributaria, las personas o entidades que
    se encuentren en los supuestos de los párrafos a) y c) del apartado 1 y en los del apartado 2 del artículo 42 de esta Ley, en los términos
    establecidos en dicho artículo.» «Responderán subsidiariamente del pago de las sanciones tributarias las personas o entidades que se
    encuentren en los supuestos de los párrafos a), g) y h) del apartado 1 del artículo 43 de esta Ley» -/
def Case.reachesPenalties : Case → Bool
  | .causesInfringement | .takesOverBusiness | .hidesAssets | .ignoresSeizure | .removesSeizedGoods | .depositary => true
  | .directorInfringement | .controller | .controlledCompany => true
  | _ => false

/-- Liability up to the value of the goods that could have been seized; it includes surcharge and interest of enforcement.
    [L:2003:58 art. 42] «También serán responsables solidarios del pago de la deuda tributaria pendiente y, en su caso, del de las sanciones tributarias,
    incluidos el recargo y el interés de demora del período ejecutivo, cuando procedan, hasta el importe del valor de los bienes o derechos que
    se hubieran podido embargar o enajenar por la Administración tributaria, las siguientes personas o entidades: a) Las que sean causantes o
    colaboren en la ocultación o transmisión de bienes o derechos del obligado al pago con la finalidad de impedir la actuación de la
    Administración tributaria. b) Las que, por culpa o negligencia, incumplan las órdenes de embargo.»
    [L:2003:58 art. 41] «Salvo lo dispuesto en el apartado 2 del artículo 42 de esta Ley, la responsabilidad alcanzará a la totalidad de la deuda tributaria exigida en
    período voluntario.» -/
def Case.limitedToGoods : Case → Bool
  | .hidesAssets | .ignoresSeizure | .removesSeizedGoods | .depositary => true
  | _ => false

def obstructionOwes (debtWithSurcharges goodsThatCouldBeSeized : NatCents) : NatCents := min debtWithSurcharges goodsThatCouldBeSeized

/-- Whoever is liable only up to the value of goods is so jointly and for penalties too. -/
theorem limited_cases_are_the_hard_ones (c : Case) (h : c.limitedToGoods = true) : c.kind = .joint ∧ c.reachesPenalties = true := by
  cases c <;> simp_all [Case.limitedToGoods, Case.kind, Case.reachesPenalties]

/-- Whether payment can be demanded: always an act that declares the liability after a hearing, for a subsidiary liability also the declared
    insolvency (*fallido*) of the main debtor and of those jointly liable.
    [L:2003:58 art. 41] «Salvo que una norma con rango de ley disponga otra cosa, la derivación de la acción administrativa para exigir el pago de la deuda
    tributaria a los responsables requerirá un acto administrativo en el que, previa audiencia al interesado, se declare la responsabilidad y se
    determine su alcance y extensión» «La derivación de la acción administrativa a los responsables subsidiarios requerirá la previa
    declaración de fallido del deudor principal y de los responsables solidarios.»
    [L:2003:58 art. 176] «Una vez declarados fallidos el deudor principal y, en su caso, los responsables solidarios, la Administración tributaria
    dictará acto de declaración de responsabilidad, que se notificará al responsable subsidiario.»
    [L:2003:58 art. 175] «b) En los demás casos, una vez transcurrido el período voluntario de pago original de la deuda que se deriva, el órgano competente
    dictará acto de declaración de responsabilidad que se notificará al responsable.» If nobody is jointly liable, `jointOnesInsolvent` is `true`. -/
def demandable (k : Kind) (declaredAfterHearing voluntaryPeriodOver mainDebtorInsolvent jointOnesInsolvent : Bool) : Bool :=
  declaredAfterHearing && voluntaryPeriodOver && (k == .joint || (mainDebtorInsolvent && jointOnesInsolvent))

theorem subsidiary_is_harder (a b c d : Bool) (h : demandable .subsidiary a b c d = true) : demandable .joint a b c d = true := by
  revert a b c d; decide

/-- What the person liable can dispute. In the cases of art. 42.2 the assessments themselves are out of reach.
    [L:2003:58 art. 174] «En el recurso o reclamación contra el acuerdo de derivación de responsabilidad podrá impugnarse el presupuesto de hecho habilitante y las
    liquidaciones a las que alcanza dicho presupuesto» «No obstante, en los supuestos previstos en el apartado 2 del artículo 42 de esta Ley no
    podrán impugnarse las liquidaciones a las que alcanza dicho presupuesto, sino el alcance global de la responsabilidad.» Whoever paid
    can claim the money back: [L:2003:58 art. 41] «Los responsables tienen derecho de reembolso frente al deudor principal en los términos
    previstos en la legislación civil.» -/
def Case.canDisputeAssessment (c : Case) : Bool := !c.limitedToGoods

/-- What a person liable for a penalty pays of it. `full`: the penalty before any reduction. The debtor's own reduction for agreement is not passed on; the person liable is offered
    one of his own (30 per cent), and that for payment in time without appeal (40 per cent of the rest). None of it holds in the cases of art. 42.2.
    `agreed`, `paidInTime`: by the person liable. `appealed`: against the declaration of liability, on the ground of the derivation or of the assessments; it takes both away.
    [L:2003:58 art. 41] «cuando el deudor principal hubiera tenido derecho a la reducción prevista en el artículo 188.1.b) de esta Ley, la deuda derivada será el importe que proceda sin
    aplicar la reducción correspondiente, en su caso, al deudor principal y se dará trámite de conformidad al responsable en la propuesta de declaración de responsabilidad.»
    «La reducción obtenida por el responsable se le exigirá sin más trámite en el caso de que presente cualquier recurso o reclamación frente al acuerdo de declaración de
    responsabilidad, fundado en la procedencia de la derivación o en las liquidaciones derivadas. A los responsables de la deuda tributaria les será de aplicación la
    reducción prevista en el artículo 188.3 de esta Ley. Las reducciones previstas en este apartado no serán aplicables a los supuestos de responsabilidad por el pago de
    deudas del artículo 42.2 de esta Ley.» [L:2003:58 art. 188] «Un 30 por ciento en los supuestos de conformidad.» «se reducirá en el 40 por ciento» -/
def penaltyOfLiable (c : Case) (full : NatCents) (agreementOffered agreed paidInTime appealed : Bool) : NatCents :=
  if !c.reachesPenalties then 0
  else if c.limitedToGoods || appealed then full
  else
    let afterAgreement := if agreementOffered && agreed then full - applyBpsFloor full 3000 else full
    if paidInTime then afterAgreement - applyBpsFloor afterAgreement 4000 else afterAgreement

/-- A director who agrees and pays in time owes 42 per cent of the penalty; whoever hid the assets of the debtor owes it whole. -/
theorem director_and_hider :
    penaltyOfLiable .directorInfringement (euros 10000) true true true false = euros 4200 ∧
    penaltyOfLiable .directorInfringement (euros 10000) true true true true = euros 10000 ∧
    penaltyOfLiable .hidesAssets (euros 10000) true true true false = euros 10000 ∧
    penaltyOfLiable .directorCessation (euros 10000) true false false false = 0 := by decide

/-- Several persons who realise the same taxable event owe the whole each, unless a law says otherwise.
    [L:2003:58 art. 35] «La concurrencia de varios obligados tributarios en un mismo presupuesto de una obligación determinará que queden solidariamente
    obligados frente a la Administración tributaria al cumplimiento de todas las prestaciones, salvo que por ley se disponga expresamente otra
    cosa.» An assessment to one of them is split only on request: «quien vendrá obligado a satisfacerlas si no solicita su división» -/
def coDebtorOwes (tax : NatCents) (shareBps : BasisPoints) (lawSplits divisionGranted : Bool) : NatCents :=
  if lawSplits || divisionGranted then applyBpsFloor tax shareBps else tax

/-! ## Directors -/

/-- Director of a legal person that committed infringements. One of the three forms of conduct is needed.
    [L:2003:58 art. 43] «los administradores de hecho o de derecho de las personas jurídicas que, habiendo éstas cometido infracciones tributarias, no hubiesen
    realizado los actos necesarios que sean de su incumbencia para el cumplimiento de las obligaciones y deberes tributarios, hubiesen
    consentido el incumplimiento por quienes de ellos dependan o hubiesen adoptado acuerdos que posibilitasen las infracciones. Su
    responsabilidad también se extenderá a las sanciones.» -/
def directorForInfringement (companyInfringed omittedNecessaryActs consented decisionsMadeItPossible : Bool) : Bool :=
  companyInfringed && (omittedNecessaryActs || consented || decisionsMadeItPossible)

/-- Director of a legal person that ceased its activity: no infringement is needed.
    [L:2003:58 art. 43] «Los administradores de hecho o de derecho de aquellas personas jurídicas que hayan cesado en sus actividades, por las obligaciones
    tributarias devengadas de éstas que se encuentren pendientes en el momento del cese, siempre que no hubieran hecho lo necesario para su pago
    o hubieren adoptado acuerdos o tomado medidas causantes del impago.» -/
def directorForCessation (ceased pendingDebts didWhatWasNecessary causedNonPayment : Bool) : Bool :=
  ceased && pendingDebts && (!didWhatWasNecessary || causedNonPayment)

/-- [L:2003:58 art. 43] «Los integrantes de la administración concursal y los liquidadores de sociedades y entidades en general que no hubiesen realizado las
    gestiones necesarias para el íntegro cumplimiento de las obligaciones tributarias devengadas con anterioridad a dichas situaciones e imputables
    a los respectivos obligados tributarios. De las obligaciones tributarias y sanciones posteriores a dichas situaciones responderán como
    administradores cuando tengan atribuidas funciones de administración.» For later debts the tests of the directors apply. -/
def liquidatorForEarlierDebts (didWhatWasNecessary : Bool) : Bool := !didWhatWasNecessary

/-- Self-assessments for VAT, withholdings and the like in a calendar year. Not entered as unpaid: those with a granted deferral that is kept, or that was granted against a formal
    security, even if broken later. -/
structure YearOfReturns where
  due : Nat
  /-- Filed, and nothing paid during the year. -/
  filedNothingPaid : Nat
  /-- Filed, and only a part paid. -/
  filedPartlyPaid : Nat
  /-- Sum of the amounts self-assessed, and what was paid on them during the year. -/
  assessed : NatCents
  paid : NatCents
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 43] «Se entenderá que existe reiteración en la presentación de autoliquidaciones cuando en un mismo año natural, de forma sucesiva o
    discontinua, se hayan presentado sin ingreso la mitad o más de las que corresponderían, con independencia de que se hubiese presentado
    solicitud de aplazamiento o fraccionamiento y de que la presentación haya sido realizada en plazo o de forma extemporánea.» «se ha realizado
    sin ingreso cuando, aun existiendo ingresos parciales en relación con todas o algunas de las autoliquidaciones presentadas, el importe total
    resultante de tales ingresos durante el año natural señalado en el segundo párrafo no supere el 25 por ciento del sumatorio de las cuotas a
    ingresar autoliquidadas» «no computándose, en ningún caso, aquellos que hubiesen sido concedidos con garantía debidamente formalizada»
    Up to 25 per cent the partly paid ones count as unpaid too. Above it the text has two readings when half of the returns were wholly unpaid: that the quarter of the year
    defines "without payment" for all of them, or that it only adds the partly paid ones. The answer is then `none`. -/
def YearOfReturns.repeated (y : YearOfReturns) : Option Bool :=
  if 4 * y.paid ≤ y.assessed then some (decide (y.due ≤ 2 * (y.filedNothingPaid + y.filedPartlyPaid) ∧ 0 < y.filedNothingPaid + y.filedPartlyPaid))
  else if y.due ≤ 2 * y.filedNothingPaid ∧ 0 < y.filedNothingPaid then none
  else some false

/-- Liability of the directors for the VAT and withholdings of a going concern. The intention not to pay is presumed when other, later and not
    preferred, creditors were paid.
    [L:2003:58 art. 43] «cuando, existiendo continuidad en el ejercicio de la actividad, la presentación de autoliquidaciones sin ingreso por tales conceptos
    tributarios sea reiterativa y pueda acreditarse que dicha presentación no obedece a una intención real de cumplir la obligación tributaria
    objeto de autoliquidación» «Se presumirá que no existe intención real de cumplimiento de las obligaciones mencionadas en el párrafo primero,
    cuando se hubiesen satisfecho créditos de titularidad de terceros de vencimiento posterior a la fecha en que las obligaciones tributarias a
    las que se extiende la responsabilidad establecida en esta disposición se devengaron o resultaron exigibles y no preferentes a los créditos
    tributarios derivados de estas últimas.» `realIntention`: assessment of the facts, `none` if nothing is known besides the presumption. -/
def directorForRepeatedNonPayment (y : YearOfReturns) (goingConcern paidLaterCreditors : Bool) (realIntention : Option Bool) : Option Bool :=
  if !goingConcern || realIntention.getD (!paidLaterCreditors) then some false else y.repeated

/-- Paying more than a quarter of the year's amounts keeps the directors free if fewer than half of the returns were wholly unpaid. -/
theorem more_than_a_quarter_frees (y : YearOfReturns) (g l : Bool) (i : Option Bool) (h : y.assessed < 4 * y.paid) (few : 2 * y.filedNothingPaid < y.due) :
    directorForRepeatedNonPayment y g l i = some false := by
  have h1 : ¬ 4 * y.paid ≤ y.assessed := Nat.not_le.mpr h
  have h2 : ¬ y.due ≤ 2 * y.filedNothingPaid := Nat.not_le.mpr few
  simp [directorForRepeatedNonPayment, YearOfReturns.repeated, h1, h2]

/-- Two of four quarterly returns without payment are enough; part payments of all four up to a quarter do not help; two unpaid and two paid in full are open. -/
theorem two_of_four :
    (⟨4, 2, 0, euros 40000, euros 10000⟩ : YearOfReturns).repeated = some true ∧
    (⟨4, 0, 4, euros 40000, euros 10000⟩ : YearOfReturns).repeated = some true ∧
    (⟨4, 0, 4, euros 40000, euros 10001⟩ : YearOfReturns).repeated = some false ∧
    (⟨4, 2, 0, euros 40000, euros 20000⟩ : YearOfReturns).repeated = none ∧
    (⟨4, 1, 0, euros 40000, 0⟩ : YearOfReturns).repeated = some false := by decide

/-! ## Contractors and subcontractors -/

/-- A payment to a contractor or subcontractor for work or services of the client's own main activity. `certificate`: day of issue of the last
    certificate made for this purpose that the contractor had handed over. -/
structure Payment where
  on : Date
  amount : NatCents
  certificate : Option Date
  deriving DecidableEq, Repr

/-- Whether a certificate protects a payment. A year from its issue is counted from date to date.
    [L:2003:58 art. 43] «La responsabilidad prevista en el párrafo anterior no será exigible cuando el contratista o subcontratista haya aportado al pagador un
    certificado específico de encontrarse al corriente de sus obligaciones tributarias emitido a estos efectos por la Administración tributaria
    durante los 12 meses anteriores al pago de cada factura correspondiente a la contratación o subcontratación.» -/
def Payment.protected (x : Payment) : Bool :=
  match x.certificate with
  | none => false
  | some c => decide (c ≤ x.on) && decide (x.on ≤ c.addMonths 12)

/-- Most that the client answers for: the VAT, withholdings and the like of the contractor on this work, and no more than the payments made
    without a valid certificate.
    [L:2003:58 art. 43] «Las personas o entidades que contraten o subcontraten la ejecución de obras o la prestación de servicios correspondientes a su
    actividad económica principal, por las obligaciones tributarias relativas a tributos que deban repercutirse o cantidades que deban retenerse a
    trabajadores, profesionales u otros empresarios, en la parte que corresponda a las obras o servicios objeto de la contratación o
    subcontratación.» «La responsabilidad quedará limitada al importe de los pagos que se realicen sin haber aportado el contratista o
    subcontratista al pagador el certificado de encontrarse al corriente de sus obligaciones tributarias, o habiendo transcurrido el período de
    doce meses desde el anterior certificado sin haber sido renovado.» -/
def clientOwes (mainActivity : Bool) (contractorDebtOnThisWork : NatCents) (ps : List Payment) : NatCents :=
  if mainActivity then min contractorDebtOnThisWork ((ps.filter (!·.protected)).map Payment.amount).sum else 0

/-- Paying only against a certificate not older than twelve months leaves no liability at all. -/
theorem certificates_free (m : Bool) (debt : NatCents) (ps : List Payment) (h : ∀ x ∈ ps, x.protected = true) :
    clientOwes m debt ps = 0 := by
  have : ps.filter (!·.protected) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx; simp [h x hx]
  simp [clientOwes, this]

/-- A certificate handed over once, at signature, does not cover a contract that lasts longer than a year. -/
theorem one_certificate_is_not_enough :
    clientOwes true (euros 9000)
      [⟨⟨2026, 3, 2⟩, euros 10000, some ⟨2025, 6, 1⟩⟩, ⟨⟨2026, 6, 1⟩, euros 10000, some ⟨2025, 6, 1⟩⟩,
       ⟨⟨2026, 6, 2⟩, euros 5000, some ⟨2025, 6, 1⟩⟩] = euros 5000 := by decide

/-! ## Taking over a business -/

/-- What the buyer did about the certificate of tax debts of the business, and what came of it. -/
inductive BusinessCertificate where
  | notRequested
  /-- Issued within three months of the request, with the debts and penalties listed. -/
  | issued (debts penalties : NatCents)
  /-- Issued without naming any, or not issued within three months. -/
  | emptyOrLate
  deriving DecidableEq, Repr

inductive Transfer where
  /-- By any title among the living: sale, lease, contribution, even in fact only. -/
  | business
  /-- Single assets; `allowsContinuation`: together they allow the activity to go on. -/
  | singleAssets (allowsContinuation : Bool)
  | onDeath
  /-- From an insolvent debtor in insolvency proceedings. -/
  | inInsolvencyProceedings
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 42] «Las que sucedan por cualquier concepto en la titularidad o ejercicio de explotaciones o actividades económicas, por las obligaciones
    tributarias contraídas del anterior titular y derivadas de su ejercicio.» «Lo dispuesto en el párrafo anterior no será aplicable a los
    adquirentes de elementos aislados, salvo que dichas adquisiciones, realizadas por una o varias personas o entidades, permitan la
    continuación de la explotación o actividad. La responsabilidad a que se refiere el primer párrafo de esta letra no será aplicable a los
    supuestos de sucesión por causa de muerte, que se regirán por lo establecido en el artículo 39 de esta ley. Lo dispuesto en el primer párrafo
    de esta letra no será aplicable a los adquirentes de explotaciones o actividades económicas pertenecientes a un deudor concursado cuando la
    adquisición tenga lugar en un procedimiento concursal.»
    "The preceding paragraph" is the whole first paragraph of letter c), penalties and withholdings included: letter c) is set in four paragraphs. -/
def Transfer.makesLiable : Transfer → Bool
  | .business => true
  | .singleAssets allowsContinuation => allowsContinuation
  | .onDeath | .inInsolvencyProceedings => false

/-- What the new holder answers for, out of the tax debts of the business (withholdings included) and the penalties of the former holder.
    [L:2003:58 art. 42] «Cuando resulte de aplicación lo previsto en el apartado 2 del artículo 175 de esta ley, la responsabilidad establecida en este párrafo se
    limitará de acuerdo con lo dispuesto en dicho artículo. Cuando no se haya solicitado dicho certificado, la responsabilidad alcanzará también a
    las sanciones impuestas o que puedan imponerse.»
    [L:2003:58 art. 175] «tendrá derecho, previa la conformidad del titular actual, a solicitar de la Administración certificación detallada de las deudas, sanciones y
    responsabilidades tributarias derivadas de su ejercicio. La Administración tributaria deberá expedir dicha certificación en el plazo de tres
    meses desde la solicitud. En tal caso quedará la responsabilidad del adquirente limitada a las deudas, sanciones y responsabilidades
    contenidas en la misma. Si la certificación se expidiera sin mencionar deudas, sanciones o responsabilidades o no se facilitara en el plazo
    señalado, el solicitante quedará exento de la responsabilidad a la que se refiere dicho artículo.»
    It is asked for by «El que pretenda adquirir la titularidad de explotaciones y actividades económicas»: before the purchase, that is. -/
def successorOwes (t : Transfer) (c : BusinessCertificate) (debts penalties : NatCents) : NatCents :=
  if t.makesLiable then
    match c with
    | .notRequested => debts + penalties
    | .issued listedDebts listedPenalties => min debts listedDebts + min penalties listedPenalties
    | .emptyOrLate => 0
  else 0

/-- Asking for the certificate never makes the position of the buyer worse. -/
theorem always_ask (t : Transfer) (c : BusinessCertificate) (d s : NatCents) :
    successorOwes t c d s ≤ successorOwes t .notRequested d s := by
  unfold successorOwes
  split
  · cases c with
    | notRequested => exact Nat.le_refl _
    | issued a b => exact Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    | emptyOrLate => exact Nat.zero_le _
  · exact Nat.le_refl _

/-! ## Successors -/

/-- A partner of a dissolved and liquidated company with limited liability: jointly liable up to what he got out of it.
    [L:2003:58 art. 40] «se transmitirán a éstos, que quedarán obligados solidariamente hasta el límite del valor de la cuota de liquidación que les corresponda y
    demás percepciones patrimoniales recibidas por los mismos en los dos años anteriores a la fecha de disolución que minoren el patrimonio
    social que debiera responder de tales obligaciones, sin perjuicio de lo previsto en el artículo 42.2.a) de esta Ley» Where the law does not
    limit the liability of the partners the debts pass «íntegramente a éstos». -/
def partnerOwes (limitedLiability : Bool) (debt liquidationShare receivedInTwoYears : NatCents) : NatCents :=
  if limitedLiability then min debt (liquidationShare + receivedInTwoYears) else debt

inductive Succession where
  /-- Heirs, and legatees when the estate is distributed in legacies or of a share of it. -/
  | heir
  /-- Partners, or those who succeed a company in a merger or a global assignment. -/
  | successorOfCompany
  deriving DecidableEq, Repr

/-- Whether penalties pass to the successors.
    [L:2003:58 art. 39] «A la muerte de los obligados tributarios, las obligaciones tributarias pendientes se transmitirán a los herederos, sin perjuicio de lo que
    establece la legislación civil en cuanto a la adquisición de la herencia.» «En ningún caso se transmitirán las sanciones. Tampoco se transmitirá
    la obligación del responsable salvo que se hubiera notificado el acuerdo de derivación de responsabilidad antes del fallecimiento.»
    [L:2003:58 art. 40] «Las sanciones que pudieran proceder por las infracciones cometidas por las sociedades y entidades a las que se refiere este artículo serán
    exigibles a los sucesores de las mismas, en los términos establecidos en los apartados anteriores y, en su caso, hasta el límite del valor
    determinado conforme a lo dispuesto en el apartado 1 de este artículo.» «En los supuestos de extinción o disolución sin liquidación de sociedades y
    entidades con personalidad jurídica, las obligaciones tributarias pendientes de las mismas se transmitirán a las personas o entidades que
    sucedan o que sean beneficiarias de la correspondiente operación.»
    [L:2003:58 art. 182] «Las sanciones tributarias no se transmitirán a los herederos y legatarios de las personas físicas infractoras.» -/
def Succession.penaltiesPass : Succession → Bool
  | .heir => false
  | .successorOfCompany => true

/-- What passes to a successor: tax, penalties, and the liability for the debt of a third person that the predecessor had. -/
def passes (s : Succession) (tax penalties asLiable : NatCents) (derivationNotifiedBeforeDeath : Bool) : NatCents :=
  tax + (if s.penaltiesPass then penalties else 0) +
    (match s with | .heir => if derivationNotifiedBeforeDeath then asLiable else 0 | .successorOfCompany => asLiable)

/-- A one-person business that dies with its owner leaves its penalties behind; the same business as a company does not. -/
theorem company_form_costs_more (tax pen r : NatCents) (n : Bool) :
    passes .heir tax pen r n ≤ passes .successorOfCompany tax pen r n := by
  cases n <;> simp only [passes, Succession.penaltiesPass] <;> simp <;> dsimp only [NatCents] at * <;> omega

/-- A dividend shortly before the dissolution does not get the money out of reach. -/
theorem dividend_counts : partnerOwes true (euros 50000) (euros 5000) (euros 30000) = euros 35000 := by decide

end SpanishLaw.Tax.TaxLiability
