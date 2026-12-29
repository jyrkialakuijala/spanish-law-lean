import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Sale of land and buildings: deed, registration, home off plan

The deed and when ownership passes, the same property sold twice, who is protected by the Land Register, sums paid in advance for a home
that is still to be built and their guarantee, information and energy certificate that the seller owes. The pre-emption rights of the
administration and of farmers are in `Preemption.lean`, defects of buildings in `Works.lean`.

COVERS CC 1473
COVERS CC 1279, 1280, 609
COVERS LH 2, 3, 11, 17, 20, 24, 25, 32-34, 37, 38, 207, 254
COVERS L:1999:38 da-1
COVERS RD:1989:515 1-10
COVERS RD:2021:390 3, 13, 17
COVERS L:2023:12 31
LEFT OUT CC 609: other ways to acquire ownership than contract with delivery
LEFT OUT CC 1280: only land and buildings are modelled, not the other acts that need a public document
LEFT OUT LH 2: list of the acts that are registered
LEFT OUT LH 3: titles of a restructuring plan
LEFT OUT LH 20: cases in which the previous entry is not needed, and entries in criminal proceedings
LEFT OUT LH 25: hour of presentation, for entries of the same day
LEFT OUT LH 254: how payment of the taxes is shown
LEFT OUT LH 38: effect on attachments and on the claims before a court
LEFT OUT L:1999:38 da-1: premium, contents of the insurance, advertising and competence of the regions
LEFT OUT RD:1989:515 4-8: the documents that the business keeps for the public and the contents of leaflets
LEFT OUT RD:1989:515 10: the general duty of clear and fair terms
LEFT OUT RD:2021:390 3: new buildings, reforms and public buildings
LEFT OUT L:2023:12 31: rules on leases in a strained market
-/

namespace SpanishLaw.Civil.RealEstate

open SpanishLaw.Core

/-! ## Contract, deed, ownership -/

structure Sale where
  /-- Agreement on thing and price and the other requisites of validity. -/
  valid : Bool
  publicDeed : Bool
  /-- The thing was put in the buyer's possession, or the deed was signed without saying that it is not. -/
  delivered : Bool
  deriving DecidableEq, Repr

/-- Whether each party can oblige the other to go to the notary. [CC art. 1280] «Deberán constar en documento público: 1.º Los actos y contratos que tengan
    por objeto la creación, transmisión, modificación o extinción de derechos reales sobre bienes inmuebles.»
    [CC art. 1279] «Si la ley exigiere el otorgamiento de escritura u otra forma especial para hacer efectivas las obligaciones propias de un contrato, los
    contratantes podrán compelerse recíprocamente a llenar aquella forma desde que hubiese intervenido el consentimiento y demás requisitos
    necesarios para su validez.» -/
def Sale.mayDemandDeed (s : Sale) : Bool := s.valid && !s.publicDeed

/-- Whether the buyer owns the property. [CC art. 609] «La propiedad y los demás derechos sobre los bienes se adquieren y transmiten por la ley, por
    donación, por sucesión testada e intestada, y por consecuencia de ciertos contratos mediante la tradición.» -/
def Sale.buyerOwns (s : Sale) : Bool := s.valid && s.delivered

/-- A private contract binds, gives a right to the deed, and transfers nothing until the delivery. -/
theorem private_contract :
    (⟨true, false, false⟩ : Sale).mayDemandDeed = true ∧ (⟨true, false, false⟩ : Sale).buyerOwns = false ∧
    (⟨true, false, true⟩ : Sale).buyerOwns = true := by decide

/-- What can be entered in the register. [LH art. 3] «Para que puedan ser inscritos los títulos expresados en el artículo anterior, deberán estar consignados en
    escritura pública, ejecutoria, o documento auténtico expedido por autoridad judicial o por el Gobierno o sus agentes, en la forma que prescriban
    los reglamentos.»
    [LH art. 20] «deberá constar previamente inscrito o anotado el derecho de la persona que otorgue o en cuyo nombre sean otorgados los actos referidos. En el
    caso de resultar inscrito aquel derecho a favor de persona distinta de la que otorgue la transmisión o gravamen, los Registradores denegarán la
    inscripción solicitada.» -/
def registrable (publicDocument transferorIsRegistered : Bool) : Bool := publicDocument && transferorIsRegistered

/-- What the deed and the papers handed in with it show, besides form and previous entry. -/
structure Papers where
  /-- Payment of the taxes on the act, if any are due. -/
  taxesShown : Bool
  /-- Tax numbers of all who appear and of those for whom they act. -/
  taxNumbers : Bool
  /-- The consideration is, wholly or in part, money or a sign that represents it. -/
  forMoney : Bool
  /-- The notary recorded that the parties refused to identify the means of payment, wholly or in part. -/
  refusedToIdentifyPayment : Bool
  /-- Return, declaration or notice for the municipal tax on the increase in value of urban land; `true` if the act is not subject to it. -/
  landValueTaxFiled : Bool
  deriving DecidableEq, Repr

/-- Whether the register is open to the deed. [LH art. 254] «Ninguna inscripción se hará en el Registro de la Propiedad sin que se acredite previamente el pago de los
    impuestos establecidos o que se establecieren por las leyes, si los devengare el acto o contrato que se pretenda inscribir.» «cuando no consten en aquellos todos los
    números de identificación fiscal de los comparecientes y, en su caso, de las personas o entidades en cuya representación actúen» «cuando la contraprestación
    consistiera, en todo o en parte, en dinero o signo que lo represente, si el fedatario público hubiere hecho constar en la Escritura la negativa de los comparecientes a
    identificar, en todo o en parte, los datos o documentos relativos a los medios de pago empleados»
    «sin que se acredite previamente haber presentado la autoliquidación o, en su caso, la declaración, del impuesto, o la comunicación»
    The article closes the register and says nothing against the contract between the parties. -/
def Papers.registerOpen (p : Papers) : Bool :=
  p.taxesShown && p.taxNumbers && !(p.forMoney && p.refusedToIdentifyPayment) && p.landValueTaxFiled

/-- Whether a new deed cures the defect: [LH art. 254] «Las escrituras a las que se refieren los números 2 y 3 anteriores se entenderán aquejadas de un defecto subsanable. La
    falta sólo se entenderá subsanada cuando se presente ante el Registro de la Propiedad una escritura en la que consten todos los números de identificación
    fiscal y en la que se identifiquen todos los medios de pago empleados.» -/
def paymentDefectCured (newDeed allTaxNumbers allMeansIdentified : Bool) : Bool := newDeed && allTaxNumbers && allMeansIdentified

/-- A clause by which the parties keep to themselves how the price, or the earnest money, was paid shuts the buyer out of the register; the sale and his property stand. -/
theorem secret_payment_shuts_the_register (a b c : Bool) :
    (⟨a, b, true, true, c⟩ : Papers).registerOpen = false ∧ (⟨true, true, true⟩ : Sale).buyerOwns = true := by
  simp [Papers.registerOpen, Sale.buyerOwns]

/-! ## The same thing sold twice -/

/-- One of several buyers of the same thing. -/
structure Buyer where
  goodFaith : Bool
  /-- Day of the entry of his purchase in the register: that of the presentation. -/
  registered : Option Date
  possession : Option Date
  title : Date
  deriving DecidableEq, Repr

inductive Ground where
  | registration | possession | olderTitle
  deriving DecidableEq, Repr

/-- `a` came before `b`: he has the day, and `b` has none or a later one. -/
def earlier (a b : Option Date) : Bool :=
  match a, b with
  | some x, some y => decide (x < y)
  | some _, none => true
  | none, _ => false

/-- Who of two buyers gets the property, and why. [CC art. 1473] «Si una misma cosa se hubiese vendido a diferentes compradores, la propiedad se transferirá a la
    persona que primero haya tomado posesión de ella con buena fe, si fuere mueble. Si fuere inmueble, la propiedad pertenecerá al adquirente que
    antes la haya inscrito en el Registro. Cuando no haya inscripción, pertenecerá la propiedad a quien de buena fe sea primero en la posesión; y,
    faltando ésta, a quien presente título de fecha más antigua, siempre que haya buena fe.»
    `true`: the first of the two. The day of registration is that of presentation: [LH art. 24] «Se considera como fecha de la inscripción para todos los efectos
    que ésta deba producir, la fecha del asiento de presentación»
    Readings adopted: good faith is not asked for registration, because the sentence on it does not name it, though it names it for the other two (see
    `registeredAgainstGoodFaith`); possession in bad faith counts as none; the seller still had the right to dispose, so that both purchases are good in themselves;
    `none` where neither buyer meets the condition of the step that decides, or both do on the same day. -/
def firstWinsLand (a b : Buyer) : Option (Bool × Ground) :=
  if a.registered.isSome || b.registered.isSome then
    if earlier a.registered b.registered then some (true, .registration)
    else if earlier b.registered a.registered then some (false, .registration) else none
  else
    let pa := if a.goodFaith then a.possession else none
    let pb := if b.goodFaith then b.possession else none
    if pa.isSome || pb.isSome then
      if earlier pa pb then some (true, .possession) else if earlier pb pa then some (false, .possession) else none
    else
      let ta := if a.goodFaith then some a.title else none
      let tb := if b.goodFaith then some b.title else none
      if earlier ta tb then some (true, .olderTitle) else if earlier tb ta then some (false, .olderTitle) else none

/-- Whether the result of `firstWinsLand` for a buyer who registered rests on the letter alone: he knew of the other sale. The article is silent on him, and a court can turn
    to the general rule: [CC art. 7] «Los derechos deberán ejercitarse conforme a las exigencias de la buena fe.» -/
def registeredAgainstGoodFaith (winner : Buyer) : Bool := winner.registered.isSome && !winner.goodFaith

/-- A movable goes to the first possessor in good faith; the date of the contracts and any register play no part. -/
def firstWinsMovable (a b : Buyer) : Option Bool :=
  let pa := if a.goodFaith then a.possession else none
  let pb := if b.goodFaith then b.possession else none
  if earlier pa pb then some true else if earlier pb pa then some false else none

/-- Registration beats an older contract and an older possession together. -/
theorem registration_beats_all (a b : Buyer) (d : Date) (ha : a.registered = some d) (hb : b.registered = none) :
    firstWinsLand a b = some (true, .registration) := by simp [firstWinsLand, ha, hb, earlier]

/-- FINDING: this rests on the letter of art. 1473. By it a buyer who knew of the first sale and hurried to the register keeps the property against the first buyer in
    possession: good faith is asked of the possessor and of the holder of the older title, not of the one who registers. Art. 32 of the
    Mortgage Act, by which a title that is not entered does not harm a third person, does not name good faith either; its art. 34 does, for the third person whose
    seller's own right falls, which is another case (`Third.isProtected`). -/
theorem bad_faith_registration_wins :
    firstWinsLand ⟨false, some ⟨2026, 5, 4⟩, none, ⟨2026, 5, 2⟩⟩ ⟨true, none, some ⟨2026, 1, 5⟩, ⟨2026, 1, 5⟩⟩ =
      some (true, .registration) := by decide

theorem earlier_asymm (x y : Option Date) (h : earlier x y = true) : earlier y x = false := by
  cases x <;> cases y <;> simp_all [earlier]
  rename_i u v
  intro c
  have p : u.toEpochDays < v.toEpochDays := h
  have q : v.toEpochDays < u.toEpochDays := c
  omega

/-- The order in which the two buyers are named does not matter: exchanging them exchanges the result. -/
theorem movable_rule_is_symmetric (a b : Buyer) (h : firstWinsMovable a b = some true) : firstWinsMovable b a = some false := by
  unfold firstWinsMovable at *
  simp only at *
  generalize (if a.goodFaith = true then a.possession else none) = x at *
  generalize (if b.goodFaith = true then b.possession else none) = y at *
  cases h1 : earlier x y with
  | true => simp [earlier_asymm x y h1]
  | false => rw [h1] at h; simp at h

/-! ## Protection by the register -/

/-- Someone who acquired from the person shown by the register. -/
structure Third where
  goodFaith : Bool
  /-- He paid for it. -/
  forValue : Bool
  transferorRegistered : Bool
  ownRightRegistered : Bool
  /-- The cause for which the transferor's right falls is in the register. -/
  causeInRegister : Bool
  /-- Day of the first entry of the property, if it was made by one of the ways whose protection is delayed. -/
  delayedFirstEntry : Option Date
  deriving DecidableEq, Repr

/-- Whether he keeps the property although the transferor's right falls, judged on day `on`.
    [LH art. 34] «El tercero que de buena fe adquiera a título oneroso algún derecho de persona que en el Registro aparezca con facultades para transmitirlo, será
    mantenido en su adquisición, una vez que haya inscrito su derecho, aunque después se anule o resuelva el del otorgante por virtud de causas que
    no consten en el mismo Registro. La buena fe del tercero se presume siempre mientras no se pruebe que conocía la inexactitud del Registro. Los
    adquirentes a título gratuito no gozarán de más protección registral que la que tuviere su causante o transferente.»
    [LH art. 207] «los efectos protectores dispensados por el artículo 34 de esta Ley no se producirán hasta transcurridos dos años desde su fecha» -/
def Third.isProtected (t : Third) (on : Date) : Bool :=
  t.goodFaith && t.forValue && t.transferorRegistered && t.ownRightRegistered && !t.causeInRegister &&
    match t.delayedFirstEntry with
    | none => true
    | some d => decide (civilExpiry d (.years 2) < on)

/-- A gift is never protected in its own right, nor a purchase that was not entered. -/
theorem no_protection_without_price_or_entry (t : Third) (on : Date) (h : t.forValue = false ∨ t.ownRightRegistered = false) :
    t.isProtected on = false := by
  rcases h with h | h <;> simp [Third.isProtected, h]

/-- The register does not heal the contract of the parties themselves. [LH art. 33] «La inscripción no convalida los actos o contratos que sean nulos con arreglo a
    las leyes.» -/
def registeredTitleStands (contractVoid protectedThird : Bool) : Bool := !contractVoid || protectedThird

/-- [LH art. 32] «Los títulos de dominio o de otros derechos reales sobre bienes inmuebles, que no estén debidamente inscritos o anotados en el Registro de la
    Propiedad, no perjudican a tercero.» -/
def harmsThird (registered : Bool) : Bool := registered

/-- [LH art. 38] «se presumirá que los derechos reales inscritos en el Registro existen y pertenecen a su titular en la forma determinada por el asiento respectivo» -/
def presumedOwner (registered : Bool) (provedOtherwise : Finding) : Bool := registered && !provedOtherwise.isEstablished

/-- Whether an unpaid seller who ends the contract gets the property back from one who bought from the buyer and is registered.
    [LH art. 11] «La expresión del aplazamiento del pago no surtirá efectos en perjuicio de tercero, a menos que se garantice aquél con hipoteca o se dé a la falta
    de pago el carácter de condición resolutoria explícita.»
    [LH art. 37] «Las acciones rescisorias, revocatorias y resolutorias no se darán contra tercero que haya inscrito los títulos de sus respectivos derechos conforme a
    lo prevenido en esta Ley. Se exceptúan de la regla contenida en el párrafo anterior: Primero. Las acciones rescisorias y resolutorias que deban su
    origen a causas que consten explícitamente en el Registro.» -/
def resolutionReachesThird (thirdRegistered conditionInRegister : Bool) : Bool := !thirdRegistered || conditionInRegister

/-- That the deed says "price deferred" is not enough. -/
theorem deferred_price_needs_a_condition : resolutionReachesThird true false = false ∧ resolutionReachesThird true true = true := ⟨rfl, rfl⟩

/-- Pre-emption by law goes through the register, and so do fraud on creditors for four years and gifts whose conditions are entered.
    [LH art. 37] «Tercero. Las de retracto legal, en los casos y términos que las leyes establecen.» «En ambos casos no perjudicará a tercero la acción rescisoria que
    no se hubiere entablado dentro del plazo de cuatro años, contados desde el día de la enajenación fraudulenta.» For the third person of a sale in
    fraud of creditors: gratuitous title, or accomplice in the fraud. -/
def fraudReachesThird (gratuitous accomplice : Bool) (transfer suit : Date) : Bool :=
  (gratuitous || accomplice) && decide (suit ≤ civilExpiry transfer (.years 4))

/-- Last day on which an entry of presentation keeps later incompatible titles out. [LH art. 17] «Si sólo se hubiera extendido el asiento de presentación, no podrá
    tampoco inscribirse o anotarse ningún otro título de la clase antes expresada durante el término de sesenta días, contados desde el siguiente al de la
    fecha del mismo asiento.»
    The act does not say whether only working days count, so both ends are given: counted on the calendar, as art. 5 of the Civil Code does, and in
    working days, as the Mortgage Regulation does for its own terms: [BOE-A-1947-3843 art. 109] «Los plazos señalados por días en este Reglamento se
    computarán por días hábiles excepto los establecidos para concursar Registros o tomar posesión de los mismos, que se contarán por días
    naturales.» The entry can be prolonged; that is not modelled. -/
def priorityEnds (p : Place) (presented : Date) : Date × Date := (civilExpiry presented (.days 60), adminDaysExpiry p presented 60)

/-- The open question is worth four weeks: presented on 2 March 2026, the entry protects until 1 May or until 27 May. -/
theorem priority_example : priorityEnds .plain ⟨2026, 3, 2⟩ = (⟨2026, 5, 1⟩, ⟨2026, 5, 27⟩) := by decide

/-! ## Money paid in advance for a home to be built -/

inductive Guarantee where
  /-- *Seguro de caución*, one policy for each buyer. -/
  | suretyInsurance
  /-- *Aval solidario* of a credit institution. -/
  | bankGuarantee
  | none
  deriving DecidableEq, Repr

/-- For what money is asked, and who asks it. -/
structure Promotion where
  /-- Homes of whatever kind, also by a community of owners or a cooperative; not shops, offices or a garage sold by itself. -/
  homes : Bool
  /-- The money is for the construction: the home is still to be built or finished. -/
  forConstruction : Bool
  /-- A public housing body that a regulation has excepted. -/
  exceptedPublicBody : Bool
  deriving DecidableEq, Repr

/-- Whether the duties on sums paid in advance hold at all.
    [L:1999:38 art. da-1] «Las personas físicas y jurídicas que promuevan la construcción de toda clase de viviendas» «y que pretendan obtener de los adquirentes entregas de dinero
    para su construcción» «Reglamentariamente podrán determinarse los organismos públicos de promoción de viviendas que se exceptúen de los requisitos establecidos en esta
    disposición adicional.» -/
def Promotion.guaranteeDue (p : Promotion) : Bool := p.homes && p.forConstruction && !p.exceptedPublicBody

/-- Money for an office off plan needs no guarantee by this act, nor does earnest money for a finished flat. -/
theorem homes_under_construction_only (x : Bool) :
    (⟨false, x, false⟩ : Promotion).guaranteeDue = false ∧ (⟨x, false, false⟩ : Promotion).guaranteeDue = false ∧
    (⟨true, true, false⟩ : Promotion).guaranteeDue = true := by cases x <;> decide

/-- What one buyer handed over, and is still to hand over before the delivery. -/
structure Advance where
  paid : NatCents
  /-- Further sums in advance that the contract provides for. -/
  stillToCome : NatCents
  /-- Taxes on the sums. -/
  taxes : NatCents
  /-- Legal interest from each payment: up to the agreed delivery for the sum to be guaranteed, up to the repayment for what goes back. -/
  interest : NatCents
  deriving DecidableEq, Repr

/-- What must be guaranteed: all advances of the contract, not only those already paid.
    [L:1999:38 art. da-1] «La garantía se extenderá a las cantidades aportadas por los adquirentes, incluidos los impuestos aplicables, más el interés legal del dinero.»
    «La suma asegurada incluirá la cuantía total de las cantidades anticipadas en el contrato de compraventa, de adhesión a la promoción o fase de la cooperativa o instrumento
    jurídico equivalente, incluidos los impuestos aplicables, incrementada en el interés legal del dinero desde la entrega efectiva del anticipo hasta la fecha prevista de la
    entrega de la vivienda por el promotor.» The same sum is prescribed for the bank guarantee. -/
def Advance.toGuarantee (a : Advance) : NatCents := a.paid + a.stillToCome + a.taxes + a.interest

/-- What goes back to the buyer who ends the contract: [L:1999:38 art. da-1] «devolución de las cantidades entregadas a cuenta, incluidos los impuestos aplicables,
    incrementadas en los intereses legales». `taxes` are here those on the sums paid. -/
def Advance.toReturn (a : Advance) : NatCents := a.paid + a.taxes + a.interest

/-- What the developer has arranged. -/
structure Arrangement where
  guarantee : Guarantee
  insuredSum : NatCents
  /-- Paid into a special account, apart from his other funds. -/
  specialAccount : Bool
  /-- The document of the guarantee, made out to the buyer and his sums, was handed over at the signing of the contract. -/
  documentHandedOver : Bool
  /-- The contract states the duty to return the sums, names the guarantor and names the account. -/
  threeStatements : Bool
  deriving DecidableEq, Repr

/-- Whether the developer keeps the conditions, where `Promotion.guaranteeDue`. They bind whoever promotes homes, and do not ask that the buyer be a consumer. A breach is an
    infringement of consumer law; the provision does not say that the contract is void.
    [L:1999:38 art. da-1] «Las personas físicas y jurídicas que promuevan la construcción de toda clase de viviendas, incluidas las que se realicen en régimen de comunidad
    de propietarios o sociedad cooperativa, y que pretendan obtener de los adquirentes entregas de dinero para su construcción, deberán cumplir las
    condiciones siguientes: a) Garantizar, desde la obtención de la licencia de edificación, la devolución de las cantidades entregadas más los
    intereses legales, mediante contrato de seguro de caución suscrito con entidades aseguradoras debidamente autorizadas para operar en España, o
    mediante aval solidario emitido por entidades de crédito debidamente autorizadas, para el caso de que la construcción no se inicie o no llegue a
    buen fin en el plazo convenido para la entrega de la vivienda. b) Percibir las cantidades anticipadas por los adquirentes a través de entidades
    de crédito en las que habrán de depositarse en cuenta especial, con separación de cualquier otra clase de fondos pertenecientes al promotor»
    «En el momento del otorgamiento del contrato de compraventa, el promotor, incluido el supuesto de comunidades de propietarios o sociedad cooperativa,
    hará entrega al adquirente del documento que acredite la garantía, referida e individualizada a las cantidades que han de ser anticipadas a cuenta del
    precio.» -/
def Arrangement.compliant (g : Arrangement) (a : Advance) : Prop :=
  g.guarantee ≠ .none ∧ a.toGuarantee ≤ g.insuredSum ∧ g.specialAccount = true ∧ g.documentHandedOver = true ∧ g.threeStatements = true

instance (g : Arrangement) (a : Advance) : Decidable (g.compliant a) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether the money may be taken. -/
def mayTakeMoney (p : Promotion) (g : Arrangement) (a : Advance) : Prop := p.guaranteeDue = true → g.compliant a

instance (p : Promotion) (g : Arrangement) (a : Advance) : Decidable (mayTakeMoney p g a) := inferInstanceAs (Decidable (_ → _))

/-- A guarantee for the bare sum paid is too small as soon as tax or interest is due. -/
theorem bare_sum_is_not_enough (g : Arrangement) (a : Advance) (h : g.insuredSum = a.paid) (ht : 0 < a.taxes + a.interest) : ¬ g.compliant a := by
  intro c
  have := c.2.1
  rw [h] at this
  unfold Advance.toGuarantee at this
  unfold NatCents at *
  omega

/-- What the buyer may choose when the works were not begun or the home was not delivered in time.
    [L:1999:38 art. da-1] «Si la construcción no hubiera llegado a iniciarse o la vivienda no hubiera sido entregada, el adquirente podrá optar entre la rescisión del
    contrato con devolución de las cantidades entregadas a cuenta, incluidos los impuestos aplicables, incrementadas en los intereses legales, o conceder
    al promotor prórroga, que se hará constar en una cláusula adicional del contrato otorgado, especificando el nuevo período con la fecha de terminación de la construcción y entrega de
    la vivienda.» `agreedDelivery`: the new day, if he granted one. A home handed over without leave to occupy it is not modelled here (see `guaranteeCancelled`). -/
def mayRescind (agreedDelivery : Date) (deliveredOn : Option Date) (on : Date) : Bool :=
  decide (agreedDelivery < on) && !deliveredOn.any (fun d => decide (d ≤ on))

/-- First day on which the buyer can turn to the insurer or the bank: thirty days after a provable demand to the developer, or at once if such a demand
    is impossible. [L:1999:38 art. da-1] «siempre que haya requerido de manera fehaciente al promotor para la devolución de las cantidades aportadas a cuenta, incluidos los
    impuestos aplicables y sus intereses y este en el plazo de treinta días no haya procedido a su devolución, podrá reclamar al asegurador el abono de la
    indemnización correspondiente. Igualmente, el asegurado podrá reclamar directamente al asegurador cuando no resulte posible la reclamación previa al
    promotor. El asegurador deberá indemnizar al asegurado en el plazo de treinta días a contar desde que formule la reclamación.» -/
def guarantorCallableFrom (breach : Date) (demanded : Option Date) (demandImpossible : Bool) : Option Date :=
  if demandImpossible then some breach else demanded.map fun d => (civilExpiry d (.days 30)).addDays 1

/-- Whether the bank guarantee still stands: it lapses two years after the breach if the buyer has not asked the developer for the end of the contract
    and the money. The rule is written for the bank guarantee; the insurance has none.
    [L:1999:38 art. da-1] «Transcurrido un plazo de dos años, a contar desde el incumplimiento por el promotor de la obligación garantizada sin que haya sido requerido por el
    adquirente para la rescisión del contrato y la devolución de las cantidades anticipadas, se producirá la caducidad del aval.» -/
def guaranteeStands (g : Guarantee) (breach : Date) (demanded : Option Date) (on : Date) : Bool :=
  match g with
  | .none => false
  | .suretyInsurance => true  -- not lapsed by this rule; the claim can be prescribed
  | .bankGuarantee => decide (on ≤ civilExpiry breach (.years 2)) || demanded.any (fun d => decide (d ≤ civilExpiry breach (.years 2)))

/-- FINDING: the two guarantees that the law offers as equals age differently. The bank guarantee lapses (*caducidad*) two years after the breach if the buyer has not asked the
    developer; for the insurance this provision has no such rule, and it sends to the act on insurance contracts, where the claim is not lost by lapse but by
    prescription, which can be interrupted: [L:1980:50 art. 23] «Las acciones que se deriven del contrato de seguro prescribirán en el término de dos años si se trata de seguro
    de daños y de cinco si el seguro es de personas.» -/
theorem guarantees_age_differently (b on : Date) (h : ¬ on ≤ civilExpiry b (.years 2)) :
    guaranteeStands .bankGuarantee b none on = false ∧ guaranteeStands .suretyInsurance b none on = true := by
  simp [guaranteeStands, h]

theorem demand_in_time_saves_it (b d on : Date) (h : d ≤ civilExpiry b (.years 2)) : guaranteeStands .bankGuarantee b (some d) on = true := by
  simp [guaranteeStands, h]

/-- The guarantee ends when the home may be occupied and has been handed over, or the buyer refuses it then.
    [L:1999:38 art. da-1] «Expedida la cédula de habitabilidad, la licencia de primera ocupación o el documento equivalente que faculten para la ocupación de la vivienda por el
    órgano administrativo competente y acreditada por el promotor la entrega de la vivienda al adquirente, se cancelarán las garantías otorgadas por la entidad
    aseguradora o avalista. Cumplidas las condiciones anteriores, se producirá igual efecto si el adquirente rehusara recibir la vivienda.» -/
def guaranteeCancelled (occupationPermit handedOver refused : Bool) : Bool := occupationPermit && (handedOver || refused)

/-- Keys without the permit do not free the guarantor. -/
theorem no_permit_no_cancellation (h r : Bool) : guaranteeCancelled false h r = false := rfl

/-- Highest fine for taking money without a guarantee, unless the law of the region sets another.
    [L:1999:38 art. da-1] «dará lugar a una sanción de hasta el 25 por 100 de las cantidades cuya devolución deba ser asegurada o la que corresponda según lo dispuesto en la
    normativa propia de las Comunidades Autónomas» -/
def maxFine (a : Advance) : NatCents := applyBpsFloor a.toGuarantee 2500

/-- A home of which 60 000 euros were paid with 6000 of tax and 2400 of interest: 68 400 must be guaranteed. Demanded on 1 June 2026, the bank can be asked
    from 2 July. -/
theorem advance_example :
    (⟨euros 60000, 0, euros 6000, euros 2400⟩ : Advance).toGuarantee = euros 68400 ∧
    maxFine ⟨euros 60000, 0, euros 6000, euros 2400⟩ = euros 17100 ∧
    guarantorCallableFrom ⟨2026, 5, 1⟩ (some ⟨2026, 6, 1⟩) false = some ⟨2026, 7, 2⟩ := by decide

/-! ## Information and energy certificate -/

/-- Whether what an advertisement for a home says can be demanded though the contract is silent. The rule holds for a business that sells or lets to
    consumers, not at public auctions.
    [RD:1989:515 art. 3] «Los datos, características y condiciones relativas a la construcción de la vivienda, a su ubicación, servicios e instalaciones, adquisición, utilización y
    pago que se incluyan en la oferta, promoción y publicidad serán exigibles aun cuando no figuren expresamente en el contrato celebrado.»
    [RD:1989:515 art. 1] «que se efectúe en el marco de una actividad empresarial o profesional, siempre que aquellos actos vayan dirigidos a consumidores» «Este Real Decreto
    no será de aplicación a las ventas que se efectúen mediante subasta pública, judicial o administrativa.» -/
def advertisementBinds (business consumer publicAuction : Bool) : Bool := business && consumer && !publicAuction

/-- Clauses that the regulation forbids in a contract within its scope (`advertisementBinds`): a business, a consumer, a home, no public auction.
    [RD:1989:515 art. 10] «No reflejen con claridad u omitan, en los casos de pago diferido, la cantidad aplazada, el tipo de interés anual sobre los saldos pendientes de
    amortización y las condiciones de amortización de los créditos concedidos» «Impongan un incremento del precio por servicios, accesorios, financiación, aplazamientos,
    recargos, indemnizaciones o penalizaciones que no correspondan a prestaciones adicionales efectivas que puedan ser libremente aceptadas o rechazadas por el comprador»
    «faculten al vendedor a incrementar el precio aplazado durante la vigencia del contrato» «Impongan, en la primera venta de viviendas, la
    obligación de abonar los gastos derivados de la preparación de la titulación que por Ley o por naturaleza corresponden al vendedor (obra nueva, propiedad
    horizontal, hipotecas para financiar su construcción o su división o cancelación).» «Supongan la repercusión al comprador o arrendatario de fallos, defectos
    o errores administrativos o bancarios que no los sean directamente imputables.» -/
inductive HomeClause where
  | sellerMayRaiseDeferredPrice
  /-- Deferred sum, yearly rate or terms of repayment left out or unclear. -/
  | hidesTermsOfDeferredPayment
  /-- More to pay for services, financing, penalties and the like without a real further service that he could refuse. -/
  | increaseWithoutRealService
  | buyerPaysTitlePreparation (firstSale : Bool)
  | buyerBearsOthersErrors
  | other
  deriving DecidableEq, Repr

def HomeClause.forbidden : HomeClause → Bool
  | .sellerMayRaiseDeferredPrice => true
  | .hidesTermsOfDeferredPayment => true
  | .increaseWithoutRealService => true
  | .buyerPaysTitlePreparation f => f
  | .buyerBearsOthersErrors => true
  | .other => false

/-- [RD:1989:515 art. 2] «Sin perjuicio del cumplimiento de la Ley 34/1988, de 11 de noviembre, General de Publicidad, toda oferta, promoción y publicidad
    dirigida a la venta o arrendamiento de viviendas se ajustará a las verdaderas características, condiciones y utilidad de la vivienda expresando siempre si la misma se encuentra en construcción o si la edificación ha concluido»
    [RD:1989:515 art. 9] «A la firma del contrato todo adquirente de vivienda comprendido en el ámbito de aplicación del presente Real Decreto tiene derecho a recibir a costa del
    vendedor copia de los documentos a que se refieren los artículos anteriores.» -/
def copiesDue (business consumer publicAuction : Bool) : Bool := advertisementBinds business consumer publicAuction

/-- Any person interested in a home on offer, from a private seller too, can ask for the minimum information before signing and before paying anything on account.
    [L:2023:12 art. 31] «Sin perjuicio de los principios y requerimientos contenidos en la normativa autonómica de aplicación y con carácter mínimo, la persona interesada en la
    compra o arrendamiento de una vivienda que se encuentre en oferta podrá requerir, antes de la formalización de la operación y de la entrega de cualquier
    cantidad a cuenta, la siguiente información, en formato accesible y en soporte duradero»
    It includes identity of the seller and broker, price and terms, habitability, useful and built area, age, energy certificate, occupation, charges in the
    register. It is owed on request only: «podrá requerir». -/
def informationOwed (requested moneyPaid signed : Bool) : Bool := requested && !moneyPaid && !signed

/-- Energy class of a building; only G matters for the term. -/
def certificateYears (classG : Bool) : Nat := if classG then 5 else 10

/-- Last day of an energy certificate. [RD:2021:390 art. 13] «El certificado de eficiencia energética tendrá una validez máxima de diez años, excepto cuando la calificación energética sea G,
    cuya validez máxima será de cinco años.» -/
def certificateEnds (issued : Date) (classG : Bool) : Date := civilExpiry issued (.years (certificateYears classG))

/-- Buildings that need none. [RD:2021:390 art. 3] «Se excluyen del ámbito de aplicación: a) Edificios protegidos oficialmente por ser parte de un entorno declarado o en razón de su
    particular valor arquitectónico o histórico, siempre que cualquier actuación de mejora de la eficiencia energética alterase de manera inaceptable su carácter
    o aspecto» «b) Construcciones provisionales con un plazo previsto de utilización igual o inferior a dos años.» «c) Edificios industriales, de la defensa y agrícolas
    no residenciales, o partes de los mismos, de baja demanda energética.» «d) Edificios independientes, es decir, que no estén en contacto con otros edificios y
    con una superficie útil total inferior a 50 m2. e) Edificios que se compren para su demolición o para la realización de las reformas» -/
structure Building where
  protectedAndUnalterable : Bool
  provisionalUpToTwoYears : Bool
  lowDemandNonResidential : Bool
  detached : Bool
  usefulSquareMetres : Nat
  /-- Bought to be pulled down or reformed, with the declaration to the region. -/
  forDemolitionOrReform : Bool
  deriving DecidableEq, Repr

def Building.exempt (b : Building) : Bool :=
  b.protectedAndUnalterable || b.provisionalUpToTwoYears || b.lowDemandNonResidential || (b.detached && decide (b.usefulSquareMetres < 50)) ||
    b.forDemolitionOrReform

/-- Whether a contract for the sale of an existing building carries what it must. [RD:2021:390 art. 17] «Cuando el edificio existente sea objeto de contrato de compraventa de la totalidad o de
    parte del edificio, según corresponda, una copia del certificado de eficiencia energética debidamente registrado y la etiqueta de eficiencia energética se
    anexará al contrato de compraventa.» The article does not say that the sale is void without it. -/
def annexOk (b : Building) (certificateAnnexed registered labelAnnexed : Bool) (issued signed : Date) (classG : Bool) : Bool :=
  b.exempt || (certificateAnnexed && registered && labelAnnexed && decide (signed ≤ certificateEnds issued classG))

/-- The same certificate, five and a half years old, serves a building of class F and not one of class G. -/
theorem class_G_ages_faster :
    let b : Building := ⟨false, false, false, false, 90, false⟩
    annexOk b true true true ⟨2021, 7, 1⟩ ⟨2026, 12, 1⟩ false = true ∧ annexOk b true true true ⟨2021, 7, 1⟩ ⟨2026, 12, 1⟩ true = false := by decide

/-- A flat of 45 square metres needs a certificate, a detached cabin of the same size does not. -/
theorem small_flat_and_cabin :
    (⟨false, false, false, false, 45, false⟩ : Building).exempt = false ∧ (⟨false, false, false, true, 45, false⟩ : Building).exempt = true := by decide

end SpanishLaw.Civil.RealEstate
