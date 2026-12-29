import SpanishLaw.Public.CivilProcedure
import SpanishLaw.Core.Months

/-!
# Order for payment, and proceedings on a bill

The *proceso monitorio* for any debt in money shown by a document, the *juicio cambiario* on a bill of exchange, cheque or promissory note, and the national rules for the
European order for payment. Whether an attempt to settle must come first is in `PreliminaryNegotiation`.

COVERS L:2000:1 812-827, df-23
LEFT OUT L:2000:1 812: papers of a lasting commercial relation, which only add to the others
LEFT OUT L:2000:1 813: when the debtor is found in another district the case ends and can be begun again there
LEFT OUT L:2000:1 814: form of the petition
LEFT OUT L:2000:1 815: service of the order
LEFT OUT L:2000:1 818: evidence and course of the trial after an opposition
LEFT OUT L:2000:1 822: how the payment is made
LEFT OUT L:2000:1 827: attachment while the judgment is under appeal
LEFT OUT L:2000:1 df-23: forms, review and service under the European regulation
LEFT OUT L:1985:19 67: personal defences are only named here; the conditions of the instruments belong to commercial law
-/

namespace SpanishLaw.Public.PaymentOrder

open SpanishLaw.Core
open SpanishLaw.Public.CivilProcedure

/-! ## Conditions of the order for payment -/

/-- [L:2000:1 art. 812] «Podrá acudir al proceso monitorio quien pretenda de otro el pago de deuda dineraria de cualquier importe, líquida, determinada, vencida y exigible»
    «que aparezcan firmados por el deudor» «Mediante facturas, albaranes de entrega, certificaciones, telegramas, telefax o cualesquiera otros documentos que, aun unilateralmente creados
    por el acreedor, sean de los que habitualmente documentan los créditos y deudas en relaciones de la clase que aparezca existente entre acreedor y deudor»
    «Cuando la deuda se acredite mediante certificaciones de impago de cantidades debidas en
    concepto de gastos comunes de Comunidades de propietarios de inmuebles urbanos.» -/
inductive Evidence where
  | signedByDebtor
  /-- Invoice, delivery note and the like, made by the creditor alone. -/
  | usualDocument
  | condominiumCertificate
  /-- Nothing in writing, or a paper not usual in such dealings. -/
  | none
  deriving DecidableEq, Repr

structure Debt where
  amount : NatCents
  inMoney : Bool
  liquidAndDue : Bool
  evidence : Evidence
  deriving DecidableEq, Repr

def orderOpen (d : Debt) : Bool := d.inMoney && d.liquidAndDue && decide (d.evidence ≠ .none)

/-- No ceiling: the same debt can be claimed at any amount. -/
theorem no_ceiling (d : Debt) (a : NatCents) : orderOpen { d with amount := a } = orderOpen d := rfl

/-- The creditor's own invoice opens the way, unsigned. -/
theorem invoice_is_enough (a : NatCents) : orderOpen ⟨a, true, true, .usualDocument⟩ = true := rfl

/-- Courts that the creditor can choose. A clause on jurisdiction is void of effect.
    [L:2000:1 art. 813] «Será exclusivamente competente para el proceso monitorio el Juzgado de Primera Instancia del domicilio o residencia del deudor o, si no fueren conocidos, el del
    lugar en que el deudor pudiera ser hallado» «salvo que se trate de la reclamación de deuda a que se refiere el número 2.º del apartado 2 del artículo 812, en cuyo caso será también
    competente el Juzgado del lugar en donde se halle la finca, a elección del solicitante» «no serán de aplicación las normas sobre sumisión expresa o tácita» -/
inductive Court where
  | domicileOfDebtor
  | placeOfProperty
  | agreedInContract
  | domicileOfCreditor
  deriving DecidableEq, Repr

def competent (e : Evidence) : Court → Bool
  | .domicileOfDebtor => true
  | .placeOfProperty => decide (e = .condominiumCertificate)
  | _ => false

theorem clause_never_works (e : Evidence) : competent e .agreedInContract = false := by cases e <;> rfl

/-- Neither lawyer nor *procurador* for the petition, at any amount; the opposition follows the general limit.
    [L:2000:1 art. 814] «Para la presentación de la petición inicial del procedimiento monitorio no será preciso valerse de procurador y abogado.»
    [L:2000:1 art. 818] «El escrito de oposición deberá ir firmado por abogado y procurador cuando su intervención fuere necesaria por razón de la cuantía, según las reglas
    generales.» -/
def oppositionNeedsLawyer (amount : NatCents) : Bool := decide (selfRepresentationLimit < amount)

theorem creditor_alone_debtor_with_lawyer :
    withoutLawyer .paymentOrderPetition = true ∧ oppositionNeedsLawyer (euros 2001) = true ∧ oppositionNeedsLawyer (euros 2000) = false := by decide

/-! ## Control before the order -/

/-- What the judge may propose: a lower sum when the papers show one, or the sum without the terms that seem unfair.
    [L:2000:1 art. 815] «mediante auto podrá plantear al peticionario aceptar o rechazar una propuesta de requerimiento de pago por el importe inferior al inicialmente solicitado que
    especifique» «si se considerase que la deuda se funda en un contrato celebrado entre un empresario o profesional y un consumidor o usuario, el letrado o letrada de la Administración de
    Justicia, previamente a efectuar el requerimiento de pago, dará cuenta al juez o jueza» «una propuesta de requerimiento de pago por el importe que resultara de excluir de la cantidad
    reclamada la cuantía derivada de la aplicación de la cláusula» -/
def proposal (claimed notShown fromUnfairTerms : NatCents) : NatCents := claimed - notShown - fromUnfairTerms

/-- Answer of the creditor within ten days. -/
inductive Answer where
  | accepts
  | silent
  | rejects
  deriving DecidableEq, Repr

/-- Sum for which the debtor is asked to pay; `none` if the creditor is out of these proceedings and keeps only the ordinary claim.
    [L:2000:1 art. 815] «el demandante deberá aceptar o rechazar la propuesta formulada en el plazo de diez días, entendiéndose aceptada si dejara transcurrir el plazo sin realizar
    manifestación alguna» «En ningún caso se entenderá la aceptación del demandante como renuncia parcial a su pretensión, pudiendo ejercitar la parte no satisfecha únicamente en el
    procedimiento declarativo que corresponda.» «En otro caso se tendrá al demandante por desistido» -/
def orderedSum (proposed : NatCents) : Answer → Option NatCents
  | .accepts | .silent => some proposed
  | .rejects => none

theorem silence_accepts (p : NatCents) : orderedSum p .silent = orderedSum p .accepts := rfl

/-! ## After the order -/

/-- [L:2000:1 art. 815] «requerirá al deudor para que, en el plazo de veinte días, pague al peticionario, acreditándolo ante el tribunal, o comparezca ante éste y alegue de forma fundada y
    motivada, en escrito de oposición, las razones» -/
def answerUntil (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified 20

/-- What the debtor does within the twenty days. -/
inductive Reaction where
  | pays
  | silent
  | opposes
  /-- Admits a part and opposes the rest (*pluspetición*). -/
  | opposesInPart (admitted : NatCents)
  deriving DecidableEq, Repr

inductive Next where
  | closed
  /-- Enforcement as of a judgment, on simple request, without the wait of twenty days. -/
  | enforcement
  | oralTrial
  /-- The creditor must file the claim that fits the case within a month: an ordinary one, but an oral one where the matter commands it, as for the charges of a condominium. -/
  | claimWithinMonth
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 817] «Si el deudor atendiere el requerimiento de pago, tan pronto como lo acredite, el Letrado de la Administración de Justicia acordará el archivo de las actuaciones.»
    [L:2000:1 art. 816] «Si el deudor no atendiere el requerimiento de pago o no compareciere» «bastando para ello con la mera solicitud, sin necesidad de que transcurra el plazo de veinte
    días previsto en el artículo 548 de esta Ley»
    [L:2000:1 art. 818] «Cuando la cuantía de la pretensión no excediera de la propia del juicio verbal» «En todo caso, cuando se reclamen rentas o cantidades debidas por el arrendatario de
    finca urbana y éste formulare oposición, el asunto se resolverá definitivamente por los trámites del juicio verbal, cualquiera que sea su cuantía.» -/
def next (amount : NatCents) (rentOfUrbanLease : Bool) : Reaction → Next
  | .pays => .closed
  | .silent => .enforcement
  | .opposes | .opposesInPart _ => if rentOfUrbanLease || decide (amount ≤ oralLimit) then .oralTrial else .claimWithinMonth

/-- Whoever stays silent has the debt enforced, whatever its amount and however weak the paper. -/
theorem silence_makes_a_title (a : NatCents) (r : Bool) : next a r .silent = .enforcement := rfl

/-- The part that is admitted can be enforced at once. [L:2000:1 art. 818] «se actuará respecto de la cantidad reconocida como debida conforme a lo que dispone el apartado segundo del artículo 21
    de la presente Ley» -/
def enforceableAtOnce : Reaction → NatCents → NatCents
  | .opposesInPart admitted, claimed => min admitted claimed
  | .silent, claimed => claimed
  | _, _ => 0

/-- After enforcement neither side can go back to the debt.
    [L:2000:1 art. 816] «el solicitante del proceso monitorio y el deudor ejecutado no podrán pretender ulteriormente en proceso ordinario la cantidad reclamada en el monitorio o la devolución
    de la que con la ejecución se obtuviere. Desde que se dicte el auto despachando ejecución la deuda devengará el interés a que se refiere el artículo 576.» -/
def laterClaimOpen (enforcementOrdered : Bool) : Bool := !enforcementOrdered

/-- What becomes of the case if the creditor does nothing after the opposition. -/
inductive Fate where
  | goesOn
  | endsWithCostsOnCreditor
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 818] «quien podrá impugnarla por escrito en el plazo de diez días. Presentado el escrito de impugnación o transcurrido el plazo sin haberse efectuado» «si el peticionario no
    interpusiera la demanda correspondiente dentro del plazo de un mes desde el traslado del escrito de oposición, el letrado o la letrada de la Administración de Justicia dictará decreto
    sobreseyendo las actuaciones y condenando en costas al acreedor» -/
def creditorSilent (amount : NatCents) (rent : Bool) : Fate :=
  if next amount rent .opposes = .claimWithinMonth then .endsWithCostsOnCreditor else .goesOn

/-- FINDING: one cent decides what the same silence of the creditor means. With an opposition against 15 000 euros the case goes on to trial by itself; against 15 000,01 euros it is dismissed after a month and the
    creditor pays the costs. -/
theorem silence_of_creditor_cliff :
    creditorSilent (euros 15000) false = .goesOn ∧ creditorSilent (euros 15000 + 1) false = .endsWithCostsOnCreditor := by decide

/-- For rent the trial is oral at any amount, and the landlord need not sue again. -/
theorem rent_never_lapses (a : NatCents) : creditorSilent a true = .goesOn := by simp [creditorSilent, next]

/-- Month to sue, from the notice of the opposition. -/
def sueUntil (p : Place) (noticeOfOpposition : Date) : Date := courtExpiry p false noticeOfOpposition (.months 1)

/-- Order served on 1 July 2026: the twenty days end on 29 July; served on 10 July, on 7 September. -/
theorem order_examples : answerUntil .plain ⟨2026, 7, 1⟩ = ⟨2026, 7, 29⟩ ∧ answerUntil .plain ⟨2026, 7, 10⟩ = ⟨2026, 9, 7⟩ := by decide

/-! ## European order for payment -/

/-- Days to oppose. Working and other days count alike; how the regulation on time limits moves the last day is not in this text.
    [L:2000:1 art. df-23] «El demandado podrá presentar en el plazo de treinta días desde la notificación del requerimiento escrito de oposición» «sin que se excluyan los días inhábiles» -/
def europeanOppositionUntil (notified : Date) : Date := notified.addDays 30

/-- August runs against the debtor in the European order and not in the national one. -/
theorem european_runs_in_august :
    europeanOppositionUntil ⟨2026, 7, 31⟩ = ⟨2026, 8, 30⟩ ∧ answerUntil .plain ⟨2026, 7, 31⟩ = ⟨2026, 9, 28⟩ := by decide

/-- Papers with the petition. [L:2000:1 art. df-23] «sin necesidad de aportar documentación alguna, que en su caso será inadmitida, a excepción de las peticiones de requerimiento europeo de pago que se basen en un
    contrato entre un empresario o profesional y un consumidor o usuario, cuando el juez lo solicite a fin de poder ejercer de oficio el control de abusividad de las cláusulas» -/
def papersNeeded (consumerContract askedByJudge : Bool) : Bool := consumerContract && askedByJudge

/-! ## Proceedings on a bill -/

/-- [L:2000:1 art. 819] «Sólo procederá el juicio cambiario si, al incoarlo, se presenta letra de cambio, cheque o pagaré que reúnan los requisitos previstos en la Ley cambiaria y del
    cheque.» [L:2000:1 art. 820] «Será competente para el juicio cambiario el Juzgado de Primera Instancia del domicilio del demandado.» «No serán aplicables las normas sobre sumisión expresa o
    tácita» -/
def billProceedingsOpen (instrumentPresented meetsRequirements : Bool) : Bool := instrumentPresented && meetsRequirements

/-- Ten court days to pay or to file the opposition, which is a claim; the goods are attached before.
    [L:2000:1 art. 821] «Requerir al deudor para que pague en el plazo de diez días.» «Ordenar el inmediato embargo preventivo de los bienes del deudor»
    [L:2000:1 art. 824] «Sin perjuicio de lo establecido en el artículo anterior, en los diez días siguientes al del requerimiento de pago el deudor podrá interponer demanda de oposición al juicio
    cambiario.»
    [L:2000:1 art. 825] «Cuando el deudor no interpusiera demanda de oposición en el plazo establecido, el Tribunal despachará ejecución por las cantidades reclamadas» -/
def billOppositionUntil (p : Place) (askedToPay : Date) : Date := courtDaysExpiry p false askedToPay 10

theorem half_the_time_on_a_bill : billOppositionUntil .plain ⟨2026, 6, 1⟩ = ⟨2026, 6, 15⟩ ∧ answerUntil .plain ⟨2026, 6, 1⟩ = ⟨2026, 6, 29⟩ := by decide

/-- Lifting the attachment because the signature is denied.
    [L:2000:1 art. 823] «dentro de los cinco días siguientes a aquel en que se le requirió de pago y negare categóricamente la autenticidad de su firma o alegare falta absoluta de representación,
    podrá el tribunal» «hayan sido intervenidos, con expresión de la fecha, por corredor de comercio colegiado o las respectivas firmas estén legitimadas en la propia letra por notario» «en el
    protesto o en el requerimiento notarial de pago no hubiere negado categóricamente la autenticidad de su firma» «hubiera reconocido su firma judicialmente o en documento público» -/
structure SignatureDenied where
  withinFiveDays : Bool
  signatureCertified : Bool
  notDeniedAtProtest : Bool
  acknowledgedBefore : Bool
  /-- What the court makes of the circumstances and papers. -/
  convincing : Finding
  deriving DecidableEq, Repr

def attachmentLifted (s : SignatureDenied) : Option Bool :=
  if !s.withinFiveDays || s.signatureCertified || s.notDeniedAtProtest || s.acknowledgedBefore then some false
  else s.convincing.decide true false

theorem silence_at_protest_binds (s : SignatureDenied) (h : s.notDeniedAtProtest = true) : attachmentLifted s = some false := by
  simp [attachmentLifted, h]

/-- Defences on a bill. [L:2000:1 art. 824] «todas las causas o motivos de oposición previstos en el artículo 67 de la Ley cambiaria y del cheque»
    [L:1985:19 art. 67] «si al adquirir la letra el tenedor procedió a sabiendas en perjuicio del deudor» «La inexistencia o falta de validez de su propia declaración cambiaria, incluida la falsedad de
    la firma.» «La falta de legitimación del tenedor o de las formalidades necesarias de la letra de cambio» «La extinción del crédito cambiario» «sólo serán admisibles las excepciones enunciadas
    en este artículo» -/
inductive Defence where
  | ownSignatureInvalid
  | holderNotEntitledOrFormMissing
  | billExtinguished
  /-- From the dealings with the holder himself, such as goods not delivered. -/
  | personalWithHolder
  | personalWithEarlierHolder (holderActedKnowinglyToHarm : Bool)
  | other
  deriving DecidableEq, Repr

def admitted : Defence → Bool
  | .personalWithEarlierHolder knowingly => knowingly
  | .other => false
  | _ => true

/-- A buyer who signed a note can plead the defective goods against the seller, but not against a holder in good faith. -/
theorem note_in_other_hands : admitted .personalWithHolder = true ∧ admitted (.personalWithEarlierHolder false) = false := by decide

/-- Costs when the debtor pays as soon as he is asked. On a bill they are his; for the order for payment the chapter names no costs.
    [L:2000:1 art. 822] «pero las costas serán de cargo del deudor» -/
def costsOnPromptPayment (onBill : Bool) : Bool := onBill

/-- What the final judgment on the bill closes: everything that could have been pleaded in it.
    [L:2000:1 art. 827] «respecto de las cuestiones que pudieron ser en él alegadas y discutidas, pudiéndose plantear las cuestiones restantes en el juicio correspondiente» -/
def closedByBillJudgment (d : Defence) : Bool := admitted d

/-- If a hearing is held and the debtor stays away he loses the opposition, while without the creditor it is decided unheard.
    [L:2000:1 art. 826] «si no compareciere el deudor, el tribunal le tendrá por desistido de la oposición» «Si no compareciere el acreedor, el tribunal resolverá sin oírle sobre la oposición.» -/
def absentAtHearing (debtor : Bool) : Option Next := if debtor then some .enforcement else none

end SpanishLaw.Public.PaymentOrder
