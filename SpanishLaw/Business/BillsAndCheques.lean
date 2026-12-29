import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# Bills of exchange, promissory notes and cheques

Act on bills and cheques: what the paper must say, indorsement, acceptance, guarantee (*aval*), presentation, protest, what can be claimed from whom, defences, limitation, and the special proceedings.
The rules on bills hold for notes as far as art. 96 refers to them.

COVERS L:1985:19 1, 2, 7-8, 10-12, 14-16, 18-23, 27, 29-30, 33, 36-39, 41, 43, 45, 49-51, 55-58, 63, 65, 67, 88, 90-91, 93-97, 106-111, 113, 115, 118, 120, 127-128, 130-132, 134-135, 138-140, 144-149, 156-157, 161
COVERS CC 1170
COVERS L:2000:1 819, 821, 824
COVERS L:2011:16 24
LEFT OUT L:1985:19 3-6, 9, 13, 17, 24-26, 28, 31-32, 34-35, 40, 42, 44, 46-48, 52-54, 59-62, 64, 66, 68-87: domicile, sight and calendar details, notarial procedure, intervention, copies, loss of the paper, force majeure
LEFT OUT L:1985:19 92, 98-105, 112, 114, 116-117, 119, 121-126, 129, 133, 136-137, 141-143, 150-155, 158-160, 162-167: international cases and parallels to the rules on bills
LEFT OUT L:1985:19 10, 11, 23, 27, 30, 39, 45, 51, 55, 63, 95, 107, 108, 110, 111, 130, 144, 146: special clauses, fallbacks for missing places, forms of proof, limits of a power, undated indorsements, several crossings
LEFT OUT L:1985:19 96, 147: which other rules on bills hold for notes and cheques
LEFT OUT L:2000:1 821, 824: appeals, release of the attachment
-/

namespace SpanishLaw.Business.BillsAndCheques

open SpanishLaw.Core

/-! ## The paper -/

inductive Paper where
  /-- *Letra de cambio*. -/
  | bill
  /-- *Pagaré*. -/
  | note
  | cheque
  deriving DecidableEq, Repr

/-- When the paper says that it is payable. -/
inductive DueDate where
  | notStated
  /-- On a fixed day, a time after date, at sight, a time after sight. -/
  | inLegalForm
  /-- Any other due date, or several one after the other (instalments). -/
  | otherOrSuccessive
  deriving DecidableEq, Repr

/-- What the paper says. -/
structure Text where
  /-- The words “letra de cambio”, “pagaré” or “cheque” in the text, in its language. -/
  named : Bool
  /-- A pure and simple order (bill, cheque) or promise (note) to pay a fixed sum. -/
  unconditionalSum : Bool
  /-- Name of the drawee; for a cheque a bank. A note has none. -/
  drawee : Bool
  dueDate : DueDate
  payee : Bool
  /-- Place of payment stated, or a place beside the name of the drawee; for a note the place of issue, for a cheque any place of the fallbacks of art. 107. -/
  placeOfPayment : Bool
  dateOfIssue : Bool
  /-- Place of issue stated, or a place beside the name of the drawer. -/
  placeOfIssue : Bool
  signature : Bool

/-- Whether the paper is valid as what it claims to be. A missing due date makes it payable at sight; a missing payee makes a cheque payable to bearer.
    [L:1985:19 art. 1] «La letra de cambio deberá contener: Primero.–La denominación de letra de cambio inserta en el texto mismo del título expresada en el idioma empleado para su redacción. Segundo.–El mandato puro y simple de pagar una suma determinada en pesetas o moneda extranjera convertible admitida a cotización oficial. Tercero.–El nombre de la persona que ha de pagar, denominada librado.
    Cuarto.–La indicación del vencimiento. Quinto.–El lugar en que se ha de efectuar el pago. Sexto.–El nombre de la persona a quien se ha de hacer el pago o a cuya orden se ha de efectuar. Séptimo.–La fecha y el lugar en que la letra se libra. Octavo.–La firma del que emite la letra, denominado librador.»
    [L:1985:19 art. 2] «El documento que carezca de alguno de los requisitos que se indican en el artículo precedente no se considera letra de cambio, salvo en los casos comprendidos en los párrafos siguientes: a) La letra de cambio cuyo vencimiento no este expresado se considerará pagadera a la vista.»
    [L:1985:19 art. 38] «Las letras de cambio que indiquen otros vencimientos o vencimientos sucesivos serán nulas.» By art. 96 the same holds for notes. A cheque is always payable at sight: [L:1985:19 art. 134] «Cualquier mención contraria se reputa no escrita.»
    [L:1985:19 art. 94] «La promesa pura y simple de pagar una cantidad determinada» «Sexto.–La fecha y el lugar en que se firme el pagaré. Séptimo.–La firma del que emite el título, denominado firmante.» [L:1985:19 art. 95] «El pagaré cuyo vencimiento no esté indicado se considerará pagadero a la vista. b) A falta de indicación especial, el lugar de emisión del título se considerará como lugar del pago»
    [L:1985:19 art. 106] «El nombre del que debe pagar, denominado librado, que necesariamente ha de ser un Banco.» [L:1985:19 art. 107] «El título que carezca de alguno de los requisitos indicados en el artículo precedente no se considera cheque»
    [L:1985:19 art. 111] «El cheque que, en el momento de su presentación al cobro carezca de indicación de tenedor, vale como cheque al portador.» -/
def valid (p : Paper) (t : Text) : Bool :=
  t.named && t.unconditionalSum && t.placeOfPayment && t.dateOfIssue && t.placeOfIssue && t.signature &&
    match p with
    | .bill => t.drawee && t.payee && t.dueDate != .otherOrSuccessive
    | .note => t.payee && t.dueDate != .otherOrSuccessive
    | .cheque => t.drawee

/-- A bill or note to bearer does not exist; a cheque to bearer does. -/
theorem bearer_only_cheque (t : Text) (h : t.payee = false) : valid .bill t = false ∧ valid .note t = false := by
  simp [valid, h]

/-- To leave the due date out does no harm; to write instalments into one bill or note makes it void. -/
theorem missing_due_date_harmless (p : Paper) (t : Text) :
    valid p { t with dueDate := .notStated } = valid p { t with dueDate := .inLegalForm } ∧
    valid .bill { t with dueDate := .otherOrSuccessive } = false ∧ valid .note { t with dueDate := .otherOrSuccessive } = false := by
  refine ⟨by cases p <;> rfl, ?_, ?_⟩ <;> simp [valid]

/-- Which sum counts. `inWords`, `inFigures`: the sums that are written, each at least once or not at all.
    [L:1985:19 art. 7] «Cuando en una letra de cambio figure escrito el importe de la misma en letra y en números será valida la cantidad escrita en letra, en caso de diferencia. La letra de cambio cuyo importe esté escrito varias veces por suma diferente, ya sea en letra, ya sea en números, será valida por la cantidad menor.» The same for a cheque in [L:1985:19 art. 115] «será válido por la cantidad menor.» -/
def sum (inWords inFigures : List NatCents) : Option NatCents := if inWords.isEmpty then inFigures.min? else inWords.min?

theorem words_beat_figures (w : NatCents) (f : List NatCents) : sum [w] f = some w := by simp [sum]

/-- Interest clause: valid only in a bill or note payable at sight or a time after sight, with the rate in it. [L:1985:19 art. 113] «Toda cláusula de intereses en el cheque se reputa no escrita.» For bills: art. 6. -/
def interestClauseValid (p : Paper) (sightBased rateStated : Bool) : Bool := p != .cheque && sightBased && rateStated

/-- A forged signature or one of a person without capacity binds only him not: [L:1985:19 art. 8] «las obligaciones de los demás firmantes no dejarán por eso de ser válidas.»
    Who signs for another without power is himself bound: [L:1985:19 art. 10] «quedará obligado en virtud de la letra.» -/
inductive Signature where
  | genuine
  /-- Forged, of an imaginary person or of one who cannot bind himself. -/
  | invalid
  /-- As a representative without power or beyond it. -/
  | withoutPower
  deriving DecidableEq, Repr

inductive Bound where
  | theNamedPerson | theSigner | nobody
  deriving DecidableEq, Repr

def Signature.binds : Signature → Bound
  | .genuine => .theNamedPerson
  | .invalid => .nobody
  | .withoutPower => .theSigner

/-- After a change of the text each is bound by what he signed. [L:1985:19 art. 93] «En caso de alteración del texto de la letra de cambio los firmantes posteriores a ella quedarán obligados en los términos del texto alterado. Los firmantes anteriores lo estarán en los términos del texto originario» Also for cheques: [L:1985:19 art. 161] «Lo dispuesto en los artículos 91, 92 y 93 es de aplicación al cheque.» -/
def owedAfterAlteration (original altered : NatCents) (signedAfter : Bool) : NatCents := if signedAfter then altered else original

/-! ## Transfer -/

inductive Clause where
  | toOrder
  /-- “No a la orden”. -/
  | notToOrder
  /-- Cheque only. -/
  | bearer
  deriving DecidableEq, Repr

inductive TransferEffect where
  /-- The new holder is free from personal defences against earlier holders. -/
  | asIndorsement
  /-- He gets the rights of the one who transfers, with all defences. -/
  | asAssignment
  deriving DecidableEq, Repr

/-- [L:1985:19 art. 14] «La letra de cambio, aunque no esté expresamente librada a la orden, será trasmisible por endoso. Cuando el librador haya escrito en la letra de cambio las palabras “no a la orden”, o una expresión equivalente, el título no será transmisible, sino en la forma y con los efectos de una cesión ordinaria.»
    [L:1985:19 art. 23] «El endoso posterior al vencimiento, que no podrá ser realizado por el aceptante, producirá los mismos efectos que un endoso anterior. Sin embargo, el endoso posterior al protesto o a la declaración equivalente por falta de pago o al vencimiento del plazo establecido para levantar el protesto no producirá otros efectos que los de una cesión ordinaria.»
    [L:1985:19 art. 120] «El cheque al portador se transmite mediante su entrega o tradición.» [L:1985:19 art. 130] «El endoso posterior al protesto o a una declaración equivalente y el hecho después de la terminación del plazo de presentación, sólo producen los efectos de la cesión ordinaria.» -/
def transferEffect (c : Clause) (afterProtestOrItsTerm : Bool) : TransferEffect :=
  match c with
  | .notToOrder => .asAssignment
  | .bearer | .toOrder => if afterProtestOrItsTerm then .asAssignment else .asIndorsement

/-- Form of an indorsement. [L:1985:19 art. 16] «El endoso deberá escribirse en la letra o en su suplemento y será firmado por el endosante. Será endoso en blanco el que no designe al endosatario o consista simplemente en la firma del endosante. En este ultimo caso, para que el endoso sea válido deberá estar escrito al dorso de la letra de cambio.»
    [L:1985:19 art. 15] «El endoso deberá ser total, puro y simple. Toda condición a la que aparezca subordinado se considerará no escrita. El endoso parcial será nulo.» -/
def indorsementValid (signed onPaper onlySignature onBack partial_ : Bool) : Bool := signed && onPaper && (!onlySignature || onBack) && !partial_

/-- A bare signature on the front is not an indorsement but an *aval*, unless drawee or drawer wrote it. [L:1985:19 art. 36] «La simple firma de una persona puesta en el anverso de la letra de cambio vale como aval, siempre que no se trate de la firma del librado o del librador.» «No producirá efectos cambiarios el aval en documento separado.» [L:1985:19 art. 29] Of the drawee: «La simple firma de éste puesta en el anverso
    de la letra equivale a la aceptación.»
    On a cheque the bank can neither accept nor give an *aval*: [L:1985:19 art. 109] «El cheque no puede ser aceptado.» [L:1985:19 art. 131] «Esta garantía podrá ser prestada por un tercero o por quien ya ha firmado el cheque, pero no por el librado.» [L:1985:19 art. 132] «La simple firma de una persona puesta en el anverso del cheque vale como aval, siempre que no se trate de la firma del librador.» -/
inductive FrontSignature where
  | aval | acceptance | drawer
  /-- Neither: the bank on which a cheque is drawn. -/
  | nothing
  deriving DecidableEq, Repr

/-- `byDrawer`: by the drawer, or the maker of a note, which has no drawee. -/
def frontSignature (p : Paper) (byDrawee byDrawer : Bool) : FrontSignature :=
  if byDrawer then .drawer
  else if byDrawee && p == .bill then .acceptance
  else if byDrawee && p == .cheque then .nothing
  else .aval

/-- For whom an *aval* counts that does not say it: [L:1985:19 art. 36] «se entenderá avalado el aceptante, y en defecto de éste, el librador.» [L:1985:19 art. 96] «se entenderá que éste ha sido al firmante del pagaré.» -/
def avalFor (p : Paper) (accepted : Bool) : FrontSignature := if p == .bill && accepted then .acceptance else .drawer

/-- The holder of an unbroken chain keeps the paper if he got it in good faith, even if another lost it. [L:1985:19 art. 19] «el nuevo tenedor que justifique su derecho en la forma indicada en el párrafo precedente no estará obligado a devolver la letra si la adquirió de buena fe.» [L:1985:19 art. 127] «no estará obligado a devolverlo si lo adquirió de buena fe.» -/
def keepsPaper (unbrokenChainOrBearer goodFaith : Bool) : Bool := unbrokenChainOrBearer && goodFaith

/-! ## Defences -/

inductive Defence where
  /-- Own signature forged, not given or not valid. -/
  | ownDeclarationInvalid
  /-- The holder is not entitled, or a necessary formality of the paper is missing. -/
  | formOrTitle
  /-- The claim from the paper is extinguished (paid, limitation, lapse). -/
  | extinguished
  /-- From dealings with the holder himself. -/
  | personalWithHolder
  /-- From dealings with the drawer or an earlier holder: defective goods, set-off. -/
  | personalWithEarlier
  /-- The paper was filled in against the agreement. -/
  | filledInWrongly
  deriving DecidableEq, Repr

/-- Whether the defence works against the holder. `knowinglyToHarm`: he acted knowingly to the detriment of the debtor when he got the paper; `badFaithOrGross`: bad faith or gross negligence; `linkedConsumer`: a consumer (or his guarantor) signed a bill or note in a linked credit.
    [L:1985:19 art. 67] «El deudor cambiario podrá oponer al tenedor de la letra las excepciones basadas en sus relaciones personales con él. También podrá oponer aquellas excepciones personales que él tenga frente a los tenedores anteriores si al adquirir la letra el tenedor procedió a sabiendas en perjuicio del deudor.» «La inexistencia o falta de validez de su propia declaración cambiaria, incluida la falsedad de la firma.»
    «Frente al ejercicio de la acción cambiaria sólo serán admisibles las excepciones enunciadas en este artículo.»
    [L:1985:19 art. 12] «el incumplimiento de estos acuerdos no podrá alegarse contra el tenedor, a menos que éste haya adquirido la letra de mala fe o con culpa grave.»
    [L:1985:19 art. 22] Also against a holder in pledge «a menos que el tenedor, al recibir la letra, hubiera procedido a sabiendas en perjuicio del deudor.»
    [L:1985:19 art. 20] The rule for all: «no podrá oponer al tenedor excepciones fundadas en sus relaciones personales con el librador o con los tenedores anteriores»
    [L:1985:19 art. 128] For cheques: «a no ser que el tenedor, al adquirir el cheque, haya procedido a sabiendas en perjuicio del deudor.»
    [L:2011:16 art. 24] «si el consumidor y su garante se hubieran obligado cambiariamente mediante la firma en letras de cambio o pagarés, podrán oponer al tenedor al que afecten las mencionadas circunstancias las excepciones que se basen en sus relaciones con el proveedor»
    An *aval* giver cannot use the personal defences of the one he guarantees (art. 37); after a mere assignment or with an indorsement for collection the holder stands in the place of the one before him: `asAssignee`. [L:1985:19 art. 21] «sólo podrán invocar contra el tenedor las excepciones que pudieran alegarse contra el endosante.» -/
def Defence.works (d : Defence) (asAssignee knowinglyToHarm badFaithOrGross linkedConsumer : Bool) : Bool :=
  match d with
  | .ownDeclarationInvalid | .formOrTitle | .extinguished | .personalWithHolder => true
  | .personalWithEarlier => asAssignee || knowinglyToHarm || linkedConsumer
  | .filledInWrongly => asAssignee || badFaithOrGross

/-- The third holder in good faith can claim although the goods were never delivered; from a consumer with a linked credit he cannot. -/
theorem abstract_claim_but_not_from_consumer :
    Defence.works .personalWithEarlier false false false false = false ∧ Defence.works .personalWithEarlier false false false true = true := by decide

/-- [L:1985:19 art. 37] «El avalista responde de igual manera que el avalado, y no podrá oponer las excepciones personales de éste. Será válido el aval aunque la obligación garantizada fuese nula por cualquier causa que no sea la de vicio de forma.» -/
def avalValid (guaranteedValid nullOnlyForForm : Bool) : Bool := guaranteedValid || !nullOnlyForForm

/-! ## Time for presentation and protest -/

/-- Day on which payment can be claimed: [L:1985:19 art. 90] «El pago de una letra de cambio cuyo vencimiento sea en día legalmente considerado como festivo, será exigible el primer día hábil siguiente. A estos efectos son declarados días festivos o inhábiles los no laborables para el personal de las Entidades de crédito.» These days are taken as weekends, national holidays and those that `p` holds.
    [L:1985:19 art. 91] «No se admitirán términos de gracia o cortesía, ni legales ni judiciales.» -/
def payableOn (p : Place) (due : Date) : Date := rollForward p.adminDay searchDays due

/-- Due date a number of months after date or sight. [L:1985:19 art. 41] «computándose los meses de fecha a fecha. Cuando en el mes del vencimiento no hubiere día equivalente al inicial del cómputo se entenderá que el plazo expira el último del mes.» -/
def dueAfterMonths (p : Place) (start : Date) (n : Nat) : Date := payableOn p ((Span.months n).lastDay start)

/-- Last day for the presentation of a bill or note with a fixed due date. Reading adopted here and for the protest: if the due date is a holiday, the days run from the day on which payment can be claimed (art. 90); by the letter of arts. 43 and 51 they
    run from the due date itself and end a working day earlier. [L:1985:19 art. 43] «en el día de su vencimiento, o en uno de los dos días hábiles siguientes.» -/
def presentBillBy (p : Place) (due : Date) : Date := adminDaysExpiry p (payableOn p due) 2

/-- Last day for protest or the equal declaration for want of payment: [L:1985:19 art. 51] «El protesto por falta de pago de una letra de cambio pagadera a fecha fija o a cierto plazo desde su fecha o desde la vista deberá hacerse en uno de los ocho días hábiles siguientes al del vencimiento de la letra de cambio.» -/
def protestBillBy (p : Place) (due : Date) : Date := adminDaysExpiry p (payableOn p due) 8

/-- At sight: [L:1985:19 art. 39] «Deberá presentarse al pago dentro del año siguiente a su fecha. El librador podrá acortar este plazo o fijar uno mas largo.» After sight: [L:1985:19 art. 27] «deberán presentarse a la aceptación en el término de un año a partir de su fecha.» The input `other` is the term set in the bill. -/
def presentSightBillBy (p : Place) (issued : Date) (other : Option Date) : Date :=
  payableOn p (other.getD ((Span.years 1).lastDay issued))

inductive IssuedIn where
  | spain | europe | elsewhere
  deriving DecidableEq, Repr

/-- Days to present a cheque that is payable in Spain. [L:1985:19 art. 135] «El cheque emitido y pagadero en España deberá ser presentado a su pago en un plazo de quince días. El cheque emitido en el extranjero y pagadero en España deberá presentarse en un plazo de veinte días si fue emitido en Europa y sesenta días si lo fue fuera de Europa. Los plazos anteriores se computan a partir del día que consta en el cheque como fecha de
    emisión, no excluyéndose los días inhábiles, pero si el dia del vencimiento lo fuere, se entenderá que el cheque vence el primer día hábil siguiente.» -/
def IssuedIn.days : IssuedIn → Nat
  | .spain => 15
  | .europe => 20
  | .elsewhere => 60

def presentChequeBy (p : Place) (o : IssuedIn) (dateOnCheque : Date) : Date := adminExpiry p dateOnCheque (.days o.days)

/-- Last day for the protest of a cheque or the declaration of the bank or clearing house: [L:1985:19 art. 147] «El protesto o la declaración equivalente debe hacerse antes de la expiración del plazo de la presentación. Si la presentación se efectúa en los ocho últimos días del plazo, el protesto o declaración equivalente puede hacerse en los ocho días hábiles siguientes a la presentación.» -/
def protestChequeBy (p : Place) (o : IssuedIn) (dateOnCheque presented : Date) : Date :=
  let last := presentChequeBy p o dateOnCheque
  if last.addDays (-8) < presented then adminDaysExpiry p presented 8 else last

/-- Whether the bank must pay a cheque presented on `today` with money of the drawer in its hands. A later date on the cheque does not matter: [L:1985:19 art. 134] «El cheque es pagadero a la vista. Cualquier mención contraria se reputa no escrita. El cheque presentado al pago antes del día indicado como fecha de emisión, es pagadero el día de la presentación.»
    [L:1985:19 art. 138] «La revocación de un cheque no produce efectos hasta después de la expiración del plazo de presentación. Si no hay revocación, el librado puede pagar aún después de la expiración de ese plazo. En los casos de pérdida o privación ilegal del cheque, el librador podrá oponerse a su pago.»
    [L:1985:19 art. 139] «Ni la muerte del librador ni su incapacidad ocurrida después de la emisión alteran la eficacia del cheque.» After the term the bank may pay but need not: `none`. -/
def bankPaysCheque (p : Place) (o : IssuedIn) (dateOnCheque today : Date) (revoked lostOrStolenOpposed : Bool) : Option Bool :=
  if lostOrStolenOpposed then some false
  else if today ≤ presentChequeBy p o dateOnCheque then some true
  else if revoked then some false else none

/-- A post-dated cheque can be cashed at once, and revoking it in time does not help. -/
theorem postdated_cheque_payable (p : Place) (o : IssuedIn) (d t : Date) (h : t ≤ presentChequeBy p o d) (r : Bool) :
    bankPaysCheque p o d t r false = some true := by simp [bankPaysCheque, h]

/-- What the bank pays: with too little money the part that there is. [L:1985:19 art. 108] «Si sólo dispone de una provisión parcial estará obligado a entregar su importe.» [L:1985:19 art. 140] «El portador no podrá rechazar un pago parcial.» -/
def bankPays (amount funds : NatCents) : NatCents := min amount funds

/-- Crossed and account-only cheques: [L:1985:19 art. 144] «El librado no podrá pagar el cheque con cruzado general más que a un Banco o a un cliente de aquél.» [L:1985:19 art. 145] «En este caso, el librado sólo podrá abonar el cheque mediante un asiento en su contabilidad.» A breach costs the bank the damage «hasta una suma igual al importe del cheque.» -/
def cashAllowed (crossed accountOnly toBankOrItsClient : Bool) : Bool := !accountOnly && (!crossed || toBankOrItsClient)

/-- Who bears the payment of a forged cheque: [L:1985:19 art. 156] «El daño que resulte del pago de un cheque falso o falsificado será imputado al librado, a no ser que el librador haya sido negligente en la custodia del talonario de cheques, o hubiere procedido con culpa.» -/
def bankBearsForgery (drawerNegligentOrAtFault : Bool) : Bool := !drawerNegligentOrAtFault

/-- A cheque cannot be accepted. [L:1985:19 art. 109] «El cheque no puede ser aceptado.» But the bank can certify it: [L:1985:19 art. 110] «La conformidad deberá expresar la fecha, y será irrevocable.» The bank then keeps the money back for the term. [L:1985:19 art. 33] A bill: «Por la aceptación, el librado se obliga a pagar la letra de cambio a su vencimiento.» [L:1985:19 art. 30] «La aceptación será pura y simple, pero el librado podrá
    limitarla a una parte de la cantidad.» -/
def draweeOwes (p : Paper) (accepted : NatCents) : NatCents :=
  match p with
  | .bill => accepted
  | .note | .cheque => 0

/-! ## Claims -/

inductive Debtor where
  /-- Acceptor of a bill, maker of a note, or his *aval* giver. -/
  | principal
  /-- Drawer of a bill or cheque, or his *aval* giver. -/
  | drawer
  /-- Indorser, or his *aval* giver. -/
  | indorser
  deriving DecidableEq, Repr

/-- Whether the holder has the claim from the paper. `preserved`: presented in time and protest or equal declaration in time, or a clause “sin gastos” that works against this debtor and presentation in time; the order that declares the drawee of a bill insolvent stands in for the protest (art. 51). `coverLost`: after the term the money at the bank was lost through the insolvency of the bank.
    [L:1985:19 art. 49] «A falta de pago, el tenedor, aunque sea el propio librador, tendrá contra el aceptante y su avalista la acción directa derivada de la letra de cambio para reclamar sin necesidad de protesto»
    [L:1985:19 art. 63] «El tenedor perderá todas sus acciones cambiarias contra los endosantes, librador y las demás personas obligadas, con excepción del aceptante y de su avalista, en los casos siguientes» «Cuando, siendo necesario, no se hubiere levantado el protesto o hecho la declaración equivalente por falta de aceptación o de pago.»
    [L:1985:19 art. 97] «El firmante de un pagaré queda obligado de igual manera que el aceptante de una letra de cambio.»
    [L:1985:19 art. 146] «El tenedor conserva sus derechos contra el librador, aunque el cheque no se haya presentado oportunamente o no se haya levantado el protesto o realizado la declaración equivalente. Si después de transcurrido el término de presentación llegare a faltar la provisión de fondos en poder del librado por insolvencia de éste, el tenedor perderá tales derechos.»
    [L:1985:19 art. 11] The drawer cannot exclude his guarantee of payment: «toda cláusula por la cual se exonere de la garantía del pago se considerará como no escrita.» [L:1985:19 art. 118] So for a cheque: «Toda cláusula por la cual se exonere de la garantía del pago se considerará como no escrita.» An indorser can: [L:1985:19 art. 18] «El endosante, salvo cláusula en contrario, garantiza la aceptación y el pago frente a los tenedores posteriores.» -/
def hasClaim (p : Paper) (d : Debtor) (preserved coverLost excluded : Bool) : Bool :=
  match d with
  | .principal => p != .cheque
  | .drawer => match p with
    | .bill => preserved
    | .cheque => preserved || !coverLost
    | .note => false
  | .indorser => preserved && !excluded

/-- Who forgets the protest loses the drawer of a bill, but not the drawer of a cheque, and never the acceptor or the maker of a note. -/
theorem no_protest (e : Bool) :
    hasClaim .bill .drawer false false e = false ∧ hasClaim .cheque .drawer false false e = true ∧
    hasClaim .bill .principal false false e = true ∧ hasClaim .note .principal false false e = true ∧ hasClaim .bill .indorser false false e = false := by
  cases e <;> decide

/-- All who signed owe the whole: [L:1985:19 art. 57] «responden solidariamente frente al tenedor.» [L:1985:19 art. 148] «Los que hubieren librado, endosado o avalado un cheque, responden solidariamente frente al tenedor»
    Recourse before the due date is possible in three cases: [L:1985:19 art. 50] «Cuando se hubiere denegado total o parcialmente la aceptación. b) Cuando el librado, sea o no aceptante, se hallare declarado en concurso o hubiere resultado infructuoso el embargo de sus bienes. c) Cuando el librador de una letra, cuya presentación a la aceptación haya sido prohibida, se hallare declarado en concurso.» -/
def recourseBeforeDue (acceptanceRefused draweeInsolvent drawerInsolventNoAcceptance : Bool) : Bool :=
  acceptanceRefused || draweeInsolvent || drawerInsolventNoAcceptance

/-- What the holder can claim, in cents; `legalRate` in basis points a year, `days` since the due date (bill, note) or the day of presentation (cheque). On a year of 365 days, rounded down: the Act does not say how to count.
    [L:1985:19 art. 58] «Los réditos de la cantidad anterior devengados desde la fecha de vencimiento de la letra calculados al tipo de interés legal del dinero incrementado en dos puntos. Tercero.–Los demás gastos, incluidos los del protesto y los de las comunicaciones.» [L:1985:19 art. 149] «devengados desde el día de la presentación del cheque y calculados al tipo de interés legal del dinero aumentado en dos puntos.» -/
def defaultInterest (amount : NatCents) (legalRate days : Nat) : NatCents := amount * (legalRate + 200) * days / (10000 * 365)

/-- Ten per cent of what is not covered, from the drawer of a cheque only: [L:1985:19 art. 108] «El librador que emite un cheque sin tener provisión de fondos en poder del librado, por la suma en él indicada, deberá pagar al tenedor, además de ésta, el 10 por 100 del importe no cubierto del cheque, y la indemnización de los daños y perjuicios.» -/
def uncoveredPenalty (d : Debtor) (amount funds : NatCents) : NatCents := if d = .drawer then (amount - funds) / 10 else 0

def claim (p : Paper) (d : Debtor) (amount funds costs : NatCents) (legalRate days : Nat) : NatCents :=
  amount - (if p = .cheque then bankPays amount funds else 0) +
    defaultInterest (amount - (if p = .cheque then bankPays amount funds else 0)) legalRate days + costs +
    if p = .cheque then uncoveredPenalty d amount funds else 0

/-- Cheque of 1 000 euros, 400 on the account, claimed at once with legal interest of 3 %: 600 and 60 from the drawer, 600 from an indorser. -/
example : claim .cheque .drawer (euros 1000) (euros 400) 0 300 0 = euros 660 ∧ claim .cheque .indorser (euros 1000) (euros 400) 0 300 0 = euros 600 := by decide

/-- A holder who does not tell his indorser and the drawer of the refusal in eight working days keeps his claim but owes damages. [L:1985:19 art. 55] «dentro del plazo de ocho días hábiles.» «conserva su acción, pero será responsable, si ha lugar, del perjuicio causado por su negligencia, sin que lo reclamado por daños y perjuicios pueda exceder del importe de la letra de cambio.» -/
def noticeDamages (lateNotice : Bool) (damage amount : NatCents) : NatCents := if lateNotice then min damage amount else 0

/-- [L:1985:19 art. 56] The clause “sin gastos” spares the protest, «Si la cláusula hubiere sido escrita por el librador, producirá sus efectos con relación a todos los firmantes; si hubiere sido insertada por un endosante o avalista, sólo causará efecto con relación a éstos.» but «no dispensará al tenedor de presentar la letra dentro de los plazos»
    In a note or cheque it needs a signature of its own: [L:1985:19 art. 96] «las cláusulas facultativas que se incorporen al pagaré, para su validez, deberán venir firmadas expresamente por persona autorizada para su inserción, sin perjuicio de las firmas exigidas en la presente Ley para la validez del título.»
    [L:1985:19 art. 147] «las cláusulas facultativas que se incorporen al cheque, para su validez, deberán venir firmadas expresamente» -/
def protestSpared (p : Paper) (writtenByDrawer thisDebtorWroteIt ownSignature : Bool) : Bool :=
  (writtenByDrawer || thisDebtorWroteIt) && (p == .bill || ownSignature)

/-- A printed “sin gastos” on a note without a second signature does not save the holder who did not protest in time. -/
theorem unsigned_clause_useless (a b : Bool) : protestSpared .note a b false = false := by cases a <;> cases b <;> rfl

/-! ## Limitation -/

inductive Action where
  /-- Against acceptor or maker, from the due date. -/
  | againstPrincipal
  /-- Holder of a bill or note against indorsers and drawer, from the protest, or from the due date with “sin gastos”. -/
  | recourse
  /-- Indorser who paid, against others, from payment or service of the claim on him. -/
  | amongIndorsers
  /-- Holder of a cheque against all, from the end of the term of presentation; and those who paid among themselves. -/
  | cheque
  /-- Unjust enrichment after all claims are lost, from the loss of the claim. -/
  | enrichment
  deriving DecidableEq, Repr

/-- [L:1985:19 art. 88] «Las acciones cambiarias contra el aceptante prescriben a los tres años, contados desde la fecha del vencimiento. Las acciones del tenedor contra los endosantes y contra el librador prescribirán al año, contado desde la fecha del protesto o declaración equivalente, realizados en tiempo hábil, o de la fecha del vencimiento en las letras con cláusulas “sin gastos”. Las acciones de unos endosantes contra los otros y contra
    el librador prescribirán a los seis meses»
    [L:1985:19 art. 157] «Las acciones que corresponden al tenedor contra los endosantes, el librador y los demás obligados prescriben a los seis meses, contados desde la expiración del plazo de presentación.»
    [L:1985:19 art. 65] «exigiéndoles el pago de la cantidad con la que se hubieren enriquecido injustamente en su perjuicio» «La acción de enriquecimiento a favor del tenedor prescribe a los tres años de haberse extinguido la acción cambiaria.» Also for cheques (art. 153). -/
def Action.span : Action → Span
  | .againstPrincipal | .enrichment => .years 3
  | .recourse => .years 1
  | .amongIndorsers | .cheque => .months 6

def Action.lapses (a : Action) (start : Date) : Date := civilExpiry start a.span

/-- A cheque dated 2 March 2026: present it by 17 March, sue by 17 September. -/
theorem cheque_example :
    presentChequeBy .plain .spain ⟨2026, 3, 2⟩ = ⟨2026, 3, 17⟩ ∧ Action.lapses .cheque (presentChequeBy .plain .spain ⟨2026, 3, 2⟩) = ⟨2026, 9, 17⟩ := by decide

/-- A note due on Saturday 28 February 2026 is payable on Monday, to be presented by Wednesday, protested by 12 March, and the maker is bound for three years. -/
theorem note_example :
    payableOn .plain ⟨2026, 2, 28⟩ = ⟨2026, 3, 2⟩ ∧ presentBillBy .plain ⟨2026, 2, 28⟩ = ⟨2026, 3, 4⟩ ∧ protestBillBy .plain ⟨2026, 2, 28⟩ = ⟨2026, 3, 12⟩ ∧
    Action.lapses .againstPrincipal ⟨2026, 2, 28⟩ = ⟨2029, 2, 28⟩ := by decide

/-- FINDING: the drawer is the one who really owes a cheque, as the maker owes a note, but he is free after six months where the maker is bound for three years; art. 157 makes no difference between him and the indorsers, though art. 146 treats him as a main debtor who needs neither presentation in time nor protest. -/
theorem cheque_drawer_free_early :
    hasClaim .cheque .drawer false false false = hasClaim .note .principal false false false ∧
    Action.lapses .cheque ⟨2026, 3, 17⟩ < Action.lapses .againstPrincipal ⟨2026, 3, 17⟩ := by decide

/-! ## The debt behind the paper, and the court -/

/-- Whether the creditor can claim the price again although he took a cheque, bill or note. [CC art. 1170] «La entrega de pagarés a la orden, o letras de cambio u otros documentos mercantiles, sólo producirá los efectos del pago cuando hubiesen sido realizados, o cuando por culpa del acreedor se hubiesen perjudicado. Entre tanto la acción derivada de la obligación primitiva quedará en suspenso.» `refused`: it was presented and not paid. -/
def mayClaimUnderlying (paid prejudicedByCreditor refused : Bool) : Bool := !paid && !prejudicedByCreditor && refused

/-- Special proceedings (*juicio cambiario*). [L:2000:1 art. 819] «Sólo procederá el juicio cambiario si, al incoarlo, se presenta letra de cambio, cheque o pagaré que reúnan los requisitos previstos en la Ley cambiaria y del cheque.»
    [L:2000:1 art. 821] «Requerir al deudor para que pague en el plazo de diez días. 2.ª Ordenar el inmediato embargo preventivo de los bienes del deudor»
    [L:2000:1 art. 824] «en los diez días siguientes al del requerimiento de pago el deudor podrá interponer demanda de oposición al juicio cambiario.» -/
def oppositionBy (p : Place) (demanded : Date) : Date := courtDaysExpiry p false demanded 10

/-- With a paper that lacks a requirement only the claim from the underlying contract is left. -/
def specialProceedings (p : Paper) (t : Text) (originalFiled : Bool) : Bool := valid p t && originalFiled

end SpanishLaw.Business.BillsAndCheques
