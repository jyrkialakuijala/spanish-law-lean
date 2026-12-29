import SpanishLaw.Business.Companies

/-!
# Participations and shares: classes, transfer, usufruct, pledge

The *participaciones* of an S.L. and the *acciones* of an S.A. as law and statutes may shape them, and the limits on their transfer. Own shares and
financial assistance are in `Business/OwnShares`. Listed companies have further rules (art. 495 and following) that are not modelled.

COVERS RDLEG:2010:1 90-133
LEFT OUT RDLEG:2010:1 91, 92, 93: shares confer membership and its minimum rights; participations are no securities
LEFT OUT RDLEG:2010:1 114, 115, 117, 118, 119, 121, 122: contents, replacement and book-entry form of certificates, limited rights, proof of holding
LEFT OUT RDLEG:2010:1 131, 133: means of payment between usufructuary and owner; attachment follows art. 132
-/

namespace SpanishLaw.Business.Shares

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Equality and privileges -/

/-- [RDLEG:2010:1 art. 90] «son partes alícuotas, indivisibles y acumulables del capital social»
    [RDLEG:2010:1 art. 94] «Las participaciones sociales y las acciones atribuyen a los socios los mismos derechos, con las excepciones establecidas al
    amparo de la ley.» «Cuando dentro de una clase se constituyan varias series, todas las que integren una serie deberán tener igual valor
    nominal.»
    [RDLEG:2010:1 art. 97] «La sociedad deberá dar un trato igual a los socios que se encuentren en condiciones idénticas.» -/
def seriesValid (nominalValues : List NatCents) : Bool :=
  match nominalValues with
  | [] => true
  | v :: vs => vs.all (· == v)

/-- Something a share or participation is to give beyond the ordinary ones. -/
inductive Privilege where
  | preferredDividend
  | interest
  /-- Votes out of proportion to the nominal value. -/
  | votes
  /-- Pre-emption out of proportion to the nominal value. -/
  | preemption
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 96] «No es válida la creación de participaciones sociales ni la emisión de acciones con derecho a percibir un interés, cualquiera
    que sea la forma de su determinación.» «No podrán emitirse acciones que de forma directa o indirecta alteren la proporcionalidad entre el valor
    nominal y el derecho de voto o el derecho de preferencia.» «No podrán crearse participaciones sociales que de forma directa o indirecta alteren la
    proporcionalidad entre el valor nominal y el derecho de preferencia.» Listed companies may provide for loyalty votes (art. 527 ter); not
    modelled. -/
def Privilege.allowed (p : Privilege) (k : Kind) : Bool :=
  match p with
  | .preferredDividend => true
  | .interest | .preemption => false
  | .votes => !k.stockRules

/-- Plural votes are the one point where the two types differ. -/
theorem only_votes_differ (p : Privilege) : p.allowed .limited ≠ p.allowed .stock ↔ p = .votes := by cases p <;> decide

/-- Whether the others may be paid a dividend. [RDLEG:2010:1 art. 95] «las demás participaciones sociales o acciones no podrán recibir dividendos con cargo a
    los beneficios mientras no haya sido satisfecho el dividendo privilegiado correspondiente al ejercicio» -/
def ordinaryDividendAllowed (preferredDue preferredPaid : NatCents) : Bool := decide (preferredDue ≤ preferredPaid)

/-- [RDLEG:2010:1 art. 95] «La sociedad, salvo que sus estatutos dispongan otra cosa, estará obligada a acordar el reparto de ese dividendo si existieran
    beneficios distribuibles.» -/
def mustDistributePreferred (distributableProfit : NatCents) (statutesSayOtherwise : Bool) : Bool :=
  decide (0 < distributableProfit) && !statutesSayOtherwise

/-! ## Without vote -/

/-- [RDLEG:2010:1 art. 98] «Las sociedades de responsabilidad limitada podrán crear participaciones sociales sin derecho de voto por un importe nominal no
    superior a la mitad del capital y las sociedades anónimas podrán emitir acciones sin derecho de voto por un importe nominal no superior a la mitad del
    capital social desembolsado.» -/
def nonVotingAllowed (k : Kind) (nonVoting capital paidCapital : NatCents) : Bool :=
  decide (2 * nonVoting ≤ if k.stockRules then paidCapital else capital)

/-- Without the statutes' minimum dividend the duty to distribute has no measure. [RDLEG:2010:1 art. 99] «tendrán derecho a percibir el dividendo anual
    mínimo, fijo o variable, que establezcan los estatutos sociales. Una vez acordado el dividendo mínimo, sus titulares tendrán derecho al mismo
    dividendo que corresponda a las participaciones sociales o a las acciones ordinarias.» «Existiendo beneficios distribuibles, la sociedad está obligada a
    acordar el reparto del dividendo mínimo» «Mientras no se satisfaga el dividendo mínimo, las participaciones y acciones sin voto tendrán este derecho en
    igualdad de condiciones que las ordinarias» -/
def nonVotingDividend (minimum ordinary distributable : NatCents) : NatCents := min distributable minimum + ordinary

/-- Last financial year in which a minimum dividend left unpaid for want of profits must be made good. [RDLEG:2010:1 art. 99] «la parte de dividendo mínimo no pagada deberá ser satisfecha
    dentro de los cinco ejercicios siguientes» -/
def minimumDividendCaughtUpBy (financialYear : Nat) : Nat := financialYear + 5

/-- Whether holders without vote may vote: while the minimum dividend stays unpaid, and while no ordinary shares are left. Reading adopted: "este derecho" in arts. 99.3 and 100.2, which has
    no antecedent there, is the right to vote. [RDLEG:2010:1 art. 100] «Cuando en virtud de la reducción del capital se amorticen todas las participaciones sociales o todas las acciones
    ordinarias, las sin voto tendrán este derecho hasta que se restablezca la proporción prevista legalmente con las ordinarias.» -/
def nonVotingMayVote (minimumDue minimumPaid : NatCents) (ordinaryAllCancelled proportionRestored : Bool) : Bool :=
  decide (minimumPaid < minimumDue) || (ordinaryAllCancelled && !proportionRestored)

/-- How far a reduction for losses touches them. [RDLEG:2010:1 art. 100] «Las participaciones sociales y las acciones sin voto no quedarán afectadas por la
    reducción del capital social por pérdidas, cualquiera que sea la forma en que se realice, sino cuando la reducción supere el valor nominal de las
    restantes.» «deberá restablecerse esa proporción en el plazo máximo de dos años. En caso contrario, procederá la disolución de la sociedad.» -/
def lossBorneByNonVoting (reduction ordinary : NatCents) : NatCents := reduction - ordinary

/-- [RDLEG:2010:1 art. 101] «las participaciones sociales sin voto conferirán a su titular el derecho a obtener el reembolso de su valor antes de que se
    distribuya cantidad alguna a las restantes» In the S.A. it is the paid-up value. -/
def liquidationToNonVotingFirst (surplus value : NatCents) : NatCents := min surplus value

/-- In a loss the voting shares bear everything until they are used up; in a liquidation they get nothing before the others are repaid. -/
theorem non_voting_come_first (r ord surplus value : NatCents) :
    (r ≤ ord → lossBorneByNonVoting r ord = 0) ∧ (surplus ≤ value → surplus - liquidationToNonVotingFirst surplus value = 0) := by
  unfold lossBorneByNonVoting liquidationToNonVotingFirst NatCents at *; omega

/-- [RDLEG:2010:1 art. 102] «salvo lo dispuesto en los artículos anteriores» they have the other rights of the ordinary shares. «Las acciones sin voto no podrán
    agruparse a los efectos de la designación de vocales del Consejo de administración por el sistema de representación proporcional.» -/
def countForProportionalSeats (nonVoting : Bool) : Bool := !nonVoting

/-- [RDLEG:2010:1 art. 103] «Toda modificación estatutaria que lesione directa o indirectamente los derechos de las participaciones sociales o de acciones sin voto
    exigirá el acuerdo de la mayoría de las participaciones sociales o de las acciones sin voto afectadas.» -/
def harmfulAmendmentAllowed (inFavour affected : Nat) : Bool := decide (affected < 2 * inFavour)

/-! ## Books and form -/

/-- Whom the company treats as member. [RDLEG:2010:1 art. 104] «La sociedad sólo reputará socio a quien se halle inscrito en dicho libro.»
    [RDLEG:2010:1 art. 116] «La sociedad solo reputará accionista a quien se halle inscrito en dicho libro.» The second is for registered shares only. -/
def treatedAsMember (inBook : Bool) : Bool := inBook

/-- Last day on which the interested person can oppose a correction of the book.
    [RDLEG:2010:1 art. 104] «si los interesados no se hubieran opuesto a la rectificación en el plazo de un mes desde la notificación fehaciente del propósito de
    proceder a la misma»
    [RDLEG:2010:1 art. 116] «estos no hayan manifestado su oposición durante los treinta días siguientes a la notificación» -/
def correctionOppositionUntil (k : Kind) (notified : Date) : Date :=
  civilExpiry notified (if k.stockRules then .days 30 else .months 1)

/-- [RDLEG:2010:1 art. 105] «Cualquier socio podrá examinar el Libro registro de socios» -/
def mayInspectBook (isMember : Bool) : Bool := isMember

/-- What is done to a participation. -/
inductive Dealing where
  | transfer
  | pledge
  | otherLimitedRight
  deriving DecidableEq, Repr

inductive Form where
  | privateWriting
  /-- *Documento público*: also a notarial *póliza*. -/
  | publicDocument
  /-- *Escritura pública*. -/
  | notarialDeed
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 106] «La transmisión de las participaciones sociales, así como la constitución del derecho real de prenda sobre las mismas, deberán constar
    en documento público. La constitución de derechos reales diferentes del referido en el párrafo anterior sobre las participaciones sociales deberá constar en
    escritura pública.» -/
def Dealing.formSuffices (d : Dealing) (f : Form) : Bool :=
  match d, f with
  | _, .privateWriting => false
  | .otherLimitedRight, .publicDocument => false
  | _, _ => true

/-- [RDLEG:2010:1 art. 106] «El adquirente de las participaciones sociales podrá ejercer los derechos de socio frente a la sociedad desde que ésta tenga conocimiento de
    la transmisión o constitución del gravamen.» -/
def acquirerMayActFrom (companyKnew : Option Date) : Option Date := companyKnew

/-- FINDING: the company is to treat as member only who is entered in the book, but the acquirer can use the rights of a member as soon as the company knows of the
    transfer. [RDLEG:2010:1 art. 104] «La sociedad sólo reputará socio a quien se halle inscrito en dicho libro.» Between knowledge and entry the two articles give
    opposite answers; the law does not say which prevails. -/
theorem known_but_not_entered (d : Date) : treatedAsMember false = false ∧ acquirerMayActFrom (some d) = some d := ⟨rfl, rfl⟩

/-- When certificates must be registered ones. [RDLEG:2010:1 art. 113] «revestirán necesariamente la forma nominativa mientras no haya sido enteramente desembolsado su
    importe, cuando su transmisibilidad esté sujeta a restricciones, cuando lleven aparejadas prestaciones accesorias o cuando así lo exijan disposiciones
    especiales» -/
def bearerAllowed (fullyPaid restricted ancillaryDuties specialLaw : Bool) : Bool := fullyPaid && !restricted && !ancillaryDuties && !specialLaw

/-- [RDLEG:2010:1 art. 120] «Mientras no se hayan impreso y entregado los títulos, la transmisión de acciones procederá de acuerdo con las normas sobre la cesión de
    créditos y demás derechos incorporales.» «Las acciones nominativas también podrán transmitirse mediante endoso» -/
inductive ShareTransfer where
  | assignment
  | delivery
  | endorsement
  deriving DecidableEq, Repr

def transferMode (certificatesDelivered bearer : Bool) : List ShareTransfer :=
  if !certificatesDelivered then [.assignment] else if bearer then [.delivery] else [.assignment, .endorsement]

/-! ## Transfer of participations of an S.L. between living persons -/

inductive Acquirer where
  | member
  | spouse
  | ascendantOrDescendant
  /-- [RDLEG:2010:1 art. 107] «sociedades pertenecientes al mismo grupo que la transmitente» -/
  | companyOfSameGroup
  /-- Anybody else, also a brother or a partner without marriage. -/
  | other
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 107] «Salvo disposición contraria de los estatutos, será libre la transmisión voluntaria de participaciones por actos inter vivos entre socios, así
    como la realizada en favor del cónyuge, ascendiente o descendiente del socio o en favor de sociedades pertenecientes al mismo grupo que la transmitente. En los demás
    casos, la transmisión está sometida a las reglas y limitaciones que establezcan los estatutos y, en su defecto, las establecidas en esta ley.» -/
def Acquirer.free (a : Acquirer) : Bool := decide (a ≠ .other)

/-- What the statutes say on voluntary transfers between living persons. -/
inductive TransferClause where
  /-- Nothing. -/
  | silent
  /-- Their own rule of consent or pre-emption, for all acquirers or only for outsiders. -/
  | ownRule (alsoForFreeAcquirers : Bool)
  /-- Clauses that make the transfer practically free. -/
  | practicallyFree
  /-- Who offers some must sell a different number. -/
  | differentNumber
  /-- No transfer, for ever. -/
  | prohibition (exitAtAnyTime consentOfAll : Bool)
  /-- No transfer, or no withdrawal, for `months` from the formation, or from the deed of the increase that created the participations. -/
  | temporaryProhibition (months : Nat)
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 108] «Serán nulas las cláusulas estatutarias que hagan prácticamente libre la transmisión voluntaria de las participaciones sociales por actos inter
    vivos.» «Serán nulas las cláusulas estatutarias por las que el socio que ofrezca la totalidad o parte de sus participaciones quede obligado a transmitir un número
    diferente al de las ofrecidas.» «Sólo serán válidas las cláusulas que prohíban la transmisión voluntaria de las participaciones sociales por actos inter vivos, si los
    estatutos reconocen al socio el derecho a separarse de la sociedad en cualquier momento. La incorporación de estas cláusulas a los estatutos sociales exigirá el
    consentimiento de todos los socios.» «No obstante lo establecido en el apartado anterior, los estatutos podrán impedir la transmisión voluntaria de las
    participaciones por actos inter vivos, o el ejercicio del derecho de separación, durante un período de tiempo no superior a cinco años» -/
def TransferClause.valid : TransferClause → Bool
  | .silent | .ownRule _ => true
  | .practicallyFree | .differentNumber => false
  | .prohibition exit consent => exit && consent
  | .temporaryProhibition m => decide (m ≤ 60)

/-- End of a temporary prohibition. [RDLEG:2010:1 art. 108] «a contar desde la constitución de la sociedad, o para las participaciones procedentes de una ampliación de capital, desde el otorgamiento de la
    escritura pública de su ejecución». -/
def prohibitionEnds (start : Date) (months : Nat) : Date := civilExpiry start (.months months)

/-- A void clause leaves the statutes without a rule. -/
def TransferClause.effective (c : TransferClause) : TransferClause := if c.valid then c else .silent

theorem effective_is_valid (c : TransferClause) : c.effective.valid = true := by
  unfold TransferClause.effective; split
  · assumption
  · rfl

/-- What governs a transfer. -/
inductive Regime where
  | free
  | statutes
  /-- The rules of art. 107.2: notice, consent of the meeting, substitute acquirer. -/
  | statutory
  | forbidden
  deriving DecidableEq, Repr

/-- The regime of a transfer. `withinTerm`: the months of a temporary prohibition are still running. Ancillary duties call for an authorisation of their
    own (`Business/Contributions`). -/
def regime (c : TransferClause) (a : Acquirer) (withinTerm : Bool) : Regime :=
  match c.effective with
  | .ownRule true => .statutes
  | .ownRule false => if a.free then .free else .statutes
  | .prohibition _ _ => .forbidden
  | .temporaryProhibition _ => if withinTerm then .forbidden else if a.free then .free else .statutory
  | _ => if a.free then .free else .statutory

/-- A clause that sets the transfer free is void and brings back the consent of the meeting for outsiders; one that lets a member go only at the price of
    selling everything does the same. -/
theorem void_clauses_fall_back (w : Bool) :
    regime .practicallyFree .other w = .statutory ∧ regime .differentNumber .other w = .statutory ∧
    regime (.prohibition false true) .other w = .statutory ∧ regime (.temporaryProhibition 61) .other w = .statutory := by
  cases w <;> decide

/-- Nothing in the law makes a sale to a sibling free: it needs the consent of the meeting, one to a grandchild does not. -/
theorem family_example : regime .silent .other false = .statutory ∧ regime .silent .ascendantOrDescendant false = .free := by decide

/-- A notice to the company under art. 107.2. [RDLEG:2010:1 art. 107] «deberá comunicarlo por escrito a los administradores, haciendo constar el número y características de
    las participaciones que pretende transmitir, la identidad del adquirente y el precio y demás condiciones de la transmisión» -/
structure Notice where
  day : Date
  written : Bool
  number : Bool
  acquirerNamed : Bool
  priceAndTerms : Bool

def Notice.complete (n : Notice) : Bool := n.written && n.number && n.acquirerNamed && n.priceAndTerms

/-- A refusal by the company. [RDLEG:2010:1 art. 107] «La sociedad sólo podrá denegar el consentimiento si comunica al transmitente, por conducto notarial, la identidad de uno
    o varios socios o terceros que adquieran la totalidad de las participaciones. No será necesaria ninguna comunicación al transmitente si concurrió a la junta general
    donde se adoptaron dichos acuerdos.» -/
structure Refusal where
  day : Date
  byMeeting : Bool
  /-- Participations for which an acquirer is named, the company itself included, against those offered. -/
  placed : Nat
  offered : Nat
  notarial : Bool
  transferorAtMeeting : Bool

def Refusal.valid (r : Refusal) : Bool := r.byMeeting && decide (r.offered ≤ r.placed) && (r.notarial || r.transferorAtMeeting)

/-- Whether the member may sell to his buyer on day `today`. [RDLEG:2010:1 art. 107] «El socio podrá transmitir las participaciones en las condiciones comunicadas a la sociedad,
    cuando hayan transcurrido tres meses desde que hubiera puesto en conocimiento de ésta su propósito de transmitir sin que la sociedad le hubiera comunicado la identidad del
    adquirente o adquirentes.» -/
def maySellToOwnBuyer (n : Notice) (consent : Bool) (refusal : Option Refusal) (today : Date) : Bool :=
  let limit := civilExpiry n.day (.months 3)
  n.complete && (consent || (decide (limit < today) &&
    match refusal with | none => true | some r => !(r.valid && decide (r.day ≤ limit))))

/-- A refusal that names buyers for only part of the participations does not stop the sale: after three months the member is free. -/
theorem partial_refusal_does_not_bind (n : Notice) (hn : n.complete = true) (r : Refusal) (h : r.placed < r.offered) (today : Date)
    (t : civilExpiry n.day (.months 3) < today) : maySellToOwnBuyer n false (some r) today = true := by
  have : ¬ r.offered ≤ r.placed := by omega
  simp [maySellToOwnBuyer, hn, t, Refusal.valid, this]

/-- What each member who came to the meeting and wants to buy gets, before anybody else. [RDLEG:2010:1 art. 107] «Los socios concurrentes a la junta general tendrán preferencia para la
    adquisición. Si son varios los socios concurrentes interesados en adquirir, se distribuirán las participaciones entre todos ellos a prorrata de su participación en el capital
    social.» Rounded down; the text has no rule on what is left over. -/
def shareOfInterestedMember (offered own allInterested : Nat) : Nat := offered * own / allInterested

/-- Two interested members never get more than what is offered. -/
theorem two_members_share (n a b : Nat) : shareOfInterestedMember n a (a + b) + shareOfInterestedMember n b (a + b) ≤ n := by
  unfold shareOfInterestedMember
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · simp [h]
  · have x := Nat.div_mul_le_self (n * a) (a + b)
    have y := Nat.div_mul_le_self (n * b) (a + b)
    refine Nat.le_of_mul_le_mul_right (c := a + b) ?_ h
    rw [Nat.add_mul, Nat.mul_add n a b]; omega

/-- [RDLEG:2010:1 art. 107] «El documento público de transmisión deberá otorgarse en el plazo de un mes a contar desde la comunicación por la sociedad de la identidad del
    adquirente o adquirentes.» -/
def deedToSubstituteUntil (told : Date) : Date := civilExpiry told (.months 1)

/-- Notice on 30 November 2026: the member is free from 1 March 2027. -/
theorem three_months_example (consentNone : Option Refusal) (h : consentNone = none) :
    maySellToOwnBuyer ⟨⟨2026, 11, 30⟩, true, true, true, true⟩ false consentNone ⟨2027, 2, 28⟩ = false ∧
    maySellToOwnBuyer ⟨⟨2026, 11, 30⟩, true, true, true, true⟩ false consentNone ⟨2027, 3, 1⟩ = true := by subst h; decide

/-- Who may be made to fix the value. [RDLEG:2010:1 art. 107] «En los estatutos no podrá atribuirse al auditor de cuentas de la sociedad la fijación del valor que tuviera
    que determinarse a los efectos de su transmisión.» -/
def valuerInStatutesAllowed (isAuditorOfCompany : Bool) : Bool := !isAuditorOfCompany

/-- Whether the substitute acquirer may take participations offered for a price with a deferred part. [RDLEG:2010:1 art. 107] «Si el pago de la totalidad o de parte del precio estuviera
    aplazado en el proyecto de transmisión, para la adquisición de las participaciones será requisito previo que una entidad de crédito garantice el pago del precio aplazado.» -/
def substituteMayAcquire (deferredPart : NatCents) (bankGuarantees : NatCents) : Bool := decide (deferredPart ≤ bankGuarantees)

/-- Price of the substitute acquirer in a gift or an exchange. [RDLEG:2010:1 art. 107] «el precio de adquisición será el fijado de común acuerdo por las partes y, en su defecto, el
    valor razonable de las participaciones el día en que se hubiera comunicado a la sociedad el propósito de transmitir» For a sale it is the price of the
    notice. A contribution to an S.A. or a partnership by shares is valued by the expert whom the registrar names; not modelled. -/
def substitutePrice (sale : Bool) (noticePrice : NatCents) (agreed : Option NatCents) (fairValue : NatCents) : NatCents :=
  if sale then noticePrice else agreed.getD fairValue

/-- [RDLEG:2010:1 art. 111] «El régimen de la transmisión de las participaciones sociales será el vigente en la fecha en que el socio hubiera comunicado a la sociedad el
    propósito de transmitir o, en su caso, en la fecha de fallecimiento del socio o en la de la adjudicación judicial o administrativa.» A change of the statutes made
    after the notice does not touch the transfer. -/
def governingStatutes (statutesAt : Date → TransferClause) (noticeDeathOrAward : Date) : TransferClause := statutesAt noticeDeathOrAward

/-- [RDLEG:2010:1 art. 112] «Las transmisiones de participaciones sociales que no se ajusten a lo previsto en la ley o, en su caso, a lo establecido en los estatutos no producirán
    efecto alguno frente a la sociedad.» The sanction is on the side of the company; the article says nothing of the contract between seller and buyer. -/
def effectiveAgainstCompany (followsLawAndStatutes : Bool) : Bool := followsLawAndStatutes

/-! ## Forced transfer and death in an S.L. -/

/-- Last day before the award to a bidder becomes final and thus for stepping in. [RDLEG:2010:1 art. 109] «El remate o la adjudicación al acreedor serán firmes transcurrido un mes a
    contar de la recepción por la sociedad del testimonio» «los socios y, en su defecto, y sólo para el caso de que los estatutos establezcan en su favor el derecho de
    adquisición preferente, la sociedad, podrán subrogarse» -/
def stepInUntil (testimonyReceived : Date) : Date := civilExpiry testimonyReceived (.months 1)
def membersToldUntil (testimonyReceived : Date) : Date := civilExpiry testimonyReceived (.days 5)

inductive Substitute where
  | members
  | company
  deriving DecidableEq, Repr

/-- `none`: the bidder keeps the participations. -/
def stepsIn (memberAcceptsAll statutesGiveCompanyPreemption companyAcceptsAll : Bool) : Option Substitute :=
  if memberAcceptsAll then some .members else if statutesGiveCompanyPreemption && companyAcceptsAll then some .company else none

/-- What an heir keeps. [RDLEG:2010:1 art. 110] «La adquisición de alguna participación social por sucesión hereditaria confiere al heredero o legatario la condición de
    socio.» «No obstante lo dispuesto en el apartado anterior, los estatutos podrán establecer a favor de los socios sobrevivientes, y, en su defecto, a favor de la
    sociedad, un derecho de adquisición de las participaciones del socio fallecido, apreciadas en el valor razonable que tuvieren el día del fallecimiento del
    socio, cuyo precio se pagará al contado.» «habrá de ejercitarse en el plazo máximo de tres meses a contar desde la comunicación a la sociedad de la adquisición
    hereditaria» -/
def heirStaysMember (acquisitionRightInStatutes : Bool) (told : Date) (exercised : Option Date) (paidInCash : Bool) : Bool :=
  !(acquisitionRightInStatutes && paidInCash && match exercised with | none => false | some d => decide (d ≤ civilExpiry told (.months 3)))

/-- Statutes that are silent on death leave the heir a member, whatever they say about sales. -/
theorem silent_statutes_heir_stays (t : Date) (e : Option Date) (p : Bool) : heirStaysMember false t e p = true := by
  simp [heirStaysMember]

/-- [RDLEG:2010:1 art. 110] «cuyo precio se pagará al contado» A clause with payment in instalments does not give this right. -/
theorem instalments_do_not_oust_the_heir (t : Date) (e : Option Date) : heirStaysMember true t e false = true := by simp [heirStaysMember]

/-! ## Restrictions on shares of an S.A. -/

structure Restriction where
  registeredShares : Bool
  /-- Expressly in the statutes; an agreement of shareholders does not suffice. -/
  inStatutes : Bool
  practicallyUntransferable : Bool
  /-- Transfer subject to authorisation by the company, and whether the statutes name the grounds for refusing it. -/
  needsAuthorisation : Bool
  groundsNamed : Bool

/-- [RDLEG:2010:1 art. 123] «Solo serán válidas frente a la sociedad las restricciones o condicionamientos a la libre transmisibilidad de las acciones cuando recaigan sobre
    acciones nominativas y estén expresamente impuestas por los estatutos.» «Serán nulas las cláusulas estatutarias que hagan prácticamente intransmisible la acción.» «La
    transmisibilidad de las acciones solo podrá condicionarse a la previa autorización de la sociedad cuando los estatutos mencionen las causas que permitan
    denegarla.» -/
def Restriction.valid (r : Restriction) : Bool :=
  r.registeredShares && r.inStatutes && !r.practicallyUntransferable && (!r.needsAuthorisation || r.groundsNamed)

/-- Whether a restriction brought in later binds a shareholder. [RDLEG:2010:1 art. 123] «los accionistas afectados que no hayan votado a favor de tal acuerdo, no quedarán
    sometidos a él durante un plazo de tres meses a contar desde la publicación del acuerdo en el Boletín Oficial del Registro Mercantil» -/
def restrictionBinds (votedInFavour : Bool) (published today : Date) : Bool :=
  votedInFavour || decide (civilExpiry published (.months 3) < today)

/-- Request for authorisation: silence of two months grants. [RDLEG:2010:1 art. 123] «Salvo prescripción contraria de los estatutos, la autorización será concedida o denegada por los
    administradores de la sociedad. En cualquier caso, transcurrido el plazo de dos meses desde que se presentó la solicitud de autorización sin que la sociedad haya
    contestado a la misma, se considerará que la autorización ha sido concedida.» -/
def silenceGrants (requested today : Date) : Bool := decide (civilExpiry requested (.months 2) < today)

/-- The two types are opposite: what makes the transfer practically free is void in the S.L., what makes it practically impossible is void in the S.A.; an S.L. may forbid
    the transfer altogether if the member can leave at any time. -/
theorem types_are_opposite (r : Restriction) (h : r.practicallyUntransferable = true) :
    r.valid = false ∧ (TransferClause.prohibition true true).valid = true ∧ TransferClause.practicallyFree.valid = false := by
  simp [Restriction.valid, h, TransferClause.valid]

/-- An S.L. waits three months where an S.A. waits two. -/
theorem stock_company_answers_sooner (d : Date) (hd : Real d) : civilExpiry d (.months 2) ≤ civilExpiry d (.months 3) :=
  addMonths_mono d hd (by decide)

/-- Whether restrictions apply to an acquisition by death or in execution. [RDLEG:2010:1 art. 124] «Las restricciones estatutarias a la transmisibilidad de las acciones sólo serán
    aplicables a las adquisiciones por causa de muerte cuando así lo establezcan expresamente los propios estatutos.» «la sociedad deberá presentar al heredero un adquirente de
    las acciones u ofrecerse a adquirirlas ella misma por su valor razonable en el momento en que se solicitó la inscripción»
    [RDLEG:2010:1 art. 125] «Lo establecida en el artículo anterior se aplicará cuando la adquisición de las acciones se haya producido como consecuencia de un procedimiento
    judicial o administrativo de ejecución.» -/
def refusalOfEntryAllowed (expresslyForDeathOrExecution acquirerPresented companyOffersFairValue : Bool) : Bool :=
  expresslyForDeathOrExecution && (acquirerPresented || companyOffersFairValue)

/-! ## Co-ownership, usufruct, pledge -/

/-- [RDLEG:2010:1 art. 126] «los copropietarios habrán de designar una sola persona para el ejercicio de los derechos de socio, y responderán solidariamente frente a la sociedad de
    cuantas obligaciones se deriven de esta condición» -/
def coOwnersMayAct (owners representatives : Nat) : Bool := decide (owners ≤ 1) || decide (representatives = 1)

inductive Holder where
  | owner
  /-- *Usufructuario*. -/
  | usufructuary
  /-- *Acreedor pignoraticio*. -/
  | pledgee
  deriving DecidableEq, Repr

inductive MemberRight where
  | dividend
  | vote
  | others
  deriving DecidableEq, Repr

/-- Who has a right while a usufruct lasts. `statutes`: what the statutes give the usufructuary. [RDLEG:2010:1 art. 127] «En caso de usufructo de participaciones o de acciones la cualidad
    de socio reside en el nudo propietario, pero el usufructuario tendrá derecho en todo caso a los dividendos acordados por la sociedad durante el usufructo. Salvo disposición
    contraria de los estatutos, el ejercicio de los demás derechos del socio corresponde al nudo propietario.» -/
def underUsufruct (r : MemberRight) (statutesGiveUsufructuary : MemberRight → Bool) : Holder :=
  match r with
  | .dividend => .usufructuary
  | r => if statutesGiveUsufructuary r then .usufructuary else .owner

/-- Who has a right while a pledge lasts. [RDLEG:2010:1 art. 132] «Salvo disposición contraria de los estatutos, en caso de prenda de participaciones o acciones corresponderá al propietario
    el ejercicio de los derechos de socio.» -/
def underPledge (r : MemberRight) (statutesGivePledgee : MemberRight → Bool) : Holder := if statutesGivePledgee r then .pledgee else .owner

/-- A clause in the statutes, not one in the deed of pledge alone, moves the vote; the dividend of a usufruct cannot be moved at all. -/
theorem dividend_fixed_vote_movable :
    (∀ s, underUsufruct .dividend s = .usufructuary) ∧ underUsufruct .vote (fun _ => true) = .usufructuary ∧
    underPledge .dividend (fun _ => false) = .owner := by
  exact ⟨fun _ => rfl, rfl, rfl⟩

/-- What the usufructuary gets at the end. [RDLEG:2010:1 art. 128] «el usufructuario podrá exigir del nudo propietario el incremento de valor experimentado por las participaciones o acciones
    usufructuadas que corresponda a los beneficios propios de la explotación de la sociedad integrados durante el usufructo en las reservas expresas que figuren en el balance de la
    sociedad» Here the share of the usufruct in the reserves so formed. The title of a usufruct of participations «podrá disponer reglas de liquidación distintas a las previstas
    en este artículo». -/
def usufructSettlement (reservesFromProfits sharesInUsufruct totalShares : Nat) : Nat := reservesFromProfits * sharesInUsufruct / totalShares

/-- Whether the title of the usufruct governs between usufructuary and owner before the rules of the law, by the general rule.
    [RDLEG:2010:1 art. 127] «En las relaciones entre el usufructuario y el nudo propietario regirá lo que determine el título constitutivo del usufructo y, en su defecto, lo previsto en
    esta ley y, supletoriamente, lo dispuesto en el Código Civil.» -/
def titleGoverns (_ : Kind) : Bool := true

/-- The same for the settlement and for pre-emption, by the rules made for them. [RDLEG:2010:1 art. 128] «El título constitutivo del usufructo de participaciones podrá disponer reglas de
    liquidación distintas a las previstas en este artículo.»
    [RDLEG:2010:1 art. 129] «El título constitutivo del usufructo de participaciones podrá establecer reglas distintas a las previstas en los apartados anteriores.» -/
def specialRuleNames (k : Kind) : Bool := decide (k = .limited)

/-- FINDING: the special rules name only participations of an S.L., the general one all usufructs. For shares of an S.A. either the special sentences are superfluous or they
    contradict the general one; the text does not decide it. -/
theorem title_for_shares_unclear (k : Kind) : titleGoverns k ≠ specialRuleNames k ↔ k ≠ .limited := by cases k <;> decide

/-- First day on which the usufructuary may use the pre-emption himself. [RDLEG:2010:1 art. 129] «si el nudo propietario no hubiere ejercitado o enajenado el derecho de asunción o de suscripción
    preferente diez días antes de la extinción del plazo fijado para su ejercicio, estará legitimado el usufructuario» -/
def usufructuaryPreemptionFrom (termEnds : Date) : Date := termEnds.addDays (-10)

/-- First day on which he may pay what is due on the share. [RDLEG:2010:1 art. 130] «Si no hubiere cumplido esa obligación cinco días antes del vencimiento del plazo fijado para realizar el
    pago, podrá hacerlo el usufructuario, sin perjuicio de repetir contra el nudo propietario al terminar el usufructo.» -/
def usufructuaryPaymentFrom (termEnds : Date) : Date := termEnds.addDays (-5)

/-- The whole term of settlement: profits of 100 000 kept as reserves, a tenth of the shares in usufruct. -/
theorem settlement_example : usufructSettlement (euros 100000) 10 100 = euros 10000 := by decide

theorem settlement_mono (r r' s t : Nat) (h : r ≤ r') : usufructSettlement r s t ≤ usufructSettlement r' s t :=
  Nat.div_le_div_right (Nat.mul_le_mul_right s h)

end SpanishLaw.Business.Shares
