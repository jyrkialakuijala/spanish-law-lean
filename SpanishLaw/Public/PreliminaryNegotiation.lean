import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Negotiation before a claim, and mediation

Since 3 April 2025 most civil claims are admitted only after an attempt to settle by an adequate means of dispute settlement (*medio adecuado de solución de
controversias*). Which claims, how the attempt is shown, how long it serves, what it does to limitation, what an offer or an agreement binds to; and the rules of
mediation. The effect on costs is in `LitigationCosts`, the filing in `CivilTrial`.

COVERS LO:2025:1 2-19
COVERS L:2012:5 1-10, 15-17, 19, 22-27
COVERS L:2000:1 439-bis
LEFT OUT LO:2025:1 2, 3: definition; cross-border disputes
LEFT OUT LO:2025:1 4: provisional measures in matrimonial cases; matters excluded for violence
LEFT OUT LO:2025:1 7: rules for the independent expert and for a clerk of the court as conciliator
LEFT OUT LO:2025:1 8, 11, 15, 16, 19: use of electronic means, fees, qualification and tasks of the conciliator, collaborative law
LEFT OUT LO:2025:1 9: data protection and liability for a breach
LEFT OUT LO:2025:1 14: other laws that govern each means
LEFT OUT L:2012:5 1, 3, 5, 7, 8: definition, cross-border cases, institutions, equality and neutrality
LEFT OUT L:2012:5 9, 10: liability for a breach; organisation by the parties
LEFT OUT L:2012:5 16, 19, 22, 24: forms and minutes, electronic mediation
LEFT OUT L:2012:5 26, 27: competent court and foreign agreements
-/

namespace SpanishLaw.Public.PreliminaryNegotiation

open SpanishLaw.Core

/-! ## Which claims need an attempt -/

/-- Kind of proceedings, as art. 5 tells them apart. -/
inductive Proceedings where
  /-- Ordinary or oral procedure on a matter not named below: contracts, damage, rent and eviction, companies. -/
  | declaratory
  /-- Special proceedings of book IV not named below, such as the order for payment (*monitorio*) or the division of an estate. -/
  | special
  | fundamentalRights
  | protectionOfMinors
  | supportOfPersonWithDisability
  | parentage
  | summaryPossession
  | ruin
  /-- On a bill of exchange, cheque or promissory note (*juicio cambiario*). -/
  | billOfExchange
  | enforcement
  | interimMeasuresBefore
  | preliminaryInquiries
  /-- `disagreement`: between spouses, on common property, or between parents. -/
  | voluntaryJurisdiction (disagreement : Bool)
  | europeanOrderForPayment
  | europeanSmallClaims
  deriving DecidableEq, Repr

/-- [LO:2025:1 art. 5] «En el orden jurisdiccional civil, con carácter general, para que sea admisible la demanda se considerará requisito de procedibilidad acudir previamente a algún
    medio adecuado de solución de controversias» «en todos los procesos declarativos del libro II y en los procesos especiales del libro IV de la Ley 1/2000, de 7 de enero, de
    Enjuiciamiento Civil, con excepción de los que tengan por objeto las siguientes materias» «la tutela judicial civil de derechos fundamentales» «la tutela sumaria de la
    tenencia o de la posesión de una cosa o derecho por quien haya sido despojado de ellas o perturbado en su disfrute» «el juicio cambiario»
    «No será preciso acudir a un medio adecuado de solución de controversias para la interposición de una demanda ejecutiva, la solicitud de medidas cautelares previas a la
    demanda, la solicitud de diligencias preliminares ni para la iniciación de expedientes de jurisdicción voluntaria, con excepción de los expedientes de intervención judicial en
    los casos de desacuerdo conyugal y en la administración de bienes gananciales, así como de los de intervención judicial en caso de desacuerdo en el ejercicio de la patria
    potestad.» «Tampoco será preciso acudir a un medio adecuado de solución de controversias para presentar la petición de requerimiento europeo de pago» -/
def attemptRequired : Proceedings → Bool
  | .declaratory | .special => true
  | .voluntaryJurisdiction disagreement => disagreement
  | _ => false

/-- What puts a dispute outside the title altogether. -/
structure Circumstances where
  proceedings : Proceedings
  /-- Day on which the proceedings began. -/
  begun : Date
  /-- Labour, criminal or insolvency matter. -/
  excludedMatter : Bool
  publicBodyIsParty : Bool
  /-- The parties cannot dispose of the matter. -/
  notAtDisposal : Bool
  deriving DecidableEq, Repr

/-- Whether a claim is turned away without an attempt.
    [LO:2025:1 art. 3] «Quedan excluidos, en todo caso, de lo dispuesto en este título las materias laboral, penal y concursal, así como los asuntos de cualquier naturaleza, con
    independencia del orden jurisdiccional ante el que deban ventilarse, en los que una de las partes sea una entidad perteneciente al sector público.»
    [LO:2025:1 art. 4] «No obstante, no podrán ser sometidos a medios adecuados de solución de controversias, ni aun por derivación judicial, los conflictos que versen sobre materias que
    no estén a disposición de las partes»
    [LO:2025:1 art. dt-9] «Las previsiones recogidas por la presente ley serán aplicables exclusivamente a los procedimientos incoados con posterioridad a su entrada en vigor.» -/
def conditionOfClaim (c : Circumstances) : Bool :=
  attemptRequired c.proceedings && !c.excludedMatter && !c.publicBodyIsParty && !c.notAtDisposal && decide ((⟨2025, 4, 3⟩ : Date) ≤ c.begun)

/-- A claim for rent or an order for payment needs the attempt; who is liable on a cheque or a note can be sued at once, and so can who took a dwelling by force. -/
theorem who_must_negotiate (d : Date) (h : (⟨2025, 4, 3⟩ : Date) ≤ d) :
    conditionOfClaim ⟨.declaratory, d, false, false, false⟩ = true ∧ conditionOfClaim ⟨.special, d, false, false, false⟩ = true ∧
    conditionOfClaim ⟨.billOfExchange, d, false, false, false⟩ = false ∧ conditionOfClaim ⟨.summaryPossession, d, false, false, false⟩ = false := by
  simp [conditionOfClaim, attemptRequired, h]

/-- FINDING: the same debt needs an attempt or not according to the form of the order asked for: the national order for payment is a special proceeding of book IV and no
    exception names it, the European one is excepted by name. -/
theorem national_order_harder_than_european : attemptRequired .special = true ∧ attemptRequired .europeanOrderForPayment = false := ⟨rfl, rfl⟩

/-- A claim against a public body, or by one, needs none. -/
theorem public_body_exempt (c : Circumstances) (h : c.publicBodyIsParty = true) : conditionOfClaim c = false := by
  simp [conditionOfClaim, h]

/-! ## What counts as an attempt, and its proof -/

inductive Means where
  | mediation (initialSessionHeldOrMissed : Bool)
  | conciliation
  | expertOpinion
  | bindingOffer
  | negotiationByPartiesOrLawyers
  | collaborativeLaw
  /-- For individual actions of consumers: prior out-of-court claim to the trader, without an answer in time or with an unsatisfactory one. -/
  | consumerClaim (unansweredOrUnsatisfactory : Bool)
  /-- Decision on a claim to the Bank of Spain, the securities or the insurance supervisor, or a consumer scheme. -/
  | supervisorOrConsumerScheme
  /-- A mere demand for payment, without any proposal to negotiate. The act does not say whether that is enough. -/
  | demandOnly
  deriving DecidableEq, Repr

/-- Whether the means is one that the act recognises; `none` for the bare demand.
    [LO:2025:1 art. 5] «Se considerará cumplido este requisito si se acude previamente a la mediación, a la conciliación o a la opinión neutral de una persona experta independiente, si se
    formula una oferta vinculante confidencial o si se emplea cualquier otro tipo de actividad negociadora» «cuando la actividad negociadora se desarrolle directamente por las partes, o
    entre sus abogados o abogadas bajo sus directrices y con su conformidad»
    [LO:2025:1 art. da-7] «se entenderá cumplido el requisito de procedibilidad por la reclamación extrajudicial previa a la empresa o profesional con el que hubieran contratado, sin haber
    obtenido una respuesta en el plazo establecido por la legislación especial aplicable, o cuando la misma no sea satisfactoria, y sin perjuicio de que puedan acudir a
    cualquiera de los medios adecuados»
    [L:2012:5 art. 6] «se entenderá cumplido este requisito con la celebración, al menos, de una sesión inicial ante el mediador»
    [L:2012:5 art. 17] «En caso de inasistencia injustificada de cualquiera de las partes a dicha sesión se entenderá que rehúsan la mediación solicitada y se tendrá por cumplido el requisito de
    procedibilidad.» «Recibida la solicitud y salvo pacto en contrario de las partes» -/
def recognised : Means → Option Bool
  | .mediation done => some done
  | .consumerClaim bad => some bad
  | .demandOnly => none
  | _ => some true

/-- How the attempt is shown when no third person took part.
    [LO:2025:1 art. 10] «cualquier documento firmado por ambas partes» «En su defecto, podrá acreditarse el intento de negociación mediante cualquier documento que pruebe que la otra parte ha
    recibido la solicitud o invitación para negociar o, en su caso, la propuesta, en qué fecha, y que ha podido acceder a su contenido íntegro.» «En el caso de que haya intervenido una
    tercera persona neutral gestionando la actividad negociadora, esta deberá expedir, a petición de cualquiera de las partes, un documento» -/
inductive Proof where
  | signedByBoth
  | receipt (received dated fullContentAccessible : Bool)
  | certificateOfThirdPerson
  deriving DecidableEq, Repr

def proves : Proof → Bool
  | .signedByBoth | .certificateOfThirdPerson => true
  | .receipt r d f => r && d && f

/-- Identity of the subject. [LO:2025:1 art. 5] «habrá de existir una identidad entre el objeto de la negociación y el objeto del litigio, aun cuando las pretensiones que pudieran
    ejercitarse, en su caso, en vía judicial sobre dicho objeto pudieran variar» -/
structure Attempt where
  means : Means
  proof : Proof
  sameSubject : Bool
  /-- Day the other side received the request. -/
  received : Option Date
  /-- Day the negotiation ended without agreement, if it got under way. -/
  ended : Option Date
  deriving DecidableEq, Repr

/-- Last day on which the attempt still supports a claim.
    [LO:2025:1 art. 7] «las partes deberán formular la demanda dentro del plazo de un año a contar, respectivamente, desde la fecha de recepción de la solicitud de negociación por la parte a la que se
    haya dirigido la misma o, en su caso, desde la fecha de terminación del proceso de negociación sin acuerdo, para que pueda entenderse cumplido el requisito de procedibilidad» -/
def servesUntil (a : Attempt) : Option Date :=
  match a.ended, a.received with
  | some e, _ => some (e.addYears 1)
  | none, some r => some (r.addYears 1)
  | none, none => none

/-- Last day on which silence is not yet the end: thirty calendar days for a request, a month for a binding offer. `none`: the negotiation has ended otherwise, or the means has a
    condition of its own (`recognised`).
    [LO:2025:1 art. 10] «Si transcurrieran treinta días naturales a contar desde la fecha de recepción de la solicitud inicial de negociación por la otra parte»
    [LO:2025:1 art. 17] «En el caso de que la oferta vinculante sea rechazada, o no sea aceptada expresamente por la otra parte en el plazo de un mes o en cualquier otro plazo mayor
    establecido por la parte requirente, la oferta vinculante decaerá y la parte requirente podrá ejercitar la acción que le corresponda ante el tribunal competente, entendiendo
    que se ha cumplido el requisito de procedibilidad.» -/
def silenceUntil (a : Attempt) : Option Date :=
  match a.ended, a.received, a.means with
  | some _, _, _ | none, none, _ => none
  | none, some _, .mediation _ | none, some _, .consumerClaim _ | none, some _, .supervisorOrConsumerScheme => none
  | none, some r, .bindingOffer => some (r.addMonths 1)
  | none, some r, _ => some (r.addDays 30)

/-- Whether the condition is met on the day of the claim. For a claim filed while the other side still has time to answer the act gives no plain rule: `none`. -/
def attemptValid (a : Attempt) (filed : Date) : Option Bool :=
  (recognised a.means).bind fun ok =>
    if ok && proves a.proof && a.sameSubject && (match servesUntil a with
      | some last => decide (filed ≤ last)
      | none => false)
    then (match silenceUntil a with
      | some last => if filed ≤ last then none else some true
      | none => some true)
    else some false

/-- A request received on 1 September 2026 and left unanswered: on 2 September it does not yet carry a claim, on 2 October it does, on 2 September 2027 no more. -/
theorem claim_not_the_next_day :
    let a : Attempt := ⟨.negotiationByPartiesOrLawyers, .receipt true true true, true, some ⟨2026, 9, 1⟩, none⟩
    attemptValid a ⟨2026, 9, 2⟩ = none ∧ attemptValid a ⟨2026, 10, 2⟩ = some true ∧ attemptValid a ⟨2027, 9, 2⟩ = some false := by decide

/-- An attempt grows stale: a year after it a new one is needed. -/
theorem stale_attempt (a : Attempt) (r f : Date) (e : a.ended = none) (h : a.received = some r) (l : ¬ f ≤ r.addYears 1) :
    attemptValid a f ≠ some true := by
  simp only [attemptValid, servesUntil, e, h]
  cases recognised a.means <;> simp [l]

/-- FINDING: the year is counted from receipt or from the end of the negotiation. For a request that never arrived the act fixes no start, though it lets limitation be interrupted by the mere attempt to
    deliver it. The code of civil procedure helps only who declares that the address is unknown.
    [L:2000:1 art. 264] «declaración responsable de la parte de la imposibilidad de llevar a cabo la actividad negociadora previa a la vía judicial por desconocer el domicilio de la parte demandada o el medio
    por el que puede ser requerido» -/
theorem undelivered_request_has_no_year (m : Means) (p : Proof) (s : Bool) : servesUntil ⟨m, p, s, none, none⟩ = none := rfl

/-- When a negotiation has ended without agreement.
    [LO:2025:1 art. 10] «Si transcurrieran treinta días naturales a contar desde la fecha de recepción de la solicitud inicial de negociación por la otra parte y no se mantuviera la primera reunión o contacto
    dirigido a alcanzar un acuerdo o no se obtenga respuesta por escrito.» «transcurrieran treinta días desde que una de las partes haga una propuesta concreta de acuerdo a la otra, sin que se alcance
    acuerdo ni se obtenga respuesta por escrito» «Si transcurrieran tres meses desde la fecha de celebración de la primera reunión sin que se hubiera alcanzado un acuerdo. No obstante lo anterior, las
    partes tienen derecho a continuar de mutuo acuerdo con la actividad negociadora más allá de dicho plazo.» «dando por terminadas las negociaciones» -/
inductive Stage where
  | requestUnanswered (received : Date)
  | proposalUnanswered (received : Date)
  | meetingsWithoutAgreement (first : Date)
  | endedInWriting (notified : Date)
  deriving DecidableEq, Repr

def endsOn : Stage → Date
  | .requestUnanswered r | .proposalUnanswered r => r.addDays 30
  | .meetingsWithoutAgreement f => f.addMonths 3
  | .endedInWriting d => d

theorem end_examples :
    endsOn (.requestUnanswered ⟨2026, 9, 1⟩) = ⟨2026, 10, 1⟩ ∧ endsOn (.meetingsWithoutAgreement ⟨2026, 11, 30⟩) = ⟨2027, 2, 28⟩ := by decide

/-! ## Limitation -/

/-- Whether the request stops time, and from when: attempt of delivery to the home or workplace, or by the electronic means that the parties used before.
    [LO:2025:1 art. 7] «en la que se defina adecuadamente el objeto de la negociación, interrumpirá la prescripción o suspenderá la caducidad de acciones desde la fecha en la que conste el intento de comunicación de
    dicha solicitud a la otra parte» «Sin perjuicio de lo establecido en el apartado anterior, en el caso de que intervenga una tercera persona neutral, se seguirán las siguientes reglas»
    Time runs again if nothing comes of it: «no se obtenga respuesta por escrito en el plazo de treinta días naturales a contar desde la fecha de recepción de la solicitud de negociación por la parte a la que se
    dirige, o desde la fecha del intento de comunicación, si dicha recepción no se produce» -/
structure Request where
  subjectDefined : Bool
  /-- Through a mediator or conciliator: the times are shorter. -/
  mediatorOrConciliator : Bool
  /-- Attempt to deliver it to the other side; with a mediator or conciliator the receipt by that person. -/
  attempted : Date
  received : Option Date
  /-- End of the negotiation, or signature of the agreement, if there was a meeting or an answer. -/
  concluded : Option Date
  deriving DecidableEq, Repr

/-- Calendar days of silence after which time runs again.
    [LO:2025:1 art. 7] «desde la fecha en la que conste la recepción de dicha solicitud por la persona conciliadora» «en el plazo de quince días naturales desde la recepción de la propuesta»
    [L:2012:5 art. 4] «desde la fecha en la que conste la recepción de dicha solicitud por el mediador o el depósito ante la institución de mediación en su caso» «en el plazo de quince días naturales desde la
    recepción de la propuesta por la parte requerida» -/
def waitingDays (mediatorOrConciliator : Bool) : Nat := if mediatorOrConciliator then 15 else 30

/-- Day on which time runs again. Without receipt by the other side the days count from the attempt; for a mediator who tried to reach him later than on the day of the request this is too early. -/
def runsAgain (r : Request) : Date := r.concluded.getD ((r.received.getD r.attempted).addDays (waitingDays r.mediatorOrConciliator))

/-- Last day of a limitation period (*prescripción*), which starts anew. -/
def prescriptionAfter (r : Request) (first : Date) (period : Span) : Date :=
  if r.subjectDefined && decide (r.attempted ≤ civilExpiry first period) then civilExpiry (runsAgain r) period else civilExpiry first period

/-- Last day of a time bar (*caducidad*), which is only suspended: the days of the negotiation are added. -/
def lapseAfter (r : Request) (first : Date) (period : Span) : Date :=
  let normal := civilExpiry first period
  if r.subjectDefined && decide (r.attempted ≤ normal) then normal.addDays (Date.daysBetween r.attempted (runsAgain r)) else normal

/-- A request once the period is over brings nothing back. -/
theorem late_request (r : Request) (d : Date) (s : Span) (h : ¬ r.attempted ≤ civilExpiry d s) :
    prescriptionAfter r d s = civilExpiry d s ∧ lapseAfter r d s = civilExpiry d s := by
  simp [prescriptionAfter, lapseAfter, h]

/-- An unanswered request of 1 June 2026, received the same day, gives a five-year period all its five years again, a time bar of a year thirty days more. -/
theorem request_examples :
    prescriptionAfter ⟨true, false, ⟨2026, 6, 1⟩, some ⟨2026, 6, 1⟩, none⟩ ⟨2021, 7, 1⟩ (.years 5) = ⟨2031, 7, 1⟩ ∧
    lapseAfter ⟨true, false, ⟨2026, 6, 1⟩, some ⟨2026, 6, 1⟩, none⟩ ⟨2025, 7, 1⟩ (.years 1) = ⟨2026, 7, 31⟩ := by decide

/-- The same request through a mediator gives fifteen days only. -/
theorem mediator_gives_fifteen_days :
    lapseAfter ⟨true, true, ⟨2026, 6, 1⟩, some ⟨2026, 6, 1⟩, none⟩ ⟨2025, 7, 1⟩ (.years 1) = ⟨2026, 7, 16⟩ := by decide

/-- Interim measures ordered during the negotiation fall unless the claim follows in time. Reading: days counted as court days.
    [LO:2025:1 art. 7] «las partes deberán presentar la demanda ante el mismo tribunal que conoció de aquellas en los veinte días siguientes desde la terminación del proceso negociador sin acuerdo» -/
def claimAfterMeasures (p : Place) (ended : Date) : Date := courtDaysExpiry p false ended 20

/-! ## Binding offer -/

/-- [LO:2025:1 art. 17] «queda obligada a cumplir la obligación que asume, una vez que la parte a la que va dirigida la acepta expresamente. Dicha aceptación tendrá carácter irrevocable.»
    «no sea aceptada expresamente por la otra parte en el plazo de un mes o en cualquier otro plazo mayor establecido por la parte requirente, la oferta vinculante decaerá» -/
structure Offer where
  received : Date
  /-- Longer time that the offeror gave. -/
  longerUntil : Option Date
  accepted : Option Date
  /-- Expressly; silence is no acceptance. -/
  expressly : Bool
  deriving DecidableEq, Repr

/-- A time shorter than a month does not count. -/
def offerOpenUntil (o : Offer) : Date :=
  match o.longerUntil with
  | some l => Date.max (o.received.addMonths 1) l
  | none => o.received.addMonths 1

def bound (o : Offer) : Bool :=
  o.expressly && (match o.accepted with
    | some a => decide (a ≤ offerOpenUntil o)
    | none => false)

theorem a_month_at_least (o : Offer) : o.received.addMonths 1 ≤ offerOpenUntil o := by
  unfold offerOpenUntil
  cases o.longerUntil with
  | none => exact Date.le_refl _
  | some l => exact Date.le_max_left _ _

/-- Whether the parties need lawyers. [LO:2025:1 art. 6] «Únicamente será preceptiva la asistencia letrada a las partes cuando se utilice como medio adecuado de solución de controversias la formulación de una oferta
    vinculante, excepto cuando la cuantía del asunto controvertido no supere los dos mil euros o bien cuando una ley sectorial no exija la intervención de letrado o letrada para la realización o aceptación de la
    oferta.» -/
def lawyerNeeded (m : Means) (value : NatCents) (sectorLawExempts : Bool) : Bool :=
  decide (m = .bindingOffer) && decide (euros 2000 < value) && !sectorLawExempts

theorem only_offers_need_lawyers (m : Means) (v : NatCents) (b : Bool) (h : lawyerNeeded m v b = true) : m = .bindingOffer := by
  simp only [lawyerNeeded, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

/-! ## Confidentiality -/

/-- Exceptions under which what was said in the negotiation may be used.
    [LO:2025:1 art. 9] «salvo la información relativa a si las partes acudieron o no al intento de negociación previa y al objeto de la controversia» «no podrán declarar o aportar documentación derivada del proceso de
    negociación o relacionada con el mismo ni ser obligados a ello en un procedimiento judicial o en un arbitraje, excepto» «Cuando todas las partes de manera expresa y por escrito se hayan dispensado» «Cuando
    se esté tramitando la impugnación de la tasación de costas» «sea solicitada por los jueces y juezas del orden jurisdiccional penal» «Cuando sea necesario por razones de orden público» «salvo dichas
    excepciones, si se pretendiese por alguna de las partes la aportación como prueba en el proceso de la información confidencial, no será admitida»
    [LO:2025:1 art. 17] «La oferta vinculante tendrá carácter confidencial en todo caso» «sin que pueda hacerse mención a su contenido» -/
inductive Use where
  | thatAPartyDidNotAttend
  | subjectOfDispute
  | contentOfOffer
  | allPartiesReleasedInWriting
  | onePartyReleased
  | assessmentOfCosts
  | orderOfCriminalCourt
  | publicOrder
  deriving DecidableEq, Repr

def usable : Use → Bool
  | .contentOfOffer | .onePartyReleased => false
  | _ => true

/-- What was offered cannot be shown to the judge by one side; that an offer was sent and received, and that the other side did not come, can. In the assessment of the costs, and
    only for it, the content may be used.
    [LO:2025:1 art. 17] «Basta en este caso acreditar la remisión de la oferta a la otra parte por manifestación expresa en el escrito de demanda» -/
theorem offer_stays_secret : usable .contentOfOffer = false ∧ usable .onePartyReleased = false ∧ usable .thatAPartyDidNotAttend = true := by decide

/-! ## The agreement -/

/-- How an agreement was formalised. -/
inductive Form where
  | privateDocument
  | publicDeed
  | approvedByCourt
  /-- Certificate of a conciliation before the registrar. -/
  | registrarCertificate
  deriving DecidableEq, Repr

/-- It binds in any form; it can be enforced only in some.
    [LO:2025:1 art. 13] «El acuerdo alcanzado será vinculante para las partes, que no podrán presentar demanda con igual objeto. Contra lo convenido en dicho acuerdo solo podrá ejercitarse la acción de nulidad por las
    causas que invalidan los contratos, sin perjuicio de la oposición que pueda plantearse, en su caso, en el proceso de ejecución.» «Para que tenga valor de título ejecutivo el acuerdo habrá de ser elevado a
    escritura pública, o ser homologado judicialmente cuando proceda en los términos previstos en el artículo anterior, o bien constar en la certificación a que se refiere el artículo 103 bis de la Ley
    Hipotecaria» -/
def enforceable : Form → Bool
  | .privateDocument => false
  | _ => true

/-- The other side cannot block the title.
    [LO:2025:1 art. 12] «Las partes podrán compelerse recíprocamente a elevar el acuerdo alcanzado a escritura pública. De no atender la parte requerida la solicitud de elevación del acuerdo alcanzado a escritura pública,
    podrá otorgarse unilateralmente por la parte solicitante» «En defecto de acuerdo, serán pagados por la parte que solicite la elevación a escritura pública, sin perjuicio de la repercusión como costas» -/
def deedWithoutOther (requested refusedOrSilent : Bool) : Option Form :=
  if requested && refusedOrSilent then some .publicDeed else none

theorem refusal_does_not_block : (deedWithoutOther true true).map enforceable = some true := rfl

/-- Independent expert. The opinion binds nobody; remarks come within ten working days, and only acceptance by all makes an agreement.
    [LO:2025:1 art. 18] «para que emita una opinión no vinculante» «las partes dispondrán de un plazo de diez días hábiles desde su comunicación»
    «En el caso de que las conclusiones del dictamen fuesen aceptadas por todas las partes, el acuerdo se consignará en los términos previstos en el artículo 12» -/
def opinionBinds (acceptedByAll : Bool) : Bool := acceptedByAll

/-! ## Mediation -/

/-- Excluded from the act. [L:2012:5 art. 2] «siempre que no afecten a derechos y obligaciones que no estén a disposición de las partes en virtud de la legislación aplicable» «La mediación con las Administraciones
    públicas.» -/
def mediationActApplies (atDisposal criminal labour withAdministration : Bool) : Bool :=
  atDisposal && !criminal && !labour && !withAdministration

/-- What a mediation clause does when one party sues, while the other invokes it in time or not.
    [L:2012:5 art. 6] «se deberá intentar el procedimiento pactado de buena fe, antes de acudir a la jurisdicción o a otra solución extrajudicial. Dicha cláusula surtirá estos efectos incluso cuando la
    controversia verse sobre la validez o existencia del contrato en el que conste.» «Nadie está obligado a mantenerse en el procedimiento de mediación ni a concluir un acuerdo.»
    [L:2012:5 art. 10] «impide a los tribunales conocer de las controversias sometidas a mediación durante el tiempo en que se desarrolle ésta, siempre que la parte a quien interese lo invoque mediante
    declinatoria» «con excepción de la solicitud de las medidas cautelares u otras medidas urgentes imprescindibles para evitar la pérdida irreversible de bienes y derechos» -/
structure MediationClause where
  inWriting : Bool
  /-- A mediation has been held or tried in good faith and is over. -/
  triedAndOver : Bool
  invokedInTime : Bool
  urgentMeasuresOnly : Bool
  deriving DecidableEq, Repr

def clauseStopsCourt (c : MediationClause) : Bool :=
  c.inWriting && !c.triedAndOver && c.invokedInTime && !c.urgentMeasuresOnly

/-- The clause delays, it does not deny the court: after one attempt nothing is left of it. -/
theorem clause_only_delays (c : MediationClause) (h : c.triedAndOver = true) : clauseStopsCourt c = false := by
  simp [clauseStopsCourt, h]

/-- Costs of mediation. [L:2012:5 art. 15] «El coste de la mediación, haya concluido o no con el resultado de un acuerdo, se dividirá por igual entre las partes, salvo pacto en contrario.»
    «No obstante, si alguna de las partes no hubiere realizado su provisión» (the others are told before the mediation is closed) -/
def mediationShare (cost : NatCents) (parties : Nat) (agreedShare : Option NatCents) : NatCents := agreedShare.getD (cost / parties)

/-- Documents for the notary who turns a mediation agreement into a title. For other agreements the organic law of 2025 asks no minutes.
    [L:2012:5 art. 25] «acompañado de copia de las actas de la sesión constitutiva y final del procedimiento, sin que sea necesaria la presencia del mediador»
    [L:2012:5 art. 23] «Contra lo convenido en el acuerdo de mediación sólo podrá ejercitarse la acción de nulidad por las causas que invalidan los contratos.» -/
def notaryAccepts (byMediation minutesOfBothSessions : Bool) (lawful : Finding) : Option Bool :=
  if byMediation && !minutesOfBothSessions then some false else lawful.decide true false

/-- Provision of the code of civil procedure to which each act sends for the refusal of confidential evidence. -/
def evidenceReference : Bool → Nat × Nat
  | true => (283, 3)   -- organic law of 2025, art. 9
  | false => (183, 3)  -- act on mediation, art. 9

/-- FINDING: a wrong reference. The act on mediation bars confidential evidence by art. 183.3 of the code, which is on moving a hearing; the organic law of 2025 names art. 283.3, on evidence barred by law, in the
    same sentence.
    [L:2012:5 art. 9] «no será admitida por aplicación de lo dispuesto en el artículo 183.3 de la Ley 1/2000» «Salvo en dichas excepciones»
    [L:2000:1 art. 283] «Nunca se admitirá como prueba cualquier actividad prohibida por la ley.» -/
theorem two_references_for_one_rule : evidenceReference true ≠ evidenceReference false := by decide

/-! ## Refund of sums paid under unfair terms of a mortgage loan -/

/-- Outcome of the prior claim that a consumer must send to the lender. -/
inductive LenderAnswer where
  | refuses
  | silent
  /-- The lender offers an amount; whether the consumer accepts it. -/
  | offers (accepted : Bool)
  deriving DecidableEq, Repr

/-- Whether the consumer may go to court on `today`. After an accepted offer he may if the money has not come within a month.
    [L:2000:1 art. 439-bis] «El plazo máximo para que el consumidor y la persona o entidad a la que se reclamó lleguen a un acuerdo será de un mes a contar desde la presentación de la reclamación.» «Si la persona o
    entidad a quien se ha dirigido la reclamación rechaza expresamente la solicitud del consumidor.» «Si finaliza el plazo de un mes desde la recepción de la comunicación, sin comunicación alguna por su parte.» «si
    rechaza la cantidad ofrecida» «Si transcurriera dicho plazo de un mes sin hacerse efectiva la cantidad ofrecida, quedará expedita la vía judicial para el consumidor, sin perjuicio de que continúe el devengo
    de los intereses referidos.» -/
def courtOpen (received today : Date) (acceptedOn : Date) (paid : Bool) : LenderAnswer → Bool
  | .refuses | .offers false => true
  | .silent => decide (received.addMonths 1 < today)
  | .offers true => !paid && decide (acceptedOn.addMonths 1 < today)

/-- Interest on an accepted offer that is not paid within the month, from the acceptance; `legal` is the legal rate.
    [L:2000:1 art. 439-bis] «ésta devengará los intereses legales del dinero incrementados en ocho puntos desde que conste fehacientemente que ha sido aceptada la oferta por el perjudicado» -/
def lateRefundRate (legal : BasisPoints) : BasisPoints := legal + 800

theorem lender_silence_opens_court :
    courtOpen ⟨2026, 5, 4⟩ ⟨2026, 6, 4⟩ ⟨2026, 6, 4⟩ false .silent = false ∧
    courtOpen ⟨2026, 5, 4⟩ ⟨2026, 6, 5⟩ ⟨2026, 6, 5⟩ false .silent = true := by decide

end SpanishLaw.Public.PreliminaryNegotiation
