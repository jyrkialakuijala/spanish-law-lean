import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Contract: consent, capacity, defects, nullity, rescission

When a contract exists, who can bind himself, which defects undo it, who may sue, until when, what is given back; and the
rescission of valid contracts. The rules are those of the Civil Code; where a region has a law of contracts of its own they do not answer.

COVERS CC 1254, 1259-1277, 1290-1314
COVERS CC 239, 240, 246, 247
LEFT OUT CC 1264: special prohibitions and requirements of capacity belong to the laws that make them; an input of `minorMayContract`
LEFT OUT CC 1312: the other party need not take part in a confirmation; no condition in the code
LEFT OUT CC 239: how a minor is emancipated; an input here
LEFT OUT CC 1271: the division of an estate between the living under art. 1056 is a matter of succession
-/

namespace SpanishLaw.Civil.Contract

open SpanishLaw.Core

/-- All the findings are needed: one denial settles the question, and a missing one leaves it open. -/
def allFound (fs : List Finding) : Option Bool :=
  if fs.any (· == .denied) then some false
  else if fs.all (· == .established) then some true
  else none

theorem allFound_true_iff (fs : List Finding) : allFound fs = some true ↔ ∀ f ∈ fs, f = .established := by
  unfold allFound
  constructor
  · intro h
    split at h
    · simp at h
    · split at h
      · next g => simpa using g
      · simp at h
  · intro h
    have a : fs.any (· == Finding.denied) = false := by
      rw [List.any_eq_false]; intro x hx; rw [h x hx]; decide
    have b : fs.all (· == Finding.established) = true := by
      rw [List.all_eq_true]; intro x hx; rw [h x hx]; decide
    simp [a, b]

theorem allFound_false_iff (fs : List Finding) : allFound fs = some false ↔ Finding.denied ∈ fs := by
  unfold allFound
  constructor
  · intro h
    split at h
    · next g => simpa using g
    · split at h <;> simp at h
  · intro h
    have a : fs.any (· == Finding.denied) = true := List.any_eq_true.2 ⟨_, h, by decide⟩
    simp [a]

/-! ## The three requisites -/

/-- [CC art. 1261] «No hay contrato sino cuando concurren los requisitos siguientes: 1.º Consentimiento de los contratantes. 2.º Objeto
    cierto que sea materia del contrato. 3.º Causa de la obligación que se establezca.»
    [CC art. 1254] «El contrato existe desde que una o varias personas consienten en obligarse, respecto de otra u otras, a dar alguna
    cosa o prestar algún servicio.» -/
structure Requisites where
  consent : Finding
  object : Finding
  cause : Finding
  deriving DecidableEq, Repr

def Requisites.met (r : Requisites) : Option Bool := allFound [r.consent, r.object, r.cause]

/-- What a contract can be about.
    [CC art. 1271] «Pueden ser objeto de contrato todas las cosas que no están fuera del comercio de los hombres, aun las futuras.» «Pueden ser
    igualmente objeto de contrato todos los servicios que no sean contrarios a las leyes o a las buenas costumbres.» «Sobre la herencia futura
    no se podrá, sin embargo, celebrar otros contratos que aquéllos cuyo objeto sea practicar entre vivos la división de un caudal»
    [CC art. 1272] «No podrán ser objeto de contrato las cosas o servicios imposibles.» -/
structure Subject where
  /-- A thing in commerce, or a service that is not against the laws or good customs. A future thing qualifies too. -/
  permitted : Finding
  possible : Finding
  /-- About the estate of a living person, other than the division that art. 1271 allows. -/
  futureEstate : Bool
  /-- [CC art. 1273] «El objeto de todo contrato debe ser una cosa determinada en cuanto a su especie.» -/
  kindFixed : Finding
  quantityFixed : Bool
  /-- [CC art. 1273] «La indeterminación en la cantidad no será obstáculo para la existencia del contrato, siempre que sea posible determinarla
      sin necesidad de nuevo convenio entre los contratantes.» -/
  quantityWithoutNewAgreement : Finding
  deriving DecidableEq, Repr

def Subject.lawful (s : Subject) : Option Bool :=
  if s.futureEstate then some false
  else allFound [s.permitted, s.possible, s.kindFixed, if s.quantityFixed then .established else s.quantityWithoutNewAgreement]

/-- An open quantity that needs a new agreement defeats the contract, whatever else is in order. -/
theorem agreement_to_agree (s : Subject) (h : s.quantityFixed = false) (n : s.quantityWithoutNewAgreement = .denied) :
    s.lawful = some false := by
  unfold Subject.lawful
  split
  · rfl
  · rw [allFound_false_iff]; simp [h, n]

/-- What each party is bound for. [CC art. 1274] «En los contratos onerosos se entiende por causa, para cada parte contratante, la prestación o
    promesa de una cosa o servicio por la otra parte; en los remuneratorios, el servicio o beneficio que se remunera, y en los de pura
    beneficencia, la mera liberalidad del bienhechor.» -/
inductive Cause where
  | exchange | reward | liberality
  deriving DecidableEq, Repr

/-- What the contract and the proof say about the cause. -/
structure CauseProof where
  statedCause : Option Bool
  /-- With a false statement: another cause, true and lawful, is proved. -/
  trueCauseProved : Bool
  /-- Proved by the debtor: no cause, or one against the laws or morals. -/
  absentOrUnlawful : Bool
  deriving DecidableEq, Repr

/-- `statedCause` is `none` where the contract is silent, `some true` where the stated cause is the true one.
    [CC art. 1275] «Los contratos sin causa, o con causa ilícita, no producen efecto alguno. Es ilícita la causa cuando se opone a las leyes o a la
    moral.»
    [CC art. 1276] «La expresión de una causa falsa en los contratos dará lugar a la nulidad, si no se probase que estaban fundados en otra verdadera
    y lícita.»
    [CC art. 1277] «Aunque la causa no se exprese en el contrato, se presume que existe y que es lícita mientras el deudor no pruebe lo contrario.» -/
def causeHolds (p : CauseProof) : Bool :=
  !p.absentOrUnlawful && (match p.statedCause with
    | some false => p.trueCauseProved
    | _ => true)

/-- To say nothing about the cause is safer than to state a false one: silence puts the burden on the debtor, a false statement
    on whoever relies on the contract. -/
theorem silence_better_than_falsehood (unlawful : Bool) :
    causeHolds ⟨some false, false, unlawful⟩ = false ∧ causeHolds ⟨none, false, unlawful⟩ = !unlawful := by
  cases unlawful <;> decide

/-! ## Offer and acceptance -/

inductive Meeting where
  /-- Both parties in one place. -/
  | present (accepted : Date)
  /-- In different places. `known`: the offeror learnt of the acceptance. `sentAndNotIgnorable`: the acceptance had been sent to him and from
      that day he could not fail to know it without breach of good faith. -/
  | distant (known sentAndNotIgnorable : Option Date)
  | automaticDevice (accepted : Date)
  deriving DecidableEq, Repr

/-- Day on which there is consent, `none` while there is none.
    [CC art. 1262] «El consentimiento se manifiesta por el concurso de la oferta y de la aceptación sobre la cosa y la causa que han de constituir
    el contrato. Hallándose en lugares distintos el que hizo la oferta y el que la aceptó, hay consentimiento desde que el oferente conoce la
    aceptación o desde que, habiéndosela remitido el aceptante, no pueda ignorarla sin faltar a la buena fe.» «En los contratos celebrados
    mediante dispositivos automáticos hay consentimiento desde que se manifiesta la aceptación.»
    The place of a contract between absent parties: «El contrato, en tal caso, se presume celebrado en el lugar en que se hizo la oferta.»
    Contracts by electronic means have rules of their own on place and confirmation (`ContractForm`). -/
def consentOn : Meeting → Option Date
  | .present d => some d
  | .automaticDevice d => some d
  | .distant (some a) (some b) => some (Date.min a b)
  | .distant (some a) none => some a
  | .distant none b => b

/-- An offeror cannot put off the contract by leaving the letter unopened. -/
theorem unread_letter_binds (k : Option Date) (d : Date) :
    ∃ c, consentOn (.distant k (some d)) = some c ∧ c ≤ d := by
  cases k with
  | none => exact ⟨d, rfl, Date.le_refl d⟩
  | some a => exact ⟨_, rfl, Date.min_le_right a d⟩

/-- Contracting for another. [CC art. 1259] «El contrato celebrado a nombre de otro por quien no tenga su autorización o representación legal será
    nulo, a no ser que lo ratifique la persona a cuyo nombre se otorgue antes de ser revocado por la otra parte contratante.» -/
def bindsPrincipal (authorised : Bool) (ratified revokedByOther : Option Date) : Bool :=
  authorised || (match ratified, revokedByOther with
    | none, _ => false
    | some _, none => true
    | some r, some v => decide (r < v))

theorem ratification_after_revocation_is_late (r v : Date) (h : v ≤ r) : bindsPrincipal false (some r) (some v) = false := by
  have : ¬ r < v := by
    intro g; have h' : v.toEpochDays ≤ r.toEpochDays := h; have g' : r.toEpochDays < v.toEpochDays := g; omega
  simp [bindsPrincipal, this]

/-- [CC art. 1260] «No se admitirá juramento en los contratos. Si se hiciere, se tendrá por no puesto.» An oath changes nothing: whether the
    contract holds is what it would be without it. -/
def validWithOath (validWithout _oath : Bool) : Bool := validWithout

/-! ## Capacity -/

/-- [CC art. 240] «La mayor edad empieza a los dieciocho años cumplidos. Para el cómputo de los años de la mayoría de edad se incluirá completo el día
    del nacimiento.» -/
def ofFullAge (birth on : Date) : Bool := decide (18 ≤ completedAgeYears birth on)

/-- Contracts of a minor who is not emancipated.
    [CC art. 1263] «Los menores de edad no emancipados podrán celebrar aquellos contratos que las leyes les permitan realizar por sí mismos o con
    asistencia de sus representantes y los relativos a bienes y servicios de la vida corriente propios de su edad de conformidad con los usos sociales.» -/
structure MinorContract where
  lawPermitsAlone : Bool
  lawPermitsAssisted : Bool
  assisted : Bool
  everydayForAge : Finding
  /-- [CC art. 1264] «Lo previsto en el artículo anterior se entiende sin perjuicio de las prohibiciones legales o de los requisitos especiales de
      capacidad que las leyes puedan establecer.» -/
  specialProhibition : Bool
  deriving DecidableEq, Repr

def minorMayContract (m : MinorContract) : Option Bool :=
  if m.specialProhibition then some false
  else if m.lawPermitsAlone || (m.lawPermitsAssisted && m.assisted) then some true
  else m.everydayForAge.decide true false

/-- The help of the parents does not by itself open a contract that no law permits with it. -/
theorem assistance_needs_a_law (m : MinorContract) (h1 : m.lawPermitsAlone = false) (h2 : m.lawPermitsAssisted = false) :
    minorMayContract m = minorMayContract { m with assisted := !m.assisted } := by
  simp [minorMayContract, h1, h2]

/-- Acts for which an emancipated minor needs consent, and the rest. -/
inductive EmancipatedAct where
  | borrowMoney
  | chargeOrSellMajorAsset  -- bienes inmuebles, establecimientos mercantiles o industriales, objetos de extraordinario valor
  | sue
  | other
  deriving DecidableEq, Repr

/-- `consent`: of the parents or, if there is none, of the *defensor judicial*.
    [CC art. 247] «La emancipación habilita al menor para regir su persona y bienes como si fuera mayor; pero hasta que llegue a la mayor edad no podrá el
    emancipado tomar dinero a préstamo, gravar o enajenar bienes inmuebles y establecimientos mercantiles o industriales u objetos de extraordinario valor
    sin consentimiento de sus progenitores y, a falta de ambos, sin el de su defensor judicial. El menor emancipado podrá por sí solo comparecer en
    juicio.» Not modelled: the married minor and common property. -/
def emancipatedMay (a : EmancipatedAct) (consent : Bool) : Bool :=
  match a with
  | .borrowMoney | .chargeOrSellMajorAsset => consent
  | .sue | .other => true

/-- An emancipated minor may buy a house for money but not borrow the price: the list names loans, charges and sales, and no purchase. -/
theorem emancipated_minor_buys_but_does_not_borrow :
    emancipatedMay .other false = true ∧ emancipatedMay .borrowMoney false = false := by decide

/-! An adult, with a disability or without, can contract: [CC art. 246] «El mayor de edad puede realizar todos los actos de la vida civil, salvo las
excepciones establecidas en casos especiales por este Código.» Support measures do not take capacity away; a contract made without them can be annulled. -/

/-! ## Defects of consent -/

/-- What a mistake is about. [CC art. 1266] «Para que el error invalide el consentimiento, deberá recaer sobre la sustancia de la cosa que fuere objeto del
    contrato, o sobre aquellas condiciones de la misma que principalmente hubiesen dado motivo a celebrarlo. El error sobre la persona sólo
    invalidará el contrato cuando la consideración a ella hubiere sido la causa principal del mismo. El simple error de cuenta sólo dará lugar a su
    corrección.» -/
inductive Mistake where
  | substance
  | quality (mainReason : Finding)
  | person (mainCause : Finding)
  | calculation
  /-- Motives, value or anything else that is neither the thing nor the person. -/
  | other
  deriving DecidableEq, Repr

def Mistake.vitiates : Mistake → Option Bool
  | .substance => some true
  | .quality f | .person f => f.decide true false
  | .calculation | .other => some false

/-- Whose person or goods the threatened evil would strike. -/
inductive Threatened where
  | self | spouse | descendant | ascendant
  | sibling | unmarriedPartner | otherPerson
  deriving DecidableEq, Repr

/-- [CC art. 1267] «en su persona o bienes, o en la persona o bienes de su cónyuge, descendientes o ascendientes» -/
def Threatened.counts : Threatened → Bool
  | .self | .spouse | .descendant | .ascendant => true
  | .sibling | .unmarriedPartner | .otherPerson => false

/-- [CC art. 1267] «Hay violencia cuando para arrancar el consentimiento se emplea una fuerza irresistible. Hay intimidación cuando se inspira a uno de los
    contratantes el temor racional y fundado de sufrir un mal inminente y grave» «Para calificar la intimidación debe atenderse a la edad y a la condición
    de la persona. El temor de desagradar a las personas a quienes se debe sumisión y respeto no anulará el contrato.» -/
structure Threat where
  rationalFear : Finding
  imminentAndGrave : Finding
  target : Threatened
  deriving DecidableEq, Repr

def Threat.vitiates (t : Threat) : Option Bool :=
  if t.target.counts then allFound [t.rationalFear, t.imminentAndGrave] else some false

/-- FINDING: art. 1267, which was last rewritten in 1990, counts threats against the spouse and the direct line only. On its words a contract signed because of
    a grave and imminent threat to a brother or to the partner with whom the party lives unmarried stands, however well founded the fear.
    The finding rests on the list of the article alone. -/
theorem threat_to_a_brother_is_not_counted (r g : Finding) :
    Threat.vitiates ⟨r, g, .sibling⟩ = some false ∧ Threat.vitiates ⟨r, g, .unmarriedPartner⟩ = some false :=
  ⟨rfl, rfl⟩

/-- Fraud. [CC art. 1269] «Hay dolo cuando, con palabras o maquinaciones insidiosas de parte de uno de los contratantes, es inducido el otro a celebrar un
    contrato que, sin ellas, no hubiera hecho.»
    [CC art. 1270] «Para que el dolo produzca la nulidad de los contratos, deberá ser grave y no haber sido empleado por las dos partes contratantes. El dolo
    incidental sólo obliga al que lo empleó a indemnizar daños y perjuicios.» -/
structure Deceit where
  byContractingParty : Bool
  byBothParties : Bool
  grave : Finding
  /-- Without it the party would not have contracted at all; denied: he would have, on other terms (*dolo incidental*). -/
  decisive : Finding
  deriving DecidableEq, Repr

def Deceit.vitiates (d : Deceit) : Option Bool :=
  if d.byContractingParty && !d.byBothParties then allFound [d.grave, d.decisive] else some false

/-- Damages alone for deceit that touched only the terms. -/
def Deceit.onlyDamages (d : Deceit) : Bool := d.byContractingParty && (d.decisive == .denied)

theorem never_both_remedies (d : Deceit) (h : d.onlyDamages = true) : d.vitiates = some false := by
  simp only [Deceit.onlyDamages, Bool.and_eq_true, beq_iff_eq] at h
  unfold Deceit.vitiates
  split
  · rw [allFound_false_iff]; simp [h.2]
  · rfl

/-- Who acted upon the other's will. Force and threats count whoever uses them, deceit only from the other party.
    [CC art. 1268] «La violencia o intimidación anularán la obligación, aunque se hayan empleado por un tercero que no intervenga en el contrato.» -/
theorem third_party_threatens_or_deceives (g dec : Finding) :
    Threat.vitiates ⟨.established, .established, .self⟩ = some true ∧ Deceit.vitiates ⟨false, false, g, dec⟩ = some false :=
  ⟨rfl, rfl⟩

/-! ## No contract, void, or open to annulment -/

/-- Why a contract that has the three requisites can be annulled, with the days on which its time limit can depend.
    [CC art. 1300] «Los contratos en que concurran los requisitos que expresa el artículo 1.261 pueden ser anulados, aunque no haya lesión para los
    contratantes, siempre que adolezcan de alguno de los vicios que los invalidan con arreglo a la ley.»
    [CC art. 1265] «Será nulo el consentimiento prestado por error, violencia, intimidación o dolo.» -/
inductive Ground where
  | force (ceased : Option Date)
  | threat (ceased : Option Date)
  | mistake (performed : Option Date)
  | deceit (performed : Option Date)
  | falseCause (performed : Option Date)
  | minority (leftParentalAuthorityOrGuardianship : Option Date)
  /-- A person with a disability acted without the support measures that were needed. -/
  | withoutSupport (concluded : Date)
  /-- The consent of the other spouse was needed and missing. -/
  | spouseConsent (dissolved knewBefore : Option Date)
  deriving DecidableEq, Repr

/-- The day from which the four years run, `none` if it has not come.
    [CC art. 1301] «La acción de nulidad caducará a los cuatro años. Ese tiempo empezará a correr: 1.º En los casos de intimidación o violencia, desde el
    día en que estas hubiesen cesado. 2.º En los de error, o dolo, o falsedad de la causa, desde la consumación del contrato. 3.º Cuando la acción se
    refiera a los contratos celebrados por los menores, desde que salieren de la patria potestad o la tutela. 4.º Cuando la acción se refiera a los
    contratos celebrados por personas con discapacidad prescindiendo de las medidas de apoyo previstas cuando fueran precisas, desde la celebración del
    contrato. 5.º Si la acción se dirigiese a invalidar actos o contratos realizados por uno de los cónyuges sin consentimiento del otro, cuando este
    consentimiento fuere necesario, desde el día de la disolución de la sociedad conyugal o del matrimonio salvo que antes hubiese tenido conocimiento
    suficiente de dicho acto o contrato.» -/
def Ground.runsFrom : Ground → Option Date
  | .force c | .threat c => c
  | .mistake p | .deceit p | .falseCause p => p
  | .minority l => l
  | .withoutSupport c => some c
  | .spouseConsent (some d) (some k) => some (Date.min d k)
  | .spouseConsent d none => d
  | .spouseConsent none k => k

/-- Last day of the action for annulment, `none` while the time does not run. [CC art. 1301] «caducará»: the time is not interrupted. A request for
    negotiation, mediation or conciliation suspends it (`Limitation`). -/
def Ground.lastDay (g : Ground) : Option Date := g.runsFrom.map (civilExpiry · (.years 4))

def Ground.inTime (g : Ground) (suit : Date) : Bool :=
  match g.lastDay with
  | none => true
  | some d => decide (suit ≤ d)

/-- Mistake counts from the performance of the contract, not from its conclusion and not from the discovery. -/
theorem mistake_example :
    (Ground.mistake (some ⟨2022, 6, 30⟩)).inTime ⟨2026, 6, 30⟩ = true ∧ (Ground.mistake (some ⟨2022, 6, 30⟩)).inTime ⟨2026, 7, 1⟩ = false ∧
    (Ground.deceit none).inTime ⟨2040, 1, 1⟩ = true := by decide

/-- Knowing of the act can only bring the end of the spouse's action forward. -/
theorem knowledge_shortens (d k : Date) :
    ∃ s, (Ground.spouseConsent (some d) (some k)).runsFrom = some s ∧ s ≤ d := ⟨_, rfl, Date.min_le_left d k⟩

/-- How bad the state of a contract is. -/
inductive Status where
  /-- A requisite of art. 1261 is missing, or the cause is unlawful: no effect at all. -/
  | noContract
  /-- [CC art. 6] «Los actos contrarios a las normas imperativas y a las prohibitivas son nulos de pleno derecho, salvo que en ellas se establezca un efecto
      distinto para el caso de contravención.» -/
  | void
  | annullable (g : Ground)
  | sound
  deriving DecidableEq, Repr

/-- `violates`: against a mandatory or prohibitive norm that provides no other effect. `none` while a requisite is unassessed. -/
def status (r : Requisites) (violates : Bool) (defect : Option Ground) : Option Status :=
  match r.met with
  | none => none
  | some false => some .noContract
  | some true => some (if violates then .void else match defect with
      | some g => .annullable g
      | none => .sound)

/-- [CC art. 1310] «Sólo son confirmables los contratos que reúnan los requisitos expresados en el artículo 1.261.» For a contract against a mandatory norm the
    chapter is silent on confirmation; reading adopted: it cannot be confirmed, since the norm is not at the disposal of the parties. -/
def Status.confirmable : Status → Bool
  | .annullable _ => true
  | _ => false

/-- Last day to have the state declared, `none` for no limit in the text. Reading adopted: the four years of art. 1301 belong to the contracts of
    art. 1300, which have the three requisites; the Code sets no term for asking that a contract without them has no effect. -/
def Status.lastDay : Status → Option Date
  | .annullable g => g.lastDay
  | _ => none

theorem missing_requisite_cannot_be_cured (r : Requisites) (v : Bool) (d : Option Ground) (h : r.met = some false) :
    (status r v d).map Status.confirmable = some false := by simp [status, h, Status.confirmable]

/-! ## Who may sue -/

inductive Defect where
  | force | threat | mistake | deceit | falseCause | minority | withoutSupport | spouseConsent
  deriving DecidableEq, Repr

def Ground.defect : Ground → Defect
  | .force _ => .force
  | .threat _ => .threat
  | .mistake _ => .mistake
  | .deceit _ => .deceit
  | .falseCause _ => .falseCause
  | .minority _ => .minority
  | .withoutSupport _ => .withoutSupport
  | .spouseConsent _ _ => .spouseConsent

inductive Claimant where
  /-- The party whose will was defective, or a debtor or surety bound by the contract who did not cause the defect. -/
  | bound
  /-- The party who used force, threats or deceit or produced the mistake; and whoever contracted with the minor or the unsupported person. -/
  | responsible
  | minorBeforeMajority | minorAfterMajority | legalRepresentative
  /-- `heir`: of the party who could sue, or of the omitted spouse. -/
  | personWithDisability | heir | supporter
  /-- The spouse whose consent was passed over. -/
  | omittedSpouse
  | stranger
  deriving DecidableEq, Repr

/-- `otherKnew`: the other party knew of the support measures when contracting or took an unfair advantage of the disability. `freeForMinor`: the minor could
    validly make the contract alone. The heir has no more than what is left of the four years. `none` for the heir of a minor, whom the article does not name, and for a
    surety of a minor or of an unsupported person: the first paragraph lets him sue, the last does not let who contracted with them rely on it.
    [CC art. 1302] «1. Pueden ejercitar la acción de nulidad de los contratos los obligados principal o subsidiariamente en virtud de ellos. 2. Los contratos
    celebrados por menores de edad podrán ser anulados por sus representantes legales o por ellos cuando alcancen la mayoría de edad. Se exceptúan
    aquellos que puedan celebrar válidamente por sí mismos.» «podrán ser anulados por ellas, con el apoyo que precisen. También podrán ser anulados por sus
    herederos durante el tiempo que faltara para completar el plazo, si la persona con discapacidad hubiere fallecido antes del transcurso del tiempo en que
    pudo ejercitar la acción.» «también podrán ser anulados por la persona a la que hubiera correspondido prestar el apoyo. En este caso, la anulación solo
    procederá cuando el otro contratante fuera conocedor de la existencia de medidas de apoyo en el momento de la contratación o se hubiera aprovechado de
    otro modo de la situación de discapacidad obteniendo de ello una ventaja injusta.» «Los contratantes no podrán alegar la minoría de edad ni la falta de
    apoyo de aquel con el que contrataron; ni los que causaron la intimidación o violencia o emplearon el dolo o produjeron el error, podrán fundar su acción
    en estos vicios del contrato.»
    [CC art. 1322] «podrán ser anulados a instancia del cónyuge cuyo consentimiento se haya omitido o de sus herederos. No obstante, serán nulos los actos a
    título gratuito sobre bienes comunes si falta, en tales casos, el consentimiento del otro cónyuge.» Such gifts are void and not a case of this function. -/
def maySue (d : Defect) (c : Claimant) (freeForMinor : Bool) (otherKnew : Finding) : Option Bool :=
  match d, c with
  | .falseCause, .responsible => some true
  | _, .responsible => some false
  | .minority, .minorAfterMajority | .minority, .legalRepresentative => some (!freeForMinor)
  | .minority, .heir | .minority, .bound => none
  | .minority, _ => some false
  | .withoutSupport, .personWithDisability | .withoutSupport, .heir => some true
  | .withoutSupport, .supporter => otherKnew.decide true false
  | .withoutSupport, .bound => none
  | .withoutSupport, _ => some false
  | .spouseConsent, .omittedSpouse | .spouseConsent, .heir => some true
  | .spouseConsent, _ => some false
  | _, .bound | _, .heir => some true
  | _, _ => some false

/-- The party at fault does not escape the contract; but the last paragraph of art. 1302 does not name the false cause, so that whoever
    joined in stating it is a debtor like any other and can sue. -/
theorem responsible_party_is_held (d : Defect) (f : Bool) (k : Finding) :
    maySue d .responsible f k = some false ↔ d ≠ .falseCause := by
  cases d <;> simp [maySue]

/-- The good faith of the other party protects him against the supporter, never against the person who should have been supported. -/
theorem good_faith_stops_only_the_supporter (f : Bool) :
    maySue .withoutSupport .supporter f .denied = some false ∧ maySue .withoutSupport .personWithDisability f .denied = some true :=
  ⟨rfl, rfl⟩

/-! ## Restitution -/

/-- What the party must give back of the value he received.
    [CC art. 1303] «Declarada la nulidad de una obligación, los contratantes deben restituirse recíprocamente las cosas que hubiesen sido materia del
    contrato, con sus frutos, y el precio con los intereses, salvo lo que se dispone en los artículos siguientes.»
    [CC art. 1304] «Cuando la nulidad proceda de la minoría de edad, el contratante menor no estará obligado a restituir sino en cuanto se enriqueció con la
    prestación recibida. Esta regla será aplicable cuando la nulidad proceda de haber prescindido de las medidas de apoyo establecidas cuando fueran
    precisas, siempre que el contratante con derecho a la restitución fuera conocedor de la existencia de medidas de apoyo en el momento de la contratación o se hubiera aprovechado de otro modo de la
    situación de discapacidad obteniendo de ello una ventaja injusta.» -/
def protectedInRestitution (d : Defect) (isMinorOrUnsupported : Bool) (otherKnew : Finding) : Option Bool :=
  match d with
  | .minority => some isMinorOrUnsupported
  | .withoutSupport => if isMinorOrUnsupported then otherKnew.decide true false else some false
  | _ => some false

def owesBack (isProtected : Bool) (received enrichment : NatCents) : NatCents :=
  if isProtected then min received enrichment else received

theorem protection_never_costs (r e : NatCents) : owesBack true r e ≤ owesBack false r e := by
  simp only [owesBack, ite_true, Bool.false_eq_true, ite_false]; exact Nat.min_le_left r e

/-- Money already spent for nothing is not given back by the minor. -/
theorem squandered_money : owesBack true (euros 3000) 0 = 0 ∧ owesBack true (euros 3000) (euros 800) = euros 800 := by decide

/-- A thing that perished is replaced by its fruits, its value on the day of the loss and interest from that day.
    [CC art. 1307] «deberá restituir los frutos percibidos y el valor que tenía la cosa cuando se perdió, con los intereses desde la misma fecha.» -/
def owedForLostThing (fruits valueWhenLost interestSinceLoss : NatCents) : NatCents := fruits + valueWhenLost + interestSinceLoss

/-- [CC art. 1308] «Mientras uno de los contratantes no realice la devolución de aquello a que en virtud de la declaración de nulidad esté obligado, no puede el
    otro ser compelido a cumplir por su parte lo que le incumba.» -/
def canBeCompelled (otherHasReturned : Bool) : Bool := otherHasReturned

/-- Whose fault the unlawful cause or object is, seen from the claimant. -/
inductive Blame where
  | both | claimantAlone | otherAlone
  deriving DecidableEq, Repr

structure UnlawfulCauseEffect where
  recoversWhatHeGave : Bool
  mayDemandPerformance : Bool
  mustPerform : Bool
  /-- The things or the price fall under the Penal Code. -/
  confiscation : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1305] «si el hecho constituye un delito o falta común a ambos contratantes, carecerán de toda acción entre sí, y se procederá contra ellos, dándose,
    además, a las cosas o precio que hubiesen sido materia del contrato, la aplicación prevenida en el Código Penal» «Esta disposición es aplicable al caso en
    que sólo hubiere delito o falta de parte de uno de los contratantes; pero el no culpado podrá reclamar lo que hubiese dado, y no estará obligado a cumplir lo
    que hubiera prometido.»
    [CC art. 1306] «1.ª Cuando la culpa esté de parte de ambos contratantes, ninguno de ellos podrá repetir lo que hubiera dado a virtud del contrato, ni reclamar
    el cumplimiento de lo que el otro hubiese ofrecido. 2.ª Cuando esté de parte de un solo contratante, no podrá éste repetir lo que hubiese dado a virtud
    del contrato, ni pedir el cumplimiento de lo que se le hubiera ofrecido. El otro, que fuera extraño a la causa torpe, podrá reclamar lo que hubiera
    dado, sin obligación de cumplir lo que hubiera ofrecido.» -/
def unlawfulCause (crime : Bool) (b : Blame) : UnlawfulCauseEffect :=
  { recoversWhatHeGave := b == .otherAlone, mayDemandPerformance := false, mustPerform := false, confiscation := crime }

/-- Nobody can enforce a contract with an unlawful cause; only the party free of blame gets back what he gave; and a crime adds the
    Penal Code but changes nothing between the parties. -/
theorem crime_or_not (c : Bool) (b : Blame) :
    (unlawfulCause c b).mayDemandPerformance = false ∧
    ((unlawfulCause c b).recoversWhatHeGave = true ↔ b = .otherAlone) ∧
    (unlawfulCause true b).recoversWhatHeGave = (unlawfulCause false b).recoversWhatHeGave := by
  cases c <;> cases b <;> decide

/-! ## Confirmation, loss of the thing -/

inductive Confirmation where
  | express (validlyMade : Finding)
  /-- Knowledge of the ground, the ground at an end, an act that necessarily implies the will to give up the action. -/
  | tacit (knew : Finding) (groundEnded : Finding) (impliesWaiver : Finding)
  deriving DecidableEq, Repr

/-- [CC art. 1311] «La confirmación puede hacerse expresa o tácitamente. Se entenderá que hay confirmación tácita cuando, con conocimiento de la causa de
    nulidad, y habiendo ésta cesado, el que tuviese derecho a invocarla ejecutase un acto que implique necesariamente la voluntad de renunciarlo.» -/
def Confirmation.stands : Confirmation → Option Bool
  | .express v => v.decide true false
  | .tacit k e w => allFound [k, e, w]

/-- The state after a confirmation. [CC art. 1309] «La acción de nulidad queda extinguida desde el momento en que el contrato haya sido confirmado válidamente.»
    [CC art. 1313] «La confirmación purifica al contrato de los vicios de que adoleciera desde el momento de su celebración.» -/
def afterConfirmation (s : Status) (c : Confirmation) : Option Status :=
  if s.confirmable then c.stands.map (fun ok => if ok then .sound else s) else some s

/-- Paying an instalment while the threat goes on, or without knowing of the mistake, confirms nothing. -/
theorem no_tacit_confirmation_under_threat (g : Ground) (k w : Finding) :
    afterConfirmation (.annullable g) (.tacit k .denied w) = some (.annullable g) := by
  have : allFound [k, .denied, w] = some false := by rw [allFound_false_iff]; simp
  simp [afterConfirmation, Status.confirmable, Confirmation.stands, this]

/-- An unlawful or missing cause survives every confirmation. -/
theorem confirmation_never_creates_a_contract (c : Confirmation) :
    afterConfirmation .noContract c = some .noContract ∧ afterConfirmation .void c = some .void := ⟨rfl, rfl⟩

/-- Whether the loss of the thing ends the action. `byClaimant`: through intent or fault of the one who could sue; `afterMajority`: when he was already of age.
    [CC art. 1314] «También se extinguirá la acción de nulidad de los contratos cuando la cosa, objeto de estos, se hubiese perdido por dolo o culpa del que
    pudiera ejercitar aquella. Si la causa de la acción fuera la minoría de edad de alguno de los contratantes, la pérdida de la cosa no será obstáculo para
    que la acción prevalezca, a menos que hubiese ocurrido por dolo o culpa del reclamante después de haber alcanzado la mayoría de edad. Si la causa de la
    acción fuera haber prescindido el contratante con discapacidad de las medidas de apoyo establecidas cuando fueran precisas, la pérdida de la cosa no será
    obstáculo para que la acción prevalezca, siempre que el otro contratante fuera conocedor de la existencia de medidas de apoyo en el momento de la contratación
    o se hubiera aprovechado de otro modo de la situación de discapacidad obteniendo de ello una ventaja injusta.» -/
def lossEndsAction (d : Defect) (byClaimant afterMajority : Bool) (otherKnew : Finding) : Option Bool :=
  if !byClaimant then some false
  else match d with
    | .minority => some afterMajority
    | .withoutSupport => otherKnew.decide false true
    | _ => some true

theorem accident_never_ends_the_action (d : Defect) (m : Bool) (k : Finding) : lossEndsAction d false m k = some false := rfl

/-! ## Rescission of valid contracts -/

/-- [CC art. 1290] «Los contratos válidamente celebrados pueden rescindirse en los casos establecidos por la ley.»
    [CC art. 1291] «1.º Los contratos que hubieran podido celebrar sin autorización judicial los tutores o los curadores con facultades de representación, siempre
    que las personas a quienes representen hayan sufrido lesión en más de la cuarta parte del valor de las cosas que hubiesen sido objeto de aquellos. 2.º Los
    celebrados en representación de los ausentes, siempre que éstos hayan sufrido la lesión a que se refiere el número anterior. 3.º Los celebrados en fraude de
    acreedores, cuando éstos no puedan de otro modo cobrar lo que se les deba. 4.º Los contratos que se refieran a cosas litigiosas, cuando hubiesen sido
    celebrados por el demandado sin conocimiento y aprobación de las partes litigantes o de la Autoridad judicial competente. 5.º Cualesquiera otros en que
    especialmente lo determine la Ley.»
    [CC art. 1292] «Son también rescindibles los pagos hechos en estado de insolvencia por cuenta de obligaciones a cuyo cumplimiento no podía ser compelido el
    deudor al tiempo de hacerlos.»
    [CC art. 1296] «La rescisión de que trata el número 2.º del artículo 1.291 no tendrá lugar respecto de los contratos celebrados con autorización judicial.»
    [CC art. 1293] «Ningún contrato se rescindirá por lesión, fuera de los casos mencionados en los números 1.º y 2.º del artículo 1.291.» -/
inductive RescissionCase where
  /-- `authorisationNeeded`: the law asks for the authorisation of the court for a contract of this kind; no. 1.º covers only the others. -/
  | byGuardian (value loss : NatCents) (authorisationNeeded : Bool)
  | forAbsentee (value loss : NatCents) (judicialAuthorisation : Bool)
  | fraudOfCreditors (fraud : Finding) (collectibleOtherwise : Bool)
  | litigiousThing (byDefendant : Bool) (approved : Bool)
  | paymentWhenInsolvent (debtorInsolvent couldBeCompelled : Bool)
  | namedByLaw
  /-- A bad bargain of somebody who acts for himself. -/
  | unfairPrice (value loss : NatCents)
  deriving DecidableEq, Repr

/-- [CC art. 1291] «lesión en más de la cuarta parte del valor de las cosas» -/
def lesion (value loss : NatCents) : Bool := decide (value < 4 * loss)

def RescissionCase.applies : RescissionCase → Option Bool
  | .byGuardian v l needed => some (!needed && lesion v l)
  | .forAbsentee v l a => some (!a && lesion v l)
  | .fraudOfCreditors f other => if other then some false else f.decide true false
  | .litigiousThing d a => some (d && !a)
  | .paymentWhenInsolvent i c => some (i && !c)
  | .namedByLaw => some true
  | .unfairPrice _ _ => some false

/-- A loss of exactly a quarter is borne; one cent more is not. -/
theorem quarter_threshold :
    (RescissionCase.byGuardian (euros 100000) (euros 25000) false).applies = some false ∧
    (RescissionCase.byGuardian (euros 100000) (euros 25000 + 1) false).applies = some true ∧
    (RescissionCase.byGuardian (euros 100000) (euros 60000) true).applies = some false := by decide

/-- A party who sold his own house for a tenth of its value has no rescission under the Code. Regional civil law can be different. -/
theorem bad_bargain_stands (v l : NatCents) : (RescissionCase.unfairPrice v l).applies = some false := rfl

inductive Disposal where
  | gratuitous
  | onerous (afterCondemningJudgment afterAttachmentOrder : Bool)
  deriving DecidableEq, Repr

/-- When fraud is presumed. [CC art. 1297] «Se presumen celebrados en fraude de acreedores todos aquellos contratos por virtud de los cuales el deudor enajenare
    bienes a título gratuito. También se presumen fraudulentas las enajenaciones a título oneroso, hechas por aquellas personas contra las cuales se hubiese
    pronunciado antes sentencia condenatoria en cualquier instancia o expedido mandamiento de embargo de bienes.» -/
def fraudPresumed : Disposal → Bool
  | .gratuitous => true
  | .onerous j a => j || a

/-- What stands in the way of the action.
    [CC art. 1294] «La acción de rescisión es subsidiaria; no podrá ejercitarse sino cuando el perjudicado carezca de todo otro recurso legal para obtener la
    reparación del perjuicio.»
    [CC art. 1295] «La rescisión obliga a la devolución de las cosas que fueron objeto del contrato con sus frutos, y del precio con sus intereses; en consecuencia,
    sólo podrá llevarse a efecto cuando el que la haya pretendido pueda devolver aquello a que por su parte estuviese obligado. Tampoco tendrá lugar la rescisión
    cuando las cosas, objeto del contrato, se hallaren legalmente en poder de terceras personas que no hubiesen procedido de mala fe.» -/
structure RescissionSuit where
  claim : RescissionCase
  otherRemedy : Bool
  claimantCanReturn : Bool
  /-- The things are lawfully held by third persons. -/
  heldByThird : Bool
  thirdInBadFaith : Bool
  deriving DecidableEq, Repr

def RescissionSuit.succeeds (s : RescissionSuit) : Option Bool :=
  if s.otherRemedy || !s.claimantCanReturn || (s.heldByThird && !s.thirdInBadFaith) then some false else s.claim.applies

/-- [CC art. 1295] «En este caso podrá reclamarse la indemnización de perjuicios al causante de la lesión.»
    [CC art. 1298] «El que hubiese adquirido de mala fe las cosas enajenadas en fraude de acreedores, deberá indemnizar a éstos de los daños y perjuicios que la
    enajenación les hubiese ocasionado, siempre que por cualquier causa le fuera imposible devolverlas.» -/
def damagesFromBadFaithAcquirer (badFaith canReturn : Bool) : Bool := badFaith && !canReturn

theorem honest_third_party_keeps (s : RescissionSuit) (h : s.heldByThird = true) (g : s.thirdInBadFaith = false) :
    s.succeeds = some false := by simp [RescissionSuit.succeeds, h, g]

/-- Whom the rescission protects. For the first group the time waits for the end of the guardianship, the representative support or the absence. -/
inductive Protected where
  | minorOrRepresentedOrAbsent (ended : Option Date)
  | other
  deriving DecidableEq, Repr

/-- [CC art. 1299] «La acción para pedir la rescisión dura cuatro años. Para los menores sujetos a tutela, para las personas con discapacidad provistas de medidas de
    apoyo que establezcan facultades de representación y para los ausentes, los cuatro años no empezarán a computarse hasta que se extinga la tutela o la
    medida representativa de apoyo, o cese la situación de ausencia legal.» The article does not say from when the four years run for the others; `actionable`,
    the first day on which the action could be brought, is an input. -/
def rescissionLastDay (p : Protected) (actionable : Date) : Option Date :=
  match p with
  | .minorOrRepresentedOrAbsent e => e.map (civilExpiry · (.years 4))
  | .other => some (civilExpiry actionable (.years 4))

/-- FINDING: the reform of 2021 made the two actions of the same person run in opposite ways. Against a contract that her representative made to her loss
    the four years wait until the measure ends (art. 1299); against one that she made alone, without the support she needed, they run from the day of
    the contract (art. 1301, 4.º), although the need for support goes on, and unlike those of a minor (art. 1301, 3.º). -/
theorem unsupported_person_loses_time (signed measureEnds : Date) :
    (Ground.withoutSupport signed).lastDay = some (civilExpiry signed (.years 4)) ∧
    rescissionLastDay (.minorOrRepresentedOrAbsent (some measureEnds)) signed = some (civilExpiry measureEnds (.years 4)) ∧
    (Ground.minority (some measureEnds)).lastDay = some (civilExpiry measureEnds (.years 4)) ∧
    (Ground.minority none).lastDay = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Signed on 10 March 2022 under a measure that lasts until 1 June 2030: annulment until March 2026, rescission until June 2034. -/
theorem unsupported_person_example :
    (Ground.withoutSupport ⟨2022, 3, 10⟩).lastDay = some ⟨2026, 3, 10⟩ ∧
    rescissionLastDay (.minorOrRepresentedOrAbsent (some ⟨2030, 6, 1⟩)) ⟨2022, 3, 10⟩ = some ⟨2034, 6, 1⟩ := by decide

end SpanishLaw.Civil.Contract
