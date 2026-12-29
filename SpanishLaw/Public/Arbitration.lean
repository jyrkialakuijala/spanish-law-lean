import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Arbitration, and arbitration in consumer disputes

What can be submitted to arbitrators, when an agreement binds and whom, how many arbitrators and of what kind, the days, the award and the few grounds on which it can be annulled; then the
public system for consumers.

COVERS L:2003:60 1-46, da-unica
COVERS RD:2024:713 1, 2, 12-15, 23, 24, 28, 32-45
COVERS RDLEG:2007:1 57, 58
LEFT OUT L:2003:60 1: which articles hold for an arbitration abroad
LEFT OUT L:2003:60 2, 3: states as parties; what is international
LEFT OUT L:2003:60 4: rules of interpretation
LEFT OUT L:2003:60 7, 8, 11-ter, 14, 19, 20, 27, 40, 44: beginning, courts, registry, institutions, replacement of arbitrators
LEFT OUT L:2003:60 9: law of an international agreement
LEFT OUT L:2003:60 13: professions that may not arbitrate
LEFT OUT L:2003:60 15: conduct of the appointment by the court
LEFT OUT L:2003:60 18: who decides on a challenge
LEFT OUT L:2003:60 21: insurance and advances
LEFT OUT L:2003:60 29: contents of the claim and the answer; changes to them
LEFT OUT L:2003:60 26, 32, 33: meetings elsewhere; experts heard and brought by the parties; help of the courts with evidence
LEFT OUT L:2003:60 28: documents in another language
LEFT OUT L:2003:60 31: claim that the respondent wants decided although the claimant filed none
LEFT OUT L:2003:60 34: law chosen in an international arbitration
LEFT OUT L:2003:60 35, 36, 38: president's powers; settlement; end of the proceedings
LEFT OUT L:2003:60 37: notice and notarial record of the award; partial awards; costs
LEFT OUT L:2003:60 42: procedure of the annulment
LEFT OUT L:2003:60 45: resumption of the enforcement
LEFT OUT L:2003:60 46: recognition of foreign awards by the convention of New York, which is not in the cache
LEFT OUT RDLEG:2007:1 57: what the regulation may provide
LEFT OUT RDLEG:2007:1 82: read only for its scope: terms that were not negotiated one by one
LEFT OUT L:1994:29 4: read only for the arbitration of disputes on leases
LEFT OUT RD:2024:713 1, 14: residence in the Union; appointment, and law degrees where the case is decided by law
LEFT OUT RD:2024:713 12, 45: joint objection of the parties to a single arbitrator; month for an award on agreed terms
LEFT OUT RD:2024:713 13, 32-34, 37-43: composition, request and course of the proceedings
LEFT OUT RD:2024:713 15, 44: challenge of arbitrators; end without a decision
LEFT OUT RD:2024:713 24: traders with several activities
LEFT OUT RD:2024:713 35: appeal against the admission
LEFT OUT RD:2024:713 36: settlement in the course of the request
-/

namespace SpanishLaw.Public.Arbitration

open SpanishLaw.Core

/-! ## Agreement -/

/-- [L:2003:60 art. 2] «Son susceptibles de arbitraje las controversias sobre materias de libre disposición conforme a derecho.» [L:2003:60 art. 1] «Quedan excluidos del ámbito de aplicación de esta ley los arbitrajes laborales.»
    For urban leases the act on them says so itself. [L:1994:29 art. 4] «Las partes podrán pactar la sumisión a mediación o arbitraje de aquéllas controversias que por su naturaleza puedan resolverse a través de estas formas de resolución de conflictos» -/
def arbitrable (freelyDisposable labour : Bool) : Bool := freelyDisposable && !labour

/-- How the agreement was made. -/
inductive Form where
  | signedDocument
  /-- Letters, electronic messages and the like that leave a record. -/
  | exchangeOfMessages
  /-- In general terms to which the signed contract refers. -/
  | byReference
  | electronicRecord
  /-- One side affirmed it in its pleading, the other did not deny it. -/
  | affirmedAndNotDenied
  | oralOnly
  deriving DecidableEq, Repr

/-- [L:2003:60 art. 9] «El convenio arbitral deberá constar por escrito, en un documento firmado por las partes o en un intercambio de cartas, telegramas, télex, fax u otros medios de telecomunicación que dejen constancia del acuerdo.» «conste en un
    documento al que éstas se hayan remitido» «conste y sea accesible para su ulterior consulta en soporte electrónico, óptico o de otro tipo» «su existencia sea afirmada por una parte y no negada por la otra» -/
def formOk : Form → Bool
  | .oralOnly => false
  | _ => true

/-- Who submits, as far as special rules go. -/
inductive Setting where
  | negotiatedContract
  /-- Contract on standard terms between traders: the rules on such contracts decide on the clause. -/
  | standardTerms (clauseValidUnderTheirRules : Bool)
  /-- `individuallyNegotiated`: no standard term; art. 90 speaks only of terms that were not negotiated one by one. -/
  | consumer (madeBeforeDispute consumerSystem sectorInstitutionByLaw individuallyNegotiated : Bool)
  /-- Clause put later into the articles of a company with this share of the votes, in basis points of the whole capital. -/
  | articlesOfCompany (votesFor : BasisPoints)
  /-- By will, for disputes on dividing or administering the estate. -/
  | will (partyIsForcedHeir : Bool)
  deriving DecidableEq, Repr

/-- Whether the agreement binds the party who does not want the arbitration.
    [L:2003:60 art. 9] «la validez de dicho convenio y su interpretación se regirán por lo dispuesto en las normas aplicables a ese tipo de contrato»
    [L:2003:60 art. 10] «entre herederos no forzosos o legatarios por cuestiones relativas a la distribución o administración de la herencia»
    [L:2003:60 art. 11-bis] «requerirá el voto favorable de, al menos, dos tercios de los votos correspondientes a las acciones o a las participaciones en que se divida el capital social»
    [RDLEG:2007:1 art. 57] «No serán vinculantes para los consumidores los convenios arbitrales suscritos con un empresario antes de surgir el conflicto. La suscripción de dicho convenio, tendrá para el empresario la consideración de aceptación del
    arbitraje» «siempre que el acuerdo de sometimiento reúna los requisitos exigidos por las normas aplicables»
    [RDLEG:2007:1 art. 90] «La sumisión a arbitrajes distintos del arbitraje de consumo, salvo que se trate de órganos de arbitraje institucionales creados por normas legales para un sector o un supuesto específico.»
    [RDLEG:2007:1 art. 82] «todas aquellas estipulaciones no negociadas individualmente» -/
def binds (f : Form) (s : Setting) (unwillingIsConsumer : Bool) : Bool :=
  formOk f && (match s with
    | .negotiatedContract => true
    | .standardTerms ok => ok
    | .consumer before system sector negotiated => if unwillingIsConsumer then !before && (system || sector || negotiated) else true
    | .articlesOfCompany votes => decide (20000 ≤ 3 * votes)
    | .will forced => !forced)

/-- A clause in the contract never holds the consumer, but holds the trader. After the dispute has arisen he too can agree. Reading: the unfairness of art. 90 is one against the consumer only. -/
theorem one_sided (sys sec neg : Bool) :
    binds .signedDocument (.consumer true sys sec neg) true = false ∧ binds .signedDocument (.consumer true sys sec neg) false = true ∧
    binds .signedDocument (.consumer false true sec neg) true = true := by cases sys <;> cases sec <;> cases neg <;> decide

/-- After the dispute has arisen, a standard form cannot bring the consumer before any other arbitrators than those of the consumer system or of a sector; an agreement negotiated with him can. -/
theorem after_the_dispute : binds .signedDocument (.consumer false false false false) true = false ∧ binds .signedDocument (.consumer false false false true) true = true := by decide

/-- Two thirds of all votes of the capital, not of those present. -/
theorem two_thirds : binds .signedDocument (.articlesOfCompany 6666) false = false ∧ binds .signedDocument (.articlesOfCompany 6667) false = true := by decide

/-- Clause in the articles that sends challenges of company resolutions to arbitrators: an institution must both run the arbitration and name them. For the other disputes in a company nothing of the kind is asked.
    [L:2003:60 art. 11-bis] «Las sociedades de capital podrán someter a arbitraje los conflictos que en ellas se planteen.» «podrán establecer que la impugnación de los acuerdos sociales por los socios o administradores quede sometida a la decisión de uno o varios árbitros, encomendándose la administración del arbitraje y la
    designación de los árbitros a una institución arbitral» -/
def companyClauseOk (onChallengeOfResolutions institutionRunsIt institutionNamesArbitrators : Bool) : Bool :=
  !onChallengeOfResolutions || (institutionRunsIt && institutionNamesArbitrators)

theorem no_ad_hoc_challenge : companyClauseOk true false false = false ∧ companyClauseOk true true false = false ∧ companyClauseOk false false false = true := by decide

/-- What the agreement does in court, and until when it must be raised: ten court days from the summons.
    [L:2003:60 art. 11] «impide a los tribunales conocer de las controversias sometidas a arbitraje, siempre que la parte a quien interese lo invoque mediante declinatoria. El plazo para la proposición de la declinatoria será dentro de los diez primeros días del
    plazo para contestar a la demanda.» «El convenio arbitral no impedirá a ninguna de las partes, con anterioridad a las actuaciones arbitrales o durante su tramitación, solicitar de un tribunal la adopción de medidas cautelares» -/
def courtExcluded (binding : Bool) (summoned : Date) (raised : Option Date) (p : Place) (interimMeasures : Bool) : Bool :=
  binding && !interimMeasures && (match raised with
    | some d => decide (d ≤ courtDaysExpiry p false summoned 10)
    | none => false)

/-- Whoever answers the claim without raising the clause has lost it. -/
theorem clause_lost_by_silence (b i : Bool) (d : Date) (p : Place) : courtExcluded b d none p i = false := by
  cases b <;> cases i <;> rfl

/-- The clause outlives the contract. [L:2003:60 art. 22] «La decisión de los árbitros que declare la nulidad del contrato no entrañará por sí sola la nulidad del convenio arbitral.» «Los árbitros estarán facultados para decidir sobre su propia competencia»
    «Los árbitros sólo podrán admitir excepciones opuestas con posterioridad si la demora resulta justificada.» -/
def clauseStands (_contractVoid clauseItselfVoid : Bool) : Bool := !clauseItselfVoid

/-! ## Arbitrators -/

/-- Number agreed; one if nothing was agreed; an even number is not allowed. [L:2003:60 art. 12] «Las partes podrán fijar libremente el número de árbitros, siempre que sea impar. A falta de acuerdo, se designará un solo árbitro.» -/
def number : Option Nat → Option Nat
  | none => some 1
  | some n => if n % 2 = 1 then some n else none

theorem never_two (a : Option Nat) (n : Nat) (h : number a = some n) : n % 2 = 1 := by
  cases a with
  | none => simp only [number, Option.some.injEq] at h; subst h; rfl
  | some m =>
    simp only [number] at h
    split at h
    · rename_i k; simp only [Option.some.injEq] at h; subst h; exact k
    · simp at h

/-- Agreement on who names the arbitrators. The parties are free as long as they stay equal, and may leave the choice to an institution. Reading: a party who alone names all of them, or most of them, is not equal to the other. The act does not say that the rest of the agreement falls with such a clause: the rules
    for want of agreement remain.
    [L:2003:60 art. 15] «Las partes podrán acordar libremente el procedimiento para la designación de los árbitros, siempre que no se vulnere el principio de igualdad. A falta de acuerdo, se aplicarán las siguientes reglas» [L:2003:60 art. 14] «Las partes podrán encomendar la administración del arbitraje y la designación de árbitros»
    [L:2003:60 art. 4] «esa facultad comprenderá la de autorizar a un tercero, incluida una institución arbitral, a que adopte esa decisión, excepto en el caso previsto en el artículo 34» -/
inductive NamingClause where
  /-- How many arbitrators each side names; a third or the court names the rest. -/
  | bySides (a b : Nat)
  | byInstitutionOrThirdPerson
  /-- Any other, with the finding on whether it breaks equality. -/
  | other (unequal : Finding)
  deriving DecidableEq, Repr

def NamingClause.valid : NamingClause → Option Bool
  | .bySides a b => some (decide (a = b))
  | .byInstitutionOrThirdPerson => some true
  | .other unequal => unequal.decide false true

theorem seller_names_the_arbitrator : (NamingClause.bySides 1 0).valid = some false ∧ (NamingClause.bySides 2 1).valid = some false ∧ (NamingClause.bySides 1 1).valid = some true := by decide

/-- Who names them if nothing was agreed. [L:2003:60 art. 15] «éste será nombrado por el tribunal competente a petición de cualquiera de las partes» «cada parte nombrará uno y los dos árbitros así designados nombrarán al tercero» «Si una parte no nombra al
    árbitro dentro de los 30 días siguientes a la recepción del requerimiento de la otra» «la designación del árbitro se hará por el tribunal competente» «Si los demandantes o los demandados no se pusieran de acuerdo sobre el árbitro que les corresponde nombrar, todos los árbitros serán designados por el tribunal competente» «En el arbitraje con más de tres árbitros, todos serán nombrados por el tribunal competente» -/
inductive NamedBy where
  | court
  /-- The court names only the one who is missing. -/
  | courtInPlaceOfTheSilentParty
  | eachPartyOneAndTheyTheThird
  deriving DecidableEq, Repr

/-- `oneSideDivided`: several claimants or several respondents cannot agree on theirs. -/
def namedBy (n : Nat) (partyLetThirtyDaysPass oneSideDivided : Bool) : NamedBy :=
  if n ≠ 3 ∨ oneSideDivided then .court else if partyLetThirtyDaysPass then .courtInPlaceOfTheSilentParty else .eachPartyOneAndTheyTheThird

/-- A party who names nobody does not cost the other its own arbitrator; claimants who disagree among themselves cost the respondent his. -/
theorem silence_and_division : namedBy 3 true false = .courtInPlaceOfTheSilentParty ∧ namedBy 3 false true = .court ∧ namedBy 1 false false = .court := by decide

/-- Jurists needed, unless agreed otherwise. [L:2003:60 art. 15] «Salvo acuerdo en contrario de las partes, en los arbitrajes que no deban decidirse en equidad, cuando el arbitraje se haya de resolver por árbitro único se requerirá la condición de jurista al árbitro que
    actúe como tal. Cuando el arbitraje se haya de resolver por tres o más árbitros, se requerirá que al menos uno de ellos tenga la condición de jurista.»
    [L:2003:60 art. 34] «Los árbitros sólo decidirán en equidad si las partes les han autorizado expresamente para ello.» «Sin perjuicio de lo dispuesto en el apartado anterior» -/
def juristOk (jurists : Nat) (equityExpresslyAuthorised otherwiseAgreed : Bool) : Bool :=
  otherwiseAgreed || equityExpresslyAuthorised || decide (1 ≤ jurists)

/-- Whether a person can be challenged with success.
    [L:2003:60 art. 17] «Todo árbitro debe ser y permanecer durante el arbitraje independiente e imparcial. En todo caso, no podrá mantener con las partes relación personal, profesional o comercial.» «Una parte sólo podrá recusar al árbitro nombrado por ella, o en cuyo
    nombramiento haya participado, por causas de las que haya tenido conocimiento después de su designación.» «Salvo acuerdo en contrario de las partes, el árbitro no podrá haber intervenido como mediador en el mismo conflicto» -/
structure Challenge where
  relationWithParty : Bool
  wasMediator : Bool
  mediatorAllowedByParties : Bool
  lacksAgreedQualification : Bool
  doubts : Finding
  namedByChallengerWhoKnew : Bool
  deriving DecidableEq, Repr

def challengeSucceeds (c : Challenge) : Option Bool :=
  if c.namedByChallengerWhoKnew then some false
  else if c.relationWithParty || c.lacksAgreedQualification || (c.wasMediator && !c.mediatorAllowedByParties) then some true
  else c.doubts.decide true false

theorem known_ground_is_waived (c : Challenge) (h : c.namedByChallengerWhoKnew = true) : challengeSucceeds c = some false := by simp [challengeSucceeds, h]

/-- Expiry of a time of the act: calendar days; only a last day that is a holiday moves to the next working day. Reading: a Saturday is no holiday by itself, so it is neither moved nor passed over. The parties may agree otherwise.
    [L:2003:60 art. 5] «Salvo acuerdo en contrario de las partes y con exclusión, en todo caso, de los actos de comunicación realizados dentro de un procedimiento judicial» «Si el último día del plazo fuere festivo en el lugar de recepción de la notificación o comunicación,
    se prorrogará hasta el primer día laborable siguiente.» «Los plazos establecidos por días se computarán por días naturales.» -/
def isHoliday (p : Place) (d : Date) : Bool := decide (d.dayOfWeek = .sunday) || d.isNationalHoliday || p.localHoliday d
def expiry (p : Place) (received : Date) (s : Span) : Date := rollForward (fun d => !isHoliday p d) searchDays (s.lastDay received)

/-- A time that ends on a plain Saturday is over that day; in an administrative procedure it would run until Monday. -/
theorem saturday_counts : expiry .plain ⟨2026, 3, 6⟩ (.days 15) = ⟨2026, 3, 21⟩ ∧ adminExpiry .plain ⟨2026, 3, 6⟩ (.days 15) = ⟨2026, 3, 23⟩ := by decide

/-- [L:2003:60 art. 16] «Salvo que las partes hayan dispuesto otra cosa, cada árbitro, dentro del plazo de 15 días a contar desde el siguiente a la comunicación del nombramiento, deberá comunicar su aceptación a quien lo designó.»
    [L:2003:60 art. 18] «dentro de los quince días siguientes a aquel en que tenga conocimiento de la aceptación o de cualquiera de las circunstancias» -/
def acceptanceDays : Nat := 15
def challengeDays : Nat := 15

/-- August counts for arbitrators, unlike in court. -/
theorem august_counts : expiry .plain ⟨2026, 7, 31⟩ (.days 15) = ⟨2026, 8, 17⟩ ∧ courtDaysExpiry .plain false ⟨2026, 7, 31⟩ 15 = ⟨2026, 9, 21⟩ := by decide

/-- A party that knows of a defect in rules it could have set aside and says nothing cannot use it later. [L:2003:60 art. 6] «no la denunciare dentro del plazo previsto para ello o, en su defecto, tan pronto como le sea posible, se considerará que renuncia a las facultades de
    impugnación» -/
def defectUsable (knew objectedInTime ruleMandatory : Bool) : Bool := ruleMandatory || !knew || objectedInTime

/-! ## Clauses on the proceedings -/

/-- What an agreement can settle on the conduct of the arbitration.
    [L:2003:60 art. 24] «Deberá tratarse a las partes con igualdad y darse a cada una de ellas suficiente oportunidad de hacer valer sus derechos.» [L:2003:60 art. 25] «Conforme a lo dispuesto en el artículo anterior, las partes podrán convenir libremente el procedimiento»
    [L:2003:60 art. 26] «Las partes podrán determinar libremente el lugar del arbitraje.» [L:2003:60 art. 28] «Las partes podrán acordar libremente el idioma o los idiomas del arbitraje.» «Salvo que en el acuerdo de las partes se haya previsto otra cosa» «En todo caso, los testigos, peritos y terceras personas que intervengan en el
    procedimiento arbitral, tanto en actuaciones orales como escritas, podrán utilizar su lengua propia.»
    [L:2003:60 art. 30] «Salvo acuerdo en contrario de las partes, los árbitros decidirán si han de celebrarse audiencias» «No obstante, a menos que las partes hubiesen convenido que no se celebren audiencias» «Las partes serán citadas a todas las audiencias con suficiente antelación» «De todas las alegaciones escritas, documentos y demás
    instrumentos que una parte aporte a los árbitros se dará traslado a la otra parte.»
    [L:2003:60 art. 32] «Salvo acuerdo en contrario de las partes, los árbitros podrán nombrar, de oficio o a instancia de parte, uno o más peritos» [L:2003:60 art. 23] «Salvo acuerdo en contrario de las partes, los árbitros podrán, a instancia de cualquiera de ellas, adoptar las medidas cautelares»
    [L:2003:60 art. 40] «Contra un laudo definitivo podrá ejercitarse la acción de anulación» -/
inductive ProcedureClause where
  | placeOrLanguage
  /-- Decision on the papers, no hearing at all. -/
  | noHearings
  | noExpertsNamedByArbitrators
  | noInterimMeasuresByArbitrators
  | equity
  /-- One side is not heard, or has less time or fewer means than the other. -/
  | unequalOrUnheard
  | noSummonsToHearings
  | papersNotPassedOn
  | witnessesTiedToLanguage
  | noReasonsInAward
  /-- Renounced beforehand: the act gives the action and does not speak of a waiver. -/
  | noAnnulment
  /-- Renounced beforehand: art. 11 says only that an agreement to arbitrate does not take this way by itself. -/
  | noInterimMeasuresByCourts
  deriving DecidableEq, Repr

def ProcedureClause.valid : ProcedureClause → Option Bool
  | .placeOrLanguage | .noHearings | .noExpertsNamedByArbitrators | .noInterimMeasuresByArbitrators | .equity => some true
  | .unequalOrUnheard | .noSummonsToHearings | .papersNotPassedOn | .witnessesTiedToLanguage | .noReasonsInAward => some false
  | .noAnnulment | .noInterimMeasuresByCourts => none

/-- The parties can do without hearings, but where there are hearings nobody can be left without a summons. -/
theorem hearings : ProcedureClause.noHearings.valid = some true ∧ ProcedureClause.noSummonsToHearings.valid = some false := by decide

/-! ## Award -/

/-- Last day for the award: six months from the answer or the end of the time for it, and up to two more by a reasoned decision unless the parties have excluded that; they can also agree on another time.
    [L:2003:60 art. 37] «los árbitros deberán decidir la controversia dentro de los seis meses siguientes a la fecha de presentación de la contestación a que se refiere el artículo 29 o de expiración del plazo para presentarla. Salvo acuerdo en contrario de las partes, este
    plazo podrá ser prorrogado por los árbitros, por un plazo no superior a dos meses, mediante decisión motivada.» -/
def awardBy (answer : Date) (reasonedExtension : Nat) (extensionExcluded : Bool) (agreed : Option Date) : Date :=
  agreed.getD (answer.addMonths (6 + if extensionExcluded then 0 else min 2 reasonedExtension))

/-- Eight months are the most without the consent of the parties. -/
theorem eight_months_at_most (a : Date) (h : Real a) (e : Nat) (x : Bool) : awardBy a e x none ≤ a.addMonths 8 :=
  addMonths_mono a h (by split <;> omega)

/-- A late award is still good; the arbitrators may be liable. [L:2003:60 art. 37] «no afectará a la eficacia del convenio arbitral ni a la validez del laudo dictado, sin perjuicio de la responsabilidad en que hayan podido incurrir los árbitros» -/
def lateAwardValid (partiesAgreedOtherwise : Bool) : Bool := !partiesAgreedOtherwise

/-- Form of the award; the reasons may be missing only in an award on terms that the parties agreed. [L:2003:60 art. 37] «Todo laudo deberá constar por escrito y ser firmado por los árbitros» «El laudo deberá ser siempre motivado, a menos que se trate de un laudo pronunciado en los
    términos convenidos por las partes» -/
def awardFormOk (written signed reasoned onAgreedTerms : Bool) : Bool := written && signed && (reasoned || onAgreedTerms)

/-- Signatures: with several arbitrators those of the majority are enough, or the president's alone, if the award says why the others are missing. [L:2003:60 art. 37] «bastarán las firmas de la mayoría de los miembros del colegio arbitral o sólo la de su presidente, siempre que se manifiesten las razones de la falta de una o más firmas» -/
def signaturesOk (arbitrators signed : Nat) (presidentSigned reasonsGiven : Bool) : Bool :=
  decide (signed = arbitrators) || (decide (1 < arbitrators) && reasonsGiven && (decide (arbitrators < 2 * signed) || presidentSigned))

theorem one_refuses_to_sign : signaturesOk 3 2 true true = true ∧ signaturesOk 3 2 true false = false ∧ signaturesOk 3 1 true true = true := by decide

/-- Votes: the majority, and without one the president alone. [L:2003:60 art. 35] «toda decisión se adoptará por mayoría, salvo que las partes hubieren dispuesto otra cosa. Si no hubiere mayoría, la decisión será tomada por el presidente» -/
def decidedByPresident (votesForBest arbitrators : Nat) : Bool := decide (2 * votesForBest ≤ arbitrators)

/-- Absence is no admission. [L:2003:60 art. 31] «Salvo acuerdo en contrario de las partes, cuando, sin alegar causa suficiente a juicio de los árbitros» «sin que esa omisión se considere como allanamiento o admisión de los hechos» «los árbitros darán por terminadas las actuaciones» -/
inductive Absent where
  | claimantFilesNoClaim
  | respondentFilesNoAnswer
  | partyMissesHearing
  deriving DecidableEq, Repr

def arbitrationGoesOn : Absent → Bool
  | .claimantFilesNoClaim => false
  | _ => true

/-! ## After the award -/

/-- [L:2003:60 art. 41] «El laudo sólo podrá ser anulado cuando la parte que solicita la anulación alegue y pruebe» «Que el convenio arbitral no existe o no es válido.» «Que no ha sido debidamente notificada de la designación de un árbitro o de las actuaciones arbitrales o no ha
    podido, por cualquier otra razón, hacer valer sus derechos.» «Que los árbitros han resuelto sobre cuestiones no sometidas a su decisión.» «salvo que dicho acuerdo fuera contrario a una norma imperativa de esta Ley» «Que los árbitros han resuelto sobre cuestiones no susceptibles de
    arbitraje.» «Que el laudo es contrario al orden público.» -/
inductive Ground where
  | noValidAgreement
  | noNoticeOrDefence
  | beyondSubmission
  | appointmentOrProcedureWrong
  | notArbitrable
  | publicOrder
  /-- Wrong view of the evidence or of the law. -/
  | wrongOnTheMerits
  deriving DecidableEq, Repr

def Ground.annuls : Ground → Bool
  | .wrongOnTheMerits => false
  | _ => true

/-- When the appointment or the proceedings were wrong: against the agreement, or against the act where there was none. An agreement that broke a mandatory rule does not count; reading: the act is then the measure.
    [L:2003:60 art. 41] «Que la designación de los árbitros o el procedimiento arbitral no se han ajustado al acuerdo entre las partes, salvo que dicho acuerdo fuera contrario a una norma imperativa de esta Ley, o, a falta de dicho acuerdo, que no se han ajustado a esta ley.» -/
def procedureWrong (agreed againstMandatoryRule agreementKept actKept : Bool) : Bool := if agreed && !againstMandatoryRule then !agreementKept else !actKept

/-- Whoever was denied an unequal privilege that the clause gave him has no ground. -/
theorem void_privilege : procedureWrong true true false true = false := by decide

/-- Grounds that the court takes up by itself, and those that strike only a part. [L:2003:60 art. 41] «podrán ser apreciados por el tribunal que conozca de la acción de anulación de oficio» «siempre que puedan separarse de las demás» -/
def Ground.ofCourtsOwn : Ground → Bool
  | .noNoticeOrDefence | .notArbitrable | .publicOrder => true
  | _ => false

def Ground.onlyPart (separable : Bool) : Ground → Bool
  | .beyondSubmission | .notArbitrable => separable
  | _ => false

theorem error_is_final : Ground.wrongOnTheMerits.annuls = false ∧ ∀ g : Ground, g.ofCourtsOwn = true → g.annuls = true := by
  refine ⟨rfl, ?_⟩
  intro g; cases g <;> decide

/-- Requests to the arbitrators after the award. [L:2003:60 art. 39] «La corrección de cualquier error de cálculo» «La aclaración de un punto» «El complemento del laudo» «La rectificación de la extralimitación parcial del laudo» «Dentro de los diez días siguientes a la notificación del laudo, salvo que las partes hayan
    acordado otro plazo» -/
inductive Request where
  | correction
  | clarification
  | completion
  | cuttingBack
  deriving DecidableEq, Repr

def Request.namedInArt41 : Request → Bool
  | .cuttingBack => false
  | _ => true

/-- Last day to sue for annulment: two months from the notice; after a request, from the notice of the decision on it or from the end of the time for it (the date given with the request). `none` after a request that the article does not name. Reading: art. 5 counts this time too, since it runs from a notice and is set by this act;
    a last day that is a holiday moves.
    [L:2003:60 art. 41] «dentro de los dos meses siguientes a su notificación o, en caso de que se haya solicitado corrección, aclaración o complemento del laudo, desde la notificación de la resolución sobre esta solicitud, o desde la expiración del plazo para adoptarla» [L:2003:60 art. 5] «Los plazos establecidos en esta ley se computarán desde el
    día siguiente al de recepción de la notificación o comunicación.» -/
def annulmentUntil (p : Place) (awardNotified : Date) : Option (Request × Date) → Option Date
  | none => some (expiry p awardNotified (.months 2))
  | some (r, decidedOrDue) => if r.namedInArt41 then some (expiry p decidedOrDue (.months 2)) else none

theorem annulment_example : annulmentUntil .plain ⟨2026, 3, 2⟩ none = some ⟨2026, 5, 2⟩ ∧ annulmentUntil .plain ⟨2026, 3, 2⟩ (some (.correction, ⟨2026, 3, 20⟩)) = some ⟨2026, 5, 20⟩ := by decide

/-- FINDING: art. 39 lists four requests to the arbitrators, art. 41.4 only three of them when it moves the start of the two months, and art. 38 the same three. Whoever asks to have an award cut back because it goes too far (*extralimitación*) is not told whether his two months wait for the answer; the reform of
    2011 added the fourth request and left art. 41.4 as it was. The careful party sues within two months of the award itself. -/
theorem one_request_forgotten (p : Place) (award due : Date) (r : Request) : annulmentUntil p award (some (r, due)) = none ↔ r = .cuttingBack := by
  cases r <;> simp [annulmentUntil, Request.namedInArt41]

/-- Days in which the arbitrators answer: ten, or twenty for the last two; months instead when it is international. [L:2003:60 art. 39] «en el plazo de diez días, y sobre la solicitud de complemento y la rectificación de la extralimitación, en el plazo de veinte días» «serán plazos de uno y dos
    meses, respectivamente» -/
def Request.answerTime (international : Bool) : Request → Span
  | .correction | .clarification => if international then .months 1 else .days 10
  | .completion | .cuttingBack => if international then .months 2 else .days 20

/-- An award is final and can be enforced at once, even while its annulment is asked; security for the whole and the damage stops it. No appeal against the judgment on annulment.
    [L:2003:60 art. 43] «El laudo produce efectos de cosa juzgada» [L:2003:60 art. 45] «El laudo es ejecutable aun cuando contra él se haya ejercitado acción de anulación. No obstante, en ese caso el ejecutado podrá solicitar al tribunal competente la suspensión de la ejecución,
    siempre que ofrezca caución por el valor de la condena más los daños y perjuicios» [L:2003:60 art. 42] «Frente a la sentencia que se dicte no cabrá recurso alguno.» -/
def enforcementStays (annulmentAsked : Bool) (security condemned damage : NatCents) : Bool := annulmentAsked && decide (condemned + damage ≤ security)

theorem asking_alone_stops_nothing (c d : NatCents) (h : 0 < c) : enforcementStays true 0 c d = false := by
  simp only [enforcementStays, NatCents, Bool.true_and, decide_eq_false_iff_not] at *
  omega

/-! ## Consumer system -/

/-- What a consumer can bring. [RD:2024:713 art. 2] «Únicamente podrán ser objeto de arbitraje de consumo las controversias surgidas entre consumidores o usuarios y empresarios» «Que versen sobre intoxicación, lesión, muerte o aquellos en que existan indicios racionales de delito, incluida la
    responsabilidad por daños y perjuicios directamente derivada de ellos» «No obstante lo previsto en el apartado anterior»
    [RDLEG:2007:1 art. 57] «siempre que el conflicto no verse sobre intoxicación, lesión o muerte o existan indicios racionales de delito»
    [RD:2024:713 art. 35] «Si el consumidor no se hubiera puesto previamente en contacto con el empresario» «En todo caso, la reclamación habrá de ser admitida si hubiera transcurrido más de un mes desde que el consumidor presentó la reclamación al empresario y este no hubiera comunicado su
    resolución.» «transcurrido más de un año desde la interposición de la reclamación al efecto ante el empresario reclamado» «salvo que, en este último caso, se acredite el desistimiento del primer procedimiento» -/
structure ConsumerRequest where
  requestedByConsumer : Bool
  injuryDeathOrCrime : Bool
  publicServiceNotEconomic : Bool
  /-- Day on which the consumer complained to the trader. -/
  complained : Option Date
  traderAnswered : Bool
  filed : Date
  decidedOrPendingInCourt : Bool
  /-- Finding on whether it is unfounded or vexatious. -/
  unfounded : Finding
  deriving DecidableEq, Repr

/-- Whether the consumer has first tried with the trader and is neither too early nor too late. Before a month without an answer the request lacks a paper that it must have. [RD:2024:713 art. 32] «La respuesta del empresario a la reclamación interpuesta ante el mismo o, en caso de no haber sido atendida transcurrido un mes desde su presentación» -/
def ConsumerRequest.timely (r : ConsumerRequest) : Bool := match r.complained with
  | none => false
  | some d => (r.traderAnswered || decide (d.addMonths 1 < r.filed)) && decide (r.filed ≤ d.addYears 1)

def ConsumerRequest.admitted (r : ConsumerRequest) : Option Bool :=
  if !r.requestedByConsumer || r.injuryDeathOrCrime || r.publicServiceNotEconomic || !r.timely || r.decidedOrPendingInCourt then some false
  else r.unfounded.decide false true

/-- A trader cannot start it, and after a year from the complaint it is too late, though the claim itself may live on in court. -/
theorem trader_cannot_start (r : ConsumerRequest) (h : r.requestedByConsumer = false) : r.admitted = some false := by simp [ConsumerRequest.admitted, h]

theorem year_from_complaint :
    (ConsumerRequest.admitted ⟨true, false, false, some ⟨2025, 6, 1⟩, false, ⟨2026, 6, 1⟩, false, .denied⟩) = some true ∧
    (ConsumerRequest.admitted ⟨true, false, false, some ⟨2025, 6, 1⟩, false, ⟨2026, 6, 2⟩, false, .denied⟩) = some false := by decide

/-- When the trader is bound to answer in the system.
    [RD:2024:713 art. 23] «el convenio arbitral se entenderá válidamente formalizado por la mera presentación de la solicitud de arbitraje, siempre que la pretensión esté incluida en el ámbito de la actividad de la empresa» «el empresario utiliza o exhibe el distintivo público de adhesión al Sistema
    Arbitral de Consumo, sin existir oferta de adhesión previa o habiendo perdido esta sus efectos» «preferentemente en los formularios normalizados»
    [RD:2024:713 art. 36] «otorgándole un plazo de diez días hábiles para la aceptación o rechazo de la solicitud» «Si el empresario, en el plazo otorgado no acepta la invitación para resolver el litigio, se procederá a dictar resolución de archivo de la solicitud, dejando expedita la vía judicial»
    [RDLEG:2007:1 art. 58] «Quedarán sin efecto los convenios arbitrales y las ofertas públicas de adhesión al arbitraje de consumo formalizados por quienes sean declarados en concurso de acreedores.» -/
inductive Trader where
  /-- Offer in force; whether the claim belongs to the activity that it covers. -/
  | publicOffer (claimWithinActivity : Bool)
  /-- Shows the badge of the system without an offer in force. -/
  | showsBadge
  | earlierClause
  | accepts
  | silentOrRefuses
  deriving DecidableEq, Repr

def traderBound (insolvencyDeclared : Bool) (t : Trader) : Bool := !insolvencyDeclared && (match t with
  | .publicOffer within => within
  | .silentOrRefuses => false
  | _ => true)

/-- Silence is a refusal: the consumer is left with the court. The badge on the door binds without any signature. -/
theorem silence_and_badge : traderBound false .silentOrRefuses = false ∧ traderBound false .showsBadge = true := by decide

/-- End of an offer after the trader withdraws it: a month, or longer if the offer or the withdrawal says so. [RD:2024:713 art. 28] «La denuncia tendrá efectos transcurrido un mes desde la fecha de su comunicación a la Junta Arbitral, salvo que en la oferta pública de adhesión o en la denuncia se establezca un plazo superior» «no afectará a los convenios arbitrales válidamente formalizados con anterioridad» -/
def offerEnds (withdrawn : Date) (laterDayStated : Option Date) : Date := Date.max (withdrawn.addMonths 1) (laterDayStated.getD withdrawn)

/-- Offer that says nothing on it: decided in equity, without end. [RD:2024:713 art. 24] «En el supuesto de no constar cualquiera de estos extremos, la oferta se entenderá realizada en equidad y por tiempo indefinido.» -/
def equityByDefault (offerSays : Option Bool) : Bool := offerSays.getD true

/-- The default is turned round. In general arbitration the arbitrators judge by law unless equity was expressly chosen; in the consumer system a silent offer means equity. This is meant: the consumer act allows it. The additional provision of the act on arbitration names for it the consumer act of 1984, which the text of 2007 has replaced.
    [RDLEG:2007:1 art. 57] «En dicho reglamento podrá preverse la decisión en equidad, salvo que las partes opten expresamente por el arbitraje de derecho»
    [L:2003:60 art. da-unica] «Esta ley será de aplicación supletoria al arbitraje a que se refiere la Ley 26/1984, de 19 de julio, general de defensa de consumidores y usuarios, que en sus normas de desarrollo podrá establecer la decisión en equidad, salvo que las partes opten expresamente por el
    arbitraje en derecho.» -/
theorem equity_default_turned : equityByDefault none = true ∧ juristOk 0 false false = false := by decide

/-- One arbitrator or three. [RD:2024:713 art. 12] «Cuando las partes en litigio así lo acuerden.» «Cuando el importe de la pretensión de la controversia sea inferior a 600 euros, salvo que la persona titular de la presidencia de la Junta Arbitral de Consumo decida designar un órgano colegiado» «aunque
    la cuantía de la pretensión sea superior a 600 euros» «salvo que en el momento de alcanzarse el acuerdo ya se hubiera designado un órgano arbitral colegiado» [RD:2024:713 art. 13] «integrado por tres árbitros acreditados» -/
def consumerArbitrators (amount : NatCents) (partiesWantOne simple presidentWantsThree : Bool) : Nat :=
  if partiesWantOne || simple then 1 else if amount < euros 600 && !presidentWantsThree then 1 else 3

/-- Last day for the award to be given and notified. [RD:2024:713 art. 45] «en un plazo de noventa días naturales contados desde que se acuerde el inicio del procedimiento» «una prórroga de hasta noventa días naturales adicionales» -/
def consumerAwardBy (begun : Date) (extraDays : Nat) : Date := begun.addDays (90 + min 90 extraDays)

theorem consumer_award_example : consumerAwardBy ⟨2026, 3, 2⟩ 0 = ⟨2026, 5, 31⟩ ∧ consumerAwardBy ⟨2026, 3, 2⟩ 200 = ⟨2026, 8, 29⟩ := by decide

end SpanishLaw.Public.Arbitration
