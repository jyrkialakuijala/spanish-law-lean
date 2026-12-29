import SpanishLaw.Public.CivilProcedure

/-!
# Which court: Spanish courts, place, forum clauses

International jurisdiction by the Spanish act (treaties and European Union rules go first and are not modelled), the court of the place, clauses that choose
a court (*sumisión expresa*), and the objection to jurisdiction (*declinatoria*). Arbitration has its own module.

COVERS L:2000:1 36-65
COVERS LO:1985:6 21, 22, 22-bis, 22-ter, 22-quater, 22-quinquies, 22-sexies, 22-septies, 22-octies, 22-nonies
LEFT OUT L:2000:1 36, 37, 38, 39: immunity, other branches of the courts, examination by the court of its own motion
LEFT OUT L:2000:1 40, 41, 42, 43: stay for criminal, administrative or other civil proceedings
LEFT OUT L:2000:1 44, 46, 48, 49, 49-bis, 53, 58, 60, 61, 62: internal rules on competence and conflicts between courts
LEFT OUT L:2000:1 45: general competence of the courts of first instance
LEFT OUT LO:1985:6 22-quinquies: insurer sued where the harm happened
LEFT OUT L:2000:1 50, 51: persons without a known residence; bodies without legal personality
LEFT OUT L:2000:1 52: courts for patents, trade marks and appeals from the patent office
LEFT OUT L:2000:1 63, 64, 65: filing at the home of the defendant, security, effects of the decision
LEFT OUT LO:1985:6 21: immunity
LEFT OUT RDLEG:2007:1 90: arbitration clauses, in `Arbitration`
LEFT OUT LO:1985:6 22: seasonal lets between persons of one Member State
LEFT OUT LO:1985:6 22-bis: submission in matters of persons, family and succession
LEFT OUT LO:1985:6 22-quater, 22-septies, 22-nonies: family and succession; insolvency; proceedings pending abroad
LEFT OUT LO:1985:6 22-octies: time at which jurisdiction is judged
-/

namespace SpanishLaw.Public.Jurisdiction

open SpanishLaw.Core
open SpanishLaw.Public.CivilProcedure

/-! ## The court of the place -/

/-- Kind of dispute for the territorial rules. -/
inductive Dispute where
  | rightInLand
  | accountsOfAdministrator
  | guaranteeOfAnotherObligation
  | inheritance
  | supportOfPersonWithDisability
  | fundamentalRight
  | lease
  | condominium
  | trafficDamage
  | companyResolution
  | intellectualProperty
  | unfairCompetition
  | generalTermsClaim
  | generalTermsInjunction
  | consumerInjunction
  /-- Insurance, instalment sale of movables or its financing, services or movables under a contract preceded by a public offer. -/
  | insuranceInstalmentOrOffer
  /-- Other individual action of a consumer. -/
  | consumerIndividual
  | general
  deriving DecidableEq, Repr

/-- A place that founds competence. -/
inductive Forum where
  | whereLandLies
  | domicileOfDefendant
  | domicileOfClaimant
  | domicileOfInsuredBuyerBorrowerOrAcceptor
  | domicileOfConsumer
  | lastDomicileOfDeceased
  | mostOfTheEstate
  | residenceOfPersonConcerned
  | whereDamageHappened
  | whereInfringementHappened
  | seatOfCompany
  | establishmentOfDefendant
  | whereAccountsAreDue
  | courtOfMainObligation
  | whereIllicitCopiesAre
  /-- Where a trader or professional works; with several establishments, any of them. -/
  | whereDefendantTrades
  /-- Where the relation arose or takes effect, if the legal person has an establishment open to the public or a representative there. -/
  | whereRelationAroseOrTakesEffect
  deriving DecidableEq, Repr

/-- Who is sued, as far as the general rules tell. -/
inductive Defendant where
  | privatePerson
  /-- A natural person, sued on the business or profession. -/
  | traderInBusiness
  | legalPerson (businessDispute establishmentOrRepresentativeThere : Bool)
  deriving DecidableEq, Repr

/-- Places of the general rules, at the choice of the claimant. Reading: a company is a trader too.
    [L:2000:1 art. 50] «Los empresarios y profesionales, en los litigios derivados de su actividad empresarial o profesional, también podrán ser demandados en el lugar donde se
    desarrolle dicha actividad» «en cualquiera de ellos a elección del actor»
    [L:2000:1 art. 51] «También podrán ser demandadas en el lugar donde la situación o relación jurídica a que se refiera el litigio haya nacido o deba surtir efectos, siempre que en dicho
    lugar tengan establecimiento abierto al público o representante autorizado para actuar en nombre de la entidad.» -/
def generalForums : Defendant → List Forum
  | .privatePerson => [.domicileOfDefendant]
  | .traderInBusiness => [.domicileOfDefendant, .whereDefendantTrades]
  | .legalPerson business there =>
      .domicileOfDefendant :: ((if business then [.whereDefendantTrades] else []) ++ (if there then [.whereRelationAroseOrTakesEffect] else []))

/-- Places open to the claimant in Spain. Those that serve only when the first is missing are left out.
    [L:2000:1 art. 50] «Salvo que la Ley disponga otra cosa, la competencia territorial corresponderá al tribunal del domicilio del demandado»
    [L:2000:1 art. 51] «Salvo que la Ley disponga otra cosa, las personas jurídicas serán demandadas en el lugar de su domicilio.»
    [L:2000:1 art. 52] «en que la infracción se haya cometido o existan indicios de su comisión o en que se encuentren ejemplares ilícitos, a elección del demandante»
    «En los juicios en que se ejerciten acciones reales sobre bienes inmuebles será tribunal competente el del lugar en que esté sita la cosa
    litigiosa.» «En los juicios sobre arrendamientos de inmuebles y en los de desahucio, será competente el tribunal del lugar en que esté sita la finca.»
    «será competente el tribunal del lugar en que se causaron los daños» «En materia de impugnación de acuerdos sociales será tribunal competente el del
    lugar del domicilio social.» «En los procesos en que se ejerciten acciones para que se declare la no incorporación al contrato o la nulidad de las cláusulas de
    condiciones generales de la contratación, será competente el tribunal del domicilio del demandante.»
    «será competente el tribunal del domicilio del asegurado, comprador o prestatario o el del domicilio de quien hubiere aceptado la oferta, respectivamente, o el que
    corresponda conforme a las normas de los artículos 50 y 51, a elección del demandante»
    «será competente, a elección del consumidor o usuario, el tribunal de su domicilio o el tribunal correspondiente conforme a los artículos 50 y 51» -/
def forums (d : Defendant) : Dispute → List Forum
  | .rightInLand | .lease | .condominium => [.whereLandLies]
  | .accountsOfAdministrator => [.whereAccountsAreDue]
  | .guaranteeOfAnotherObligation => [.courtOfMainObligation]
  | .inheritance => [.lastDomicileOfDeceased]
  | .supportOfPersonWithDisability => [.residenceOfPersonConcerned]
  | .fundamentalRight | .generalTermsClaim => [.domicileOfClaimant]
  | .trafficDamage => [.whereDamageHappened]
  | .companyResolution => [.seatOfCompany]
  | .intellectualProperty => [.whereInfringementHappened, .whereIllicitCopiesAre]
  | .unfairCompetition | .generalTermsInjunction | .consumerInjunction => [.establishmentOfDefendant]
  | .insuranceInstalmentOrOffer => [.domicileOfInsuredBuyerBorrowerOrAcceptor] ++ generalForums d
  | .consumerIndividual => [.domicileOfConsumer] ++ generalForums d
  | .general => generalForums d

/-- A bank can be sued where the branch made the contract, a private person only at home. -/
theorem company_sued_at_its_branch :
    .whereRelationAroseOrTakesEffect ∈ forums (.legalPerson true true) .general ∧ forums .privatePerson .general = [.domicileOfDefendant] := by decide

/-- Whether the parties cannot depart from the rule of place.
    [L:2000:1 art. 54] «Las reglas legales atributivas de la competencia territorial sólo se aplicarán en defecto de sumisión expresa o tácita de las partes a los
    tribunales de una determinada circunscripción. Se exceptúan las reglas establecidas en los números 1.º y 4.º a 15.º del apartado 1 y en el apartado 2 del
    artículo 52 y las demás a las que esta u otra Ley atribuya expresamente carácter imperativo.» -/
def mandatoryPlace : Dispute → Bool
  | .accountsOfAdministrator | .guaranteeOfAnotherObligation | .consumerInjunction | .consumerIndividual | .general => false
  | _ => true

/-! ## Forum clauses inside Spain -/

/-- A clause on the court of the place, and the dispute it is held against. -/
structure Clause where
  dispute : Dispute
  matter : Matter
  value : Option NatCents
  /-- Contract of adhesion, or with general terms imposed by one side. -/
  imposedTerms : Bool
  withConsumer : Bool
  /-- The district (*circunscripción*) is named with precision. -/
  districtNamed : Bool
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 54] «Tampoco será válida la sumisión expresa o tácita en los asuntos que deban decidirse por el juicio verbal.» «No será válida la sumisión expresa contenida
    en contratos de adhesión, o que contengan condiciones generales impuestas por una de las partes, o que se hayan celebrado con consumidores o usuarios.»
    [L:2000:1 art. 55] «designando con precisión la circunscripción a cuyos tribunales se sometieren» -/
def expressValid (c : Clause) : Bool :=
  !mandatoryPlace c.dispute && decide (track c.matter c.value = .ordinary) && !c.imposedTerms && !c.withConsumer && c.districtNamed

/-- Submission by conduct is open also where general terms or a consumer bar the clause.
    [L:2000:1 art. 56] «Se entenderán sometidos tácitamente» «cualquier gestión que no sea la de proponer en forma la declinatoria» «no comparezca en juicio o lo haga cuando
    haya precluido la facultad de proponer la declinatoria» -/
def tacitPossible (c : Clause) : Bool := !mandatoryPlace c.dispute && decide (track c.matter c.value = .ordinary)

theorem express_needs_tacit (c : Clause) (h : expressValid c = true) : tacitPossible c = true := by
  simp only [expressValid, tacitPossible, Bool.and_eq_true] at *; exact h.1.1.1

/-- Even two companies that negotiate each word cannot choose the court for a claim of up to 15 000 euros. -/
theorem clause_void_for_oral_claims (c : Clause) (v : NatCents) (m : trackByMatter c.matter = none) (hv : c.value = some v) (h : v ≤ oralLimit) :
    expressValid c = false := by
  simp [expressValid, track, m, hv, trackByValue, h]

/-- The same clause of one contract works for a claim of 15 001 euros and not for one of 15 000. -/
theorem clause_depends_on_amount :
    expressValid ⟨.general, .other, some (euros 15000), false, false, true⟩ = false ∧
    expressValid ⟨.general, .other, some (euros 15001), false, false, true⟩ = true := by decide

/-- FINDING: the consumer's own choice of court, added later as paragraph 3 of art. 52, is not among the mandatory rules of art. 54. A clause against him is void all the
    same, but he can lose his court by silence, while a buyer on instalments, protected by paragraph 2, cannot. -/
theorem consumer_can_lose_court_by_silence (m : Matter) (v : Option NatCents) (h : track m v = .ordinary) (g t : Bool) :
    expressValid ⟨.consumerIndividual, m, v, g, true, t⟩ = false ∧ tacitPossible ⟨.consumerIndividual, m, v, g, true, t⟩ = true ∧
    tacitPossible ⟨.insuranceInstalmentOrOffer, m, v, g, true, t⟩ = false := by
  simp [expressValid, tacitPossible, mandatoryPlace, h]

/-- What a clause can choose. [L:2000:1 art. 57] «sin que las partes puedan someterse a un determinado tribunal con exclusión de los otros»
    [L:2000:1 art. 54] «La sumisión de las partes sólo será válida y eficaz cuando se haga a tribunales con competencia objetiva para conocer del asunto de que se trate.» -/
inductive Chosen where
  | district (competentKind : Bool)
  | oneCourtAmongSeveral
  deriving DecidableEq, Repr

def choiceEffective : Chosen → Bool
  | .district competent => competent
  | .oneCourtAmongSeveral => false

/-! ## Justices of the peace -/

/-- Whether a claim goes to the justice of the peace. The article takes out the matters of art. 250.1 only; whether a matter of the ordinary procedure of art. 249.1 with
    a value of up to 150 euros belongs there it does not say plainly: `none`.
    [L:2000:1 art. 47] «los asuntos civiles de cuantía no superior a 150 euros que no estén comprendidos en ninguno de los casos a que, por razón de la materia, se refiere el
    apartado 1 del artículo 250» «los expedientes de conciliación civil de cuantía inferior a 10.000 euros» -/
def justiceOfPeaceClaim (m : Matter) (v : NatCents) : Option Bool :=
  if euros 150 < v then some false
  else match trackByMatter m with
    | some .oral => some false
    | some .ordinary => none
    | none => some true

/-- An unpaid invoice of 150 euros goes to the justice of the peace, unpaid rent of the same sum does not. -/
theorem small_claims_of_the_village :
    justiceOfPeaceClaim .other (euros 150) = some true ∧ justiceOfPeaceClaim (.lease .rentOwed) (euros 150) = some false := by decide

def justiceOfPeaceConciliation (v : NatCents) : Bool := decide (v < euros 10000)

/-! ## Objection to jurisdiction (*declinatoria*) -/

/-- Court days from the notice of the claim; the objection stops the time to answer.
    [L:2000:1 art. 64] «La declinatoria se habrá de proponer dentro de los diez primeros días del plazo para contestar a la demanda, y surtirá el efecto de suspender, hasta que
    sea resuelta, el plazo para contestar y el curso del procedimiento principal» -/
def objectionDays (answerDays : Nat) : Nat := min 10 answerDays

/-- In the oral procedure the objection can be raised to the last day of the answer, in the ordinary half the time. -/
theorem objection_windows : objectionDays 20 = 10 ∧ objectionDays 10 = 10 ∧ objectionDays 5 = 5 := by decide

/-- Whether an agreement to use arbitration, mediation or another out-of-court procedure stops the claim, if the defendant objects.
    [L:2000:1 art. 63] «a árbitros o a mediadores, excepto en los supuestos en que exista un pacto previo entre un consumidor y un empresario de someterse a un procedimiento de
    resolución alternativa de litigios de consumo y el consumidor sea el demandante»
    [L:2000:1 art. 59] «solamente podrá ser apreciada cuando el demandado o quienes puedan ser parte legítima en el juicio propusieren en tiempo y forma la declinatoria»
    (place, where the rule is not mandatory) -/
def agreementStopsClaim (objectedInTime consumerSchemeAgreedBefore consumerClaims : Bool) : Bool :=
  objectedInTime && !(consumerSchemeAgreedBefore && consumerClaims)

theorem consumer_not_held (o : Bool) : agreementStopsClaim o true true = false := by cases o <;> rfl

/-! ## Spanish courts in international cases -/

/-- Matters of exclusive jurisdiction of the Spanish courts.
    [LO:1985:6 art. 22] «Derechos reales y arrendamientos de bienes inmuebles que se hallen en España.» «sociedades o personas jurídicas que tengan su domicilio en territorio
    español, así como respecto de los acuerdos y decisiones de sus órganos» «Validez o nulidad de las inscripciones practicadas en un registro español.»
    «No obstante, en materia de contratos de arrendamiento de bienes inmuebles celebrados para un uso particular durante un plazo máximo de seis meses consecutivos» -/
inductive InternationalMatter where
  | landInSpain
  | companySeatedInSpain
  | spanishRegister
  | patentOrMarkFiledInSpain
  | contract (performedInSpain : Bool)
  | nonContractual (damageInSpain : Bool)
  | branchInSpain
  /-- `consumerLivesInSpain`, `traderInSpain`, and whether the consumer is the one who sues. -/
  | consumerContract (consumerLivesInSpain traderInSpain consumerSues : Bool)
  /-- The insured, holder or beneficiary lives in Spain; one of them sues. -/
  | insurance (insuredInSpain insuredSues : Bool)
  | movableInSpain
  | otherAbroad
  deriving DecidableEq, Repr

def exclusive : InternationalMatter → Bool
  | .landInSpain | .companySeatedInSpain | .spanishRegister | .patentOrMarkFiledInSpain => true
  | _ => false

/-- Link of the dispute with Spain although the defendant lives abroad.
    [LO:1985:6 art. 22-quinquies] «cuando la obligación objeto de la demanda se haya cumplido o deba cumplirse en España» «cuando el hecho dañoso se haya producido en territorio
    español» «estos podrán litigar en España si tienen su residencia habitual en territorio español o si lo tuviera la otra parte contratante; esta última solo podrá litigar
    en España si el consumidor tiene su residencia habitual en territorio español» «cuando el asegurado, tomador o beneficiario del seguro tuviera su domicilio en
    España» -/
def specialForum : InternationalMatter → Bool
  | .contract p => p
  | .nonContractual d => d
  | .branchInSpain | .movableInSpain => true
  | .consumerContract c t sues => c || (sues && t)
  | .insurance i _ => i
  | _ => false

/-- An agreement on the courts. -/
structure ForumAgreement where
  toSpain : Bool
  /-- In writing, orally with confirmation in writing, by the habits of the parties or known usage of international trade. -/
  formKept : Bool
  afterDispute : Bool
  bothInSpainWhenConcluded : Bool
  deriving DecidableEq, Repr

/-- Whether the choice of Spain is valid. A protected party is the consumer, the insured or the holder of the policy.
    [LO:1985:6 art. 22-bis] «sólo será válida si se fundamenta en un acuerdo de sumisión posterior a que surja la controversia, o ambos contratantes tuvieran ya su domicilio o
    residencia habitual en España en el momento de celebración del contrato o el demandante fuera el consumidor, asegurado o tomador del seguro»
    «El acuerdo de sumisión expresa deberá constar por escrito» «o verbalmente con confirmación escrita» «Se entenderá que media acuerdo escrito cuando resulte de una transmisión
    efectuada por medios electrónicos que proporcione un registro duradero.» -/
def agreementValid (m : InternationalMatter) (a : ForumAgreement) : Bool :=
  a.formKept && !exclusive m && (match m with
    | .consumerContract _ _ sues => a.afterDispute || a.bothInSpainWhenConcluded || sues
    | .insurance _ sues => a.afterDispute || a.bothInSpainWhenConcluded || sues
    | _ => true)

structure InternationalCase where
  matter : InternationalMatter
  defendantDomiciledInSpain : Bool
  agreement : Option ForumAgreement
  /-- Appears, and not only to contest jurisdiction. -/
  defendantAppears : Bool
  /-- The court chosen abroad has declined. -/
  foreignCourtDeclined : Bool
  deriving DecidableEq, Repr

/-- Whether an agreement sends the parties to a foreign court. Reading: a consumer or insured is bound only by a choice made after the dispute has arisen; for
    consumers this follows from the act that protects them, for insurance from the limits of art. 22 bis, which speaks of the choice of Spain only.
    [LO:1985:6 art. 22-ter] «No obstante, la competencia establecida conforme a lo dispuesto en el apartado 1 de este artículo podrá ser excluida mediante un acuerdo de elección de
    foro a favor de un Tribunal extranjero.» «sólo podrán conocer de la pretensión deducida en el supuesto de que los Tribunales extranjeros designados hubieren declinado su
    competencia» «No tendrá efecto la exclusión de la competencia de los Tribunales españoles en aquellas materias en que no cabe sumisión a ellos.»
    [RDLEG:2007:1 art. 90] «La previsión de pactos de sumisión expresa a Juez o Tribunal distinto del que corresponda al domicilio del consumidor y usuario, al lugar del
    cumplimiento de la obligación» -/
def excludedByForeignChoice (c : InternationalCase) : Bool :=
  match c.agreement with
  | some a => !a.toSpain && a.formKept && !c.foreignCourtDeclined && !exclusive c.matter && (match c.matter with
      | .consumerContract .. | .insurance .. => a.afterDispute
      | _ => true)
  | none => false

/-- Whether Spanish courts hear the case by the Spanish act.
    [LO:1985:6 art. 22-ter] «éstos resultarán competentes cuando el demandado tenga su domicilio en España o cuando así venga determinado por cualquiera de los foros establecidos en los
    artículos 22 quáter y 22 quinquies»
    [LO:1985:6 art. 22-bis] «serán competentes los Tribunales españoles cuando comparezca ante ellos el demandado. Esta regla no será de aplicación si la comparecencia tiene por objeto
    impugnar la competencia.»
    [LO:1985:6 art. 22-octies] «No serán competentes los Tribunales españoles en aquellos casos en que los fueros de competencia previstos en las leyes españolas no contemplen dicha
    competencia.» -/
def spanishCourts (c : InternationalCase) : Bool :=
  exclusive c.matter || c.defendantAppears ||
    (match c.agreement with
      | some a => a.toSpain && agreementValid c.matter a
      | none => false) ||
    (!excludedByForeignChoice c && (c.defendantDomiciledInSpain || specialForum c.matter))

/-- Disputes on Spanish land stay in Spain whatever the parties wrote. -/
theorem land_stays (c : InternationalCase) (h : c.matter = .landInSpain) : spanishCourts c = true := by
  simp [spanishCourts, h, exclusive]

/-- A foreign court named in the contract takes a trader's case away from the court of the debtor's home, not the case of a consumer who lives in Spain. -/
theorem foreign_choice_and_consumer (sues : Bool) :
    spanishCourts ⟨.contract false, true, some ⟨false, true, false, false⟩, false, false⟩ = false ∧
    spanishCourts ⟨.consumerContract true false sues, false, some ⟨false, true, false, false⟩, false, false⟩ = true := by
  cases sues <;> decide

/-- Who appears and argues the merits brings the case to Spain, whatever was agreed. -/
theorem appearance_founds_jurisdiction (c : InternationalCase) (h : c.defendantAppears = true) : spanishCourts c = true := by
  simp [spanishCourts, h]

/-- Interim measures. [LO:1985:6 art. 22-sexies] «medidas provisionales o de aseguramiento respecto de personas o bienes que se hallen en territorio español y deban cumplirse en España»
    «Serán también competentes para adoptar estas medidas si lo son para conocer del asunto principal.» -/
def interimMeasuresInSpain (personOrGoodsInSpain toBeCarriedOutInSpain mainCaseInSpain : Bool) : Bool :=
  (personOrGoodsInSpain && toBeCarriedOutInSpain) || mainCaseInSpain

/-- A debtor found in Spain does not found jurisdiction for a measure that works abroad only. -/
theorem measure_must_work_in_spain : interimMeasuresInSpain true false false = false := rfl

end SpanishLaw.Public.Jurisdiction
