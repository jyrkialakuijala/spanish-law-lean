import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Defects of buildings

Ley 38/1999: which works fall under it, the reception of the work, who answers for damage to the building and for how long, the time for the claim, compulsory insurance.

COVERS L:1999:38 2, 6, 17-20, da-2, dt-1
LEFT OUT L:1999:38 2: list of uses, installations and equipment of the building
LEFT OUT L:1999:38 6: contents of the act of reception
LEFT OUT L:1999:38 17: managers of cooperatives, several designers of one project, truth of the final certificate
LEFT OUT L:1999:38 19: who takes the insurance out, premium in parts, damage that the policy need not cover
LEFT OUT L:1999:38 20: register of companies
-/

namespace SpanishLaw.Civil.Buildings

open SpanishLaw.Core

/-! ## Scope -/

inductive Work where
  /-- A new building; `minor`: small and technically simple, neither residential nor public, on one floor. -/
  | newBuilding (minor : Bool)
  /-- Work on an existing building; `alters`: it changes the architecture, that is, a total intervention or one that changes essentially the outer composition, the volume, the whole of the
      structure, or the characteristic use. -/
  | onExisting (alters : Bool)
  /-- Work on a listed building or one with environmental, historical or artistic protection; `alters` as before, `totalOrProtectedPart`: a total intervention, or a partial one that
      touches the protected elements. -/
  | onProtected (alters totalOrProtectedPart : Bool)
  deriving DecidableEq, Repr

/-- Whether the building act governs. [L:1999:38 art. 2] «a) Obras de edificación de nueva construcción, excepto aquellas construcciones de escasa entidad constructiva y sencillez técnica que no tengan, de forma
    eventual o permanente, carácter residencial ni público y se desarrollen en una sola planta. b) Todas las intervenciones sobre los edificios existentes, siempre y cuando alteren su
    configuración arquitectónica» «c) Obras que tengan el carácter de intervención total en edificaciones catalogadas o que dispongan de algún tipo de protección de carácter ambiental o
    histórico-artístico, regulada a través de norma legal o documento urbanístico y aquellas otras de carácter parcial que afecten a los elementos o partes objeto de protección.»
    [L:1999:38 art. dt-1] «Lo dispuesto en esta Ley, salvo en materia de expropiación forzosa en que se estará a lo establecido en la disposición transitoria segunda, será de aplicación a las obras de nueva construcción y a obras en los edificios existentes, para cuyos proyectos se solicite la correspondiente licencia de edificación, a partir de su
    entrada en vigor.» It came into force on 6 May 2000. What holds for works outside it:
    `Works.ruinRuleGoverns`. -/
def actApplies (w : Work) (licenceAsked : Date) : Bool :=
  decide ((⟨2000, 5, 6⟩ : Date) ≤ licenceAsked) &&
    match w with
    | .newBuilding minor => !minor
    | .onExisting alters => alters
    | .onProtected alters touches => alters || touches

/-- New bathroom tiles are no matter of this act, a new floor on the roof is. -/
theorem small_reform_is_outside :
    actApplies (.onExisting false) ⟨2024, 3, 1⟩ = false ∧ actApplies (.onExisting true) ⟨2024, 3, 1⟩ = true ∧
    actApplies (.newBuilding false) ⟨2000, 5, 5⟩ = false := by decide

/-! ## Reception -/

/-- What the developer (*promotor*) did with the finished work. -/
inductive Answer where
  | acceptedWithoutReserves (on : Date)
  /-- Accepted with reserves; day on which they were put right, if they were. -/
  | acceptedWithReserves (on : Date) (curedOn : Option Date)
  /-- Refused in writing, with reasons. -/
  | refused (on : Date)
  | silent
  deriving DecidableEq, Repr

/-- Last day for the developer to receive the work or to refuse it. [L:1999:38 art. 6] «Salvo pacto expreso en contrario, la recepción de la obra tendrá lugar dentro de los treinta días siguientes a la fecha de su
    terminación, acreditada en el certificado final de obra, plazo que se contará a partir de la notificación efectuada por escrito al promotor. La recepción se entenderá tácitamente producida
    si transcurridos treinta días desde la fecha indicada el promotor no hubiera puesto de manifiesto reservas o rechazo motivado por escrito.» "The date indicated" is read as that of the
    written notice, from which the sentence before counts. Another term can be agreed expressly; it is not modelled, nor whether it moves the tacit reception too. -/
def receptionDeadline (notified : Date) : Date := civilExpiry notified (.days 30)

/-- Day from which the terms of the act run; `none` if they do not run yet. [L:1999:38 art. 6] «El cómputo de los plazos de responsabilidad y garantía establecidos en esta Ley se iniciará a partir de la fecha en que se
    suscriba el acta de recepción, o cuando se entienda ésta tácitamente producida según lo previsto en el apartado anterior.»
    [L:1999:38 art. 17] «contados desde la fecha de recepción de la obra, sin reservas o desde la subsanación de éstas»
    Reading adopted: when the thirty days have passed without reserves or refusal in writing the work is received, and an act signed later does not move the start. -/
def termsStart (notified : Date) : Answer → Option Date
  | .acceptedWithoutReserves d => some (if d ≤ receptionDeadline notified then d else receptionDeadline notified)
  | .acceptedWithReserves d cured => if d ≤ receptionDeadline notified then cured else some (receptionDeadline notified)
  | .refused d => if d ≤ receptionDeadline notified then none else some (receptionDeadline notified)
  | .silent => some (receptionDeadline notified)

/-- FINDING: on reserves the two articles do not say the same: by art. 6.5 the terms start with the signing of the act of reception, with or without reserves; by art. 17.1 only when the reserves
    are put right. Art. 17 is the rule on liability and is followed; so long as a reserve is not cured, no term of liability runs. -/
theorem uncured_reserves_stop_the_clock (n d : Date) (h : d ≤ receptionDeadline n) : termsStart n (.acceptedWithReserves d none) = none := by
  simp [termsStart, h]

/-- Signing late gains the developer nothing: the terms started on the thirtieth day. -/
theorem late_acceptance :
    termsStart ⟨2026, 3, 2⟩ (.acceptedWithoutReserves ⟨2026, 6, 2⟩) = some ⟨2026, 4, 1⟩ ∧
    termsStart ⟨2026, 3, 2⟩ (.acceptedWithReserves ⟨2026, 6, 2⟩ none) = some ⟨2026, 4, 1⟩ := by decide

/-- A refusal that comes after the thirty days comes too late. -/
theorem late_refusal : termsStart ⟨2026, 3, 2⟩ (.refused ⟨2026, 4, 2⟩) = some ⟨2026, 4, 1⟩ ∧ termsStart ⟨2026, 3, 2⟩ (.refused ⟨2026, 4, 1⟩) = none := by decide

/-! ## Liability -/

inductive Damage where
  /-- Foundations, supports, beams, floors, bearing walls or other structure, compromising directly strength and stability. -/
  | structural
  /-- Building elements or installations, so that the building fails in habitability (hygiene, noise, energy, use). -/
  | habitability
  /-- Finishes, by defects of execution. -/
  | finish
  deriving DecidableEq, Repr

/-- Years from the reception within which the damage must appear. [L:1999:38 art. 17] «a) Durante diez años, de los daños materiales causados en el edificio por vicios o defectos que afecten a la cimentación, los
    soportes, las vigas, los forjados, los muros de carga u otros elementos estructurales, y que comprometan directamente la resistencia mecánica y la estabilidad del edificio. b) Durante
    tres años, de los daños materiales causados en el edificio por vicios o defectos de los elementos constructivos o de las instalaciones que ocasionen el incumplimiento de los
    requisitos de habitabilidad del apartado 1, letra c), del artículo 3. El constructor también responderá de los daños materiales por vicios o defectos de ejecución que afecten a elementos de
    terminación o acabado de las obras dentro del plazo de un año.» -/
def Damage.years : Damage → Nat
  | .structural => 10
  | .habitability => 3
  | .finish => 1

def coverEnds (start : Date) (d : Damage) : Date := civilExpiry start (.years d.years)

/-- Last day of the claim for damage that appeared on `appeared`: `none` if it appeared outside the time of liability.
    [L:1999:38 art. 18] «Las acciones para exigir la responsabilidad prevista en el artículo anterior por daños materiales dimanantes de los vicios o defectos, prescribirán en el plazo de dos años a contar desde que se
    produzcan dichos daños, sin perjuicio de las acciones que puedan subsistir para exigir responsabilidades por incumplimiento contractual.»
    It is prescription: a demand or an acknowledgement can interrupt it, which is not counted here. -/
def claimEnds (start appeared : Date) (d : Damage) : Option Date :=
  if start ≤ appeared ∧ appeared ≤ coverEnds start d then some (civilExpiry appeared (.years 2)) else none

/-- "Ten years of guarantee" are two terms in one: structural damage seen in the first year must be claimed by the third; that seen on the last day of the tenth year can be claimed until
    the twelfth. -/
theorem ten_years_are_two_terms :
    claimEnds ⟨2015, 6, 1⟩ ⟨2016, 2, 1⟩ .structural = some ⟨2018, 2, 1⟩ ∧ claimEnds ⟨2015, 6, 1⟩ ⟨2025, 6, 1⟩ .structural = some ⟨2027, 6, 1⟩ ∧
    claimEnds ⟨2015, 6, 1⟩ ⟨2025, 6, 2⟩ .structural = none := by decide

/-- The graver the damage, the longer the time. -/
theorem graver_is_longer (s : Date) (r : Real s) : coverEnds s .finish ≤ coverEnds s .habitability ∧ coverEnds s .habitability ≤ coverEnds s .structural :=
  ⟨addMonths_mono s r (by decide : 12 * 1 ≤ 12 * 3), addMonths_mono s r (by decide : 12 * 3 ≤ 12 * 10)⟩

inductive Agent where
  | developer | designer | builder | worksDirector | executionDirector
  /-- Quality control bodies and laboratories. -/
  | control
  | productSupplier
  deriving DecidableEq, Repr

/-- What was proved on the cause. -/
structure Case where
  damage : Damage
  /-- Cause proved to lie with these agents; an agent is also taken for those for whom he answers. -/
  causedBy : Agent → Bool
  /-- The cause cannot be laid at one door, or several concur and their shares cannot be told. -/
  sharesUnknown : Bool
  /-- These agents took part in the work, and could be the cause. -/
  tookPart : Agent → Bool
  /-- Proved chance event, force majeure, act of a third person or of the injured person. -/
  outsideCause : Bool
  /-- The claim is by an owner who acquired from the developer or later. -/
  byAcquirer : Bool

/-- Whether an agent answers for the whole or his part. [L:1999:38 art. 17] «La responsabilidad civil será exigible en forma personal e individualizada» «No obstante, cuando no pudiera individualizarse la causa de los
    daños materiales o quedase debidamente probada la concurrencia de culpas sin que pudiera precisarse el grado de intervención de cada agente en el daño producido, la responsabilidad se exigirá
    solidariamente. En todo caso, el promotor responderá solidariamente con los demás agentes intervinientes ante los posibles adquirentes de los daños materiales en el edificio ocasionados por vicios
    o defectos de construcción.» «Las responsabilidades por daños no serán exigibles a los agentes que intervengan en el proceso de la edificación, si se prueba que aquéllos fueron ocasionados por caso
    fortuito, fuerza mayor, acto de tercero o por el propio perjudicado por el daño.»
    Finishes are a matter of the builder alone; the developer answers beside him "in all cases" to acquirers. -/
def answers (c : Case) (a : Agent) : Bool :=
  !c.outsideCause &&
    ((a == .developer && c.byAcquirer) ||
     (c.damage == .finish && a == .builder) ||
     (c.damage != .finish && (c.causedBy a || (c.sharesUnknown && c.tookPart a))))

/-- The buyer of a flat need not find out who was at fault: the developer always answers, unless the cause came from outside. -/
theorem developer_always_answers_to_buyers (c : Case) (h : c.byAcquirer = true) (ho : c.outsideCause = false) : answers c .developer = true := by
  simp [answers, h, ho]

/-- An architect whose fault is excluded and proved to be another's is free. -/
theorem no_fault_no_liability (c : Case) (h1 : c.causedBy .worksDirector = false) (h2 : c.sharesUnknown = false) : answers c .worksDirector = false := by
  cases hd : c.damage <;> simp [answers, h1, h2, hd]

/-- The builder answers in person for subcontractors, for his site manager and for bad products.
    [L:1999:38 art. 17] «Cuando el constructor subcontrate con otras personas físicas o jurídicas la ejecución de determinadas partes o instalaciones de la obra, será directamente responsable de los daños materiales por
    vicios o defectos de su ejecución, sin perjuicio de la repetición a que hubiere lugar. Asimismo, el constructor responderá directamente de los daños materiales causados en el edificio por las
    deficiencias de los productos de construcción adquiridos o aceptados por él, sin perjuicio de la repetición a que hubiere lugar.»
    The director who accepted a project of another answers for its faults: [L:1999:38 art. 17] «Quien acepte la dirección de una obra cuyo proyecto no haya elaborado él mismo, asumirá las responsabilidades derivadas de las
    omisiones, deficiencias o imperfecciones del proyecto, sin perjuicio de la repetición que pudiere corresponderle frente al proyectista.» -/
inductive Origin where
  | subcontractor | siteManager | product | anothersProject
  deriving DecidableEq, Repr

def answersForOthers : Origin → Agent
  | .subcontractor => .builder
  | .siteManager => .builder
  | .product => .builder
  | .anothersProject => .worksDirector

/-- Last day to turn against the other agents after paying. [L:1999:38 art. 18] «prescribirá en el plazo de dos años desde la firmeza de la resolución judicial que condene al responsable a indemnizar los daños, o a partir de la
    fecha en la que se hubiera procedido a la indemnización de forma extrajudicial» -/
def recourseEnds (finalJudgmentOrPayment : Date) : Date := civilExpiry finalJudgmentOrPayment (.years 2)

/-- What this act covers: damage to the building. Contract claims and those of the buyer against the seller stay beside it. [L:1999:38 art. 17] «Las responsabilidades a que se refiere este artículo se entienden sin perjuicio de las que
    alcanzan al vendedor de los edificios o partes edificadas frente al comprador conforme al contrato de compraventa suscrito entre ellos, a los artículos 1.484 y siguientes del Código Civil y
    demás legislación aplicable a la compraventa.» -/
inductive Loss where
  | toTheBuilding | personalInjury | neighbouringProperty | movablesInside | delayInDelivery
  deriving DecidableEq, Repr

def Loss.underThisAct : Loss → Bool
  | .toTheBuilding => true
  | _ => false

/-! ## Insurance -/

/-- Least insured share of the final cost, fees included, in basis points. [L:1999:38 art. 19] «a) El 5 por 100 del coste final de la ejecución material de la obra, incluidos los honorarios profesionales, para las garantías del
    apartado 1.a) de este artículo. b) El 30 por 100 del coste final de la ejecución material de la obra, incluidos los honorarios profesionales, para las garantías del apartado 1.b) de este
    artículo. c) El 100 por 100 del coste final de la ejecución material de la obra, incluidos los honorarios profesionales, para las garantías del apartado 1.c) de este artículo.» -/
def Damage.insuredBps : Damage → Nat
  | .structural => 10000
  | .habitability => 3000
  | .finish => 500

/-- Greatest excess on the capital of each registered unit; none for finishes. [L:1999:38 art. 19] «Para las garantías a que se refiere el apartado 1.a) de este artículo no serán admisibles cláusulas por las cuales se introduzcan
    franquicias o limitación alguna en la responsabilidad del asegurador frente al asegurado. En el caso de que en el contrato de seguro a que se refieren los apartado 1.b) y 1.c) de este artículo se
    establezca una franquicia, ésta no podrá exceder del 1 por 100 del capital asegurado de cada unidad registral.» -/
def Damage.maxExcessBps : Damage → Nat
  | .finish => 0
  | _ => 100

/-- Whether a policy meets the minimum. -/
def policyOk (d : Damage) (finalCostWithFees insured unitCapital excess : NatCents) : Bool :=
  decide (finalCostWithFees * d.insuredBps ≤ insured * 10000) && decide (excess * 10000 ≤ unitCapital * d.maxExcessBps)

theorem insurance_example :
    policyOk .habitability (euros 1000000) (euros 300000) (euros 30000) (euros 300) = true ∧
    policyOk .habitability (euros 1000000) (euros 299999) (euros 30000) (euros 300) = false ∧
    policyOk .finish (euros 1000000) (euros 50000) (euros 5000) (euros 1) = false := by decide

/-- A building and who made it. -/
structure Project where
  /-- Its main destination is housing. -/
  housing : Bool
  /-- One person builds one single-family home for his own use (*autopromotor*). -/
  selfBuilderOwnHome : Bool
  /-- Rehabilitation of a building whose licence for the first construction was asked before 6 May 2000. -/
  rehabilitationOfOld : Bool
  deriving DecidableEq, Repr

/-- Whether the guarantee is compulsory. Only the ten-year one is, by the act itself; the others wait for a decree.
    [L:1999:38 art. da-2] «La garantía contra daños materiales a que se refiere el apartado 1.c) del artículo 19 de esta Ley será exigible, a partir de su entrada en vigor, para edificios cuyo destino principal sea el de vivienda. No
    obstante, esta garantía no será exigible en el supuesto del autopromotor individual de una única vivienda unifamiliar para uso propio.» «Tampoco será exigible la citada garantía en los supuestos de
    rehabilitación de edificios destinados principalmente a viviendas para cuyos proyectos de nueva construcción se solicitaron las correspondientes licencias de edificación con anterioridad a la entrada
    en vigor de la presente Ley. Dos. Mediante Real Decreto podrá establecerse la obligatoriedad de suscribir las garantías previstas en los apartados 1.a) y 1.b) del citado artículo 19» -/
def Project.guaranteeCompulsory (p : Project) : Damage → Bool
  | .structural => p.housing && !p.selfBuilderOwnHome && !p.rehabilitationOfOld
  | _ => false

/-- FINDING: the act makes agents answer for one, three and ten years and describes a guarantee for each, but only the ten-year guarantee for homes is compulsory: for the damp wall of the second year
    the buyer has a debtor and need not have an insurer. Whether the Government has used its power to go further by decree is not in this act. -/
theorem only_decennial_is_compulsory (p : Project) : p.guaranteeCompulsory .habitability = false ∧ p.guaranteeCompulsory .finish = false := ⟨rfl, rfl⟩

/-- Whether a self-builder who sells or gives his home between the living must take the guarantee for the time left. [L:1999:38 art. da-2] «Sin embargo, en el caso de producirse la transmisión "inter vivos" dentro del plazo previsto en
    el párrafo a) del artículo 17.1, el autopromotor, salvo pacto en contrario, quedará obligado a la contratación de la garantía a que se refiere el apartado anterior por el tiempo que reste para
    completar los diez años. A estos efectos, no se autorizarán ni inscribirán en el Registro de la Propiedad escrituras públicas de transmisión "inter vivos" sin que se acredite y testimonie la
    constitución de la referida garantía, salvo que el autopromotor, que deberá acreditar haber utilizado la vivienda, fuese expresamente exonerado por el adquirente de la constitución de la misma.»
    Reading adopted: "unless agreed otherwise" is worked out by the last sentence, which is stricter and closes notary and register: a release by the buyer, and proof that the
    seller used the home. -/
def selfBuilderMustInsure (start transfer : Date) (usedTheHome expresslyExonerated : Bool) : Bool :=
  decide (transfer ≤ coverEnds start .structural) && !(usedTheHome && expresslyExonerated)

/-- The buyer's waiver does not serve a seller who never lived there. -/
theorem waiver_needs_use (s t : Date) (h : t ≤ coverEnds s .structural) : selfBuilderMustInsure s t false true = true := by
  simp [selfBuilderMustInsure, h]

/-- For a building under the act (`actApplies`): without the compulsory guarantee the deed of new building is neither authorized nor registered, and who should have insured pays himself.
    [L:1999:38 art. 20] «No se autorizarán ni se inscribirán en el Registro de la Propiedad escrituras públicas de declaración de obra nueva de edificaciones a las que sea de aplicación esta Ley, sin que se acredite y testimonie la
    constitución de las garantías a que se refiere el artículo 19.»
    [L:1999:38 art. 19] «El incumplimiento de las anteriores normas sobre garantías de suscripción obligatoria implicará, en todo caso, la obligación de responder personalmente al obligado a suscribir las garantías.» -/
def newBuildingRegistrable (p : Project) (decennialShown : Bool) : Bool := !p.guaranteeCompulsory .structural || decennialShown

/-- The developer may keep 5 % of the cost for the first year instead of an insurance of finishes. [L:1999:38 art. 19] «que podrá ser sustituido por la retención por el promotor de un 5 por 100 del importe de la ejecución material de la obra» -/
def finishRetention (cost : NatCents) : NatCents := applyBpsFloor cost 500

end SpanishLaw.Civil.Buildings
