import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Collective agreements

Who may negotiate, what binds whom, how long an agreement lives, which of two prevails, and how a firm may set one aside (*inaplicación*). Workers' Statute arts. 82-92.

COVERS RDLEG:2015:2 82-92
LEFT OUT RDLEG:2015:2 3: customs, and the order of sources in general
LEFT OUT RDLEG:2015:2 82: who speaks for workers without representatives (art. 41.4)
LEFT OUT RDLEG:2015:2 83, 85: agreements between the national organizations, duties to negotiate plans; for equality plans see `EqualityPlans`
LEFT OUT RDLEG:2015:2 51: collective dismissal itself; only its test of a fall is compared here
LEFT OUT RDLEG:2015:2 84, 86: agreements on parts, and pacts of the national organizations
LEFT OUT RDLEG:2015:2 87, 88: fields without associations or representatives; groups of firms, where the unions of a field negotiate; agreements for one profession, negotiated by the union sections it chose by secret vote
LEFT OUT RDLEG:2015:2 89, 90, 91: suspension for violence, control by the authority, contests of awards
-/

namespace SpanishLaw.Labour.CollectiveAgreements

open SpanishLaw.Core

/-! ## Force -/

/-- [RDLEG:2015:2 art. 82] «obligan a todos los empresarios y trabajadores incluidos dentro de su ámbito de aplicación y durante todo el tiempo de su vigencia» No membership is asked. -/
def binds (withinScope inForce : Bool) (_employerIsMember _workerIsMember : Bool) : Bool := withinScope && inForce

theorem membership_does_not_matter (s f a b c d : Bool) : binds s f a b = binds s f c d := rfl

/-- Contract against agreement: the contract can only be better, and the worker cannot waive what the agreement calls inalienable.
    [RDLEG:2015:2 art. 3] «sin que en ningún caso puedan establecerse en perjuicio del trabajador condiciones menos favorables o contrarias a las disposiciones legales y convenios colectivos»
    «Tampoco podrán disponer válidamente de los derechos reconocidos como indisponibles por convenio colectivo.» «se resolverán mediante la aplicación de lo más favorable para el trabajador
    apreciado en su conjunto, y en cómputo anual, respecto de los conceptos cuantificables» -/
def yearlyWageDue (statutory agreement contract : NatCents) : NatCents := max statutory (max agreement contract)

theorem contract_never_lowers (s a c : NatCents) : a ≤ yearlyWageDue s a c ∧ s ≤ yearlyWageDue s a c := by
  dsimp only [yearlyWageDue, NatCents] at *; omega

/-- Form and publication.
    [RDLEG:2015:2 art. 90] «han de formalizarse por escrito, bajo sanción de nulidad» «dentro del plazo de quince días a partir del momento en que las partes negociadoras lo firmen» «En el plazo
    máximo de veinte días desde la presentación del convenio en el registro se dispondrá por la autoridad laboral su publicación» «El convenio entrará en vigor en la fecha en que acuerden las
    partes.» -/
structure Signed where
  written : Bool
  signedOn : Date
  presentedOn : Date
  effectiveFrom : Date

def Signed.valid (s : Signed) : Bool := s.written
/-- `none` between the fifteenth calendar day and the fifteenth working day: the article does not say which days it means. -/
def Signed.presentedInTime (p : Place) (s : Signed) : Option Bool :=
  if s.presentedOn ≤ s.signedOn.addDays 15 then some true else if s.presentedOn ≤ adminDaysExpiry p s.signedOn 15 then none else some false

/-- Late registration is no nullity: only the missing writing is. -/
theorem lateness_is_no_nullity (s : Signed) (h : s.written = true) : s.valid = true := h

/-- What every agreement must say.
    [RDLEG:2015:2 art. 85] «los convenios colectivos habrán de expresar como contenido mínimo lo siguiente:» «Determinación de las partes que los conciertan.» «Ámbito personal, funcional, territorial y temporal.» «Procedimientos para solventar de manera efectiva las discrepancias que puedan surgir para la no aplicación de las condiciones de trabajo a que se refiere el
    artículo 82.3» «Forma y condiciones de denuncia del convenio, así como plazo mínimo para dicha denuncia antes de finalizar su vigencia.» «Designación de una comisión paritaria» The article does not say that an agreement without one of them is void. -/
inductive MinimumContent where
  | parties | scope | procedureForSettingAside | denunciationAndItsNotice | jointCommission
  deriving DecidableEq, Repr
def missingContent (has : MinimumContent → Bool) : List MinimumContent :=
  [.parties, .scope, .procedureForSettingAside, .denunciationAndItsNotice, .jointCommission].filter fun c => !has c

/-! ## Who negotiates -/

/-- Workers' side of an agreement for one firm or less.
    [RDLEG:2015:2 art. 87] «el comité de empresa, los delegados de personal, en su caso, o las secciones sindicales si las hubiere que, en su conjunto, sumen la mayoría de los miembros del comité»
    «corresponderá a las secciones sindicales cuando estas así lo acuerden, siempre que sumen la mayoría» -/
inductive FirmBargainer where
  | elected | unionSections
  deriving DecidableEq, Repr
def firmBargainer (committeeMembers membersOfSections : Nat) (sectionsAgree : Bool) : FirmBargainer :=
  if sectionsAgree ∧ committeeMembers < 2 * membersOfSections then .unionSections else .elected

/-- A union in an agreement for a whole field.
    [RDLEG:2015:2 art. 87] «Los sindicatos que tengan la consideración de más representativos a nivel estatal» «más representativos a nivel de comunidad autónoma respecto de los convenios que no
    trasciendan de dicho ámbito territorial» «Los sindicatos que cuenten con un mínimo del diez por ciento de los miembros de los comités de empresa o delegados de personal en el ámbito geográfico y
    funcional al que se refiera el convenio.» «Asimismo estarán legitimados en los convenios de ámbito estatal los sindicatos de comunidad autónoma que tengan la consideración de más representativos» -/
def unionMayNegotiate (mostRepresentative : Bool) (representatives allInField : Nat) : Bool := mostRepresentative || (decide (0 < allInField) && decide (allInField ≤ 10 * representatives))

/-- An employers' association.
    [RDLEG:2015:2 art. 87] «cuenten con el diez por ciento de los empresarios, en el sentido del artículo 1.2, y siempre que estas den ocupación a igual porcentaje de los trabajadores afectados, así
    como aquellas asociaciones empresariales que en dicho ámbito den ocupación al quince por ciento de los trabajadores afectados» -/
def associationMayNegotiate (employersBps workersBps : BasisPoints) : Bool := (decide (1000 ≤ employersBps) && decide (1000 ≤ workersBps)) || decide (1500 ≤ workersBps)

/-- Many small firms do not suffice without workers; a few big ones do. -/
theorem workers_count_more : associationMayNegotiate 9000 900 = false ∧ associationMayNegotiate 10 1500 = true := by decide

/-- Whether the table is validly constituted.
    [RDLEG:2015:2 art. 88] «representen como mínimo, respectivamente, a la mayoría absoluta de los miembros de los comités de empresa y delegados de personal, en su caso, y a empresarios que ocupen a la
    mayoría de los trabajadores afectados por el convenio» «En los convenios sectoriales el número de miembros en representación de cada parte no excederá de quince. En el resto de los convenios no se
    superará el número de trece.» -/
def tableValid (representativesBps workersOfEmployersBps : BasisPoints) (seatsEachSide : Nat) (wholeField : Bool) : Bool :=
  decide (5000 < representativesBps) && decide (5000 < workersOfEmployersBps) && decide (seatsEachSide ≤ if wholeField then 15 else 13)

/-- [RDLEG:2015:2 art. 89] «Los acuerdos de la comisión requerirán, en cualquier caso, el voto favorable de la mayoría de cada una de las dos representaciones.» -/
def adopted (workersYesBps employersYesBps : BasisPoints) : Bool := decide (5000 < workersYesBps) && decide (5000 < employersYesBps)

theorem neither_side_outvoted (w e : BasisPoints) (h : adopted w e = true) : 5000 < w ∧ 5000 < e := by simpa [adopted] using h

/-- Refusing to negotiate.
    [RDLEG:2015:2 art. 89] «solo podrá negarse a la iniciación de las negociaciones por causa legal o convencionalmente establecida, o cuando no se trate de revisar un convenio ya vencido, sin
    perjuicio de lo establecido en los artículos 83 y 84; en cualquier caso se deberá contestar por escrito y motivadamente» «En el plazo máximo de un mes a partir de la recepción de la
    comunicación, se procederá a constituir la comisión negociadora» -/
def mayRefuse (groundInLawOrAgreement revisesExpiredAgreement answeredWithReasons : Bool) : Bool := (groundInLawOrAgreement || !revisesExpiredAgreement) && answeredWithReasons

/-! ## Duration -/

/-- State of an agreement on a day after its agreed term. -/
structure Life where
  denounced : Bool
  /-- the parties agreed a yearly renewal clause of their own, or what happens at the end -/
  ownClause : Option Bool          -- `some b`: by their own clause it is (`true`) or is not in force
  replaced : Bool

/-- [RDLEG:2015:2 art. 86] «Salvo pacto en contrario, los convenios colectivos se prorrogarán de año en año si no mediara denuncia expresa de las partes.» «La vigencia de un convenio colectivo, una vez
    denunciado y concluida la duración pactada, se producirá en los términos que se hubiesen establecido en el propio convenio. Durante las negociaciones para la renovación de un convenio colectivo, en
    defecto de pacto, se mantendrá su vigencia» «en defecto de pacto, cuando hubiere transcurrido el proceso de negociación sin alcanzarse un acuerdo, se mantendrá la vigencia del convenio
    colectivo.» «El convenio que sucede a uno anterior deroga en su integridad a este último, salvo los aspectos que expresamente se mantengan.» -/
def Life.inForce (l : Life) : Bool :=
  if l.replaced then false else match l.ownClause with
    | some b => b
    | none => true

/-- Without a clause of its own no agreement ends before the next one, denounced or not. -/
theorem old_agreement_lives_on (d : Bool) : (Life.mk d none false).inForce = true := rfl

/-- The next agreement may be worse, and rights of the old one do not survive by themselves.
    [RDLEG:2015:2 art. 82] «El convenio colectivo que sucede a uno anterior puede disponer sobre los derechos reconocidos en aquel. En dicho supuesto se aplicará, íntegramente, lo regulado en el nuevo
    convenio.» -/
def rightAfterReplacement (oldRight : NatCents) (newRight : NatCents) (expresslyKept : Bool) : NatCents := if expresslyKept then oldRight else newRight

/-- A year after denunciation the parties must go to mediation.
    [RDLEG:2015:2 art. 86] «Transcurrido un año desde la denuncia del convenio colectivo sin que se haya acordado un nuevo convenio, las partes deberán someterse a los procedimientos de mediación» «siempre
    que exista pacto expreso, previo o coetáneo, las partes se someterán a los procedimientos de arbitraje» -/
def mediationDue (denouncedOn today : Date) (newAgreement : Bool) : Bool := !newAgreement && decide (denouncedOn.addYears 1 < today)

/-! ## Two agreements at once -/

inductive Subject where
  | overtimeAndShiftPay | timetableShiftsHolidayPlan | adaptingJobClasses | adaptingContractTypes | workAndFamily | giftOfHigherAgreement
  | basePay | yearlyHours | trialPeriod | contractTypes | jobClasses | discipline | minimumSafety | geographicMobility
  deriving DecidableEq, Repr

/-- Where the firm's agreement goes first.
    [RDLEG:2015:2 art. 84] «a) El abono o la compensación de las horas extraordinarias y la retribución específica del trabajo a turnos. b) El horario y la distribución del tiempo de trabajo, el régimen
    de trabajo a turnos y la planificación anual de las vacaciones. c) La adaptación al ámbito de la empresa del sistema de clasificación profesional de las personas trabajadoras. d) La adaptación de los
    aspectos de las modalidades de contratación que se atribuyen por esta ley a los convenios de empresa. e) Las medidas para favorecer la corresponsabilidad y la conciliación entre la vida laboral,
    familiar y personal. f) Aquellas otras que dispongan los acuerdos y convenios colectivos a que se refiere el artículo 83.2.» -/
def Subject.firmFirst : Subject → Bool
  | .overtimeAndShiftPay | .timetableShiftsHolidayPlan | .adaptingJobClasses | .adaptingContractTypes | .workAndFamily | .giftOfHigherAgreement => true
  | _ => false

/-- What a regional or provincial agreement can never take from the national one.
    [RDLEG:2015:2 art. 84] «se considerarán materias no negociables el periodo de prueba, las modalidades de contratación, la clasificación profesional, la jornada máxima anual de trabajo, el régimen
    disciplinario, las normas mínimas en materia de prevención de riesgos laborales y la movilidad geográfica» -/
def Subject.reservedToState : Subject → Bool
  | .trialPeriod | .contractTypes | .jobClasses | .yearlyHours | .discipline | .minimumSafety | .geographicMobility => true
  | _ => false

theorem lists_disjoint (s : Subject) : ¬(s.firmFirst = true ∧ s.reservedToState = true) := by cases s <;> decide

/-- Whether a later agreement prevails over an earlier one still in force. `none`: a pact between organizations under art. 83.2 decides. An agreement for a group of firms or for several linked firms named in it counts as one of the firm. A regional agreement goes before those of a field and of the State, not before that of a firm.
    [RDLEG:2015:2 art. 84] «Un convenio colectivo, durante su vigencia, no podrá ser afectado por lo dispuesto en convenios de ámbito distinto salvo pacto en contrario, negociado conforme a lo dispuesto en
    el artículo 83.2, y salvo lo previsto en el apartado siguiente.» «podrán negociar convenios colectivos y acuerdos interprofesionales de comunidad autónoma que tendrán prioridad aplicativa sobre
    cualquier otro convenio sectorial o acuerdo de ámbito estatal, siempre que dichos convenios y acuerdos obtengan el respaldo de las mayorías exigidas para constituir la comisión negociadora» «su
    regulación resulte más favorable para las personas trabajadoras que la fijada en los convenios o acuerdos estatales» «Podrán tener la misma prioridad aplicativa prevista en el apartado anterior los
    convenios colectivos provinciales cuando así se prevea en acuerdos interprofesionales de ámbito autonómico» «no podrán disponer de la prioridad aplicativa prevista en este apartado» -/
inductive Later where
  | firm
  | region (majorities moreFavourable : Bool)
  | province (allowedByRegionalPact moreFavourable : Bool)
  /-- any other, such as a national agreement of the field -/
  | otherField
  deriving DecidableEq, Repr

def laterPrevails (l : Later) (s : Subject) (pactOfOrganizations : Bool) (earlierIsOfTheFirm : Bool) : Option Bool :=
  match l with
  | .otherField => if pactOfOrganizations then none else some false
  | .firm => if s.firmFirst then some true else if pactOfOrganizations then none else some false
  | .region m f => if m && f && !s.reservedToState && !earlierIsOfTheFirm then some true else if pactOfOrganizations then none else some false
  | .province p f => if p && f && !s.reservedToState && !earlierIsOfTheFirm then some true else if pactOfOrganizations then none else some false

/-- A firm's agreement cannot lower the basic wage of the agreement of its field while that is in force. -/
theorem firm_cannot_undercut_pay : laterPrevails .firm .basePay false false = some false ∧ laterPrevails .firm .yearlyHours false false = some false := by decide

/-- A firm's agreement in force is not touched by a later one of the field, nor by a better one of the region. -/
theorem firm_agreement_is_left_alone (s : Subject) : laterPrevails .otherField s false true = some false ∧ laterPrevails (.region true true) s false true = some false := by
  simp [laterPrevails]

/-- The firm's agreement goes first in its subjects even if worse, while a regional one must be better: one rule adapts work to the firm, the other raises the floor. -/
theorem firm_needs_not_be_better (s : Subject) (h : s.firmFirst = true) : laterPrevails .firm s false false = some true ∧ laterPrevails (.region true false) s false false = some false := by
  simp [laterPrevails, h]


/-! ## Setting an agreement aside in one firm -/

inductive Condition where
  | hours | timetable | shifts | pay | workSystem | functions | extraSocialBenefits
  | holidays | trial | discipline | equalityMeasures
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 82] «a) Jornada de trabajo. b) Horario y distribución del tiempo de trabajo. c) Régimen de trabajo a turnos. d) Sistema de remuneración y cuantía salarial. e) Sistema de trabajo y
    rendimiento. f) Funciones, cuando excedan de los límites que para la movilidad funcional prevé el artículo 39. g) Mejoras voluntarias de la acción protectora de la Seguridad Social.» «no podrá dar lugar al
    incumplimiento de las obligaciones establecidas en convenio relativas a la eliminación de las discriminaciones por razones de género o de las que estuvieran previstas, en su caso, en el plan de igualdad aplicable en la empresa» -/
def Condition.canBeSetAside : Condition → Bool
  | .hours | .timetable | .shifts | .pay | .workSystem | .functions | .extraSocialBenefits => true
  | _ => false

/-- Income or sales of two quarters running, each against the same quarter a year before.
    [RDLEG:2015:2 art. 82] «se entenderá que la disminución es persistente si durante dos trimestres consecutivos el nivel de ingresos ordinarios o ventas de cada trimestre es inferior al registrado en el mismo
    trimestre del año anterior» -/
def persistentFall (q1 q1YearBefore q2 q2YearBefore : NatCents) : Bool := decide (q1 < q1YearBefore) && decide (q2 < q2YearBefore)

/-- Any fall is enough: one cent in each of two quarters is a persistent fall, and two quarters suffice here where collective dismissal asks for three.
    [RDLEG:2015:2 art. 51] «se entenderá que la disminución es persistente si durante tres trimestres consecutivos» -/
theorem one_cent_is_a_fall (a b : NatCents) : persistentFall a (a + 1) b (b + 1) = true := by simp [persistentFall]

/-- Who has decided so far. -/
inductive OptOutStep where
  | agreedInConsultation | committeeOfTheAgreementAgreed | settledByOrganizationsProcedureOrAward | decidedByConsultativeBoard | stillInDispute
  deriving DecidableEq, Repr

/-- The employer alone can never set the agreement aside.
    [RDLEG:2015:2 art. 82] «por acuerdo entre la empresa y los representantes de los trabajadores legitimados para negociar un convenio colectivo conforme a lo previsto en el artículo 87.1, se podrá proceder,
    previo desarrollo de un periodo de consultas en los términos del artículo 41.4, a inaplicar en la empresa las condiciones de trabajo previstas en el convenio colectivo aplicable, sea este de sector o de
    empresa» «En caso de desacuerdo durante el periodo de consultas cualquiera de las partes podrá someter la discrepancia a la comisión del convenio, que dispondrá de un plazo máximo de siete días para
    pronunciarse» «las partes deberán recurrir a los procedimientos que se hayan establecido en los acuerdos interprofesionales» «cualquiera de las partes podrá someter la solución de la misma a la Comisión
    Consultiva Nacional de Convenios Colectivos» «habrá de dictarse en plazo no superior a veinticinco días» An award and the decision of the board have the force of an agreement reached in consultation and are open only on the grounds of art. 91: «Tal decisión tendrá la eficacia de los acuerdos alcanzados en periodo de consultas». For an agreement of the commission the text says nothing of the kind, so the cause must exist. -/
def setAside (c : Condition) (causeExists : Bool) (step : OptOutStep) : Bool :=
  c.canBeSetAside && match step with
    | .stillInDispute => false
    | .committeeOfTheAgreementAgreed => causeExists
    | _ => true

theorem dispute_keeps_agreement (c : Condition) (x : Bool) : setAside c x .stillInDispute = false := by simp [setAside]

/-- An agreement at the end of consultation makes the cause presumed; only fraud, deceit, duress or abuse opens it.
    [RDLEG:2015:2 art. 82] «Cuando el periodo de consultas finalice con acuerdo se presumirá que concurren las causas justificativas a que alude el párrafo segundo, y solo podrá ser impugnado ante la
    jurisdicción social por la existencia de fraude, dolo, coacción o abuso de derecho en su conclusión.» -/
def agreementContestable (fraud deceit duress abuseOfRight : Bool) : Bool := fraud || deceit || duress || abuseOfRight

/-- What the agreement must state, and what it may not do.
    [RDLEG:2015:2 art. 82] «El acuerdo deberá determinar con exactitud las nuevas condiciones de trabajo aplicables en la empresa y su duración» «El acuerdo de inaplicación no podrá dar lugar al incumplimiento de las obligaciones establecidas en convenio relativas a la eliminación de las discriminaciones» «deberá ser notificado a la comisión paritaria del convenio colectivo» -/
def optOutTextGood (statesNewConditionsExactly statesDuration breaksEqualityDuties : Bool) : Bool := statesNewConditionsExactly && statesDuration && !breaksEqualityDuties

/-- How long it can last.
    [RDLEG:2015:2 art. 82] «no podrá prolongarse más allá del momento en que resulte aplicable un nuevo convenio en dicha empresa» -/
def optOutEnds (agreedEnd : Date) (nextAgreementApplies : Option Date) : Date := match nextAgreementApplies with
  | some d => Date.min agreedEnd d
  | none => agreedEnd

/-- Longest road from the request to the commission to a decision of the board, in days, leaving out the agreed procedures in between, which have no limit in the act. -/
def commissionDays : Nat := 7
def boardDays : Nat := 25

/-! ## Joining and extending; disputes on meaning -/

/-- [RDLEG:2015:2 art. 92] «podrán adherirse, de común acuerdo, a la totalidad de un convenio colectivo en vigor, siempre que no estuvieran afectadas por otro» -/
def mayJoin (wholeText alreadyCovered bothSidesAgree : Bool) : Bool := wholeText && !alreadyCovered && bothSidesAgree

/-- Silence on a request to extend an agreement means no.
    [RDLEG:2015:2 art. 92] «no podrá exceder de tres meses, teniendo la ausencia de resolución expresa en el plazo establecido efectos desestimatorios de la solicitud» -/
def extensionState (asked today : Date) (decision : Option Bool) : Option Bool := match decision with
  | some b => some b
  | none => if asked.addMonths 3 < today then some false else none

/-- Before a collective dispute on the meaning of an agreement goes to court, its own commission must have been asked; its answer has the force of the agreement.
    [RDLEG:2015:2 art. 91] «deberá intervenir la comisión paritaria del mismo con carácter previo al planteamiento formal del conflicto» «tendrán la misma eficacia jurídica y tramitación que los convenios
    colectivos regulados en esta ley» -/
def collectiveClaimReady (onMeaningOfAgreement commissionAsked : Bool) : Bool := !onMeaningOfAgreement || commissionAsked

/-! ## Worked cases -/

example : firmBargainer 13 7 true = .unionSections ∧ firmBargainer 13 6 true = .elected := by decide
example : tableValid 5001 5001 15 true = true ∧ tableValid 5000 6000 15 true = false ∧ tableValid 6000 6000 14 false = false := by decide
example : mediationDue ⟨2025, 4, 30⟩ ⟨2026, 5, 1⟩ false = true ∧ mediationDue ⟨2025, 4, 30⟩ ⟨2026, 4, 30⟩ false = false := by decide
example : laterPrevails (.region true true) .basePay false false = some true ∧ laterPrevails (.region true true) .yearlyHours false false = some false := by decide
example : setAside .pay true .agreedInConsultation = true ∧ setAside .holidays true .agreedInConsultation = false := by decide

end SpanishLaw.Labour.CollectiveAgreements
