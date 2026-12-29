import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Self-employed workers and those who depend on one client

The Statute of Self-Employed Work (Ley 20/2007) and its decree on economically dependent workers (*TRADE*, Real Decreto 197/2009), with the presumption for delivery platforms
(Workers' Statute, additional provision 23).

COVERS L:2007:20 1-18, 26
COVERS RD:2009:197 1-7
LEFT OUT L:2007:20 1-6: directors and partners, foreign workers, sources, rights, duties and equality in general
LEFT OUT L:2007:20 8, 11, 11-bis, 15, 16: self-employed persons who are employers, substitutes for the one employee, effects agreed by the parties
LEFT OUT L:2007:20 10: privilege in insolvency and goods that cannot be attached
LEFT OUT L:2007:20 13, 17, 18: agreements of professional interest beyond their force, courts and arbitration
LEFT OUT L:2007:20 26: benefits, but for what counts as an accident
LEFT OUT RD:2009:197 1-5, 7: contents of the contract, proof of income, information to the client's workers
LEFT OUT RDLEG:2015:2 1, 8: scope and form of the common contract of employment; see `Contracts`
-/

namespace SpanishLaw.Labour.SelfEmployed

open SpanishLaw.Core

/-! ## Employee or self-employed -/

/-- What the work is really like; each is assessed on the facts, whatever the parties called it. -/
structure Work where
  personalAndPaid : Bool
  /-- not once in a while; the act on self-employed work asks for it, the Workers' Statute does not -/
  habitual : Bool
  /-- within the organization and direction of another -/
  directedByOther : Bool
  /-- for the account of another, who takes the fruits and the risk -/
  forAccountOfOther : Bool
  deriving DecidableEq, Repr

inductive Status where
  | employee | selfEmployed | neither
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 8] «Se presumirá existente entre todo el que presta un servicio por cuenta y dentro del ámbito de organización y dirección de otro y el que lo recibe a cambio de una retribución a aquel.»
    [L:2007:20 art. 1] «realicen de forma habitual, personal, directa, por cuenta propia y fuera del ámbito de dirección y organización de otra persona, una actividad económica o profesional a título lucrativo, den o
    no ocupación a trabajadores por cuenta ajena» -/
def Work.status (w : Work) : Status :=
  if !w.personalAndPaid then .neither
  else if w.directedByOther && w.forAccountOfOther then .employee
  else if !w.directedByOther && !w.forAccountOfOther && w.habitual then .selfEmployed
  else .neither

/-- FINDING: the two definitions do not meet. Paid personal work that has only one of the two marks, direction by another or account of another, is in neither act. -/
theorem definitions_do_not_meet (w : Work) (h : w.personalAndPaid = true) (k : w.habitual = true) : w.status = .neither ↔ w.directedByOther ≠ w.forAccountOfOther := by
  cases w with | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Work.status]

/-- A single job on one's own account is in neither act; under the direction and for the account of another it is employment all the same. -/
example : (Work.mk true false false false).status = .neither ∧ (Work.mk true false true true).status = .employee := by decide

/-- Couriers of digital platforms: presumed employees. The act does not say how the presumption is met; `provedOtherwise` is the finding that one of the marks of work for another is missing.
    [RDLEG:2015:2 art. da-23] «se presume incluida en el ámbito de esta ley la actividad de las personas que presten servicios retribuidos consistentes en el reparto o distribución de cualquier producto de consumo o
    mercancía, por parte de empleadoras que ejercen las facultades empresariales de organización, dirección y control de forma directa, indirecta o implícita, mediante la gestión algorítmica del servicio o de las
    condiciones de trabajo, a través de una plataforma digital. Esta presunción no afecta a lo previsto en el artículo 1.3 de la presente norma.» -/
structure PlatformWork where
  paidDelivery : Bool
  platformManagesByAlgorithm : Bool
  /-- carrier with a transport licence of his own and a vehicle of his own, or another case of art. 1.3 -/
  excludedByArt13 : Bool
  provedOtherwise : Bool
  deriving DecidableEq, Repr
def PlatformWork.presumedEmployee (p : PlatformWork) : Bool := p.paidDelivery && p.platformManagesByAlgorithm && !p.excludedByArt13 && !p.provedOtherwise

/-- Only delivery is covered. Other work managed by an algorithm through a platform, such as cleaning or care, has only the general presumption. -/
theorem only_delivery (p : PlatformWork) (h : p.paidDelivery = false) : p.presumedEmployee = false := by simp [PlatformWork.presumedEmployee, h]

/-- [L:2007:20 art. 9] «Los menores de dieciséis años no podrán ejecutar trabajo autónomo ni actividad profesional, ni siquiera para sus familiares.» «No obstante lo dispuesto en el apartado anterior, en el caso de
    prestaciones de servicios en espectáculos públicos se estará a lo establecido en el artículo 6.4» -/
def mayBeSelfEmployed (age : Nat) (publicShowAuthorized : Bool) : Bool := decide (16 ≤ age) || publicShowAuthorized

/-! ## Contract and money of any self-employed worker -/

/-- [L:2007:20 art. 7] «podrán celebrarse por escrito o de palabra. Cada una de las partes podrá exigir de la otra, en cualquier momento, la formalización del contrato por escrito.»
    [L:2007:20 art. 3] «Se entenderán nulas y sin efectos las cláusulas establecidas en el contrato individual contrarias a las disposiciones legales de derecho necesario.» -/
def mayDemandWriting (_oralSoFar : Bool) : Bool := true

/-- What he can claim straight from the main firm.
    [L:2007:20 art. 10] «tendrá acción contra el empresario principal, hasta el importe de la deuda que éste adeude a aquél al tiempo de la reclamación, salvo que se trate de construcciones, reparaciones o servicios
    contratados en el seno del hogar familiar» -/
def directClaim (owedToWorker owedByMainFirmToContractor : NatCents) (forAHousehold : Bool) : NatCents := if forAHousehold then 0 else min owedToWorker owedByMainFirmToContractor

theorem main_firm_never_pays_twice (a b : NatCents) (h : Bool) : directClaim a b h ≤ b := by unfold directClaim; split <;> dsimp only [NatCents] at * <;> omega

/-- Public debts and the home: two years between the first notice of attachment and the sale, and only if no other goods suffice.
    [L:2007:20 art. 10] «la ejecución del embargo quedará condicionada, en primer lugar, a que no resulten conocidos otros bienes del deudor suficientes susceptibles de realización inmediata en el procedimiento
    ejecutivo, y en segundo lugar, a que entre la notificación de la primera diligencia de embargo y la realización material de la subasta, el concurso o cualquier otro medio administrativo de enajenación medie el
    plazo mínimo de dos años» -/
def homeMayBeSold (provedHabitualHome otherGoodsSuffice : Bool) (firstNotice sale : Date) : Bool := !provedHabitualHome || (!otherGoodsSuffice && decide (firstNotice.addYears 2 ≤ sale))

/-- Danger: he may stop too.
    [L:2007:20 art. 8] «tendrá derecho a interrumpir su actividad y abandonar el lugar de trabajo cuando considere que dicha actividad entraña un riesgo grave e inminente para su vida o salud» The firm that did not
    cooperate, inform or supervise pays the damage: «siempre y cuando haya relación causal directa entre tales incumplimientos y los perjuicios y daños causados» -/
def firmPaysHarm (brokeSafetyDuties directCause : Bool) (_hasOwnInsurance : Bool) : Bool := brokeSafetyDuties && directCause

/-! ## Economically dependent workers -/

/-- Share of income from the client. Income from capital, from his own estate and from the sale of business assets does not count; wages from others do.
    [L:2007:20 art. 11] «por percibir de él, al menos, el 75 por ciento de sus ingresos por rendimientos de trabajo y de actividades económicas o profesionales»
    [RD:2009:197 art. 2] «así como los rendimientos que pudiera tener como trabajador por cuenta ajena en virtud de contrato de trabajo, bien sea con otros clientes o empresarios o con el propio cliente. En este cálculo
    se excluyen los ingresos procedentes de los rendimientos de capital o plusvalías que perciba el trabajador autónomo derivados de la gestión de su propio patrimonio personal, así como los ingresos procedentes de la
    transmisión de elementos afectos a actividades económicas.» -/
def shareReached (fromClient fromOtherClients wages : NatCents) : Bool := decide (0 < fromClient) && decide (75 * (fromClient + fromOtherClients + wages) ≤ 100 * fromClient)

/-- With three quarters from one there is no room for a second: dependence on two clients at once is impossible.
    [L:2007:20 art. 12] «La condición de dependiente sólo se podrá ostentar respecto de un único cliente.» -/
theorem one_client_only (a b w : NatCents) (h : shareReached a b w = true) : shareReached b a w = false := by
  simp [shareReached] at h ⊢
  dsimp only [NatCents] at *; omega

/-- Why he may have one employee.
    [L:2007:20 art. 11] «1. Supuestos de riesgo durante el embarazo y riesgo durante la lactancia natural de un menor de nueve meses. 2. Períodos de descanso por nacimiento, adopción, guarda con fines de adopción y
    acogimiento familiar. 3. Por cuidado de menores de siete años que tengan a su cargo. 4. Por tener a su cargo un familiar, por consanguinidad o afinidad hasta el segundo grado inclusive, en situación de dependencia,
    debidamente acreditada. 5. Por tener a su cargo un familiar, por consanguinidad o afinidad hasta el segundo grado inclusive, con una discapacidad igual o superior al 33 por ciento, debidamente acreditada.» -/
inductive HiringReason where
  | pregnancyOrNursingRisk | birthOrAdoptionRest | childUnderSeven | dependentRelative | disabledRelative
  deriving DecidableEq, Repr

/-- Longest contract in months and most hours in hundredths of full time; for the first two reasons the act names no limit of its own.
    [L:2007:20 art. 11] «el contrato se celebrará por una jornada equivalente a la reducción de la actividad efectuada por el trabajador autónomo sin que pueda superar el 75 por ciento de la jornada de un trabajador a tiempo
    completo comparable, en cómputo anual» «con una duración máxima, en todo caso, de doce meses» -/
def HiringReason.limits : HiringReason → Option (Nat × Nat)
  | .pregnancyOrNursingRisk | .birthOrAdoptionRest => none
  | _ => some (12, 75)

/-- A second hiring.
    [L:2007:20 art. 11] «Solamente se permitirá la contratación de un único trabajador por cuenta ajena aunque concurran dos o más de los supuestos previstos.» «siempre que, en todo caso, entre el final de un contrato y la
    nueva contratación transcurra un periodo mínimo de doce meses, salvo que el nuevo contrato tuviera como causa alguna de las previstas en los números 1 y 2» -/
def newHiringAllowed (lastEnded : Option Date) (start : Date) (r : HiringReason) (anotherStillEmployed : Bool) : Bool :=
  !anotherStillEmployed && (r.limits.isNone || match lastEnded with | none => true | some e => decide (e.addMonths 12 ≤ start))

/-- All conditions together.
    [L:2007:20 art. 11] «No tener a su cargo trabajadores por cuenta ajena ni contratar o subcontratar parte o toda la actividad con terceros» «No ejecutar su actividad de manera indiferenciada con los trabajadores que presten
    servicios bajo cualquier modalidad de contratación laboral por cuenta del cliente.» «Disponer de infraestructura productiva y material propios, necesarios para el ejercicio de la actividad e independientes de los de su
    cliente, cuando en dicha actividad sean relevantes económicamente.» «Desarrollar su actividad con criterios organizativos propios, sin perjuicio de las indicaciones técnicas que pudiese recibir de su cliente.» «Percibir una
    contraprestación económica en función del resultado de su actividad, de acuerdo con lo pactado con el cliente y asumiendo riesgo y ventura de aquélla.» «Los titulares de establecimientos o locales comerciales e industriales y
    de oficinas y despachos abiertos al público y los profesionales que ejerzan su profesión conjuntamente con otros en régimen societario o bajo cualquier otra forma jurídica admitida en derecho no tendrán en ningún caso la
    consideración de trabajadores autónomos económicamente dependientes.» -/
structure Conditions where
  shareFromClient : Bool
  employees : Nat
  employeesAllowed : Bool
  subcontracts : Bool
  mixedWithClientsStaff : Bool
  ownMeansWhereRelevant : Bool
  ownOrganization : Bool
  paidByResultAtOwnRisk : Bool
  shopOrOfficeOpenToPublic : Bool
  professionalPartnership : Bool
  deriving DecidableEq, Repr

def Conditions.dependent (c : Conditions) : Bool :=
  c.shareFromClient && (decide (c.employees = 0) || (decide (c.employees = 1) && c.employeesAllowed)) && !c.subcontracts && !c.mixedWithClientsStaff && c.ownMeansWhereRelevant && c.ownOrganization &&
  c.paidByResultAtOwnRisk && !c.shopOrOfficeOpenToPublic && !c.professionalPartnership

theorem two_employees_never (c : Conditions) (h : 2 ≤ c.employees) : c.dependent = false := by
  have a : c.employees ≠ 0 := by omega
  have b : c.employees ≠ 1 := by omega
  simp [Conditions.dependent, a, b]

/-- FINDING: the decree of 2009 still makes him declare that he has no employees, although the act has let him have one since then in five cases: with a lawful employee the declaration would be false.
    [RD:2009:197 art. 5] «Que no tiene a su cargo trabajadores por cuenta ajena.» -/
def decreeDeclarationTrue (c : Conditions) : Bool := decide (c.employees = 0)
theorem lawful_status_false_declaration : ∃ c : Conditions, c.dependent = true ∧ decreeDeclarationTrue c = false :=
  ⟨⟨true, 1, true, false, false, true, true, true, false, false⟩, by decide⟩

/-! ## Being recognized -/

/-- From when the special rules apply. The worker must tell the client; if the client refuses or a month passes, the social court decides, and never for the time before the notice.
    [L:2007:20 art. 11-bis] «En el caso de que el cliente se niegue a la formalización del contrato o cuando transcurrido un mes desde la comunicación no se haya formalizado dicho contrato, el trabajador autónomo podrá solicitar el
    reconocimiento» «el trabajador solo podrá ser considerado como tal desde el momento en que se hubiere recibido por el cliente la comunicación mencionada en el párrafo anterior»
    [RD:2009:197 art. 2] «no pudiendo acogerse al régimen jurídico establecido en este real decreto en el caso de no producirse tal comunicación» -/
def protectedFrom (meetsConditions : Bool) (clientReceivedNotice : Option Date) : Option Date := if meetsConditions then clientReceivedNotice else none

theorem no_notice_no_protection (b : Bool) : protectedFrom b none = none := by cases b <;> rfl

def maySue (refused : Bool) (notice today : Date) (contractMade : Bool) : Bool := !contractMade && (refused || decide (notice.addMonths 1 < today))

/-- Who becomes dependent while several contracts run keeps the old contract until its end, unless both change it.
    [L:2007:20 art. 12] «se respetará íntegramente el contrato firmado entre ambas partes hasta la extinción del mismo, salvo que éstas acordasen modificarlo» -/
def oldContractStays (becameDependentLater bothChangedIt : Bool) : Bool := becameDependentLater && !bothChangedIt

/-- Form: always written; without writing or term it is presumed for an indefinite time.
    [L:2007:20 art. 12] «se formalizará siempre por escrito y deberá ser registrado en la oficina pública correspondiente» «Cuando el contrato no se formalice por escrito o no se hubiera fijado una duración o un servicio determinado,
    se presumirá, salvo prueba en contrario, que el contrato ha sido pactado por tiempo indefinido.» -/
def presumedIndefinite (written termFixed provedOtherwise : Bool) : Bool := (!written || !termFixed) && !provedOtherwise

/-- Working days for the register: the worker registers, tells the client, and fifteen days after the signature without news the client has ten more to do it himself.
    [RD:2009:197 art. 6] «en el plazo de los diez días hábiles siguientes a su firma, comunicando al cliente dicho registro en el plazo de cinco días hábiles siguientes al mismo» «será el cliente quien deberá registrar el contrato en
    el Servicio Público de Empleo Estatal en el plazo de diez días hábiles siguientes» -/
def registerWorkingDays : Nat × Nat × Nat := (10, 5, 10)

/-! ## Time -/

/-- [L:2007:20 art. 14] «una interrupción de su actividad anual de 18 días hábiles, sin perjuicio de que dicho régimen pueda ser mejorado» No contract can go below; the act does not make it paid. -/
def yearlyBreak (agreedWorkingDays : Option Nat) : Nat := max 18 (agreedWorkingDays.getD 18)
theorem yearly_break_floor (o : Option Nat) : 18 ≤ yearlyBreak o := Nat.le_max_left _ _

/-- Extra hours: always free, and at most thirty per cent of the agreed time, or what the agreement of professional interest says.
    [L:2007:20 art. 14] «será voluntaria en todo caso, no pudiendo exceder del incremento máximo establecido mediante acuerdo de interés profesional. En ausencia de acuerdo de interés profesional, el incremento no podrá exceder del
    30 por ciento del tiempo ordinario de actividad individualmente acordado.» -/
def extraTimeValid (agreedMinutes extraMinutes : Nat) (maximumByAgreement : Option Nat) (voluntary : Bool) : Bool := voluntary && match maximumByAgreement with
  | some m => decide (extraMinutes ≤ m)
  | none => decide (100 * extraMinutes ≤ 30 * agreedMinutes)

/-! ## End -/

inductive Interruption where
  | agreed | urgentFamily | graveDanger | sicknessBirthAdoption (birthOrAdoption : Bool) | pregnancyOrNursingRisk | genderViolence | forceMajeure | otherInContract
  deriving DecidableEq, Repr

/-- Whether an interruption can still justify the client in ending the contract.
    [L:2007:20 art. 16] «no podrán fundamentar la extinción contractual por voluntad del cliente» «No obstante, cuando en los supuestos contemplados en las letras d), e) y g) del apartado 1 la interrupción ocasione un perjuicio importante
    al cliente que paralice o perturbe el normal desarrollo de su actividad, podrá considerarse justificada la extinción del contrato» «se exceptuarán de lo dispuesto en el párrafo anterior, cuando el trabajador autónomo económicamente
    dependiente mantenga la actividad conforme a lo dispuesto en la letra a) del apartado 2 del artículo 11» -/
def Interruption.mayJustifyEnd (graveHarmToClient substituteKeepsWorking : Bool) : Interruption → Bool
  | .sicknessBirthAdoption b => graveHarmToClient && !(b && substituteKeepsWorking)
  | .pregnancyOrNursingRisk => graveHarmToClient && !substituteKeepsWorking
  | .forceMajeure => graveHarmToClient
  | _ => false

/-- Stopping for a birth, for sickness or for a force majeure can cost him the contract; stopping by urgent family duties or in danger never. The way out is the substitute, but not for sickness. -/
theorem substitute_does_not_help_the_sick : (Interruption.sicknessBirthAdoption false).mayJustifyEnd true true = true ∧ (Interruption.sicknessBirthAdoption true).mayJustifyEnd true true = false ∧
    Interruption.urgentFamily.mayJustifyEnd true false = false := by decide

inductive Ending where
  | mutual | validContractClause | deathRetirementOrInvalidity
  | workerLeaves (graveHarmToClient : Bool)
  | workerEndsForBreach
  | clientEnds (justified : Bool)
  | clientEndsForBreach
  | genderViolence
  deriving DecidableEq, Repr

inductive Party where
  | worker | client
  deriving DecidableEq, Repr

/-- Who can have compensation.
    [L:2007:20 art. 15] «Cuando la resolución contractual se produzca por la voluntad de una de las partes fundada en un incumplimiento contractual de la otra, quien resuelva el contrato tendrá derecho a percibir la correspondiente
    indemnización por los daños y perjuicios ocasionados.» «Cuando la resolución del contrato se produzca por voluntad del cliente sin causa justificada, el trabajador autónomo económicamente dependiente tendrá derecho a percibir la
    indemnización prevista en el apartado anterior.» «el cliente podrá ser indemnizado cuando dicho desistimiento le ocasione un perjuicio importante que paralice o perturbe el normal desarrollo de su actividad» -/
def Ending.compensates : Ending → Option Party
  | .workerLeaves h => if h then some .client else none
  | .workerEndsForBreach => some .worker
  | .clientEnds j => if j then none else some .worker
  | .clientEndsForBreach => some .client
  | _ => none

/-- Notice is due when the worker walks away or the client ends the contract with good cause, a breach by the worker included: the act has no other way out for him. Its length is as agreed or by usage, the act has no number.
    [L:2007:20 art. 15] «debiendo en tal caso mediar el preaviso estipulado o conforme a los usos y costumbres» «Voluntad del cliente por causa justificada, debiendo mediar el preaviso» «salvo que las mismas constituyan abuso de derecho manifiesto» -/
def Ending.noticeDue : Ending → Bool
  | .workerLeaves _ | .clientEnds true | .clientEndsForBreach => true
  | _ => false

/-- The sum: as fixed in the contract or the agreement of professional interest. `none`: a court weighs the time left, the gravity, the investments and the notice given.
    [L:2007:20 art. 15] «la cuantía de la indemnización será la fijada en el contrato individual o en el acuerdo de interés profesional que resulte de aplicación. En los casos en que no estén regulados, a los efectos de determinar su
    cuantía se tomarán en consideración, entre otros factores, el tiempo restante previsto de duración del contrato, la gravedad del incumplimiento del cliente, las inversiones y gastos anticipados» -/
def compensation (fixedInContractOrAgreement : Option NatCents) : Option NatCents := fixedInContractOrAgreement

/-- He binds only those who agreed: agreements of professional interest.
    [L:2007:20 art. 13] «se limitará a las partes firmantes y, en su caso, a los afiliados a las asociaciones de autónomos o sindicatos firmantes que hayan prestado expresamente su consentimiento para ello» -/
def professionalAgreementBinds (signatory memberOfSignatory expressConsent : Bool) : Bool := signatory || (memberOfSignatory && expressConsent)

/-- Before court: conciliation first.
    [L:2007:20 art. 18] «Será requisito previo para la tramitación de acciones judiciales en relación con el régimen profesional de los trabajadores autónomos económicamente dependientes el intento de conciliación o mediación» «Lo
    acordado en avenencia tendrá fuerza ejecutiva» -/
def claimReady (conciliationTried : Bool) : Bool := conciliationTried

/-- Accident on the way to work counts for the dependent worker; outside his activity the contrary is presumed.
    [L:2007:20 art. 26] «considerándose también accidente de trabajo el que sufra el trabajador al ir o volver del lugar de la prestación de la actividad, o por causa o consecuencia de la misma. Salvo prueba en contrario, se presumirá que
    el accidente no tiene relación con el trabajo cuando haya ocurrido fuera del desarrollo de la actividad profesional» -/
def isWorkAccident (duringActivity onTheWay provedConnected : Bool) : Bool := duringActivity || onTheWay || provedConnected

/-- For the other self-employed the notion is narrower: a direct and immediate consequence of the work, or the way to or from premises that are not the home and are declared for tax as
    serving the activity.
    [L:2007:20 art. 26] «el ocurrido como consecuencia directa e inmediata del trabajo que realiza por su propia cuenta» «siempre que no coincida con su domicilio y se corresponda con el local,
    nave u oficina declarado como afecto a la actividad económica a efectos fiscales» -/
def isWorkAccidentOfOthers (directConsequence onTheWayToPremises premisesAreHome premisesDeclared : Bool) : Bool :=
  directConsequence || (onTheWayToPremises && !premisesAreHome && premisesDeclared)

/-! ## Worked cases -/

example : shareReached (euros 30000) (euros 10000) 0 = true ∧ shareReached (euros 30000) (euros 10001) 0 = false ∧ shareReached (euros 30000) (euros 6000) (euros 5000) = false := by decide
example : maySue false ⟨2026, 1, 31⟩ ⟨2026, 3, 1⟩ false = true ∧ maySue false ⟨2026, 1, 31⟩ ⟨2026, 2, 28⟩ false = false := by decide
example : newHiringAllowed (some ⟨2026, 1, 15⟩) ⟨2026, 9, 1⟩ .childUnderSeven false = false ∧ newHiringAllowed (some ⟨2026, 1, 15⟩) ⟨2026, 9, 1⟩ .birthOrAdoptionRest false = true := by decide
example : (Ending.clientEnds false).compensates = some .worker ∧ (Ending.workerLeaves false).compensates = none := by decide
example : directClaim (euros 5000) (euros 3000) false = euros 3000 := by decide

end SpanishLaw.Labour.SelfEmployed
