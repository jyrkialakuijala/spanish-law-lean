import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Suspension of the contract, leave of absence and temporary lay-offs (*ERTE*)

Workers' Statute (Real Decreto Legislativo 2/2015), artt. 45 to 47 bis, and art. 48 for the causes that have nothing to do with parents.

COVERS RDLEG:2015:2 45-47, 47-bis
LEFT OUT RDLEG:2015:2 46: leave for the care of children and relatives (para. 3), in the module ParentsAndLeave
LEFT OUT RDLEG:2015:2 47: negotiating committee, report of the inspectorate, data to be sent, training credits and rebates of contributions
LEFT OUT LO:1985:11 9: unpaid absences and entry to workplaces of union officers
LEFT OUT RDLEG:2015:2 47-bis: activation by the Council of Ministers, the fund, and the benefits
LEFT OUT RDLEG:2015:2 48: paras. 4 to 7, birth, adoption and risk in pregnancy, in the module ParentsAndLeave, which also tells of the judgment of the Constitutional Court on para. 4
LEFT OUT RDLEG:2015:2 37, 51: only the public duty of art. 37.3.d and the economic cause of collective dismissal are taken from here
-/

namespace SpanishLaw.Labour.Suspension

open SpanishLaw.Core

/-! ## Causes and effects -/

/-- [RDLEG:2015:2 art. 45] «El contrato de trabajo podrá suspenderse por las siguientes causas: a) Mutuo acuerdo de las partes. b) Las consignadas válidamente en
    el contrato. c) Incapacidad temporal de los trabajadores.» «Ejercicio de cargo público representativo. g) Privación de libertad del trabajador, mientras no
    exista sentencia condenatoria. h) Suspensión de empleo y sueldo, por razones disciplinarias. i) Fuerza mayor temporal. j) Causas económicas, técnicas,
    organizativas o de producción. k) Excedencia forzosa. l) Ejercicio del derecho de huelga. m) Cierre legal de la empresa.» -/
inductive Cause where
  | mutualAgreement | clauseOfContract
  | incapacity | birthOrAdoption | riskInPregnancyOrNursing | publicOffice
  | detentionBeforeConviction | disciplinary | forceMajeure | economic | compulsoryLeave | strike | lawfulLockout
  | violenceAgainstWoman | parentalLeave
  deriving DecidableEq, Repr

inductive ReturnRight where
  | keptPost | asAgreed
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 48] «Al cesar las causas legales de suspensión, el trabajador tendrá derecho a la reincorporación al puesto de trabajo reservado, en todos
    los supuestos a que se refiere el artículo 45.1 excepto en los señalados en las letras a) y b), en que se estará a lo pactado.» -/
def returnRight : Cause → ReturnRight
  | .mutualAgreement | .clauseOfContract => .asAgreed
  | _ => .keptPost

/-- Wage owed by the employer for a time in which `days` days were suspended out of `total`, for a wage of `wage` for the whole.
    [RDLEG:2015:2 art. 45] «La suspensión exonera de las obligaciones recíprocas de trabajar y remunerar el trabajo.» -/
def wageOwed (wage total days : Nat) : NatCents := wage * (total - days) / total

theorem no_wage_in_full_suspension (wage total : Nat) : wageOwed wage total total = 0 := by
  simp [wageOwed]

theorem longer_suspension_less_wage (wage total : Nat) {a b : Nat} (h : a ≤ b) : wageOwed wage total b ≤ wageOwed wage total a :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- Paragraph 4 of art. 48, on birth, not used here, was found unconstitutional in part by the Constitutional Court (judgment 140/2024).
    Last day on which the post is kept for a worker declared permanently unfit whose state is expected to improve (total, absolute or great incapacity).
    `improvementExpected` is the judgment of the body that assesses the incapacity.
    [RDLEG:2015:2 art. 48] «cuando, a juicio del órgano de calificación, la situación de incapacidad del trabajador vaya a ser previsiblemente objeto de
    revisión por mejoría que permita su reincorporación al puesto de trabajo, subsistirá la suspensión de la relación laboral, con reserva de puesto de
    trabajo, durante un periodo de dos años a contar desde la fecha de la resolución por la que se declare la incapacidad permanente» -/
def incapacityPostKeptUntil (decision : Date) (improvementExpected : Finding) : Option Date :=
  match improvementExpected with
  | .established => some (decision.addYears 2)
  | _ => none

/-- Last day to return after a public office or a union post of provincial or higher level that suspended the contract.
    [RDLEG:2015:2 art. 48] «el trabajador deberá reincorporarse en el plazo máximo de treinta días naturales a partir de la cesación en el cargo o función» -/
def returnFromOfficeBy (ceased : Date) : Date := ceased.addDays 30

/-- Months of the suspension of a victim of violence against women or of sexual violence.
    [RDLEG:2015:2 art. 48] «el periodo de suspensión tendrá una duración inicial que no podrá exceder de seis meses, salvo que de las actuaciones de tutela
    judicial resultase que la efectividad del derecho de protección de la víctima requiriese la continuidad de la suspensión. En este caso, el juez podrá
    prorrogar la suspensión por periodos de tres meses, con un máximo de dieciocho meses.»
    The eighteen months can be the maximum of the whole or of the extensions, which come on top of the first six: `none` where the two readings differ. -/
def violenceSuspensionAllowed (initial : Nat) (extensionsByJudge : Nat) : Option Bool :=
  if 6 < initial ∨ 18 < 3 * extensionsByJudge then some false
  else if initial + 3 * extensionsByJudge ≤ 18 then some true
  else none

/-- After six months, four extensions are safe, seven are too many, and the fifth and sixth depend on the reading. -/
theorem eighteen_months_two_readings : violenceSuspensionAllowed 6 4 = some true ∧ violenceSuspensionAllowed 6 5 = none ∧
    violenceSuspensionAllowed 6 6 = none ∧ violenceSuspensionAllowed 6 7 = some false ∧ violenceSuspensionAllowed 7 0 = some false := by decide

/-! ## Leave of absence (*excedencia*) -/

/-- The forms of leave of absence of art. 46.
    [RDLEG:2015:2 art. 46] «La forzosa, que dará derecho a la conservación del puesto y al cómputo de la antigüedad de su vigencia, se concederá por la
    designación o elección para un cargo público que imposibilite la asistencia al trabajo.» «Asimismo podrán solicitar su paso a la situación de excedencia en la
    empresa los trabajadores que ejerzan funciones sindicales de ámbito provincial o superior mientras dure el ejercicio de su cargo representativo.» -/
inductive Absence where
  | compulsory | voluntary
  /-- union office of provincial or higher level; `elected`: elective, in one of the most representative unions -/
  | union (electedInMostRepresentative : Bool)
  deriving DecidableEq, Repr

/-- A request for voluntary leave. -/
structure VoluntaryRequest where
  joined : Date
  starts : Date
  months : Nat
  /-- end of an earlier voluntary leave of the same worker -/
  earlierEnded : Option Date
  deriving DecidableEq, Repr

/-- Whether the employer must grant it. No reason need be given.
    [RDLEG:2015:2 art. 46] «El trabajador con al menos una antigüedad en la empresa de un año tiene derecho a que se le reconozca la posibilidad de situarse en
    excedencia voluntaria por un plazo no menor a cuatro meses y no mayor a cinco años. Este derecho solo podrá ser ejercitado otra vez por el mismo trabajador si
    han transcurrido cuatro años desde el final de la anterior excedencia voluntaria.» -/
def VoluntaryRequest.mustBeGranted (r : VoluntaryRequest) : Prop :=
  r.joined.addYears 1 ≤ r.starts ∧ 4 ≤ r.months ∧ r.months ≤ 60 ∧ ∀ e ∈ r.earlierEnded, e.addYears 4 ≤ r.starts

instance (r : VoluntaryRequest) : Decidable r.mustBeGranted := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- What the worker finds on return. [RDLEG:2015:2 art. 46] «El trabajador en excedencia voluntaria conserva solo un derecho preferente al reingreso en las vacantes
    de igual o similar categoría a la suya que hubiera o se produjeran en la empresa.» -/
inductive AfterAbsence where
  | post | priorityForVacancy
  deriving DecidableEq, Repr

/-- `agreed`: a collective agreement (or the parties) promised the post.
    The judgment of the Constitutional Court on art. 48.4 does not concern this paragraph.
    The union leave is compulsory leave only for elected officers of the most representative unions:
    [LO:1985:11 art. 9] «Quienes ostenten cargos electivos a nivel provincial, autonómico o estatal, en las organizaciones sindicales más representativas, tendrán
    derecho» «A la excedencia forzosa, o a la situación equivalente en el ámbito de la Función Pública, con derecho a reserva del puesto de trabajo»
    For the others art. 46 does not say what is kept: `none`. -/
def afterAbsence (agreed : Bool) : Absence → Option AfterAbsence
  | .compulsory | .union true => some .post
  | .union false => if agreed then some .post else none
  | .voluntary => some (if agreed then .post else .priorityForVacancy)

/-- Last day to ask for the return after a compulsory leave. [RDLEG:2015:2 art. 46] «El reingreso deberá ser solicitado dentro del mes siguiente al cese en el cargo
    público.» -/
def askToReturnBy (ceased : Date) : Date := ceased.addMonths 1

/-- Last day for an elected officer of a most representative union to be back at work under the act on trade unions.
    [LO:1985:11 art. 9] «debiendo reincorporarse a su puesto de trabajo dentro del mes siguiente a la fecha del cese» -/
def unionOfficerBackBy (ceased : Date) : Date := ceased.addMonths 1

/-- FINDING: the same union officer has two last days to be back at work: a month after the end of the office by the act on trade unions, thirty calendar days by
    art. 48.3 of the Workers' Statute. From an office left on 1 March the thirty days end one day before the month; from one left on 31 January, two days after it.
    [RDLEG:2015:2 art. 48] «En los supuestos de suspensión por ejercicio de cargo público representativo o funciones sindicales de ámbito provincial o superior» -/
theorem month_against_thirty_days :
    returnFromOfficeBy ⟨2027, 3, 1⟩ < unionOfficerBackBy ⟨2027, 3, 1⟩ ∧ unionOfficerBackBy ⟨2027, 1, 31⟩ < returnFromOfficeBy ⟨2027, 1, 31⟩ := by decide

/-- A public duty that takes much of the working time lets the firm put the worker on compulsory leave.
    [RDLEG:2015:2 art. 37] «suponga la imposibilidad de la prestación del trabajo debido en más del veinte por ciento de las horas laborables en un periodo de tres
    meses, podrá la empresa pasar al trabajador afectado a la situación de excedencia regulada en el artículo 46.1» -/
def dutyLeadsToLeave (hoursLost hoursInThreeMonths : Nat) : Prop := 20 * hoursInThreeMonths < 100 * hoursLost

instance (a b : Nat) : Decidable (dutyLeadsToLeave a b) := inferInstanceAs (Decidable (_ < _))

/-! ## Temporary lay-off for economic, technical, organizational or production causes (art. 47) -/

/-- Quarterly ordinary income or sales, the latest first, each with that of the same quarter a year before. -/
abbrev Quarters := List (NatCents × NatCents)

/-- Whether the latest `n` quarters were all below those of a year before. -/
def fell (n : Nat) (q : Quarters) : Prop := n ≤ q.length ∧ ∀ p ∈ q.take n, p.1 < p.2

instance (n : Nat) (q : Quarters) : Decidable (fell n q) := inferInstanceAs (Decidable (_ ∧ _))

/-- A lasting fall of income that is always an economic cause.
    [RDLEG:2015:2 art. 47] «En todo caso, se entenderá que la disminución es persistente si durante dos trimestres consecutivos el nivel de ingresos ordinarios o
    ventas de cada trimestre es inferior al registrado en el mismo trimestre del año anterior.» Other falls, and losses present or foreseen, a court must assess. -/
def lastingFallForLayoff (q : Quarters) : Prop := fell 2 q

/-- For a collective dismissal: [RDLEG:2015:2 art. 51] «En todo caso, se entenderá que la disminución es persistente si durante tres trimestres consecutivos» -/
def lastingFallForDismissal (q : Quarters) : Prop := fell 3 q

instance (q : Quarters) : Decidable (lastingFallForLayoff q) := inferInstanceAs (Decidable (fell 2 q))
instance (q : Quarters) : Decidable (lastingFallForDismissal q) := inferInstanceAs (Decidable (fell 3 q))

/-- Whoever may dismiss for a lasting fall of sales could have laid off for it. -/
theorem layoff_is_easier (q : Quarters) (h : lastingFallForDismissal q) : lastingFallForLayoff q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, fun p hp => h2 p ?_⟩
  exact (List.take_sublist_take_left (l := q) (by decide : 2 ≤ 3)).subset hp

/-- Longest time of consultation in days. It is due whatever the number of workers.
    [RDLEG:2015:2 art. 47] «será aplicable cualquiera que sea el número de personas trabajadoras de la empresa y el número de personas afectadas» «de duración no superior
    a quince días. En el supuesto de empresas de menos de cincuenta personas de plantilla, la duración del periodo de consultas no será superior a siete días.» An
    extension of the lay-off needs a new one, «de duración máxima de cinco días»; «Salvo en los plazos señalados, resultarán de aplicación a este periodo de consultas
    las previsiones recogidas en el apartado 3.» -/
def consultationDays (staff : Nat) (extension : Bool) : Nat := if extension then 5 else if staff < 50 then 7 else 15

/-- Days to set up the committee of the workers before the consultation.
    [RDLEG:2015:2 art. 47] «será de cinco días desde la fecha de la referida comunicación, salvo que alguno de los centros de trabajo que vaya a estar afectado por el
    procedimiento no cuente con representantes legales de los trabajadores, en cuyo caso el plazo será de diez días» -/
def committeeDays (everyCentreHasRepresentatives : Bool) : Nat := if everyCentreHasRepresentatives then 5 else 10

/-- Last day to notify the decision after the last meeting; later the procedure lapses.
    [RDLEG:2015:2 art. 47] «Si en el plazo de quince días desde la fecha de la última reunión celebrada en el periodo de consultas, la empresa no hubiera comunicado a los
    representantes de los trabajadores y a la autoridad laboral su decisión sobre la suspensión de contratos o reducción temporal de jornada, se producirá la caducidad
    del procedimiento»
    Reading adopted: calendar days, since the text does not say working days. -/
def decisionBy (lastMeeting : Date) : Date := lastMeeting.addDays 15

/-- First day of effect of the decision. No approval of the authority is needed.
    [RDLEG:2015:2 art. 47] «La decisión empresarial surtirá efectos a partir de la fecha de su comunicación a la autoridad laboral, salvo que en ella se contemple una
    posterior.» -/
def effectiveFrom (notifiedToAuthority : Date) (laterDay : Option Date) : Date :=
  match laterDay with
  | none => notifiedToAuthority
  | some d => Date.max notifiedToAuthority d

/-- An extension of the lay-off, in days of the calendar: last day to notify the decision to the authority (reading adopted: from the end of the consultation), and
    first day of effect.
    [RDLEG:2015:2 art. 47] «la decisión empresarial será comunicada a la autoridad laboral en un plazo de siete días, surtiendo efectos desde el día siguiente a la
    finalización del periodo inicial de reducción de jornada o suspensión de la relación laboral» -/
def extensionNotifyBy (consultationEnded : Date) : Date := consultationEnded.addDays 7
def extensionEffectiveFrom (firstPeriodEnds : Date) : Date := firstPeriodEnds.addDays 1

theorem never_backdated (n : Date) (d : Option Date) : n ≤ effectiveFrom n d := by
  cases d
  · exact Date.le_refl _
  · exact Date.le_max_left _ _

/-- Majorities that make an agreement: of the representatives, who must stand for the majority of the workers of the centres concerned.
    [RDLEG:2015:2 art. 47] «Dicho acuerdo requerirá la conformidad de la mayoría de los representantes legales de los trabajadores o, en su caso, de la mayoría de miembros
    de la comisión representativa de las personas trabajadoras siempre que, en ambos casos, representen a la mayoría de las personas trabajadoras del centro o centros de
    trabajo afectados.» -/
def agreementReached (inFavour representatives workersRepresented workers : Nat) : Prop :=
  representatives < 2 * inFavour ∧ workers < 2 * workersRepresented

instance (a b c d : Nat) : Decidable (agreementReached a b c d) := inferInstanceAs (Decidable (_ ∧ _))

/-- Grounds on which a lay-off can be fought in court.
    [RDLEG:2015:2 art. 47] «Cuando el periodo de consultas finalice con acuerdo se presumirá que concurren las causas justificativas a que alude el apartado 1 y solo podrá
    ser impugnado ante la jurisdicción social por la existencia de fraude, dolo, coacción o abuso de derecho en su conclusión.» -/
inductive Ground where
  | causeMissing | fraudOrCoercion
  deriving DecidableEq, Repr

def canBeRaised (withAgreement : Bool) : Ground → Bool
  | .fraudOrCoercion => true
  | .causeMissing => !withAgreement

/-- Bounds of a reduction of hours, in per cent of the hours. Out of them the measure is no reduction under art. 47.
    [RDLEG:2015:2 art. 47] «La reducción de jornada podrá ser de entre un diez y un setenta por ciento y computarse sobre la base de la jornada diaria, semanal, mensual o
    anual.» Shorter hours come first where they can: «se priorizará la adopción de medidas de reducción de jornada frente a las de suspensión de contratos» -/
def reductionAllowed (percent : Nat) : Prop := 10 ≤ percent ∧ percent ≤ 70

instance (p : Nat) : Decidable (reductionAllowed p) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the firm may not do while the lay-off runs.
    [RDLEG:2015:2 art. 47] «Dentro del periodo de aplicación del expediente no podrán realizarse horas extraordinarias, establecerse nuevas externalizaciones de actividad ni
    concertarse nuevas contrataciones laborales. Esta prohibición no resultará de aplicación en el supuesto en que las personas en suspensión contractual o reducción de
    jornada que presten servicios en el centro de trabajo afectado por nuevas contrataciones o externalizaciones no puedan, por formación, capacitación u otras razones
    objetivas y justificadas, desarrollar las funciones encomendadas a aquellas, previa información al respecto por parte de la empresa a la representación legal de las
    personas trabajadoras.» The exception speaks only of hiring and outsourcing: overtime stays forbidden. -/
inductive Act where
  | overtime | outsourcing | hiring
  deriving DecidableEq, Repr

def allowedDuringLayoff (noLaidOffWorkerCanDoIt representativesInformed : Bool) : Act → Bool
  | .overtime => false
  | .outsourcing | .hiring => noLaidOffWorkerCanDoIt && representativesInformed

/-! ## Temporary force majeure (art. 47.5 and 47.6) -/

/-- Silence of the authority is consent. Its five days run from the request.
    [RDLEG:2015:2 art. 47] «deberá ser constatada por la autoridad laboral, cualquiera que sea el número de personas trabajadoras afectadas» «en el plazo de cinco días desde la
    solicitud» «Si no se emite resolución expresa en el plazo indicado, se entenderá autorizado el expediente de regulación temporal de empleo.»
    `answer`: the decision and its day, if any. -/
def forceMajeureAuthorized (p : Place) (requested today : Date) (answer : Option (Date × Bool)) : Option Bool :=
  let last := adminDaysExpiry p requested 5
  match answer with
  | some (day, yes) => if day ≤ last then some yes else some true
  | none => if last < today then some true else none

/-- A refusal that comes late does not count. -/
theorem late_refusal (p : Place) (r t day : Date) (h : ¬ day ≤ adminDaysExpiry p r 5) :
    forceMajeureAuthorized p r t (some (day, false)) = some true := by
  simp [forceMajeureAuthorized, h]

/-- First day of effect: the event itself. [RDLEG:2015:2 art. 47] «La resolución surtirá efectos desde la fecha del hecho causante de la fuerza mayor» Contrast
    `effectiveFrom`. An obstacle on the way to work counts only after the paid leave of four days, unless work at a distance is possible: «También estará determinada por el
    mantenimiento, transcurridos los cuatro días previstos en el artículo 37.3.g), de la imposibilidad de acceder al centro de trabajo o a las vías de circulación necesarias
    para acudir al mismo, salvo que sea posible el trabajo a distancia en los términos recogidos en dicho precepto.» -/
def roadBlockIsForceMajeure (daysPassed : Nat) (distanceWorkPossible : Bool) : Prop := 4 < daysPassed ∧ distanceWorkPossible = false

instance (a : Nat) (b : Bool) : Decidable (roadBlockIsForceMajeure a b) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The RED mechanism (art. 47 bis) -/

inductive Red where
  | cyclical | sectoral
  deriving DecidableEq, Repr

/-- Longest time in months. [RDLEG:2015:2 art. 47-bis] «con una duración máxima de un año» «con una duración máxima inicial de un año y la posibilidad de dos prórrogas de seis meses
    cada una» -/
def Red.maxMonths (extensions : Nat) : Red → Nat
  | .cyclical => 12
  | .sectoral => 12 + 6 * min extensions 2

theorem red_at_most_two_years (r : Red) (n : Nat) : r.maxMonths n ≤ 24 := by
  cases r <;> simp only [Red.maxMonths] <;> omega

/-- Last day of the decision of the authority; afterwards the measure counts as authorized. After an agreement it must be authorized.
    [RDLEG:2015:2 art. 47-bis] «en el plazo de siete días naturales a partir de la comunicación de la conclusión del periodo de consultas. Si transcurrido dicho plazo no hubiera recaído
    pronunciamiento expreso, se entenderá autorizada la medida» «Cuando el período de consultas concluya con acuerdo, la autoridad laboral autorizará la aplicación del mecanismo» -/
def redDecisionBy (p : Place) (consultationEndNotified : Date) : Date := adminExpiry p consultationEndNotified (.days 7)

/-! ## Worked cases -/

/-- Three years of service, two years of leave: granted, without the right to the old post. A second one three years later is refused, and so is one of three months. -/
theorem voluntary_leave_cases :
    (⟨⟨2023, 5, 2⟩, ⟨2026, 9, 1⟩, 24, none⟩ : VoluntaryRequest).mustBeGranted ∧
    ¬ (⟨⟨2015, 5, 2⟩, ⟨2026, 9, 1⟩, 24, some ⟨2023, 9, 1⟩⟩ : VoluntaryRequest).mustBeGranted ∧
    ¬ (⟨⟨2023, 5, 2⟩, ⟨2026, 9, 1⟩, 3, none⟩ : VoluntaryRequest).mustBeGranted ∧
    afterAbsence false .voluntary = some .priorityForVacancy ∧ afterAbsence false (.union false) = none := by decide

/-- A firm of 40 with two bad quarters may lay off, with consultations of at most seven days, and may not yet rely on the fall to dismiss. -/
theorem two_bad_quarters :
    let q : Quarters := [(euros 90, euros 100), (euros 80, euros 95), (euros 110, euros 100)]
    lastingFallForLayoff q ∧ ¬ lastingFallForDismissal q ∧ consultationDays 40 false = 7 ∧ consultationDays 50 false = 15 ∧
    reductionAllowed 70 ∧ ¬ reductionAllowed 80 := by decide

end SpanishLaw.Labour.Suspension
