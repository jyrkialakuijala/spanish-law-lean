import SpanishLaw.Core.Days

/-!
# Time limits for claims and for faults

Until when wages can be claimed, a dismissal or a change challenged, what the application for conciliation does to the twenty days, and until when
a fault can be punished.

COVERS RDLEG:2015:2 59, 60
COVERS L:2011:36 43, 64, 65, 103, 121
LEFT OUT L:2011:36 43: acts of violence against women, for which every day of the year counts, and days that the judge declares working days
LEFT OUT L:2011:36 64: cases of public bodies and of persons sued later (art. 64.2)
LEFT OUT L:2011:36 65: arbitration
LEFT OUT L:2011:36 103: urgent hearing when the employer has not deregistered the employee
LEFT OUT L:2011:36 121: burden of proof with a contract to promote permanent employment (art. 121.3)
LEFT OUT L:2011:36 138: everything but the reference to art. 59 of the Statute

Art. 59 has its present wording from 19 November 2026 (Real Decreto-ley 39/2026), with three years for equal pay and new numbers for the rest. The
consolidated text does not say which claims the new wording reaches. The amending act is not among the texts that can be checked here; read in the
gazette, its transitional rules do not speak of art. 59.
-/

namespace SpanishLaw.Labour.Limitation

open SpanishLaw.Core

/-! ## Wages and other claims -/

/-- What is claimed. -/
inductive Claim where
  /-- Pay, or a duty to be done once that cannot be done after the end. -/
  | payment
  /-- Unequal pay by discrimination. -/
  | payDiscrimination
  /-- Any other claim from the contract. -/
  | other
  deriving DecidableEq, Repr

/-- Last day before the claim is time-barred. `event`: the day on which the claim could first be made (payment), on which the discrimination ceased,
    or on which the contract ended (other). [RDLEG:2015:2 art. 59] «Las acciones derivadas del contrato de trabajo que no tengan señalado plazo
    especial prescribirán al año de su terminación.» «Si la acción se ejercita para exigir percepciones económicas o para el cumplimiento de
    obligaciones de tracto único, que no puedan tener lugar después de extinguido el contrato, el plazo de un año se computará desde el día en que la
    acción pudiera ejercitarse.» «Las acciones relativas a la vulneración del derecho a la igualdad y no discriminación en materia retributiva
    prescribirán a los tres años contados desde el momento en que cese la situación discriminatoria.» Interruptions apart. -/
def Claim.lastDay (c : Claim) (event : Date) : Date :=
  civilExpiry event (match c with | .payDiscrimination => .years 3 | _ => .years 1)

/-- Whether the three years hold. A claim that arose before 19 November 2026 and was not yet barred by the old year on that day is the doubt: `none`,
    as no text speaks of it. One already barred does not come back to life: [CC art. 2] «Las leyes no tendrán efecto retroactivo, si no dispusieren
    lo contrario.» -/
def threeYearRule (discriminationCeased : Date) : Option Bool :=
  if (Date.mk 2026 11 19) ≤ discriminationCeased then some true
  else if discriminationCeased.addYears 1 < ⟨2026, 11, 19⟩ then some false else none

/-! ## Twenty days for a dismissal or a change -/

/-- Working days for these claims at the seat of the court: also those of August and of the turn of the year. [L:2011:36 art. 43] «Los días del mes
    de agosto y los días que median entre el 24 de diciembre y el 6 de enero del año siguiente, ambos inclusive, serán inhábiles, salvo en las
    modalidades procesales de despido, extinción del contrato de trabajo de los artículos 50, 51 y 52 del texto refundido de la Ley del Estatuto de
    los Trabajadores, movilidad geográfica, modificación sustancial de las condiciones de trabajo, suspensión del contrato y reducción de jornada por
    causas económicas, técnicas, organizativas o de producción o derivadas de fuerza mayor» [L:2011:36 art. 103] «no se computarán los sábados,
    domingos y los festivos en la sede del órgano jurisdiccional» -/
def working (p : Place) (d : Date) : Bool := p.courtDay true d

/-- Last of the twenty days without conciliation. `event`: the day of the dismissal, or of the notice of the change. [RDLEG:2015:2 art. 59] «El
    ejercicio de la acción contra el despido o resolución de contratos temporales caducará a los veinte días siguientes de aquel en que se hubiera
    producido. Los días serán hábiles y el plazo de caducidad a todos los efectos.» «Lo previsto en el apartado anterior será de aplicación a las
    acciones contra las decisiones empresariales en materia de movilidad geográfica y modificación sustancial de condiciones de trabajo. El plazo se
    computará desde el día siguiente a la fecha de notificación de la decisión empresarial, tras la finalización, en su caso, del periodo de
    consultas.» -/
def twentyDays (p : Place) (event : Date) : Date := courtDaysExpiry p true event 20

/-- Kinds of case, as far as conciliation matters. -/
inductive Case where
  | dismissal
  /-- Rescission of art. 50, wages, sanctions. -/
  | other
  /-- Transfer, substantial change, suspension or fewer hours for economic and like reasons, holidays, care, remote work, fundamental rights. -/
  | exempt
  /-- Collective dismissal challenged by the representatives. -/
  | collectiveDismissal
  deriving DecidableEq, Repr

/-- Whether an attempt at conciliation is required before the action. [L:2011:36 art. 64] «Se exceptúan del requisito del intento de conciliación o,
    en su caso, de mediación los procesos que exijan el agotamiento de la vía administrativa, en su caso, los que versen sobre Seguridad Social, los
    relativos a la impugnación del despido colectivo por los representantes de los trabajadores, disfrute de vacaciones y a materia electoral,
    movilidad geográfica, modificación sustancial de las condiciones de trabajo, suspensión del contrato y reducción de jornada por causas
    económicas, técnicas, organizativas o de producción o derivadas de fuerza mayor» «aun estando exceptuado el proceso del referido requisito» a
    voluntary attempt by both parties still stops the time. -/
def Case.needsConciliation : Case → Bool
  | .dismissal | .other => true
  | _ => false

/-- Working days strictly between two days. -/
def workingBetween (p : Place) (a b : Date) : Nat :=
  ((List.range ((a.daysBetween b).toNat - 1)).filter (fun i : Nat => working p (a.addDays (i + 1)))).length

/-- Day after which the time runs again. [L:2011:36 art. 65] «La presentación de la solicitud de conciliación o de mediación interrumpirá la
    prescripción o suspenderá la caducidad de acciones desde la fecha de dicha presentación, reiniciándose o reanudándose respectivamente el cómputo
    de los plazos al día siguiente de intentada la conciliación o mediación o transcurridos quince días hábiles desde su presentación sin que se haya
    celebrado.» -/
def stopEnds (p : Place) (filed : Date) (attempted : Option Date) : Date :=
  let fifteenth := courtDaysExpiry p true filed 15
  match attempted with
  | some d => d.min fifteenth
  | none => fifteenth

/-- Last day to sue after an application for conciliation, by the act on the labour courts: the time stands still and then goes on with the days that
    were left. The day of the application is not used up. An application after the twenty days saves nothing. An application between the notice and
    the end of the contract (art. 121.1) uses up no day, and the twenty days never begin before the end: `Date.max`. -/
def sueBy (p : Place) (event filed : Date) (attempted : Option Date) : Date :=
  if twentyDays p event < filed then twentyDays p event
  else
    let left := 20 - workingBetween p event filed
    courtDaysExpiry p true ((stopEnds p filed attempted).max event) left

/-- The same day if the time began anew. [RDLEG:2015:2 art. 59] «El plazo de caducidad quedará interrumpido por la presentación de la solicitud de
    conciliación ante el órgano público de mediación, arbitraje y conciliación competente.» -/
def sueByIfInterrupted (p : Place) (event filed : Date) (attempted : Option Date) : Date :=
  if twentyDays p event < filed then twentyDays p event else twentyDays p ((stopEnds p filed attempted).max event)

/-- FINDING: two acts give the application for conciliation two effects. The Statute says that the twenty days are interrupted, the act on the labour
    courts that a time limit of this kind is suspended while a prescription is interrupted. A dismissal of 1 March 2027, an application on the 15th
    and an attempt on the 24th: with nine days used, the last day is 9 April if the rest runs on and 22 April if all begins anew. `sueBy` follows the
    act on the courts, which speaks to the point and gives the safer day. -/
theorem suspended_or_interrupted :
    sueBy .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 15⟩ (some ⟨2027, 3, 24⟩) = ⟨2027, 4, 9⟩ ∧
    sueByIfInterrupted .plain ⟨2027, 3, 1⟩ ⟨2027, 3, 15⟩ (some ⟨2027, 3, 24⟩) = ⟨2027, 4, 22⟩ := by decide +kernel

/-- First day and last day to challenge an objective dismissal told on `told` that ends the contract on `ends`: the employee may sue at once and need
    not wait, and the twenty days run only from the end. [L:2011:36 art. 121] «será de veinte días, que en todo caso comenzará a contarse a partir
    del día siguiente a la fecha de extinción del contrato de trabajo. El trabajador podrá anticipar el ejercicio de su acción a partir del momento
    en que reciba la comunicación empresarial de preaviso.» Taking the money is no consent: «no enervan el ejercicio de la acción ni suponen
    conformidad con la decisión empresarial». -/
def objectiveChallenge (p : Place) (told ends : Date) : Date × Date := (told, twentyDays p ends)

/-- Told on 1 February 2027 of an end on 1 March, applied for conciliation on 3 February, attempted on the 10th: the twenty days are whole. -/
theorem early_application_costs_nothing :
    sueBy .plain ⟨2027, 3, 1⟩ ⟨2027, 2, 3⟩ (some ⟨2027, 2, 10⟩) = (objectiveChallenge .plain ⟨2027, 2, 1⟩ ⟨2027, 3, 1⟩).2 := by decide +kernel

/-- Day from which the attempt counts as made though nobody was called to it, so that the claim can be brought. [L:2011:36 art. 65] «En todo caso,
    transcurrido el plazo de treinta días hábiles sin haberse celebrado el acto de conciliación o sin haberse iniciado mediación o alcanzado acuerdo
    en la misma se tendrá por terminado el procedimiento y cumplido el trámite.» The time to sue runs again much sooner, after fifteen working days
    (`stopEnds`): who waits for the thirty may be late. Reading adopted: working days as those of the claim itself. -/
def attemptCountsAsMade (p : Place) (filed : Date) : Date := (courtDaysExpiry p true filed 30).addDays 1

/-- FINDING: the act on the labour courts still points to the old number of the rule on transfers and changes: it sends to paragraph 4 of art. 59,
    which since 19 November 2026 speaks of dismissals; the rule is now in paragraph 5. The result is the same twenty working days from the notice in
    writing. [L:2011:36 art. 138] «en el plazo de caducidad de los veinte días hábiles siguientes a la notificación por escrito de la decisión a los
    trabajadores o a sus representantes, conforme a lo dispuesto en el apartado 4 del artículo 59 del Estatuto de los Trabajadores» Without a notice
    in writing the twenty days do not begin: `none`; the prescription of a year still runs. -/
def challengeChangeBy (p : Place) (writtenNotice : Option Date) : Option Date := writtenNotice.map (twentyDays p)

theorem no_written_notice_no_term (p : Place) : challengeChangeBy p none = none := rfl

/-- The twenty days never end before the event. -/
theorem not_before_event (p : Place) (d : Date) (h : Modern d) : d ≤ twentyDays p d := (countDays_bounds _ _ _ d h).1

/-- A dismissal of 24 July 2026 must be challenged by 21 August: August counts. One of 21 December 2026 by 20 January 2027, with 25 December and 1
    January off; where 6 January is a holiday too, one day later. -/
theorem dismissal_example : twentyDays .plain ⟨2026, 7, 24⟩ = ⟨2026, 8, 21⟩ ∧ twentyDays .plain ⟨2026, 12, 21⟩ = ⟨2027, 1, 20⟩ := by decide

/-- Whoever sued the wrong person counts anew. [L:2011:36 art. 103] «el trabajador podrá promover nueva demanda contra éste, o ampliar la demanda si
    no se hubiera celebrado el juicio, sin que comience el cómputo del plazo de caducidad hasta el momento en que conste quién sea el empresario»
    «sin perjuicio de lo previsto en el artículo 120 y de las consecuencias sustantivas de cada tipo de extinción contractual» -/
def againstTrueEmployerBy (p : Place) (employerKnown : Date) : Date := twentyDays p employerKnown

/-! ## Faults of the employee -/

inductive Gravity where
  | slight | serious | verySerious
  deriving DecidableEq, Repr

def Gravity.days : Gravity → Nat
  | .slight => 10
  | .serious => 20
  | .verySerious => 60

/-- Last day to punish a fault. [RDLEG:2015:2 art. 60] «las faltas leves prescribirán a los diez días; las graves, a los veinte días, y las muy
    graves, a los sesenta días a partir de la fecha en que la empresa tuvo conocimiento de su comisión y, en todo caso, a los seis meses de haberse
    cometido» Reading adopted: calendar days, as in every civil term. The article does not say what interrupts them. For the employer's own breaches
    another act holds. -/
def Gravity.punishBy (g : Gravity) (committed known : Date) : Date :=
  (civilExpiry known (.days g.days)).min (civilExpiry committed (.months 6))

/-- A graver fault can always be punished at least as long. -/
theorem graver_longer (c k : Date) (h : Modern k) :
    Gravity.slight.punishBy c k ≤ Gravity.serious.punishBy c k ∧ Gravity.serious.punishBy c k ≤ Gravity.verySerious.punishBy c k := by
  have mono : ∀ a b x : Date, a ≤ b → a.min x ≤ b.min x := by
    intro a b x hab
    unfold Date.min
    split <;> split
    · exact hab
    · rename_i h1 h2; exact h1
    · rename_i h1 h2; exact absurd (Int.le_trans hab h2) h1
    · exact Int.le_refl _
  exact ⟨mono _ _ _ (addDays_le_addDays k 10 20 h (by decide) (by decide)), mono _ _ _ (addDays_le_addDays k 20 60 h (by decide) (by decide))⟩

/-- A theft of 1 February 2027 found out on 15 July: by the sixty days it could be punished until 13 September, by the six months only until 1
    August. -/
theorem fault_example :
    Gravity.verySerious.punishBy ⟨2027, 2, 1⟩ ⟨2027, 7, 15⟩ = ⟨2027, 8, 1⟩ ∧
    Gravity.slight.punishBy ⟨2027, 2, 1⟩ ⟨2027, 2, 5⟩ = ⟨2027, 2, 15⟩ := by decide

/-- Wages due on 31 January 2026 can be claimed until 31 January 2027, though the contract goes on. -/
theorem wages_example :
    Claim.payment.lastDay ⟨2026, 1, 31⟩ = ⟨2027, 1, 31⟩ ∧ Claim.payDiscrimination.lastDay ⟨2027, 1, 31⟩ = ⟨2030, 1, 31⟩ := by decide

end SpanishLaw.Labour.Limitation
