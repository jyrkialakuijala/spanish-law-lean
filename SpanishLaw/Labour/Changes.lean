import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Days
import SpanishLaw.Labour.Severance
import SpanishLaw.Labour.Limitation

/-!
# Other duties, another place, other conditions, another employer

Functional and geographical mobility, substantial changes, transfer of the undertaking, and the right to training.

COVERS RDLEG:2015:2 23, 39, 40, 41, 44
COVERS L:2011:36 138
LEFT OUT RDLEG:2015:2 22, 24: how groups are set and promotions made; left to collective agreements
LEFT OUT RDLEG:2015:2 23: leave for examinations and adaptation of hours to courses
LEFT OUT RDLEG:2015:2 40: a spouse who follows, priority of the representatives to stay
LEFT OUT RDLEG:2015:2 41: who negotiates for the employees (art. 41.4); changing a collective agreement goes by art. 82.3
LEFT OUT RDLEG:2015:2 44: pension commitments, mandate of the representatives, contents of the information
LEFT OUT L:2011:36 138: conduct of the case, appeal and enforcement

Suspension and fewer hours for economic reasons (arts. 47 and 47 bis) are in the module Suspension.
-/

namespace SpanishLaw.Labour.Changes

open SpanishLaw.Core
open SpanishLaw.Labour

/-! ## Thresholds of a collective measure -/

/-- Number of employees from which a measure is collective, within ninety days. [RDLEG:2015:2 art. 41] «Diez trabajadores, en las empresas que ocupen
    menos de cien trabajadores.» «El diez por ciento del número de trabajadores de la empresa en aquellas que ocupen entre cien y trescientos
    trabajadores.» «Treinta trabajadores, en las empresas que ocupen más de trescientos trabajadores.» The figures of art. 40.2 and 51.1 are the
    same. Reading adopted: a tenth that is no whole number is reached by the next one. -/
def threshold (staff : Nat) : Nat := if staff < 100 then 10 else if staff ≤ 300 then (staff + 9) / 10 else 30

theorem threshold_mono (a b : Nat) (h : a ≤ b) : threshold a ≤ threshold b := by
  unfold threshold; repeat' split
  all_goals omega

/-- Where the three rules meet they agree: at one hundred and at three hundred. -/
theorem threshold_values : [9, 99, 100, 101, 250, 300, 301].map threshold = [10, 10, 10, 11, 25, 30, 30] := by decide

def collective (staff affected : Nat) : Bool := decide (threshold staff ≤ affected)

/-- FINDING: a firm of nine can change the conditions of its whole staff without any consultation: no measure on fewer than ten is collective by
    number. For a transfer the closing of the workplace is caught when it has more than five employees (art. 40.2); for a change of conditions no
    such rule is written. -/
theorem small_firms_never_collective (s a : Nat) (h : a ≤ s) (k : s < 10) : collective s a = false := by
  unfold collective threshold
  rw [ite_eq_left (by omega : s < 100)]
  exact decide_eq_false (by omega)

/-! ## Other duties -/

/-- Duties given to the employee, seen from his group. -/
inductive Duties where
  | ofTheGroup | higher | lower
  deriving DecidableEq, Repr

/-- Whether the employer may give them on his own. [RDLEG:2015:2 art. 39] «La movilidad funcional en la empresa se efectuará de acuerdo a las
    titulaciones académicas o profesionales precisas para ejercer la prestación laboral y con respeto a la dignidad del trabajador.» «solo será
    posible si existen, además, razones técnicas u organizativas que la justifiquen y por el tiempo imprescindible para su atención» -/
def dutiesAllowed (d : Duties) (qualificationHeld : Bool) (dignityKept reasonsAndNeededTime : Finding) : Option Bool :=
  if !qualificationHeld then some false
  else match d with
    | .ofTheGroup => dignityKept.decide true false
    | _ => match dignityKept, reasonsAndNeededTime with
      | .denied, _ | _, .denied => some false
      | .established, .established => some true
      | _, _ => none

/-- Pay due. [RDLEG:2015:2 art. 39] «El trabajador tendrá derecho a la retribución correspondiente a las funciones que efectivamente realice, salvo
    en los casos de encomienda de funciones inferiores, en los que mantendrá la retribución de origen.» Within the group too the pay is that of the
    duties done. Duties beyond this article need an agreement or the way of `Matter.duties`: [RDLEG:2015:2 art. 39] «requerirá el acuerdo de las
    partes o, en su defecto, el sometimiento a las reglas previstas para las modificaciones sustanciales de condiciones de trabajo». -/
def Duties.pay (d : Duties) (ownPay payOfDuties : NatCents) : NatCents :=
  match d with
  | .lower => ownPay
  | _ => payOfDuties

/-- The employee never loses, unless duties of the group or above it are paid less than his own. -/
theorem never_paid_less (d : Duties) (o p : NatCents) (h : d ≠ .lower → o ≤ p) : o ≤ d.pay o p := by
  cases d with
  | lower => exact Nat.le_refl _
  | _ => exact h (by simp)

/-- Whether the employee may claim the higher post, by months spent in its duties. [RDLEG:2015:2 art. 39] «En el caso de encomienda de funciones
    superiores a las del grupo profesional por un periodo superior a seis meses durante un año u ocho durante dos años, el trabajador podrá reclamar
    el ascenso, si a ello no obsta lo dispuesto en convenio colectivo o, en todo caso, la cobertura de la vacante correspondiente a las funciones por
    él realizadas conforme a las reglas en materia de ascensos aplicables en la empresa, sin perjuicio de reclamar la diferencia salarial
    correspondiente.» An agreement may set other periods for filling the vacancy. Where the agreement bars the promotion, the filling of the vacancy
    can still be asked for. -/
def mayClaimPost (monthsInYear monthsInTwoYears : Nat) : Bool := decide (6 < monthsInYear) || decide (8 < monthsInTwoYears)

/-- Dismissal for lack of ability in the new duties. [RDLEG:2015:2 art. 39] «No cabrá invocar como causa de despido objetivo la ineptitud sobrevenida
    o la falta de adaptación en los supuestos de realización de funciones distintas de las habituales como consecuencia de la movilidad funcional.» -/
def inabilityIsGround (inUnusualDuties : Bool) : Bool := !inUnusualDuties

/-- Hours of paid training a year. [RDLEG:2015:2 art. 23] «Los trabajadores con al menos un año de antigüedad en la empresa tienen derecho a un
    permiso retribuido de veinte horas anuales de formación profesional para el empleo, vinculada a la actividad de la empresa, acumulables por un
    periodo de hasta cinco años.» «Sin perjuicio de lo anterior, no podrá comprenderse en el derecho a que se refiere este apartado la formación que
    deba obligatoriamente impartir la empresa» `used`: hours taken in the last five years. The training needed for changes in the job is a duty of
    the firm: «sin perjuicio de la posibilidad de obtener a tal efecto los créditos destinados a la formación». -/
def trainingHours (yearsOfService used : Nat) : Nat := 20 * min 5 yearsOfService - used

/-! ## Another place -/

inductive Move where
  /-- To another workplace of the firm, with a change of residence. -/
  | transfer
  | temporary (days : Nat)
  deriving DecidableEq, Repr

/-- Whether a displacement counts as a transfer. `daysInThreeYears`: all displacements together. [RDLEG:2015:2 art. 40] «Los desplazamientos cuya
    duración en un periodo de tres años exceda de doce meses tendrán, a todos los efectos, el tratamiento previsto en esta ley para los traslados.»
    Reading adopted: twelve months of separate stays are 365 days. -/
def treatedAsTransfer (m : Move) (daysInThreeYears : Nat) : Bool := m = .transfer || decide (365 < daysInThreeYears)

/-- Last day for the notice of a transfer that takes effect on `effective`. [RDLEG:2015:2 art. 40] «La decisión de traslado deberá ser notificada por
    el empresario al trabajador, así como a sus representantes legales, con una antelación mínima de treinta días a la fecha de su efectividad.» -/
def transferNoticeBy (effective : Date) : Date := effective.addDays (-30)

/-- What the employee can choose after the notice of a transfer. -/
inductive Choice where
  | goWithCosts
  /-- Twenty days for each year, at most twelve monthly payments. -/
  | endWithCompensation
  /-- Go and challenge the decision in court. -/
  | goAndChallenge
  deriving DecidableEq, Repr

/-- Compensation for whoever ends the contract instead of moving. [RDLEG:2015:2 art. 40] «el trabajador tendrá derecho a optar entre el traslado,
    percibiendo una compensación por gastos, o la extinción de su contrato, percibiendo una indemnización de veinte días de salario por año de
    servicio, prorrateándose por meses los periodos de tiempo inferiores a un año y con un máximo de doce mensualidades» No fault or damage has to be
    shown, and an agreement with the representatives does not take the choice away: «se entenderá sin perjuicio del derecho de los trabajadores
    afectados al ejercicio de la opción». -/
def transferCompensation (annualPay : NatCents) (months : Nat) : NatCents := Severance.capped annualPay 20 months 12

/-- Whether these rules hold at all. [RDLEG:2015:2 art. 40] «trabajadores que no hayan sido contratados específicamente para prestar sus servicios en
    empresas con centros de trabajo móviles o itinerantes» «que exija cambios de residencia» -/
def transferRules (hiredForMobileWorkplaces changeOfResidence : Bool) : Bool := !hiredForMobileWorkplaces && changeOfResidence

/-- Whether consultations must come first. [RDLEG:2015:2 art. 40] «cuando afecte a la totalidad del centro de trabajo, siempre que este ocupe a más
    de cinco trabajadores, o cuando, sin afectar a la totalidad del centro de trabajo, en un periodo de noventa días comprenda a un número de
    trabajadores» at least that of `threshold`. -/
def transferConsultation (staff affected centreStaff : Nat) : Bool :=
  collective staff affected || (decide (centreStaff ≤ affected) && decide (5 < centreStaff))

/-- Notice and leave of a temporary displacement. [RDLEG:2015:2 art. 40] «no podrá ser inferior a cinco días laborables en el caso de desplazamientos
    de duración superior a tres meses; en este último supuesto, el trabajador tendrá derecho a un permiso de cuatro días laborables en su domicilio
    de origen por cada tres meses de desplazamiento, sin computar como tales los de viaje, cuyos gastos correrán a cargo del empresario» For shorter
    ones the notice must be sufficient, «con una antelación suficiente», without a figure: `none`. -/
def displacementNoticeWorkingDays (months : Nat) (moreThanThreeMonths : Bool) : Option Nat × Nat :=
  if moreThanThreeMonths then (some 5, 4 * (months / 3)) else (none, 0)

/-- What a victim of gender or sexual violence or of terrorism who has moved can choose once the first six to twelve months are over; the post left is
    kept until then. [RDLEG:2015:2 art. 40] «una duración inicial de entre seis y doce meses, durante los cuales la empresa tendrá la obligación de
    reservar el puesto de trabajo que anteriormente ocupaban las personas trabajadoras. Terminado este periodo, las personas trabajadoras podrán optar
    entre el regreso a su puesto de trabajo anterior o la continuidad en el nuevo, decayendo en este caso la obligación de reserva, o la extinción de
    su contrato, percibiendo una indemnización de veinte días de salario por año de servicio» with the ceiling of twelve monthly payments, so the sum
    is that of `transferCompensation`. The same holds for a disabled employee who moves to be near a treatment: «en los términos y condiciones
    establecidos en el apartado anterior». -/
inductive AfterProtectionMove where
  | returnToOldPost | stayWithoutReserve | endWithTwentyDays
  deriving DecidableEq, Repr

def protectionMoveMonthsOk (months : Nat) : Bool := decide (6 ≤ months) && decide (months ≤ 12)

/-! ## Substantial changes -/

/-- What is changed. [RDLEG:2015:2 art. 41] -/
inductive Matter where
  /-- [RDLEG:2015:2 art. 41] «Jornada de trabajo.» -/
  | hours
  /-- [RDLEG:2015:2 art. 41] «Horario y distribución del tiempo de trabajo.» -/
  | timetable
  /-- [RDLEG:2015:2 art. 41] «Régimen de trabajo a turnos.» -/
  | shifts
  /-- [RDLEG:2015:2 art. 41] «Sistema de remuneración y cuantía salarial.» -/
  | pay
  /-- [RDLEG:2015:2 art. 41] «Sistema de trabajo y rendimiento.» -/
  | methodAndOutput
  /-- [RDLEG:2015:2 art. 41] «Funciones, cuando excedan de los límites que para la movilidad funcional prevé el artículo 39.» -/
  | duties
  /-- The list gives examples. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the employee harmed by the change can leave with compensation. [RDLEG:2015:2 art. 41] «En los supuestos previstos en las letras a), b),
    c), d) y f) del apartado 1, si el trabajador resultase perjudicado por la modificación sustancial tendrá derecho a rescindir su contrato y
    percibir una indemnización de veinte días de salario por año de servicio prorrateándose por meses los periodos inferiores a un año y con un
    máximo de nueve meses.» -/
def Matter.letsLeave : Matter → Bool
  | .methodAndOutput | .other => false
  | _ => true

def changeCompensation (m : Matter) (harmed : Finding) (annualPay : NatCents) (months : Nat) : Option NatCents :=
  if m.letsLeave then harmed.decide (Severance.capped annualPay 20 months 9) 0 else some 0

/-- FINDING: of the six matters listed one gives no way out. Whoever is harmed by a new system of work and output cannot leave with twenty days for
    each year, though the change is as substantial as the others by the same list; he can only challenge it. -/
theorem one_matter_without_exit (h : Finding) (a : NatCents) (n : Nat) :
    changeCompensation .methodAndOutput h a n = some 0 ∧ ∀ m : Matter, m ≠ .methodAndOutput → m ≠ .other → m.letsLeave = true := by
  refine ⟨rfl, fun m h1 h2 => ?_⟩
  cases m <;> simp_all [Matter.letsLeave]

/-- Leaving because of a change is never worth more than leaving because of a transfer. -/
theorem change_below_transfer (a : NatCents) (n : Nat) : Severance.capped a 20 n 9 ≤ transferCompensation a n :=
  Severance.capped_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide)

/-- Whether an employer may make the change at all. [RDLEG:2015:2 art. 41] «cuando existan probadas razones económicas, técnicas, organizativas o de
    producción» Full time cannot be turned into part time this way (`PartTime`), nor work on site into work at a distance (`RemoteWork`). An
    agreement at the end of consultations makes the reasons presumed: «solo podrá ser impugnado ante la jurisdicción social por la existencia de
    fraude, dolo, coacción o abuso de derecho en su conclusión». `agreement`: `none` without one, else whether it is tainted in such a way. Of a
    transfer art. 40.2 does not say this, so there the reasons are looked at in spite of an agreement. Reading adopted: a tainted agreement brings
    the presumption down, and the reasons have to be proved. -/
def reasonsHold (transfer : Bool) (agreement : Option Finding) (reasons : Finding) : Option Bool :=
  match transfer, agreement with
  | true, _ | _, Option.none | _, some .established => reasons.decide true false
  | false, some .denied => some true
  | false, some .unassessed => if reasons = .established then some true else none

/-- With a sound agreement reasons that nobody has proved are enough for new hours, not for a move to another town. -/
theorem agreement_presumes_reasons :
    reasonsHold false (some .denied) .unassessed = some true ∧ reasonsHold true (some .denied) .unassessed = none := by decide

/-- Day of effect of a change of conditions. For a single employee, the first possible one: [RDLEG:2015:2 art. 41] «con una antelación mínima de
    quince días a la fecha de su efectividad» For a collective one, decided without agreement after the consultations, the last: «será notificada por
    el empresario a los trabajadores una vez finalizado el periodo de consultas sin acuerdo y surtirá efectos en el plazo de los siete días
    siguientes a su notificación». Reading adopted: the change may begin on any of the seven days, and has begun at the end of the seventh. For a
    change that was agreed no day is given by the article. -/
def effectiveFrom (isCollective : Bool) (notified : Date) : Date := notified.addDays (if isCollective then 7 else 15)

/-- FINDING: a change that touches one person has to be announced to him fifteen days before; one that touches a hundred takes effect within seven
    days of the notice, and no shortest time between the two is written. The consultations come before, but with the representatives. -/
theorem collective_notice_is_shorter (n : Date) (h : Modern n) : effectiveFrom true n < effectiveFrom false n :=
  addDays_lt_addDays n 7 15 h (by decide) (by decide)

/-- Last day to set up the committee of the employees, and longest consultation. [RDLEG:2015:2 art. 41] «El plazo máximo para la constitución de la
    comisión representativa será de siete días desde la fecha de la referida comunicación, salvo que alguno de los centros de trabajo que vaya a
    estar afectado por el procedimiento no cuente con representantes legales de los trabajadores, en cuyo caso el plazo será de quince días.» «Y ello
    salvo que los trabajadores de los centros que no cuenten con representantes legales opten» for a committee of their own. The same in arts. 40 and
    51. -/
def committeeBy (announced : Date) (everyCentreHasRepresentatives : Bool) : Date :=
  announced.addDays (if everyCentreHasRepresentatives then 7 else 15)

def consultationUntil (opened : Date) : Date := opened.addDays 15

/-- Whether small steps to escape the threshold are void. `steps`: employees touched in successive periods of ninety days, each below the threshold.
    [RDLEG:2015:2 art. 41] «en periodos sucesivos de noventa días en número inferior a los umbrales que establece el apartado 2 para las
    modificaciones colectivas, sin que concurran causas nuevas que justifiquen tal actuación, dichas nuevas modificaciones se considerarán efectuadas
    en fraude de ley y serán declaradas nulas y sin efecto» The new ones are void, not the first. -/
def newStepsVoid (toEscape newCauses : Finding) : Option Bool :=
  match toEscape, newCauses with
  | .denied, _ | _, .established => some false
  | .established, .denied => some true
  | _, _ => none

/-- What a court can say of a transfer or change, and what follows; `judgment` says when. [L:2011:36 art. 138] «La sentencia que declare justificada
    la decisión empresarial reconocerá el derecho del trabajador a extinguir el contrato de trabajo en los supuestos previstos en el apartado 1 del
    artículo 40 y en el apartado 3 del artículo 41 del Estatuto de los Trabajadores, concediéndole al efecto el plazo de quince días. La sentencia que
    declare injustificada la medida reconocerá el derecho del trabajador a ser repuesto en sus anteriores condiciones de trabajo, así como al abono de
    los daños y perjuicios» «Se declarará nula la decisión adoptada en fraude de Ley» «La demanda deberá presentarse en el plazo de caducidad de los
    veinte días hábiles siguientes a la notificación por escrito de la decisión» (`Limitation`). -/
inductive Judgment where
  | justified | unjustified | void
  deriving DecidableEq, Repr

/-- `consultationsEvaded`: fraud against the rules on consultations, small steps (`newStepsVoid`) included, which holds for transfers too.
    `discriminationOrRights`: a prohibited motive, a breach of fundamental rights, or a case in which a dismissal would be void.
    `reasons`: as `reasonsHold` finds them. [L:2011:36 art. 138] «eludiendo las normas relativas al periodo de consultas establecido en los artículos
    40.2, 41.4 y 47 del Estatuto de los Trabajadores, así como cuando tenga como móvil alguna de las causas de discriminación previstas en la
    Constitución y en la Ley, o se produzca con violación de derechos fundamentales y libertades públicas del trabajador, incluidos, en su caso, los
    demás supuestos que comportan la declaración de nulidad del despido» «según hayan quedado acreditadas o no, respecto de los trabajadores
    afectados, las razones invocadas por la empresa» What a notice given too late leads to is not said, and is not decided here. -/
def judgment (consultationsEvaded discriminationOrRights : Finding) (reasons : Option Bool) : Option Judgment :=
  match consultationsEvaded, discriminationOrRights with
  | .established, _ | _, .established => some .void
  | .denied, .denied => reasons.map fun r => if r then .justified else .unjustified
  | _, _ => none

/-- Whether the employee gets his old conditions back. -/
def Judgment.backToOldConditions : Judgment → Bool
  | .justified => false
  | _ => true

/-- Good reasons do not save a change made to escape the consultations. -/
theorem reasons_do_not_cure (f : Finding) (r : Option Bool) :
    judgment .established f r = some .void ∧ judgment .denied .denied (some true) = some .justified := ⟨by cases f <;> rfl, rfl⟩

/-- Last day to leave with compensation after a judgment that the measure was justified: losing the case does not lose the choice. The text does not
    say which days. Reading adopted: calendar days, the shorter and so the safer count for whoever has to act. -/
def Judgment.leaveBy (j : Judgment) (notified : Date) : Option Date :=
  match j with
  | .justified => some (civilExpiry notified (.days 15))
  | _ => none

/-! ## Another employer -/

/-- Whether the contracts pass to the new employer. [RDLEG:2015:2 art. 44] «El cambio de titularidad de una empresa, de un centro de trabajo o de una
    unidad productiva autónoma no extinguirá por sí mismo la relación laboral, quedando el nuevo empresario subrogado en los derechos y obligaciones
    laborales y de Seguridad Social del anterior» «cuando la transmisión afecte a una entidad económica que mantenga su identidad, entendida como un
    conjunto de medios organizados a fin de llevar a cabo una actividad económica, esencial o accesoria» No consent of the employee is asked. -/
def contractsPass (entityKeepsIdentity : Finding) : Option Bool := entityKeepsIdentity.decide true false

/-- Who answers for a debt. -/
inductive Debtor where
  | both | newOnly | none
  deriving DecidableEq, Repr

/-- Who can be asked on `today` for a labour debt that arose on `arose`. [RDLEG:2015:2 art. 44] «Sin perjuicio de lo establecido en la legislación de
    Seguridad Social, el cedente y el cesionario, en las transmisiones que tengan lugar por actos inter vivos, responderán solidariamente durante tres
    años de las obligaciones laborales nacidas con anterioridad a la transmisión y que no hubieran sido satisfechas.» «El cedente y el cesionario
    también responderán solidariamente de las obligaciones nacidas con posterioridad a la transmisión, cuando la cesión fuese declarada delito.» For
    the later ones no end of the time is set; for the earlier ones the three years stay. Readings adopted: after three years the new employer still
    answers, as successor in all duties, and the old one no more; the limitation of each claim is another matter (`Limitation`). -/
def debtor (betweenLiving crime : Bool) (transfer arose today : Date) : Debtor :=
  if ¬ arose < transfer then (if crime then .both else .newOnly)
  else if betweenLiving && decide (today ≤ transfer.addYears 3) then .both else .newOnly

/-- A crime binds the old employer for what arises later, and does not lengthen the three years for what was owed before. -/
theorem crime_and_older_debts :
    debtor true true ⟨2027, 3, 1⟩ ⟨2027, 6, 1⟩ ⟨2031, 1, 1⟩ = .both ∧ debtor true true ⟨2027, 3, 1⟩ ⟨2027, 2, 1⟩ ⟨2031, 1, 1⟩ = .newOnly := by decide

/-- The new employer answers in every case. -/
theorem new_employer_always_answers (a b : Bool) (x y z : Date) : debtor a b x y z ≠ .none := by
  unfold debtor; repeat' split
  all_goals simp

/-- Which collective agreement holds after the transfer. [RDLEG:2015:2 art. 44] «Salvo pacto en contrario, establecido mediante acuerdo de empresa
    entre el cesionario y los representantes de los trabajadores una vez consumada la sucesión» «seguirán rigiéndose por el convenio colectivo que en
    el momento de la transmisión fuere de aplicación en la empresa, centro de trabajo o unidad productiva autónoma transferida. Esta aplicación se
    mantendrá hasta la fecha de expiración del convenio colectivo de origen o hasta la entrada en vigor de otro convenio colectivo nuevo que resulte
    aplicable a la entidad económica transmitida» -/
def oldAgreementHolds (today expires : Date) (newAgreementFrom pactFrom : Option Date) : Bool :=
  decide (today ≤ expires) && (match newAgreementFrom with | some d => decide (today < d) | none => true) &&
    match pactFrom with | some d => decide (today < d) | none => true

/-- Told on 1 March 2027 of a transfer: it can take effect on the 31st. With 30 000 € a year and seven and a
    half years of service, leaving is worth 12 328,76 €, and 12 328,76 € after a change of timetable too, for neither ceiling is reached. -/
theorem transfer_example :
    transferNoticeBy ⟨2027, 3, 31⟩ = ⟨2027, 3, 1⟩ ∧ transferCompensation (euros 30000) 90 = 1232876 ∧
    changeCompensation .timetable .established (euros 30000) 90 = some 1232876 ∧
    changeCompensation .timetable .established (euros 30000) 240 = some (euros 22500) ∧
    transferCompensation (euros 30000) 240 = euros 30000 := by decide

end SpanishLaw.Labour.Changes
