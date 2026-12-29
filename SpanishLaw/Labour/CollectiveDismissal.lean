import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Days
import SpanishLaw.Labour.Changes
import SpanishLaw.Labour.Limitation

/-!
# Collective dismissal

When dismissals for economic and like reasons are collective, the calendar of the consultations, force majeure, challenge by the
representatives and by each employee.

COVERS RDLEG:2015:2 51
COVERS L:2011:36 124
COVERS RD:2012:1483 1-7, 9, 12-14, 28, 30, 33
LEFT OUT RDLEG:2015:2 51: contents of the notice and of the report, inspection, mediation, special agreement for those of 55 or more
LEFT OUT RDLEG:2015:2 51: contribution to the Treasury for those of 50 or more
LEFT OUT L:2011:36 124: conduct of the case, action of the labour authority
LEFT OUT RD:2012:1483 6: what the labour authority does with the papers
LEFT OUT RD:2012:1483 7: minutes of the meetings
LEFT OUT RD:2012:1483 9: contents of the outplacement plan
LEFT OUT RD:2012:1483 28: mediation or arbitration in place of the consultations
LEFT OUT RD:2012:1483 33: conduct of the case of force majeure before the authority, and appeal

Of the regulation (RD:2012:1483) the social measures of art. 8, the acts of the authority and the inspection (arts. 10, 11), suspensions and shorter
hours (arts. 16 to 24) and dismissals in the public sector (arts. 34 to 48) are not treated; in the public sector the causes are others.

The sum for each employee is that of an objective dismissal (`Dismissal.objectiveCompensation`), unless more was agreed.
-/

namespace SpanishLaw.Labour.CollectiveDismissal

open SpanishLaw.Core
open SpanishLaw.Labour

/-! ## When it is collective -/

/-- Ends of contracts within ninety days in one firm. -/
structure Ends where
  /-- [RD:2012:1483 art. 1] «la totalidad de los trabajadores que presten servicios en la misma en el día en que se inicie el procedimiento,
      cualquiera que sea la modalidad contractual utilizada» -/
  staff : Nat
  /-- For economic, technical, organizational or production causes. -/
  economic : Nat
  /-- Others on the employer's initiative and not for a reason in the person of the employee. The end of a fixed term is not one. -/
  otherByEmployer : Nat
  /-- The firm ends all its activity for those causes. -/
  totalClosure : Bool
  deriving DecidableEq, Repr

/-- Ends that count. [RDLEG:2015:2 art. 51] «se tendrán en cuenta asimismo cualesquiera otras producidas en el periodo de referencia por iniciativa
    del empresario en virtud de otros motivos no inherentes a la persona del trabajador distintos de los previstos en el artículo 49.1.c), siempre
    que su número sea, al menos, de cinco» -/
def Ends.counted (e : Ends) : Nat := e.economic + if 5 ≤ e.otherByEmployer then e.otherByEmployer else 0

/-- [RDLEG:2015:2 art. 51] «cuando, en un periodo de noventa días, la extinción afecte al menos a: a) Diez trabajadores, en las empresas que ocupen
    menos de cien trabajadores. b) El diez por ciento del número de trabajadores de la empresa en aquellas que ocupen entre cien y trescientos
    trabajadores. c) Treinta trabajadores en las empresas que ocupen más de trescientos trabajadores.» «la extinción de los contratos de trabajo que
    afecten a la totalidad de la plantilla de la empresa, siempre que el número de trabajadores afectados sea superior a cinco, cuando aquel se
    produzca como consecuencia de la cesación total de su actividad empresarial» The text counts by the firm. The end of the company as a legal
    person goes the same way: [RD:2012:1483 art. 30] «se regirá por el procedimiento establecido en el capítulo I del Título I de este
    Reglamento». -/
def Ends.isCollective (e : Ends) : Bool :=
  Changes.collective e.staff e.counted || (e.totalClosure && decide (e.staff ≤ e.economic) && decide (5 < e.economic))

/-- One more dismissal never takes the procedure away. -/
theorem more_ends_stay_collective (e : Ends) (h : e.isCollective = true) : ({ e with economic := e.economic + 1 } : Ends).isCollective = true := by
  simp only [Ends.isCollective, Ends.counted, Changes.collective, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl (Nat.le_trans (of_decide_eq_true h) (Nat.add_le_add_right (Nat.le_succ _) _))
  · exact Or.inr ⟨⟨h1, by omega⟩, by omega⟩

/-- FINDING: four further ends are not counted and five are counted in full, so one end can add five to the sum. A firm of eighty with five
    dismissals for economic causes and four other ends stands at five, with a fifth other end at ten, and must consult. -/
theorem fifth_end_counts_five :
    (Ends.mk 80 5 4 false).counted = 5 ∧ (Ends.mk 80 5 4 false).isCollective = false ∧
    (Ends.mk 80 5 5 false).counted = 10 ∧ (Ends.mk 80 5 5 false).isCollective = true := by decide

/-- Whole staff of a small firm: six are collective, five are not. -/
theorem closure_of_small_firm : (Ends.mk 6 6 0 true).isCollective = true ∧ (Ends.mk 5 5 0 true).isCollective = false := by decide

/-- Whether economic causes are taken as given from the sales. The list has the consecutive quarters before the opening of the consultations, the
    latest first: ordinary income or sales of the quarter, and of the same quarter a year earlier. [RDLEG:2015:2 art. 51] «En todo caso, se
    entenderá que la disminución es persistente si durante tres trimestres consecutivos el nivel de ingresos ordinarios o ventas de cada trimestre es
    inferior al registrado en el mismo trimestre del año anterior.» Which three is said by the regulation: [RD:2012:1483 art. 4] «los tres trimestres
    consecutivos inmediatamente anteriores a la fecha de la comunicación de inicio del procedimiento de despido colectivo» Losses, actual or
    expected, and other signs are for the court: `otherwise`. (For a suspension two quarters are enough, art. 47.) -/
def persistentFall : List (NatCents × NatCents) → Bool
  | (a, a') :: (b, b') :: (c, c') :: _ => decide (a < a') && decide (b < b') && decide (c < c')
  | _ => false

def economicCause (quarters : List (NatCents × NatCents)) (otherwise : Finding) : Option Bool :=
  if persistentFall quarters then some true else otherwise.decide true false

/-- A good quarter among the last three breaks the fall, one before them does not; three bad ones followed by a good one are past. -/
theorem interrupted_fall : persistentFall [(90, 100), (90, 100), (101, 100), (90, 100), (90, 100)] = false ∧
    persistentFall [(90, 100), (99, 100), (1, 100), (101, 100)] = true ∧
    persistentFall [(101, 100), (90, 100), (99, 100), (1, 100)] = false := by decide

/-! ## Papers -/

/-- Cause named in the notice. -/
inductive Cause where
  | lossesOfPastYears
  | expectedLosses
  | fallInSales
  | technicalOrganizationalProduction
  deriving DecidableEq, Repr

/-- Papers given to the representatives when the consultations are opened. -/
structure Papers where
  /-- Causes, numbers and grades of those affected and of the staff, period, copy of the first announcement, members of the committee, and
      [RD:2012:1483 art. 3] «Criterios tenidos en cuenta para la designación de los trabajadores afectados por los despidos.» -/
  noticeComplete : Bool
  /-- Memorandum that explains the causes. -/
  memorandum : Bool
  /-- Accounts of the last two complete years and provisional ones to the opening, audited or with a declaration that no audit is owed. -/
  accountsOfTwoYears : Bool
  /-- Criteria of the estimate and technical report on the size of the losses and on whether they last. -/
  reportOnExpectedLosses : Bool
  /-- Tax or accounting papers on the three quarters and those of the year before. -/
  quarterlySales : Bool
  /-- Technical reports on the technical, organizational or production causes. -/
  technicalReports : Bool
  /-- Accounts of the group, or true if none are owed by art. 4.5 of the regulation. -/
  groupAccounts : Bool
  /-- Outplacement plan, or true if none is owed (`outplacementMonths`). -/
  outplacementPlan : Bool
  deriving DecidableEq, Repr

/-- Whether all prescribed papers were given. [RD:2012:1483 art. 2] «con el contenido especificado en el artículo 3, a la que deberá acompañarse,
    según la causa alegada, la documentación establecida en los artículos 4 y 5» [RD:2012:1483 art. 4] «deberá aportar las cuentas anuales de los dos
    últimos ejercicios económicos completos» «así como las cuentas provisionales al inicio del procedimiento» «deberá presentar un informe técnico
    sobre el volumen y el carácter permanente o transitorio de esa previsión de pérdidas» [RD:2012:1483 art. 5] «El empresario deberá aportar los
    informes técnicos que acrediten, en su caso, la concurrencia de las causas técnicas» [RD:2012:1483 art. 9] «deberán incluir en todo caso en la
    documentación que acompaña la comunicación al inicio del procedimiento, un plan de recolocación externa» -/
def Papers.complete (d : Papers) (c : Cause) : Bool :=
  d.noticeComplete && d.memorandum && d.outplacementPlan && match c with
    | .lossesOfPastYears => d.accountsOfTwoYears && d.groupAccounts
    | .expectedLosses => d.accountsOfTwoYears && d.groupAccounts && d.reportOnExpectedLosses
    | .fallInSales => d.accountsOfTwoYears && d.groupAccounts && d.quarterlySales
    | .technicalOrganizationalProduction => d.technicalReports

/-! ## Calendar -/

/-- Longest consultation. [RDLEG:2015:2 art. 51] «una duración no superior a treinta días naturales, o de quince en el caso de empresas de menos de
    cincuenta trabajadores» The committee is formed before, within the time of `Changes.committeeBy`. -/
def consultationDays (staff : Nat) : Nat := if staff < 50 then 15 else 30

/-- Whether every gap between two consecutive days lies between `lo` and `hi`. -/
def gapsWithin (lo hi : Int) : List Date → Bool
  | a :: b :: rest => decide (lo ≤ a.daysBetween b) && decide (a.daysBetween b ≤ hi) && gapsWithin lo hi (b :: rest)
  | _ => true

/-- Whether the meetings, in order of time, keep the calendar. `otherwiseAgreed`: the parties settled another number or other intervals.
    `endedTogether`: by agreement on the dismissal, or by common consent that none can be reached. [RD:2012:1483 art. 7] «en un plazo no inferior a
    tres días desde la fecha de la entrega de la comunicación» «al menos, dos reuniones, separadas por un intervalo no superior a seis días naturales,
    ni inferior a tres días naturales» «al menos, tres reuniones, separadas por un intervalo no superior a nueve días naturales ni inferior a cuatro
    días naturales» «las partes podrán acordar de otra forma el número de reuniones e intervalos entre las mismas» «el periodo de consultas podrá
    darse por finalizado en todo caso cuando las partes alcancen un acuerdo». Readings adopted: calendar days for the first meeting too; an early end
    excuses the missing meetings, not the intervals of those held. The act makes a dismissal void if the consultations were not held; whether a fault
    in this calendar amounts to that it does not say. -/
def meetingsInOrder (staff : Nat) (delivered : Date) (meetings : List Date) (otherwiseAgreed endedTogether : Bool) : Bool :=
  let small := decide (staff < 50)
  match meetings with
  | [] => false
  | first :: _ => meetings.all (fun d => decide (delivered ≤ d) && decide (d ≤ delivered.addDays (consultationDays staff))) &&
      (otherwiseAgreed ||
        (decide (delivered.addDays 3 ≤ first) && (endedTogether || decide ((if small then 2 else 3) ≤ meetings.length)) &&
          gapsWithin (if small then 3 else 4) (if small then 6 else 9) meetings))

/-- Thirty employees, papers given on 1 February 2027: meetings on the 4th and the 10th do; on the 4th and the 12th they lie too far apart. For sixty
    employees two meetings are too few, unless both sides end the consultations. -/
theorem meetings_example :
    meetingsInOrder 30 ⟨2027, 2, 1⟩ [⟨2027, 2, 4⟩, ⟨2027, 2, 10⟩] false false = true ∧
    meetingsInOrder 30 ⟨2027, 2, 1⟩ [⟨2027, 2, 4⟩, ⟨2027, 2, 12⟩] false false = false ∧
    meetingsInOrder 60 ⟨2027, 2, 1⟩ [⟨2027, 2, 4⟩, ⟨2027, 2, 10⟩] false false = false ∧
    meetingsInOrder 60 ⟨2027, 2, 1⟩ [⟨2027, 2, 4⟩, ⟨2027, 2, 10⟩] false true = true := by decide

/-- Whether the consultations ended in an agreement. `membersFor`: members of the committee who agree, of `members`; `employeesOfThem`: employees of
    the workplaces concerned whom those represent, of `employees`. Both majorities are needed. [RD:2012:1483 art. 28] «la conformidad de la mayoría
    de los miembros de la comisión negociadora que, en su conjunto, representen a la mayoría de los trabajadores del centro o centros de trabajo
    afectados» -/
def agreementReached (membersFor members employeesOfThem employees : Nat) : Bool :=
  decide (members < 2 * membersFor) && decide (employees < 2 * employeesOfThem)

/-- First day on which a dismissal can take effect with the notice kept. `opened`: day on which the labour authority was told of the opening.
    [RDLEG:2015:2 art. 51] «En todo caso, deberán haber transcurrido como mínimo treinta días entre la fecha de la comunicación de la apertura del
    periodo de consultas a la autoridad laboral y la fecha de efectos del despido.» Each employee is told with the form of an objective dismissal,
    «conforme a lo establecido en el artículo 53.1»: fifteen days before, once there is agreement or a decision. A notice cut short is paid
    (`Dismissal.missingNoticePay`), the thirty days cannot be bought off. Reading adopted: the thirtieth day after the opening is the first possible
    one. -/
def earliestEffect (opened individuallyTold : Date) : Date := (opened.addDays 30).max (individuallyTold.addDays 15)

/-- Last day to tell the decision; afterwards the procedure lapses. [RDLEG:2015:2 art. 51] «Si en el plazo de quince días desde la fecha de la última
    reunión celebrada en el periodo de consultas, el empresario no hubiera comunicado a los representantes de los trabajadores y a la autoridad
    laboral su decisión sobre el despido colectivo, se producirá la caducidad del procedimiento de despido colectivo» Reading adopted: calendar days.
    -/
def decisionBy (lastMeeting : Date) : Date := lastMeeting.addDays 15

/-- Whether the employer may tell the employees one by one. `decisionTold`: day on which the representatives and the authority were told of the
    decision. After the lapse nobody can be dismissed on this procedure, though a new one can be begun: [RD:2012:1483 art. 12] «lo que impedirá al
    empresario proceder conforme a lo señalado en el artículo 14, sin perjuicio, en su caso, de la posibilidad de iniciar un nuevo procedimiento».
    [RD:2012:1483 art. 14] «Tras la comunicación de la decisión empresarial de despido colectivo a que se refiere el artículo 12, el empresario podrá
    comenzar a notificar los despidos de manera individual a los trabajadores afectados» -/
def mayTellEmployees (lastMeeting : Date) (decisionTold : Option Date) (today : Date) : Bool :=
  match decisionTold with
  | some d => decide (d ≤ decisionBy lastMeeting) && decide (d ≤ today)
  | none => false

theorem decision_too_late : mayTellEmployees ⟨2027, 3, 2⟩ (some ⟨2027, 3, 17⟩) ⟨2027, 3, 18⟩ = true ∧
    mayTellEmployees ⟨2027, 3, 2⟩ (some ⟨2027, 3, 18⟩) ⟨2027, 3, 18⟩ = false := by decide

/-- In a small firm the consultation takes half the time, but nobody leaves sooner: the thirty days hold for all. -/
theorem small_firm_waits_too (opened told : Date) : opened.addDays 30 ≤ earliestEffect opened told := by
  unfold earliestEffect Date.max
  split
  · rename_i h; exact h
  · exact Int.le_refl _

/-- Share of the staff over which the sale of the firm's goods must be told to the representatives. [RDLEG:2015:2 art. 51] «Cuando la extinción
    afectase a más del cincuenta por ciento de los trabajadores, se dará cuenta por el empresario de la venta de los bienes de la empresa, excepto de
    aquellos que constituyen el tráfico normal de la misma» -/
def salesReported (staff affected : Nat) : Bool := decide (staff < 2 * affected)

/-- Least months of the outplacement plan, if one is owed. [RDLEG:2015:2 art. 51] «La empresa que lleve a cabo un despido colectivo que afecte a más
    de cincuenta trabajadores deberá ofrecer a los trabajadores afectados un plan de recolocación externa a través de empresas de recolocación
    autorizadas. Dicho plan, diseñado para un periodo mínimo de seis meses» «En todo caso, lo anterior no será de aplicación en las empresas que se
    hubieran sometido a un procedimiento concursal.» The employees never pay for it. `endedBefore`: ends on the initiative of the firm or of its
    group, for reasons not in the person of the employee, in the ninety days before the opening, [RD:2012:1483 art. 9] «dentro de los noventa días
    inmediatamente anteriores al inicio del despido colectivo»; they are counted from the first one, without the five of `Ends.counted`. -/
def outplacementMonths (affected endedBefore : Nat) (insolvencyProceedings : Bool) : Option Nat :=
  if 50 < affected + endedBefore ∧ insolvencyProceedings = false then some 6 else none

theorem earlier_ends_bring_the_plan : outplacementMonths 48 0 false = none ∧ outplacementMonths 48 3 false = some 6 := by decide

/-- Force majeure: found by the authority within five days whatever the number of employees; the employer then decides, back to the day of the event.
    [RDLEG:2015:2 art. 51] «cualquiera que sea el número de los trabajadores afectados» «que surtirá efectos desde la fecha del hecho causante de la
    fuerza mayor» The guarantee fund may bear the compensation, «sin perjuicio del derecho de este a resarcirse del empresario». `none` if the
    authority did not find it; then the ordinary way is open: [RD:2012:1483 art. 33] «se podrá iniciar el oportuno procedimiento de despido
    colectivo». What five days of silence mean is not said in either text. -/
def forceMajeureEffect (foundByAuthority : Bool) (event : Date) : Option Date := if foundByAuthority then some event else none

/-! ## Challenge -/

/-- Last day for the representatives. [L:2011:36 art. 124] «La demanda deberá presentarse en el plazo de caducidad de veinte días desde la fecha del
    acuerdo alcanzado en el período de consultas o de la notificación a los representantes de los trabajadores de la decisión empresarial de despido
    colectivo.» No conciliation first. -/
def representativesBy (p : Place) (agreedOrTold : Date) : Date := courtDaysExpiry p true agreedOrTold 20

/-- Last day for the employer who wants his decision confirmed, if nobody has challenged it. [L:2011:36 art. 124] «en el plazo de veinte días desde
    la finalización del plazo anterior» -/
def employerBy (p : Place) (agreedOrTold : Date) : Date := courtDaysExpiry p true (representativesBy p agreedOrTold) 20

/-- Last day for a single employee. `final`: day on which the judgment, or a settlement in court, of the case of the representatives became final.
    [L:2011:36 art. 124] «El plazo para la impugnación individual dará comienzo una vez transcurrido el plazo de caducidad de veinte días para el
    ejercicio de la acción por los representantes de los trabajadores.» «El plazo de caducidad para la impugnación individual comenzará a computar
    desde la firmeza de la sentencia dictada en el proceso colectivo, o, en su caso, desde la conciliación judicial.» Reading adopted: whoever is
    dismissed after the time of the representatives counts from his own dismissal. A claim of the employer stops this time, which is not modelled. -/
def employeeBy (p : Place) (agreedOrTold dismissed : Date) (final : Option Date) : Date :=
  Limitation.twentyDays p (match final with
    | some f => f.max dismissed
    | none => (representativesBy p agreedOrTold).max dismissed)

/-- What is found in the collective case. For force majeure the first two fields stand for the procedure of art. 51.7 before the authority. -/
structure Case where
  consultationHeld : Bool
  /-- Reading adopted: all the papers of `Papers.complete`, as the act sends to the regulation for them; whether a trifling gap is enough to make
      the dismissal void the text does not say. -/
  documentsGiven : Bool
  /-- Leave of the court of insolvency, where it is needed. -/
  insolvencyLeaveMissing : Bool
  fundamentalRightsBroken : Finding
  causeProved : Finding
  fraudOrCoercion : Finding
  deriving DecidableEq, Repr

inductive Judgment where
  | lawful | unlawful | void
  deriving DecidableEq, Repr

/-- [L:2011:36 art. 124] «Se declarará ajustada a derecho la decisión extintiva cuando el empresario, habiendo cumplido lo previsto en los artículos
    51.2 o 51.7 del Estatuto de los Trabajadores, acredite la concurrencia de la causa legal esgrimida.» «La sentencia declarará nula la decisión
    extintiva únicamente cuando el empresario no haya realizado el período de consultas o entregado la documentación prevista en el artículo 51.2 del
    Estatuto de los Trabajadores o no haya respetado el procedimiento establecido en el artículo 51.7 del mismo texto legal u obtenido la
    autorización judicial del juez del concurso en los supuestos en que esté legalmente prevista, así como cuando la medida empresarial se haya
    efectuado en vulneración de derechos fundamentales y libertades públicas.» Fraud with a proved cause gives `none`: see the finding. -/
def Case.judgment (c : Case) : Option Judgment :=
  if !c.consultationHeld || !c.documentsGiven || c.insolvencyLeaveMissing then some .void
  else match c.fundamentalRightsBroken, c.causeProved, c.fraudOrCoercion with
    | .established, _, _ => some .void
    | .denied, .denied, _ => some .unlawful
    | .denied, .established, .denied => some .lawful
    | _, _, _ => none

/-- FINDING: the act lets the representatives sue because of fraud, deceit, coercion or abuse, and then gives the court no judgment for it. If the
    cause is proved and the consultation was held, the decision is lawful by one sentence, and void only in cases among which fraud is not. The
    Statute speaks of nullity for the splitting of dismissals into periods of ninety days, and lets the labour authority attack a fraudulent
    agreement: [RDLEG:2015:2 art. 51] «a efectos de su posible declaración de nulidad»; for a decision without agreement, and for the case brought by
    the representatives, no text says what follows. [L:2011:36 art. 124] «Que la decisión extintiva se ha adoptado con fraude, dolo, coacción o abuso
    de derecho.» -/
theorem fraud_without_a_judgment : (Case.mk true true false .denied .established .established).judgment = none := rfl

/-- Without a consultation nothing else matters. -/
theorem no_consultation_void (c : Case) (h : c.consultationHeld = false) : c.judgment = some .void := by simp [Case.judgment, h]

/-- Whether a single dismissal within a lawful collective one is void for having passed over somebody's priority to stay: representatives by law,
    [RDLEG:2015:2 art. 51] «Los representantes legales de los trabajadores tendrán prioridad de permanencia en la empresa en los supuestos a que se
    refiere este artículo.», others by agreement. [RD:2012:1483 art. 13] «La empresa deberá justificar en la decisión final de despido colectivo a que
    se refiere el artículo 12, la afectación de los trabajadores con prioridad de permanencia en la empresa.» A single dismissal is also void on the
    grounds of `Dismissal.verdict`: [L:2011:36 art. 124] «además de por los motivos recogidos en el artículo 122.2 de esta ley». [L:2011:36 art. 124]
    «También será nula la extinción del contrato acordada por el empresario sin respetar las prioridades de permanencia que pudieran estar
    establecidas en las leyes, los convenios colectivos o en el acuerdo alcanzado durante el periodo de consultas. Esta nulidad no afectará a las
    extinciones que dentro del mismo despido colectivo hayan respetado las prioridades de permanencia.» -/
def voidForPriority (hadPriority priorityRespected : Bool) : Bool := hadPriority && !priorityRespected

/-- Two hundred and forty employees, consultation told to the authority on 1 February 2027, last meeting on 2 March, employees told on 5 March:
    twenty-four are enough for a collective dismissal, the decision had to be told by 17 March, nobody leaves before 20 March. -/
theorem calendar_example :
    (Ends.mk 240 23 0 false).isCollective = false ∧ (Ends.mk 240 24 0 false).isCollective = true ∧ consultationDays 240 = 30 ∧
    decisionBy ⟨2027, 3, 2⟩ = ⟨2027, 3, 17⟩ ∧ earliestEffect ⟨2027, 2, 1⟩ ⟨2027, 3, 5⟩ = ⟨2027, 3, 20⟩ := by decide

end SpanishLaw.Labour.CollectiveDismissal
