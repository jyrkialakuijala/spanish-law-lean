import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Days
import SpanishLaw.Labour.Severance

/-!
# End of the contract: ways, form, dismissal, compensation

How a contract ends, the employee's own ground to end it with compensation, objective and disciplinary dismissal, when a dismissal is void, what an
unfair one costs to the cent, sanctions short of dismissal.

COVERS RDLEG:2015:2 49, 50, 52-58, da-10, dt-9, dt-11
COVERS L:2011:36 108, 110, 114, 115, 122, 123
LEFT OUT RDLEG:2015:2 37: all but the letter named in a finding; the leaves are in ParentsAndLeave
LEFT OUT RDLEG:2015:2 49: end of a fixed term (art. 49.1 c)), in `FixedTerm`; adjustments of the job for a disability in detail
LEFT OUT RDLEG:2015:2 52: programmes of non-profit bodies paid by the State (art. 52 e))
LEFT OUT RDLEG:2015:2 57: insolvency, by its own act
LEFT OUT RDLEG:2015:2 51, 68: of the splitting of dismissals and of the rights of representatives only what is cited; see `CollectiveDismissal`
LEFT OUT RDLEG:2015:2 da-10: how the share of women in a trade is found out
LEFT OUT L:2011:36 110: special relations, which have their own compensation (`SeniorManagers`); the choice made during the hearing
LEFT OUT L:2011:36 115: what the judge can do with a sanction that is too hard (art. 115.1 c))
LEFT OUT L:2011:36 114: burden of proof on the employer

Time limits to sue and to punish are in `Limitation`, dismissal of many in `CollectiveDismissal`. Protected times of parents are in
ParentsAndLeave too.
Money rests on the readings of `Severance`.
-/

namespace SpanishLaw.Labour.Dismissal

open SpanishLaw.Core
open SpanishLaw.Labour

/-! ## Ways to end, and what each pays -/

/-- Ways in which the contract ends without a dismissal. -/
inductive Ending where
  | mutualAgreement
  /-- [RDLEG:2015:2 art. 49] «Por las causas consignadas válidamente en el contrato salvo que las mismas constituyan abuso de derecho manifiesto por
      parte del empresario.» -/
  | contractClause
  | resignation
  | employeesDeath | employeesRetirement
  /-- Death, retirement or incapacity of an employer who is a natural person, without a transfer of the business. -/
  | employersDeathRetirementIncapacity
  | violenceVictimLeaves
  deriving DecidableEq, Repr

/-- Sum due by law, besides wages and holidays owed. [RDLEG:2015:2 art. 49] «En los casos de muerte, jubilación o incapacidad del empresario, el
    trabajador tendrá derecho al abono de una cantidad equivalente a un mes de salario.» «sin perjuicio de lo dispuesto en el artículo 44»: if
    somebody goes on with the firm the contracts pass to him (`Changes`). If a company is wound up the way is that of art. 51. -/
def Ending.payment (e : Ending) (annualPay : NatCents) : NatCents :=
  match e with
  | .employersDeathRetirementIncapacity => Severance.monthlyPayments annualPay 1
  | _ => 0

/-- Notice of a resignation. [RDLEG:2015:2 art. 49] «Por dimisión del trabajador, debiendo mediar el preaviso que señalen los convenios colectivos o
    la costumbre del lugar.» The act has no figure of its own: `none` without an agreement or custom. -/
def resignationNotice (agreement custom : Option Nat) : Option Nat := agreement <|> custom

/-- Which age a retirement clause may take. -/
inductive AgeRule where
  /-- Sixty-eight, tied to the hiring of at least one new employee, permanent and full time. -/
  | general (newPermanentHire : Bool)
  /-- The ordinary age of retirement, in months, where women are less than a fifth in the trade; tied to the hiring of a woman. -/
  | fewWomen (ordinaryAgeMonths womenPerThousand : Nat) (womanHired : Bool)
  deriving DecidableEq, Repr

/-- Whether a clause of a collective agreement can end the contract at an age. [RDLEG:2015:2 art. da-10] «cláusulas que posibiliten la extinción del
    contrato de trabajo por el cumplimiento por el trabajador de una edad igual o superior a 68 años, siempre que cumplan los siguientes requisitos:
    a) La persona trabajadora afectada por la extinción del contrato de trabajo deberá reunir los requisitos exigidos por la normativa de Seguridad
    Social para tener derecho al cien por ciento de la pensión ordinaria de jubilación en su modalidad contributiva. b) La medida deberá vincularse,
    como objetivo coherente de política de empleo expresado en el convenio colectivo, al relevo generacional a través de la contratación indefinida y
    a tiempo completo de, al menos, un nuevo trabajador o trabajadora.» For trades with few women: «una tasa de ocupación de empleadas inferior al 20
    por ciento sobre el total de personas trabajadoras a la fecha de efectos de la decisión extintiva» «Cada extinción contractual en aplicación de
    esta previsión deberá llevar aparejada simultáneamente la contratación indefinida y a tiempo completo de, al menos, una mujer en la mencionada
    actividad.» The share must also have been below the fifth in one of the trades of the agreement when its negotiation began. A clause of the single
    contract cannot do it by this rule. `none`: an agreement signed before 2022, to which [RDLEG:2015:2 art. dt-9] «sólo se aplicará a los convenios
    colectivos suscritos desde el 1 de enero de 2022» denies the rule (`olderClauseUntil`). -/
def retirementClause (agreementSigned : Date) (ageMonths : Nat) (r : AgeRule) (fullPension : Bool) : Option Bool :=
  if agreementSigned < ⟨2022, 1, 1⟩ then none
  else some (fullPension && match r with
    | .general hire => decide (68 * 12 ≤ ageMonths) && hire
    | .fewWomen ordinary share hire => decide (ordinary ≤ ageMonths) && decide (share < 200) && hire)

/-- Last day to use a retirement clause of an agreement signed before 2022. [RDLEG:2015:2 art. dt-9] «las cláusulas de jubilación forzosa podrán ser
    aplicadas hasta tres años después de la finalización de la vigencia inicial pactada del convenio en cuestión» Whether such a clause was good by
    the rules of its time is not modelled. -/
def olderClauseUntil (firstAgreedTermEnds : Date) : Date := civilExpiry firstAgreedTermEnds (.years 3)

/-- At sixty-seven only the exception for trades with few women can end the contract, and hiring a man does not do. -/
theorem retirement_at_67 :
    retirementClause ⟨2025, 1, 1⟩ 804 (.general true) true = some false ∧
    retirementClause ⟨2025, 1, 1⟩ 804 (.fewWomen 804 150 true) true = some true ∧
    retirementClause ⟨2025, 1, 1⟩ 804 (.fewWomen 804 150 false) true = some false := by decide

/-- What happens after a grant of permanent incapacity (total, absolute or *gran incapacidad*). -/
structure Incapacity where
  /-- Day on which the decision was notified to the employee, and to the firm. -/
  toldEmployee : Date
  toldFirm : Date
  /-- Day on which he wrote that he wants to stay. -/
  wantsToStay : Option Date
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 49] «La persona trabajadora dispondrá de un plazo de diez días naturales desde la fecha en que se le notifique la resolución
    en la que se califique la incapacidad permanente en alguno de los grados citados en el párrafo primero de esta letra n) para manifestar por
    escrito a la empresa su voluntad de mantener la relación laboral.» «La empresa dispondrá de un plazo máximo de tres meses, contados desde la
    fecha en que se le notifique la resolución en la que se califique la incapacidad permanente, para realizar los ajustes razonables o el cambio de
    puesto de trabajo.» -/
def Incapacity.askedInTime (i : Incapacity) : Bool :=
  match i.wantsToStay with
  | some d => decide (d ≤ civilExpiry i.toldEmployee (.days 10))
  | none => false

def Incapacity.firmMustActBy (i : Incapacity) : Date := civilExpiry i.toldFirm (.months 3)

/-- Whether the firm may end the contract. `adjustmentTooHeavy`: `heavyForSmallFirm` settles it for some firms. [RDLEG:2015:2 art. 49]
    «cuando no sea posible realizar los ajustes razonables por constituir una carga excesiva para la empresa, cuando no exista un puesto de trabajo
    vacante y disponible, acorde con el perfil profesional y compatible con la nueva situación de la persona trabajadora o cuando existiendo dicha
    posibilidad la persona trabajadora rechace el cambio de puesto de trabajo adecuadamente propuesto» «sin perjuicio de lo dispuesto en el artículo
    48.2», where improvement is expected and the job is kept. Reading adopted: both ways, adjusting the job and another job, must be closed, or the
    second refused. Whoever does not say in time that he wants to stay is taken to let the contract end. -/
def Incapacity.mayEnd (i : Incapacity) (adjustmentTooHeavy : Finding) (vacancy refusedVacancy : Bool) : Option Bool :=
  if !i.askedInTime || refusedVacancy then some true
  else if vacancy then some false
  else adjustmentTooHeavy.decide true false

/-- Whether the end keeps form and time. [RDLEG:2015:2 art. 49] «Cuando el ajuste suponga una carga excesiva o no exista puesto de trabajo vacante, la
    empresa dispondrá del mismo plazo para proceder a la extinción del contrato. La decisión será motivada y deberá comunicarse por escrito a la
    persona trabajadora.» The time is the three months of `firmMustActBy`. What a breach leads to this letter does not say. -/
def Incapacity.endInOrder (i : Incapacity) (ended : Date) (reasonsGiven written : Bool) : Bool :=
  reasonsGiven && written && (!i.askedInTime || decide (ended ≤ i.firmMustActBy))

/-- The burden in a small firm: too heavy above the figure, else left to the general standard: [RDLEG:2015:2 art. 49] «el coste de las medidas de
    adaptación en relación con el tamaño, los recursos económicos, la situación económica y el volumen de negocios total de la empresa»
    [RDLEG:2015:2 art. 49] «Sin perjuicio de lo anterior, en las empresas que empleen a menos de 25 personas trabajadoras se considerará excesiva la
    carga cuando el coste de adaptación del puesto de trabajo, sin tener en cuenta la parte que pueda ser sufragada con ayudas o subvenciones
    públicas, supere la cuantía mayor de entre las siguientes: 1.ª La indemnización que correspondiera a la persona trabajadora en virtud de lo
    establecido en el artículo 56.1. 2.ª Seis meses de salario de la persona trabajadora que solicita la adaptación.» -/
def heavyForSmallFirm (staff : Nat) (costWithoutSubsidy unfairCompensation annualPay : NatCents) : Option Bool :=
  if staff < 25 ∧ max unfairCompensation (Severance.monthlyPayments annualPay 6) < costWithoutSubsidy then some true else none

/-- Whether the receipt given at the end (*finiquito*) was signed in due form. [RDLEG:2015:2 art. 49] «deberá acompañar una propuesta del documento
    de liquidación de las cantidades adeudadas. El trabajador podrá solicitar la presencia de un representante legal de los trabajadores en el
    momento de proceder a la firma del recibo del finiquito» -/
def receiptInForm (draftGiven representativeAsked representativeAllowed : Bool) : Bool :=
  draftGiven && (!representativeAsked || representativeAllowed)

/-- What such a receipt can give up. Rights from mandatory law stay, signed or not. [RDLEG:2015:2 art. 3] «Los trabajadores no podrán disponer
    válidamente, antes o después de su adquisición, de los derechos que tengan reconocidos por disposiciones legales de derecho necesario.» «a no ser
    que cuenten con una recepción o remisión expresa» is said of custom only. Art. 49 gives the receipt no effect of its own; whether it settles a
    claim that was in dispute is for the court. -/
def receiptGivesUp (rightOfMandatoryLaw : Bool) (settlesRealDispute : Finding) : Option Bool :=
  if rightOfMandatoryLaw then some false else settlesRealDispute.decide true false

/-! ## The employee ends the contract for the employer's breach -/

/-- Wages paid late or not at all, over a year. -/
structure Arrears where
  /-- Whole monthly payments still owed. -/
  monthsOwed : Nat
  /-- Months in which the pay came more than fifteen days late. -/
  monthsLate : Nat
  deriving DecidableEq, Repr

/-- Whether pay is late in the sense of the article. [RDLEG:2015:2 art. 50] «se entenderá que hay retraso cuando se supere en quince días la fecha
    fijada para el abono del salario» -/
def isLate (due paid : Date) : Bool := decide (due.addDays 15 < paid)

/-- Whether arrears are a just ground. [RDLEG:2015:2 art. 50] «concurriendo la causa cuando se adeuden al trabajador o la trabajadora, en el período
    de un año, tres mensualidades completas de salario, aún no consecutivas, o cuando concurra retraso en el pago del salario durante seis meses, aún
    no consecutivos» Below that the court may still find one: «Sin perjuicio de otros supuestos que por el juez, la jueza o el tribunal puedan
    considerarse causa justa a estos efectos». Other grounds are a change against art. 41 that harms the employee's dignity and any other grave
    breach, «salvo los supuestos de fuerza mayor». The contract is ended by the court, not by leaving. -/
def Arrears.ground (a : Arrears) (otherwiseGrave : Finding) : Option Bool :=
  if 3 ≤ a.monthsOwed ∨ 6 ≤ a.monthsLate then some true else otherwiseGrave.decide true false

/-- With three months owed nothing is left to assess. -/
theorem three_months_enough (n l : Nat) (h : 3 ≤ n) (f : Finding) : (Arrears.mk n l).ground f = some true := by simp [Arrears.ground, h]

/-! ## Objective dismissal -/

/-- Grounds. [RDLEG:2015:2 art. 52] -/
inductive Objective where
  /-- [RDLEG:2015:2 art. 52] «La ineptitud existente con anterioridad al cumplimiento de un periodo de prueba no podrá alegarse con posterioridad a
      dicho cumplimiento.» -/
  | inability (existedBeforeTrialEnded : Bool)
  /-- [RDLEG:2015:2 art. 52] «La extinción no podrá ser acordada por el empresario hasta que hayan transcurrido, como mínimo, dos meses desde que se
      introdujo la modificación o desde que finalizó la formación dirigida a la adaptación.»
      The changes must be reasonable: «cuando dichos cambios sean razonables». -/
  | notAdapting (courseOffered : Bool) (changeOrCourseEnd : Date) (changesReasonable : Finding)
  /-- Economic, technical, organizational or production causes, for fewer employees than those of a collective dismissal. -/
  | economicAndLike (belowThreshold : Bool)
  deriving DecidableEq, Repr

/-- Whether the ground can be used on `day`, if its facts are proved. Absence for illness is a ground no more. Reading adopted: the two months have
    passed on the day of the same number. -/
def Objective.open_ (o : Objective) (day : Date) : Option Bool :=
  match o with
  | .inability before => some (!before)
  | .notAdapting course from_ reasonable => if course && decide (from_.addMonths 2 ≤ day) then reasonable.decide true false else some false
  | .economicAndLike below => some below

/-- Whether a representative was passed over in a dismissal for economic and like causes while the post of a colleague could go.
    [RDLEG:2015:2 art. 52] «Los representantes de los trabajadores tendrán prioridad de permanencia en la empresa en el supuesto al que se refiere
    este apartado.» [RDLEG:2015:2 art. 68] «respecto de los demás trabajadores, en los supuestos de suspensión o extinción por causas tecnológicas o
    económicas» What the breach leads to is written only for collective dismissals (`CollectiveDismissal.voidForPriority`). -/
def priorityBroken (representative colleagueInLikePostStays : Bool) : Bool := representative && colleagueInLikePostStays

/-- What the employer did. -/
structure ObjectiveForm where
  /-- Written notice with the cause. -/
  writtenCause : Bool
  /-- Sum put at the employee's disposal together with the notice. -/
  offered : NatCents
  /-- The error in the sum, if there is one, can be excused. -/
  excusableError : Finding
  /-- Economic cause under art. 52 c), no money for the sum because of it, and the notice says so. -/
  noMoneyAndSaid : Bool
  deriving DecidableEq, Repr

/-- Compensation for an objective dismissal. [RDLEG:2015:2 art. 53] «Poner a disposición del trabajador, simultáneamente a la entrega de la
    comunicación escrita, la indemnización de veinte días por año de servicio, prorrateándose por meses los periodos de tiempo inferiores a un año y
    con un máximo de doce mensualidades.» -/
def objectiveCompensation (annualPay : NatCents) (months : Nat) : NatCents := Severance.capped annualPay 20 months 12

/-- The same for every contract; `none` for one that promoted permanent employment (*contrato de fomento de la contratación indefinida*) made before
    12 February 2012, whose sum comes from rules no longer in the Statute. [RDLEG:2015:2 art. dt-11] «A efectos de indemnización por extinción por
    causas objetivas, los contratos de fomento de la contratación indefinida celebrados con anterioridad al 12 de febrero de 2012 continuarán
    rigiéndose por la normativa a cuyo amparo se concertaron. En caso de despido disciplinario, la indemnización por despido improcedente se
    calculará conforme a lo dispuesto en el apartado 2.» So `unfairCompensation` holds for them after an unfair disciplinary dismissal. -/
def objectiveCompensationFor (olderPromotionContract : Bool) (annualPay : NatCents) (months : Nat) : Option NatCents :=
  if olderPromotionContract then none else some (objectiveCompensation annualPay months)

/-- Whether the form was kept. [RDLEG:2015:2 art. 53] «Cuando la decisión extintiva se fundase en el artículo 52.c), con alegación de causa
    económica, y como consecuencia de tal situación económica no se pudiera poner a disposición del trabajador la indemnización a que se refiere el
    párrafo anterior, el empresario, haciéndolo constar en la comunicación escrita, podrá dejar de hacerlo, sin perjuicio del derecho del trabajador
    de exigir de aquel su abono cuando tenga efectividad la decisión extintiva.» «No obstante, la no concesión del preaviso o el error excusable en
    el cálculo de la indemnización no determinará la improcedencia del despido, sin perjuicio de la obligación del empresario de abonar los salarios
    correspondientes a dicho periodo o al pago de la indemnización en la cuantía correcta, con independencia de los demás efectos que procedan.» So a
    missing notice of fifteen days is not here. Not modelled: a copy of the notice for the representatives, whose lack the article does not sanction.
    [L:2011:36 art. 122] «No obstante, la no concesión del preaviso o el error excusable en el cálculo de la indemnización no determinará la
    improcedencia del despido, sin perjuicio de la obligación del empresario» -/
def ObjectiveForm.kept (f : ObjectiveForm) (due : NatCents) : Option Bool :=
  if !f.writtenCause then some false
  else if due ≤ f.offered ∨ f.noMoneyAndSaid = true then some true
  else f.excusableError.decide true false

/-- Wages for a notice that was not given or cut short. [RDLEG:2015:2 art. 53] «Concesión de un plazo de preaviso de quince días, computado desde la
    entrega de la comunicación personal al trabajador hasta la extinción del contrato de trabajo.» -/
def missingNoticePay (dailyPay : NatCents) (delivered effective : Date) : NatCents := dailyPay * (15 - (delivered.daysBetween effective).toNat)

/-- Paid hours to look for work during the notice. [RDLEG:2015:2 art. 53] «sin pérdida de su retribución, a una licencia de seis horas semanales con
    el fin de buscar nuevo empleo» -/
def jobSearchHours (weeks : Nat) : Nat := 6 * weeks

/-! ## Disciplinary dismissal -/

/-- What the employee is charged with. [RDLEG:2015:2 art. 54] «Se considerarán incumplimientos contractuales:» -/
inductive Breach where
  /-- [RDLEG:2015:2 art. 54] «Las faltas repetidas e injustificadas de asistencia o puntualidad al trabajo.» -/
  | absences
  | disobedience
  /-- [RDLEG:2015:2 art. 54] «Las ofensas verbales o físicas al empresario o a las personas que trabajan en la empresa o a los familiares que
      convivan con ellos.» -/
  | offences
  | badFaith
  /-- [RDLEG:2015:2 art. 54] «La disminución continuada y voluntaria en el rendimiento de trabajo normal o pactado.» -/
  | lowOutput
  /-- [RDLEG:2015:2 art. 54] «La embriaguez habitual o toxicomanía si repercuten negativamente en el trabajo.» -/
  | drunkennessOrDrugs (harmsTheWork : Bool)
  | harassment
  | notListed
  deriving DecidableEq, Repr

/-- Whether the proven facts carry a dismissal. [RDLEG:2015:2 art. 54] «despido basado en un incumplimiento grave y culpable del trabajador» Both are
    for the court. -/
def Breach.carriesDismissal (b : Breach) (grave culpable : Finding) : Option Bool :=
  match b with
  | .notListed | .drunkennessOrDrugs false => some false
  | _ => match grave, culpable with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- Persons whose dismissal needs more than a letter. -/
structure Person where
  representative : Bool
  /-- Member of a union, and the employer knows it. -/
  knownUnionMember : Bool
  /-- A union section with delegates exists in the firm. -/
  unionDelegates : Bool
  deriving DecidableEq, Repr

structure DisciplinaryForm where
  written : Bool
  factsStated : Bool
  dateStated : Bool
  /-- File in which the employee and the other representatives were heard. -/
  fileWithHearing : Bool
  delegatesHeard : Bool
  /-- Whatever else the collective agreement asks for. -/
  agreementFormKept : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 55] «El despido deberá ser notificado por escrito al trabajador, haciendo figurar los hechos que lo motivan y la fecha en que
    tendrá efectos. Por convenio colectivo podrán establecerse otras exigencias formales para el despido. Cuando el trabajador fuera representante
    legal de los trabajadores o delegado sindical procederá la apertura de expediente contradictorio, en el que serán oídos, además del interesado,
    los restantes miembros de la representación a que perteneciere, si los hubiese. Si el trabajador estuviera afiliado a un sindicato y al
    empresario le constase, deberá dar audiencia previa a los delegados sindicales de la sección sindical correspondiente a dicho sindicato.» Of a
    hearing of the ordinary employee this article says nothing; whether another text asks for it was not examined. -/
def DisciplinaryForm.kept (f : DisciplinaryForm) (p : Person) : Bool :=
  f.written && f.factsStated && f.dateStated && f.agreementFormKept && (!p.representative || f.fileWithHearing) &&
    (!(p.knownUnionMember && p.unionDelegates) || f.delegatesHeard)

/-- Last day for a new dismissal that mends the form. [RDLEG:2015:2 art. 55] «Dicho nuevo despido, que solo surtirá efectos desde su fecha, solo
    cabrá efectuarlo en el plazo de veinte días, a contar desde el siguiente al del primer despido.» The wages in between are paid. Reading adopted:
    calendar days. After a judgment for a fault of form with return to work there is another chance: [L:2011:36 art. 110] «dentro del plazo de siete
    días desde la notificación de la sentencia». Those too are taken as calendar days. -/
def mendBy (firstDismissal : Date) (judgmentWithReturn : Option Date) : Date :=
  match judgmentWithReturn with
  | some j => j.addDays 7
  | none => firstDismissal.addDays 20

/-! ## Void dismissal -/

/-- Situations in which a dismissal is void unless it is justified for unrelated reasons. [RDLEG:2015:2 art. 55] -/
inductive ProtectedTime where
  /-- During the suspension for birth, adoption, fostering, risk in pregnancy or nursing, or parental leave; or an illness from pregnancy, birth or
      nursing; also [RDLEG:2015:2 art. 55] «cuando se notifique la decisión en una fecha tal que el plazo de preaviso concedido finalice dentro de
      dichos periodos». -/
  | suspensionForBirthOrParentalLeave
  /-- [RDLEG:2015:2 art. 55] «El de las trabajadoras embarazadas, desde la fecha de inicio del embarazo hasta el comienzo del periodo de suspensión»
      -/
  | pregnancy
  /-- [RDLEG:2015:2 art. 55] «hayan solicitado uno de los permisos a los que se refieren los apartados 3.b), 4, 5 y 6 del artículo 37, o estén
      disfrutando de ellos» and the same for the adaptation of hours and leave of absence for care. -/
  | careLeaveAskedOrUsed
  /-- Leave for a death, letter b bis) of art. 37.3. -/
  | bereavementLeave
  /-- [RDLEG:2015:2 art. 55] «víctimas de violencia de género o de violencia sexual, por el ejercicio de su derecho a la tutela judicial efectiva o
      de los derechos reconocidos en esta ley» -/
  | violenceVictimUsingRights
  /-- [RDLEG:2015:2 art. 55] «siempre que no hubieran transcurrido más de doce meses desde la fecha del nacimiento, la adopción, la guarda con fines
      de adopción o el acogimiento» -/
  | backAfterBirth (birth dismissed : Date)
  | none
  deriving DecidableEq, Repr

def ProtectedTime.holds : ProtectedTime → Bool
  | .backAfterBirth birth dismissed => decide (dismissed ≤ birth.addMonths 12)
  | .bereavementLeave | .none => false
  | _ => true

inductive Verdict where
  | fair | unfair | void
  deriving DecidableEq, Repr

/-- The verdict on a dismissal. `discrimination`: a prohibited motive or a breach of fundamental rights, which nothing saves. `causeProved`: the
    facts of the letter are proved and carry the dismissal. `unrelated`: in a protected time, that the cause has nothing to do with it.
    [RDLEG:2015:2 art. 55] «Será nulo el despido que tenga por móvil alguna de las causas de discriminación prohibidas en la Constitución Española o
    en la ley, o bien se produzca con violación de derechos fundamentales y libertades públicas de la persona trabajadora.» «Lo establecido en las
    letras anteriores será de aplicación, salvo que, en esos casos, se declare la procedencia del despido por motivos no relacionados con el embarazo
    o con el ejercicio del derecho a los permisos y excedencia señalados.» «El despido se considerará procedente cuando quede acreditado el
    incumplimiento alegado por el empresario en su escrito de comunicación. Será improcedente en caso contrario o cuando en su forma no se ajustara a
    lo establecido en el apartado 1.» For the objective dismissal: [RDLEG:2015:2 art. 53] «Lo establecido en las letras anteriores será de
    aplicación, salvo que, en esos casos, se declare la procedencia de la decisión extintiva por motivos no relacionados con el embarazo»
    [L:2011:36 art. 108] «En caso contrario, o en el supuesto en que se hubieren incumplido los requisitos de forma» -/
def verdict (discrimination : Finding) (t : ProtectedTime) (unrelated causeProved : Finding) (formKept : Bool) : Option Verdict :=
  let ordinary : Option Verdict := if formKept then causeProved.decide .fair .unfair else some .unfair
  let withoutMotive : Option Verdict :=
    if t.holds then
      match ordinary, unrelated with
      | some .fair, .established => some .fair
      | _, .denied => some .void
      | some .fair, .unassessed | Option.none, _ => Option.none
      | _, _ => some .void
    else ordinary
  match discrimination with
  | .established => some .void
  | .denied => withoutMotive
  | .unassessed => if withoutMotive = some .void then some .void else Option.none

/-- What is void on one ground stays void, however little is known of the rest. -/
theorem void_without_the_rest (d c : Finding) (f : Bool) : verdict d .pregnancy .denied c f = some .void := by
  cases d <;> cases c <;> cases f <;> decide

/-- The same for an objective dismissal, where two things are added. In a protected time it must also be shown that the cause calls for the end of
    this very contract: [RDLEG:2015:2 art. 53] «Para considerarse procedente deberá acreditarse suficientemente que la causa objetiva que sustenta
    el despido requiere concretamente la extinción del contrato de la persona referida.» And dismissals split up to stay below the numbers of a
    collective one are void: [L:2011:36 art. 122] «cuando se haya efectuado en fraude de ley, eludiendo las normas establecidas para los despidos
    colectivos» [RDLEG:2015:2 art. 51] «sin que concurran causas nuevas que justifiquen tal actuación, dichas nuevas extinciones se considerarán
    efectuadas en fraude de ley, y serán declaradas nulas y sin efecto». -/
def objectiveVerdict (discrimination splitToEvade : Finding) (t : ProtectedTime) (unrelated needsThisContract causeProved : Finding)
    (formKept : Bool) : Option Verdict :=
  let both : Finding := match unrelated, needsThisContract with
    | .denied, _ | _, .denied => .denied
    | .established, .established => .established
    | _, _ => .unassessed
  let v := verdict discrimination t both causeProved formKept
  match splitToEvade with
  | .established => some .void
  | .denied => v
  | .unassessed => if v = some .void then v else Option.none

/-- A real economic cause does not carry the dismissal of a pregnant employee if another post would do as well. -/
theorem cause_must_call_for_this_contract :
    objectiveVerdict .denied .denied .pregnancy .established .denied .established true = some .void ∧
    objectiveVerdict .denied .denied .none .established .denied .established true = some .fair := by decide

/-- In a protected time a dismissal is fair or void, and never merely unfair: money cannot take the place of the job. -/
theorem protected_never_unfair (t : ProtectedTime) (h : t.holds = true) (d u c : Finding) (f : Bool) : verdict d t u c f ≠ some .unfair := by
  unfold verdict
  cases d <;> cases u <;> cases c <;> cases f <;> simp [h, Finding.decide]

/-- A letter without the facts makes the dismissal unfair, not void, however grave the fault. -/
theorem formal_fault_is_unfair (u c : Finding) : verdict .denied .none u c false = some .unfair := by simp [verdict, ProtectedTime.holds]

/-- FINDING: whoever asks for the five days for a relative's illness is protected against dismissal, whoever asks for the days for the relative's
    death is not. The lists of arts. 53.4 and 55.5 name letter b) of art. 37.3, and the leave for a death stands in a letter b bis) of its own. A
    dismissal because of it is unfair if nothing else is shown, with the employer's choice to pay. [RDLEG:2015:2 art. 37] «Diez
    días laborables por duelo en caso de fallecimiento del cónyuge» stands under that letter. -/
theorem bereaved_not_protected :
    verdict .denied .careLeaveAskedOrUsed .denied .denied true = some .void ∧
    verdict .denied .bereavementLeave .denied .denied true = some .unfair := by decide

/-! ## What the verdict costs -/

/-- Day from which unfair dismissal is worth 33 days for each year instead of 45. -/
def reformDay : Date := ⟨2012, 2, 12⟩

/-- Compensation for an unfair dismissal, by the months of service before and from 12 February 2012. [RDLEG:2015:2 art. 56] «una indemnización
    equivalente a treinta y tres días de salario por año de servicio, prorrateándose por meses los periodos de tiempo inferiores a un año, hasta un
    máximo de veinticuatro mensualidades» [RDLEG:2015:2 art. dt-11] «se calculará a razón de cuarenta y cinco días de salario por año de servicio por
    el tiempo de prestación de servicios anterior a dicha fecha, prorrateándose por meses los periodos de tiempo inferiores a un año, y a razón de
    treinta y tres días de salario por año de servicio por el tiempo de prestación de servicios posterior, prorrateándose igualmente por meses los
    periodos de tiempo inferiores a un año. El importe indemnizatorio resultante no podrá ser superior a setecientos veinte días de salario, salvo
    que del cálculo de la indemnización por el periodo anterior al 12 de febrero de 2012 resultase un número de días superior, en cuyo caso se
    aplicará este como importe indemnizatorio máximo, sin que dicho importe pueda ser superior a cuarenta y dos mensualidades, en ningún caso.»
    `signedBefore`: the contract was made before that day; the day of the signature decides, not that of the first work. -/
def unfairCompensation (annualPay : NatCents) (signedBefore : Bool) (monthsBefore monthsAfter : Nat) : NatCents :=
  if signedBefore then
    let early := 45 * monthsBefore
    let all := early + 33 * monthsAfter
    -- twelfths of a day of pay: 720 days are 8640 of them
    if 8640 < early then min (annualPay * early / 4380) (Severance.monthlyPayments annualPay 42) else annualPay * min all 8640 / 4380
  else Severance.capped annualPay 33 monthsAfter 24

/-- Months of service before and from the day of the reform. -/
def serviceMonths (begunCounts : Bool) (first last : Date) : Nat × Nat :=
  if first < reformDay then
    (Severance.monthsOfService begunCounts first (reformDay.addDays (-1)), Severance.monthsOfService begunCounts reformDay last)
  else (0, Severance.monthsOfService begunCounts first last)

/-- The sum from the days of the contract, for one signed when the work began (for one signed before 12 February 2012 and begun later,
    `unfairCompensation` with no months before). -/
def unfairCompensationFor (annualPay : NatCents) (begunCounts : Bool) (first last : Date) : NatCents :=
  let m := serviceMonths begunCounts first last
  unfairCompensation annualPay (decide (first < reformDay)) m.1 m.2

/-- An unfair dismissal of a new contract always costs at least as much as an objective one. -/
theorem unfair_at_least_objective (a : NatCents) (n : Nat) : objectiveCompensation a n ≤ unfairCompensation a false 0 n :=
  Severance.capped_mono (Nat.le_refl _) (by decide) (Nat.le_refl _) (by decide)

/-- Once the years before 2012 have passed the 720 days, later service adds nothing. -/
theorem later_years_add_nothing (a : NatCents) (m x y : Nat) (h : 8640 < 45 * m) :
    unfairCompensation a true m x = unfairCompensation a true m y := by simp [unfairCompensation, h]

/-- FINDING: the older contract can be worth less than the newer. The ceiling of the act is twenty-four monthly payments, that of the transitional
    rule 720 days; if a month of pay is the twelfth part of a year, and a day the 365th, the first is 730 days. Two employees with 24 000 € a year
    who have worked long enough to reach the ceiling: the one hired on 12 February 2012 gets 48 000 €, the one hired a day before 47 342,46 €. (That
    a day of pay is the 365th part is a reading; with days of a month of thirty both are equal.) -/
theorem older_contract_worth_less :
    unfairCompensation (euros 24000) false 0 300 = euros 48000 ∧ unfairCompensation (euros 24000) true 1 300 = 4734246 := by decide

/-- Who chooses between return and money, and by when: five days from the notice of the judgment, which need not be final. [RDLEG:2015:2 art. 56] «En
    el supuesto de no optar el empresario por la readmisión o la indemnización, se entiende que procede la primera.» «Si el despedido fuera un
    representante legal de los trabajadores o un delegado sindical, la opción corresponderá siempre a este. De no efectuar la opción, se entenderá
    que lo hace por la readmisión.» Reading adopted: days of court procedure, as the choice is made at the court office. -/
def chooseBy (p : Place) (judgmentNotified : Date) : Date := courtDaysExpiry p true judgmentNotified 5

inductive Choice where
  | comeBack | money
  deriving DecidableEq, Repr

/-- The choice that holds: silence means return. -/
def choice (made : Option Choice) : Choice := made.getD .comeBack

/-- Whether wages from the dismissal to the judgment are due. [RDLEG:2015:2 art. 56] «En caso de que se opte por la readmisión, el trabajador tendrá
    derecho a los salarios de tramitación.» «Tanto si opta por la indemnización como si lo hace por la readmisión, tendrá derecho a los salarios de
    tramitación» if he is a representative. For a void dismissal: [RDLEG:2015:2 art. 55] «la readmisión inmediata del trabajador, con abono de los
    salarios dejados de percibir» For a fair one: «sin derecho a indemnización ni a salarios de tramitación». -/
def wagesMeanwhile (v : Verdict) (c : Choice) (representative : Bool) : Bool :=
  match v with
  | .fair => false
  | .void => true
  | .unfair => representative || c = .comeBack

/-- By paying the compensation the employer does not owe the wages of the time of the lawsuit; he owes them only if he takes the employee back. For
    the representative of the employees, who chooses himself, both ways bear the wages. -/
theorem money_saves_the_wages :
    wagesMeanwhile .unfair .money false = false ∧ wagesMeanwhile .unfair .comeBack false = true ∧ ∀ c, wagesMeanwhile .unfair c true = true := by
  refine ⟨rfl, rfl, fun c => rfl⟩

/-- Those wages: until the notice of the judgment, or until a new job, less what the employer proves was earned there. [RDLEG:2015:2 art. 56] «Estos
    equivaldrán a una cantidad igual a la suma de los salarios dejados de percibir desde la fecha de despido hasta la notificación de la sentencia
    que declarase la improcedencia o hasta que hubiera encontrado otro empleo, si tal colocación fuera anterior a dicha sentencia y se probase por el
    empresario lo percibido, para su descuento de los salarios de tramitación.» -/
def wagesOwed (dailyPay : NatCents) (days : Nat) (earnedElsewhereProved : NatCents) : NatCents := dailyPay * days - earnedElsewhereProved

/-- Part of them that the State bears: that of the time beyond ninety working days from the claim to the judgment. [RDLEG:2015:2 art. 56] «Cuando la
    sentencia que declare la improcedencia del despido se dicte transcurridos más de noventa días hábiles desde la fecha en que se presentó la
    demanda, el empresario podrá reclamar del Estado el abono de la percepción económica a la que se refiere el apartado 2, correspondiente al tiempo
    que exceda de dichos noventa días hábiles.» August counts, as in every step of a dismissal case
    (`Limitation.working`). -/
def stateBears (p : Place) (claimFiled judgment : Date) : Nat := ((courtDaysExpiry p true claimFiled 90).daysBetween judgment).toNat

/-- Sum still due in money when an objective dismissal is found unfair and the employer pays: what was received is taken off. [L:2011:36 art. 123]
    «El juez acordará, en su caso, la compensación entre la indemnización percibida y la que fije la sentencia.» «En los supuestos en que proceda la
    readmisión, el trabajador habrá de reintegrar la indemnización recibida una vez sea firme la sentencia.» -/
def stillDue (unfair alreadyReceived : NatCents) : NatCents := unfair - alreadyReceived

/-- Last day for the milder sanction that the judge may allow after a dismissal found too hard. [L:2011:36 art. 108] «sanción que el empresario podrá
    imponer en el plazo de caducidad de los diez días siguientes a la firmeza de la sentencia, previa readmisión del trabajador» Reading
    adopted: calendar days, as for the new dismissal of `mendBy`, for the sanction is an act of the employer and not one before the court; on the
    other reading the last day is later, never earlier. -/
def milderSanctionBy (judgmentFinal : Date) : Date := judgmentFinal.addDays 10

/-! ## Sanctions short of dismissal -/

inductive Sanction where
  | warning | suspensionWithoutPay
  /-- Fewer days of holiday or of rest. -/
  | lessRest
  /-- A fine taken from the pay (*multa de haber*). -/
  | fine
  deriving DecidableEq, Repr

/-- Whether the sanction stands, if the facts are proved and it fits them. [RDLEG:2015:2 art. 58] «de acuerdo con la graduación de faltas y sanciones
    que se establezcan en las disposiciones legales o en el convenio colectivo que sea aplicable» «La sanción de las faltas graves y muy graves
    requerirá comunicación escrita al trabajador, haciendo constar la fecha y los hechos que la motivan.» «No se podrán imponer sanciones que
    consistan en la reducción de la duración de las vacaciones u otra minoración de los derechos al descanso del trabajador o multa de haber.»
    [L:2011:36 art. 115] «También será nula la sanción cuando consista en alguna de las legalmente prohibidas o no estuviera tipificada en las
    disposiciones legales o en el convenio colectivo aplicable.» It is challenged within the twenty days of a dismissal: [L:2011:36 art. 114] «dentro
    del plazo señalado en el artículo 103». For serious and very serious faults the hearings are needed as for a dismissal: [L:2011:36 art. 115]
    «serán nulas las sanciones impuestas a los representantes legales de los trabajadores o a los delegados sindicales por faltas graves o muy
    graves, sin la previa audiencia de los restantes integrantes de la representación a que el trabajador perteneciera así como a los trabajadores
    afiliados a un sindicato, sin dar audiencia a los delegados sindicales». `othersHeard`: the other representatives; true if there are none. -/
def Sanction.stands (s : Sanction) (typified serious writtenWithDateAndFacts : Bool) (p : Person) (othersHeard delegatesHeard : Bool) : Bool :=
  (s = .warning || s = .suspensionWithoutPay) && typified &&
    (!serious || (writtenWithDateAndFacts && (!p.representative || othersHeard) && (!(p.knownUnionMember && p.unionDelegates) || delegatesHeard)))

theorem no_fines (a b c h k : Bool) (p : Person) :
    Sanction.fine.stands a b c p h k = false ∧ Sanction.lessRest.stands a b c p h k = false := ⟨rfl, rfl⟩

/-- A suspension for a serious fault of a representative is void without the hearing, for a slight one it is not. -/
theorem representative_heard :
    Sanction.suspensionWithoutPay.stands true true true ⟨true, false, false⟩ false false = false ∧
    Sanction.suspensionWithoutPay.stands true false true ⟨true, false, false⟩ false false = true := by decide

/-! ## Worked cases -/

/-- 30 000 € a year, hired on 1 March 2018, unfairly dismissed on 31 October 2026: 104 months, 23 506,84 €; as an objective dismissal 14 246,57 €. -/
theorem compensation_example :
    serviceMonths true ⟨2018, 3, 1⟩ ⟨2026, 10, 31⟩ = (0, 104) ∧
    unfairCompensationFor (euros 30000) true ⟨2018, 3, 1⟩ ⟨2026, 10, 31⟩ = 2350684 ∧ objectiveCompensation (euros 30000) 104 = 1424657 := by decide

/-- 30 000 € a year, hired on 1 February 2005, dismissed on 31 October 2026: 85 months of 45 days and 177 of 33, together over 720 days: 59 178,08 €.
    Hired on 1 February 1990: 265 months before the reform are 993,75 days, more than 720; they alone are paid, 81 678,08 €. -/
theorem old_contract_example :
    serviceMonths true ⟨2005, 2, 1⟩ ⟨2026, 10, 31⟩ = (85, 177) ∧ unfairCompensationFor (euros 30000) true ⟨2005, 2, 1⟩ ⟨2026, 10, 31⟩ = 5917808 ∧
    unfairCompensationFor (euros 30000) true ⟨1990, 2, 1⟩ ⟨2026, 10, 31⟩ = 8167808 := by decide

/-- A notice of objective dismissal given on 10 March 2027 for the 20th leaves five days to pay; after a computer programme was changed on 1 February
    2027 nobody can be dismissed for not adapting before 1 April. -/
theorem objective_example :
    missingNoticePay (euros 80) ⟨2027, 3, 10⟩ ⟨2027, 3, 20⟩ = euros 400 ∧
    (Objective.notAdapting true ⟨2027, 2, 1⟩ .established).open_ ⟨2027, 3, 31⟩ = some false ∧
    (Objective.notAdapting true ⟨2027, 2, 1⟩ .established).open_ ⟨2027, 4, 1⟩ = some true := by decide

end SpanishLaw.Labour.Dismissal
