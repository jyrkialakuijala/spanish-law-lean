import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# Training contracts

Work alternated with study (*formación en alternancia*) and first professional practice after it (*práctica profesional*): who may conclude them,
for how long, how much work and pay, how many in a workplace, how they end.

COVERS RDLEG:2015:2 11
COVERS RD:2025:1065 2, 6-9, 14, 21-24, 26-29, 31, da-1, da-4, dt-1
LEFT OUT RDLEG:2015:2 11: contents of the plan, tutors' tasks, information to the representatives (art. 11.4 c) to 11.7); the trial is in `Trial`
LEFT OUT RD:2025:1065 21: which degrees of one person count as the same; the rule is quoted at `monthsLeft`
LEFT OUT RD:2025:1065 14, 25: tasks of the tutors beyond the largest number of trainees
LEFT OUT RD:2025:1065 26: the certificate that frees the firm from liability for too long a duration
LEFT OUT RD:2025:1065 24: trial, in `Trial`

The regulation is in force from 17 December 2025; older contracts follow the rules of the day on which they were made.
-/

namespace SpanishLaw.Labour.Training

open SpanishLaw.Core

/-- The regulation governs contracts concluded from that day. [RD:2025:1065 art. dt-1] «Los contratos celebrados antes de la entrada en vigor de este
    real decreto se regirán por la normativa vigente en la fecha en que se celebraron.» -/
def regulationGoverns (concluded : Date) : Bool := decide (Date.mk 2025 12 17 ≤ concluded)

inductive Kind where
  | dual | practice
  deriving DecidableEq, Repr

/-- Persons for whom the limits are wider. -/
structure Person where
  /-- With a disability; the regulation adds limited intellectual capacity (*capacidad intelectual límite*). [RD:2025:1065 art. da-4] «aquella que
      tenga reconocido un grado de discapacidad igual o superior al 33 por ciento», and whoever has a pension for permanent incapacity of total
      degree or more. -/
  disability : Bool
  /-- In social exclusion and hired by a registered integration firm. -/
  exclusion : Bool
  deriving DecidableEq, Repr

def Person.wider (p : Person) : Bool := p.disability || p.exclusion

/-! ## Who -/

/-- The programme of the training alternated with work. -/
inductive Programme where
  | vocational | university
  /-- Employment and training in the catalogue of the public service, run privately. -/
  | privateCatalogue
  /-- The same, public. -/
  | publicCatalogue
  deriving DecidableEq, Repr

/-- Whether the person may be hired for training alternated with work. [RDLEG:2015:2 art. 11] «Se podrá celebrar con personas que carezcan de la
    cualificación profesional reconocida por las titulaciones o certificados requeridos para concertar un contrato formativo para la obtención de
    práctica profesional regulada en el apartado 3. Sin perjuicio de lo anterior, se podrán realizar contratos vinculados a estudios de formación
    profesional o universitaria con personas que posean otra titulación siempre que no haya tenido otro contrato formativo previo en una formación
    del mismo nivel formativo y del mismo sector productivo.» «No se podrán celebrar contratos formativos en alternancia cuando la actividad o puesto
    de trabajo correspondiente al contrato haya sido desempeñado con anterioridad por la persona trabajadora en la misma empresa bajo cualquier
    modalidad por tiempo superior a seis meses.» [RD:2025:1065 art. 6] «Sin perjuicio de lo anterior» «La formalización del contrato requerirá, en el
    caso del sistema de formación profesional o del sistema universitario, la acreditación de que las personas trabajadoras están matriculadas»
    The Statute asks for the lack of an earlier contract only of whoever has another degree; for these studies the regulation asks it of everybody:
    [RD:2025:1065 art. 6] «la celebración del contrato exigirá que la persona trabajadora no haya celebrado otro contrato formativo previo con una
    formación similar, del mismo nivel formativo y en el mismo sector productivo» The months in the same post count also «la puesta a disposición por
    una empresa de trabajo temporal». Age: `ageLimitByAct` and `ageLimitByRegulation`. -/
def dualAllowed (pr : Programme) (qualified sameLevelAndSectorBefore enrolled : Bool) (monthsInSamePostBefore : Nat) (ageOk : Bool) : Bool :=
  let studies := pr = .vocational || pr = .university
  (!qualified || studies) && (!studies || (enrolled && !sameLevelAndSectorBefore)) && decide (monthsInSamePostBefore ≤ 6) && ageOk

/-- An earlier contract for like training bars the student without any degree too. -/
theorem second_like_contract_barred (q e a : Bool) (m : Nat) : dualAllowed .vocational q true e m a = false := by
  cases q <;> cases e <;> simp [dualAllowed]

/-- Another contract alternated with work on the same course of training. -/
structure OtherDual where
  sameFirm : Bool
  /-- It aims at the same results or activities of the course. -/
  sameResults : Bool
  deriving DecidableEq, Repr

/-- Whether one more contract on the same course can be made, given the others. The sum of all is limited too (`monthsLeft`).
    [RDLEG:2015:2 art. 11] «Solo podrá celebrarse un contrato de formación en alternancia por cada ciclo formativo de formación profesional y
    titulación universitaria, certificado de profesionalidad o itinerario de especialidades formativas» «No obstante, podrán formalizarse contratos
    de formación en alternancia con varias empresas en base al mismo ciclo» [RD:2025:1065 art. 6] «siempre que dichos contratos se suscriban con
    distintas empresas y respondan a distintos resultados formativos vinculados al mismo proceso» -/
def furtherDual (others : List OtherDual) : Bool := others.all (fun o => !o.sameFirm && !o.sameResults)

/-- Whether trainees may be hired while the firm has contracts suspended or hours cut under arts. 47 and 47 bis. [RDLEG:2015:2 art. 11] «podrán
    concertar contratos formativos siempre que las personas contratadas bajo esta modalidad no sustituyan funciones o tareas realizadas habitualmente
    por las personas afectadas por las medidas de suspensión o reducción de jornada» -/
def allowedDuringSuspension (measuresInForce takesTheirTasks : Bool) : Bool := !(measuresInForce && takesTheirTasks)

/-- Highest age by the Statute, which speaks of certificates of levels 1 and 2 and of programmes public or private.
    [RDLEG:2015:2 art. 11] «el contrato solo podrá ser concertado con personas de hasta treinta años» «Los límites de edad y en la duración máxima del
    contrato formativo no serán de aplicación cuando se concierte con personas con discapacidad o con los colectivos en situación de exclusión
    social» -/
def ageLimitByAct (pr : Programme) (p : Person) : Option Nat :=
  if p.wider then none else match pr with
    | .privateCatalogue | .publicCatalogue => some 30
    | _ => none

/-- Highest age by the regulation. [RD:2025:1065 art. 6] «Cuando se suscriba en el marco de programas privados de empleo–formación que formen parte
    del Catálogo de Especialidades Formativas del Sistema Nacional de Empleo, el contrato solo se podrá celebrar con personas de hasta treinta años,
    inclusive. No obstante, no será de aplicación el límite máximo de edad cuando el contrato se concierte con personas con discapacidad, con
    capacidad intelectual límite o con los colectivos en situación de exclusión social»
    [RD:2025:1065 art. da-1] «no resultarán de aplicación los límites de edad y de duración de los artículos 6.1.b) y 7.1» in public programmes. -/
def ageLimitByRegulation (pr : Programme) (p : Person) : Option Nat :=
  if p.wider then none else if pr = .privateCatalogue then some 30 else none

/-- FINDING: for public programmes the regulation lifts an age limit that the Statute sets. The Statute names programmes public or private; the
    regulation keeps the thirty years for the private ones and says of the public ones that the limit does not apply. A person of forty in a public
    programme is outside the act and inside the regulation. [RDLEG:2015:2 art. 11] «programas públicos o privados de formación en alternancia de
    empleo–formación, que formen parte del Catálogo de especialidades formativas del Sistema Nacional de Empleo» -/
theorem age_in_public_programmes :
    ageLimitByAct .publicCatalogue ⟨false, false⟩ = some 30 ∧ ageLimitByRegulation .publicCatalogue ⟨false, false⟩ = none ∧
    ∀ p, ageLimitByAct .privateCatalogue p = ageLimitByRegulation .privateCatalogue p := by
  refine ⟨by decide, by decide, fun p => ?_⟩
  simp [ageLimitByAct, ageLimitByRegulation]

/-- Last day on which a contract for practice can be concluded. [RDLEG:2015:2 art. 11] «deberá concertarse dentro de los tres años, o de los cinco
    años si se concierta con una persona con discapacidad, siguientes a la terminación de los correspondientes estudios» For studies abroad the
    regulation counts from the recognition of the degree: [RD:2025:1065 art. 21] «cuando tal requisito sea exigible para el ejercicio profesional» -/
def practiceUntil (studiesEnded : Date) (disability : Bool) : Date := civilExpiry studiesEnded (.years (if disability then 5 else 3))

/-- [RDLEG:2015:2 art. 11] «No podrá suscribirse con quien ya haya obtenido experiencia profesional o realizado actividad formativa en la misma
    actividad dentro de la empresa por un tiempo superior a tres meses, sin que se computen a estos efectos los periodos de formación o prácticas que
    formen parte del currículo exigido para la obtención de la titulación o certificado que habilita esta contratación.»
    `monthsBefore`: without the periods of the curriculum. -/
def practiceAllowed (studiesEnded concluded : Date) (disability hasDegree : Bool) (monthsBefore : Nat) : Bool :=
  hasDegree && decide (concluded ≤ practiceUntil studiesEnded disability) && decide (monthsBefore ≤ 3)

/-- Whether the firm may still take the person into the same post for practice under another degree: the months already spent there count whatever
    the degree. [RDLEG:2015:2 art. 11] «Tampoco se podrá estar contratado en formación en la misma empresa para el mismo puesto de trabajo por tiempo
    superior a los máximos previstos en el apartado anterior, aunque se trate de distinta titulación o distinto certificado.» `maximum`: that of
    `limits`. -/
def samePostAllowed (monthsInTrainingThere newMonths maximum : Nat) : Bool := decide (monthsInTrainingThere + newMonths ≤ maximum)

/-! ## How long -/

/-- Shortest and longest duration in months; `none`: no maximum.
    [RDLEG:2015:2 art. 11] «con un mínimo de tres meses y un máximo de dos años» «La duración de este contrato no podrá ser inferior a seis meses ni
    exceder de un año.» [RD:2025:1065 art. 7] «el límite del apartado 1 podrá ampliarse un año, de acuerdo con las previsiones específicas incluidas
    en el plan formativo individual y en el convenio de cooperación» [RD:2025:1065 art. 22] «la duración máxima podrá ampliarse hasta los dos años,
    previa justificación de la necesidad» «salvo disposición en contrario en convenio colectivo» for prolongations. `extended`: the wider limit is
    planned or justified. -/
def limits (k : Kind) (pr : Programme) (p : Person) (extended : Bool) : Nat × Option Nat :=
  match k with
  | .dual => (3, if pr = .publicCatalogue then none else some (if p.wider && extended then 36 else 24))
  | .practice => (6, some (if p.wider && extended then 24 else 12))

/-- For practice an agreement of the sector may set the length only between those limits; for the same degree all contracts count, with any firm.
    [RDLEG:2015:2 art. 11] «Ninguna persona podrá ser contratada en la misma o distinta empresa por tiempo superior a los máximos previstos en el
    apartado anterior en virtud de la misma titulación o certificado profesional.» «salvo que al ser contratado por primera vez mediante un contrato
    para la realización de práctica profesional la persona trabajadora estuviera ya en posesión del título superior de que se trate» For training
    alternated with work the contracts with several firms on one programme share the maximum: [RD:2025:1065 art. 6] «La suma total de la duración de
    todos los contratos vinculados al mismo proceso formativo no podrá exceder el límite previsto en el artículo 7.» -/
def monthsLeft (k : Kind) (pr : Programme) (p : Person) (extended : Bool) (used : Nat) : Option Nat := (limits k pr p extended).2.map (· - used)

/-- Nobody has more than two years of practice contracts on one degree. -/
theorem practice_at_most_two_years (pr : Programme) (p : Person) (e : Bool) (u n : Nat) (h : monthsLeft .practice pr p e u = some n) :
    n + min u 24 ≤ 24 := by
  simp only [monthsLeft, limits, Option.map_some, Option.some.injEq] at h
  split at h <;> omega

/-- Events that stop the count of the duration. [RDLEG:2015:2 art. 11] «Las situaciones de incapacidad temporal, nacimiento, adopción, guarda con
    fines de adopción, acogimiento, riesgo durante el embarazo, riesgo durante la lactancia, violencia de género, interrumpirán el cómputo de la
    duración del contrato.» [RD:2025:1065 art. 28] «que tengan un efecto suspensivo del contrato» In public programmes nothing stops it:
    [RD:2025:1065 art. da-1] «no interrumpirán el cómputo de la duración del contrato» No agreement is needed, unlike for the trial. -/
def lastDay (pr : Programme) (planned : Date) (daysSuspended : Nat) : Date :=
  if pr = .publicCatalogue then planned else planned.addDays daysSuspended

/-! ## Work and pay -/

/-- Greatest part of the longest working time that is worked, in the first and the second year, in basis points. [RDLEG:2015:2 art. 11] «no podrá ser
    superior al 65 por ciento, durante el primer año, o al 85 por ciento, durante el segundo, de la jornada máxima prevista en el convenio
    colectivo de aplicación en la empresa, o, en su defecto, de la jornada máxima legal» For a third year, which only the regulation knows, no
    figure is set. -/
def dualWork : Nat → Option BasisPoints
  | 1 => some 6500
  | 2 => some 8500
  | _ => none

/-- Longest effective work a year, in hours. -/
def dualHours (year fullYearHours : Nat) : Option Nat := (dualWork year).map (applyBpsFloor fullYearHours)

/-- Smallest part of the pay of the group, in basis points. -/
def dualPayRate : Nat → Option BasisPoints
  | 1 => some 6000
  | 2 => some 7500
  | _ => none

/-- Least pay by the Statute; `groupPay` and `minimumWage` in proportion to the effective work.
    [RDLEG:2015:2 art. 11] «La retribución será la establecida para estos contratos en el convenio colectivo de aplicación. En defecto de previsión
    convencional, la retribución no podrá ser inferior al sesenta por ciento el primer año ni al setenta y cinco por ciento el segundo, respecto de
    la fijada en convenio para el grupo profesional y nivel retributivo correspondiente a las funciones desempeñadas, en proporción al tiempo de
    trabajo efectivo. En ningún caso la retribución podrá ser inferior al salario mínimo interprofesional en proporción al tiempo de trabajo
    efectivo.» `agreementPay`: what the agreement sets for these contracts, if it does. -/
def dualPayByAct (year : Nat) (agreementPay : Option NatCents) (groupPay minimumWage : NatCents) : Option NatCents :=
  match agreementPay with
  | some p => some (max p minimumWage)
  | none => (dualPayRate year).map (fun r => max (applyBpsFloor groupPay r) minimumWage)

/-- Least pay by the regulation. [RD:2025:1065 art. 9] «La retribución del contrato de formación en alternancia será la establecida para estos
    contratos en el convenio colectivo de aplicación y, como mínimo, no podrá ser inferior al sesenta por ciento el primer año ni al setenta y cinco
    por ciento el segundo» -/
def dualPayByRegulation (year : Nat) (agreementPay : Option NatCents) (groupPay minimumWage : NatCents) : Option NatCents :=
  (dualPayRate year).map (fun r => max (max (agreementPay.getD 0) (applyBpsFloor groupPay r)) minimumWage)

/-- FINDING: the regulation gives a floor to collective agreements that the Statute does not. By the Statute the sixty and seventy-five per cent hold
    only where the agreement sets no pay for these contracts; by the regulation they hold for the agreement too. An agreement that pays 1 300 € where
    the group earns 2 400 € is good for the one and 140 € short for the other. -/
theorem agreement_below_sixty_per_cent :
    dualPayByAct 1 (some (euros 1300)) (euros 2400) (euros 800) = some (euros 1300) ∧
    dualPayByRegulation 1 (some (euros 1300)) (euros 2400) (euros 800) = some (euros 1440) := by decide

/-- Without a rule in the agreement both texts give the same. -/
theorem same_pay_without_agreement (y : Nat) (g m : NatCents) : dualPayByAct y none g m = dualPayByRegulation y none g m := by
  simp [dualPayByAct, dualPayByRegulation]

/-- The regulation never asks for less than the Statute, in the two years that both know. -/
theorem regulation_not_below_act (y : Nat) (a : Option NatCents) (g m x z : NatCents)
    (h : dualPayByAct y a g m = some x) (k : dualPayByRegulation y a g m = some z) : x ≤ z := by
  cases a <;> cases hr : dualPayRate y <;> simp [dualPayByAct, dualPayByRegulation, hr] at h k <;> subst h k <;>
    first | exact Nat.le_refl _ | exact Nat.max_le.2 ⟨by omega, by omega⟩

/-- Least pay of professional practice: that of the agreement for these contracts or else that of the group, never below the least pay of training
    alternated with work, nor below the minimum wage. [RDLEG:2015:2 art. 11] «En ningún caso la retribución podrá ser inferior a la retribución mínima
    establecida para el contrato para la formación en alternancia ni al salario mínimo interprofesional en proporción al tiempo de trabajo
    efectivo.» -/
def practicePay (agreementPay : Option NatCents) (groupPay dualMinimum minimumWage : NatCents) : NatCents :=
  max (agreementPay.getD groupPay) (max dualMinimum minimumWage)

/-- What work the trainee may be asked for. -/
inductive Extra where
  | overtime
  /-- Overtime of art. 35.3, to prevent or repair accidents and other extraordinary and urgent damage. -/
  | emergencyWork
  | complementaryHours | nightWork | shiftWork
  deriving DecidableEq, Repr

/-- `onlyThen`: the learning of the plan cannot take place at another time, by the nature of the work.
    [RDLEG:2015:2 art. 11] «no podrán realizar horas complementarias ni horas extraordinarias, salvo en el supuesto previsto en el artículo 35.3.
    Tampoco podrán realizar trabajos nocturnos ni trabajo a turnos. Excepcionalmente, podrán realizarse actividades laborales en los citados
    periodos cuando las actividades formativas para la adquisición de los aprendizajes previstos en el plan formativo no puedan desarrollarse en
    otros periodos, debido a la naturaleza de la actividad.» «Las personas contratadas con contrato de formación para la obtención de práctica
    profesional no podrán realizar horas extraordinarias, salvo en el supuesto previsto en el artículo 35.3.»
    [RD:2025:1065 art. 8] «salvo en el supuesto previsto en el artículo 35.3» «sin perjuicio de lo dispuesto en los artículos 6 y 34»: minors have no
    night work and no overtime in any case: [RDLEG:2015:2 art. 6] «Se prohíbe realizar horas extraordinarias a los menores de dieciocho años.»
    [RD:2025:1065 art. 23] «No obstante, las personas contratadas» «salvo en el supuesto previsto en el artículo 35.3» -/
def Extra.allowed (e : Extra) (k : Kind) (minor onlyThen : Bool) : Bool :=
  match k, e with
  | _, .overtime => false
  | _, .emergencyWork => !minor
  | .dual, .complementaryHours => false
  | .dual, .nightWork => onlyThen && !minor
  | .dual, .shiftWork => onlyThen
  | .practice, .nightWork => !minor
  | .practice, _ => true

/-- No trainee does ordinary overtime, whatever the plan says. -/
theorem no_overtime (k : Kind) (m o : Bool) : Extra.overtime.allowed k m o = false := by cases k <;> rfl

/-! ## How many -/

/-- Greatest number of training contracts at one time in a workplace. [RD:2025:1065 art. 2] «Centros de trabajo de hasta diez personas trabajadoras:
    tres contratos.» «Centros de trabajo de entre once y treinta personas trabajadoras: siete contratos.» «Centros de trabajo de entre treinta y una
    y cincuenta personas trabajadoras: diez contratos.» «Centros de trabajo de más de cincuenta personas trabajadoras: veinte por ciento del total
    de la plantilla.» `staff` without the trainees; [RD:2025:1065 art. 2] «Las personas trabajadoras con discapacidad o con capacidad intelectual
    límite contratadas mediante contratos formativos no serán computadas a efectos del número máximo» An agreement of the sector may lower the figures
    (art. 4). In public programmes there is no maximum: [RD:2025:1065 art. da-1] «no será de aplicación lo dispuesto en el artículo 2 sobre el número
    máximo» Reading adopted: a part of a contract is left out. -/
def maxContracts (staff : Nat) : Nat := if staff ≤ 10 then 3 else if staff ≤ 30 then 7 else if staff ≤ 50 then 10 else staff / 5

/-- A larger workplace never may have fewer trainees. -/
theorem maxContracts_mono (a b : Nat) (h : a ≤ b) : maxContracts a ≤ maxContracts b := by
  unfold maxContracts; repeat' split
  all_goals omega

/-- One employee may have three trainees; a workplace of fifty-one no more than one of thirty-one. -/
theorem maxContracts_example : [1, 10, 11, 31, 50, 51, 54, 55, 100].map maxContracts = [3, 3, 7, 10, 10, 10, 10, 11, 20] := by decide

/-- Trainees that one tutor of the firm may have. [RD:2025:1065 art. 14] «a un máximo de cinco personas trabajadoras con contratos formativos, o de
    tres en centros de trabajo de menos de treinta personas trabajadoras» -/
def perTutor (staff : Nat) : Nat := if staff < 30 then 3 else 5

/-- In a workplace of eleven to twenty-nine the seven trainees need three tutors. -/
theorem tutors_needed (s : Nat) (h : 11 ≤ s) (k : s < 30) : 2 * perTutor s < maxContracts s ∧ maxContracts s ≤ 3 * perTutor s := by
  unfold perTutor maxContracts; repeat' split
  all_goals omega

/-! ## Form and end -/

/-- Whether the contract is an ordinary contract for an indefinite time. [RDLEG:2015:2 art. 11] «Los contratos formativos celebrados en fraude de ley
    o aquellos respecto de los cuales la empresa incumpla sus obligaciones formativas se entenderán concertados como contratos indefinidos de carácter
    ordinario.» [RD:2025:1065 art. 31] «se entenderán celebrados por tiempo indefinido de carácter ordinario» No proof to the contrary is mentioned,
    while the lack of writing only raises a presumption (art. 8, `Contracts`). -/
def ordinaryContract (fraud trainingDutiesBroken : Finding) : Option Bool :=
  match fraud, trainingDutiesBroken with
  | .established, _ | _, .established => some true
  | .denied, .denied => some false
  | _, _ => none

/-- Last day to tell the employment office of the contract, its prolongation or its end. [RD:2025:1065 art. 27] «en el plazo de los diez días hábiles
    siguientes a su celebración» -/
def tellOfficeBy (p : Place) (event : Date) : Date := adminDaysExpiry p event 10

/-- Money for a late notice of the end. [RD:2025:1065 art. 29] «La extinción del contrato por expiración del tiempo convenido o sus prórrogas no dará
    lugar a indemnización y requerirá la previa denuncia de cualquiera de las partes, debiendo notificar a la otra parte la terminación del contrato
    con una antelación mínima de quince días. El incumplimiento por la empresa de este plazo dará lugar a una indemnización a la persona trabajadora
    equivalente al salario correspondiente a los días en que dicho plazo se haya incumplido.» Here the notice is due whatever the length, not only
    beyond a year as for other contracts. -/
def lateNoticePay (dailyPay : NatCents) (noticeReceived last : Date) : NatCents :=
  dailyPay * (15 - (noticeReceived.daysBetween last).toNat)

/-- If nobody gives notice and the work goes on. [RD:2025:1065 art. 29] «el contrato se entenderá prorrogado automáticamente hasta su duración máxima.
    Expirada la duración máxima del contrato formativo o incumplidas las condiciones previstas en el artículo 6.1.a) y c), si no hubiera denuncia y se
    continuara en la prestación laboral, el contrato se considerará prorrogado tácitamente por tiempo indefinido, salvo prueba en contrario que
    acredite la naturaleza temporal de la prestación.» `none`: the contract is taken to be indefinite. -/
def workGoesOn (last longest : Date) (stillEnrolledAndUnqualified : Bool) : Option Date :=
  if last < longest && stillEnrolledAndUnqualified then some longest else none

/-- Notice on 24 June 2027 of an end on 30 June: nine days are missing, at 40 € a day. -/
theorem notice_example :
    lateNoticePay (euros 40) ⟨2027, 6, 24⟩ ⟨2027, 6, 30⟩ = euros 360 ∧ lateNoticePay (euros 40) ⟨2027, 6, 15⟩ ⟨2027, 6, 30⟩ = 0 := by decide

/-- A degree obtained on 30 June 2024: until 30 June 2027 the contract can be made, for a person with a disability until 2029. -/
theorem practice_example :
    practiceUntil ⟨2024, 6, 30⟩ false = ⟨2027, 6, 30⟩ ∧ practiceUntil ⟨2024, 6, 30⟩ true = ⟨2029, 6, 30⟩ ∧
    practiceAllowed ⟨2024, 6, 30⟩ ⟨2027, 7, 1⟩ false true 0 = false := by decide

end SpanishLaw.Labour.Training
