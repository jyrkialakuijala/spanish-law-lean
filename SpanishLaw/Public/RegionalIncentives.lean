import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Regional incentives: State grants for investment in the less developed areas

Ley 50/1985 and its regulation (Real Decreto 899/2007). The decree for each area sets its ceilings, minimum size and sectors, so these are inputs. Subsidies in general are in `Public.Subsidies`; the special rules here come first.

COVERS L:1985:50 1-7
COVERS RD:2007:899 1-46
LEFT OUT L:1985:50 1, 2, 4, 6: aims, areas, the council that steers the incentives, supervision
LEFT OUT L:1985:50 3: maximum length of the rebates on contributions
LEFT OUT L:1985:50 7: tax crimes, liability of directors
LEFT OUT RD:2007:899 1-6: aims; how the areas and sectors are fixed
LEFT OUT RD:2007:899 9: which costs can be aided
LEFT OUT RD:2007:899 10, 12: soft loans and rebates and how to count them as a grant
LEFT OUT RD:2007:899 11: the ceiling is in the decree of each area
LEFT OUT RD:2007:899 14: who counts as resident in Spain
LEFT OUT RD:2007:899 15: conflicts of interests; how long a ban lasts
LEFT OUT RD:2007:899 16: duties to inform, keep papers and allow inspection
LEFT OUT RD:2007:899 17-23, 25: offices, their composition and tasks; papers of the application
LEFT OUT RD:2007:899 27: conditions with dates of their own
LEFT OUT RD:2007:899 30: the project binds as granted
LEFT OUT RD:2007:899 33, 35, 36, 38: proof of intermediate conditions, budget, papers for payment
LEFT OUT RD:2007:899 34: report of the region on the proof
LEFT OUT RD:2007:899 37: payments in parts
LEFT OUT RD:2007:899 39: guarantees; who may keep subsidized goods
LEFT OUT RD:2007:899 40, 44: suspension of payment, powers of inspection
LEFT OUT RD:2007:899 41: changes of owner after the end; both answer jointly
LEFT OUT RD:2007:899 45: course of the procedure
LEFT OUT RD:2007:899 46: interest on what is paid back; breaches of other conditions, weighed case by case
-/

namespace SpanishLaw.Public.RegionalIncentives

open SpanishLaw.Core

/-! ## Application before the investment -/

/-- Facts on the start of a project. Buying land, permits and studies are not listed because they do not count.
    [RD:2007:899 art. 8] «La compra de terrenos y los trabajos preparatorios como la obtención de permisos y la realización de estudios previos de viabilidad no se consideran el inicio de los trabajos.» -/
structure Start where
  buildingWork : Option Date
  /-- First firm order of equipment, or other commitment that makes the investment irreversible. -/
  firmCommitment : Option Date
  deriving DecidableEq, Repr

/-- The start is the earlier of the two. [RD:2007:899 art. 8] «o bien el inicio de los trabajos de construcción en la inversión, o bien el primer compromiso en firme para el pedido de equipos u otro compromiso que haga la inversión irreversible, si esta fecha es anterior» -/
def Start.date (s : Start) : Option Date := match s.buildingWork, s.firmCommitment with
  | some a, some b => some (Date.min a b)
  | some a, none => some a
  | none, b => b

/-- The application must come before the start. Reading adopted: a start on the same day is not after the application.
    [RD:2007:899 art. 8] «la inversión solo podrá iniciarse después de la presentación de dicha solicitud» -/
def appliedInTime (applied : Date) (s : Start) : Bool := match s.date with
  | none => true
  | some d => decide (applied < d)

/-- Work may begin the day after applying, at the firm's own risk: the grant may still be refused.
    [RD:2007:899 art. 24] «sin necesidad de esperar a la resolución final que se adopte, siempre que acrediten adecuadamente» «que las mismas no se habían iniciado antes de presentar la solicitud sin que ello prejuzgue la decisión» -/
theorem may_begin_at_once : appliedInTime ⟨2026, 3, 2⟩ ⟨some ⟨2026, 3, 3⟩, none⟩ = true := by decide

/-- A machine ordered in February spoils an application of March though no wall is built before May. -/
theorem an_order_is_a_start : appliedInTime ⟨2026, 3, 2⟩ ⟨some ⟨2026, 5, 4⟩, some ⟨2026, 2, 16⟩⟩ = false := by decide

/-! ## The project -/

inductive Kind where
  | newEstablishment | extension | modernization
  /-- Technical renewal of machines already written off, without a fundamental change of product or process; works required by law. -/
  | replacement
  deriving DecidableEq, Repr

structure Project where
  kind : Kind
  /-- Creates new jobs. -/
  createsJobs : Bool
  keepsExistingJobs : Bool
  /-- The further conditions of its kind: real growth of capacity; or a large part of the assets, advanced machines and new products or process. -/
  kindConditions : Finding
  approvedInvestment : NatCents
  /-- Least size, by the decree of the area. -/
  minimumInvestment : NatCents
  sectorAdmitted : Bool
  viable : Finding
  /-- What the firm finances itself (*autofinanciación*), measured here against the approved investment. The grant may ask for a level of equity besides. -/
  ownFunds : NatCents
  /-- Least own funding by the decree of the area, in basis points. -/
  ownFundsRateOfArea : BasisPoints
  /-- Without the aid it would not be done, or only less, otherwise or elsewhere. A large firm must back this with documents. -/
  incentiveEffectShown : Finding
  start : Start
  applied : Date
  deriving DecidableEq, Repr

/-- [RD:2007:899 art. 7] «las inversiones que den origen a la iniciación de una actividad empresarial y además creen nuevos puestos de trabajo» «los proyectos de ampliación deberán conllevar la creación de nuevos puestos de trabajo y el mantenimiento de los existentes» «Que se mantengan los puestos de trabajo existentes.» «Quedan excluidas del ámbito de los proyectos promocionables los
    referidos a inversiones de sustitución.» -/
def Project.jobsFit (p : Project) : Bool := match p.kind with
  | .newEstablishment => p.createsJobs
  | .extension => p.createsJobs && p.keepsExistingJobs
  | .modernization => p.keepsExistingJobs
  | .replacement => false

/-- Whether the project may be aided at all. The assessments that no rule can make are inputs. To be aided is still not a right: the council weighs the projects.
    [RD:2007:899 art. 7] «sean de importe no inferior a los mínimos que se establezcan en los Reales Decretos de delimitación»
    [RD:2007:899 art. 8] «Juzgarse viables técnica, económica y financieramente» «no inferior al que se especifique en los Reales Decretos de delimitación y en cualquier caso igual o superior al 25 por ciento» «La ayuda debe tener un efecto incentivador» -/
def Project.eligible (p : Project) : Bool :=
  p.jobsFit && p.kindConditions.isEstablished && decide (p.minimumInvestment ≤ p.approvedInvestment) && p.sectorAdmitted && p.viable.isEstablished &&
    decide (p.approvedInvestment * max 2500 p.ownFundsRateOfArea ≤ 10000 * p.ownFunds) && p.incentiveEffectShown.isEstablished && appliedInTime p.applied p.start

theorem replacement_never (p : Project) (h : p.kind = .replacement) : p.eligible = false := by simp [Project.eligible, Project.jobsFit, h]
theorem late_application_never (p : Project) (h : appliedInTime p.applied p.start = false) : p.eligible = false := by simp [Project.eligible, h]

/-- What bars the applicant. [RD:2007:899 art. 15] «Haber sido condenadas mediante sentencia firme a la pena de pérdida de la posibilidad de obtener subvenciones» «hallarse declarados en concurso, salvo que en este haya adquirido la eficacia un convenio» «No hallarse al corriente en el cumplimiento de las obligaciones tributarias o frente a la Seguridad Social» «contar con accionistas o estar
    participadas por otras empresas con sede social en un paraíso fiscal» «No hallarse al corriente de pago de obligaciones por reintegro de subvenciones.» -/
structure Applicant where
  sentencedToLoseGrants : Bool
  insolvent : Bool
  compositionInForce : Bool
  taxesAndContributionsPaid : Bool
  taxHavenLinks : Bool
  owesRepaymentOfGrants : Bool
  /-- Any other bar of the article: disqualified by the insolvency court, contract ended by its fault, conflict of interests, sanction. -/
  otherBar : Bool
  deriving DecidableEq, Repr
/-- Reading adopted: a composition in force lifts the bar only of the declared insolvency, which is what `insolvent` stands for. -/
def Applicant.barred (a : Applicant) : Bool :=
  a.sentencedToLoseGrants || (a.insolvent && !a.compositionInForce) || !a.taxesAndContributionsPaid || a.taxHavenLinks || a.owesRepaymentOfGrants || a.otherBar

/-- Most that can be granted here when other public or private aid goes to the same project. `ceiling`: of the area, in basis points of the approved investment.
    [L:1985:50 art. 3] «Ningún proyecto acogido a la presente Ley podrá percibir otras ayudas financieras, cualquiera que sea su naturaleza y el órgano que las conceda, excepto las que reglamentariamente se determinen, que acumuladas a las anteriores sobrepasen un tope máximo»
    [RD:2007:899 art. 13] «que acumuladas a las del artículo 10, sobrepasen los topes máximos de ayuda sobre la inversión aprobada» «deberá modificarse de oficio el porcentaje de ayuda» -/
def room (approvedInvestment : NatCents) (ceiling : BasisPoints) (otherAid : NatCents) : NatCents := applyBpsFloor approvedInvestment ceiling - otherAid

theorem aid_never_above_ceiling (i o : NatCents) (c : BasisPoints) (h : o ≤ applyBpsFloor i c) : room i c o + o = applyBpsFloor i c := by
  unfold room; dsimp only [NatCents] at *; omega

/-! ## Grant -/

inductive Grantor where
  | ministry
  /-- *Comisión Delegada del Gobierno para Asuntos Económicos*. -/
  | economicCommittee
  deriving DecidableEq, Repr
/-- By the act, as worded since 2008. [L:1985:50 art. 5] «en los que la inversión exceda de 15.000 miles de euros, la concesión corresponderá a la Comisión Delegada del Gobierno para Asuntos Económicos» -/
def grantor (investment : NatCents) : Grantor := if euros 15000000 < investment then .economicCommittee else .ministry
/-- By the regulation of 2007, never adapted. [RD:2007:899 art. 26] «exceda de seis millones diez mil ciento veintiún euros» -/
def grantorByRegulation (investment : NatCents) : Grantor := if euros 6010121 < investment then .economicCommittee else .ministry

/-- FINDING: act and regulation name different bodies for every investment above 6 010 121 and up to 15 million euros, and for no other. The act prevails, so the ministry decides. (Reading: the "inversión" of the act and the "inversión subvencionable" of the regulation are the same sum.) -/
theorem regulation_names_the_wrong_body (i : NatCents) : grantor i ≠ grantorByRegulation i ↔ euros 6010121 < i ∧ i ≤ euros 15000000 := by
  unfold grantor grantorByRegulation; dsimp only [NatCents] at *
  have e1 : euros 15000000 = 1500000000 := rfl
  have e2 : euros 6010121 = 601012100 := rfl
  rw [e1, e2]
  split <;> split <;> simp only [ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, false_iff, true_iff] <;> omega

/-- Silence. [RD:2007:899 art. 26] «será el de seis meses computados desde la fecha en que la solicitud haya tenido entrada en el registro del Ministerio de Economía y Hacienda» «podrá entenderse desestimada la solicitud»
    [RD:2007:899 art. 32] «Transcurrido dicho plazo sin resolver el interesado podrá entender estimada su petición, salvo las modificaciones del proyecto inicial que supongan variación en los incentivos a las que se refiere el apartado 2 del artículo anterior, en cuyo caso, transcurrido dicho plazo, se entenderán desestimadas» -/
inductive Petition where
  | grant
  /-- Later change of the project; whether it changes the incentives in the sense of paragraph 2 of the article before, that is by more than what the directorate may decide (`cutDecidedBy`). -/
  | change (changesIncentives : Bool)
  deriving DecidableEq, Repr
def answerDueBy (p : Place) (received : Date) : Date := adminExpiry p received (.months 6)
/-- Whether silence means yes. -/
def Petition.silenceGrants : Petition → Bool
  | .grant => false | .change c => !c

/-- Steps after the grant: acceptance; entry in the register of companies; proof of it to the region, later for a company still being formed; papers of the new company and its own ratification.
    [RD:2007:899 art. 27] «en un plazo máximo de quince días hábiles desde su notificación» «declarará decaído en sus derechos al titular, quedando sin efecto la concesión»
    [RD:2007:899 art. 29] «en el plazo de un mes a contar desde la fecha de la aceptación de la concesión» «dentro de los cuatro meses siguientes a la aceptación de la correspondiente resolución, salvo en el caso de que se trate de una sociedad en fase de constitución en cuyo caso la acreditación se realizará dentro de los seis meses siguientes a la citada aceptación»
    [RD:2007:899 art. 28] «un plazo de cuatro meses contados a partir de la fecha de aceptación» «Finalizado el plazo establecido en el punto anterior la sociedad dispondrá de un mes» -/
def acceptBy (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 15
def registerBy (p : Place) (accepted : Date) : Date := adminExpiry p accepted (.months 1)
def proveRegistrationBy (p : Place) (accepted : Date) (beingFormed : Bool) : Date := adminExpiry p accepted (.months (if beingFormed then 6 else 4))
def showCompanyBy (p : Place) (accepted : Date) : Date := adminExpiry p accepted (.months 4)
def ratifyBy (p : Place) (accepted : Date) : Date := adminExpiry p (showCompanyBy p accepted) (.months 1)

/-- Who decides on a change of the incentives, the investment or the jobs to be created. Reading adopted: any rise goes to the body that granted, since the directorate's share is written for cuts only. [RD:2007:899 art. 31] «que no excedan del 10 por 100 de los inicialmente aprobados» «deberán solicitarse al menos 2 meses antes del vencimiento de los mismos» «se resolverán por el órgano que aprobó la concesión inicial» «en el plazo máximo de dos meses desde la inscripción de la escritura pública» -/
inductive ChangeDecider where
  | directorateGeneral | grantingBody
  deriving DecidableEq, Repr
def cutDecidedBy (approved now : Nat) (changesActivity : Bool) : ChangeDecider := if changesActivity ∨ approved < now ∨ 10 * approved < 100 * (approved - now) then .grantingBody else .directorateGeneral
/-- The day `n` months before, for `n` up to 12. -/
def monthsBefore (d : Date) (n : Nat) : Date := Date.addMonths ⟨d.year - 1, d.month, d.day⟩ (12 - n)
/-- Last day to ask for more time. -/
def askExtensionBy (deadline : Date) : Date := monthsBefore deadline 2

/-! ## After the end of the term of the grant (*fin de vigencia*) -/

inductive Size where
  | large | smallOrMedium
  deriving DecidableEq, Repr
/-- [RD:2007:899 art. 16] «en condiciones normales de funcionamiento durante un periodo mínimo de cinco años, si es una gran empresa, y tres años si es una pequeña o mediana empresa, a partir de la fecha de fin de vigencia» «Mantener los puestos de trabajo exigidos en los términos de la Resolución Individual, durante un período mínimo de dos años»
    [RD:2007:899 art. 42] «al mantenimiento durante dos años desde la fecha de fin de vigencia de los puestos de trabajo exigidos» «que no se produzca sin autorización previa la enajenación o el gravamen de los bienes que componen la misma, salvo lo previsto en el artículo 41» -/
def keepInvestmentUntil (s : Size) (termEnd : Date) : Date := termEnd.addYears (match s with | .large => 5 | .smallOrMedium => 3)
def keepJobsUntil (termEnd : Date) : Date := termEnd.addYears 2

/-- Proof of the conditions; proof of the jobs kept; the window for the second list of the goods.
    [RD:2007:899 art. 34] «Dentro del plazo de los cuatro meses siguientes a la finalización del plazo de vigencia»
    [RD:2007:899 art. 42] «en los cuatro meses siguientes a la fecha de finalización del plazo de los dos años» «En el período comprendido entre los seis y tres meses anteriores a la finalización del plazo para el mantenimiento de las inversiones, el beneficiario deberá presentar, de nuevo» -/
def proveConditionsBy (p : Place) (termEnd : Date) : Date := adminExpiry p termEnd (.months 4)
def proveJobsBy (p : Place) (termEnd : Date) : Date := adminExpiry p (keepJobsUntil termEnd) (.months 4)
def secondListWindow (s : Size) (termEnd : Date) : Date × Date := (monthsBefore (keepInvestmentUntil s termEnd) 6, monthsBefore (keepInvestmentUntil s termEnd) 3)

/-- A small firm whose term ends on 30 June 2026. -/
theorem small_firm_calendar : keepInvestmentUntil .smallOrMedium ⟨2026, 6, 30⟩ = ⟨2029, 6, 30⟩ ∧ keepJobsUntil ⟨2026, 6, 30⟩ = ⟨2028, 6, 30⟩ ∧
    secondListWindow .smallOrMedium ⟨2026, 6, 30⟩ = (⟨2028, 12, 30⟩, ⟨2029, 3, 30⟩) := by decide

/-- The administration may inspect for four years. From when, the regulation no longer says: the words that let them run from the last condition were annulled by the Supreme Court (judgment of 7 December 2015), so the start is an input. Each formal act interrupts them.
    [RD:2007:899 art. 43] «podrán realizarse hasta transcurridos cuatro años» «Este plazo se interrumpirá» «sin perjuicio de las competencias que la legislación atribuye a otros órganos» -/
def inspectionUntil (startOrLastInterruption : Date) : Date := startOrLastInterruption.addYears 4

/-- The procedure lapses if not decided and notified in twelve months; a new one may follow within the limitation. [RD:2007:899 art. 45] «será de 12 meses desde la fecha del acuerdo de iniciación» «se producirá la caducidad del procedimiento» -/
def procedureLapses (opened today : Date) : Bool := decide (opened.addMonths 12 < today)

/-! ## Breach and repayment -/

/-- Shares of breach in ten-thousandths. One condition on the size of the investment: in proportion, but all when more than half is missing.
    [RD:2007:899 art. 46] «se determinará proporcionalmente a la inversión dejada de practicar o practicada indebidamente. Si el incumplimiento superara el 50 por 100 el alcance del incumplimiento será total.» -/
def investmentBreach (required done : NatCents) : BasisPoints :=
  if required ≤ done then 0 else if required < 2 * (required - done) then 10000 else 10000 * (required - done) / required

theorem half_missing_costs_half_and_a_cent_more_all : investmentBreach (euros 1000000) (euros 500000) = 5000 ∧ investmentBreach (euros 1000000) (euros 500000 - 1) = 10000 := by decide

/-- The investment was made but not kept in use for the five or three years: in proportion to the part not kept and to the time, and all above one half. Reading adopted: the two shares are multiplied.
    [RD:2007:899 art. 46] «el alcance del incumplimiento se determinará de forma proporcional a la inversión no mantenida y al período durante el cual se hayan incumplido los requisitos. Si el incumplimiento superara el 50 por 100 el alcance del incumplimiento será total.» -/
def upkeepBreach (investment notKept : NatCents) (monthsBroken monthsOwed : Nat) : BasisPoints :=
  let missing := notKept * monthsBroken
  let owed := investment * monthsOwed
  if owed < 2 * missing then 10000 else 10000 * missing / owed

/-- A large firm that closes the whole plant with a year of the five to go loses a fifth; with three years to go, all. -/
theorem closing_early : upkeepBreach (euros 1000000) (euros 1000000) 12 60 = 2000 ∧ upkeepBreach (euros 1000000) (euros 1000000) 36 60 = 10000 := by decide

/-- The jobs to be kept and created, at the end of one of the two periods. -/
structure Jobs where
  toKeep : Nat
  toCreate : Nat
  atEnd : Nat
  /-- Average of all jobs over the period, in hundredths of a job. -/
  averageHundredths : Nat
  /-- Share missing by the monthly comparison, in ten-thousandths. A month above the duty does not make up for a month below. -/
  missing : BasisPoints
  /-- Jobs were destroyed as the result. -/
  destroyed : Bool
  deriving DecidableEq, Repr
/-- [RD:2007:899 art. 46] «no se compensará con los puestos que no se hayan mantenido o creado en otros periodos mensuales distintos» «que ni el nivel de empleo en el momento de la finalización de cada periodo ni el empleo medio computando la totalidad de los puestos de trabajo mantenidos durante el periodo considerado, sea inferior al nivel de empleo a mantener» «no sea inferior al nivel de
    empleo a mantener fijado en la resolución más la mitad del empleo a crear» «Si no se respetasen los requisitos establecidos en los dos párrafos anteriores, el incumplimiento excediera del 50 por 100 o tuviera como resultado la destrucción de empleo, el alcance del incumplimiento será total.» -/
def Jobs.breach (j : Jobs) : BasisPoints :=
  if j.atEnd < j.toKeep ∨ j.averageHundredths < 100 * j.toKeep ∨ 2 * j.atEnd < 2 * j.toKeep + j.toCreate ∨ 5000 < j.missing ∨ j.destroyed then 10000 else j.missing

/-- Forty jobs to keep and ten to create: with 45 on the last day the loss is only the share missing, with 44 it is the whole grant. -/
theorem one_job_on_the_last_day : (Jobs.mk 40 10 45 4500 2000 false).breach = 2000 ∧ (Jobs.mk 40 10 44 4500 2000 false).breach = 10000 := by decide

/-- Several breaches: a hundred less the product of the shares kept, with fractions kept to the end as numerator and denominator in ten-thousandths.
    [RD:2007:899 art. 46] «se obtendrá restando de 100 el producto del grado de cumplimiento, en tanto por cien, de todas y cada una de las condiciones» -/
def keptShare : List BasisPoints → Nat × Nat
  | [] => (1, 1)
  | b :: rest => let r := keptShare rest; ((10000 - b) * r.1, 10000 * r.2)

/-- What of the grant remains. Nothing on a total breach, and nothing when at most 35 per cent would remain.
    [RD:2007:899 art. 46] «Cuando el importe resultante de los incentivos no supere el 35 por 100 de los inicialmente aprobados.» «reduciendo la subvención concedida en el porcentaje del alcance del incumplimiento» -/
def grantAfter (grant : NatCents) (breaches : List BasisPoints) (alwaysTotal : Bool) : NatCents :=
  let k := keptShare breaches
  if alwaysTotal ∨ 100 * k.1 ≤ 35 * k.2 then 0 else grant * k.1 / k.2

/-- Breaches that cost the whole grant whatever their size (besides those of `Jobs.breach` and `investmentBreach`).
    [RD:2007:899 art. 46] «En todo caso, el alcance del incumplimiento será total en los siguientes casos: a) Obtener la subvención sin reunir las condiciones requeridas para ello.» «Cuando no se acredite el nivel de autofinanciación mínimo» «Carecer de los permisos, licencias o autorizaciones» «Cuando el beneficiario no acredite que se encuentra al corriente de sus obligaciones tributarias» «Cuando no
    se cumplan los plazos previstos en la resolución de concesión para la acreditación del cumplimiento de condiciones» «Cuando no se comuniquen las incidencias en la titularidad» «La no presentación en el plazo señalado de los inventarios de bienes» -/
inductive TotalBreach where
  | conditionsNeverMet | ownFundingNotShown | purposeMissed | noRegistration | noPermits | taxesNotShownPaid | noCooperation | barredDuringTerm | belowMinimumOfArea | proofLate | hiddenAidAboveCeiling
  | changeOfOwnerNotReported | listOfGoodsNotFiled
  deriving DecidableEq, Repr

/-- FINDING: a breach of one half of the investment leaves half of the grant, but two breaches of 40 and 45 per cent, each milder, leave nothing: 33 per cent would remain and that is under the floor. -/
theorem two_mild_breaches_cost_all : grantAfter (euros 100000) [5000] false = euros 50000 ∧ grantAfter (euros 100000) [4000, 4500] false = 0 := by decide

/-- FINDING: a list of goods filed a day late costs as much as never having built the plant, while a fifth of the investment missing costs a fifth. The article on the list itself says only that it "could" lead to the loss.
    [RD:2007:899 art. 42] «podría dar lugar a la declaración de pérdida de la subvención concedida» -/
theorem late_paper_costs_all (g : NatCents) : grantAfter g [] true = 0 ∧ grantAfter (euros 100000) [2000] false = euros 80000 := ⟨by unfold grantAfter; simp only [true_or, ite_true], by decide⟩

/-- A breach by its own fault may also cost a fine of one to three times the benefits; the regulation has no rule on it. [L:1985:50 art. 7] «El incumplimiento, por razones imputables al beneficiario» «y a una multa del tanto al triple de la cuantía de dichos beneficios, en función de la gravedad del incumplimiento» -/
def fineRange (benefits : NatCents) : NatCents × NatCents := (benefits, 3 * benefits)

end SpanishLaw.Public.RegionalIncentives
