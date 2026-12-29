import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Social security: registration, contributions and void agreements

General Act on Social Security (Real Decreto Legislativo 8/2015) and the regulation on registration (Real Decreto 84/1996), for employees of the general
scheme (*Régimen General*). The yearly bases and rates stand in the budget act and are inputs.

COVERS RDLEG:2015:8 3, 15-16, 18, 24, 27-28, 30, 43-44, 53, 139-145, 147-149, 151, 164
LEFT OUT RDLEG:2015:8 27: bankruptcy proceedings (para. 2)
LEFT OUT RDLEG:2015:8 18: joint liability for contributions
LEFT OUT RDLEG:2015:8 139, 144: rules for the authorities; rebate of 75 per cent of the common contributions for sick workers of 62 and more
LEFT OUT RDLEG:2015:8 148: limits for several jobs and for work by the day or hour
LEFT OUT RDLEG:2015:8 153-bis: bases during a lay-off
LEFT OUT RDLEG:2015:8 145: rates; the budget act fixes them
LEFT OUT RDLEG:2015:8 147: pay in kind, travel money and unused holidays, but for the general rule; other modes of settlement
LEFT OUT RDLEG:2015:8 12, 136: only the relatives of the employer and the directors of companies are taken from here
LEFT OUT RD:1996:84 32, 35: special time limits by authorization, effects of registration by the authority of its own motion
-/

namespace SpanishLaw.Labour.Contributions

open SpanishLaw.Core

/-! ## Agreements about social security -/

/-- What a clause of a contract or of a collective agreement tries to do. -/
inductive Clause where
  | workerGivesUpRight           -- renounces benefits, registration or any other right of the act
  | workerPaysEmployersShare     -- in whole or in part
  | changesContributionBase      -- e.g. declares part of the wage outside the base
  | insuresSafetySurcharge       -- covers, sets off or passes on the surcharge of art. 164
  /-- hands benefits over to another; the act lets it for maintenance of spouse and children and for debts within the social security -/
  | cedesBenefit (maintenanceOrDebtToSystem : Bool)
  | improvesBenefits             -- voluntary improvement paid by the employer
  | otherBargainOnTheSystem      -- any other collective bargain about social security
  deriving DecidableEq, Repr

/-- Whether the clause holds, in an individual contract or a collective agreement alike.
    [RDLEG:2015:8 art. 3] «Será nulo todo pacto, individual o colectivo, por el cual el trabajador renuncie a los derechos que le confiere la presente ley.»
    [RDLEG:2015:8 art. 143] «Será nulo todo pacto, individual o colectivo, por el cual el trabajador asuma la obligación de pagar total o parcialmente la prima o
    parte de cuota a cargo del empresario. Igualmente, será nulo todo pacto que pretenda alterar las bases de cotización que se fijan en el artículo 147.»
    [RDLEG:2015:8 art. 164] «no podrá ser objeto de seguro alguno, siendo nulo de pleno derecho cualquier pacto o contrato que se realice para cubrirla, compensarla o
    trasmitirla»
    [RDLEG:2015:8 art. 44] «no podrán ser objeto de retención, sin perjuicio de lo previsto en el apartado 2, cesión total o parcial, compensación o descuento, salvo en
    los dos casos siguientes: a) En orden al cumplimiento de las obligaciones alimenticias a favor del cónyuge e hijos. b) Cuando se trate de obligaciones contraídas
    por el beneficiario dentro de la Seguridad Social.»
    [RDLEG:2015:8 art. 43] «Sin otra excepción que el establecimiento de mejoras voluntarias, conforme a lo previsto en el apartado anterior, la Seguridad Social no
    podrá ser objeto de contratación colectiva.» -/
def Clause.holds : Clause → Bool
  | .improvesBenefits | .cedesBenefit true => true
  | _ => false

/-- The parties can move the burden of social security in one direction only. Of all bargains about it the improvement alone holds, beside the two cessions that
    the act allows. -/
theorem only_improvements_hold (c : Clause) : c.holds = true ↔ c = .improvesBenefits ∨ c = .cedesBenefit true := by
  cases c with
  | cedesBenefit b => cases b <;> decide
  | _ => decide

/-- Whether a compromise or an arbitration about rights of the social security administration is possible.
    [RDLEG:2015:8 art. 27] «No se podrá transigir judicial ni extrajudicialmente sobre los derechos de la Seguridad Social ni someter a arbitraje las contiendas que se
    susciten respecto de los mismos, sino mediante real decreto acordado en Consejo de Ministros, previa audiencia del Consejo de Estado.» -/
def compromisePossible (royalDecree councilOfStateHeard : Bool) : Bool := royalDecree && councilOfStateHeard

/-! ## Who is insured -/

/-- A relative who works in the business of the employer. -/
structure FamilyWorker where
  /-- spouse, or relative by blood, affinity or adoption up to the second degree -/
  closeRelative : Bool
  livesWithEmployer : Bool
  maintainedByEmployer : Bool
  /-- proof that he is an employee all the same -/
  proofOfEmployment : Bool
  /-- the employer is self-employed and the worker a son or daughter under thirty, or older with special difficulties in finding work -/
  childOfSelfEmployed : Bool
  deriving DecidableEq, Repr

/-- Whether the relative counts as an employee.
    [RDLEG:2015:8 art. 12] «no tendrán la consideración de trabajadores por cuenta ajena, salvo prueba en contrario: el cónyuge, los descendientes, ascendientes y demás
    parientes del empresario, por consanguinidad o afinidad hasta el segundo grado inclusive y, en su caso, por adopción, ocupados en su centro o centros de trabajo,
    cuando convivan en su hogar y estén a su cargo» «Sin perjuicio de lo previsto en el apartado anterior, y de conformidad con lo establecido en la disposición adicional
    décima de la Ley 20/2007, de 11 de julio, del Estatuto del trabajo autónomo, los trabajadores autónomos podrán contratar, como trabajadores por cuenta ajena, a los
    hijos menores de 30 años, aunque convivan con ellos. En este caso, del ámbito de la acción protectora dispensada a los familiares contratados quedará excluida la
    cobertura por desempleo.» -/
def FamilyWorker.isEmployee (f : FamilyWorker) : Bool :=
  f.childOfSelfEmployed || f.proofOfEmployment || !(f.closeRelative && f.livesWithEmployer && f.maintainedByEmployer)

/-- [RDLEG:2015:8 art. 12] «quedará excluida la cobertura por desempleo» -/
def FamilyWorker.unemploymentCover (f : FamilyWorker) : Bool := f.isEmployee && !f.childOfSelfEmployed

/-- Position of someone who works for a company and may own or direct it. -/
structure CompanyPerson where
  controls : Bool          -- controls the company in the sense of art. 305.2.b
  isDirector : Bool        -- member of its administrative body
  runsTheCompany : Bool    -- the office brings direction and management with it
  paid : Bool              -- for that, or as an employee
  deriving DecidableEq, Repr

inductive Scheme where
  | generalFull | generalWithoutUnemployment | outsideGeneral
  deriving DecidableEq, Repr

/-- [RDLEG:2015:8 art. 136] «si el desempeño de este cargo no conlleva la realización de las funciones de dirección y gerencia de la sociedad, ni posean su control en los
    términos previstos por el artículo 305.2.b)» «siempre que no posean su control en los términos previstos por el artículo 305.2.b), cuando el desempeño de su cargo
    conlleve la realización de las funciones de dirección y gerencia de la sociedad, siendo retribuidos por ello o por su condición de trabajadores por cuenta de la misma.
    Estos consejeros y administradores quedarán excluidos de la protección por desempleo y del Fondo de Garantía Salarial.» The rule holds
    «salvo que por razón de su actividad deban quedar comprendidos en el campo de aplicación de algún régimen especial de la Seguridad Social».
    Not modelled: *sociedades laborales* of at most 25 partners, whose directors keep the cover, and relatives of whoever controls the company. -/
def CompanyPerson.scheme (p : CompanyPerson) : Scheme :=
  if p.controls || !p.paid then .outsideGeneral
  else if p.isDirector && p.runsTheCompany then .generalWithoutUnemployment
  else .generalFull

theorem running_director_has_no_unemployment_cover (p : CompanyPerson) (h : p.isDirector) (k : p.runsTheCompany) :
    p.scheme ≠ .generalFull := by
  unfold CompanyPerson.scheme; rw [h, k]; cases p.controls <;> cases p.paid <;> decide

/-! ## Registration (*alta*) and its end (*baja*) -/

/-- Whether the registration of a worker is in time.
    [RDLEG:2015:8 art. 139] «Los empresarios estarán obligados a solicitar la afiliación al Sistema de la Seguridad Social de los trabajadores que ingresen a su servicio, así
    como a comunicar dicho ingreso y, en su caso, el cese en la empresa de tales trabajadores»
    [RD:1996:84 art. 32] «con carácter previo al comienzo de la prestación de servicios por el trabajador, sin que en ningún caso puedan serlo antes de los 60 días naturales
    anteriores al previsto para el inicio de aquella»
    Reading adopted: a request on the day itself is in time only if it comes before work begins, which `beforeWorkBegins` says. -/
def registrationInTime (requested start : Date) (beforeWorkBegins : Bool) : Prop :=
  start.addDays (-60) ≤ requested ∧ (requested < start ∨ (requested = start ∧ beforeWorkBegins = true))

instance (a b : Date) (c : Bool) : Decidable (registrationInTime a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- Last day to report that the work ended or the data changed, in the wording in force from 1 August 2026.
    [RD:1996:84 art. 32] «dentro del plazo de los seis días naturales siguientes al del cese en el trabajo o a aquel en el que la variación se produzca» -/
def deregisterBy (ended : Date) : Date := ended.addDays 6

/-- Day from which a registration works. A late one never works back, unless the first contributions were paid in time.
    [RDLEG:2015:8 art. 140] «La afiliación y altas sucesivas solicitadas fuera de plazo por el empresario o el trabajador no tendrán efecto retroactivo alguno.»
    [RD:1996:84 art. 35] «únicamente surtirán efectos, en orden a los derechos y obligaciones inherentes a dicha situación de alta, a partir del día en que se inicie la
    actividad» «sólo tendrán efectos desde el día en que se formule la solicitud, salvo que, de aplicarse el sistema de autoliquidación de cuotas previsto en el artículo
    19.1 del texto refundido de la Ley General de la Seguridad Social, se haya producido su ingreso dentro de plazo reglamentario, en cuyo caso el alta retrotraerá sus
    efectos a la fecha en que se hayan ingresado las primeras cuotas» -/
def registrationWorksFrom (requested start : Date) (firstContributionsPaidInTime : Option Date) : Date :=
  if requested ≤ start then start
  else match firstContributionsPaidInTime with
    | none => requested
    | some paid => Date.min paid requested

/-- A late request leaves a hole, for which the worker is not registered though he worked. -/
theorem late_request_leaves_hole (requested start : Date) (h : start < requested) :
    registrationWorksFrom requested start none = requested := by
  have : ¬ requested ≤ start := fun k => Int.not_le.2 h k
  simp [registrationWorksFrom, this]

/-- Who may ask for the registration when the employer does not: the worker, at any time.
    [RDLEG:2015:8 art. 16] «podrán los interesados instar directamente su afiliación, alta, baja o variación de datos, sin perjuicio de que se hagan efectivas las
    responsabilidades en que aquellas hubieran incurrido, incluido, en su caso, el pago a su cargo de las prestaciones»
    Membership itself is compulsory and one for life. [RDLEG:2015:8 art. 15] «única para toda su vida y para todo el sistema, sin perjuicio de las altas y bajas en los
    distintos regímenes que lo integran» -/
inductive Applicant where
  | employer | worker | authorityOfItsOwnMotion
  deriving DecidableEq, Repr

def Applicant.mayApply (employerFailed : Bool) : Applicant → Bool
  | .employer => true
  | .worker | .authorityOfItsOwnMotion => employerFailed

/-- Whether a principal must check, before the work begins, that the workers of the contractor are registered.
    [RDLEG:2015:8 art. 16] «Sin perjuicio de lo previsto en el artículo 42 del texto refundido de la Ley del Estatuto de los Trabajadores, los empresarios que contraten o
    subcontraten con otros la realización de obras o servicios correspondientes a la propia actividad de aquellos o que se presten de forma continuada en sus centros de
    trabajo deberán comprobar, con carácter previo al inicio de la prestación» «no será exigible cuando la actividad contratada se refiera exclusivamente a la construcción
    o reparación que pueda contratar el titular de un hogar respecto de su vivienda, así como cuando el propietario de la obra o industria no contrate su realización por
    razón de una actividad empresarial» -/
def mustCheckContractor (ownActivity continuousAtItsCentre ownHome businessPurpose : Bool) : Bool :=
  (ownActivity || continuousAtItsCentre) && !ownHome && businessPurpose

/-! ## The duty to contribute -/

/-- Situations of a worker in which the duty to contribute may stand still.
    [RDLEG:2015:8 art. 144] «La obligación de cotizar nacerá con el inicio de la prestación del trabajo, incluido el período de prueba.» «La obligación de cotizar continuará en
    la situación de incapacidad temporal, cualquiera que sea su causa» «en la de nacimiento y cuidado de menor; en la de riesgo durante el embarazo y en la de riesgo durante
    la lactancia natural» «La obligación de cotizar se suspenderá durante las situaciones de huelga y cierre patronal.»
    [RDLEG:2015:8 art. 153-bis] «la empresa está obligada al ingreso de las cuotas correspondientes a la aportación empresarial» for a lay-off under artt. 47 or 47 bis of the
    Workers' Statute. -/
inductive WorkState where
  | working | trialPeriod | sick | birthLeave | riskSuspension | layoff | onStrike | lockedOut
  deriving DecidableEq, Repr

def dutyToContribute : WorkState → Bool
  | .onStrike | .lockedOut => false
  | _ => true

/-- The trial period changes nothing: a clause that puts registration off until the trial is over is a waiver and void. -/
theorem trial_counts_like_work : dutyToContribute .trialPeriod = dutyToContribute .working ∧ Clause.workerGivesUpRight.holds = false := by
  decide

/-- First day for which nothing more is owed on account of the end. A report in time works from the end of the work; a late one only from the day on which the
    administration learns of it, `reported`. While work goes on no report ends the duty.
    [RDLEG:2015:8 art. 144] «Dicha obligación solo se extinguirá con la solicitud en regla de la baja en el Régimen General al organismo competente de la Administración de la
    Seguridad Social. Sin embargo, dicha comunicación no extinguirá la obligación de cotizar si continuase la prestación de trabajo.»
    [RD:1996:84 art. 35] «extinguirá la obligación de cotizar desde el cese en el trabajo, en la actividad o en las demás situaciones antes indicadas, siempre que se haya
    comunicado en el modelo o medio oficialmente establecido y dentro de los plazos» «En los casos en que no se solicite la baja o ésta se formule fuera del plazo y en modelo
    o medio distinto de los establecidos, no se extinguirá la obligación de cotizar sino hasta el día en que la Tesorería General de la Seguridad Social conozca el cese»
    The parties may prove that the work ended on another day: «los interesados podrán probar, por cualquiera de los medios admitidos en derecho» -/
def dutyEnds (reported workEnded : Date) : Date := if reported ≤ deregisterBy workEnded then workEnded else reported

theorem end_reported_late_costs (r w : Date) (h : ¬ r ≤ deregisterBy w) : dutyEnds r w = r := by simp [dutyEnds, h]

/-- Six days cost nothing, the seventh costs all seven. -/
example : dutyEnds ⟨2026, 10, 6⟩ ⟨2026, 9, 30⟩ = ⟨2026, 9, 30⟩ ∧ dutyEnds ⟨2026, 10, 7⟩ ⟨2026, 9, 30⟩ = ⟨2026, 10, 7⟩ := by decide

/-- A month's contribution, by contingency and by who bears it. Rates come from the budget act.
    [RDLEG:2015:8 art. 141] «La cotización comprenderá dos aportaciones: a) De los empresarios, y b) de los trabajadores.» «No obstante lo dispuesto en los apartados anteriores,
    por las contingencias de accidentes de trabajo y enfermedades profesionales la cotización completa correrá a cargo exclusivamente de los empresarios.» -/
structure Rates where
  employerCommon : BasisPoints
  workerCommon : BasisPoints
  accidents : BasisPoints
  deriving DecidableEq, Repr

def employerShare (r : Rates) (base : NatCents) : NatCents := applyBpsFloor base (r.employerCommon + r.accidents)
def workerShare (r : Rates) (base : NatCents) : NatCents := applyBpsFloor base r.workerCommon

/-- What the employer must pay in, and what of it he may keep back from the wage. `deducted`: he deducted the worker's share when he paid the wage.
    [RDLEG:2015:8 art. 142] «El empresario es sujeto responsable del cumplimiento de la obligación de cotizar e ingresará las aportaciones propias y las de sus trabajadores, en su
    totalidad.» «El empresario descontará a sus trabajadores, en el momento de hacerles efectivas sus retribuciones, la aportación que corresponda a cada uno de ellos. Si no
    efectuase el descuento en dicho momento no podrá realizarlo con posterioridad, quedando obligado a ingresar la totalidad de las cuotas a su exclusivo cargo.» Who deducts and
    does not pay in is liable «sin perjuicio de las responsabilidades penal y administrativa que procedan». -/
def paidIn (r : Rates) (base : NatCents) : NatCents := employerShare r base + workerShare r base
def borneByWorker (r : Rates) (base : NatCents) (deducted : Bool) : NatCents := if deducted then workerShare r base else 0
def borneByEmployer (r : Rates) (base : NatCents) (deducted : Bool) : NatCents := paidIn r base - borneByWorker r base deducted

/-- Nothing is lost: the two burdens make up what is paid in, and forgetting the deduction moves the whole to the employer. -/
theorem burdens_add_up (r : Rates) (b : NatCents) (d : Bool) :
    borneByEmployer r b d + borneByWorker r b d = paidIn r b ∧ borneByEmployer r b false = paidIn r b := by
  cases d <;> simp [borneByEmployer, borneByWorker, paidIn]

/-- Contribution base after its upper and lower limits; the lower one is the minimum wage raised by a sixth.
    [RDLEG:2015:8 art. 147] «estará constituida por la remuneración total, cualquiera que sea su forma o denominación, tanto en metálico como en especie, que con carácter mensual
    tenga derecho a percibir el trabajador o asimilado, o la que efectivamente perciba de ser esta superior» «Las percepciones de vencimiento superior al mensual se prorratearán a
    lo largo de los doce meses del año.»
    [RDLEG:2015:8 art. 19] «como tope mínimo las cuantías del salario mínimo interprofesional vigente en cada momento, incrementadas en un sexto, salvo disposición expresa en
    contrario» «Sin perjuicio de lo indicado en el apartado 1, la cotización correspondiente a las contingencias de accidentes de trabajo y enfermedades profesionales se
    realizará mediante la aplicación de los tipos de cotización establecidos para cada actividad económica» -/
def lowerLimit (minimumWage : NatCents) : NatCents := minimumWage + minimumWage / 6

def contributionBase (entitled received yearlyExtras minimumWage upperLimit : NatCents) : NatCents :=
  min upperLimit (max (lowerLimit minimumWage) (max entitled received + yearlyExtras / 12))

/-- Paying less than what is owed does not lower the base. -/
theorem underpaying_does_not_help (e r x m u : NatCents) (h : r ≤ e) :
    contributionBase e r x m u = contributionBase e e x m u := by
  unfold contributionBase
  rw [Nat.max_eq_left h, Nat.max_self]

/-- Items of pay, by whether they enter the base. Overtime counts only for accidents and has a contribution of its own.
    [RDLEG:2015:8 art. 147] «Únicamente no se computarán en la base de cotización los siguientes conceptos» «Las horas extraordinarias, salvo para la cotización por accidentes de
    trabajo y enfermedades profesionales de la Seguridad Social.» «las mejoras de las prestaciones por incapacidad temporal concedidas por las empresas»
    «No obstante lo dispuesto en el apartado 2.e), el Ministerio de Empleo y Seguridad Social podrá establecer el cómputo de las horas extraordinarias»
    [RDLEG:2015:8 art. 149] «estará sujeta a una cotización adicional por parte de empresarios y trabajadores» -/
inductive Item where
  | wageOrBonus | payInKind | overtime | sickPayImprovement | trainingRequiredByJob
  deriving DecidableEq, Repr

def Item.inBase (accidents : Bool) : Item → Bool
  | .wageOrBonus | .payInKind => true
  | .overtime => accidents
  | .sickPayImprovement | .trainingRequiredByJob => false

/-- Part of a compensation for dismissal that is free of contributions. `statutory` is what the law itself grants; for an end before the conciliation act, and for dismissals on
    economic and similar grounds, the measure is what an unfair dismissal would give (`unfairDismissal`).
    [RDLEG:2015:8 art. 147] «Las indemnizaciones por despido o cese del trabajador estarán exentas en la cuantía establecida con carácter obligatorio en el texto refundido de la Ley
    del Estatuto de los Trabajadores, en su normativa de desarrollo o, en su caso, en la normativa reguladora de la ejecución de sentencias, sin que pueda considerarse como tal la
    establecida en virtud de convenio, pacto o contrato.» «Cuando se extinga el contrato de trabajo con anterioridad al acto de conciliación, estarán exentas las indemnizaciones por
    despido que no excedan de la que hubiera correspondido en el caso de que este hubiera sido declarado improcedente, y no se trate de extinciones de mutuo acuerdo en el marco de
    planes o sistemas colectivos de bajas incentivadas.» «quedará exenta la parte de indemnización percibida que no supere los límites establecidos con carácter obligatorio en el
    mencionado Estatuto para el despido improcedente» -/
def exemptCompensation (paid statutory unfairDismissal : NatCents) (beforeConciliationOrEconomic : Bool) : NatCents :=
  min paid (if beforeConciliationOrEconomic then unfairDismissal else statutory)

/-- What a contract promises beyond the law always enters the base. -/
theorem promised_excess_counts (paid statutory unfair : NatCents) (h : statutory ≤ unfair) (k : unfair < paid) (b : Bool) :
    0 < paid - exemptCompensation paid statutory unfair b := by
  cases b <;> simp only [exemptCompensation, Bool.false_eq_true, ↓reduceIte, NatCents] at * <;> omega

/-- Extra contribution of the employer at the end of a very short fixed-term contract. `exempt`: replacement contracts, agricultural workers, household employees, coal mining, artists.
    [RDLEG:2015:8 art. 151] «Los contratos de duración determinada inferior a 30 días tendrán una cotización adicional a cargo del empresario a la finalización del mismo.»
    «multiplicando por tres la cuota resultante de aplicar a la base mínima diaria de cotización del grupo 8 del Régimen General de la Seguridad Social para contingencias comunes, el
    tipo general de cotización a cargo de la empresa para la cobertura de las contingencias comunes» «Esta cotización adicional no se aplicará a los contratos» named there -/
def shortContractExtra (days : Nat) (exempt : Bool) (dailyMinimumGroup8 : NatCents) (employerCommon : BasisPoints) : NatCents :=
  if days < 30 ∧ ¬ exempt then 3 * applyBpsFloor dailyMinimumGroup8 employerCommon else 0

/-- The extra contribution does not depend on the length: one day costs as much as twenty-nine, and thirty days cost nothing. -/
theorem short_contract_cliff (b : NatCents) (r : BasisPoints) :
    shortContractExtra 1 false b r = shortContractExtra 29 false b r ∧ shortContractExtra 30 false b r = 0 := by
  constructor <;> simp [shortContractExtra]

/-! ## Contributions with a scale of years -/

/-- Rates of the solidarity contribution on pay above the upper limit, in basis points, for the parts up to 10 per cent, up to 50 per cent and beyond.
    [RDLEG:2015:8 art. dt-42] «2025 | 0,92 | 1 | 1,17 // 2026 | 1,15 | 1,25 | 1,46 // 2027 | 1,38 | 1,5 | 1,75 // 2028 | 1,60 | 1,75 | 2,04 // 2029 | 1,83 | 2 | 2,33 // 2030 | 2,06 | 2,25 | 2,63»
    «2045 | 5,50 | 6,00 | 7,00» -/
def solidarityRates (year : Nat) : Option (BasisPoints × BasisPoints × BasisPoints) :=
  match year with
  | 2025 => some (92, 100, 117) | 2026 => some (115, 125, 146) | 2027 => some (138, 150, 175)
  | 2028 => some (160, 175, 204) | 2029 => some (183, 200, 233) | 2030 => some (206, 225, 263)
  | 2031 => some (229, 250, 292) | 2032 => some (252, 275, 321) | 2033 => some (275, 300, 350)
  | 2034 => some (298, 325, 379) | 2035 => some (321, 350, 408) | 2036 => some (344, 375, 438)
  | 2037 => some (367, 400, 467) | 2038 => some (390, 425, 496) | 2039 => some (413, 450, 525)
  | 2040 => some (435, 475, 554) | 2041 => some (458, 500, 583) | 2042 => some (481, 525, 613)
  | 2043 => some (504, 550, 642) | 2044 => some (527, 575, 671)
  | n => if 2045 ≤ n then some (550, 600, 700) else none

/-- Ten thousand times the contribution, for pay `pay` and the upper limit `limit`; one rounding at the end is left to the caller.
    [RDLEG:2015:8 art. 19-bis] «un tipo del 5,5 por ciento a la parte de retribución comprendida entre la base máxima de cotización y la cantidad superior a la referida base máxima en un
    10 por ciento; el tipo del 6 por ciento a la parte de retribución comprendida entre el 10 por ciento superior a la base máxima de cotización y el 50 por ciento; y el tipo del 7 por
    ciento a la parte de retribución que supere el anterior porcentaje» -/
def solidarityScaled (rates : BasisPoints × BasisPoints × BasisPoints) (limit pay : NatCents) : Nat :=
  (min pay (limit + limit / 10) - limit) * rates.1 + (min pay (limit + limit / 2) - (limit + limit / 10)) * rates.2.1 +
    (pay - (limit + limit / 2)) * rates.2.2

/-- Nobody at or below the upper limit pays it. -/
theorem no_solidarity_below_limit (r : BasisPoints × BasisPoints × BasisPoints) (limit pay : NatCents) (h : pay ≤ limit) :
    solidarityScaled r limit pay = 0 := by
  have h1 : min pay (limit + limit / 10) - limit = 0 := by dsimp only [NatCents] at *; omega
  have h2 : min pay (limit + limit / 2) - (limit + limit / 10) = 0 := by dsimp only [NatCents] at *; omega
  have h3 : pay - (limit + limit / 2) = 0 := by dsimp only [NatCents] at *; omega
  simp only [solidarityScaled, h1, h2, h3, Nat.zero_mul]

/-- In every year of the scale the rates grow from part to part, and they end at those of art. 19 bis. -/
theorem solidarity_rates_grow :
    ((List.range 21).all fun i => match solidarityRates (2025 + i) with
      | some (a, b, c) => decide (a < b ∧ b < c)
      | none => false) = true ∧ solidarityRates 2045 = some (550, 600, 700) := by decide

/-- Contribution for equity between the generations, in basis points: total, employer, worker.
    [RDLEG:2015:8 art. dt-43] «En el año 2026, será de 0,90 puntos porcentuales, de los que el 0,75 corresponderá a la empresa y el 0,15 al trabajador. En el año 2027, será de 1 punto
    porcentual, del que el 0,83 corresponderá a la empresa y el 0,17 al trabajador.» «Desde el año 2030 hasta 2050 se mantendrá el mismo porcentaje del 1,2» -/
def equityContribution (year : Nat) : Option (BasisPoints × BasisPoints × BasisPoints) :=
  match year with
  | 2023 => some (60, 50, 10) | 2024 => some (70, 58, 12) | 2025 => some (80, 67, 13) | 2026 => some (90, 75, 15)
  | 2027 => some (100, 83, 17) | 2028 => some (110, 92, 18)
  | n => if 2029 ≤ n ∧ n ≤ 2050 then some (120, 100, 20) else none

theorem equity_parts_add_up (year : Nat) (t e w : BasisPoints) (h : equityContribution year = some (t, e, w)) : t = e + w := by
  unfold equityContribution at h
  split at h <;> try (cases h; rfl)
  split at h <;> cases h; rfl

/-! ## Late payment and limitation -/

/-- When the debt is paid. -/
inductive PaidWhen where
  | inTime
  | firstMonthAfter          -- first calendar month after the end of the term
  | laterBeforeClaimEnds     -- later, before the end of the term set in the claim or the assessment
  | afterClaimTerm
  deriving DecidableEq, Repr

/-- Surcharge in per cent. `declared`: the employer sent the settlement or its data in time (art. 29).
    [RDLEG:2015:8 art. 30] «Recargo del 10 por ciento de la deuda, si se abonasen las cuotas debidas dentro del primer mes natural siguiente al del vencimiento del plazo para su
    ingreso.» «Recargo del 20 por ciento de la deuda, si se abonasen las cuotas debidas a partir del segundo mes natural siguiente al del vencimiento del plazo para su ingreso.» «Recargo
    del 20 por ciento de la deuda, si se abonasen las cuotas debidas antes de la terminación del plazo de ingreso establecido en la reclamación de deuda o acta de liquidación.» «Recargo
    del 35 por ciento de la deuda, si se abonasen las cuotas debidas a partir de la terminación de dicho plazo de ingreso.» The rule stands «sin perjuicio de las especialidades previstas
    para los aplazamientos».
    [RDLEG:2015:8 art. 28] «Cuando el ingreso fuera del plazo reglamentario sea imputable a error de la Administración, sin que la misma actúe en calidad de empresario, no se aplicará
    recargo ni se devengarán intereses.» -/
def surchargePercent (declared administrationsError : Bool) : PaidWhen → Nat
  | .inTime => 0
  | .firstMonthAfter => if administrationsError then 0 else if declared then 10 else 20
  | .laterBeforeClaimEnds => if administrationsError then 0 else 20
  | .afterClaimTerm => if administrationsError then 0 else if declared then 20 else 35

/-- Declaring what one cannot pay is never worse, and pays off at both ends. -/
theorem declaring_pays (w : PaidWhen) (e : Bool) : surchargePercent true e w ≤ surchargePercent false e w := by
  cases w <;> cases e <;> decide

/-- Last day for the administration to assess, claim or punish. [RDLEG:2015:8 art. 24] «Prescribirán a los cuatro años los siguientes derechos y acciones» «La prescripción quedará
    interrumpida por las causas ordinarias y, en todo caso, por cualquier actuación administrativa realizada con conocimiento formal del responsable del pago»
    `lastInterruption` starts the four years anew. -/
def contributionsBarredAfter (due : Date) (lastInterruption : Option Date) : Date :=
  civilExpiry (match lastInterruption with | none => due | some d => Date.max due d) (.years 4)

/-- Last day to ask for a benefit, and the first day for which a late request is still paid.
    [RDLEG:2015:8 art. 53] «El derecho al reconocimiento de las prestaciones prescribirá a los cinco años, contados desde el día siguiente a aquel en que tenga lugar el hecho causante de la
    prestación de que se trate, sin perjuicio de las excepciones que se determinen en la presente ley y de que los efectos de tal reconocimiento se produzcan a partir de los tres meses
    anteriores a la fecha en que se presente la correspondiente solicitud.» Pensions of retirement have no limitation. -/
def benefitBarredAfter (event : Date) : Date := civilExpiry event (.years 5)

/-! ## Surcharge for missing safety measures (art. 164) -/

/-- Whether the surcharge fits the law: 30 to 50 per cent of the benefits that come from an accident at work, paid by the employer alone, whatever else he owes.
    [RDLEG:2015:8 art. 164] «se aumentarán, según la gravedad de la falta, de un 30 a un 50 por ciento, cuando la lesión se produzca por equipos de trabajo o en instalaciones, centros o
    lugares de trabajo que carezcan de los medios de protección reglamentarios» «recaerá directamente sobre el empresario infractor» «es independiente y compatible con las de todo orden,
    incluso penal, que puedan derivarse de la infracción» -/
def safetySurcharge (benefit : NatCents) (percent : Nat) : Option NatCents :=
  if 30 ≤ percent ∧ percent ≤ 50 then some (benefit * percent / 100) else none

/-- An insurance contract over it is void, so its cost stays with the employer in every case. -/
theorem surcharge_uninsurable : Clause.insuresSafetySurcharge.holds = false ∧ safetySurcharge (euros 10000) 40 = some (euros 4000) ∧
    safetySurcharge (euros 10000) 60 = none := by decide

/-! ## Worked cases -/

/-- Work begins on Monday 7 September 2026; the request comes on the Wednesday: late, and it works only from then on. -/
theorem registration_case :
    ¬ registrationInTime ⟨2026, 9, 9⟩ ⟨2026, 9, 7⟩ false ∧ registrationWorksFrom ⟨2026, 9, 9⟩ ⟨2026, 9, 7⟩ none = ⟨2026, 9, 9⟩ ∧
    registrationInTime ⟨2026, 9, 1⟩ ⟨2026, 9, 7⟩ true ∧ ¬ registrationInTime ⟨2026, 7, 1⟩ ⟨2026, 9, 7⟩ true ∧
    deregisterBy ⟨2026, 9, 30⟩ = ⟨2026, 10, 6⟩ := by decide

/-- Pay of 6,000 euros with an upper limit of 5,000, in 2026: 500 euros at 1.15 per cent and 500 at 1.25. -/
theorem solidarity_case :
    (solidarityRates 2026).map (solidarityScaled · (euros 5000) (euros 6000)) = some (50000 * 115 + 50000 * 125) := by decide

end SpanishLaw.Labour.Contributions
