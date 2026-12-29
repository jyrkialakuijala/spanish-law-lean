import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Public aid and the duty to keep jobs

Firms that take direct aid of the emergency decrees may not dismiss for the reasons that the aid is meant to meet; firms that were relieved of contributions while work was suspended (*ERTE*, *Mecanismo RED*), or for a new permanent contract, must keep the
worker for a time or pay back. Dismissal in general is in `Dismissal`, suspension in `Suspension`.

COVERS RDL:2026:7 62
COVERS RDL:2026:18 31
COVERS RDL:2026:25 36
COVERS RDL:2026:5 33
COVERS RDL:2024:7 46
COVERS RDL:2025:1 71
COVERS RDLEG:2015:8 da-44
COVERS RDL:2023:1 9, 10, 11, 13
LEFT OUT RDL:2026:7 1-61, 63-90: the aid itself
LEFT OUT RDL:2026:18 1-30, 32-60: the aid itself
LEFT OUT RDL:2026:25 1-35, 37-60: the aid itself; from article 35 only the time for applications is taken
LEFT OUT RDL:2026:5 1-32, 34-46: the aid itself; household employees are in `HouseholdEmployees`
LEFT OUT RDL:2024:7 1-45, 47-90: the aid itself
LEFT OUT RDL:2025:1 1-70, 72-90: the aid itself
LEFT OUT RDLEG:2015:8 da-44: declarations to be sent in and their form, training duties in detail, changes by the government
LEFT OUT RDL:2023:1 df-13: parts in force on other days
LEFT OUT RDL:2023:1 9: contracts for training or for a fixed term, death or retirement of the employer, change of employer, workers of sheltered workshops
LEFT OUT RDL:2023:1 10: part-time work and months that are not whole
LEFT OUT RDL:2023:1 11: special relations, relatives, earlier contracts with the same firm, workers with a disability
LEFT OUT RDL:2023:1 13: subsidies, and fines beside the repayment
-/

namespace SpanishLaw.Labour.AidAndJobs

open SpanishLaw.Core

/-! ## Dismissal in firms with direct aid -/

/-- The decrees that forbid it. -/
inductive Decree where
  /-- War in the Middle East, first plan (Real Decreto-ley 7/2026). -/
  | middleEastSpring
  /-- Real Decreto-ley 18/2026. -/
  | middleEastSummer
  /-- Real Decreto-ley 25/2026. -/
  | middleEastAutumn
  /-- Floods in Andalusia and Extremadura (Real Decreto-ley 5/2026). -/
  | floods2026
  /-- Floods of October 2024 (Real Decreto-ley 7/2024). -/
  | dana2024
  deriving DecidableEq, Repr

/-- First and last day of the ban. No last day is written for the floods.
    [RDL:2026:7 art. 62] «no podrán despedir por causa de fuerza mayor y por causas económicas, técnicas, organizativas y de producción derivadas de la situación a la que se pretende hacer frente, hasta el 30 de junio de 2026»
    [RDL:2026:18 art. 31] «no podrán despedir por causa de fuerza mayor y por causas económicas, técnicas, organizativas y de producción derivadas de la situación a la que se pretende hacer frente, hasta el 30 de septiembre de 2026»
    [RDL:2026:25 art. 36] «no podrán despedir por causa de fuerza mayor y por causas económicas, técnicas, organizativas y de producción derivadas de la situación a la que se pretende hacer frente, hasta el 31 de diciembre de 2026»
    [RDL:2026:5 art. dt-4] «Lo dispuesto en el capítulo V producirá efectos desde el día 4 de febrero de 2026.»
    [RDL:2024:7 art. 46] «derivadas del mencionado fenómeno atmosférico»
    [RDL:2024:7 art. dt-1] «Lo dispuesto en el título VI del presente real decreto-ley producirá efectos desde el día 28 de octubre de 2024.» -/
def Decree.window : Decree → Date × Option Date
  | .middleEastSpring => (⟨2026, 3, 22⟩, some ⟨2026, 6, 30⟩)
  | .middleEastSummer => (⟨2026, 7, 1⟩, some ⟨2026, 9, 30⟩)
  | .middleEastAutumn => (⟨2026, 10, 1⟩, some ⟨2026, 12, 31⟩)
  | .floods2026 => (⟨2026, 2, 4⟩, none)
  | .dana2024 => (⟨2024, 10, 28⟩, none)

/-- Both flood acts reach back to days before they were published: a dismissal of early November 2024 was caught by an act of the 11th. -/
theorem floods_reach_back : Decree.dana2024.window.1 < ⟨2024, 11, 13⟩ ∧ Decree.floods2026.window.1 < ⟨2026, 2, 20⟩ := by decide

def Decree.runs (d : Decree) (day : Date) : Bool :=
  decide (d.window.1 ≤ day) && match d.window.2 with
  | none => true
  | some e => decide (day ≤ e)

/-- What the firm took. Each decree binds only those who took the aid of that decree. -/
structure Aid where
  decree : Decree
  /-- Direct aid under the decree. -/
  direct : Bool
  /-- Suspension of contracts or shorter hours for the damage, with relief from contributions. -/
  suspension : Bool
  deriving DecidableEq, Repr

/-- Whether this firm is bound. For the floods suspension is enough, for the three plans of 2026 it is not.
    [RDL:2026:7 art. 62] «Las empresas beneficiarias de las ayudas directas previstas con ocasión de este real decreto-ley»
    [RDL:2026:5 art. 33] «Las empresas beneficiarias de las ayudas directas previstas en esta norma, así como aquellas que se acojan a las medidas contempladas en el artículo 31»
    [RDL:2024:7 art. 46] «así como aquellas que se acojan a las medidas contempladas en el artículo 44 del presente real decreto-ley» -/
def Aid.binds (a : Aid) : Bool := a.direct || (a.suspension && (a.decree == .floods2026 || a.decree == .dana2024))

inductive Reason where
  | forceMajeure
  /-- Economic, technical, organizational or of production. -/
  | economic
  | disciplinary
  /-- Lack of aptitude, failure to adapt and the like. -/
  | personOfWorker
  deriving DecidableEq, Repr

/-- What the employer does. All three are forbidden alike, but only for the first does the text say what follows.
    [RDL:2026:25 art. 36] «En el caso de contratos fijos-discontinuos, las causas mencionadas en el apartado anterior tampoco justificarán el fin del periodo de actividad ni la falta del llamamiento» «las asambleas generales de estas no podrán hacer uso de la habilitación
    recogida en el artículo 85.1 de la Ley 27/1999» -/
inductive Measure where
  | dismissal
  /-- End of the season, or no call, for a permanent seasonal worker (*fijo-discontinuo*). -/
  | seasonalWorkerNotCalled
  /-- Vote of a cooperative to cut for good the number of its posts, or to change the mix of qualifications of its members. -/
  | cooperativeCutsMembers
  deriving DecidableEq, Repr

/-- Whether the measure is forbidden; `none`: a court has still to say whether the reason comes from the crisis or the floods. For a cooperative the paragraph does not ask where the reason comes from:
    [RDL:2026:25 art. 36] «por causas económicas, técnicas, organizativas o de producción o en el supuesto de fuerza mayor, hasta el 31 de diciembre de 2026»
    [RDL:2024:7 art. 46] «el número de puestos de trabajo de la cooperativa o modificar la proporción de las cualificaciones profesionales del colectivo que integra la misma por causas económicas, técnicas, organizativas o de producción o en el supuesto de fuerza mayor» -/
def forbidden (a : Aid) (m : Measure) (r : Reason) (fromTheSituation : Option Bool) (day : Date) : Option Bool :=
  if a.binds && a.decree.runs day then
    match r with
    | .forceMajeure | .economic => if m = .cooperativeCutsMembers then some true else fromTheSituation
    | _ => some false
  else some false

/-- A dismissal for conduct, or for a crisis that has nothing to do with the aid, stays open to the firm. -/
theorem ban_is_narrow (a : Aid) (d : Date) (f : Option Bool) : forbidden a .dismissal .disciplinary f d = some false ∧ forbidden a .dismissal .economic (some false) d = some false := by
  constructor <;> (unfold forbidden; split <;> rfl)

/-- A cooperative with aid may not cut its members even for a crisis of its own, for which a company could dismiss. -/
theorem cooperative_is_bound_more : forbidden ⟨.middleEastAutumn, true, false⟩ .cooperativeCutsMembers .economic (some false) ⟨2026, 11, 2⟩ = some true ∧
    forbidden ⟨.middleEastAutumn, true, false⟩ .dismissal .economic (some false) ⟨2026, 11, 2⟩ = some false := by decide

/-- What follows a forbidden dismissal.
    [RDL:2026:25 art. 36] «El incumplimiento de esta obligación conllevará el reintegro de la ayuda recibida y la calificación del despido como nulo.»
    [RDL:2024:7 art. 46] «El incumplimiento de esta obligación conllevará el reintegro de la ayuda recibida y la calificación del despido como nulo.»
    [RDL:2026:5 art. 33] «conllevará la calificación de la nulidad del despido y el reintegro de las exenciones aplicadas a las personas trabajadoras afectadas por el incumplimiento» «todo ello sin perjuicio de las consecuencias que despliegue el incumplimiento en otros ámbitos»
    The direct aid under Real Decreto-ley 5/2026 is thus not itself lost by this article. `none`: the sentence stands in the paragraph on dismissal, or speaks of its duty only, so nothing is said of the other measures. -/
structure Consequence where
  void : Bool
  wholeAidRepaid : Bool
  exemptionsOfThisWorkerRepaid : Bool
  deriving DecidableEq, Repr
def Decree.consequence (d : Decree) : Measure → Option Consequence
  | .dismissal => some (if d = .floods2026 then ⟨true, false, true⟩ else ⟨true, true, false⟩)
  | _ => none

theorem dismissal_always_void (d : Decree) : (d.consequence .dismissal).map Consequence.void = some true := by cases d <;> rfl

/-- FINDING: a firm with aid may not leave its seasonal workers uncalled, nor a cooperative vote its members out, but no decree says what follows if they do. The repayment and the nullity are written for dismissals. -/
theorem forbidden_without_consequence (d : Decree) : d.consequence .seasonalWorkerNotCalled = none ∧ d.consequence .cooperativeCutsMembers = none := ⟨rfl, rfl⟩

/-- FINDING: the same wrong costs less under the floods act of 2026 than under that of 2024. After the floods of 2024 one forbidden dismissal costs the firm the whole aid; after those of 2026 only the relief from contributions for the worker dismissed, and nothing if there was none. -/
theorem floods_compared : Decree.consequence .dana2024 .dismissal = some ⟨true, true, false⟩ ∧ Decree.consequence .floods2026 .dismissal = some ⟨true, false, true⟩ := ⟨rfl, rfl⟩

/-- The three plans of 2026 follow each other without a gap, yet each binds only its own beneficiaries: aid of the first plan does not forbid a dismissal in July. -/
theorem plans_do_not_carry_over :
    forbidden ⟨.middleEastSpring, true, false⟩ .dismissal .economic (some true) ⟨2026, 6, 30⟩ = some true ∧ forbidden ⟨.middleEastSpring, true, false⟩ .dismissal .economic (some true) ⟨2026, 7, 1⟩ = some false ∧
    forbidden ⟨.middleEastSummer, true, false⟩ .dismissal .economic (some true) ⟨2026, 7, 1⟩ = some true := by decide

/-- Last day to apply for the aid to shipping lines of the third plan. [RDL:2026:25 art. 35] «Las solicitudes se presentarán desde el 22 de diciembre de 2026 hasta el 21 de enero de 2027, ambos inclusive» -/
def shippingAidLastApplication : Date := ⟨2027, 1, 21⟩

/-- FINDING: the ban of the third plan ends before all of its aid has been asked for. A shipping company can apply in January 2027 and dismiss in the same month for the same crisis. Whether an application made then also catches a dismissal of the autumn before, when the firm was not yet a
    beneficiary, the text does not say. -/
theorem aid_after_the_ban : Decree.runs .middleEastAutumn shippingAidLastApplication = false ∧
    forbidden ⟨.middleEastAutumn, true, false⟩ .dismissal .economic (some true) ⟨2027, 1, 2⟩ = some false := by decide

/-- The rule of 2025, over since the end of that year: dearer energy was no objective ground, and the aid had to be repaid, but the text did not call the dismissal void.
    [RDL:2025:1 art. 71] «el aumento de los costes energéticos no podrá constituir causa objetiva de despido hasta el 31 de diciembre de 2025. El incumplimiento de esta obligación conllevará el reintegro de la ayuda recibida.»
    Its second part has no last day: [RDL:2025:1 art. 71] «las empresas que se acojan a las medidas de reducción de jornada o suspensión de contratos reguladas en el artículo 47 del Estatuto de los Trabajadores por causas relacionadas con la invasión de Ucrania y que se beneficien de
    apoyo público no podrán utilizar estas causas para realizar despidos» -/
def energyCostsMayJustify (directAidOfDecree1of2025 : Bool) (day : Date) : Bool := !(directAidOfDecree1of2025 && decide ((⟨2025, 1, 30⟩ : Date) ≤ day) && decide (day ≤ ⟨2025, 12, 31⟩))
def ukraineCausesMayJustify (suspensionForThem publicSupport : Bool) : Bool := !(suspensionForThem && publicSupport)

/-! ## Relief from contributions while work is suspended -/

/-- Kinds of suspension or shorter hours. -/
inductive Scheme where
  /-- Article 47.1 and 47.4 of the workers' statute. -/
  | economic
  | forceMajeure
  | limitsByAuthority
  /-- *Mecanismo RED*, cyclical; whole months since the government switched it on, counted from 0 for the months up to the last day of the fourth month after that day. -/
  | cyclical (monthsAfterFirstStretch : Option Nat)
  | sectoral
  deriving DecidableEq, Repr

/-- Per cent of the employer's contributions for common risks and for what is collected with them.
    [RDLEG:2015:8 art. da-44] «a) El 20 por ciento a los expedientes de regulación temporal de empleo por causas económicas, técnicas, organizativas o de producción» «b) El 90 por ciento a los expedientes de regulación temporal de empleo por causa de fuerza mayor temporal» «c) El 90 por ciento a los
    expedientes de regulación temporal de empleo por causa de fuerza mayor temporal determinada por impedimentos o limitaciones en la actividad normalizada de la empresa» «1.º El 60 por ciento, desde la fecha en que se produzca la activación, por acuerdo del Consejo de Ministros, hasta el último día del
    cuarto mes posterior a dicha fecha de activación. 2.º El 30 por ciento, durante los cuatro meses inmediatamente siguientes a la terminación del plazo al que se refiere el párrafo 1.º anterior. 3.º El 20 por ciento, durante los cuatro meses inmediatamente siguientes a la terminación del plazo al que se
    refiere el párrafo 2.º anterior.» «e) El 40 por ciento a los expedientes de regulación temporal de empleo a los que resulte de aplicación el Mecanismo RED de Flexibilidad y Estabilización del Empleo en su modalidad sectorial» -/
def Scheme.relief : Scheme → Nat
  | .economic => 20
  | .forceMajeure | .limitsByAuthority => 90
  | .cyclical none => 60
  | .cyclical (some m) => if m < 4 then 30 else if m < 8 then 20 else 0
  | .sectoral => 40

/-- Whether the relief depends on training for the workers. [RDLEG:2015:8 art. da-44] «Las exenciones previstas en letras a), d) y e) de este apartado resultarán de aplicación exclusivamente en el caso de que las empresas desarrollen las acciones formativas» -/
def Scheme.needsTraining : Scheme → Bool
  | .forceMajeure | .limitsByAuthority => false
  | _ => true

/-- End of the first stretch of the cyclical mechanism. -/
def firstStretchEnds (switchedOn : Date) : Date := ((⟨switchedOn.year, switchedOn.month, 1⟩ : Date).addMonths 5).addDays (-1)

theorem first_stretch_example : firstStretchEnds ⟨2026, 3, 10⟩ = ⟨2026, 7, 31⟩ := by decide

/-- How the contract of a worker for whom relief was taken came to an end afterwards. -/
inductive Ending where
  /-- `fair`: what a court declared; `none`: nobody asked a court. -/
  | disciplinary (fair : Option Bool)
  /-- Dismissed for economic reasons or without a good one. -/
  | otherDismissal
  | resignation | death | retirement | permanentIncapacity
  | seasonOver
  | fixedTermRanOut
  /-- Temporary contract, whose work cannot be taken up at once. -/
  | temporaryWorkImpossible
  deriving DecidableEq, Repr

/-- Whether it breaks the promise to keep the job.
    [RDLEG:2015:8 art. da-44] «No se considerará incumplido este compromiso cuando el contrato de trabajo se extinga por despido disciplinario declarado como procedente, dimisión, muerte, jubilación o incapacidad permanente total, absoluta o gran incapacidad de la persona trabajadora. Tampoco se considera
    incumplido por el fin del llamamiento de las personas con contrato fijo-discontinuo, cuando este no suponga un despido sino una interrupción del mismo.» «no se entenderá incumplido este requisito cuando el contrato se haya formalizado de acuerdo con lo previsto en el artículo 15 del Estatuto de los
    Trabajadores y se extinga por finalización de su causa, o cuando no pueda realizarse de forma inmediata la actividad objeto de contratación»
    `none`: a disciplinary dismissal that nobody challenged. The text excuses only one that was declared fair, but does not say that the firm must have it declared so. -/
def Ending.breaks : Ending → Option Bool
  | .disciplinary f => f.map not
  | .otherDismissal => some true
  | _ => some false

/-- Whether the relief for this worker must be paid back. Only that worker's, not that of the whole firm.
    [RDLEG:2015:8 art. da-44] «estarán condicionadas al mantenimiento en el empleo de las personas trabajadoras afectadas durante un mínimo de seis meses y un máximo de dos años siguientes a la finalización del periodo de vigencia del expediente de regulación temporal de empleo» «deberán reintegrar el importe
    de las cotizaciones de cuyo pago resultaron exoneradas en relación a la persona trabajadora respecto de la cual se haya incumplido este requisito, con el recargo y los intereses de demora correspondientes»
    `none`: between six months and two years, since the text does not say who fixes the time nor by what measure; or it is open whether the ending breaks the promise. -/
def repay (schemeEnded contractEnded : Date) (e : Ending) : Option Bool :=
  if e.breaks = some false ∨ civilExpiry schemeEnded (.years 2) < contractEnded then some false
  else if contractEnded ≤ civilExpiry schemeEnded (.months 6) then e.breaks
  else none

/-- FINDING: for a year and a half the text gives no answer. A dismissal for economic reasons five months after the end of the suspension costs the relief, one after two years and a day does not; for one after ten months neither follows from the words. -/
theorem undetermined_stretch :
    repay ⟨2026, 1, 31⟩ ⟨2026, 6, 30⟩ .otherDismissal = some true ∧ repay ⟨2026, 1, 31⟩ ⟨2026, 11, 30⟩ .otherDismissal = none ∧ repay ⟨2026, 1, 31⟩ ⟨2028, 2, 1⟩ .otherDismissal = some false := by decide

/-! ## Rebates for a new permanent contract -/

/-- Last day on which the worker must still be registered. [RDL:2023:1 art. 9] «al menos tres años desde la fecha de inicio del contrato, transformación o incorporación bonificados»
    A new owner of the firm takes over rebates and duty together: [RDL:2023:1 art. 10] «el nuevo empleador no perderá el derecho a los beneficios o incentivos disfrutados por el anterior» «aplicándosele igualmente las obligaciones de mantenimiento del empleo previstas en el artículo 9» -/
def keepUntil (began : Date) : Date := civilExpiry began (.years 3)

/-- How such a contract ended. -/
inductive HireEnding where
  | objective (declaredUnfair : Bool)
  | disciplinary (declaredUnfair : Bool)
  | collective (declaredUnlawful : Bool)
  | resignation | retirement | death | permanentIncapacity | trialNotPassed | seasonOver
  /-- By agreement of both sides; the article does not name it. -/
  | mutualAgreement
  deriving DecidableEq, Repr

/-- Whether it is overlooked.
    [RDL:2023:1 art. 9] «no se tendrán en cuenta las extinciones de contratos de trabajo por causas objetivas o por despidos disciplinarios que no hayan sido declarados o reconocidos como improcedentes, los despidos colectivos que no hayan sido declarados no ajustados a derecho, así como las extinciones causadas
    por dimisión, jubilación, muerte o incapacidad permanente total, absoluta o gran invalidez de las personas trabajadoras, o por resolución del período de prueba» «por fin del llamamiento de personas trabajadoras con contrato fijo-discontinuo» -/
def HireEnding.overlooked : HireEnding → Bool
  | .objective u | .disciplinary u | .collective u => !u
  | .mutualAgreement => false
  | _ => true

/-- Whether all rebates must be paid back, with surcharge and interest; `none` for contracts made before 1 September 2023, which keep the rules of their time. Reading adopted: three years run from date to date, so that the day of the same number is still inside.
    [RDL:2023:1 art. dt-1] «suscritos con anterioridad a la fecha de entrada en vigor de este real decreto-ley» «les será de aplicación la normativa vigente en el momento de su celebración» [RDL:2023:1 art. df-13] «entrará en vigor el 1 de septiembre de 2023» [RDL:2023:1 art. 9] «determinará la pérdida del derecho a los correspondientes beneficios»
    [RDL:2023:1 art. 13] «procederá la devolución de todas las cantidades dejadas de ingresar con el recargo y los intereses de demora correspondientes» -/
def rebateLost (began ended : Date) (e : HireEnding) : Option Bool := if began < ⟨2023, 9, 1⟩ then none else some (decide (ended ≤ keepUntil began) && !e.overlooked)

/-- An objective dismissal that stands is overlooked here, but breaks the promise made for a suspension of work. -/
theorem two_measures : rebateLost ⟨2025, 1, 1⟩ ⟨2026, 1, 1⟩ (.objective false) = some false ∧ repay ⟨2025, 10, 31⟩ ⟨2026, 1, 1⟩ .otherDismissal = some true := by decide

/-- New contracts shut out from all incentives after unfair or collective dismissals of subsidized workers, and until when. `dismissed`: only those whose own contracts carried an incentive.
    [RDL:2023:1 art. 11] «Los empleadores que hayan extinguido o extingan por despido reconocido o declarado improcedente o por despido colectivo contratos incentivados quedarán excluidos por un periodo de doce meses de los incentivos a la contratación. La citada exclusión afectará a un número de contratos igual al de las
    extinciones producidas.» «se contará a partir del reconocimiento o de la declaración de improcedencia del despido o de la extinción derivada del despido colectivo» -/
def shutOutUntil (recognized : Date) : Date := civilExpiry recognized (.months 12)
def shutOut (dismissed contractsAlreadyShutOut : Nat) (recognized hired : Date) : Bool := decide (contractsAlreadyShutOut < dismissed) && decide (recognized ≤ hired) && decide (hired ≤ shutOutUntil recognized)

/-- A lawful collective dismissal keeps the old rebates, yet shuts the firm out of new ones. -/
theorem collective_dismissal_two_sides : (HireEnding.collective false).overlooked = true ∧ shutOut 3 0 ⟨2026, 2, 1⟩ ⟨2026, 9, 1⟩ = true ∧ shutOut 3 3 ⟨2026, 2, 1⟩ ⟨2026, 9, 1⟩ = false := by decide

end SpanishLaw.Labour.AidAndJobs
