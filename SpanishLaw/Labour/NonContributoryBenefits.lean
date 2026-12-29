import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Public.PublicIncomeIndex

/-!
# Non-contributory pensions of old age and incapacity

General Act on Social Security (Real Decreto Legislativo 8/2015) and its regulation of 1991 (Real Decreto 357/1991), which speaks of *invalidez* and *minusvalía* where the act now says
*incapacidad* and *discapacidad*. Where the two differ the act prevails.

COVERS RDLEG:2015:8 363-372
COVERS RD:1991:357 1-20, 25
LEFT OUT RDLEG:2015:8 363: income of artists up to the minimum wage of a year, income valued by the rules of the tax, the pension that comes back after a job
LEFT OUT RDLEG:2015:8 367: the scale that measures the degree
LEFT OUT RD:1991:357 2, 8: repeated by articles 364.6 and 369 of the act
LEFT OUT RD:1991:357 3, 4, 15, 20: scales, health care and documents, penalties
LEFT OUT RD:1991:357 6: limits for one who works, replaced by article 366 of the act; the duty to report every job is kept
LEFT OUT RD:1991:357 11: repeats article 363 of the act
LEFT OUT RD:1991:357 17: new amount in the course of the year when income changes, from the first day of the next month
LEFT OUT RDL:2026:3 2: amounts of the other pensions and benefits for 2026
LEFT OUT RDL:2026:46 2: amounts of the other pensions and benefits for 2027
LEFT OUT RDLEG:2015:8 55: others who made the undue payment possible; penalties
LEFT OUT RD:1991:357 5: revision by the authority of its own motion, and from when it works
LEFT OUT RD:1991:357 12: what counts as income of work and of capital; par. 4 has a new wording from 27 May 2027, which leaves out more kinds of aid
LEFT OUT RD:1991:357 18: benefits for a dependent child with a disability and the old aids of 1960 and 1982, between which one must choose
LEFT OUT RD:1991:357 19: end of the payments after a revision of the degree
LEFT OUT RD:1991:357 25: revision of the authority's own motion, hearing of the pensioner
-/

namespace SpanishLaw.Labour.NonContributoryBenefits

open SpanishLaw.Core

inductive Pension where
  | incapacity | oldAge
  deriving DecidableEq, Repr

/-! ## Who is entitled -/

/-- Full amount of a year, for one pensioner who lives alone and has no income. `none`: a year not entered here.
    [RDLEG:2015:8 art. 364] «se fijará, en su importe anual, en la correspondiente Ley de Presupuestos Generales del Estado»
    [RDL:2026:3 art. 2] «Desde el 1 de enero de 2026 y hasta la aprobación de correspondiente Ley de Presupuestos Generales del Estado» «Las pensiones no contributivas del sistema de la Seguridad Social de incapacidad y jubilación
    tendrán un importe anual de 8.803,20 euros.»
    [RDL:2026:46 art. 2] «Desde el 1 de enero de 2027 y hasta la aprobación de la correspondiente Ley de Presupuestos Generales del Estado» «Las pensiones no contributivas del sistema de la Seguridad Social de incapacidad y jubilación tendrán un
    importe anual de 10.045,00 euros.» -/
def fullPension (year : Int) : Option NatCents := if year = 2026 then some 880320 else if year = 2027 then some (euros 10045) else none

/-- Paid in fourteen parts. [RDLEG:2015:8 art. 46] «se fraccionará en catorce pagas, correspondientes a cada uno de los meses del año y dos pagas extraordinarias que se devengarán en los meses de junio y noviembre» -/
def instalment (yearly : NatCents) : NatCents := yearly / 14

theorem instalments_2026_2027 : (fullPension 2026).map instalment = some 62880 ∧ (fullPension 2027).map instalment = some 71750 := by decide

/-- Residence in Spain, in whole months. -/
structure Residence where
  legalNow : Bool
  /-- For incapacity all months of legal residence; for old age those between the age of 16 and the day the pension accrues. -/
  counted : Nat
  /-- Months without a break just before the application. -/
  lastUnbroken : Nat
  deriving DecidableEq, Repr

/-- [RDLEG:2015:8 art. 363] «Residir legalmente en territorio español y haberlo hecho durante cinco años, de los cuales dos deberán ser inmediatamente anteriores a la fecha de solicitud de la pensión.»
    [RDLEG:2015:8 art. 369] «residan legalmente en territorio español y lo hayan hecho durante diez años entre la edad de dieciséis años y la edad de devengo de la pensión, de los cuales dos deberán ser consecutivos e
    inmediatamente anteriores a la solicitud de la prestación» -/
def Residence.enough (r : Residence) : Pension → Bool
  | .incapacity => r.legalNow && decide (60 ≤ r.counted) && decide (24 ≤ r.lastUnbroken)
  | .oldAge => r.legalNow && decide (120 ≤ r.counted) && decide (24 ≤ r.lastUnbroken)

/-- Whether days abroad in one calendar year break the residence, before the application or while the pension runs.
    [RD:1991:357 art. 10] «no se considerará interrumpida por las ausencias del territorio español inferiores a noventa días a lo largo de cada año natural, así como cuando la ausencia esté motivada por causas de enfermedad debidamente
    justificadas» -/
def residenceBroken (daysAbroadInYear : Nat) (provenIllness : Bool) : Bool := decide (90 ≤ daysAbroadInYear) && !provenIllness

/-- The people who live together as one economic unit.
    [RDLEG:2015:8 art. 363] «Existirá unidad económica en todos los casos de convivencia de un beneficiario con otras personas, sean o no beneficiarias, unidas con aquel por matrimonio o por lazos de parentesco de consanguinidad
    hasta el segundo grado.»
    [RD:1991:357 art. 13] «unidas con aquél por matrimonio o por lazos de parentesco por consanguinidad o por adopción hasta el segundo grado» -/
inductive Tie where
  | spouse
  /-- By blood or adoption: 1 for parents and children, 2 for brothers, grandparents and grandchildren. -/
  | relative (degree : Nat)
  | inLaw (degree : Nat)
  /-- Living as a couple without marriage, friends, lodgers. The text names marriage only. -/
  | noneOfThese
  deriving DecidableEq, Repr

def Tie.sameUnit : Tie → Bool
  | .spouse => true
  | .relative n => decide (n ≤ 2)
  | _ => false

/-- A relative by marriage never belongs to the unit by that tie, however near. -/
theorem in_laws_outside (n : Nat) : (Tie.inLaw n).sameUnit = false := rfl

/-- Limit of the resources of a unit of `members` people, the applicant included.
    [RDLEG:2015:8 art. 363] «Los límites de acumulación de recursos, en el supuesto de unidad económica, serán equivalentes a la cuantía, en cómputo anual, de la pensión, más el resultado de multiplicar el 70 por ciento de dicha cifra por
    el número de convivientes, menos uno.» «Cuando la convivencia, dentro de una misma unidad económica, se produzca entre el solicitante y sus descendientes o ascendientes en primer grado, los límites de acumulación de recursos serán
    equivalentes a dos veces y media la cuantía que resulte de aplicar lo dispuesto en el apartado 2.» -/
def unitLimit (full : NatCents) (members : Nat) (withParentOrChild : Bool) : NatCents :=
  let l := (10 * full + 7 * full * (members - 1)) / 10
  if withParentOrChild then 5 * l / 2 else l

/-- Limits for 2026: two spouses; a pensioner with one child; with two. -/
theorem unit_limits_2026 : unitLimit 880320 2 false = 1496544 ∧ unitLimit 880320 2 true = 3741360 ∧ unitLimit 880320 3 true = 5281920 := by decide

/-- To live with a parent or a child never lowers the limit. -/
theorem child_raises_limit (f m : Nat) : unitLimit f m false ≤ unitLimit f m true := by
  unfold unitLimit; simp only [Bool.false_eq_true, ite_false, ite_true]; dsimp only [NatCents]; omega

theorem limit_grows (f m : Nat) (b : Bool) : unitLimit f m b ≤ unitLimit f (m + 1) b := by
  have h : 7 * f * (m - 1) ≤ 7 * f * (m + 1 - 1) := Nat.mul_le_mul_left _ (by omega)
  have k : (10 * f + 7 * f * (m - 1)) / 10 ≤ (10 * f + 7 * f * (m + 1 - 1)) / 10 := Nat.div_le_div_right (by omega)
  unfold unitLimit; cases b
  · simpa using k
  · simp only [ite_true]; dsimp only [NatCents] at *; omega

/-- Yearly income that counts, by source. -/
inductive Income where
  | workCapitalOrBenefits
  | childAllowance
  /-- Under Ley 39/2006. -/
  | careDependence
  | mobilitySubsidy
  /-- Damages for personal injury, fixed by law or by a court. -/
  | personalInjuryDamages
  /-- What the damages yield once received, and sums that stand for wages or benefits, though paid under a judgment. -/
  | yieldOfDamagesOrLostWages
  /-- What the dwelling he lives in would yield. -/
  | ownDwelling
  /-- Prizes given to people with a disability in occupational centres. -/
  | occupationalCentrePrizes
  deriving DecidableEq, Repr

/-- Whether it counts. The damages have been left out since 23 October 2026.
    [RDLEG:2015:8 art. 363] «cualesquiera bienes y derechos, derivados tanto del trabajo como del capital, así como los de naturaleza prestacional» «con la excepción, en todo caso, de la vivienda habitualmente ocupada por el beneficiario.
    Tampoco se computarán las asignaciones periódicas por hijos a cargo.» «no se considerarán rentas o ingresos computables las indemnizaciones por responsabilidad civil por daños personales en la cuantía legal o judicialmente reconocidas.
    No quedarán excluidas las cantidades que tengan naturaleza salarial, prestacional, retributiva o de sustitución ordinaria de rentas, aunque se abonen en ejecución de una resolución judicial o acuerdo, ni los rendimientos que
    produzcan las cantidades indemnizatorias una vez percibidas.»
    [RD:1991:357 art. 12] «En todo caso se computarán las rentas o ingresos, de cualquier naturaleza, que se tenga derecho a percibir o disfrutar, salvo las asignaciones económicas por hijo a cargo» «el subsidio de movilidad y compensación
    para gastos de transporte» «los premios o recompensas otorgados a personas con discapacidad en los centros ocupacionales» «así como las prestaciones económicas y en especie otorgadas en aplicación de la Ley 39/2006» -/
def Income.counts : Income → Bool
  | .workCapitalOrBenefits | .yieldOfDamagesOrLostWages => true
  | _ => false

/-- Whether it is taken into account for the amount. For the damages: `none`. The act leaves them out only where it is asked whether the means are too small; for the amount it points at another paragraph, which counts all goods and rights and was not changed.
    [RDLEG:2015:8 art. 363] «A los efectos de apreciar la carencia de rentas o ingresos suficientes»
    [RDLEG:2015:8 art. 364] «A efectos de lo dispuesto en los apartados anteriores, son rentas o ingresos computables los que se determinan como tales en el apartado 5 del artículo anterior.» -/
def Income.reducesAmount : Income → Option Bool
  | .personalInjuryDamages => none
  | i => some i.counts

/-- FINDING: since October 2026 damages for injury no longer bar the pension, but no text says that they do not cut it. For every other income the two questions have one answer. -/
theorem damages_only_half_exempt (i : Income) : i.reducesAmount = some i.counts ↔ i ≠ .personalInjuryDamages := by cases i <;> simp [Income.reducesAmount]

structure Applicant where
  age : Nat
  /-- Per cent of disability or chronic illness. -/
  degree : Nat
  residence : Residence
  /-- What he has a right to receive in the year, before tax, of the kinds that count. -/
  ownIncome : NatCents
  /-- Members of the unit, himself included; 1 if he lives alone. -/
  members : Nat
  /-- Counted income of all of them, his own included. -/
  unitIncome : NatCents
  withParentOrChild : Bool
  deriving DecidableEq, Repr

/-- His income is low enough: his own, and that of the unit too.
    [RDLEG:2015:8 art. 363] «Se considerará que existen rentas o ingresos insuficientes cuando la suma, en cómputo anual, de los mismos sea inferior al importe, también en cómputo anual, de la prestación a que se refiere el apartado 1 del
    artículo siguiente.» «Aunque el solicitante carezca de rentas o ingresos propios, en los términos señalados en el párrafo anterior, si convive con otras personas en una misma unidad económica, únicamente se entenderá cumplido el
    requisito de carencia de rentas o ingresos suficientes cuando la suma de los de todos los integrantes de aquella sea inferior al límite de acumulación de recursos»
    [RD:1991:357 art. 11] «cuando los que disponga o se prevea va a disponer el interesado, en cómputo anual, de enero a diciembre, sean inferiores a la cuantía»
    Reading adopted: the same test holds for old age, though its article asks only that the income be not above the limit, and so differs by one cent: [RDLEG:2015:8 art. 369] «carezcan de rentas o ingresos en cuantía superior a los límites
    establecidos en el artículo 363». -/
def Applicant.poor (a : Applicant) (full : NatCents) : Bool :=
  decide (a.ownIncome < full) && (decide (a.members ≤ 1) || decide (a.unitIncome < unitLimit full a.members a.withParentOrChild))

/-- [RDLEG:2015:8 art. 363] «Ser mayor de dieciocho y menor de sesenta y cinco años de edad.» «Estar afectadas por una discapacidad o por una enfermedad crónica, en un grado igual o superior al 65 por ciento.»
    [RDLEG:2015:8 art. 369] «habiendo cumplido sesenta y cinco años de edad»
    [RD:1991:357 art. 1] «Ser mayor de dieciocho años y menor de sesenta y cinco años de edad, en la fecha de la solicitud.» -/
def Applicant.entitled (a : Applicant) (full : NatCents) (p : Pension) : Bool :=
  a.residence.enough p && a.poor full && match p with
  | .incapacity => decide (18 ≤ a.age) && decide (a.age < 65) && decide (65 ≤ a.degree)
  | .oldAge => decide (65 ≤ a.age)

/-- Nobody can have both: they part at the age of 65. -/
theorem never_both (a : Applicant) (f : NatCents) : ¬ (a.entitled f .incapacity = true ∧ a.entitled f .oldAge = true) := by
  simp only [Applicant.entitled, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- FINDING: who falls ill is refused at 65 what he had at 64. A resident of seven years with a degree of 80 per cent who applies at 64 has the pension and keeps it for life under the name of old age; who applies a year later must have ten years of residence.
    [RDLEG:2015:8 art. 367] «Las pensiones de invalidez pasarán a denominarse pensiones de jubilación cuando sus beneficiarios cumplan la edad de sesenta y cinco años. La nueva denominación no implicará modificación alguna respecto de las
    condiciones de la prestación que viniesen percibiendo.» -/
theorem birthday_cliff :
    let r : Residence := ⟨true, 84, 84⟩
    (Applicant.mk 64 80 r 0 1 0 false).entitled 880320 .incapacity = true ∧ (Applicant.mk 65 80 r 0 1 0 false).entitled 880320 .incapacity = false ∧
    (Applicant.mk 65 80 r 0 1 0 false).entitled 880320 .oldAge = false := by decide

/-- Someone with no income at all can be refused for that of the spouse, and from 14,965.44 euros on is. -/
theorem spouse_income_excludes :
    (Applicant.mk 40 65 ⟨true, 480, 480⟩ 0 2 1496543 false).entitled 880320 .incapacity = true ∧ (Applicant.mk 40 65 ⟨true, 480, 480⟩ 0 2 1496544 false).entitled 880320 .incapacity = false := by decide

/-- Degree presumed from a contributory decision, when the contributory pension itself was refused and the file goes on as one for this pension.
    [RD:1991:357 art. da-3] «Cuando fuese formulada solicitud de pensión de jubilación o invalidez permanente, en sus modalidades contributivas, y la misma fuera denegada» «A los efectos previstos en el número anterior»
    [RD:1991:357 art. da-3] «se presumirá afecto de una minusvalía igual al 65 por 100 a quien le haya sido reconocida, en la modalidad contributiva, una invalidez permanente, en el grado de incapacidad permanente absoluta para todo trabajo»
    «hubiera sido la de gran invalidez se presumirá» «en un grado igual o superior al 75 por 100 y necesitado del concurso de una tercera persona» -/
inductive ContributoryDegree where
  | total | absolute | severe
  deriving DecidableEq, Repr
def ContributoryDegree.presumed : ContributoryDegree → Option Nat
  | .total => none | .absolute => some 65 | .severe => some 75

/-! ## How much -/

/-- Each pension when `n` people of one unit are entitled.
    [RDLEG:2015:8 art. 364] «Al importe referido en el primer párrafo de este apartado se le sumará el 70 por ciento de esa misma cuantía, tantas veces como número de beneficiarios, menos uno, existan en la unidad económica.» «será igual al
    cociente de dividir el resultado de la suma prevista en la letra anterior por el número de beneficiarios con derecho a pensión» -/
def shared (full : NatCents) (n : Nat) : NatCents := (10 * full + 7 * full * (n - 1)) / (10 * n)

/-- 2026: alone 8,803.20; two in the home 7,482.72 each; three 7,042.56 each. -/
theorem shared_2026 : shared 880320 1 = 880320 ∧ shared 880320 2 = 748272 ∧ shared 880320 3 = 704256 := by decide

/-- After his own income: up to 35 per cent of the full pension it takes nothing away.
    [RDLEG:2015:8 art. 364] «son compatibles con las rentas o ingresos anuales de los que, en su caso, disponga cada beneficiario, siempre que los mismos no excedan del 35 por ciento del importe, en cómputo anual, de la pensión no
    contributiva. En otro caso, se deducirá del importe de dicha pensión la cuantía de las rentas o ingresos que excedan de tal porcentaje, salvo lo dispuesto en el artículo 366.» -/
def afterOwnIncome (full base own : NatCents) : NatCents := base - (own - 35 * full / 100)

/-- The regulation of 1991 takes off all income. [RD:1991:357 art. 14] «se deducirán, en su caso, las rentas o ingresos anuales computables de que disponga cada beneficiario» -/
def afterOwnIncomeOldRule (base own : NatCents) : NatCents := base - own

/-- FINDING: the regulation still says that all income of the pensioner is taken off, the act only what is above 35 per cent. The act prevails, and never gives less. -/
theorem act_is_kinder (f b o : NatCents) : afterOwnIncomeOldRule b o ≤ afterOwnIncome f b o := by
  unfold afterOwnIncomeOldRule afterOwnIncome; dsimp only [NatCents] at *; omega

theorem act_and_regulation_differ : afterOwnIncome 880320 880320 (euros 3000) = 880320 ∧ afterOwnIncomeOldRule 880320 (euros 3000) = 580320 := by decide

/-- Lowest pension of anyone who is entitled. [RDLEG:2015:8 art. 364] «No obstante lo establecido en los apartados 2 y 3 de este artículo, la cuantía de la pensión reconocida será, como mínimo, del 25 por ciento del importe de la pensión a que
    se refiere el apartado 1.» -/
def least (full : NatCents) : NatCents := 25 * full / 100

/-- A unit with its pensioners. -/
structure Unit where
  members : Nat
  pensioners : Nat
  withParentOrChild : Bool
  /-- Counted income of all members, without the pensions. -/
  income : NatCents
  /-- The pensions as they stand after each one's own income, added up. -/
  pensions : NatCents
  deriving DecidableEq, Repr

/-- What each pension loses when others live with the pensioners.
    [RDLEG:2015:8 art. 364] «En los casos de convivencia del beneficiario o beneficiarios con personas no beneficiarias, si la suma de los ingresos o rentas anuales de la unidad económica más la pensión o pensiones no contributivas, calculadas
    conforme a lo dispuesto en los dos apartados anteriores, superara el límite de acumulación de recursos establecidos en los apartados 2 y 3 del artículo anterior, la pensión o pensiones se reducirán para no sobrepasar el mencionado
    límite, disminuyendo en igual cuantía cada una de las pensiones.» Rounded up, so that the limit is kept. -/
def Unit.cut (u : Unit) (full : NatCents) : NatCents :=
  if u.members ≤ u.pensioners then 0
  else divRound (u.income + u.pensions - unitLimit full u.members u.withParentOrChild) u.pensioners .ceil

/-- The pension of the year of one who is entitled.
    [RDLEG:2015:8 art. 370] «Para la determinación de la cuantía de la pensión de jubilación en su modalidad no contributiva, se estará a lo dispuesto para la pensión de invalidez en el artículo 364.» -/
def yearly (full own : NatCents) (u : Unit) : NatCents :=
  max (least full) (afterOwnIncome full (shared full u.pensioners) own - u.cut full)

/-- One who lives alone. -/
def yearlyAlone (full own : NatCents) : NatCents := yearly full own ⟨1, 1, false, own, afterOwnIncome full full own⟩

theorem alone_2026 : yearlyAlone 880320 0 = 880320 ∧ yearlyAlone 880320 308112 = 880320 ∧ yearlyAlone 880320 (euros 5000) = 688432 := by decide

/-- For one who lives alone the minimum of a quarter is idle: as long as he is entitled he has at least 35 per cent. -/
theorem minimum_idle_alone (f o : NatCents) (h : o < f) : 35 * f / 100 ≤ yearlyAlone f o := by
  have e : shared f 1 = f := by unfold shared; simp
  simp only [yearlyAlone, yearly, Unit.cut, Nat.le_refl, ite_true, e, Nat.sub_zero]
  unfold afterOwnIncome least; dsimp only [NatCents] at *; omega

/-- FINDING: a cliff at the limit. With an income one cent below the full pension he still has 35 per cent of it on top, 3,081.13 euros in 2026; one cent more and he has nothing. -/
theorem cliff_at_the_limit :
    yearlyAlone 880320 880319 = 308113 ∧ (Applicant.mk 40 65 ⟨true, 480, 480⟩ 880319 1 880319 false).entitled 880320 .incapacity = true ∧
    (Applicant.mk 40 65 ⟨true, 480, 480⟩ 880320 1 880320 false).entitled 880320 .incapacity = false := by decide

/-- With a spouse who earns 12,000 euros an old person without income has in 2026 not 8,803.20 but 2,965.44 euros; if the spouse earns 14,900, the least of 2,200.80. -/
theorem with_earning_spouse :
    yearly 880320 0 ⟨2, 1, false, euros 12000, 880320⟩ = 296544 ∧ yearly 880320 0 ⟨2, 1, false, euros 14900, 880320⟩ = 220080 := by decide

/-- Supplement for help from another person, for the pension of incapacity.
    [RDLEG:2015:8 art. 364] «estén afectadas por una discapacidad o enfermedad crónica en un grado igual o superior al 75 por ciento y que, como consecuencia de pérdidas anatómicas o funcionales, necesiten el concurso de otra persona para
    realizar los actos más esenciales de la vida, tales como vestirse, desplazarse, comer o análogos, tendrán derecho a un complemento equivalente al 50 por ciento del importe de la pensión a que se refiere el primer párrafo del apartado 1» -/
def helpSupplement (full : NatCents) (degree : Nat) (needsHelp : Bool) : NatCents := if 75 ≤ degree ∧ needsHelp then full / 2 else 0

/-- Supplement for a tenant without a home of his own, 525 euros a year; one for each home.
    [L:2022:31 art. 44] «se establece un complemento para las pensiones no contributivas, fijado en 525 euros anuales, para el pensionista que acredite fehacientemente carecer de vivienda en propiedad y tener, como residencia habitual, una
    vivienda alquilada al pensionista cuyo propietario no tenga con él relación de parentesco hasta tercer grado, ni sea cónyuge o persona con la que constituya una unión estable» «solo podrá percibir el complemento el titular del contrato de
    alquiler o, de ser varios, el primero de ellos»
    [RDL:2026:46 art. da-2] «En tanto se apruebe una nueva Ley de Presupuestos Generales del Estado, el contenido de los títulos IV y VIII, y las disposiciones adicionales concordantes de la Ley 31/2022, de 23 de diciembre, así como sus
    disposiciones de desarrollo mantendrán su vigencia» -/
structure Tenant where
  ownsDwelling : Bool
  habitualResidence : Bool
  landlordNearRelativeOrPartner : Bool
  firstNamedTenantAmongPensioners : Bool
  deriving DecidableEq, Repr
def Tenant.supplement (t : Tenant) : NatCents :=
  if !t.ownsDwelling && t.habitualResidence && !t.landlordNearRelativeOrPartner && t.firstNamedTenantAmongPensioners then euros 525 else 0

/-! ## Work beside a pension of incapacity -/

/-- Pension of the year for one who was paid it before he began a gainful activity, in the four years after its start. The limit is the income index without extra payments plus the pension; the supplement for help stays whole.
    [RDLEG:2015:8 art. 366] «durante los cuatro años siguientes al inicio de la actividad, la suma de la cuantía de la pensión de invalidez y de los ingresos obtenidos por la actividad desarrollada no podrá ser superior, en cómputo anual, al
    importe, también en cómputo anual, de la suma del indicador público de renta de efectos múltiples, excluidas las pagas extraordinarias y la pensión de incapacidad no contributiva vigentes en cada momento. En caso de exceder de dicha
    cuantía, se minorará el importe de la pensión en la cuantía que resulte necesaria para no sobrepasar dicho límite. Esta reducción no afectará al complemento previsto en el artículo 364.6.» -/
def withActivity (full pension earned : NatCents) (index : Public.PublicIncomeIndex.Index) : NatCents := pension - (pension + earned - (index.year + full))

/-- Whether those years still run. -/
def activityYearsRun (began today : Date) : Bool := decide (today ≤ civilExpiry began (.years 4))

/-- A full pensioner may earn 7,200 euros a year and lose nothing; the ordinary rule would cut the pension to 4,684.32. The pension ends only at 16,003.20 euros earned. -/
theorem work_pays :
    withActivity 880320 880320 (euros 7200) Public.PublicIncomeIndex.index2026 = 880320 ∧ yearlyAlone 880320 (euros 7200) = 468432 ∧
    withActivity 880320 880320 1600320 Public.PublicIncomeIndex.index2026 = 0 := by decide

/-- Pension and earnings together never fall when he earns more. -/
theorem total_never_falls (f p e d : NatCents) (i : Public.PublicIncomeIndex.Index) : withActivity f p e i + e ≤ withActivity f p (e + d) i + (e + d) := by
  unfold withActivity; dsimp only [NatCents] at *; omega

/-! ## Time -/

def firstOfNextMonth (d : Date) : Date := (⟨d.year, d.month, 1⟩ : Date).addMonths 1

/-- First day paid. [RDLEG:2015:8 art. 365] «se producirán a partir del día primero del mes siguiente a aquel en que se presente la solicitud»
    [RDLEG:2015:8 art. 371] «se producirán a partir del día primero del mes siguiente a aquel en que se presente la solicitud» -/
def paidFrom (applied : Date) : Date := firstOfNextMonth applied

/-- First day paid when the file began as a claim for a contributory pension that was refused: counted from the day on which that pension would have begun, if the conditions were met by then.
    [RD:1991:357 art. da-3] «la fecha de efectos económicos de las mismas será el día 1 del mes siguiente a aquella que hubiera correspondido a la pensión contributiva, siempre que el beneficiario cumpliese en dicha fecha los requisitos que condicionan la pensión no
    contributiva» -/
def paidFromAfterRefusal (contributoryWouldBegin : Date) : Date := firstOfNextMonth contributoryWouldBegin

/-- Last day paid after the right ended by death, income, or residence.
    [RD:1991:357 art. 19] «se extenderán hasta el último día del mes en que se haya producido la causa determinante de su extinción» -/
def paidUntil (ended : Date) : Date := (firstOfNextMonth ended).addDays (-1)

/-- Who applies on the last day of a month is paid from the next day; who waits a day loses a month. -/
theorem a_day_costs_a_month : paidFrom ⟨2026, 5, 31⟩ = ⟨2026, 6, 1⟩ ∧ paidFrom ⟨2026, 6, 1⟩ = ⟨2026, 7, 1⟩ ∧ paidUntil ⟨2026, 2, 3⟩ = ⟨2026, 2, 28⟩ := by decide

/-- Grounds that end the pension.
    [RD:1991:357 art. 7] «Pérdida de su condición de residente legal o traslado de su residencia fuera de territorio español por tiempo superior al limite establecido» «Mejoría de la minusvalía o enfermedad crónica padecidas que determine un
    grado inferior al 65 por 100.» «Disponer de rentas o ingresos suficientes» «Fallecimiento del beneficiario.»
    [RD:1991:357 art. 9] «Pérdida de la condición de residente legal o traslado de la residencia fuera de territorio español por tiempo superior al límite establecido» «Disponer de rentas o ingresos suficientes» -/
inductive Change where
  | leftSpainTooLong | degreeBelow65 | enoughIncome | death
  /-- He began work that fits his state. [RDLEG:2015:8 art. 366] «no impedirán el ejercicio de aquellas actividades, sean o no lucrativas, compatibles con el estado del inválido, y que no representen un cambio en su capacidad de trabajo» -/
  | compatibleWork
  deriving DecidableEq, Repr
def Change.ends : Pension → Change → Bool
  | _, .compatibleWork => false
  | .oldAge, .degreeBelow65 => false
  | _, _ => true

/-- Last day to report a change of household, marriage, residence or means. Reading adopted: working days, as in administrative procedure; the text says only days.
    [RD:1991:357 art. 16] «vendrán obligados a comunicar, en el plazo máximo de treinta días desde la fecha en que se produzca, cualquier variación de su situación de convivencia, estado civil, residencia, recursos económicos propios o ajenos
    computables por razón de convivencia»
    [RDLEG:2015:8 art. 368] «estarán obligados a comunicar a la entidad que les abone la prestación cualquier variación de su situación de convivencia, estado civil, residencia y cuantas puedan tener incidencia en la conservación o la cuantía»
    [RDLEG:2015:8 art. 372] «estarán obligados al cumplimiento de lo establecido para la pensión de incapacidad no contributiva en el artículo 368» -/
def reportBy (p : Place) (changed : Date) : Date := adminDaysExpiry p changed 30

/-- The yearly statement of the income of the unit in the year before. [RDLEG:2015:8 art. 368] «el beneficiario deberá presentar, en el primer trimestre de cada año, una declaración de los ingresos de la respectiva unidad económica»
    Without it the pension is held back, not lost: [RD:1991:357 art. 16] «previo requerimiento del Organismo gestor al beneficiario, con la advertencia expresa de las consecuencias del incumplimiento, se procederá, como medida cautelar, a
    suspender el pago de la pensión» -/
def statementBy (year : Int) : Date := ⟨year, 3, 31⟩
def mayHoldBack (statementMade requestedWithWarning : Bool) : Bool := !statementMade && requestedWithWarning

/-- What the authority may still ask back for the year before, after its yearly check.
    [RD:1991:357 art. 25] «deberá estar efectuada el 31 de octubre de cada año. Transcurrido este plazo sin realizarse la revisión, se considerará definitiva la cuantía de pensión percibida en el año inmediatamente anterior, salvo que la
    cuantía que hubiese correspondido percibir fuese superior, o que el interesado no hubiese presentado en plazo la declaración de ingresos o rentas computables a que se refiere el párrafo primero de dicho precepto o no hubiese facilitado
    correctamente los datos objeto de declaración» -/
def lastYearRefundable (checked : Date) (statementInTimeAndRight : Bool) : Bool := decide (checked ≤ ⟨checked.year, 10, 31⟩) || !statementInTimeAndRight

theorem honest_pensioner_safe_in_november : lastYearRefundable ⟨2026, 11, 1⟩ true = false ∧ lastYearRefundable ⟨2026, 11, 1⟩ false = true := by decide

/-- Years after which a sum unduly paid can no longer be asked back, by the act and by the regulation.
    [RDLEG:2015:8 art. 55] «La obligación de reintegro del importe de las prestaciones indebidamente percibidas prescribirá a los cuatro años, contados a partir de la fecha de su cobro, o desde que fue posible ejercitar la acción para exigir su devolución»
    [RD:1991:357 art. 16] «salvo que acción para solicitar la devolución hubiera prescrito, por transcurso del plazo de cinco años» -/
inductive Source where
  | act | regulation
  deriving DecidableEq, Repr
def Source.years : Source → Nat
  | .act => 4 | .regulation => 5

/-- What was paid too much on a day can be asked back until this day; the act decides. `actionPossible`: the first day on which the authority could claim it. Reading adopted: the later of the two days starts the four years. -/
def refundUntil (paid actionPossible : Date) : Date := civilExpiry (Date.max paid actionPossible) (.years Source.act.years)

/-- FINDING: the regulation of 1991 still gives the authority five years, the act four. In the fifth year the two answer differently, where the claim was possible at once; the act is of higher rank and later. -/
theorem fifth_year : refundUntil ⟨2022, 3, 1⟩ ⟨2022, 3, 1⟩ < ⟨2026, 6, 1⟩ ∧ (⟨2026, 6, 1⟩ : Date) ≤ civilExpiry ⟨2022, 3, 1⟩ (.years Source.regulation.years) := by decide

/-- First day on which the pensioner may ask for a new degree; `none`: by then he is 65, and the degree is no longer revised. Two years after the first decision, one after the last revision, unless he proves that his state or his circumstances changed; then at once.
    [RD:1991:357 art. 5] «podrá instarse, por parte del interesado, una vez que hayan transcurrido dos años desde la fecha en que se haya reconocido dicho grado. Las posteriores revisiones podrán instarse después de transcurrido un año desde
    la fecha de la resolución que haya resuelto la petición de revisión anterior. Los plazos precedentes no serán de aplicación cuando se acredite suficientemente la variación de los factores personales o sociales valorados.» «en tanto que el
    beneficiario no haya cumplido los sesenta y cinco años» -/
def revisionFrom (recognized turns65 : Date) (lastRevision : Option Date) (changeProved : Bool) : Option Date :=
  let first := if changeProved then recognized else match lastRevision with
    | none => recognized.addYears 2
    | some d => d.addYears 1
  if first < turns65 then some first else none

theorem no_revision_after_65 : revisionFrom ⟨2025, 5, 4⟩ ⟨2027, 1, 10⟩ none false = none ∧ revisionFrom ⟨2025, 5, 4⟩ ⟨2027, 1, 10⟩ none true = some ⟨2025, 5, 4⟩ := by decide

end SpanishLaw.Labour.NonContributoryBenefits
