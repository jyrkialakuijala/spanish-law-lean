import SpanishLaw.Core.Money

/-!
# How much of a wage can be attached

The scale of the Code of Civil Procedure for creditors other than those of maintenance, and what the Workers' Statute adds for extra payments.

COVERS L:2000:1 607-609
COVERS RDLEG:2015:2 27
LEFT OUT RDLEG:2015:2 27: how the minimum wage is fixed; see `Wages`
LEFT OUT L:2000:1 607: payment straight to the creditor (art. 607.7)

`smw` is the minimum wage of the month (*salario mínimo interprofesional*) in cents, an input that changes each year.
The same scale holds for pensions and for the income of the self-employed.
-/

namespace SpanishLaw.Labour.WageAttachment

open SpanishLaw.Core

/-- What is taken as income of the month. [L:2000:1 art. 607] «Si el ejecutado es beneficiario de más de una percepción, se acumularán todas ellas
    para deducir una sola vez la parte inembargable. Igualmente serán acumulables los salarios, sueldos y pensiones, retribuciones o equivalentes de
    los cónyuges cuando el régimen económico que les rija no sea el de separación de bienes y rentas de toda clase, circunstancia que habrán de
    acreditar al Letrado de la Administración de Justicia.» «la cantidad líquida que percibiera el ejecutado, deducidos éstos, será la que sirva de
    tipo para regular el embargo» So net sums, after tax and contributions. -/
def base (netIncomes spouseNet : List NatCents) (separationOfGoodsShown : Bool) : NatCents :=
  netIncomes.sum + if separationOfGoodsShown then 0 else spouseNet.sum

/-- The part of `net` between `lo` and `hi` minimum wages. -/
def slice (smw net lo hi : Nat) : Nat := min net (hi * smw) - lo * smw

/-- What the scale takes of `net`, in units of a ten-thousandth of a cent. `rebate`: the relief for family charges, in per cent of the percentage.
    [L:2000:1 art. 607] «Es inembargable el salario, sueldo, pensión, retribución o su equivalente, que no exceda de la cuantía señalada para el
    salario mínimo interprofesional.» «Para la primera cuantía adicional hasta la que suponga el importe del doble del salario mínimo
    interprofesional, el 30 por 100.» «Para la cuantía adicional hasta el importe equivalente a un tercer salario mínimo interprofesional, el 50 por
    100.» «Para la cuantía adicional hasta el importe equivalente a un cuarto salario mínimo interprofesional, el 60 por 100.» «Para la cuantía
    adicional hasta el importe equivalente a un quinto salario mínimo interprofesional, el 75 por 100.» «Para cualquier cantidad que exceda de la
    anterior cuantía, el 90 por 100.» -/
def scaleUnits (smw rebate net : Nat) : Nat :=
  (30 * slice smw net 1 2 + 50 * slice smw net 2 3 + 60 * slice smw net 3 4 + 75 * slice smw net 4 5) * (100 - rebate) + 9000 * (net - 5 * smw)

def scale (smw rebate net : Nat) : NatCents := scaleUnits smw rebate net / 10000

/-- Whether the relief is within what the court officer may give. [L:2000:1 art. 607] «En atención a las cargas familiares del ejecutado, el Letrado
    de la Administración de Justicia podrá aplicar una rebaja de entre un 10 a un 15 por ciento en los porcentajes establecidos en los números 1.º,
    2.º, 3.º y 4.º del apartado 2 del presente artículo.» Not in the last one. -/
def rebateOk (rebate : Nat) : Bool := rebate == 0 || (decide (10 ≤ rebate) && decide (rebate ≤ 15))

/-- How the month was paid, as far as the extra payments go. -/
inductive Month where
  | plain
  /-- An extra payment came with the wage. -/
  | withExtra
  /-- The extra payments are spread over the twelve months. -/
  | prorated
  deriving DecidableEq, Repr

/-- What cannot be attached. `yearly`: the minimum wage of the year. [RDLEG:2015:2 art. 27] «El salario mínimo interprofesional, en su cuantía, tanto
    anual como mensual, es inembargable.» «si junto con el salario mensual se percibiese una gratificación o paga extraordinaria, el límite de
    inembargabilidad estará constituido por el doble del importe del salario mínimo interprofesional mensual y en el caso de que en el salario
    mensual percibido estuviera incluida la parte proporcional de las pagas o gratificaciones extraordinarias, el límite de inembargabilidad estará
    constituido por el importe del salario mínimo interprofesional en cómputo anual prorrateado entre doce meses» -/
def Month.untouchable (m : Month) (smw yearly : Nat) : NatCents :=
  match m with
  | .plain => smw
  | .withExtra => 2 * smw
  | .prorated => yearly / 12

/-- What can be attached of a month: the scale on the part above the limit. Reading adopted: each euro above it is taken at the rate that the scale
    gives to its place, so that in a month with an extra payment the first rate that works is that of the third minimum wage; neither act says how
    the limit of the Statute and the steps of the Code go together. -/
def attachable (m : Month) (smw yearly rebate net : Nat) : NatCents :=
  (scaleUnits smw rebate net - scaleUnits smw rebate (min net (m.untouchable smw yearly))) / 10000

/-- FINDING: the Code and the Statute give different sums for a month with an extra payment. The Code frees one minimum wage and takes thirty per
    cent of the second; the Statute frees both. For 2 442 € in June 2026 the one gives 366,30 € to the creditor and the other nothing. Art. 607 has
    not been changed since art. 27.2 of the Statute was. -/
theorem extra_payment_month :
    scale 122100 0 244200 = 36630 ∧ attachable .withExtra 122100 1709400 0 244200 = 0 ∧ attachable .plain 122100 1709400 0 244200 = 36630 := by decide

theorem slice_mono (s lo hi : Nat) {a b : Nat} (h : a ≤ b) : slice s a lo hi ≤ slice s b lo hi := by unfold slice; omega

/-- More income never gives the creditor less. -/
theorem scaleUnits_mono (s r : Nat) {a b : Nat} (h : a ≤ b) : scaleUnits s r a ≤ scaleUnits s r b := by
  have h1 := slice_mono s 1 2 h
  have h2 := slice_mono s 2 3 h
  have h3 := slice_mono s 3 4 h
  have h4 := slice_mono s 4 5 h
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

/-- Up to the minimum wage nothing can be taken. -/
theorem nothing_below (s r n : Nat) (h : n ≤ s) : scale s r n = 0 := by
  have e : scaleUnits s r n = 0 := by
    unfold scaleUnits slice
    rw [show min n (2 * s) - 1 * s = 0 by omega, show min n (3 * s) - 2 * s = 0 by omega, show min n (4 * s) - 3 * s = 0 by omega,
      show min n (5 * s) - 4 * s = 0 by omega, show n - 5 * s = 0 by omega]
    simp
  unfold scale; rw [e]

/-- The relief never gives the creditor more. -/
theorem rebate_helps (s n : Nat) {a b : Nat} (h : a ≤ b) : scale s b n ≤ scale s a n :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

/-- FINDING: the relief for family charges has two readings. Fifteen per cent less in the percentages can turn thirty per cent into 25,5 or into
    15. The model takes a part of the percentage; for 2 442 € in 2026 the attachment is 311,35 €, and by the other reading it would be 183,15 €.
    [L:2000:1 art. 607] «una rebaja de entre un 10 a un 15 por ciento en los porcentajes» -/
theorem relief_two_readings : scale 122100 15 244200 = 31135 ∧ applyBpsFloor (244200 - 122100) (3000 - 1500) = 18315 := by decide

/-- Which rules hold for the creditor. -/
inductive Creditor where
  | ordinary
  /-- Maintenance owed by law: children, spouse, relatives; by a judgment, decree or deed. -/
  | maintenance
  /-- Compensatory pension after a divorce. -/
  | compensatoryPension (requestedAndNeedShown : Bool)
  deriving DecidableEq, Repr

/-- Whether the scale limits the attachment; where it does not, the court fixes the sum, even below the minimum wage. [L:2000:1 art. 608] «Lo
    dispuesto en el artículo anterior no será de aplicación cuando se proceda por ejecución de sentencia que condene al pago de alimentos, en todos
    los casos en que la obligación de satisfacerlos nazca directamente de la Ley» «Tampoco será de aplicación lo dispuesto en el artículo anterior
    cuando se proceda por ejecución de sentencia, decreto o escritura pública que establezca el pago de pensión compensatoria siempre que la parte
    ejecutante así lo solicite y acredite una necesidad económica que lo justifique, previa ponderación de la situación económica del ejecutante y
    ejecutado.» «el tribunal fijará la cantidad que puede ser embargada» -/
def Creditor.boundByScale : Creditor → Bool
  | .ordinary => true
  | .maintenance => false
  | .compensatoryPension requested => !requested

/-- What an attachment beyond the limit is worth. [L:2000:1 art. 609] «El embargo trabado sobre bienes inembargables será nulo de pleno derecho.»
    Reading adopted: void for the excess. -/
def validPart (c : Creditor) (attached allowed : NatCents) : NatCents := if c.boundByScale then min attached allowed else attached

/-- Net 2 000 € a month in 2026: 233,70 €. Net 7 000 €: 366,30 + 610,50 + 732,60 + 915,75 + 805,50 €. -/
theorem attachment_example :
    attachable .plain 122100 1709400 0 200000 = 23370 ∧ attachable .plain 122100 1709400 0 700000 = 36630 + 61050 + 73260 + 91575 + 80550 ∧
    attachable .prorated 122100 1709400 0 142450 = 0 := by decide

end SpanishLaw.Labour.WageAttachment
