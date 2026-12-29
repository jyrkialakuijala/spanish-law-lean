import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Mortgage debtors in hardship

Who is at the threshold of exclusion, when the code of good practice binds a lender, the default interest then, the stay of evictions of vulnerable families, and what
remains of the debt after the home was sold.

COVERS RDL:2012:6 1-7
COVERS L:2013:1 1-2
LEFT OUT RDL:2012:6 1: object of the decree-law
LEFT OUT RDL:2012:6 3: proof of the circumstances; pensioners who count as disabled
LEFT OUT RDL:2012:6 3-bis: the sureties in exclusion are in Civil/Security.lean
LEFT OUT RDL:2012:6 5: the measures themselves stand in the annex, which is not in the consolidated text by articles
LEFT OUT RDL:2012:6 4: that no other debtor or contract has the milder default interest
LEFT OUT L:2019:5 25: no interest on default interest; see Civil/MortgageCredit.lean
LEFT OUT RDL:2012:6 6: supervision by a commission
LEFT OUT RDL:2012:6 7: liability of a debtor who used the measures without right; only its lowest amount is modelled
LEFT OUT L:2013:1 2: documents that prove the circumstances
LEFT OUT L:2000:1 575: the sum for which enforcement is ordered; only the cap on costs is modelled
LEFT OUT L:2000:1 579: enforcement for the rest against other goods; only the relief of the debtor who lost his home is modelled
LEFT OUT L:2000:1 693: early maturity is in Civil/MortgageCredit.lean; costs of the release of the home

The amounts hang on the public income index (IPREM), an input here: its yearly sum of fourteen payments, in cents.
-/

namespace SpanishLaw.Civil.MortgageDebtors

open SpanishLaw.Core

/-! ## Income limits -/

/-- Health of a member of the family unit, as far as the limits of income turn on it. -/
inductive Condition where
  | none
  /-- Degree of disability in per cent. -/
  | disability (percent : Nat)
  | dependentPerson
  /-- Illness that permanently prevents work. -/
  | permanentIllness
  /-- Cerebral palsy, mental illness or intellectual disability with this degree. -/
  | intellectual (percent : Nat)
  /-- Physical or sensory disability with this degree. -/
  | physical (percent : Nat)
  /-- Grave illness that prevents the person, or the one who cares for him, from working. -/
  | graveIllness
  /-- Not a member of the family unit but a relative to the third degree who lives in the home, disabled, dependent or gravely ill, for a time or
      for good. -/
  | cohabitingRelative
  deriving DecidableEq, Repr

/-- Limit of the family income for the code of good practice, in multiples of the index. `ofDebtor`: the condition is that of the mortgage debtor
    himself.
    [RDL:2012:6 art. 3] «no supere el límite de tres veces el Indicador Público de Renta de Efectos Múltiples anual de catorce pagas.» «El límite
    previsto en el párrafo anterior será de cuatro veces el Indicador Público de Renta de Efectos Múltiples anual de catorce pagas en caso de que
    alguno de los miembros de la unidad familiar tenga declarada discapacidad superior al 33 por ciento, situación de dependencia o enfermedad
    que le incapacite acreditadamente de forma permanente para realizar una actividad laboral, o de cinco veces dicho indicador, en el caso de
    que un deudor hipotecario sea persona con parálisis cerebral, con enfermedad mental, o con discapacidad intelectual, con un grado de
    discapacidad reconocido igual o superior al 33 por ciento, o persona con discapacidad física o sensorial, con un grado de discapacidad
    reconocido igual o superior al 65 por ciento, así como en los casos de enfermedad grave que incapacite acreditadamente, a la persona o a su
    cuidador, para realizar una actividad laboral.» -/
def Condition.exclusionMultiple (ofDebtor : Bool) : Condition → Nat
  | .none | .cohabitingRelative => 3
  | .disability p => if 33 < p then 4 else 3
  | .dependentPerson | .permanentIllness => 4
  | .intellectual p => if ofDebtor && decide (33 ≤ p) then 5 else if 33 < p then 4 else 3
  | .physical p => if ofDebtor && decide (65 ≤ p) then 5 else if 33 < p then 4 else 3
  | .graveIllness => 5

/-- Limit of the family income for the stay of the eviction, before the addition for children.
    [L:2013:1 art. 1] «Que el conjunto de los ingresos de los miembros de la unidad familiar no supere el límite de tres veces el Indicador
    Público de Renta de Efectos Múltiples anual de catorce pagas. Dicho límite será de cuatro veces el Indicador Público de Renta de Efectos
    Múltiples anual de catorce pagas en los supuestos previstos en las letras d) y f) del apartado anterior, y de cinco veces dicho indicador en
    el caso de que el ejecutado sea persona con parálisis cerebral, con enfermedad mental o con discapacidad intelectual, con un grado de
    discapacidad reconocido igual o superior al 33 por ciento» «tenga reconocido un grado de discapacidad igual o superior al 33 por ciento,
    situación de dependencia o enfermedad que le incapacite acreditadamente de forma permanente para realizar una actividad laboral.» Letter f
    adds relatives who live there: «parentesco hasta el tercer grado de consanguinidad o afinidad, y que se encuentren en situación personal de
    discapacidad, dependencia, enfermedad grave que les incapacite acreditadamente de forma temporal o permanente para realizar una actividad
    laboral.» -/
def Condition.evictionMultiple (ofDebtor : Bool) : Condition → Nat
  | .none => 3
  | .disability p => if 33 ≤ p then 4 else 3
  | .dependentPerson | .permanentIllness | .cohabitingRelative => 4
  | .intellectual p => if ofDebtor && decide (33 ≤ p) then 5 else if 33 ≤ p then 4 else 3
  | .physical p => if ofDebtor && decide (65 ≤ p) then 5 else if 33 ≤ p then 4 else 3
  | .graveIllness => 5

/-- FINDING: a degree of exactly 33 per cent lifts the income limit for the stay of
    the eviction and not for the code of good practice: one text counts it in, the other out.
    [L:2013:1 art. 1] «igual o superior al 33 por ciento»
    [RDL:2012:6 art. 3] «superior al 33 por ciento» -/
theorem thirty_three_per_cent (d : Bool) :
    (Condition.disability 33).evictionMultiple d = 4 ∧ (Condition.disability 33).exclusionMultiple d = 3 := by cases d <;> decide

/-- The stay of the eviction is never the stricter of the two. -/
theorem eviction_limit_not_stricter (c : Condition) (d : Bool) : c.exclusionMultiple d ≤ c.evictionMultiple d := by
  cases c <;> cases d <;> simp only [Condition.exclusionMultiple, Condition.evictionMultiple] <;> (repeat' split) <;> simp_all <;> omega

/-! ## Threshold of exclusion -/

/-- Family circumstances that count as special vulnerability. -/
inductive Family where
  | large
  | singleParentWithChildren
  | withMinor
  | disabledMember
  | dependentRelativeInHome
  | victimOfViolence
  | debtorOver60
  deriving DecidableEq, Repr

structure Household where
  income : NatCents
  netIncome : NatCents
  /-- Instalments of the mortgage over the same time as the net income. -/
  instalments : NatCents
  condition : Condition
  conditionOfDebtor : Bool
  /-- The weight of the mortgage on the income grew in the last four years; `growthPercent`: by the factor times one hundred (150: one and a half
      times). -/
  growthPercent : Nat
  vulnerable : List Family
  childrenInCharge : Nat
  /-- The mortgaged home is the only one that the debtor owns, and the loan was made to buy it. -/
  onlyHomeAndToBuyIt : Bool
  deriving DecidableEq, Repr

/-- Share of the net income above which the instalments must lie: fifty per cent, forty with a condition that raises the limit of income.
    [RDL:2012:6 art. 3] «Que la cuota hipotecaria resulte superior al 50 por cien de los ingresos netos que perciba el conjunto de los miembros
    de la unidad familiar. Dicho porcentaje será del 40 por cien cuando alguno de dichos miembros sea una persona en la que concurren las
    circunstancias previstas en el segundo párrafo de la letra a).» -/
def Household.instalmentShare (h : Household) : Nat := if 3 < h.condition.exclusionMultiple h.conditionOfDebtor then 40 else 50

/-- Whether the debtor of a loan on the habitual home is at the threshold.
    [RDL:2012:6 art. 3] «cuando concurran en ellos todas las circunstancias siguientes» «b) Que, en los cuatro años anteriores al momento de la
    solicitud, la unidad familiar haya sufrido una alteración significativa de sus circunstancias económicas, en términos de esfuerzo de acceso a
    la vivienda, o hayan sobrevenido en dicho período circunstancias familiares de especial vulnerabilidad. A estos efectos se entenderá que se
    ha producido una alteración significativa de las circunstancias económicas cuando el esfuerzo que represente la carga hipotecaria sobre la
    renta familiar se haya incrementado.» `vulnerable` lists only circumstances that arose in the four years. -/
def Household.atThreshold (h : Household) (iprem : NatCents) : Bool :=
  decide (h.income ≤ iprem * h.condition.exclusionMultiple h.conditionOfDebtor) && (decide (100 < h.growthPercent) || !h.vulnerable.isEmpty) &&
    decide (h.netIncome * h.instalmentShare < h.instalments * 100)

/-- Further conditions for a reduction of the debt and for giving the home in payment.
    [RDL:2012:6 art. 3] «Para la aplicación de las medidas complementarias y sustitutivas de la ejecución hipotecaria a que se refieren los
    apartados 2 y 3 del anexo, será además preciso que se cumplan los siguientes requisitos. a) Que el conjunto de los miembros de la unidad
    familiar carezca de cualesquiera otros bienes o derechos patrimoniales suficientes con los que hacer frente a la deuda. b) Que se trate de un
    crédito o préstamo garantizado con hipoteca que recaiga sobre la única vivienda en propiedad del deudor o deudores y concedido para la
    adquisición de la misma. c) Que se trate de un crédito o préstamo que carezca de otras garantías, reales o personales o, en el caso de
    existir estas últimas, que carezca de otros bienes o derechos patrimoniales suficientes con los que hacer frente a la deuda. d) En el caso de
    que existan codeudores que no formen parte de la unidad familiar, deberán estar incluidos en las circunstancias a), b) y c) anteriores.» -/
def furtherMeasuresOpen (h : Household) (iprem : NatCents) (noOtherGoods noOtherSecurityOrSuretyWithoutGoods codebtorsToo : Bool) : Bool :=
  h.atThreshold iprem && h.onlyHomeAndToBuyIt && noOtherGoods && noOtherSecurityOrSuretyWithoutGoods && codebtorsToo

/-! ## Code of good practice -/

/-- Whether the price of the home allows the measures. `reference`: surface times mean price of the year and province. `givingInPayment`: the
    measure is the giving of the home in payment.
    [RDL:2012:6 art. 5] «cuando el precio de adquisición del bien inmueble hipotecado no exceda en un 20 por ciento del que resultaría de
    multiplicar la extensión del inmueble, por el precio medio por metro cuadrado para vivienda libre» «con un límite absoluto de 300.000 euros.»
    «No obstante, solo podrán acogerse a las medidas previstas en el apartado 3 del Código las hipotecas constituidas en garantía de préstamos o
    créditos concedidos, cuando el precio de adquisición del bien inmueble hipotecado no exceda del que resultaría» «con un límite absoluto de
    250.000 euros.» Reading adopted: the third section of the code is the giving of the home in payment; the annex, which is not in the text by
    articles, would have to confirm it. -/
def priceAllows (price reference : Nat) (givingInPayment : Bool) : Bool :=
  if givingInPayment then decide (price ≤ reference) && decide (price ≤ euros 250000)
  else decide (price * 100 ≤ reference * 120) && decide (price ≤ euros 300000)

/-- The third measure is the narrowest: a home that passes there passes for all. -/
theorem giving_is_narrower (p r : Nat) (h : priceAllows p r true = true) : priceAllows p r false = true := by
  simp [priceAllows, euros] at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, decide_eq_true (Nat.le_trans (of_decide_eq_true h2) (by decide : (25000000 : Nat) ≤ 30000000))⟩

/-- When the code binds the lender. [RDL:2012:6 art. 5] «El Código de Buenas Prácticas incluido en el Anexo será de adhesión voluntaria» «Desde
    la adhesión de la entidad de crédito, y una vez que se produzca la acreditación por parte del deudor de que se encuentra situado dentro del
    umbral de exclusión, serán de obligada aplicación las previsiones del Código de Buenas Prácticas.» «desde la adhesión, el contenido del
    Código de Buenas Prácticas se incorporará a toda la cartera de contratos de la entidad adherida y su contenido será oponible a terceros»
    [RDL:2012:6 art. 2] «que estén vigentes a la fecha de entrada en vigor o que se suscriban posteriormente.» -/
def codeBinds (lenderJoined provedThreshold priceOk : Bool) : Bool := lenderJoined && provedThreshold && priceOk

/-- Last day of the first adhesion and the day until which notice of withdrawal must be given.
    [RDL:2012:6 art. 5] «La adhesión de la entidad se entenderá producida por un plazo de dos años, prorrogable automáticamente por períodos
    anuales, salvo denuncia expresa de la entidad adherida, notificada a la Secretaría General del Tesoro y Política Financiera con una
    antelación mínima de tres meses.» `years`: how many yearly extensions have passed. Reading adopted: the notice is counted three calendar
    months back in months of the date of adhesion. -/
def adhesionEnds (joined : Date) (years : Nat) : Date := joined.addMonths (24 + 12 * years)
def withdrawalNoticeBy (joined : Date) (years : Nat) : Date := joined.addMonths (21 + 12 * years)

/-- Highest default margin above the ordinary rate, in basis points, from the day on which a debtor at the threshold asked for a measure and
    proved his state.
    [RDL:2012:6 art. 4] «el interés moratorio aplicable desde el momento en que el deudor solicite a la entidad la aplicación de cualquiera de
    las medidas del código de buenas prácticas y acredite ante la entidad que se encuentra en dicha circunstancia, será, como máximo, el
    resultante de sumar a los intereses remuneratorios pactados en el préstamo un 2 por cien sobre el capital pendiente del préstamo.» In other
    cases the margin of three points holds:
    [L:2019:5 art. 25] «el interés de demora será el interés remuneratorio más tres puntos porcentuales»
    Reading adopted: the decree-law, which speaks of these debtors alone, goes before the general rule. -/
def defaultMarginBps (atThreshold askedAndProved : Bool) : BasisPoints := if atThreshold && askedAndProved then 200 else 300

/-- FINDING (on the readings that the decree-law goes before the act of 2019 for these debtors, and that its two per cent is taken on all the
    capital outstanding): two bases for the same interest. The general rule counts it on the principal that is overdue, the rule for debtors in exclusion on
    the whole capital that is outstanding; so in the first months of default the rule made to spare the poorest can cost them more. 200,000 euros
    outstanding, 2,000 overdue, one year: 4,000 euros against 60.
    [L:2019:5 art. 25] «El interés de demora sólo podrá devengarse sobre el principal vencido y pendiente de pago» That the base of the second
    rule is no longer to be used beside the act of 2019 is a possible reading, which its text does not state. -/
theorem relief_can_cost_more :
    applyBpsFloor (euros 2000) (defaultMarginBps false false) = euros 60 ∧ applyBpsFloor (euros 200000) (defaultMarginBps true true) = euros 4000 := by decide

/-- Lowest liability of who used the measures without right. [RDL:2012:6 art. 7] «El importe de los daños, perjuicios y gastos no puede resultar
    inferior al beneficio indebidamente obtenido por el deudor por la aplicación de la norma.» -/
def misuseLiability (damage benefit : NatCents) : NatCents := max damage benefit

/-! ## Stay of the eviction -/

/-- Last day of the stay: the act came into force on 15 May 2013.
    [L:2013:1 art. 1] «Hasta transcurridos quince años desde la entrada en vigor de esta ley, no procederá el lanzamiento cuando en un proceso
    judicial o extrajudicial de ejecución hipotecaria se hubiera adjudicado al acreedor, o a cualquier otra persona física o jurídica la vivienda
    habitual de personas que se encuentren en los supuestos de especial vulnerabilidad y en las circunstancias económicas previstas en este
    artículo.»
    [L:2013:1 art. df-4] «Esta Ley entrará en vigor el día de su publicación en el “Boletín Oficial del Estado”.» -/
def stayEnds : Date := civilExpiry ⟨2013, 5, 15⟩ (.years 15)

/-- Limit of income with the addition for children, in hundredths of the index.
    [L:2013:1 art. 1] «El límite definido para cada caso se incrementará por cada hijo a cargo dentro de la unidad familiar en: i. 0,15 veces el
    IPREM para las familias monoparentales; ii. 0,10 veces el IPREM para el resto de familias.» -/
def evictionLimitHundredths (c : Condition) (ofDebtor singleParent : Bool) (children : Nat) : Nat :=
  c.evictionMultiple ofDebtor * 100 + children * (if singleParent then 15 else 10)

/-- Whether the family can stay on `today`. `belongs`: it is one of the vulnerable groups of the second paragraph of the article, an unemployed
    debtor included.
    [L:2013:1 art. 1] «c) Que la cuota hipotecaria resulte superior al 50 por cien de los ingresos netos que perciba el conjunto de los miembros
    de la unidad familiar. d) Que se trate de un crédito o préstamo garantizado con hipoteca que recaiga sobre la única vivienda en propiedad del
    deudor y concedido para la adquisición de la misma.» «cuando el esfuerzo que represente la carga hipotecaria sobre la renta familiar se haya
    multiplicado por al menos 1,5.» -/
def mayStay (h : Household) (iprem : NatCents) (belongs singleParent : Bool) (today : Date) : Bool :=
  decide (today ≤ stayEnds) && belongs && decide (h.income * 100 ≤ iprem * evictionLimitHundredths h.condition h.conditionOfDebtor singleParent h.childrenInCharge) &&
    decide (150 ≤ h.growthPercent) && decide (h.netIncome * 50 < h.instalments * 100) && h.onlyHomeAndToBuyIt

theorem stay_ends_in_2028 : stayEnds = ⟨2028, 5, 15⟩ := by decide

/-- After that day nobody is protected by this article, however poor. -/
theorem no_stay_afterwards (h : Household) (i : NatCents) (b s : Bool) (t : Date) (k : ¬ t ≤ stayEnds) : mayStay h i b s t = false := by
  simp [mayStay, k]

/-! ## What remains of the debt after the home is gone -/

/-- Sum that frees the debtor whose home was awarded and did not cover the debt. `rest`: what was still owed on the day of the award; `interest`:
    the legal interest on it until the payment.
    [L:2000:1 art. 579] «El ejecutado quedará liberado si su responsabilidad queda cubierta, en el plazo de cinco años desde la fecha del decreto
    de aprobación del remate o adjudicación, por el 65 por cien de la cantidad total que entonces quedara pendiente, incrementada exclusivamente
    en el interés legal del dinero hasta el momento del pago. Quedará liberado en los mismos términos si, no pudiendo satisfacer el 65 por cien
    dentro del plazo de cinco años, satisficiera el 80 por cien dentro de los diez años. De no concurrir las anteriores circunstancias, podrá el
    acreedor reclamar la totalidad de lo que se le deba»
    Reading adopted: the percentage is taken of the rest with its legal interest. The result is rounded up. -/
def releaseSum (award paidOn : Date) (rest interest : NatCents) : Option NatCents :=
  if paidOn ≤ civilExpiry award (.years 5) then some (((rest + interest) * 65 + 99) / 100)
  else if paidOn ≤ civilExpiry award (.years 10) then some (((rest + interest) * 80 + 99) / 100)
  else none

/-- A rest of 40,000 euros: 26,000 on the last day of the five years, 32,000 the day after, all of it after ten years. -/
theorem release_example :
    releaseSum ⟨2026, 2, 1⟩ ⟨2031, 2, 1⟩ (euros 40000) 0 = some (euros 26000) ∧
    releaseSum ⟨2026, 2, 1⟩ ⟨2031, 2, 2⟩ (euros 40000) 0 = some (euros 32000) ∧
    releaseSum ⟨2026, 2, 1⟩ ⟨2036, 2, 2⟩ (euros 40000) 0 = none := by decide

/-- What the debtor still owes when the creditor, or a company of his group, sells the home within ten years of the approval.
    [L:2000:1 art. 579] «dentro del plazo de 10 años desde la aprobación, procedieran a la enajenación de la vivienda, la deuda remanente que
    corresponda pagar al ejecutado en el momento de la enajenación se verá reducida en un 50 por cien de la plusvalía obtenida en tal venta, para
    cuyo cálculo se deducirán todos los costes que debidamente acredite el ejecutante.» -/
def afterResale (stillOwed gainAfterCosts : NatCents) (approved soldOn : Date) : NatCents :=
  if soldOn ≤ civilExpiry approved (.years 10) then stillOwed - gainAfterCosts / 2 else stillOwed

/-- Release of the habitual home before the end of the auction by payment of what is overdue: whether a second release is open.
    [L:2000:1 art. 693] «Si el bien hipotecado fuese la vivienda habitual, el deudor podrá, aun sin el consentimiento del acreedor, liberar el
    bien mediante la consignación de las cantidades expresadas en el párrafo anterior. Liberado un bien por primera vez, podrá liberarse en
    segunda o ulteriores ocasiones siempre que, al menos, medien tres años entre la fecha de la liberación y la del requerimiento de pago
    judicial o extrajudicial efectuada por el acreedor.» -/
def mayReleaseHome (lastRelease : Option Date) (demand : Date) : Bool := match lastRelease with
  | none => true
  | some r => decide (civilExpiry r (.years 3) ≤ demand)

/-- Highest costs that a debtor who loses his habitual home bears. [L:2000:1 art. 575] «En todo caso, en el supuesto de ejecución de vivienda
    habitual las costas exigibles al deudor ejecutado no podrán superar el 5 por cien de la cantidad que se reclame en la demanda ejecutiva.» -/
def costsCap (claimed : NatCents) : NatCents := applyBpsFloor claimed 500

end SpanishLaw.Civil.MortgageDebtors
