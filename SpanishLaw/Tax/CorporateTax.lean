import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Corporate income tax

Rates with the reduction of 2025 to 2029, costs that do not count, the limits for interest and losses, related parties, dividends from subsidiaries, the minimum tax, withholding on what is paid to companies.

COVERS L:2014:27 5, 13-16, 18, 21, 25, 26, 29, 30-bis, 40, 101, 124, 128
COVERS L:2014:27 da-15, dt-44
LEFT OUT L:2014:27 5: how the assets are valued and which securities do not count as such
LEFT OUT L:2014:27 13: banks; the loss of value of fixed assets and shares, which counts only on the sale
LEFT OUT L:2014:27 14: pensions, environmental plans, insurers, guarantees for repairs, shares given to staff
LEFT OUT L:2014:27 15: letters h), k), l) and n)
LEFT OUT L:2014:27 15-bis: mismatches between the laws of two states
LEFT OUT L:2014:27 dt-44: entities with a rate of their own keep it
LEFT OUT L:2014:27 16: debt for the purchase of shares, banks and insurers, the last period of an entity
LEFT OUT L:2014:27 18: methods of valuation, documents and their fines, professional companies, prior agreements, cost sharing
LEFT OUT L:2014:27 21: subsidiaries that are holdings, participating loans, foreign subsidiaries taxed only in some years, shares lent
LEFT OUT L:2014:27 25: contributions and reserves that do not count, breach of the conditions
LEFT OUT L:2014:27 26: sums waived by creditors, the last period of an entity, the ten years in which old losses may be checked
LEFT OUT L:2014:27 29: funds and investment companies with 1 per cent, banks and hydrocarbons with 30, credit cooperatives
LEFT OUT L:2014:27 30-bis: cooperatives, the Canary Islands, the order of the deductions
LEFT OUT L:2014:27 40: how to choose the second method when the period is not the calendar year
LEFT OUT L:2014:27 101: groups of companies and families, whose turnover is added up; mergers; the first period of a new entity
LEFT OUT L:2014:27 128: exemptions that the regulation adds, such as those for some rents; bodies without tax; foreign insurers; Ceuta and Melilla
LEFT OUT L:2014:27 124: exempt and partly exempt entities
-/

namespace SpanishLaw.Tax.CorporateTax

open SpanishLaw.Core

/-! ## Rates -/

/-- An entity taxed by the first paragraph of art. 29. -/
structure Entity where
  /-- Net turnover of the period before, raised to a year, with that of the group. -/
  turnover : NatCents
  /-- Was small in the period in which it reached 10 million euro and in the two before, and that period is one of the last three. -/
  grewInLastThreePeriods : Bool
  /-- *Entidad patrimonial*: more than half of the assets are securities or are not used in a business. -/
  assetHolding : Bool
  /-- New entity with a business of its own, in the first period with a positive base or the next one. -/
  newWithProfit : Bool
  deriving DecidableEq, Repr

/-- [L:2014:27 art. 5] «aquella en la que más de la mitad de su activo esté constituido por valores o no esté afecto, en los términos del apartado anterior, a una actividad económica»
    «En el caso de arrendamiento de inmuebles, se entenderá que existe actividad económica, únicamente cuando para su ordenación se utilice, al menos, una persona empleada con contrato laboral y jornada completa.» -/
def isAssetHolding (assets securitiesOrUnused : NatCents) : Bool := decide (assets < 2 * securitiesOrUnused)

/-- Whether an entity is new for the rate of 15 per cent.
    [L:2014:27 art. 29] «realizada con carácter previo por otras personas o entidades vinculadas en el sentido del artículo 18 de esta ley y transmitida, por cualquier título jurídico, a la entidad de nueva creación»
    «ejercida, durante el año anterior a la constitución de la entidad, por una persona física que ostente una participación, directa o indirecta, en el capital o en los fondos propios de la entidad de nueva creación superior al 50 por ciento»
    «No tendrán la consideración de entidades de nueva creación aquellas que formen parte de un grupo» -/
def isNew (businessTakenFromRelatedParty : Bool) (founderDidItYearBefore : Bool) (founderShare : BasisPoints) (inGroup : Bool) : Bool :=
  !businessTakenFromRelatedParty && !(founderDidItYearBefore && decide (5000 < founderShare)) && !inGroup

/-- Small entity (*entidad de reducida dimensión*).
    [L:2014:27 art. 101] «siempre que el importe neto de la cifra de negocios habida en el período impositivo inmediato anterior sea inferior a 10 millones de euros. No obstante, dichos incentivos no resultarán de aplicación cuando la entidad tenga la
    consideración de entidad patrimonial» «también serán de aplicación en los 3 períodos impositivos inmediatos y siguientes a aquel período impositivo en que la entidad o conjunto de entidades a que se refiere el apartado anterior, alcancen la referida
    cifra de negocios de 10 millones de euros» -/
def Entity.isSmall (e : Entity) : Bool := !e.assetHolding && (decide (e.turnover < euros 10000000) || e.grewInLastThreePeriods)

/-- Rates by the year in which the period starts: up to 50,000 euro of base, and above. The new general rates came in steps.
    [L:2014:27 art. 29] «El tipo general de gravamen para los contribuyentes de este Impuesto será el 25 por ciento, excepto para las entidades cuyo importe neto de la cifra de negocios del período impositivo inmediato anterior sea inferior a 1 millón de
    euros» «Por la parte de base imponible comprendida entre 0 y 50.000 euros, al tipo del 17 por ciento.» «Por la parte de base imponible restante, al tipo del 20 por ciento.» «las entidades que cumplan las previsiones previstas en el artículo 101 de esta
    ley tributarán al tipo del 20 por ciento» «en el primer período impositivo en que la base imponible resulte positiva y en el siguiente, al tipo del 15 por ciento»
    «Los tipos de gravamen del 20 por ciento, 17 por ciento y del 15 por ciento previstos en este apartado no resultarán de aplicación a aquellas entidades que tengan la consideración de entidad patrimonial»
    [L:2014:27 art. dt-44] «Por la parte de base imponible comprendida entre 0 y 50.000 euros, al tipo del 21 por ciento.» «tributarán al 24 %» «Por la parte de base imponible comprendida entre 0 y 50.000 euros, al tipo del 19 por ciento.» «Por la parte de base
    imponible restante, al tipo del 21 por ciento.» «tributarán al 23 %» «dentro del año 2027» «tributarán al 22 %» «dentro del año 2028» «tributarán al 21 %»
    `none` before 2025, when other rates held. Reading adopted: the rates of 2025 and 2026 for small turnover give way for an asset-holding entity, as those of art. 29 do. -/
def Entity.rates (e : Entity) (year : Nat) : Option (BasisPoints × BasisPoints) :=
  if year < 2025 then none
  else if e.assetHolding then some (2500, 2500)
  else if e.newWithProfit then some (1500, 1500)
  else if e.turnover < euros 1000000 then some (if year = 2025 then (2100, 2200) else if year = 2026 then (1900, 2100) else (1700, 2000))
  else if e.isSmall then
    let r := if year = 2025 then 2400 else if year = 2026 then 2300 else if year = 2027 then 2200 else if year = 2028 then 2100 else 2000
    some (r, r)
  else some (2500, 2500)

/-- Gross tax. For a period shorter than a year the lower part of the base shrinks with its days.
    [L:2014:27 art. 29] «la resultante de aplicar a 50.000 euros la proporción en la que se hallen el número de días del período impositivo entre 365 días» -/
def Entity.tax (e : Entity) (year days : Nat) (base : NatCents) : Option NatCents :=
  (e.rates year).map fun (low, high) =>
    let first := min base (if days < 365 then euros 50000 * days / 365 else euros 50000)
    (first * low + (base - first) * high) / 10000

/-- No entity is ever taxed above 25 per cent of the base. -/
theorem never_above_general (e : Entity) (y d : Nat) (b t : NatCents) (h : e.tax y d b = some t) : t ≤ b * 2500 / 10000 := by
  unfold Entity.tax at h
  cases r : e.rates y with
  | none => simp [r] at h
  | some p =>
    obtain ⟨lo, hi⟩ := p
    have bound : lo ≤ 2500 ∧ hi ≤ 2500 := by
      unfold Entity.rates at r
      simp only [] at r
      (repeat' split at r) <;> simp at r <;> (obtain ⟨rfl, rfl⟩ := r; decide)
    simp only [r, Option.map_some, Option.some.injEq] at h
    rw [← h]
    apply Nat.div_le_div_right
    generalize hf : min b (if d < 365 then euros 50000 * d / 365 else euros 50000) = f
    have hfb : f ≤ b := by rw [← hf]; exact Nat.min_le_left _ _
    have h1 : f * lo ≤ f * 2500 := Nat.mul_le_mul_left f bound.1
    have h2 : (b - f) * hi ≤ (b - f) * 2500 := Nat.mul_le_mul_left _ bound.2
    have h3 : f * 2500 + (b - f) * 2500 = b * 2500 := by rw [← Nat.add_mul, Nat.add_sub_cancel' hfb]
    exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq h3)

/-- FINDING: the turnover of the year before is a cliff. With the same profit of 300,000 euro in 2026 an entity whose turnover was one cent under a million pays 62,000 euro, at a million 69,000, and at ten million 75,000. -/
theorem turnover_cliff :
    (⟨euros 1000000 - 1, false, false, false⟩ : Entity).tax 2026 365 (euros 300000) = some (euros 62000) ∧
    (⟨euros 1000000, false, false, false⟩ : Entity).tax 2026 365 (euros 300000) = some (euros 69000) ∧
    (⟨euros 10000000, false, false, false⟩ : Entity).tax 2026 365 (euros 300000) = some (euros 75000) := by decide

/-- The steps down to 2029. -/
theorem small_entity_path :
    let e : Entity := ⟨euros 5000000, false, false, false⟩
    ([2025, 2026, 2027, 2028, 2029].map fun y => e.tax y 365 (euros 100000)) = [some (euros 24000), some (euros 23000), some (euros 22000), some (euros 21000), some (euros 20000)] := by decide

/-! ## Costs -/

/-- A cost in the accounts. -/
inductive Cost where
  | dividend | corporateTax
  /-- Criminal or administrative fine. -/
  | fine
  /-- Surcharge for paying late without a demand, or of enforcement. -/
  | surcharge
  | gamblingLoss
  /-- Gift or bounty with no relation to income. -/
  | gift
  /-- Attention to clients or suppliers. -/
  | hospitality
  /-- By custom to the staff, or to promote sales, or tied to income. -/
  | staffCustomOrPromotion
  /-- Pay of directors for senior management or other work under a contract of employment. -/
  | directorForManagement
  | contraryToLaw
  /-- For obligations that are only implied. -/
  | tacitProvision
  /-- For contracts whose costs of performance are higher than the benefits expected from them. -/
  | lossMakingContract
  /-- The lender's stamp duty on a deed of mortgage loan. -/
  | lendersStampDuty
  /-- Service from or paid through a tax haven; whether it is proved that the operation was really carried out. -/
  | taxHaven (provedReal : Bool)
  /-- For restructuring due by law or contract. -/
  | restructuringDue
  | ordinary
  deriving DecidableEq, Repr

/-- Deductible part of a cost.
    [L:2014:27 art. 15] «Los que representen una retribución de los fondos propios.» «Las multas y sanciones penales y administrativas, los recargos del período ejecutivo y el recargo por declaración extemporánea sin requerimiento previo.» «Las
    pérdidas del juego.» «Los donativos y liberalidades. No se entenderán comprendidos en esta letra e) los gastos por atenciones a clientes o proveedores ni los que con arreglo a los usos y costumbres se efectúen con respecto al personal de la empresa»
    «con el límite del 1 por ciento del importe neto de la cifra de negocios del período impositivo» «Tampoco se entenderán comprendidos en esta letra e) las retribuciones a los administradores por el desempeño de funciones de alta dirección, u otras
    funciones derivadas de un contrato de carácter laboral con la entidad.» «Los gastos de actuaciones contrarias al ordenamiento jurídico.»
    «excepto que el contribuyente pruebe que el gasto devengado responde a una operación o transacción efectivamente realizada» «La deuda tributaria del Impuesto sobre Transmisiones Patrimoniales y Actos Jurídicos Documentados, modalidad Actos Jurídicos Documentados, documentos notariales»
    [L:2014:27 art. 14] «Los concernientes a los costes de cumplimiento de contratos que excedan a los beneficios económicos que se esperan recibir de los mismos.» «Los derivados de obligaciones implícitas o tácitas.» «excepto si se refieren a obligaciones legales o contractuales y no meramente tácitas» -/
def Cost.deductible (c : Cost) (amount turnoverOfPeriod : NatCents) : NatCents :=
  match c with
  | .hospitality => min amount (turnoverOfPeriod / 100)
  | .staffCustomOrPromotion | .directorForManagement | .restructuringDue | .ordinary => amount
  | .taxHaven proved => if proved then amount else 0
  | _ => 0

/-- Deductible part of what ends an employment or the mandate of a director. [L:2014:27 art. 15] «que excedan, para cada perceptor, del mayor de los siguientes importes» «1 millón de euros» «El importe establecido con carácter obligatorio en el Estatuto de los
    Trabajadores» «aun cuando se satisfagan en varios períodos impositivos» «sin que pueda considerarse como tal la establecida en virtud de convenio, pacto o contrato»
    `compulsory`: for a collective dismissal, or one for objective causes, on economic or like grounds it is the sum for an unfair dismissal: «será el importe establecido con carácter obligatorio en el mencionado Estatuto para el despido improcedente». -/
def deductibleSeverance (paid compulsory : NatCents) : NatCents := min paid (max (euros 1000000) compulsory)

/-- Whether an unpaid claim may be written down for tax.
    [L:2014:27 art. 13] «Que haya transcurrido el plazo de 6 meses desde el vencimiento de la obligación.» «Que el deudor esté declarado en situación de concurso.» «Que el deudor esté procesado por el delito de alzamiento de bienes.»
    «Que las obligaciones hayan sido reclamadas judicialmente o sean objeto de un litigio judicial o procedimiento arbitral de cuya solución dependa su cobro.»
    «Las correspondientes a créditos adeudados por entidades de derecho público, excepto que sean objeto de un procedimiento arbitral o judicial que verse sobre su existencia o cuantía.»
    «Las correspondientes a créditos adeudados por personas o entidades vinculadas, salvo que estén en situación de concurso y se haya producido la apertura de la fase de liquidación por el juez»
    «Las correspondientes a estimaciones globales del riesgo de insolvencias de clientes y deudores.» -/
structure Claim where
  due : Date
  debtorInsolvent : Bool
  debtorAccusedOfConcealment : Bool
  inLitigation : Bool
  publicDebtor : Bool
  relatedDebtor : Bool
  liquidationOpened : Bool
  deriving DecidableEq, Repr

def Claim.writeDown (c : Claim) (endOfPeriod : Date) : Bool :=
  (decide (c.due.addMonths 6 ≤ endOfPeriod) || c.debtorInsolvent || c.debtorAccusedOfConcealment || c.inLitigation) &&
  (!c.publicDebtor || c.inLitigation) && (!c.relatedDebtor || (c.debtorInsolvent && c.liquidationOpened))

/-- A claim against a town hall waits for a lawsuit, however old it is. -/
theorem public_debtor_needs_lawsuit (c : Claim) (d : Date) (h : c.publicDebtor = true) (l : c.inLitigation = false) : c.writeDown d = false := by
  simp [Claim.writeDown, h, l]

/-- Net interest that counts in the period, and how much waits, for a period of a year. `spare` is the unused room of the five years before. The operating profit is the one of paragraph 1, before depreciation.
    [L:2014:27 art. 16] «Los gastos financieros netos serán deducibles con el límite del 30 por ciento del beneficio operativo del ejercicio.» «En todo caso, serán deducibles gastos financieros netos del período impositivo por importe de 1 millón de euros.»
    «Los gastos financieros netos que no hayan sido objeto de deducción podrán deducirse en los períodos impositivos siguientes»
    «se adicionará al límite previsto en el apartado 1 de este artículo, respecto de la deducción de gastos financieros netos en los períodos impositivos que concluyan en los cinco años inmediatos y sucesivos» -/
def interest (netInterest operatingProfit spare : NatCents) : NatCents × NatCents :=
  let limit := max (euros 1000000) (applyBpsFloor operatingProfit 3000 + spare)
  (min netInterest limit, netInterest - limit)

/-- No interest is lost: what does not count now waits without a time limit. -/
theorem interest_waits (i o s : NatCents) : (interest i o s).1 + (interest i o s).2 = i := by
  simp only [interest]
  generalize max (euros 1000000) (applyBpsFloor o 3000 + s) = l
  simp only [NatCents] at *; omega

/-- Up to a million euro of net interest the profit does not matter. -/
theorem million_always_counts (i o s : NatCents) (h : i ≤ euros 1000000) : (interest i o s).1 = i :=
  Nat.min_eq_left (Nat.le_trans h (Nat.le_max_left _ _))

/-! ## Losses of earlier years -/

/- By the note of the BOE the Constitutional Court (judgment 11/2024 of 18 January) annulled the additional provision 15 of 2016 (Real Decreto-ley 3/2016). The one quoted below is a new one, added by Ley 7/2024 for periods that begin from 1 January 2024
   and had not ended when that law came into force; `lossShare` holds for those periods only. -/
/-- Share of the base that old losses may cover, by the turnover of the twelve months before.
    [L:2014:27 art. 26] «con el límite del 70 por ciento de la base imponible previa a la aplicación de la reserva de capitalización establecida en el artículo 25 de esta Ley y a su compensación»
    [L:2014:27 art. da-15] «El 50 por ciento, cuando en los referidos 12 meses el importe neto de la cifra de negocios sea al menos de 20 millones de euros, pero inferior a 60 millones de euros.» «El 25 por ciento, cuando en los referidos 12 meses el importe
    neto de la cifra de negocios sea al menos de 60 millones de euros.» -/
def lossShare (turnover : NatCents) : BasisPoints := if turnover < euros 20000000 then 7000 else if turnover < euros 60000000 then 5000 else 2500

/-- Old losses used in a year against the base before the capitalisation reserve. `newEntity`: one of the first three periods with a positive base of a new entity.
    [L:2014:27 art. 26] «En todo caso, se podrán compensar en el período impositivo bases imponibles negativas hasta el importe de 1 millón de euros.»
    «no resultará de aplicación en el caso de entidades de nueva creación a que se refiere el artículo 29.1 de esta Ley, en los 3 primeros períodos impositivos en que se genere una base imponible positiva previa a su compensación» -/
def lossesUsed (base losses turnover : NatCents) (newEntity : Bool) : NatCents :=
  min losses (if newEntity then base else min base (max (euros 1000000) (applyBpsFloor base (lossShare turnover))))

/-- A profit of a million or less can always be covered in full, at any size. -/
theorem small_profit_covered (b l t : NatCents) (n : Bool) (h : b ≤ euros 1000000) (hl : b ≤ l) : lossesUsed b l t n = b := by
  unfold lossesUsed
  cases n
  · have : min b (max (euros 1000000) (applyBpsFloor b (lossShare t))) = b := Nat.min_eq_left (Nat.le_trans h (Nat.le_max_left _ _))
    simp only [Bool.false_eq_true, ite_false, this]; exact Nat.min_eq_right hl
  · simp only [ite_true]; exact Nat.min_eq_right hl

/-- FINDING: the turnover of the year before decides by cliffs how much of old losses counts. A base of 10 million euro with 50 million of old losses leaves 3 million to tax at a turnover under 20 million, 5 at 20 and 7.5 at 60; one euro of turnover
    moves the taxed sum by two million at the first step and by two and a half at the second. -/
theorem losses_and_turnover :
    euros 10000000 - lossesUsed (euros 10000000) (euros 50000000) (euros 19999999) false = euros 3000000 ∧
    euros 10000000 - lossesUsed (euros 10000000) (euros 50000000) (euros 20000000) false = euros 5000000 ∧
    euros 10000000 - lossesUsed (euros 10000000) (euros 50000000) (euros 60000000) false = euros 7500000 := by decide

/-- Purchase of an entity for its losses. -/
structure Takeover where
  /-- The majority was bought after the period of the loss. -/
  majorityBoughtLater : Bool
  /-- Share of the buyers at the end of that period, in basis points. -/
  buyersShareThen : BasisPoints
  idleThreeMonthsBefore : Bool
  /-- Within two years a different or added business, of another group of the classification, brought more than half of the average turnover of the two years before. -/
  newBusinessTookOver : Bool
  assetHolding : Bool
  struckOffTaxIndex : Bool
  deriving DecidableEq, Repr

/-- Whether the losses are gone.
    [L:2014:27 art. 26] «No podrán ser objeto de compensación las bases imponibles negativas cuando concurran las siguientes circunstancias» «hubieran tenido una participación inferior al 25 por ciento en el momento de la conclusión del período impositivo al que
    corresponde la base imponible negativa» «No viniera realizando actividad económica alguna dentro de los 3 meses anteriores a la adquisición» «superior al 50 por ciento del importe medio de la cifra de negocios de la entidad correspondiente a los 2 años
    anteriores» -/
def Takeover.lossesGone (t : Takeover) : Bool :=
  t.majorityBoughtLater && decide (t.buyersShareThen < 2500) && (t.idleThreeMonthsBefore || t.newBusinessTookOver || t.assetHolding || t.struckOffTaxIndex)

theorem quarter_holder_keeps_losses (t : Takeover) (h : 2500 ≤ t.buyersShareThen) : t.lossesGone = false := by
  have : ¬ t.buyersShareThen < 2500 := Nat.not_lt.mpr h
  simp [Takeover.lossesGone, this]

/-! ## Capitalisation reserve -/

/-- Reduction for profits kept in the entity. What the limit leaves unused may be taken in the periods that end in the next two years. `increase` is the growth of the own funds that counts, to be kept for three years with a reserve; `staffGrowth` in basis points.
    [L:2014:27 art. 25] «una reducción en la base imponible del 20 por ciento del importe del incremento de sus fondos propios» «en un mínimo de un 2 por ciento sin superar un 5 por ciento» «se encuentre entre un 5 y un 10 por ciento, el contribuyente tendrá derecho
    a una reducción en la base imponible del 26,5 por ciento» «Cuando el referido incremento resulte superior a un 10 por ciento, la reducción a la que tendrá derecho el contribuyente será del 30 por ciento.» «El 20 por ciento de la base imponible positiva del
    período impositivo previa a esta reducción» «El 25 por ciento de la base imponible positiva» «cuyo importe neto de la cifra de negocios sea inferior a 1 millón de euros» -/
def capitalisation (increase base turnover : NatCents) (staffGrowth : BasisPoints) : NatCents :=
  let share := if 1000 < staffGrowth then 3000 else if 500 ≤ staffGrowth then 2650 else if 200 ≤ staffGrowth then 2300 else 2000
  min (applyBpsFloor increase share) (applyBpsFloor base (if turnover < euros 1000000 then 2500 else 2000))

/-- FINDING: a growth of the staff of exactly 5 per cent is in two brackets at once, 23 per cent (up to 5) and 26.5 (from 5 to 10). The definition takes the higher one, as the later and more favourable words. -/
theorem five_per_cent_twice : capitalisation (euros 1000000) (euros 9000000) (euros 5000000) 500 = euros 265000 ∧ capitalisation (euros 1000000) (euros 9000000) (euros 5000000) 499 = euros 230000 := by decide

/-! ## Related parties -/

/-- How two parties are tied. -/
inductive Tie where
  /-- Partner with a share, in basis points. -/
  | partner (share : BasisPoints)
  /-- Director, in law or in fact, for something other than the pay for the office. -/
  | director
  /-- Pay of the director for the office. -/
  | directorsPay
  /-- Spouse or relative up to the third degree, by blood or marriage, of a director, or of a partner with the share given. -/
  | relativeOfDirector | relativeOfPartner (share : BasisPoints)
  | sameGroup
  /-- Indirect holding of one entity in the other. -/
  | indirectHolding (share : BasisPoints)
  /-- The same partners or their relatives up to the third degree hold this share of both. -/
  | commonPartners (share : BasisPoints)
  | none
  deriving DecidableEq, Repr

/-- [L:2014:27 art. 18] «Una entidad y sus consejeros o administradores, salvo en lo correspondiente a la retribución por el ejercicio de sus funciones.» «por consanguinidad o afinidad hasta el tercer grado de los socios o partícipes, consejeros o administradores»
    «En los supuestos en los que la vinculación se defina en función de la relación de los socios o partícipes con la entidad, la participación deberá ser igual o superior al 25 por ciento. La mención a los administradores incluirá a los de derecho y a los de
    hecho.» -/
def Tie.related : Tie → Bool
  | .partner s | .relativeOfPartner s | .indirectHolding s | .commonPartners s => decide (2500 ≤ s)
  | .director | .relativeOfDirector | .sameGroup => true
  | .directorsPay | .none => false

/-- Value for tax of an operation. [L:2014:27 art. 18] «Las operaciones efectuadas entre personas o entidades vinculadas se valorarán por su valor de mercado.» -/
def taxValue (t : Tie) (agreed market : NatCents) : NatCents := if t.related then market else agreed

/-- What becomes of a difference between the agreed price and the market value with a partner, if it is not paid back. First the part that follows his share, then the rest. -/
inductive Character where
  /-- Not deductible for the company; for the partner a share in profits, and for the rest a benefit he has as a partner. -/
  | dividend | otherBenefitOfPartner
  /-- Contribution to the own funds; raises the cost of his share. -/
  | contribution
  /-- Income of the company, bounty of the partner. -/
  | incomeOfCompany
  deriving DecidableEq, Repr

/-- [L:2014:27 art. 18] «se considerará como retribución de fondos propios para la entidad y como participación en beneficios para el socio» «de utilidad percibida de una entidad por la condición de socio, accionista, asociado o partícipe»
    «tendrá la consideración de aportación del socio o partícipe a los fondos propios de la entidad» «tendrá la consideración de renta para la entidad, y de liberalidad para el socio o partícipe»
    «No se aplicará lo dispuesto en este apartado cuando se proceda a la restitución patrimonial entre las personas o entidades vinculadas» -/
def secondaryAdjustment (difference : NatCents) (inFavourOfPartner : Bool) (share : BasisPoints) : (NatCents × Character) × (NatCents × Character) :=
  let part := applyBpsFloor difference share
  if inFavourOfPartner then ((part, .dividend), (difference - part, .otherBenefitOfPartner)) else ((part, .contribution), (difference - part, .incomeOfCompany))

/-- A partner with 60 per cent who sells his company a flat 100,000 euro under value: 60,000 are a contribution, 40,000 are income of the company. A sole partner makes only a contribution. -/
theorem cheap_sale_to_own_company :
    secondaryAdjustment (euros 100000) false 6000 = ((euros 60000, .contribution), (euros 40000, .incomeOfCompany)) ∧
    secondaryAdjustment (euros 100000) false 10000 = ((euros 100000, .contribution), (0, .incomeOfCompany)) := by decide

/-- Whether the specific documents can be asked for operations with one related party. [L:2014:27 art. 18] «siempre que el importe de la contraprestación del conjunto de operaciones no supere los 250.000 euros, de acuerdo con el valor de mercado» -/
def documentsNeeded (yearlyMarketValue : NatCents) (sameTaxGroup : Bool) : Bool := decide (euros 250000 < yearlyMarketValue) && !sameTaxGroup

/-! ## Dividends and gains from subsidiaries -/

/-- A holding in another entity. -/
structure Holding where
  share : BasisPoints
  heldFrom : Date
  /-- Kept, or to be kept, without interruption up to this day at least. -/
  heldUntil : Date
  /-- `none`: resident in Spain. -/
  foreign : Option (Bool × Bool)
  deriving DecidableEq, Repr

/-- For a foreign subsidiary the pair says: nominal foreign tax of at least 10 per cent or a treaty with exchange of information; resident in a tax haven (one in the Union with sound economic reasons is no haven here).
    [L:2014:27 art. 21] «a un tipo nominal de, al menos, el 10 por ciento» «Se considerará cumplido este requisito, cuando la entidad participada sea residente en un país con el que España tenga suscrito un convenio para evitar la doble imposición internacional, que le
    sea de aplicación y que contenga cláusula de intercambio de información.» «En ningún caso se entenderá cumplido este requisito cuando la entidad participada sea residente en un país o territorio calificado como paraíso fiscal, excepto que resida en un Estado
    miembro de la Unión Europea» -/
def Holding.foreignOk (h : Holding) : Bool := match h.foreign with
  | none => true
  | some (taxed, haven) => taxed && !haven

/-- Exemption of a dividend due on `day`: the year of holding may be completed later.
    [L:2014:27 art. 21] «Que el porcentaje de participación, directa o indirecta, en el capital o en los fondos propios de la entidad sea, al menos, del 5 por ciento.» «se deberá poseer de manera ininterrumpida durante el año anterior al día en que sea exigible el beneficio
    que se distribuya o, en su defecto, se deberá mantener posteriormente durante el tiempo necesario para completar dicho plazo» -/
def Holding.dividendExempt (h : Holding) (day : Date) : Bool :=
  decide (500 ≤ h.share) && h.foreignOk && decide (h.heldFrom ≤ day) && decide (day ≤ h.heldUntil) && decide (h.heldFrom.addYears 1 ≤ h.heldUntil)

/-- Exemption of a gain on the sale on `day`: the year must be complete by then. For the shares of an asset holding it goes no further than `exemptGainOnAssetHolding`.
    [L:2014:27 art. 21] «El requisito previsto en la letra a) del apartado 1 de este artículo deberá cumplirse el día en que se produzca la transmisión.» «El requisito previsto en la letra b) del apartado 1 deberá ser cumplido en todos y cada uno de los ejercicios de tenencia
    de la participación.» -/
def Holding.gainExempt (h : Holding) (day : Date) : Bool := decide (500 ≤ h.share) && h.foreignOk && decide (h.heldFrom.addYears 1 ≤ day)

/-- Exempt part of a gain on shares of an asset holding, when `Holding.gainExempt` holds: only what matches the profits that it made and kept while the shares were held. If it was one in some periods only, this limit is for the part of those periods.
    [L:2014:27 art. 21] «en una entidad que tenga la consideración de entidad patrimonial, en los términos establecidos en el apartado 2 del artículo 5 de esta Ley, que no se corresponda con un incremento de beneficios no distribuidos generados por la entidad participada durante el tiempo de tenencia de la participación» -/
def exemptGainOnAssetHolding (gain undistributedProfitsSinceHeld : NatCents) : NatCents := min gain undistributedProfitsSinceHeld

/-- Shares of a company that only owns a flat which rose by 300,000 euro: without profits kept in it the whole gain is taxed. -/
theorem flat_in_a_company (g : NatCents) : exemptGainOnAssetHolding g 0 = 0 := Nat.min_zero g

/-- Part that is taxed. `youngWhollyOwned`: a dividend to an entity with a turnover under 40 million euro, no asset holding, without group or other holdings of 5 per cent before, from an entity founded after 1 January 2021 and wholly owned since, in the first three years.
    [L:2014:27 art. 21] «se reducirá, a efectos de la aplicación de dicha exención, en un 5 por ciento en concepto de gastos de gestión referidos a dichas participaciones» «inferior a 40 millones de euros»
    «constituida con posterioridad al 1 de enero de 2021» «en los 3 años inmediatos y sucesivos al año de constitución de la entidad que los distribuya» -/
def taxedPart (income : NatCents) (exempt youngWhollyOwned : Bool) : NatCents := if exempt then (if youngWhollyOwned then 0 else applyBpsFloor income 500) else income

/-- A dividend is exempt from the first day if the shares are kept for a year; a gain is not. -/
theorem dividend_before_the_year :
    (⟨1000, ⟨2026, 5, 1⟩, ⟨2027, 5, 1⟩, none⟩ : Holding).dividendExempt ⟨2026, 6, 1⟩ = true ∧
    (⟨1000, ⟨2026, 5, 1⟩, ⟨2027, 5, 1⟩, none⟩ : Holding).gainExempt ⟨2027, 4, 30⟩ = false ∧
    (⟨1000, ⟨2026, 5, 1⟩, ⟨2027, 5, 1⟩, none⟩ : Holding).gainExempt ⟨2027, 5, 1⟩ = true := by decide

/-- A chain of companies is taxed at each step. A dividend of a million euro that goes up through three parents at 25 per cent costs 1.25 per cent each time. -/
theorem chain_of_parents : let net (d : NatCents) := d - applyBpsFloor (taxedPart d true false) 2500
    net (euros 1000000) = euros 987500 ∧ net (net (net (euros 1000000))) = 96296680 := by decide

/-! ## Minimum tax -/

/-- Share of the base that the net tax may not fall under. It binds entities with a turnover of 20 million euro or more in the twelve months before, and tax groups of any size.
    [L:2014:27 art. 30-bis] «cuyo importe neto de la cifra de negocios sea al menos de 20 millones de euros durante los 12 meses anteriores a la fecha en que se inicie el período impositivo o que tributen en el régimen de consolidación fiscal» «la cuota líquida no podrá ser
    inferior al resultado de aplicar el 15 por ciento a la base imponible» «el porcentaje señalado en el mismo será el 10 por ciento en las entidades de nueva creación que tributen al tipo del 15 por ciento»
    «será el resultado de multiplicar el tipo de gravamen previsto en el apartado 1 del artículo 29 de esta ley por quince veinticincoavos, redondeado por exceso»
    «no será de aplicación a los contribuyentes que tributen a los tipos de gravamen previstos en los apartados 3, 4 y 5 del artículo 29 de esta ley»
    Reading adopted: rounded up to whole points, and with the rate of the year. -/
def minimumShare (rate : BasisPoints) : BasisPoints := if rate = 1500 then 1000 else (rate * 15 + 2499) / 2500 * 100

/-- Net tax once deductions are cut at the minimum. Bonuses and relief for foreign tax come first and may go below it; then that lower sum is the minimum.
    [L:2014:27 art. 30-bis] «resulte una cuantía inferior a la cuota líquida mínima calculada según lo regulado en el apartado 1 de este artículo, esa cuantía tendrá, como excepción a lo dispuesto en ese apartado, la consideración de cuota líquida mínima»
    «hasta el importe de dicha cuota líquida mínima» «Las cantidades no deducidas por aplicación de lo dispuesto en el apartado anterior podrán deducirse en los períodos impositivos siguientes» -/
def netTax (gross base bonusesAndForeignTax otherDeductions : NatCents) (bound : Bool) (rate : BasisPoints) : NatCents :=
  let after := gross - bonusesAndForeignTax
  if bound then max (after - otherDeductions) (min after (applyBpsFloor base (minimumShare rate))) else after - otherDeductions

theorem minimum_shares : [2500, 2300, 2100, 1900, 1500].map minimumShare = [1500, 1400, 1300, 1200, 1000] := by decide

/-- A large company with a base of 10 million euro and 2 million of research credits pays 1.5 million; without the rule it would pay half a million. -/
theorem credits_cut : netTax (euros 2500000) (euros 10000000) 0 (euros 2000000) true 2500 = euros 1500000 ∧ netTax (euros 2500000) (euros 10000000) 0 (euros 2000000) false 2500 = euros 500000 := by decide

/-! ## Return and payments on account -/

/-- First and last day of the return, before a holiday moves the last: for the calendar year from 1 to 25 July.
    [L:2014:27 art. 124] «en el plazo de los 25 días naturales siguientes a los 6 meses posteriores a la conclusión del período impositivo» -/
def returnWindow (endOfPeriod : Date) : Date × Date :=
  let nextDay := endOfPeriod.addDays 1
  (nextDay.addMonths 6, (nextDay.addMonths 6).addDays 24)

theorem calendar_year : returnWindow ⟨2025, 12, 31⟩ = (⟨2026, 7, 1⟩, ⟨2026, 7, 25⟩) := by decide

/-- Payments on account in the first twenty days of April, October and December. By the last tax, or by the base of the months gone, which is compulsory above a turnover of 6 million euro. Large companies have a further minimum in the additional provision 14.
    [L:2014:27 art. 40] «En los primeros 20 días naturales de los meses de abril, octubre y diciembre» «el porcentaje del 18 por ciento» «haya superado la cantidad de 6 millones de euros durante los 12 meses anteriores a la fecha en que se inicie el período impositivo»
    «el porcentaje que resulte de multiplicar por cinco séptimos el tipo de gravamen redondeado por defecto» -/
def onAccount (byBase : Bool) (lastNetTax baseSoFar paidAndWithheld : NatCents) (rate : BasisPoints) : NatCents :=
  if byBase then applyBpsFloor baseSoFar (rate * 5 / 700 * 100) - paidAndWithheld else applyBpsFloor lastNetTax 1800

/-- At 25 per cent the second method takes 17 per cent of the base. -/
theorem five_sevenths : onAccount true 0 (euros 100000) 0 2500 = euros 17000 := by decide

/-! ## Withholding on what is paid to a company -/

/-- Income paid to an entity that this law makes subject to withholding. -/
inductive PaidToCompany where
  | dividend (payeeExemptUnderArticle21 : Bool)
  | imageRights
  /-- Lottery prize, the part that is subject and not exempt. -/
  | prize
  /-- Interest, rent of urban immovables and the like. -/
  | other
  deriving DecidableEq, Repr

/-- Duty of the payer: entities, communities of owners among them, and natural persons for what they pay in their business. A private tenant or client withholds nothing.
    [L:2014:27 art. 128] «Las entidades, incluidas las comunidades de bienes y las de propietarios, que satisfagan o abonen rentas sujetas a este Impuesto, estarán obligadas a retener» «las personas físicas respecto de las rentas que satisfagan o abonen en el ejercicio de sus actividades económicas» -/
def payerMustWithhold (payerIsEntity paysInOwnBusiness : Bool) : Bool := payerIsEntity || paysInOwnBusiness

/-- Rate withheld by such a payer.
    [L:2014:27 art. 128] «Con carácter general, el 19 por ciento.» «cesión del derecho a la explotación de la imagen o del consentimiento o autorización para su utilización, el 24 por ciento» «el 20 por ciento»
    «Los dividendos o participaciones en beneficios a que se refiere el apartado 1 del artículo 21 de esta Ley.» «satisfechas entre sociedades que formen parte de un grupo que tribute en el régimen de consolidación fiscal» -/
def withholdingRate (p : PaidToCompany) (sameTaxGroup : Bool) : BasisPoints :=
  if sameTaxGroup then 0 else match p with
  | .dividend exempt => if exempt then 0 else 1900
  | .imageRights => 2400
  | .prize => 2000
  | .other => 1900

/-- What the creditor gets in cash of a sum that a judgment orders to pay: the debtor withholds on the whole of it.
    [L:2014:27 art. 128] «Cuando en virtud de resolución judicial o administrativa se deba satisfacer una renta sujeta a retención o ingreso a cuenta de este Impuesto, el pagador deberá practicarla sobre la cantidad íntegra que venga obligado a satisfacer» -/
def cashFromJudgment (ordered : NatCents) (p : PaidToCompany) (sameTaxGroup : Bool) : NatCents := ordered - applyBpsHalfUp ordered (withholdingRate p sameTaxGroup)

/-- A judgment for 10,000 euro of rent owed to a company is met by 8,100 in cash and 1,900 to the treasury. -/
theorem rent_by_judgment : cashFromJudgment (euros 10000) .other false = euros 8100 := by decide

end SpanishLaw.Tax.CorporateTax
