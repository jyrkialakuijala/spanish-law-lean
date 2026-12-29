import SpanishLaw.Civil.DwellingLeases

/-!
# Leases of dwellings: rent, expenses, repairs, pre-emption, deposit, fines on platforms

What rent may be asked and how it may rise, what else may be charged to the tenant, who repairs, the tenant's right to buy first, the
deposit and other guarantees, and the fines on short-term letting platforms. The text is that of 8 October 2026 (Real Decreto-ley 29/2026);
`textGoverns` says for which contracts, and `wordingOn` in `Civil/DwellingLeases.lean` which wording the others are under.
Not modelled: the limit on updates between 22 March and 29 April 2026 (Real Decreto-ley 8/2026, repealed).

COVERS L:1994:29 17-26
COVERS L:1994:29 36-49
COVERS L:1994:29 51, da-3
COVERS L:1994:29 dt-2
LEFT OUT L:1994:29 dt-2: only the update of the rent is here; how the rent was brought up to date in the ten years from 1995, taxes and repairs
LEFT OUT L:1994:29 17: renovation by the tenant in place of rent (paragraph 5), and how the grounds for ten per cent more are proved
LEFT OUT L:1994:29 25: rights of the housing authority in the sale of a whole building, which regional laws may create
LEFT OUT L:1994:29 37: contents of the written contract
LEFT OUT L:1994:29 39: only announces the next articles
LEFT OUT L:1994:29 44: interruption and suspension of the limitation periods and of the procedure; shareholders of dissolved companies
LEFT OUT L:1994:29 45, 46, 47: authority and opening of the procedure
LEFT OUT L:2023:12 dt-4: measures of 2022 that ran beside the law
-/

namespace SpanishLaw.Civil.DwellingRent

open SpanishLaw.Core
open SpanishLaw.Civil.DwellingLeases (Landlord reform2026 Wording wordingOn)

/-! ## Which text governs a contract -/

inductive Matter where
  /-- Extension (art. 10) and yearly update of the rent (art. 18.1). -/
  | extensionOrUpdate
  /-- All the rest of the law. -/
  | theRest
  deriving DecidableEq, Repr

/-- Whether today's text governs a contract signed on this day. `none`: no provision says so, and the general rule must answer. On 1 October 2026 the
    same text was in force by another decree-law. For leases of before 1995 see `oldRentRise`: their update has rules of its own.
    [L:2023:12 art. dt-4] «celebrados con anterioridad a la entrada en vigor de esta ley, serán susceptibles de prórroga de conformidad con lo
    dispuesto en el artículo 10 de dicha ley, en la redacción introducida por la presente ley, y se actualizarán con el límite máximo aplicable de
    acuerdo con la disposición adicional undécima introducida por esta ley, y la redacción dada al artículo 18.1 de la Ley 29/1994, de 24 de
    noviembre, en la redacción dada por el Real Decreto-ley 29/2026» «En todo lo demás, el régimen jurídico de estos contratos será el que estuviese
    vigente en el momento de su celebración.» «Sin perjuicio de lo dispuesto en el apartado anterior, cuando las partes lo acuerden y no resulte
    contrario a las previsiones legales, los contratos preexistentes podrán adaptarse al régimen jurídico establecido en esta ley.»
    [CC art. 2] «Las leyes no tendrán efecto retroactivo, si no dispusieren lo contrario.» -/
def textGoverns (m : Matter) (signed : Date) : Option Bool :=
  match wordingOn signed with
  | .of2026 => some true
  | .of2023 => none
  | .before1985 | .of1985 => some false
  | _ => some (m == .extensionOrUpdate)

/-- FINDING (it rests on taking the silence of the decree-law for silence): the new rule on the yearly update reaches contracts of today and contracts
    of before 26 May 2023, but nothing is said of those signed in between. Real Decreto-ley 29/2026 changed only the transitional rule for the oldest
    ones. -/
theorem contracts_in_between_forgotten :
    textGoverns .extensionOrUpdate ⟨2022, 6, 1⟩ = some true ∧ textGoverns .extensionOrUpdate ⟨2026, 11, 1⟩ = some true ∧
    textGoverns .extensionOrUpdate ⟨2024, 6, 1⟩ = none ∧ textGoverns .theRest ⟨2026, 10, 1⟩ = some true ∧ textGoverns .theRest ⟨2022, 6, 1⟩ = some false := by
  decide

/-! ## Rent at the start -/

/-- A new lease of a dwelling, as far as the maximum rent depends on it. All rents are of one month. -/
structure NewLease where
  /-- In a declared stressed area while the declaration is in force (`Civil/Housing.lean`). -/
  stressedArea : Bool
  largeHolder : Bool
  /-- Last rent of a dwelling lease in force in the last five years, after its yearly update. -/
  lastRent : Option NatCents
  /-- One of the four grounds for ten per cent more: renovation, energy saved, accessibility (all ended in the last two years), or a lease the tenant
      can make last ten years. -/
  groundForMore : Bool
  /-- Maximum of the reference index for this home, once the system of indices is approved. -/
  indexMaximum : Option NatCents
  /-- The ministry's resolution extends the index to homes not let for five years. -/
  indexForUnlet : Bool
  deriving DecidableEq, Repr

/-- The cap by the former rent.
    [L:1994:29 art. 17] «la renta pactada al inicio del nuevo contrato no podrá exceder de la última renta de contrato de arrendamiento de vivienda
    que hubiese estado vigente en los últimos cinco años en la misma vivienda, una vez aplicada la cláusula de actualización anual de la renta del
    contrato anterior» «Únicamente podrá incrementarse, más allá de lo que proceda de la aplicación de la cláusula de actualización anual de la renta
    del contrato anterior, en un máximo del 10 por ciento sobre la última renta de contrato de arrendamiento de vivienda habitual que hubiese estado
    vigente en los últimos cinco años en la misma vivienda, cuando se acredite alguno de los siguientes supuestos» «Cuando el contrato de arrendamiento
    se firme por un periodo de diez o más años»
    Not modelled: the ten per cent are counted on the last rent of a habitual dwelling, the cap itself on that of any dwelling lease. -/
def NewLease.capByFormerRent (n : NewLease) : Option NatCents :=
  if n.stressedArea then n.lastRent.map fun r => if n.groundForMore then r + r * 10 / 100 else r else none

/-- The cap by the index.
    [L:1994:29 art. 17] «Sin perjuicio de lo dispuesto en el apartado anterior, en los contratos de arrendamiento de vivienda sujetos a la presente
    ley en los que el arrendador sea un gran tenedor de vivienda» «la renta pactada al inicio del nuevo contrato no podrá exceder del límite máximo del
    precio aplicable conforme al sistema de índices de precios de referencia» «Esta misma limitación se aplicará a los contratos de arrendamiento de
    vivienda en los que el inmueble se ubique en una zona de mercado residencial tensionado […] y sobre el que no hubiese estado vigente ningún
    contrato de arrendamiento de vivienda en los últimos cinco años, siempre que así se recoja en la resolución del Ministerio»
    [L:1994:29 art. dt-7] «se aplicará a los contratos que se formalicen desde la entrada en vigor de la Ley 12/2023 […] y una vez se encuentre
    aprobado el referido sistema de índices de precios de referencia» -/
def NewLease.capByIndex (n : NewLease) : Option NatCents :=
  if n.stressedArea && (n.largeHolder || (n.lastRent.isNone && n.indexForUnlet)) then n.indexMaximum else none

/-- Whether the rent may be agreed. Both caps hold side by side. [L:1994:29 art. 17] «La renta será la que libremente estipulen las partes.» -/
def NewLease.rentAllowed (n : NewLease) (rent : NatCents) : Prop :=
  (∀ c ∈ n.capByFormerRent, rent ≤ c) ∧ (∀ c ∈ n.capByIndex, rent ≤ c)

instance (n : NewLease) (r : NatCents) : Decidable (n.rentAllowed r) := inferInstanceAs (Decidable (_ ∧ _))

/-- Outside a stressed area any rent may be agreed. -/
theorem free_rent_outside (n : NewLease) (h : n.stressedArea = false) (r : NatCents) : n.rentAllowed r := by
  simp [NewLease.rentAllowed, NewLease.capByFormerRent, NewLease.capByIndex, h]

/-- What a large holder may ask, a small one may ask too. -/
theorem large_holder_is_bound_more (n : NewLease) (r : NatCents) (h : ({ n with largeHolder := true } : NewLease).rentAllowed r) :
    ({ n with largeHolder := false } : NewLease).rentAllowed r := by
  refine ⟨h.1, fun c hc => h.2 c ?_⟩
  simp only [NewLease.capByIndex] at hc ⊢
  cases hs : n.stressedArea <;> cases ha : n.lastRent <;> cases hb : n.indexForUnlet <;> simp_all

/-- A lease in a stressed area by a small landlord, former rent 900 euros. -/
def exampleLease : NewLease := ⟨true, false, some (euros 900), false, some (euros 800), false⟩

/-- FINDING: a small landlord who keeps the home off the market for five years, or never let it before, is free of any cap in a stressed area,
    unless the ministry's resolution says otherwise. With a lease of the last five years the rent stays at 900 euros, without one 3000 are
    allowed. -/
theorem vacancy_frees_the_rent :
    ¬ exampleLease.rentAllowed (euros 901) ∧ { exampleLease with lastRent := none }.rentAllowed (euros 3000) ∧
    ¬ { exampleLease with lastRent := none, indexForUnlet := true }.rentAllowed (euros 3000) := by decide

theorem rent_examples :
    exampleLease.rentAllowed (euros 900) ∧ { exampleLease with groundForMore := true }.rentAllowed (euros 990) ∧
    ¬ { exampleLease with groundForMore := true, largeHolder := true }.rentAllowed (euros 801) := by decide

/-- New charges in a stressed area: only those that stood already in the former contract. `inFormerContract`: `none` if no contract of the last five years
    existed; then there is nothing with which to compare, and the sentence, which speaks of the former contract, forbids nothing (reading adopted).
    [L:1994:29 art. 17] «En ningún caso podrán fijarse nuevas condiciones contractuales que supongan la repercusión al arrendatario de cuotas, gastos
    generales, servicios, impuestos, tasas, cánones, contribuciones especiales u otros conceptos análogos que no estuviesen recogidas en el contrato
    anterior.» -/
def newChargeAllowed (stressedArea : Bool) (inFormerContract : Option Bool) : Bool := !stressedArea || inFormerContract.getD true

/-- Highest rent of the next of several temporary leases of the same home, whoever the tenant is; `irav`: the index in force, for a year.
    [L:1994:29 art. 17] «Cuando en una misma vivienda se celebren de forma sucesiva varios contratos de arrendamiento de vivienda temporal, la renta
    correspondiente a los posteriores no podrá suponer un incremento porcentual anual superior al valor correspondiente al Índice de Referencia para
    la Actualización Anual de los Contratos de Arrendamiento de Vivienda (IRAV) vigente.» -/
def nextTemporaryRentMaximum (former : NatCents) (irav : BasisPoints) : NatCents := former + applyBpsFloor former irav

/-- Whether the rents of rooms let at the same time are allowed. `wholeRent`: rent of the lease of the whole home, if there is one in
    force; for a lease of the whole home that has ended see `roomRentsAllowedAfter`.
    [L:1994:29 art. 17] «la suma de las rentas pactadas en los contratos parciales que se encuentren vigentes de forma simultánea sobre la misma
    vivienda no podrá exceder el importe de la renta del contrato de arrendamiento unitario de la vivienda completa» «la renta del contrato unitario de
    la vivienda completa o, en defecto de este, la suma de las rentas de los contratos parciales vigentes de manera simultánea sobre la misma vivienda
    deberá respetar, en todo caso, las limitaciones previstas en los apartados 6, 7 y 8»
    `none`: there is nothing to compare with. -/
def roomRentsAllowed (n : NewLease) (rooms : List NatCents) (wholeRent : Option NatCents) : Option Bool :=
  match wholeRent with
  | some w => some (decide (rooms.sum ≤ w) && decide (n.rentAllowed w))
  | none => if n.stressedArea then some (decide (n.rentAllowed rooms.sum)) else none

/-- FINDING: the cap on rooms compares with the lease of the whole home. If the home was never let as a whole and lies outside a stressed area,
    there is no such rent, and the paragraph gives no other measure. -/
theorem rooms_without_a_measure (n : NewLease) (h : n.stressedArea = false) (rooms : List NatCents) :
    roomRentsAllowed n rooms none = none := by simp [roomRentsAllowed, h]

/-- What is known of a lease of the whole home. -/
inductive WholeLease where
  /-- In force together with the leases of rooms, as when the tenant of the whole lets rooms on. -/
  | inForce (rent : NatCents)
  /-- It has ended; its last rent. For the caps of a stressed area `NewLease.lastRent` must hold it too if it was in force in the last five years. -/
  | ended (rent : NatCents)
  | never
  deriving DecidableEq, Repr

/-- The rents of rooms against a lease of the whole home that is in force, has ended or never was.
    [L:1994:29 art. 17] «no podrá exceder el importe de la renta del contrato de arrendamiento unitario de la vivienda completa» Only of the leases of rooms the paragraph says that they are «vigentes de forma simultánea»; of the
    lease of the whole home it does not say whether one that has ended still gives the measure. In a stressed area it has a rule «en defecto de este»: the sum of the rooms must itself keep the caps.
    So with a lease that has ended the answer is given only where both readings agree: a sum over the caps is forbidden, one within the caps and not above the former rent is allowed, and the rest is `none`. -/
def roomRentsAllowedAfter (n : NewLease) (rooms : List NatCents) (whole : WholeLease) : Option Bool :=
  match whole with
  | .inForce r => roomRentsAllowed n rooms (some r)
  | .never => roomRentsAllowed n rooms none
  | .ended r => if ¬ n.rentAllowed rooms.sum then some false else if rooms.sum ≤ r then some true else none

/-- Whole home let until last year for 900 euros, now three rooms of 350. In a stressed area: forbidden by the cap of the former rent. Elsewhere: open; three of 300 are allowed in any reading. -/
theorem rooms_after_a_lease_of_the_whole :
    roomRentsAllowedAfter exampleLease [euros 350, euros 350, euros 350] (.ended (euros 900)) = some false ∧
    roomRentsAllowedAfter { exampleLease with stressedArea := false } [euros 350, euros 350, euros 350] (.ended (euros 900)) = none ∧
    roomRentsAllowedAfter { exampleLease with stressedArea := false } [euros 300, euros 300, euros 300] (.ended (euros 900)) = some true ∧
    roomRentsAllowedAfter { exampleLease with stressedArea := false } [euros 350, euros 350, euros 350] (.inForce (euros 900)) = some false := by decide

/-! ## Payment -/

/-- Most that the landlord may ask in advance. [L:1994:29 art. 17] «En ningún caso podrá el arrendador exigir el pago anticipado de más de una
    mensualidad de renta.» -/
def advanceAllowed (monthsAsked : Nat) : Bool := decide (monthsAsked ≤ 1)

/-- Last day for the rent of a month if nothing else was agreed.
    [L:1994:29 art. 17] «Salvo pacto en contrario, el pago de la renta será mensual y habrá de efectuarse en los siete primeros días del mes.» -/
def rentDueDay (agreed : Option Nat) : Nat := agreed.getD 7

/-- Whether cash is allowed.
    [L:1994:29 art. 17] «El pago se efectuará a través de medios electrónicos. Excepcionalmente, cuando alguna de las partes carezca de cuenta bancaria
    o acceso a medios electrónicos de pago y a solicitud de esta, se podrá efectuar en metálico y en la vivienda arrendada.» -/
def cashAllowed (onePartyWithoutAccount thatPartyAsks : Bool) : Bool := onePartyWithoutAccount && thatPartyAsks

/-- Whether the landlord owes a receipt. [L:1994:29 art. 17] «El arrendador queda obligado a entregar al arrendatario recibo del pago, salvo que se
    hubiera pactado que éste se realice mediante procedimientos que acrediten el efectivo cumplimiento de la obligación de pago por el
    arrendatario.» -/
def receiptOwed (agreedProvingPayment : Bool) : Bool := !agreedProvingPayment

/-! ## Yearly update -/

/-- What the contract says on updating the rent. -/
inductive UpdateClause where
  | silent
  /-- An update was agreed, but no index or method. -/
  | unspecified
  /-- By the agreed index or method the rent rises by this much. -/
  | byIndex (rise : BasisPoints)
  deriving DecidableEq, Repr

/-- Highest rise that a contract allows by art. 18; `irav`: change of the last published index.
    [L:1994:29 art. 18] «Durante la vigencia del contrato, la renta sólo podrá ser actualizada por el arrendador o el arrendatario en la fecha en que
    se cumpla cada año de vigencia del contrato, en los términos pactados por las partes. En defecto de pacto expreso, no se aplicará actualización de
    rentas a los contratos.» «la renta se actualizará para cada anualidad por referencia a la variación anual del Índice de Referencia para la
    Actualización Anual de los Contratos de Arrendamiento de Vivienda (IRAV)» «En todo caso, el incremento producido como consecuencia de la
    actualización anual de la renta no podrá exceder del resultado de aplicar la variación porcentual experimentada por el Índice de Referencia para la
    Actualización Anual de los Contratos de Arrendamiento de Vivienda (IRAV) a fecha de cada actualización»
    Not modelled: a year in which an index falls. -/
def UpdateClause.rise (c : UpdateClause) (irav : BasisPoints) : BasisPoints :=
  match c with
  | .silent => 0
  | .unspecified => irav
  | .byIndex r => min r irav

/-- The update of one year. -/
structure Update where
  clause : UpdateClause
  irav : BasisPoints
  /-- The day on which the year of the contract is full. -/
  anniversary : Date
  /-- The rent is already above the maximum of the reference index for the home. -/
  aboveIndexMaximum : Bool
  /-- A rise that the parties agree on for this year, after the reform. -/
  newAgreement : Option BasisPoints
  deriving DecidableEq, Repr

/-- The years with the extraordinary limit.
    [RDL:2026:29 art. df-6] «cuya renta deba ser actualizada porque se cumpla la correspondiente anualidad de vigencia dentro del periodo comprendido
    entre la entrada en vigor de este real decreto-ley y el 31 de diciembre de 2027» -/
def Update.limitedYear (u : Update) : Prop := reform2026 ≤ u.anniversary ∧ u.anniversary ≤ ⟨2027, 12, 31⟩

instance (u : Update) : Decidable u.limitedYear := inferInstanceAs (Decidable (_ ∧ _))

/-- Highest lawful rise.
    [RDL:2026:29 art. df-6] «En el caso de que la renta sea superior al límite máximo del precio aplicable conforme al sistema de índices de precios de
    referencia, no procederá la aplicación de incremento alguno de la renta.» «En los demás casos, el incremento de la renta será el que resulte del
    nuevo pacto entre las partes. En ausencia de este nuevo pacto entre las partes, el incremento de la renta a aplicar no podrá ser superior al dos
    por ciento.»
    Reading adopted: a new agreement is still bound by the index of art. 18, which sets its limit for every case; and where the contract
    foresees no update there is nothing to update. -/
def Update.maximumRise (u : Update) : BasisPoints :=
  if u.limitedYear then
    if u.aboveIndexMaximum ∨ u.clause = .silent then 0
    else match u.newAgreement with
      | some a => min a u.irav
      | none => min (u.clause.rise u.irav) 200
  else u.clause.rise u.irav

/-- The rise never exceeds the index, in no year and by no clause. -/
theorem never_above_the_index (u : Update) : u.maximumRise ≤ u.irav := by
  have h : u.clause.rise u.irav ≤ u.irav := by
    cases u.clause
    · exact Nat.zero_le _
    · exact Nat.le_refl _
    · exact Nat.min_le_right _ _
  unfold Update.maximumRise
  split
  · split
    · exact Nat.zero_le _
    · split
      · exact Nat.min_le_right _ _
      · exact Nat.le_trans (Nat.min_le_left _ _) h
  · exact h

/-- A silent contract has no rise at all. -/
theorem no_clause_no_rise (u : Update) (h : u.clause = .silent) : u.maximumRise = 0 := by
  simp [Update.maximumRise, h, UpdateClause.rise]

/-- Rent after the update. -/
def Update.newRent (u : Update) (rent : NatCents) : NatCents := rent + applyBpsFloor rent u.maximumRise

/-- An index of 2.4 % and a clause of 3 %: two per cent on 31 December 2027, 2.4 % a day later. -/
theorem update_examples :
    let u : Update := ⟨.byIndex 300, 240, ⟨2027, 12, 31⟩, false, none⟩
    u.newRent (euros 1000) = euros 1020 ∧ { u with anniversary := ⟨2028, 1, 1⟩ }.newRent (euros 1000) = euros 1024 ∧
    { u with aboveIndexMaximum := true }.newRent (euros 1000) = euros 1000 := by decide

/-- Yearly rise in a dwelling lease signed before 9 May 1985, after the rent was brought up to date, or when the tenant opposed that or earned too little for it.
    [L:1994:29 art. dt-2] «conforme a la variación porcentual experimentada en los doce meses anteriores por el Indice General del Sistema de Indices de
    Precios de Consumo, salvo cuando el contrato contuviera expreso otro sistema de actualización, en cuyo caso será éste de aplicación» «En los supuestos en
    que no proceda la actualización, la renta que viniese abonando el inquilino, incrementada en las cantidades asimiladas a ella, podrá actualizarse
    anualmente a tenor de la variación experimentada por el Indice General de Precios al Consumo» `byContract`: rise by a system named in the contract, which
    counts only after the full update. No word on the index of art. 18. Whether the limits of 2026 reach these leases, which are not under the act of 1994,
    is not said. -/
def oldRentRise (fullyUpdated : Bool) (byContract : Option BasisPoints) (consumerPrices : BasisPoints) : BasisPoints :=
  if fullyUpdated then byContract.getD consumerPrices else consumerPrices

/-- First month for which the new rent is due: the one after the written notice; months counted from January.
    [L:1994:29 art. 18] «La renta actualizada será exigible al arrendatario a partir del mes siguiente a aquel en que la parte interesada lo notifique a
    la otra parte por escrito, expresando el porcentaje de alteración aplicado» «Será válida la notificación efectuada por nota en el recibo de la
    mensualidad del pago precedente.» Nothing is due for earlier months. -/
def updatedFrom (notice : Date) : Date := { (({ notice with day := 1 } : Date).addMonths 1) with day := 1 }

theorem updated_from_example : updatedFrom ⟨2026, 12, 29⟩ = ⟨2027, 1, 1⟩ := by decide

/-- Rise of the yearly rent for improvements by the landlord; amounts for a year, `legalRate` when the works ended.
    [L:1994:29 art. 19] «La realización por el arrendador de obras de mejora, transcurridos cinco años de duración del contrato, o siete años si el
    arrendador fuese persona jurídica, le dará derecho, salvo pacto en contrario, a elevar la renta anual en la cuantía que resulte de aplicar al
    capital invertido en la mejora, el tipo de interés legal del dinero en el momento de la terminación de las obras incrementado en tres puntos, sin
    que pueda exceder el aumento del veinte por ciento de la renta vigente en aquel momento. Para el cálculo del capital invertido, deberán descontarse
    las subvenciones públicas obtenidas para la realización de la obra.»
    By agreement works and a rise are possible at any time: «Sin perjuicio de lo dispuesto en los apartados anteriores y de la indemnización que proceda
    en virtud del artículo 22, en cualquier momento desde el inicio de la vigencia del contrato de arrendamiento y previo acuerdo» -/
def improvementRise (l : Landlord) (monthsElapsed : Nat) (excludedByContract : Bool) (capital subsidies yearlyRent : NatCents)
    (legalRate : BasisPoints) : NatCents :=
  if excludedByContract || decide (monthsElapsed < 12 * l.minimumYears) then 0
  else min (applyBpsFloor (capital - subsidies) (legalRate + 300)) (applyBpsFloor yearlyRent 2000)

theorem improvement_rise_at_most_a_fifth (l : Landlord) (m : Nat) (x : Bool) (c s y : NatCents) (r : BasisPoints) :
    improvementRise l m x c s y r ≤ applyBpsFloor y 2000 := by
  unfold improvementRise; split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-! ## Other charges -/

/-- What the landlord wants to charge besides the rent. -/
inductive Charge where
  /-- General costs of the building in proportion to the share, in a building under the law of condominium. -/
  | communityCosts
  /-- The same in a building that is not. -/
  | communityCostsWithoutCondominium
  /-- A tax on the home; `tenantIsTaxpayer`: the tax law makes the tenant liable. -/
  | tax (tenantIsTaxpayer : Bool)
  /-- Agent, drafting, management, renewal of the contract, under any name. -/
  | agencyOrContract
  /-- A service not essential for the contract; the tenant asked for it in writing, told before that it is optional and what it costs. -/
  | optionalService (askedInWriting informedBefore : Bool)
  /-- Consumption measured by the meter of the home. -/
  | metered
  deriving DecidableEq, Repr

/-- Whether the contract may put the charge on the tenant. `written`: the clause is in writing and gives the yearly amount at the date of the contract.
    [L:1994:29 art. 20] «En ningún caso podrán imponerse los tributos asociados a la vivienda a la parte arrendataria, excepto en los supuestos en los que
    dicha parte tenga la condición de obligado tributario.» «En edificios que no se encuentren en régimen de propiedad horizontal, no se podrán imputar
    los gastos de comunidad a la parte arrendataria. Para su validez, este pacto deberá constar por escrito y determinar el importe anual de dichos
    gastos a la fecha del contrato.» «Los gastos de gestión inmobiliaria y de formalización del contrato no podrán ser repercutidos al arrendatario, ni
    directa ni indirectamente, bajo ningún concepto o denominación.» «Cualquier otro servicio no esencial para la perfección del contrato de
    arrendamiento sólo podrá ser a cargo del arrendatario si este lo ha solicitado de manera expresa por escrito, habiendo sido informado previamente de
    su carácter opcional y de su coste.» «Los gastos por servicios con que cuente la finca arrendada que se individualicen mediante aparatos contadores
    serán en todo caso de cuenta del arrendatario.» -/
def Charge.onTenant (written : Bool) : Charge → Bool
  | .communityCosts => written
  | .communityCostsWithoutCondominium => false
  | .tax liable => liable
  | .agencyOrContract => false
  | .optionalService asked informed => asked && informed
  | .metered => true

/-- Without a written clause that gives the amount, only what the tenant uses, owes as taxpayer or has ordered can be charged. -/
theorem unwritten_community_costs (w : Bool) : Charge.communityCosts.onTenant w = w ∧
    Charge.communityCostsWithoutCondominium.onTenant w = false ∧ Charge.agencyOrContract.onTenant w = false := ⟨rfl, rfl, rfl⟩

/-- Highest yearly rise of the community costs in the first five or seven years, and only by agreement.
    [L:1994:29 art. 20] «con excepción de los tributos señalados en el apartado 1, sólo podrá incrementarse, por acuerdo de las partes, anualmente, y nunca
    en un porcentaje superior al doble de aquel en que pueda incrementarse la renta conforme a lo dispuesto en el artículo 18.1» -/
def communityCostsRise (agreement : Bool) (c : UpdateClause) (irav : BasisPoints) : BasisPoints := if agreement then 2 * c.rise irav else 0

/-- FINDING, on the reading that *pueda incrementarse la renta* means the rise that this contract allows, not the index: where the contract has no update
    clause, the community costs charged to the tenant cannot rise either, even by agreement: twice nothing is
    nothing. The landlord bears the whole rise for five or seven years. -/
theorem no_update_clause_freezes_costs (a : Bool) (irav : BasisPoints) : communityCostsRise a .silent irav = 0 := by
  cases a <;> rfl

/-! ## Repairs and works -/

/-- Why something needs repair. -/
inductive Damage where
  /-- Caused by the tenant or people of the household. -/
  | byTenant
  /-- Small repairs that ordinary use makes necessary. -/
  | ordinaryWear
  | other
  deriving DecidableEq, Repr

/-- Who pays.
    [L:1994:29 art. 21] «El arrendador está obligado a realizar, sin derecho a elevar por ello la renta, todas las reparaciones que sean necesarias para
    conservar la vivienda en las condiciones de habitabilidad para servir al uso convenido, salvo cuando el deterioro de cuya reparación se trate sea
    imputable al arrendatario a tenor de lo dispuesto en los artículos 1.563 y 1.564 del Código Civil.» «Las pequeñas reparaciones que exija el desgaste
    por el uso ordinario de la vivienda serán de cargo del arrendatario.»
    [L:1994:29 art. 21-bis] «Corresponderá, en todo caso, al arrendador la obligación de conservar la vivienda en condiciones de habitabilidad para servir
    al uso convenido, así como las pequeñas reparaciones que exija el desgaste por el uso ordinario de la vivienda.»
    Reading adopted: also in a temporary lease the tenant pays for damage of his own fault; art. 21 bis does not repeat it, the Civil Code says it
    ([CC art. 1563] «El arrendatario es responsable del deterioro o pérdida que tuviere la cosa arrendada, a no ser que pruebe haberse ocasionado sin
    culpa suya.»). -/
def landlordRepairs (temporary : Bool) : Damage → Bool
  | .byTenant => false
  | .ordinaryWear => temporary
  | .other => true

/-- The tenant asked in writing, with a reasonable estimate, for a repair the landlord owes. -/
structure RepairRequest where
  received : Date
  /-- The landlord accepted the estimate, proposed another repair or did it. -/
  answered : Option Date
  refusedWithoutReason : Bool
  documented : Bool
  deriving DecidableEq, Repr

/-- From when the tenant of a habitual dwelling may repair and take the cost off the rent.
    [L:1994:29 art. 21] «El arrendador dispondrá de un plazo de quince días naturales desde la recepción del requerimiento para aceptar el presupuesto,
    proponer una reparación alternativa o ejecutar directamente la reparación. Transcurrido dicho plazo sin respuesta o en caso de negativa
    injustificada, el arrendatario podrá ejecutar las obras necesarias y descontar su importe de las rentas futuras.»
    «Sin perjuicio de lo dispuesto en el apartado 3»: urgent repairs can be done at once after telling the landlord, and their cost claimed. -/
def RepairRequest.mayRepairAndDeduct (r : RepairRequest) (today : Date) : Bool :=
  r.documented && (r.refusedWithoutReason ||
    (!(match r.answered with | some a => decide (a ≤ r.received.addDays 15) | none => false) && decide (r.received.addDays 15 < today)))

theorem repair_example :
    let r : RepairRequest := ⟨⟨2026, 11, 2⟩, none, false, true⟩
    r.mayRepairAndDeduct ⟨2026, 11, 17⟩ = false ∧ r.mayRepairAndDeduct ⟨2026, 11, 18⟩ = true := by decide

/-- Last day for the answer in a temporary lease.
    [L:1994:29 art. 21-bis] «quien vendrá obligado a responder en el plazo máximo de cinco días hábiles, transcurridos los cuales, sin respuesta, se entenderá
    que el arrendatario podrá hacer las reparaciones necesarias» Reading adopted: working days as in administrative procedure; the article does not define
    them. -/
def temporaryAnswerDue (p : Place) (told : Date) : Date := adminDaysExpiry p told 5

/-- Rent lost by the landlord while a necessary repair takes part of the home; `share`: the part lost, in basis points.
    [L:1994:29 art. 21] «Si la obra durase más de veinte días, habrá de disminuirse la renta en proporción a la parte de la vivienda de la que el arrendatario se
    vea privado.» -/
def rentReduction (days : Nat) (rent : NatCents) (share : BasisPoints) : NatCents := if 20 < days then applyBpsFloor rent share else 0

/-- Works of improvement that cannot wait: last day of notice, and what the tenant can do.
    [L:1994:29 art. 22] «deberá notificar por escrito al arrendatario, al menos con tres meses de antelación, su naturaleza, comienzo, duración y coste previsible.
    Durante el plazo de un mes desde dicha notificación, el arrendatario podrá desistir del contrato, salvo que las obras no afecten o afecten de modo
    irrelevante a la vivienda arrendada. El arrendamiento se extinguirá en el plazo de dos meses a contar desde el desistimiento, durante los cuales no podrán
    comenzar las obras.» -/
def worksMayStart (notice : Date) (withdrew : Option Date) : Date :=
  match withdrew with
  | none => notice.addMonths 3
  | some w => Date.max (notice.addMonths 3) (w.addMonths 2)

def mayWithdrawForWorks (relevant : Bool) (notice withdrew : Date) : Prop := relevant = true ∧ withdrew ≤ notice.addMonths 1

/-- The two months after a withdrawal in time never delay the works: they end within the three months of notice. -/
theorem withdrawal_never_delays_works (n w : Date) (hn : Real n) (hw : Real w) (r : Bool) (h : mayWithdrawForWorks r n w) :
    w.addMonths 2 ≤ n.addMonths 3 :=
  Date.le_trans (addMonths_mono_start w _ hw (real_addMonths n hn 1) h.2 2) (addMonths_add_le n hn 1 2)

/-- Works by the tenant. [L:1994:29 art. 23] «El arrendatario no podrá realizar sin el consentimiento del arrendador, expresado por escrito, obras que modifiquen la
    configuración de la vivienda» «En ningún caso el arrendatario podrá realizar obras que provoquen una disminución en la estabilidad o seguridad de la
    vivienda.» «Sin perjuicio de la facultad de resolver el contrato, el arrendador que no haya autorizado la realización de las obras podrá exigir, al
    concluir el contrato, que el arrendatario reponga las cosas al estado anterior o conservar la modificación efectuada, sin que éste pueda reclamar
    indemnización alguna.»
    Works for a person with a disability or over seventy need only a notice. [L:1994:29 art. 24] «El arrendatario, previa notificación escrita al arrendador, podrá
    realizar en el interior de la vivienda aquellas obras o actuaciones necesarias para que pueda ser utilizada de forma adecuada y acorde a la discapacidad o a
    la edad superior a setenta años» «siempre que no afecten a elementos o servicios comunes del edificio ni provoquen una disminución en su estabilidad o
    seguridad» -/
def tenantWorksAllowed (weakensBuilding changesLayout writtenConsent : Bool) (forDisabilityOrOver70 writtenNotice insideOnly : Bool) : Bool :=
  !weakensBuilding && (!changesLayout || writtenConsent || (forDisabilityOrOver70 && writtenNotice && insideOnly))

/-- No consent makes dangerous works lawful. -/
theorem dangerous_works_never (a b c d e : Bool) : tenantWorksAllowed true a b c d e = false := rfl

/-- If the works make the home uninhabitable the tenant chooses; no compensation either way.
    [L:1994:29 art. 26] «tendrá el arrendatario la opción de suspender el contrato o de desistir del mismo, sin indemnización alguna. La suspensión del contrato supondrá,
    hasta la finalización de las obras, la paralización del plazo del contrato y la suspensión de la obligación de pago de la renta.» -/
def rentDuringUninhabitable (suspended : Bool) (rent : NatCents) : NatCents := if suspended then 0 else rent

/-! ## The tenant buys first -/

/-- Last day to buy on the offered terms (*tanteo*).
    [L:1994:29 art. 25] «El arrendatario podrá ejercitar un derecho de tanteo sobre la finca arrendada en un plazo de treinta días naturales, a contar desde el
    siguiente en que se le notifique en forma fehaciente la decisión de vender la finca arrendada, el precio y las demás condiciones esenciales de la
    venta.» -/
def firstRefusalUntil (notified : Date) : Date := civilExpiry notified (.days 30)

/-- Last day on which a sale can rest on this notice. [L:1994:29 art. 25] «Los efectos de la notificación prevenida en el párrafo anterior caducarán a los ciento ochenta
    días naturales siguientes a la misma.» -/
def noticeGoodUntil (notified : Date) : Date := civilExpiry notified (.days 180)

/-- The sale that took place, seen by a tenant who did not buy. -/
structure Sale where
  /-- Notice of the intended sale with price and essential terms, and for a sale together with other property the price of the home and how it was found. -/
  completeNotice : Option Date
  soldOn : Date
  offeredPrice : NatCents
  /-- Real price of the home. -/
  paidPrice : NatCents
  otherTermsLighter : Bool
  /-- Notice by the buyer with a copy of the deed. -/
  buyerNotified : Option Date
  /-- A co-owner bought by a right of redemption, or a seller by a repurchase right registered when the lease was signed. -/
  strongerRight : Bool
  deriving DecidableEq, Repr

/-- Whether the tenant may still step in for the buyer (*retracto*), paying what art. 1518 of the Civil Code says.
    [L:1994:29 art. 25] «cuando no se le hubiese hecho la notificación prevenida o se hubiese omitido en ella cualquiera de los requisitos exigidos» «así como cuando
    resultase inferior el precio efectivo de la compraventa imputable a la vivienda arrendada o menos onerosas sus restantes condiciones esenciales» «El derecho de
    retracto caducará a los treinta días naturales, contados desde el siguiente a la notificación que en forma fehaciente deberá hacer el adquirente al arrendatario»
    «El derecho de tanteo o retracto del arrendatario tendrá preferencia sobre cualquier otro derecho similar, excepto el retracto reconocido al condueño de la
    vivienda o el convencional que figurase inscrito en el Registro de la Propiedad al tiempo de celebrarse el contrato de arrendamiento.»
    Reading adopted: a sale after the hundred and eighty days is one without notice. -/
def Sale.mayRedeem (s : Sale) (today : Date) : Bool :=
  !s.strongerRight &&
    ((match s.completeNotice with | none => true | some n => decide (noticeGoodUntil n < s.soldOn)) ||
      decide (s.paidPrice < s.offeredPrice) || s.otherTermsLighter) &&
    (match s.buyerNotified with | none => true | some n => decide (today ≤ n.addDays 30))

/-- As long as the buyer does not tell the tenant, the right does not lapse. -/
theorem silence_keeps_the_right (s : Sale) (t : Date) (a : s.strongerRight = false) (b : s.completeNotice = none) (c : s.buyerNotified = none) :
    s.mayRedeem t = true := by simp [Sale.mayRedeem, a, b, c]

/-- A sale one euro below the offered price reopens the right; one at the price does not. -/
theorem cheaper_sale_reopens :
    let s : Sale := ⟨some ⟨2026, 11, 2⟩, ⟨2027, 1, 15⟩, euros 200000, euros 199999, false, some ⟨2027, 1, 20⟩, false⟩
    s.mayRedeem ⟨2027, 2, 19⟩ = true ∧ s.mayRedeem ⟨2027, 2, 20⟩ = false ∧
    { s with paidPrice := euros 200000 }.mayRedeem ⟨2027, 2, 1⟩ = false := by decide

/-- Whether a waiver in the contract holds. [L:1994:29 art. 25] «Las partes no podrán pactar la renuncia del arrendatario al derecho de adquisición preferente.»
    Older leases: from 1995 to 5 June 2013 a waiver was valid in contracts agreed for more than five years (`agreedMonths`), from then on in any contract,
    the landlord telling the tenant thirty days before the sale. Those of before 26 May 2023 keep their law (`textGoverns`); of those from then to the
    reform no provision says whether the waiver still holds. Before 1995 the act of 1964 answers. -/
def waiverHolds (signed : Date) (agreedMonths : Nat) : Option Bool :=
  match wordingOn signed with
  | .before1985 | .of1985 | .of2023 => none
  | .of1994 => some (decide (60 < agreedMonths))
  | .of2013 | .of2018 | .of2019 => some true
  | .of2026 => some false

theorem waiver_by_date :
    waiverHolds ⟨2020, 3, 1⟩ 60 = some true ∧ waiverHolds ⟨2010, 3, 1⟩ 60 = some false ∧ waiverHolds ⟨2025, 3, 1⟩ 60 = none ∧
    waiverHolds ⟨2026, 10, 8⟩ 60 = some false := by decide

/-- Whether the right survives if the home is sold together with others. [L:1994:29 art. 25] «Los derechos de tanteo y retracto del arrendatario no decaerán por el
    hecho de que la vivienda arrendada se transmita conjuntamente con otras viviendas, locales, inmuebles o activos, siempre que la vivienda sea jurídicamente
    individualizable.» -/
def survivesPackageSale (separableInLaw : Bool) : Bool := separableInLaw

/-- FINDING: a dead reference. Paragraph 6 keeps home and accessories together in a sale and names the accessories by article 3, which is on leases for other uses.
    They are named in article 2. [L:1994:29 art. 25] «los demás objetos alquilados como accesorios de la vivienda por el mismo arrendador a que se refiere el
    artículo 3» [L:1994:29 art. 2] «se aplicarán también al mobiliario, los trasteros, las plazas de garaje y cualesquiera otras dependencias, espacios arrendados
    o servicios cedidos como accesorios de la finca por el mismo arrendador» -/
def articleOnAccessories (article : Nat) : Bool := article == 2

theorem accessories_misreferred : articleOnAccessories 3 = false ∧ articleOnAccessories 2 = true := by decide

/-! ## Deposit and guarantees -/

inductive LeaseKind where
  | habitual
  | temporary
  | otherUse
  deriving DecidableEq, Repr

/-- Months of rent as deposit in cash (*fianza*), neither more nor less.
    [L:1994:29 art. 36] «será obligatoria la exigencia y prestación de fianza en metálico en cantidad equivalente a una mensualidad de renta en el arrendamiento de
    viviendas y de dos en el arrendamiento para uso distinto del de vivienda» Public bodies that pay from their budget give none: «Quedan exceptuadas de la
    obligación de prestar fianza la Administración General del Estado» -/
def LeaseKind.deposit (publicBody : Bool) : LeaseKind → Nat
  | .habitual | .temporary => if publicBody then 0 else 1
  | .otherUse => if publicBody then 0 else 2

/-- Highest further guarantee in months of rent; `none`: no limit; `agreedMonths`: length of the contract.
    [L:1994:29 art. 36] «En el caso del arrendamiento de vivienda, en contratos de hasta cinco años de duración, o de hasta siete años si el arrendador fuese persona
    jurídica, el valor de esta garantía adicional no podrá exceder de dos mensualidades de renta. En el caso de los arrendamientos temporales el valor de esta garantía
    no podrá exceder de una mensualidad de la renta.» -/
def LeaseKind.furtherGuarantee (l : Landlord) (agreedMonths : Nat) : LeaseKind → Option Nat
  | .habitual => if agreedMonths ≤ 12 * l.minimumYears then some 2 else none
  | .temporary => some 1
  | .otherUse => none

/-- Whether deposit and guarantees asked are lawful; amounts in cents.
    [L:1994:29 art. 36] «En ningún caso podrá exigirse al arrendatario la contratación de seguros de impago de renta u otras coberturas análogas.» -/
def guaranteesAllowed (k : LeaseKind) (l : Landlord) (agreedMonths : Nat) (rent further : NatCents) (insuranceAsked : Bool) : Bool :=
  !insuranceAsked && (match k.furtherGuarantee l agreedMonths with | some m => decide (further ≤ m * rent) | none => true)

/-- With the deposit, a tenant of the usual lease gives security of at most three rents, one of a temporary lease at most two. -/
theorem security_in_the_usual_lease (l : Landlord) (m : Nat) (h : m ≤ 12 * l.minimumYears) :
    (LeaseKind.habitual.furtherGuarantee l m).map (· + LeaseKind.habitual.deposit false) = some 3 ∧
    (LeaseKind.temporary.furtherGuarantee l m).map (· + LeaseKind.temporary.deposit false) = some 2 := by
  simp [LeaseKind.furtherGuarantee, LeaseKind.deposit, h]

/-- FINDING: one month more of agreed term removes the cap. From a private landlord sixty months allow two rents of further guarantee, sixty-one any
    amount, though the tenant can leave after six months in both. -/
theorem guarantee_cliff :
    guaranteesAllowed .habitual .naturalPerson 60 (euros 1000) (euros 12000) false = false ∧
    guaranteesAllowed .habitual .naturalPerson 61 (euros 1000) (euros 12000) false = true := by decide

/-- From when the balance of the deposit bears legal interest.
    [L:1994:29 art. 36] «devengará el interés legal, transcurrido un mes desde la entrega de las llaves por el mismo sin que se hubiere hecho efectiva dicha
    restitución»
    The same month holds for the office with which the region has the deposit kept: [L:1994:29 art. da-3] «Si transcurrido un mes desde la finalización del contrato, la
    Administración autonómica o el ente público competente no procediere a la devolución de la cantidad depositada, ésta devengará el interés legal
    correspondiente.» -/
def depositInterestAfter (keysReturned : Date) : Date := keysReturned.addMonths 1

/-- Whether the deposit can be adjusted to the rent. `inFirstYears`: within five or seven years of the start.
    [L:1994:29 art. 36] «Durante los cinco primeros años de duración del contrato, o durante los siete primeros años si el arrendador fuese persona jurídica, la fianza no
    estará sujeta a actualización. Pero cada vez que el arrendamiento se prorrogue, el arrendador podrá exigir que la fianza sea incrementada, o el arrendatario que
    disminuya, hasta hacerse igual a una o dos mensualidades de la renta vigente» Beyond these years of a longer term the contract decides, and an
    agreed update of the rent counts for the deposit too: «A falta de pacto específico, lo acordado sobre actualización de la renta se presumirá querido
    también para la actualización de la fianza.» `onDeposit`: what the contract says on the deposit itself. -/
def depositAdjustable (inFirstYears extendedNow : Bool) (onDeposit : Option Bool) (rentUpdateAgreed : Bool) : Bool :=
  extendedNow || (!inFirstYears && onDeposit.getD rentUpdateAgreed)

/-- Presumption on the state of the home at the end.
    [L:1994:29 art. 36] «En caso de no suscribirse el documento de finalización, o de que no se refleje en él desperfecto alguno, se presumirá, salvo prueba en contrario,
    que la vivienda fue entregada en estado adecuado de conservación.» -/
def presumedReturnedInGoodState (documentSigned damageRecorded : Bool) : Bool := !documentSigned || !damageRecorded

/-- Validity does not depend on writing, but the tenant can demand it.
    [L:1994:29 art. 37] «A instancia de la parte arrendataria, será obligatoria la formalización por escrito del contrato de arrendamiento. El incumplimiento de esta
    obligación no afectará en ningún caso a la validez y eficacia del contrato verbalmente celebrado, sin perjuicio de las responsabilidades administrativas» -/
def oralLeaseValid : Bool := true

/-! ## Fines on platforms -/

/-- Infringements of the online platforms for short-term letting (the only ones this title punishes).
    [L:1994:29 art. 38] «Son sujetos responsables de este régimen sancionados las plataformas en línea de alquiler de corta duración» «Lo anterior se entiende sin
    perjuicio de las competencias reguladoras que correspondan a las comunidades autónomas» -/
inductive Infringement where
  /-- Data on activity not collected and sent. -/
  | noData
  /-- Data sent, but not complete and exact. -/
  | incompleteData
  /-- Not connected to the digital window, or data late. -/
  | lateOrNotConnected
  deriving DecidableEq, Repr

inductive Gravity where
  | minor
  | serious
  | verySerious
  deriving DecidableEq, Repr

/-- [L:1994:29 art. 40] «Se considerará muy grave el incumplimiento de la obligación descrita en el artículo 9 del Reglamento (UE) 2024/1028»
    [L:1994:29 art. 41] «se haga la recogida y transmisión mensual o trimestral, según el caso, pero los datos enviados no sean completos y exactos»
    [L:1994:29 art. 42] «La no interconexión con la Ventanilla Única Digital de Arrendamientos» «fuera del plazo previsto normativamente» -/
def Infringement.gravity : Infringement → Gravity
  | .noData => .verySerious
  | .incompleteData => .serious
  | .lateOrNotConnected => .minor

/-- The fine without aggravating facts.
    [L:1994:29 art. 43] «Las infracciones muy graves se sancionarán con multa de un millón de euros» «las graves con multa de quinientos mil euros» «las leves con
    multa de cien mil euros» -/
def Gravity.fine : Gravity → NatCents
  | .minor => euros 100000
  | .serious => euros 500000
  | .verySerious => euros 1000000

/-- Highest fine with aggravating facts; `none`: the article sets no maximum.
    [L:1994:29 art. 43] «pudiéndose incrementarse esa cantidad hasta alcanzar una cuantía equivalente al 2 % como máximo del volumen de negocio total anual global del
    ejercicio financiero anterior» «hasta alcanzar una cuantía equivalente al 1 % como máximo» -/
def Gravity.maximum (turnover : NatCents) : Gravity → Option NatCents
  | .minor => none
  | .serious => some (max (Gravity.fine .serious) (applyBpsFloor turnover 100))
  | .verySerious => some (max (Gravity.fine .verySerious) (applyBpsFloor turnover 200))

/-- FINDING: the first paragraph lets every fine rise for gravity, relapse or profit, but gives a maximum only for the two higher classes. How far the hundred
    thousand euros of a minor infringement can rise is not said. [L:1994:29 art. 43] «La cuantía de las sanciones podrá incrementarse en atención a» -/
theorem minor_fine_without_maximum (t : NatCents) : Gravity.minor.maximum t = none := rfl

/-- FINDING: the maximum by turnover protects no small platform: with a turnover of fifty million euros or less the fixed fine is already the two per cent or
    more. A platform with one million of turnover pays all of it. -/
theorem small_platform_pays_the_fixed_fine (t : NatCents) (h : t ≤ euros 50000000) : Gravity.verySerious.maximum t = some (euros 1000000) := by
  have : applyBpsFloor t 200 ≤ euros 1000000 := Nat.le_trans (applyBpsFloor_mono_amount 200 h) (by decide)
  simp only [Gravity.maximum, Gravity.fine, Option.some.injEq]
  exact Nat.max_eq_left this

/-- What is paid within twenty calendar days of the notice.
    [L:1994:29 art. 49] «dentro del plazo de veinte días naturales contados desde el día siguiente al de la notificación del acuerdo de inicio» «La
    reducción del cincuenta por ciento del importe de la sanción.»
    [L:1994:29 art. 48] «El procedimiento sancionador abreviado no será de aplicación cuando se aprecie alguna de las circunstancias del artículo 43.1,
    y ello suponga la posibilidad de incrementar la cuantía de la sanción.» -/
def voluntaryPayment (g : Gravity) (aggravated : Bool) (notified paid : Date) : Option NatCents :=
  if aggravated = false ∧ paid ≤ notified.addDays 20 then some (g.fine / 2) else none

/-- Years after which infringement and sanction are time-barred. [L:1994:29 art. 44] «Las infracciones muy graves prescribirán a los cinco años, las
    graves a los tres años y las leves al año.» The procedure itself lapses after nine months: «en caso de no haber recaído resolución transcurridos
    nueve meses desde su iniciación» -/
def Gravity.limitationYears : Gravity → Nat
  | .minor => 1
  | .serious => 3
  | .verySerious => 5

/-- FINDING: a dead reference on when a fine can be enforced. Art. 51 sends to a time limit in its own paragraph 4, which is on new facts in an appeal and has none; the
    thirty days are in art. 50. [L:1994:29 art. 51] «una vez haya transcurrido el plazo indicado en el artículo 51.4» «No se tendrán en cuenta en la resolución del
    recurso hechos, documentos y alegaciones del recurrente que pudieran haber sido aportados en el procedimiento originario.» [L:1994:29 art. 50] «la sanción
    podrá ejecutarse transcurridos treinta días naturales desde la notificación de la denuncia» -/
def enforcementTermIn (article paragraph : Nat) : Option Nat := if article = 50 ∧ paragraph = 4 then some 30 else none

theorem enforcement_misreferred : enforcementTermIn 51 4 = none ∧ enforcementTermIn 50 4 = some 30 := by decide

end SpanishLaw.Civil.DwellingRent
