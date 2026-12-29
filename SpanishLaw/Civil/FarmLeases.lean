import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Farm leases and sharecropping (*arrendamientos rústicos y aparcería*)

Scope, minimum term and extensions, rent, sale of the farm and the right of the tenant to buy first, sublease, end, sharecropping. Regions with a civil law of
their own may have other rules, which come first.

COVERS L:2003:49 1-31
LEFT OUT L:2003:49 2, 3: what a whole holding contains, and the production rights
LEFT OUT L:2003:49 15, 16: costs passed on by special laws, insurance
LEFT OUT L:2003:49 19, 20: irrigation works decided by the community of users; protection of hedges by environmental and heritage law
LEFT OUT L:2003:49 27: how the old and the new tenant share the buildings at harvest
LEFT OUT L:2003:49 30: what labour law then gives, such as the minimum wage
LEFT OUT L:2003:49 32, 33, 34: farming in partnership, courts and arbitration
LEFT OUT L:2003:49 da-4: farm subsidies of the Union
COVERS CC 453, 454, 458
LEFT OUT CC 453, 454, 458: possession outside leases
-/

namespace SpanishLaw.Civil.FarmLeases

open SpanishLaw.Core

/-! ## Scope -/

/-- Contracts that are not under the act.
    [L:2003:49 art. 5] «No se considerarán arrendamientos rústicos los contratos de recolección de cosechas a cambio de una parte de los productos,
    ni, en general, los de realización de alguna faena agrícola claramente individualizada»
    [L:2003:49 art. 6] «Quedan exceptuados de esta ley: a) Los arrendamientos que por su índole sean sólo de temporada, inferior al año agrícola. b)
    Los arrendamientos de tierras labradas y preparadas por cuenta del propietario para la siembra o para la plantación a la que específicamente se
    refiera el contrato. c) Los que tengan por objeto fincas adquiridas por causa de utilidad pública o de interés social» «Aprovechamientos de
    rastrojeras, pastos secundarios, praderas roturadas, montaneras y, en general, aprovechamientos de carácter secundario.» «La caza.» «Explotaciones
    ganaderas de tipo industrial» «bienes comunales, bienes propios de las corporaciones locales y montes vecinales en mano común»
    [L:2003:49 art. 7] «los arrendamientos incluidos en el ámbito de aplicación de la Ley de Arrendamientos Urbanos» «suelo urbano o suelo
    urbanizable» «siempre que el rendimiento distinto del rústico sea superior en más del doble a éste» -/
inductive Exclusion where
  | harvestOrSingleTask
  | seasonShorterThanFarmYear
  | landPreparedByOwner
  | acquiredForPublicUse
  | secondaryUseOrFallow
  | hunting
  | industrialLivestock
  | anotherActivity
  | communalOrMunicipalLand
  | urbanLease
  | urbanLand
  | accessoryWithOtherIncome
  deriving DecidableEq, Repr

/-- The act applies to land let for farming, livestock or forestry for a price, if no exclusion is met. [L:2003:49 art. 1] «se ceden temporalmente una
    o varias fincas, o parte de ellas, para su aprovechamiento agrícola, ganadero o forestal a cambio de un precio o renta» -/
def actApplies (forFarming forPrice : Bool) (exclusions : List Exclusion) : Bool := forFarming && forPrice && exclusions.isEmpty

/-- The one-year notice when the land becomes urban, or an accessory with other income, during the lease.
    [L:2003:49 art. 7] «el arrendador podrá poner término al arrendamiento, conforme a lo dispuesto en el artículo 25, mediante un plazo de preaviso
    de un año» For a whole holding only «en una proporción superior al 50 por ciento». `affectedPercent`: share of the holding touched; `none` for a
    lease of land. -/
def endForNewUrbanLand (notice : Date) (affectedPercent : Option Nat) : Option Date :=
  match affectedPercent with
  | none => some (notice.addYears 1)
  | some p => if 50 < p then some (notice.addYears 1) else none

/-- Hunting is not in the lease unless agreed. [L:2003:49 art. 4] «Salvo pacto expreso, en el arrendamiento de una finca para su aprovechamiento
    agrícola, ganadero o forestal no se considerarán incluidos aprovechamientos de otra naturaleza, como la caza.» -/
def huntingIncluded (agreed : Bool) : Bool := agreed

/-! ## Who can be tenant -/

/-- Size of all holdings the tenant already runs, in hectares, against the caps of the act; the regions can set lower ones.
    [L:2003:49 art. 9] «no podrán ser arrendatarios de fincas rústicas, las personas físicas que, por sí o por persona física o jurídica interpuesta,
    sean ya titulares de una explotación agraria, o de varias, cuyas dimensiones y demás características serán fijadas en las distintas comarcas del
    país por los órganos competentes de las Comunidades Autónomas, sin que puedan exceder en total de 500 hectáreas de secano o 50 de regadío. Cuando
    se trate de finca para aprovechamiento ganadero en régimen extensivo, el límite máximo será de 1.000 hectáreas. En el caso de las cooperativas
    agrarias y las cooperativas creadas para la explotación comunitaria de la tierra, el límite anterior se multiplicará por el número de miembros que
    las compongan.» «No será de aplicación la limitación a las entidades u organismos de las Administraciones Públicas» -/
inductive LandUse where
  | dry
  | irrigated
  | extensiveLivestock
  deriving DecidableEq, Repr

def LandUse.capHectares : LandUse → Nat
  | .dry => 500
  | .irrigated => 50
  | .extensiveLivestock => 1000

/-- The largest holding with which one can still become tenant. `regional`: what the region fixed for the district. -/
def sizeCap (u : LandUse) (regional : Option Nat) (members : Nat) : Nat := min u.capHectares (regional.getD u.capHectares) * members

theorem region_can_only_lower (u : LandUse) (r : Option Nat) (m : Nat) : sizeCap u r m ≤ u.capHectares * m := Nat.mul_le_mul_right m (Nat.min_le_left _ _)

/-- Nationality. [L:2003:49 art. 9] «No podrán ser arrendatarios las personas y entidades extranjeras. Se exceptúan, no obstante: a) Las personas
    físicas y jurídicas y otras entidades nacionales de los Estados miembros de la Unión Europea, del Espacio Económico Europeo, y de países con los
    que exista un convenio internacional que extienda el régimen jurídico previsto» «en situación de residencia permanente» «Las personas jurídicas y
    otras entidades nacionales de los demás Estados que apliquen a los españoles el principio de reciprocidad en esta materia.» -/
inductive Tenant where
  | spanishOrEuropean
  | treatyState
  | foreignPerson (permanentResident : Bool)
  | foreignEntity (reciprocity : Bool)
  deriving DecidableEq, Repr

def Tenant.eligible : Tenant → Bool
  | .spanishOrEuropean | .treatyState => true
  | .foreignPerson r => r
  | .foreignEntity r => r

/-- A company must farm by its statutes. [L:2003:49 art. 9] «deberán tener, incluido en su objeto social, conforme a sus estatutos, el ejercicio de la
    actividad agraria» -/
def companyEligible (farmingInObjects : Bool) : Bool := farmingInObjects

/-- A professional farmer (*agricultor profesional*). `indicator`: yearly IPREM. [L:2003:49 art. 9] «unos ingresos brutos anuales procedentes de la
    actividad agraria superiores al duplo del Indicador público de renta de efectos múltiples (IPREM)» «y cuya dedicación directa y personal a esas
    actividades suponga, al menos, el 25 por cien de su tiempo de trabajo» -/
def professionalFarmer (farmIncome indicator : NatCents) (workTimePercent : Nat) : Bool := decide (2 * indicator < farmIncome) && decide (25 ≤ workTimePercent)

/-! ## Form -/

/-- A lease without writing. The act asks for writing but says no nullity: the parties can compel each other, and possession lets the lease be
    presumed.
    [L:2003:49 art. 11] «Los contratos de arrendamiento deberán constar por escrito. En cualquier momento, las partes podrán compelerse a
    formalizarlos en documento público, cuyos gastos serán de cuenta del solicitante.» «A falta de pacto entre las partes y salvo prueba en contrario,
    se presumirá la existencia de arrendamiento siempre que el arrendatario esté en posesión de la finca, y si no constase el importe de la renta,
    ésta será equivalente a las de mercado en esa zona o comarca.» -/
def leasePresumed (writtenContract inPossession contraryProof : Bool) : Bool := writtenContract || (inPossession && !contraryProof)

/-! ## Term -/

/-- Minimum years and length of each extension, by the day of the contract. `none`: contracts before the act, under the law of their time.
    [L:2003:49 art. 12] «Los arrendamientos tendrán una duración mínima de cinco años. Será nula y se tendrá por no puesta toda cláusula del contrato
    por la que las partes estipulen una duración menor.»
    [L:2003:49 art. dt-1] «se regirán por la normativa aplicable al tiempo de su celebración» From 27 May 2004 to 30 December 2005 the article said
    three years. The act that changed it is not among the sources, so whether it had a rule for running contracts is not known; the reading adopted is
    that each contract keeps its own term. -/
def minimumYears (contract : Date) : Option Nat :=
  if contract < ⟨2004, 5, 27⟩ then none
  else if contract < ⟨2005, 12, 31⟩ then some 3
  else some 5

/-- Years of the first term. [L:2003:49 art. 12] «Salvo estipulación de las partes que establezca una duración mayor, el arrendamiento de fincas y de
    explotaciones se entenderá concertado por un plazo de cinco años» -/
def firstTermYears (minimum : Nat) (agreed : Option Nat) : Nat := max minimum (agreed.getD minimum)

/-- A shorter term is worth nothing, for either side. -/
theorem shorter_term_is_void (m : Nat) (a : Option Nat) : m ≤ firstTermYears m a := Nat.le_max_left _ _

/-- First term when a whole holding (*explotación*) is let, by which of two rules comes first.
    [L:2003:49 art. 1] «a los que se aplicarán las disposiciones de esta ley que sean compatibles con su naturaleza y siempre en defecto de lo que las
    partes hayan expresamente acordado» [L:2003:49 art. 12] «Será nula y se tendrá por no puesta toda cláusula del contrato por la que las partes
    estipulen una duración menor.» -/
def holdingTermYears (agreementFirst : Bool) (minimum : Nat) (agreed : Option Nat) : Nat :=
  if agreementFirst then agreed.getD minimum else firstTermYears minimum agreed

/-- FINDING: for a whole holding the act says both that every agreement comes before its rules and that an agreed term under five years is void. Two years
    agreed are two by art. 1 and five by art. 12. -/
theorem holding_term_undecided : holdingTermYears true 5 (some 2) = 2 ∧ holdingTermYears false 5 (some 2) = 5 := by decide

/-- End of the lease when the landlord gives notice on day `notice`: the first end of term at least a year later.
    [L:2003:49 art. 12] «El arrendador, para recuperar la posesión de las fincas al término del plazo contractual, deberá notificárselo
    fehacientemente al arrendatario con un año de antelación. De lo contrario, si el arrendatario no pone la posesión de las fincas arrendadas a
    disposición del arrendador al término del plazo, el contrato se entenderá prorrogado por un período de cinco años. Tales prórrogas se sucederán
    indefinidamente en tanto no se produzca la denuncia del contrato.» `steps` bounds the search; `none` if the end lies further away. -/
def endOnNotice (period : Nat) (notice : Date) : Nat → Date → Option Date
  | 0, _ => none
  | steps + 1, termEnd => if notice.addYears 1 ≤ termEnd then some termEnd else endOnNotice period notice steps (termEnd.addYears period)

/-- Whatever the search finds leaves the tenant at least a year. -/
theorem notice_gives_a_year (p : Nat) (n : Date) (k : Nat) (e r : Date) (h : endOnNotice p n k e = some r) : n.addYears 1 ≤ r := by
  induction k generalizing e with
  | zero => simp [endOnNotice] at h
  | succ k ih =>
    unfold endOnNotice at h
    split at h
    · rename_i g; injection h with h; exact h ▸ g
    · exact ih _ h

/-- A lease of 1 October 2020 written for two years runs five. With notice on 30 September 2024 it ends in 2025; three days later the landlord waits
    until 2030. -/
theorem term_examples :
    let first := (⟨2020, 10, 1⟩ : Date).addYears (firstTermYears 5 (some 2))
    endOnNotice 5 ⟨2024, 9, 30⟩ 10 first = some ⟨2025, 10, 1⟩ ∧ endOnNotice 5 ⟨2024, 10, 3⟩ 10 first = some ⟨2030, 10, 1⟩ ∧
    minimumYears ⟨2005, 6, 1⟩ = some 3 ∧ minimumYears ⟨2003, 1, 1⟩ = none := by decide

/-- The tenant can leave earlier, at the end of a farm year. [L:2003:49 art. 24] «Por desistimiento unilateral del arrendatario, al término del año
    agrícola, notificándoselo al arrendador con un año de antelación.» -/
def tenantMayLeaveAt (notice farmYearEnd : Date) : Prop := notice.addYears 1 ≤ farmYearEnd

instance (a b : Date) : Decidable (tenantMayLeaveAt a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- A lease granted by a usufructuary ends with the usufruct, but not in the middle of the farm year. [L:2003:49 art. 10] «se resolverán al
    extinguirse el derecho del arrendador, salvo que no haya terminado el año agrícola, en cuyo caso subsistirán hasta que éste concluya. También
    podrán subsistir durante el tiempo concertado en el contrato, cuando éste exceda de la duración de aquellos derechos si a su otorgamiento hubiera
    concurrido el propietario.» -/
def endOfLeaseByUsufructuary (rightEnds farmYearEnd contractEnd : Date) (ownerJoined : Bool) : Date :=
  if ownerJoined then contractEnd else Date.min contractEnd (Date.max rightEnds farmYearEnd)

/-- A lease made by the parents of a minor can be ended after emancipation, once the minimum term has passed, with effect after a year.
    [L:2003:49 art. 9] «podrá poner fin al contrato una vez emancipado, siempre que haya transcurrido la duración mínima prevista en el artículo 12, y
    lo comunicará al arrendatario en el plazo de seis meses desde que alcanzó dicho estado o, en su caso, desde que falte un año para que se cumpla el
    plazo mínimo de duración. En todo caso, la denuncia del contrato no surtirá efecto hasta transcurrido un año desde su realización.» `minimumEnd`:
    end of the minimum term. Readings adopted: the minimum term must have passed when the notice takes effect, not already when it is given, since the
    second time for it starts a year before; and who was emancipated earlier waits for that second time, six months from the day on which one year of the
    minimum term is left. -/
def formerMinorMayEnd (emancipated minimumEnd told : Date) : Prop :=
  emancipated ≤ told ∧ minimumEnd ≤ told.addYears 1 ∧ (told ≤ emancipated.addMonths 6 ∨ told.addYears 1 ≤ minimumEnd.addMonths 6)

instance (a b c : Date) : Decidable (formerMinorMayEnd a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- Day on which the lease then ends: a year after the notice. -/
def formerMinorLeaseEnds (emancipated minimumEnd told : Date) : Option Date :=
  if formerMinorMayEnd emancipated minimumEnd told then some (told.addYears 1) else none

/-- Minimum term to 1 October 2030. Emancipated in 2027: a notice of that year is too early, the time runs from October 2029 to April 2030. Emancipated in
    March 2030: six months from then. -/
theorem former_minor_examples :
    formerMinorLeaseEnds ⟨2027, 5, 10⟩ ⟨2030, 10, 1⟩ ⟨2027, 6, 1⟩ = none ∧ formerMinorLeaseEnds ⟨2027, 5, 10⟩ ⟨2030, 10, 1⟩ ⟨2029, 10, 1⟩ = some ⟨2030, 10, 1⟩ ∧
    formerMinorLeaseEnds ⟨2027, 5, 10⟩ ⟨2030, 10, 1⟩ ⟨2030, 4, 2⟩ = none ∧ formerMinorLeaseEnds ⟨2030, 3, 5⟩ ⟨2030, 10, 1⟩ ⟨2030, 9, 5⟩ = some ⟨2031, 9, 5⟩ := by
  decide

/-! ## Crops -/

/-- Clauses that tie the tenant to a crop or a buyer. [L:2003:49 art. 8] «Serán nulos los pactos que impongan al arrendatario cualquier restricción
    sobre los cultivos o sobre el destino de los productos, salvo los que tengan por fin evitar que la tierra sea esquilmada o sean consecuencia de la
    normativa comunitaria y de disposiciones legales o reglamentarias.» A change of the use of the land needs agreement: «sólo podrá hacerse mediante
    acuerdo expreso entre las partes». The land goes back «sin perjuicio de devolverlas, al terminar el arriendo, en el estado en que las recibió». -/
def cropClauseValid (againstExhaustion requiredByLaw : Bool) : Bool := againstExhaustion || requiredByLaw

/-! ## Rent -/

/-- How the rent follows prices, in contracts under this act. The text is that for contracts from 1 April 2015 on; one signed on that very day is counted
    here as made after the entry into force.
    [L:2003:49 art. 13] «En defecto de pacto expreso no se aplicará revisión de rentas. En caso de pacto expreso entre las partes sobre algún
    mecanismo de revisión de valores monetarios que no detalle el índice o metodología de referencia, la renta se actualizará para cada anualidad por
    referencia a la variación anual del Índice de Garantía de Competitividad»
    [L:2015:2 art. dt-unica] «Las modificaciones del texto de la Ley 49/2003, de 26 de noviembre, de arrendamientos rústicos, que son consecuencia de
    la entrada en vigor de esta Ley serán de aplicación exclusivamente a los contratos que se perfeccionen con posterioridad a su entrada en vigor.»
    Before, an update agreed without an index followed the consumer price index. -/
inductive Revision where
  | none
  | agreedIndex
  | competitivenessIndex
  | consumerPriceIndex
  deriving DecidableEq, Repr

def revision (contract : Date) (agreed indexNamed : Bool) : Revision :=
  if !agreed then .none else if indexNamed then .agreedIndex else if (⟨2015, 4, 1⟩ : Date) ≤ contract then .competitivenessIndex else .consumerPriceIndex

/-- Rent of one year when a lump sum was agreed for the whole time, in cents, rounded down. [L:2003:49 art. 13] «a falta de pacto entre las partes, se
    dividirá por la duración anual pactada» «No obstante, si la fijaran en especie o parte en dinero y parte en especie, llevarán a cabo su conversión
    a dinero.» -/
def yearlyRent (lumpSum : NatCents) (years : Nat) : NatCents := lumpSum / years

/-- When and where the rent is paid without an agreement or a custom. [L:2003:49 art. 14] «en defecto de pacto o costumbre aplicable, se abonará en
    metálico por años vencidos en el domicilio del arrendatario» -/
def rentDue (yearStarts : Date) : Date := yearStarts.addYears 1

/-! ## Costs -/

inductive Payer where
  | landlord
  | tenant
  deriving DecidableEq, Repr

/-- Repairs. [L:2003:49 art. 18] «El arrendador, sin derecho a elevar por ello la renta, realizará todas las obras y reparaciones necesarias con el
    fin de conservar la finca en estado de servir para el aprovechamiento o explotación a que fue destinada» but not «Cuando por causa de fuerza mayor
    la finca arrendada sufra daños no indemnizables, cuya reparación tenga un coste superior a una anualidad de renta».
    [L:2003:49 art. 20] «Corresponde al arrendatario efectuar las reparaciones, mejoras e inversiones que sean propias del empresario agrario en el
    desempeño normal de su actividad» -/
def repairBy (normalFarming forceMajeure : Bool) (cost yearlyRent : NatCents) : Option Payer :=
  if normalFarming then some .tenant else if forceMajeure && decide (yearlyRent < cost) then none else some .landlord

/-- Compensation for improvements at the end, with consent. `none` without it, see `atTheEnd` below: for useful improvements the act looks first to what was agreed and then
    to the Civil Code on the possessor in good faith, [L:2003:49 art. 21] «en defecto de pacto, se aplicará el régimen establecido por el Código Civil
    para el poseedor de buena fe», and does not say how that goes with the consent asked for here. [L:2003:49 art. 20] «el arrendatario tendrá derecho a
    pedir una indemnización al arrendador por el aumento del valor de la finca arrendada por las mejoras realizadas, siempre que éstas se hayan
    efectuado con el consentimiento del arrendador» Who does not bear the own share of repairs and improvements risks the contract:
    [L:2003:49 art. 26] «podrán rescindir el contrato por el incumplimiento de la otra parte de la obligación de satisfacer gastos de conservación y
    mejoras» -/
def improvementCompensation (increaseOfValue : NatCents) (consent : Bool) : Option NatCents := if consent then some increaseOfValue else none

/-! ### Improvements without consent, and what was agreed on them -/

/-- What a work of the tenant was. -/
inductive Work where
  /-- Repair that fell to the landlord and that he did not make when asked. -/
  | landlordsRepair
  /-- Proper to the farmer in his ordinary work, or laid on him by law or a final decision. -/
  | farmersOwn
  | useful
  /-- For show or pleasure. -/
  | luxury
  deriving DecidableEq, Repr

/-- Works that the tenant cannot begin alone, for they change the use of the land or are extraordinary improvements that his choice of crop brings with it. [L:2003:49 art. 8] «Cuando la determinación del tipo o sistema de cultivo implique transformación del destino o suponga mejoras extraordinarias, sólo podrá hacerse mediante acuerdo expreso entre las partes y, en su caso, en cumplimiento de la normativa comunitaria y de las normas legales o reglamentarias pertinentes.» -/
def cropChangeAllowed (changesUseOrExtraordinaryWorks expressAgreement publicRulesKept : Bool) : Bool := !changesUseOrExtraordinaryWorks || (expressAgreement && publicRulesKept)

/-- An orchard in place of wheat, with new wells, needs the landlord; another cereal does not. -/
theorem crop_change_examples : cropChangeAllowed true false true = false ∧ cropChangeAllowed true true true = true ∧ cropChangeAllowed false false true = true := by decide

/-- What the parties agreed on improvements, at the contract or later. The rule of the act stands only where they said nothing, so an agreement that the tenant gets nothing holds as well:
    [L:2003:49 art. 21] «se estará, en primer término, a lo que hayan acordado las partes al celebrar el contrato o en cualquier otro momento» -/
inductive Agreement where
  | silent
  | nothingOwed
  | fixedSum (n : NatCents)
  deriving DecidableEq, Repr

structure ImprovementMade where
  work : Work
  agreement : Agreement
  consent : Bool
  spent : NatCents
  /-- Increase of the value of the farm that is still there at the end. -/
  increase : NatCents
  deriving DecidableEq, Repr

/-- How arts. 20.4 and 21 go together when the landlord did not consent. -/
inductive ConsentReading where
  /-- Art. 20.4 is a condition for all improvements: [L:2003:49 art. 20] «siempre que éstas se hayan efectuado con el consentimiento del arrendador» -/
  | conditionForAll
  /-- Art. 21 has its own rule for useful and voluntary ones, and it does not ask for consent. -/
  | ownRuleForUseful
  deriving DecidableEq, Repr

/-- What the landlord owes at the end, at the least. Between the cost and the increase the choice is his: [CC art. 453] «Los gastos útiles se abonan al poseedor de buena fe con el mismo derecho de retención, pudiendo optar el que le hubiese vencido en su posesión por satisfacer el importe de los gastos o por abonar el aumento de valor que por ellos haya adquirido la cosa.»
    [CC art. 454] «Los gastos de puro lujo o mero recreo no son abonables al poseedor de buena fe» [CC art. 458] «El que obtenga la posesión no está obligado a abonar mejoras que hayan dejado de existir al adquirir la cosa.»
    A repair that the landlord failed to make is paid in full: [L:2003:49 art. 18] «realizarlas él mismo, reintegrándose mediante compensación con las rentas pendientes a medida que vayan venciendo» For what is the farmer's own no rent is lowered and no term longer; art. 20.4 does not except it when the landlord consented. An agreement counts for useful and luxury works; whether one can shift the repairs of the landlord to the tenant, or take from him what art. 20.4 gives for works of the farmer's own, is not decided here (`none`). -/
def ImprovementMade.atTheEnd (r : ConsentReading) (i : ImprovementMade) : Option NatCents :=
  match i.work with
  | .landlordsRepair => if i.agreement = .silent then some i.spent else none
  | .farmersOwn => match i.agreement with
    | .silent => some (if i.consent then i.increase else 0)
    | .fixedSum n => some n
    | .nothingOwed => if i.consent then none else some 0
  | w => match i.agreement with
    | .nothingOwed => some 0
    | .fixedSum n => some n
    | .silent =>
      if i.consent then some i.increase
      else match r with
        | .conditionForAll => some 0
        | .ownRuleForUseful => some (if w = .useful then min i.spent i.increase else 0)

/-- FINDING: what a tenant gets for a useful improvement made without consent depends on which of two articles is read first. A well of 12 000 euros that makes the farm worth 9 000 more brings 9 000 under art. 21, which sends to the possessor in good faith, and nothing under art. 20.4, added in 2005 beside it, which asks for consent. -/
theorem two_articles_on_one_well :
    (⟨.useful, .silent, false, euros 12000, euros 9000⟩ : ImprovementMade).atTheEnd .ownRuleForUseful = some (euros 9000) ∧
    (⟨.useful, .silent, false, euros 12000, euros 9000⟩ : ImprovementMade).atTheEnd .conditionForAll = some 0 := by decide

/-- An agreement ends the doubt: for useful works the reading no longer matters. -/
theorem agreement_settles (i : ImprovementMade) (a b : ConsentReading) (h : i.agreement ≠ .silent) : i.atTheEnd a = i.atTheEnd b := by
  obtain ⟨w, g, c, s, v⟩ := i
  cases w <;> cases g <;> simp_all [ImprovementMade.atTheEnd]

/-- So does consent. Reading adopted: with it the tenant has the increase of value of art. 20.4 under both readings, although the Civil Code alone would let the landlord pay the cost instead when that is less. -/
theorem consent_settles (i : ImprovementMade) (a b : ConsentReading) (h : i.consent = true) : i.atTheEnd a = i.atTheEnd b := by
  obtain ⟨w, g, c, s, v⟩ := i
  cases w <;> cases g <;> simp_all [ImprovementMade.atTheEnd]

/-- Whether the tenant may keep the farm until he is paid. Only through art. 21 and the Civil Code, so only for useful works without an agreement and under the reading that applies it to him. [CC art. 453] «Los gastos necesarios se abonan a todo poseedor; pero sólo el de buena fe podrá retener la cosa hasta que se le satisfagan.» -/
def mayRetain (r : ConsentReading) (i : ImprovementMade) : Bool := decide (r = .ownRuleForUseful) && decide (i.work = .useful) && decide (i.agreement = .silent) && decide (0 < min i.spent i.increase)

/-- Ornaments that he may take away. [CC art. 454] «podrá llevarse los adornos con que hubiese embellecido la cosa principal si no sufriere deterioro, y si el sucesor en la posesión no prefiere abonar el importe de lo gastado» -/
def mayRemove (damagesTheThing landlordPaysCost : Bool) : Bool := !damagesTheThing && !landlordPaysCost

/-- Who is taken to have made an improvement. [L:2003:49 art. 20] «Las mejoras hechas durante el arrendamiento se presume que han sido efectuadas a cargo del arrendatario.» -/
def madeBy (contraryProven : Bool) : Payer := if contraryProven then .landlord else .tenant

/-- Rent that consists of an improvement. [L:2003:49 art. da-1] «En las mejoras de modernización de explotaciones o de transformación de fincas, las partes podrán convenir, al otorgar el contrato o en otro momento posterior, que la renta consista, en todo o en parte, en la mejora o transformación a realizar.» -/
def rentMayBeImprovement (modernisationOrTransformation agreed : Bool) : Bool := modernisationOrTransformation && agreed

/-- What the tenant can do when the landlord, asked, leaves a repair undone; damages besides. [L:2003:49 art. 18] «el arrendatario podrá optar bien por compelerle a ello judicialmente o resolver el contrato u obtener una reducción proporcional de la renta, o por realizarlas él mismo, reintegrándose mediante compensación con las rentas pendientes a medida que vayan venciendo. Asimismo, podrá reclamar los daños y perjuicios causados.» After force majeure with damage above a year's rent: [L:2003:49 art. 18] «el cual podrá optar por rescindir el contrato, comunicándoselo por escrito al arrendador o continuar el arriendo con la disminución proporcional de la renta a que hubiese lugar» -/
inductive Remedy where
  | courtOrder | endContract | lowerRent | repairAndSetOff
  deriving DecidableEq, Repr

def remedies (landlordAsked excusedByForceMajeure : Bool) : List Remedy :=
  if excusedByForceMajeure then [.endContract, .lowerRent] else if landlordAsked then [.courtOrder, .endContract, .lowerRent, .repairAndSetOff] else []

/-- Works laid on the farm by law, a final decision or the irrigation community are the landlord's. If they go beyond upkeep and raise production he may ask for more rent and, if the tenant refuses, for the end of the contract. [L:2003:49 art. 19] «supongan una transformación que redunde en el incremento de la producción, el arrendador tendrá derecho a la revalorización proporcional de la renta y, en su caso, a la rescisión del contrato, cuando el arrendatario no estuviese conforme con dicha revalorización» -/
def landlordMayEndAfterWorks (beyondUpkeepAndMoreProduction tenantAcceptsRise : Bool) : Bool := beyondUpkeepAndMoreProduction && !tenantAcceptsRise

/-- Walls, fences, hedges and ditches between plots of one farm. [L:2003:49 art. 20] «El arrendatario no puede, salvo acuerdo expreso entre las partes, hacer desaparecer las paredes, vallas, setos vivos o muertos, zanjas y otras formas de cerramiento o cercado del predio arrendado» «salvo en los tramos necesarios para permitir el paso adecuado de tractores, maquinaria agrícola y cuando las labores de cultivo lo requieran, sin perjuicio de lo que establezca la legislación sobre protección del medio ambiente y protección del patrimonio histórico y de la obligación de devolver las cosas al término del arriendo tal como las recibió» -/
def mayRemoveHedge (expressAgreement neededForMachinesOrTillage : Bool) : Bool := expressAgreement || neededForMachinesOrTillage

/-- Works of accessibility in the dwelling, without leave. [L:2003:49 art. 21] «previa notificación al arrendador, el arrendatario podrá realizar obras de accesibilidad en el interior de los edificios de la finca que le sirvan de vivienda, siempre que no provoquen una disminución de la estabilidad o seguridad del edificio» for a disability or an age above seventy of the tenant or those who live or help there; at the end [L:2003:49 art. 21] «el arrendatario estará obligado a reponer la vivienda a su estado anterior, si así se lo exigiera el arrendador» -/
def accessibilityWorksAllowed (notified inDwelling lessStable neededForDisabilityOrAge : Bool) : Bool := notified && inDwelling && !lessStable && neededForDisabilityOrAge

/-- Each side must suffer the works that the other must or may do. [L:2003:49 art. 17] «Tales reparaciones y mejoras se realizarán en la época del año y en la forma que menos perturben, salvo que no puedan diferirse.» -/
def worksToBeSuffered (dueOrAllowed leastDisturbing cannotWait : Bool) : Bool := dueOrAllowed && (leastDisturbing || cannotWait)

/-! ## Sale of the farm -/

/-- Until when the buyer must respect the lease. `minimumEnd`: end of the minimum term, or of the extension running at the sale.
    [L:2003:49 art. 22] «deberá respetar el plazo que reste de la duración mínima del contrato prevista en el artículo 12 o la de la prórroga tácita
    que esté en curso si se trata del tercero hipotecario, mientras que en los demás casos deberá respetar la duración total pactada» «El adquirente
    de la finca, aun cuando estuviese amparado por el artículo 34 de la Ley Hipotecaria, quedará subrogado en todos los derechos y obligaciones del
    arrendador» -/
def buyerRespectsUntil (protectedByRegister : Bool) (minimumEnd agreedEnd : Date) : Date := if protectedByRegister then Date.min minimumEnd agreedEnd else agreedEnd

/-- A long lease that is not in the register is worth only the minimum term against a protected buyer. -/
theorem register_shortens_the_lease (m a : Date) : buyerRespectsUntil true m a ≤ buyerRespectsUntil false m a := Date.min_le_right m a

/-- What is transferred, for the right to buy first. -/
inductive Transfer where
  | sale
  | swap (adjoiningBelowSize : Bool)
  | gift (closeRelative : Bool)
  | otherBetweenLiving
  | onDeath
  deriving DecidableEq, Repr

/-- Whether the tenant can buy first (*tanteo*, *retracto*).
    [L:2003:49 art. 22] «En toda transmisión ínter vivos de fincas rústicas arrendadas, incluida la donación, aportación a sociedad, permuta,
    adjudicación en pago o cualquiera otra distinta de la compraventa, de su nuda propiedad, de porción determinada o de una participación indivisa de
    aquéllas, el arrendatario que sea agricultor profesional o sea alguna de las entidades a que se refiere el artículo 9.2, tendrá derecho de tanteo y
    retracto.» «En las transmisiones a título gratuito cuando el adquirente sea descendiente o ascendiente del transmitente, pariente hasta el segundo
    grado de consanguinidad o afinidad o su cónyuge.» «En la permuta de fincas rústicas cuando se efectúe para agregar una de las fincas permutadas y
    siempre que sean inferiores a 10 hectáreas de secano, o una de regadío, los predios que se permutan.» The right is in the text since 31 December
    2005; whether it is for older contracts no text at hand says. A tenant for a secondary use has none if another holds the main one: «el tanteo y
    retracto corresponderá ejercitarlo solamente al que lo sea del aprovechamiento principal». -/
def tenantMayBuyFirst (professionalOrCooperative mainUse : Bool) (t : Transfer) : Bool :=
  professionalOrCooperative && mainUse &&
    match t with
    | .sale | .otherBetweenLiving => true
    | .swap small => !small
    | .gift relative => !relative
    | .onDeath => false

/-- Last day to buy, after the notice, or without a proper notice after the notice of the deed or the day the tenant came to know.
    [L:2003:49 art. 22] «El arrendatario tendrá un plazo de 60 días hábiles desde que hubiera recibido la notificación para ejercitar su derecho de
    adquirir la finca en el mismo precio y condiciones» «A falta de notificación del arrendador, el arrendatario tendrá derecho de retracto durante 60
    días hábiles a partir de la fecha en que, por cualquier medio, haya tenido conocimiento de la transmisión.» «el retracto o el derecho de
    adquisición preferente podrán ser ejercitados durante el plazo de 60 días hábiles a partir de la notificación» The act does not say which days are
    *hábiles*; counted here as in administrative law, without Saturdays. -/
def preemptionExpiry (p : Place) (startDay : Date) : Date := adminDaysExpiry p startDay 60

/-- FINDING: sixty *working days* of a private right have no definition in the act. If Saturdays count the time ends two weeks earlier. Told on 2
    March 2026 and without local holidays, the tenant has until 27 May by one count, until 13 May by the other. -/
theorem saturdays_decide :
    preemptionExpiry .plain ⟨2026, 3, 2⟩ = ⟨2026, 5, 27⟩ ∧
    countDays (fun d => decide (d.dayOfWeek ≠ .sunday) && !d.isNationalHoliday) 240 60 ⟨2026, 3, 2⟩ = ⟨2026, 5, 13⟩ := by decide

/-- After a proper notice the tenant who let the time pass gets a second chance only if the deed differs. [L:2003:49 art. 22] «si las condiciones de
    la enajenación, el precio o la persona del adquirente no correspondieran de un modo exacto a las contenidas en la notificación previa» -/
def secondChance (noticeInForm deedMatchesNotice : Bool) : Bool := !noticeInForm || !deedMatchesNotice

/-- Rights of preference that can meet on one sale. -/
inductive Preferred where
  | farmTenant
  | coOwner
  | neighbour
  deriving DecidableEq, Repr

/-- Which of two comes first. `bothUnderOneHectare`: neither the sold farm nor that of the neighbour is over a hectare.
    [L:2003:49 art. 22] «Los derechos establecidos en este artículo serán preferentes con respecto a cualquier otro de adquisición, salvo el retracto
    de colindantes establecido por el artículo 1523 del Código Civil, que prevalecerá sobre éstos cuando no excedan de una hectárea tanto la finca
    objeto de retracto como la colindante que lo fundamente.»
    [CC art. 1524] «El retracto de comuneros excluye el de colindantes.» -/
def comesBefore (bothUnderOneHectare : Bool) : Preferred → Preferred → Bool
  | .farmTenant, .coOwner => true
  | .coOwner, .neighbour => true
  | .farmTenant, .neighbour => !bothUnderOneHectare
  | .neighbour, .farmTenant => bothUnderOneHectare
  | _, _ => false

/-- FINDING: on small farms the three rights to buy first form a circle. The tenant excludes the co-owner, the co-owner excludes the neighbour, and
    the neighbour excludes the tenant. Nobody comes first, and no rule breaks the tie. -/
theorem preference_circle :
    comesBefore true .farmTenant .coOwner = true ∧ comesBefore true .coOwner .neighbour = true ∧ comesBefore true .neighbour .farmTenant = true ∧
    ∀ x, ∃ y, comesBefore true y x = true := by
  refine ⟨by decide, by decide, by decide, fun x => ?_⟩
  cases x
  · exact ⟨.neighbour, rfl⟩
  · exact ⟨.farmTenant, rfl⟩
  · exact ⟨.coOwner, rfl⟩

/-- Over one hectare the tenant beats both. -/
theorem no_circle_on_larger_farms : ∀ x, x ≠ Preferred.farmTenant → comesBefore false .farmTenant x = true := by intro x; cases x <;> decide

/-! ## Sublease -/

/-- Whether a sublease or assignment is good; otherwise the landlord can end the lease.
    [L:2003:49 art. 23] «deberá referirse a la totalidad de la finca o explotación, y deberá otorgarse por todo el tiempo que reste del plazo del
    arrendamiento por una renta que no podrá ser superior a la pactada entre arrendador y arrendatario. El arrendatario no podrá ceder o subarrendar
    la finca o explotación sin el consentimiento expreso del arrendador. Dicho consentimiento no será necesario cuando la cesión o subarriendo se
    efectúe a favor del cónyuge o de uno de los descendientes del arrendatario. No obstante, el subrogante y el subrogado notificarán fehacientemente
    al arrendador la cesión o el subarriendo, en el plazo de 60 días hábiles a partir de su celebración.» -/
structure Sublease where
  wholeFarm : Bool
  wholeRemainingTime : Bool
  rent : NatCents
  consent : Bool
  toSpouseOrDescendant : Bool
  signed : Date
  told : Date
  deriving DecidableEq, Repr

def Sublease.valid (s : Sublease) (p : Place) (mainRent : NatCents) : Bool :=
  s.wholeFarm && s.wholeRemainingTime && decide (s.rent ≤ mainRent) && (s.consent || s.toSpouseOrDescendant) &&
    (!s.toSpouseOrDescendant || s.consent || decide (s.told ≤ adminDaysExpiry p s.signed 60))

/-- No profit from a sublease, and none of a part, even with consent. -/
theorem consent_does_not_allow_profit (s : Sublease) (p : Place) (r : NatCents) (h : r < s.rent) : s.valid p r = false := by
  simp [Sublease.valid, Nat.not_le.mpr h]

/-! ## End for breach or death -/

/-- [L:2003:49 art. 25] «Falta de pago de las rentas y de las cantidades asimiladas a la misma, sin perjuicio del derecho de enervación de la acción de
    desahucio en los mismos términos previstos en las leyes procesales para los desahucios de fincas urbanas.» «Incumplir gravemente la obligación de
    mejora o transformación de la finca» «No explotar la finca, aun parcialmente, o destinarla, en todo o en parte, a fines o aprovechamientos distintos
    a los previstos contractualmente, salvo en los casos impuestos por programas y planes, cuyo cumplimiento sea necesario para la percepción de ayudas
    o compensaciones» «Subarrendar o ceder el arriendo con incumplimiento de alguno de los requisitos del artículo 23.» «Causar graves daños en la
    finca, con dolo o negligencia manifiesta.» Reading adopted: *negligencia manifiesta* is gross negligence. The new use as urban land is
    `endForNewUrbanLand`. -/
inductive TenantBreach where
  | unpaidRent (paidInCourtInTime : Bool)
  | improvementDuty (grave : Bool)
  | notFarmedOrOtherUse (requiredBySubsidyPlan : Bool)
  | badSublease
  | damage (grave : Bool) (fault : Fault)
  deriving Repr

def TenantBreach.endsLease : TenantBreach → Bool
  | .unpaidRent paid => !paid
  | .improvementDuty g => g
  | .notFarmedOrOtherUse plan => !plan
  | .badSublease => true
  | .damage g f => g && f.atLeastGross

/-- Ends that come without anybody's breach or notice.
    [L:2003:49 art. 24] «Por pérdida total de la cosa arrendada y por expropiación forzosa cuando sea también total; si la pérdida es sólo parcial, el
    arrendatario tiene opción para continuar en el arriendo, y lo mismo en el caso de expropiación forzosa, reduciendo proporcionalmente la renta.» «En los
    arrendamientos efectuados a favor de personas jurídicas o de comunidades de bienes, desde el momento mismo en que se extinga la persona jurídica o la
    comunidad.» -/
inductive Misfortune where
  | totalLossOrExpropriation
  | partialLossOrExpropriation (tenantGoesOn : Bool)
  /-- The company or community that is the tenant no longer exists. -/
  | tenantEntityExtinct
  deriving DecidableEq, Repr

def Misfortune.endsLease : Misfortune → Bool
  | .totalLossOrExpropriation | .tenantEntityExtinct => true
  | .partialLossOrExpropriation goesOn => !goesOn

/-- Who follows a dead tenant. [L:2003:49 art. 24] «Por muerte del arrendatario, quedando a salvo el derecho de sus sucesores legítimos.» «a falta de
    designación expresa efectuada por el testador, tendrá preferencia el que tenga la condición de joven agricultor, y si hubiera varios, será
    preferente el más antiguo. Si ninguno la tuviera, los sucesores tendrán que escoger entre ellos, por mayoría» «será necesaria la correspondiente
    notificación por escrito al arrendador, en el plazo de un año desde el fallecimiento» -/
inductive Successor where
  | namedInWill
  | youngFarmer
  | chosenByMajority
  deriving DecidableEq, Repr

def successor (named someYoungFarmer : Bool) : Successor := if named then .namedInWill else if someYoungFarmer then .youngFarmer else .chosenByMajority

/-- Last day of the notice to the landlord; asked only if the heirs chose by majority. -/
def successionNoticeBy (death : Date) : Successor → Option Date
  | .chosenByMajority => some (death.addYears 1)
  | _ => none

/-! ## Expropriation -/

/-- Rent part of what the tenant gets, in quarters of a cent. `yearsLeft`: years or fractions until the end of the minimum term or the running
    extension.
    [L:2003:49 art. da-2] «Al importe de una renta anual actualizada y además al de una cuarta parte de dicha renta por cada año o fracción que falte
    para expiración del período mínimo o el de la prórroga legal en que se halle.» Costs, improvements, crops, damage, moving and the premium come on
    top. -/
def expropriationQuarterCents (rent : NatCents) (yearsLeft : Nat) : Nat := (4 + yearsLeft) * rent

/-- With four years left the tenant gets two years of rent, and never more than two and a quarter. -/
theorem expropriation_example (r : NatCents) : expropriationQuarterCents r 4 = 4 * (2 * r) := by unfold expropriationQuarterCents; simp only [NatCents] at *; omega

theorem expropriation_cap (r y : Nat) (h : y ≤ 5) : expropriationQuarterCents r y ≤ 9 * r := Nat.mul_le_mul_right r (by omega)

/-! ## Sharecropping -/

/-- What governs a sharecropping contract (*aparcería*), in order.
    [L:2003:49 art. 28] «conviniendo con el cesionario aparcero en repartirse los productos por partes alícuotas en proporción a sus respectivas
    aportaciones»
    [L:2003:49 art. 29] «En defecto de pacto expreso, de normas forales o de derecho especial y de costumbre, se aplicarán las disposiciones de este
    capítulo y, con carácter supletorio, las normas sobre arrendamientos rústicos contenidas en los capítulos II, III, VI y VIII, siempre que no
    resulten contrarias a la naturaleza esencial del contrato de aparcería.» Improvements are apart: «No obstante, tratándose de las mejoras impuestas
    por ley o por resolución judicial o administrativa firmes o acuerdo firme de la comunidad de regantes correspondiente, deberán llevarse a cabo por
    las partes con arreglo a lo pactado entre ellas, y si faltara el pacto, podrá resolverse el contrato a instancia del cedente o del cesionario». -/
inductive ShareRule where
  | agreement
  | regionalLaw
  | custom
  | act
  deriving DecidableEq, Repr

def shareRule (agreed regional custom : Bool) : ShareRule := if agreed then .agreement else if regional then .regionalLaw else if custom then .custom else .act

/-- Presumed not to be a labour contract. [L:2003:49 art. 28] «Se presumirá, salvo pacto en contrario, que el contrato de aparcería no comprende
    relación laboral alguna entre cedente y cesionario» Labour law comes in too for one who brings [L:2003:49 art. 30] «únicamente su trabajo personal y, en
    su caso, una parte del capital de explotación y del capital circulante que no supere el 10 por ciento del valor total». `capitalPercent`: that part. -/
def labourLawToo (agreedLabour bringsWork : Bool) (capitalPercent : Nat) : Bool := agreedLabour || (bringsWork && decide (capitalPercent ≤ 10))

theorem labour_law_examples : labourLawToo false true 0 = true ∧ labourLawToo false true 10 = true ∧ labourLawToo false true 11 = false := by decide

/-- Term in months, `none` where it is the time of the crop. No minimum of five years here.
    [L:2003:49 art. 31] «La duración del contrato será la libremente pactada y, en defecto de pacto, se estimará que es la de un año agrícola,
    entendiéndose prorrogado por un período de un año» «Si se hubiera convenido la aparcería para la realización de un cultivo determinado, con la
    excepción de los leñosos permanentes, y siempre que dicho cultivo tenga una duración superior a un año, el plazo mínimo de duración será el tiempo
    necesario para completar una rotación o ciclo de cultivo.» `cropCycleMonths`: cycle of the agreed crop if it is longer than a year and not a
    permanent woody one. -/
def shareTermMonths (agreed cropCycleMonths : Option Nat) : Nat := max (agreed.getD 12) (cropCycleMonths.getD 0)

/-- Months of notice against the extension. [L:2003:49 art. 31] «En los contratos de duración anual o inferior, la notificación previa de finalización
    del contrato se efectuará, al menos, con seis meses de antelación.» Else as in a lease, a year. -/
def shareNoticeMonths (termMonths : Nat) : Nat := if termMonths ≤ 12 then 6 else 12

/-- After the sharecropping the land may be let: the sharecropper comes first at equal terms, and the time already spent is taken off the extensions.
    [L:2003:49 art. 31] «el aparcero tendrá derecho preferente, en igualdad de condiciones, a suscribir el nuevo contrato de arrendamiento. Asimismo
    tendrá derecho a las prórrogas que en esta ley se establecen, deduciendo de las mismas el tiempo que hubiera durado la aparcería.» -/
def sharecropperPreferred (ownerLetsLand equalTerms : Bool) : Bool := ownerLetsLand && equalTerms

/-- FINDING: the name of the contract decides on the protection. The same two years of the same land are raised to five in a lease and stand in a
    sharecropping. -/
theorem sharecropping_escapes_the_minimum : firstTermYears 5 (some 2) = 5 ∧ shareTermMonths (some 24) none = 24 := by decide

theorem share_examples : shareTermMonths none none = 12 ∧ shareNoticeMonths 12 = 6 ∧ shareTermMonths (some 12) (some 30) = 30 ∧ shareNoticeMonths 30 = 12 := by decide

end SpanishLaw.Civil.FarmLeases
