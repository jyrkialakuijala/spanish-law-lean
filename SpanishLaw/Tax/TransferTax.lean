import SpanishLaw.Core.Days
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Transfer tax and stamp duty

Tax on transfers for a price between private persons, on company operations and on notarial deeds: which of the three falls, who pays, on what, at which rate where the region has fixed none.

COVERS RDLEG:1993:1 1, 5-13, 15, 18, 19, 23, 25, 26, 29-31, 45, 49, 54, 57
COVERS RD:1995:828 74, 102
COVERS L:2023:6 338
LEFT OUT RDLEG:1993:1 5: notes of the registrar
LEFT OUT RDLEG:1993:1 6: which country taxes a company
LEFT OUT RDLEG:1993:1 7: awards in payment of debts, excess shares found by a check of values at death (see `InheritanceAndGift.excessCharged`), title proceedings
LEFT OUT RDLEG:1993:1 9: officials
LEFT OUT RDLEG:1993:1 10: contest of the reference value, pensions, sharecropping, rents without a term in special cases
LEFT OUT RDLEG:1993:1 13: value of a concession
LEFT OUT RDLEG:1993:1 14: options, repurchase, life annuities, settlements
LEFT OUT RDLEG:1993:1 17, 20-22, 24: assigned claims, foreign branches, bodies treated as companies, those who answer for them
LEFT OUT RDLEG:1993:1 18: refund of the wrong tax if it was paid
LEFT OUT RDLEG:1993:1 27, 28, 32-44: other documents: bills of exchange, noble titles, precautionary entries
LEFT OUT RDLEG:1993:1 30: priority of mortgages, acts of unknown value
LEFT OUT RDLEG:1993:1 45: the other exemptions, and number 38, which is added on 25 January 2027
LEFT OUT RDLEG:1993:1 54: papers that need not be presented, hire-purchase of movables
LEFT OUT RDLEG:1993:1 46-48, 50-53, 55, 56, 57-bis, 58: checking of values, procedure, Ceuta and Melilla, regional rebates
LEFT OUT RDLEG:1993:1 57: sale with right of repurchase
LEFT OUT RD:1995:828 102: lawsuits over the goods
LEFT OUT L:2023:6 338: how the assets of the company are counted
-/

namespace SpanishLaw.Tax.TransferTax

open SpanishLaw.Core

/-! ## Transfers -/

/-- What is transferred or created for a price. -/
inductive Object where
  /-- Land, building, or a right of use over it such as a usufruct. -/
  | immovable
  /-- Goods, animals, used cars. -/
  | movable
  /-- Shares and other securities, listed or not. `evasion`: unlisted shares sold to avoid the tax on immovables of the company. -/
  | securities (listed : Bool) (evasion : Finding)
  | loan
  /-- Mortgage, pledge or surety apart from any loan. -/
  | securityRight
  | assignmentOfClaim
  | pension
  | concession
  /-- Lease with all the rent of its term; whether it is a lease of a home for stable use. -/
  | lease (home : Bool)
  deriving DecidableEq, Repr

/-- How the value added tax treats the operation on the side of the transferor. -/
inductive Transferor where
  /-- A private person, or a business outside its activity. -/
  | privatePerson
  /-- A business, and the operation bears value added tax, or waived its exemption. -/
  | businessTaxed
  /-- A business, and the operation is exempt from value added tax. -/
  | businessExempt
  /-- Part of a whole business sold outside value added tax. -/
  | wholeBusiness
  deriving DecidableEq, Repr

/-- Whether the heading of transfers for a price applies. The buyer's quality does not matter.
    [RDLEG:1993:1 art. 7] «Las transmisiones onerosas por actos “inter vivos” de toda clase de bienes y derechos que integren el patrimonio de las personas físicas o jurídicas.» «con independencia de la condición del adquirente, los transmitentes sean empresarios o profesionales en el ejercicio de su
    actividad económica y, en cualquier caso, cuando constituyan entregas de bienes o prestaciones de servicios sujetas al Impuesto sobre el Valor Añadido» «quedarán sujetos a dicho concepto impositivo las entregas o arrendamientos de bienes inmuebles, así como la constitución y transmisión de derechos
    reales de uso y disfrute que recaigan sobre los mismos, cuando gocen de exención en el Impuesto sobre el Valor Añadido» «También quedarán sujetas las entregas de aquellos inmuebles que estén incluidos en la transmisión de un patrimonio empresarial o profesional»
    [RDLEG:1993:1 art. 18] «se liquidarán sin excepción por dicho tributo, sin perjuicio de lo previsto en el artículo 27 respecto al gravamen sobre Actos Jurídicos Documentados» «cuando se renuncie a la aplicación de la exención en el Impuesto sobre el Valor Añadido» -/
def transferHeading (t : Transferor) (immovableOrItsLease : Bool) : Bool :=
  match t with
  | .privatePerson => true
  | .businessTaxed => false
  | .businessExempt | .wholeBusiness => immovableOrItsLease

/-- A dealer who buys a used thing from a private person owes this tax, though he deals in such things; the private person who buys from the dealer owes none. -/
theorem dealer_buys_and_sells : transferHeading .privatePerson false = true ∧ transferHeading .businessTaxed false = false ∧ transferHeading .businessExempt false = false := by decide

/-- Every sale of an immovable bears one of the two taxes, value added tax or this one, and never both. -/
theorem immovable_bears_one (t : Transferor) : transferHeading t true = !(t == .businessTaxed) := by cases t <;> rfl

/-- Unlisted shares are taxed as immovables if sold to evade. That is presumed, unless disproved, when control (over half) is reached, or once held is increased, of a company at least half of whose assets are Spanish immovables not used in a business, or for shares received for such immovables within three years.
    [L:2023:6 art. 338] «La transmisión de valores, admitidos o no a negociación en un mercado secundario oficial, estará exenta del Impuesto sobre el Valor Añadido y del Impuesto sobre Transmisiones Patrimoniales y Actos Jurídicos Documentados.» «Quedan exceptuadas de lo dispuesto en el apartado anterior las
    transmisiones de valores no admitidos a negociación en un mercado secundario oficial realizadas en el mercado secundario, que tributarán en el impuesto al que estén sujetas como transmisiones onerosas de bienes inmuebles, cuando mediante tales transmisiones de valores se hubiera pretendido eludir»
    «se entenderá, salvo prueba en contrario, que se actúa con ánimo de elusión» «cuyo activo esté formado en al menos el 50 por ciento por inmuebles radicados en España que no estén afectos a actividades empresariales o profesionales» «o cuando, una vez obtenido dicho control, aumente la cuota de participación en ella» «superior al 50 por ciento»
    «no hubiera transcurrido un plazo de tres años» -/
def evasionPresumed (controlReachedOrIncreased halfIdleImmovables sharesForImmovablesWithinThreeYears : Bool) : Bool :=
  (controlReachedOrIncreased && halfIdleImmovables) || sharesForImmovablesWithinThreeYears

/-- Heirs or co-owners who divide goods: what one declares to receive above his share is a taxed transfer to him, unless it comes from obeying one of four rules of the Civil Code, such as the one on a thing that cannot be divided or loses much by it, or a like rule of a regional civil law.
    [RDLEG:1993:1 art. 7] «Los excesos de adjudicación declarados, salvo los que surjan de dar cumplimiento a lo dispuesto en los artículos 821, 829, 1.056 (segundo) y 1.062 (primero) del Código Civil y Disposiciones de Derecho Foral, basadas en el mismo fundamento.» -/
def taxedExcess (due allotted : NatCents) (underTheFourRules : Bool) : NatCents := if underTheFourRules then 0 else allotted - due

/-- One brother takes a flat of 200,000 euros and pays the other 100,000: taxed on 100,000, unless the flat could not be divided. -/
theorem flat_of_two_brothers : taxedExcess (euros 100000) (euros 200000) false = euros 100000 ∧ taxedExcess (euros 100000) (euros 200000) true = 0 := by decide

/-- How the act ends up. -/
inductive Outcome where
  | exempt
  /-- Rate in basis points. -/
  | rate (bps : BasisPoints)
  /-- By the scale of leases. -/
  | leaseScale
  deriving DecidableEq, Repr

/-- Rates that the region has fixed; `none` where it has not. -/
structure RegionalRates where
  immovables : Option BasisPoints
  movables : Option BasisPoints
  concessions : Option BasisPoints
  deeds : Option BasisPoints
  deriving DecidableEq, Repr

def noRegionalRates : RegionalRates := ⟨none, none, none, none⟩

/- The judgment of the Supreme Court on art. 45 (3 October 1997) annulled it only for an exemption it leaves out, see `FreeAct`; nothing quoted below fell. -/
/-- Outcome under the heading of transfers; `none` while an evasion is not assessed.
    [RDLEG:1993:1 art. 11] «se aplicará el 6 por 100 a la transmisión de inmuebles, así como la constitución y cesión de derechos reales sobre los mismos, excepto los derechos reales de garantía, y el 4 por 100, si se trata de la transmisión de bienes muebles y semovientes»
    «sin perjuicio de lo establecido en el artículo siguiente» «excepto los derechos reales de garantía. Este último tipo se aplicará igualmente a cualquier otro acto sujeto no comprendido en las demás letras de este apartado.» «excepto los derechos reales de garantía, con el tipo que, conforme a lo previsto en la Ley 21/2001, de 27 de diciembre» «haya sido aprobado por la Comunidad Autónoma» «El 1 por 100, si se trata de la constitución de derechos reales de garantía, pensiones, fianzas o préstamos, incluso los representados por obligaciones, así como la cesión de créditos de cualquier naturaleza.»
    [RDLEG:1993:1 art. 13] «al tipo de gravamen establecido en el artículo 11.a) para los bienes muebles o semovientes»
    [RDLEG:1993:1 art. 15] «en garantía de un préstamo, tributarán exclusivamente por el concepto de préstamo»
    [RDLEG:1993:1 art. 45] «Los depósitos en efectivo y los préstamos, cualquiera que sea la forma en que se instrumenten» «Los arrendamientos de vivienda para uso estable y permanente a los que se refiere el artículo 2 de la Ley 29/1994, de 24 de noviembre, de Arrendamientos Urbanos.»
    «Las transmisiones de valores, admitidos o no a negociación en un mercado secundario oficial» -/
def outcome (o : Object) (r : RegionalRates) : Option Outcome :=
  match o with
  | .immovable => some (.rate (r.immovables.getD 600))
  | .movable => some (.rate (r.movables.getD 400))
  | .concession => some (.rate (r.concessions.getD 400))
  | .securities true _ => some .exempt
  | .securities false e => e.decide (.rate (r.immovables.getD 600)) .exempt
  | .loan => some .exempt
  | .securityRight | .assignmentOfClaim | .pension => some (.rate 100)
  | .lease home => some (if home then .exempt else .leaseScale)

/-- FINDING: the law keeps a rate of one hundredth for loans and a scale for securities that nothing can reach: every loan is exempt, and a sale of securities is either exempt or taxed as one of immovables. -/
theorem dead_rates (r : RegionalRates) (l : Bool) (e : Finding) :
    outcome .loan r = some .exempt ∧ outcome (.securities l e) r ∈ [some .exempt, some (.rate (r.immovables.getD 600)), none] := by
  refine ⟨rfl, ?_⟩
  cases l <;> cases e <;> simp [outcome, Finding.decide]

/-- A price for land and movables together without a figure for each bears the rate of immovables on all of it. `movables`: the part said to be for them.
    [RDLEG:1993:1 art. 11] «Cuando un mismo acto o contrato comprenda bienes muebles e inmuebles sin especificación de la parte de valor que a cada uno de ellos corresponda, se aplicará el tipo de gravamen de los inmuebles.» -/
def taxOnMixedSale (r : RegionalRates) (total : NatCents) (movables : Option NatCents) : NatCents :=
  let m := min total (movables.getD 0)
  applyBpsHalfUp (total - m) (r.immovables.getD 600) + applyBpsHalfUp m (r.movables.getD 400)

/-- A furnished flat for 200,000 euros: naming 20,000 for the furniture in the deed saves 400 euros by the state rates. -/
theorem furnished_flat :
    taxOnMixedSale noRegionalRates (euros 200000) none = euros 12000 ∧ taxOnMixedSale noRegionalRates (euros 200000) (some (euros 20000)) = euros 11600 := by decide

/-- The tax on listed shares does not depend on the companies' assets. -/
theorem listed_shares_free (e : Finding) (r : RegionalRates) : outcome (.securities true e) r = some .exempt := rfl

/-! ## Base and payer -/

/-- Base for an immovable: the highest of reference value, declared value and price. Debts do not lower it, even if the buyer takes over the mortgage.
    [RDLEG:1993:1 art. 10] «si el valor del bien inmueble declarado por los interesados, el precio o contraprestación pactada, o ambos son superiores a su valor de referencia, se tomará como base imponible la mayor de estas magnitudes» «Cuando no exista valor de referencia o este no pueda ser certificado por la
    Dirección General del Catastro, la base imponible, sin perjuicio de la comprobación administrativa, será la mayor de las siguientes magnitudes: el valor declarado por los interesados, el precio o contraprestación pactada o el valor de mercado.»
    «Únicamente serán deducibles las cargas que disminuyan el valor de los bienes, pero no las deudas aunque estén garantizadas con prenda o hipoteca.» -/
def immovableBase (reference : Option NatCents) (declared price market : NatCents) : NatCents := max (max declared price) (reference.getD market)

/-- A lower price never saves tax below the reference value, and a higher one always adds. -/
theorem base_at_least_price (r : Option NatCents) (d p m : NatCents) : p ≤ immovableBase r d p m :=
  Nat.le_trans (Nat.le_max_right d p) (Nat.le_max_left _ _)

theorem cheap_flat : immovableBase (some (euros 150000)) (euros 120000) (euros 120000) (euros 125000) = euros 150000 := by decide

/-- Rent that counts: the whole term, six years if none is said.
    [RDLEG:1993:1 art. 10] «En los arrendamientos servirá de base la cantidad total que haya de satisfacerse por todo el período de duración del contrato; cuando no constase aquél, se girará la liquidación computándose seis años» -/
def leaseBase (monthlyRent : NatCents) (months : Option Nat) : NatCents := monthlyRent * months.getD 72

/-- State scale of leases, for a region that has fixed none.
    [RDLEG:1993:1 art. 12] «Hasta 30,05 euros | 0,09 // De 30,06 a 60,10 | 0,18 // De 60,11 a 120,20 | 0,39 // De 120,21 a 240,40 | 0,78 // De 240,41 a 480,81 | 1,68 // De 480,82 a 961,62 | 3,37 // De 961,63 a 1.923,24 | 7,21 // De 1.923,25 a 3.846,48 | 14,42 // De 3846,49 a 7.692,95 | 30,77 // De 7.692,96
    en adelante, 0,024040 euros por cada 6,01 euros o fracción.» «Si la Comunidad Autónoma no hubiese aprobado la tarifa a que se refiere el párrafo anterior» -/
def leaseTax (base : NatCents) : NatCents :=
  if base ≤ 3005 then 9 else if base ≤ 6010 then 18 else if base ≤ 12020 then 39 else if base ≤ 24040 then 78 else if base ≤ 48081 then 168 else if base ≤ 96162 then 337
  else if base ≤ 192324 then 721 else if base ≤ 384648 then 1442 else if base ≤ 769295 then 3077 else (base + 600) / 601 * 24040 / 10000

/-- A flat let for ten months of study at 1,000 euros a month: no stable home, so 40 euros. -/
theorem seasonal_flat : leaseTax (leaseBase (euros 1000) (some 10)) = 4000 := by decide

inductive Party where
  | acquirer | transferor | borrower | lender | creditorSecured | tenant | landlord | pensioner | concessionaire | company | members
  /-- Who asks for the deed or in whose interest it is issued. -/
  | whoeverAsksForTheDeed
  deriving DecidableEq, Repr

/-- Payer under the heading of transfers; the parties cannot shift it with effect against the treasury.
    [RDLEG:1993:1 art. 8] «Estará obligado al pago del Impuesto a título de contribuyente, y cualesquiera que sean las estipulaciones establecidas por las partes en contrario» «En las transmisiones de bienes y derechos de toda clase, el que los adquiere.» «En la constitución de préstamos de cualquier naturaleza,
    el prestatario.» «En la constitución de fianzas, el acreedor afianzado.» «En la constitución de arrendamientos, el arrendatario.» «En la constitución de derechos reales, aquél a cuyo favor se realice este acto.» «En la constitución de pensiones, el pensionista.» «En la concesión administrativa, el
    concesionario» -/
def payer : Object → Party
  | .immovable | .movable | .securities _ _ | .assignmentOfClaim => .acquirer
  | .loan => .borrower
  | .securityRight => .creditorSecured
  | .pension => .pensioner
  | .concession => .concessionaire
  | .lease _ => .tenant

/-- Who answers second: the lender paid back, or the landlord paid the first rent, without asking for proof of the tax.
    [RDLEG:1993:1 art. 9] «si hubiera percibido el primer plazo de renta sin exigir al arrendatario igual justificación» «sin haber exigido al prestatario justificación de haber satisfecho este impuesto» -/
def secondPayer (o : Object) (tookMoneyWithoutProof : Bool) : Option Party :=
  match o with
  | .loan => if tookMoneyWithoutProof then some .lender else none
  | .lease _ => if tookMoneyWithoutProof then some .landlord else none
  | _ => none

/-- The goods stand for the tax in any hands, except those of a buyer protected by the land register or who bought movables in a shop in good faith.
    [RDLEG:1993:1 art. 5] «quedarán afectos, cualquiera que sea su poseedor, a la responsabilidad del pago de los impuestos que graven tales transmisiones, salvo que aquél resulte ser un tercero protegido por la fe pública registral o se justifique la adquisición de los bienes con buena fe y justo título en
    establecimiento mercantil o industrial en el caso de bienes muebles no inscribibles» -/
def goodsStandForTax (protectedByRegister boughtInShopInGoodFaith registrable : Bool) : Bool :=
  !protectedByRegister && !(boughtInShopInGoodFaith && !registrable)

/-! ## Company operations -/

inductive CompanyAct where
  | formation | capitalIncrease | contributionWithoutIncrease
  /-- Seat brought to Spain from outside the Union. -/
  | seatFromOutsideUnion
  | capitalReduction | dissolution
  | restructuring | changeOfArticles
  deriving DecidableEq, Repr

/- The judgment of the Supreme Court on art. 45 (3 October 1997) annulled it only for an exemption it leaves out, see `FreeAct`; nothing quoted below fell. -/
/-- Rate and payer; `none`: not subject or exempt.
    [RDLEG:1993:1 art. 19] «La constitución de sociedades, el aumento y disminución de su capital social y la disolución de sociedades.» «Las operaciones de reestructuración.» «el cambio del objeto social, la transformación o la prórroga del plazo de duración de una sociedad»
    [RDLEG:1993:1 art. 45] «La constitución de sociedades, el aumento de capital, las aportaciones que efectúen los socios que no supongan aumento de capital y el traslado a España de la sede de dirección efectiva o del domicilio social de una sociedad»
    [RDLEG:1993:1 art. 26] «el tipo de gravamen del 1 por 100»
    [RDLEG:1993:1 art. 23] «En la disolución de sociedades y reducción de capital social, los socios, copropietarios, comuneros o partícipes por los bienes y derechos recibidos.» -/
def CompanyAct.charge : CompanyAct → Option (BasisPoints × Party)
  | .capitalReduction | .dissolution => some (100, .members)
  | _ => none

/-- Base of what the members receive: the value of the goods, with no debts deducted. A reduction that returns nothing to them has the base zero.
    [RDLEG:1993:1 art. 25] «la base imponible coincidirá con el valor de los bienes y derechos entregados a los socios, sin deducción de gastos y deudas» -/
def CompanyAct.tax (a : CompanyAct) (givenToMembers : NatCents) : NatCents :=
  match a.charge with
  | some (r, _) => applyBpsHalfUp givenToMembers r
  | none => 0

/-- Money may enter a company untaxed; only what leaves it for the members is taxed, and only they pay. No transfer tax comes on top.
    [RDLEG:1993:1 art. 1] «En ningún caso, un mismo acto podrá ser liquidado por el concepto de transmisiones patrimoniales onerosas y por el de operaciones societarias.» -/
theorem only_the_way_out (a : CompanyAct) : a.charge = none ∨ a.charge = some (100, .members) := by cases a <;> simp [CompanyAct.charge]

theorem reduction_to_cover_losses : CompanyAct.capitalReduction.tax 0 = 0 := by decide

/-! ## Stamp duty on notarial deeds -/

/-- First copy of a notarial deed. -/
structure Deed where
  /-- Its object is a sum or thing of value. -/
  ofValue : Bool
  /-- Can be entered in the land, commercial, industrial property or movables register. -/
  registrable : Bool
  /-- The act falls under inheritance and gift tax, transfers for a price or company operations, also if exempt there. -/
  underOtherHeading : Bool
  /-- It cancels a mortgage. -/
  cancelsMortgage : Bool
  /-- Restructuring of a company, move of its seat between member states, or change of its articles such as the object, the type or the term. -/
  companyReorganisation : Bool
  deriving DecidableEq, Repr

/-- Gradual duty on the base, beside the fixed duty on the stamped paper.
    [RDLEG:1993:1 art. 31] «Las primeras copias de escrituras y actas notariales, cuando tengan por objeto cantidad o cosa valuable, contengan actos o contratos inscribibles en los Registros de la Propiedad, Mercantil, de la Propiedad Industrial y de Bienes Muebles no sujetos al Impuesto sobre Sucesiones y
    Donaciones o a los conceptos comprendidos en los números 1 y 2 del artículo 1 de esta Ley» «Si la Comunidad Autónoma no hubiese aprobado el tipo a que se refiere el párrafo anterior, se aplicará el 0,50 por 100»
    [RDLEG:1993:1 art. 45] «Las primeras copias de escrituras notariales que documenten la cancelación de hipotecas de cualquier clase, en cuanto al gravamen gradual» «Las operaciones societarias a que se refieren los apartados 1.º, 2.º y 3.º del artículo 19.2 y el artículo 20.2 anteriores, en su caso, en cuanto al gravamen por las modalidades de transmisiones patrimoniales onerosas o de actos jurídicos documentados.» -/
def Deed.rate (d : Deed) (r : RegionalRates) : Option BasisPoints :=
  if d.ofValue && d.registrable && !d.underOtherHeading && !d.cancelsMortgage && !d.companyReorganisation then some (r.deeds.getD 50) else none

/-- Fixed duty on the paper, for sheets of two pages.
    [RDLEG:1993:1 art. 31] «papel timbrado de 0,30 euros por pliego o 0,15 euros por folio» «Las copias simples no estarán sujetas al impuesto.» -/
def fixedDuty (sheets : Nat) : NatCents := 30 * sheets

/-- Deed of a sale of an immovable. -/
def saleDeed (t : Transferor) : Deed := ⟨true, true, transferHeading t true, false, false⟩

/-- A new flat bears value added tax and the duty on the deed; a second-hand flat only the transfer tax. -/
theorem new_and_old_flat (r : RegionalRates) :
    (saleDeed .businessTaxed).rate r = some (r.deeds.getD 50) ∧ (saleDeed .privatePerson).rate r = none ∧ (saleDeed .businessExempt).rate r = none := by
  simp [saleDeed, transferHeading, Deed.rate]

/-- Mortgage loan. From a bank it is outside the heading of transfers, so the deed bears the duty; from a private person the loan is subject and exempt there, and the deed bears none.
    [RD:1995:828 art. 74] «Las primeras copias de escrituras notariales que documenten préstamos sujetos a la modalidad de “transmisiones patrimoniales onerosas”, incluso los representados por obligaciones, bonos, cédulas, pagarés y otros títulos análogos, no quedarán sujetas al gravamen gradual»
    «Las que documenten la constitución de préstamos sujetos al Impuesto sobre el Valor Añadido» «tributarán por el referido gravamen gradual cuando sean inscribibles» -/
def mortgageDeed (lenderIsBusiness : Bool) : Deed := ⟨true, true, !lenderIsBusiness, false, false⟩

/-- A merger puts no duty on its deed, though it is outside the heading of company operations. -/
theorem merger_deed (r : RegionalRates) (v g u c : Bool) : (⟨v, g, u, c, true⟩ : Deed).rate r = none := by simp [Deed.rate]

theorem mortgage_from_bank_or_uncle : (mortgageDeed true).rate noRegionalRates = some 50 ∧ (mortgageDeed false).rate noRegionalRates = none := by decide

/-- Payer of the duty: the acquirer; for a mortgage loan the lender, who cannot rely on exemptions of persons unless a law says so for that case.
    [RDLEG:1993:1 art. 29] «Será sujeto pasivo el adquirente del bien o derecho y, en su defecto, las personas que insten o soliciten los documentos notariales, o aquellos en cuyo interés se expidan. Cuando se trate de escrituras de préstamo con garantía hipotecaria, se considerará sujeto pasivo al prestamista.»
    [RDLEG:1993:1 art. 45] «no serán aplicables en las operaciones en las que el sujeto pasivo se determine en función del párrafo segundo del artículo 29 del Texto Refundido, salvo que se dispusiese expresamente otra cosa» -/
def deedPayer (mortgageLoan someoneAcquires : Bool) : Party :=
  if mortgageLoan then .lender else if someoneAcquires then .acquirer else .whoeverAsksForTheDeed

/-- Base of a mortgage deed: all that the mortgage secures, interest and costs too, not only the loan; without a figure the capital and three years of interest.
    [RDLEG:1993:1 art. 30] «por el importe de la obligación o capital garantizado, comprendiendo las sumas que se aseguren por intereses, indemnizaciones, penas por incumplimiento u otros conceptos análogos» «se tomará como base el capital y tres años de intereses» -/
def mortgageBase (capital yearlyInterest : NatCents) (securedTotal : Option NatCents) : NatCents := securedTotal.getD (capital + 3 * yearlyInterest)

/-! ## Exemptions -/

/- By the note of the BOE the Supreme Court (3 October 1997) annulled paragraph I.B) of art. 45 only in so far as it leaves out number 9 of art. 48.1.B) of the older consolidated text: an exemption was missing, none of those printed fell. That number is not
   in the text of art. 45, so it is not modelled here. -/
/-- Some acts free of all three headings. -/
inductive FreeAct where
  | byStateOrNonProfit
  /-- Spouses' contributions to the community of property, and what each receives for them or for his share when it ends. -/
  | spousesCommunity
  /-- Land put into a compensation board by its owners, and the plots they get in proportion. -/
  | urbanCompensation
  /-- Used road vehicle bought by a dealer to sell again; final only if sold within a year. -/
  | usedCarToDealer (soldWithinAYear : Bool)
  /-- Legal right of redemption (*retracto legal*), as of a tenant or co-owner; whether the first buyer had paid the tax. -/
  | legalRedemption (firstBuyerPaid : Bool)
  /-- Repairs an earlier void act on which the tax was paid. -/
  | curingVoidAct
  | none
  deriving DecidableEq, Repr

/-- [RDLEG:1993:1 art. 45] «El Estado y las Administraciones públicas territoriales e institucionales» «Las aportaciones de bienes y derechos verificados por los cónyuges a la sociedad conyugal, las adjudicaciones que a su favor y en pago de las mismas se verifiquen a su disolución y las transmisiones que por tal causa se hagan
    a los cónyuges en pago de su haber de gananciales.» «Las transmisiones de terrenos que se realicen como consecuencia de la aportación a las Juntas de Compensación por los propietarios de la unidad de ejecución» «cuando el adquirente sea un empresario dedicado habitualmente a la compraventa de los mismos y los
    adquiera para su reventa» «dentro del año siguiente a la fecha de su adquisición» «cuando tengan por exclusivo objeto salvar la ineficacia de otros actos anteriores por los que se hubiera satisfecho el impuesto y estuvieran afectados de vicio que implique inexistencia o nulidad»
    «Las transmisiones que se verifiquen en virtud de retracto legal, cuando el adquirente contra el cual se ejercite aquél hubiere satisfecho ya el impuesto.» -/
def FreeAct.exempt : FreeAct → Bool
  | .usedCarToDealer sold => sold
  | .legalRedemption paid => paid
  | .none => false
  | _ => true

/-! ## Time, and undone contracts -/

/-- Last day to declare and pay: thirty working days from the act; for a condition, from its end.
    [RDLEG:1993:1 art. 49] «En las transmisiones patrimoniales, el día en que se realice el acto o contrato gravado.» «En las operaciones societarias y actos jurídicos documentados, el día en que se formalice el acto sujeto a gravamen.» «se entenderá siempre realizada el día en que dichas limitaciones desaparezcan»
    [RD:1995:828 art. 102] «será de treinta días hábiles a contar desde el momento en que se cause el acto o contrato» -/
def declarationLastDay (p : Place) (act : Date) (conditionEnds : Option Date) : Date := adminDaysExpiry p (conditionEnds.getD act) 30

theorem flat_bought_in_january : declarationLastDay Place.plain ⟨2026, 1, 15⟩ none = ⟨2026, 2, 26⟩ := by decide

/-- No public office or register accepts the paper, nor has it effect there, without proof of payment, of an exemption declared by the administration, or at least of its presentation.
    [RDLEG:1993:1 art. 54] «Ningún documento que contenga actos o contratos sujetos a este impuesto se admitirá ni surtirá efecto en Oficina o Registro Público sin que se justifique el pago de la deuda tributaria a favor de la Administración Tributaria competente para exigirlo, conste declarada la exención por la misma, o, cuando menos, la presentación en ella del referido documento.» -/
def admittedInPublicOffice (paid exemptionDeclared presented : Bool) : Bool := paid || exemptionDeclared || presented

/-- How a contract came to an end. -/
inductive Undone where
  /-- Declared void, rescinded or terminated by a final decision. `lucrativeEffect`: the payer had a gain from it, which holds too when it is not shown that the parties must give back what each received. -/
  | finalDecision (byBreachOfPayer lucrativeEffect : Bool)
  /-- By agreement, a settlement in conciliation or simple admission of the claim. -/
  | agreement
  deriving DecidableEq, Repr

structure Consequence where
  refund : Bool
  /-- The return of the thing is a new taxed transfer. -/
  taxedAgain : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:1993:1 art. 57] «Cuando se declare o reconozca judicial o administrativamente, por resolución firme, haber tenido lugar la nulidad, rescisión o resolución de un acto o contrato, el contribuyente tendrá derecho a la devolución de lo que satisfizo por cuota del Tesoro, siempre que no le hubiera producido efectos lucrativos»
    «se rectificará la liquidación practicada, tomando al efecto por base el valor del usufructo temporal de los bienes o derechos transmitidos»
    «Se entenderá que existe efecto lucrativo cuando no se justifique que los interesados deben llevar a cabo las recíprocas devoluciones»
    «si la rescisión o resolución se declarase por incumplimiento de las obligaciones del contratante fiscalmente obligado al pago del impuesto no habrá lugar a devolución alguna»
    «Si el contrato queda sin efecto por mutuo acuerdo de las partes contratantes, no procederá la devolución del impuesto satisfecho y se considerará como un acto nuevo sujeto a tributación. Como tal mutuo acuerdo se estimarán la avenencia en acto de conciliación y el simple allanamiento a la demanda.»
    The refund must be claimed within the time bar of the tax, from the day on which the decision is final. With a lucrative effect the tax is not given back but reckoned anew on a temporary usufruct. -/
def Undone.consequence : Undone → Consequence
  | .finalDecision breach lucrative => ⟨!breach && !lucrative, false⟩
  | .agreement => ⟨false, true⟩

/-- FINDING: a seller who admits a well-founded claim to annul the sale makes the buyer lose the refund and starts a second tax; if he fights and loses, the buyer gets the tax back. The rule rewards the lawsuit. -/
theorem admitting_costs_twice :
    Undone.agreement.consequence = ⟨false, true⟩ ∧ (Undone.finalDecision false false).consequence = ⟨true, false⟩ := by decide

end SpanishLaw.Tax.TransferTax
