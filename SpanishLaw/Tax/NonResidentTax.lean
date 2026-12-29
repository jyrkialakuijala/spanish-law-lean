import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Tax.PersonalIncomeTax

/-!
# Residence and the income tax of non-residents

Who is resident in Spain for the income tax, who stays taxed while living abroad, and what others pay on income from Spain: rates, exemptions, sales of real estate, choices open to residents of the European Union; the special regime for people who move to Spain.

Treaties against double taxation come before all of this; none of them is modelled. The income imputed for a home at the owner's own disposal is `RentalIncome.imputedIncome`.

COVERS L:2006:35 8-10, 93
COVERS RDLEG:2004:5 5, 6, 9, 10, 12-15, 19, 24-28, 31, 40-46, da-7
COVERS RD:2004:1776 14, 21
LEFT OUT L:2006:35 8: income of communities and estates in abeyance
LEFT OUT L:2006:35 9: foreign diplomats in Spain
LEFT OUT L:2006:35 10: honorary consuls and their staff
LEFT OUT L:2006:35 93: that the move falls in the first year of the regime or the one before, administrators with a stake in a holding company, the 40 per cent of the highly qualified, the exemption of benefits in kind, permanent establishments
LEFT OUT RDLEG:2004:5 1-4, 7, 8, 11, 16-18, 20-23: definitions, the base of a permanent establishment
LEFT OUT RDLEG:2004:5 9, 10: how the claim is brought, who is taken as representative if none is named, the rest of the European Economic Area
LEFT OUT RDLEG:2004:5 12: the presumption that services and goods lent are paid for
LEFT OUT RDLEG:2004:5 13: machinery delivered from abroad, services used in Spain, work for the state or on ships, international sales of goods
LEFT OUT RDLEG:2004:5 14: other movable goods, securities of foreign issuers, grants, containers and ships, pension and investment funds, royalties between companies; parent companies controlled from outside the Union, substitute forms of company
LEFT OUT RDLEG:2004:5 15: related parties
LEFT OUT RDLEG:2004:5 19: rate and deductions of the corporate tax
LEFT OUT RDLEG:2004:5 24: reinsurance, services with staff and materials, companies in tax havens, value after an exit tax
LEFT OUT RDLEG:2004:5 25: staff of embassies, reinsurance, shipping
LEFT OUT RDLEG:2004:5 28: refund of funds
LEFT OUT RDLEG:2004:5 28-bis, 29, 30, 32-39, 47-53, da-1, da-3, da-4, da-5, da-6, da-8, da-9, da-10: formalities, entities whose income goes to the members, succession, old rates, prizes, minimum tax
LEFT OUT RDLEG:2004:5 31: funds, share premiums, returns of the payer
LEFT OUT RDLEG:2004:5 46: joint taxation of the family
LEFT OUT RD:2004:1776 21: joint taxation of the family
-/

namespace SpanishLaw.Tax.NonResidentTax

open SpanishLaw.Core SpanishLaw.Tax.PersonalIncomeTax

/-! ## Residence -/

/-- Facts of a calendar year. -/
structure Year where
  /-- Days in Spain; days of sporadic absence; days of unpaid stays for cultural or humanitarian work agreed with Spanish authorities, which are among the days in Spain. -/
  daysInSpain : Nat
  sporadicAbsence : Nat
  unpaidAgreedStay : Nat
  provesTaxResidenceElsewhere : Bool
  /-- The main centre or base of his activities or economic interests is in Spain. -/
  economicCentreInSpain : Bool
  /-- Spouse not legally separated and dependent minor children live habitually in Spain. -/
  spouseAndMinorsInSpain : Bool
  /-- The presumption that follows from the family is rebutted. -/
  rebutted : Bool
  deriving DecidableEq, Repr

/-- [L:2006:35 art. 9] «Que permanezca más de 183 días, durante el año natural, en territorio español. Para determinar este período de permanencia en territorio español se computarán las ausencias esporádicas, salvo que el contribuyente acredite su residencia fiscal en otro país.»
    «no se computarán las estancias temporales en España que sean consecuencia de las obligaciones contraídas en acuerdos de colaboración cultural o humanitaria, a título gratuito, con las Administraciones públicas españolas» -/
def Year.countedDays (y : Year) : Nat := y.daysInSpain - y.unpaidAgreedStay + if y.provesTaxResidenceElsewhere then 0 else y.sporadicAbsence

/-- Any one of the grounds is enough. The test is one for the calendar year; no rule read here splits the year at the day of a move.
    [L:2006:35 art. 9] «cuando se dé cualquiera de las siguientes circunstancias» «Que radique en España el núcleo principal o la base de sus actividades o intereses económicos, de forma directa o indirecta.»
    «Se presumirá, salvo prueba en contrario, que el contribuyente tiene su residencia habitual en territorio español cuando, de acuerdo con los criterios anteriores, resida habitualmente en España el cónyuge no separado legalmente y los hijos menores de edad que dependan de aquél.»
    [RDLEG:2004:5 art. 6] «La residencia en territorio español se determinará de acuerdo con lo dispuesto en el artículo 9» -/
def Year.resident (y : Year) : Bool := decide (183 < y.countedDays) || y.economicCentreInSpain || (y.spouseAndMinorsInSpain && !y.rebutted)

/-- 183 days are too few; the 184th makes a resident. -/
theorem the_184th_day : (⟨183, 0, 0, false, false, false, false⟩ : Year).resident = false ∧ (⟨184, 0, 0, false, false, false, false⟩ : Year).resident = true := by decide

/-- Proof of tax residence elsewhere takes the absences out of the count, but does not help who was really there more than 183 days, nor who has his economic centre in Spain. A treaty may. -/
theorem foreign_certificate_is_not_enough (y : Year) (h : 183 < y.daysInSpain - y.unpaidAgreedStay ∨ y.economicCentreInSpain = true) : y.resident = true := by
  unfold Year.resident Year.countedDays
  rcases h with h | h
  · have : 183 < y.daysInSpain - y.unpaidAgreedStay + (if y.provesTaxResidenceElsewhere then 0 else y.sporadicAbsence) := by omega
    simp [this]
  · simp [h]

/-- Diplomats, consuls, officials abroad of Spanish nationality, with spouse and minor children: taxed as residents while living abroad.
    [L:2006:35 art. 10] «las personas de nacionalidad española, su cónyuge no separado legalmente e hijos menores de edad que tuviesen su residencia habitual en el extranjero, por su condición de»
    «Cuando las personas a que se refiere no sean funcionarios públicos en activo o titulares de cargo o empleo oficial y tuvieran su residencia habitual en el extranjero con anterioridad a la adquisición de cualquiera de las condiciones enumeradas en aquél.» -/
def officialAbroad (spanishNational postAbroad serving livedAbroadBefore : Bool) : Bool := spanishNational && postAbroad && (serving || !livedAbroadBefore)

/-- A Spanish national who proves his new residence in a tax haven stays a taxpayer in the period of the move and the four after it. `periodsSince`: 0 for the period of the move.
    [L:2006:35 art. 8] «No perderán la condición de contribuyentes por este impuesto las personas físicas de nacionalidad española que acrediten su nueva residencia fiscal en un país o territorio considerado como paraíso fiscal. Esta regla se aplicará en el período impositivo en que se efectúe el cambio de
    residencia y durante los cuatro períodos impositivos siguientes.» -/
def heldByNationality (spanishNational taxHaven : Bool) (periodsSince : Nat) : Bool := spanishNational && taxHaven && decide (periodsSince ≤ 4)

inductive Tax where
  | personalIncomeTax
  | nonResidentTax
  deriving DecidableEq, Repr

/-- The two taxes shut each other out.
    [L:2006:35 art. 8] «Las personas físicas que tengan su residencia habitual en territorio español.»
    [RDLEG:2004:5 art. 5] «Las personas físicas y entidades no residentes en territorio español conforme al artículo 6 que obtengan rentas en él, salvo que sean contribuyentes por el Impuesto sobre la Renta de las Personas Físicas.» -/
def taxOf (resident official held : Bool) : Tax := if resident || official || held then .personalIncomeTax else .nonResidentTax

/-- FINDING: the citizen and the foreigner who leave Spain for the same tax haven are treated apart: the foreigner is free from the next year, the citizen only after four years more. -/
theorem nationality_holds_five_periods :
    taxOf false false (heldByNationality true true 4) = .personalIncomeTax ∧ taxOf false false (heldByNationality true true 5) = .nonResidentTax ∧
    taxOf false false (heldByNationality false true 1) = .nonResidentTax := by decide

/-! ## Income without a permanent establishment -/

/-- Where the taxpayer lives. -/
inductive Home where
  /-- Another state of the Union. -/
  | europeanUnion
  /-- Another state of the European Economic Area, with or without effective exchange of tax information. -/
  | economicArea (exchange : Bool)
  | elsewhere
  deriving DecidableEq, Repr

/-- Whether the rules for residents of the Union hold. -/
def Home.favoured : Home → Bool
  | .europeanUnion => true
  | .economicArea e => e
  | .elsewhere => false

inductive Income where
  /-- Rents, fees, wages and all without a rate of its own; imputed income of a home. -/
  | general
  | dividend
  | interest
  | gainOnTransfer
  | seasonalWork
  deriving DecidableEq, Repr

/-- Rate, in basis points. Pensions have a scale: `pensionScale`.
    [RDLEG:2004:5 art. 25] «Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes residentes en otro Estado miembro de la Unión Europea o del Espacio Económico Europeo con el que exista un efectivo intercambio de información tributaria»
    «El 19 por ciento cuando se trate de: 1.º Dividendos y otros rendimientos derivados de la participación en los fondos propios de una entidad. 2.º Intereses y otros rendimientos obtenidos por la cesión a terceros de capitales propios. 3.º Ganancias patrimoniales que se pongan de manifiesto con ocasión de
    transmisiones de elementos patrimoniales.» «en virtud de un contrato de duración determinada para trabajadores extranjeros de temporada, de acuerdo con lo establecido en la normativa laboral, se gravarán al tipo del 2 por ciento» -/
def rate (home : Home) : Income → BasisPoints
  | .general => if home.favoured then 1900 else 2400
  | .dividend | .interest | .gainOnTransfer => 1900
  | .seasonalWork => 200

/-- [RDLEG:2004:5 art. 24] «estará constituida por su importe íntegro» «Cuando se trate de contribuyentes residentes en otro Estado miembro de la Unión Europea»
    «siempre que el contribuyente acredite que están relacionados directamente con los rendimientos obtenidos en España y que tienen un vínculo económico directo e indisociable con la actividad realizada en España»
    `provedCosts`: costs with that link that the income tax of residents would allow. -/
def base (home : Home) (gross provedCosts : NatCents) : NatCents := if home.favoured then gross - provedCosts else gross

def tax (home : Home) (kind : Income) (gross provedCosts : NatCents) : NatCents := applyBpsHalfUp (base home gross provedCosts) (rate home kind)

/-- Two owners let the same flat for 10,000 euros a year with 8,000 of costs: one lives in the Union and pays 380. FINDING: the other lives outside and pays 2,400, more than the 2,000 that the flat leaves him, because he may deduct no cost at all. -/
theorem tax_above_the_profit :
    tax .europeanUnion .general (euros 10000) (euros 8000) = euros 380 ∧ tax .elsewhere .general (euros 10000) (euros 8000) = euros 2400 ∧
    euros 10000 - euros 8000 < tax .elsewhere .general (euros 10000) (euros 8000) := by decide

/-- To live in the Union is never worse. -/
theorem union_never_dearer (k : Income) (g c : NatCents) : tax .europeanUnion k g c ≤ tax .elsewhere k g c := by
  cases k <;> simp only [tax, base, rate, Home.favoured, applyBpsHalfUp, ite_true, Bool.false_eq_true, ite_false, NatCents] at * <;> omega

/-- Pensions of a year.
    [RDLEG:2004:5 art. 25] «Las pensiones y demás prestaciones similares percibidas por personas físicas no residentes en territorio español, cualquiera que sea la persona que haya generado el derecho a su percepción» «0 | 0 | 12.000 | 8 // 12.000 | 960 | 6.700 | 30 // 18.700 | 2.970 | En adelante | 40» -/
def pensionScale : ProgressiveSchedule := ⟨800, [⟨euros 12000, euros 960, 3000⟩, ⟨euros 18700, euros 2970, 4000⟩]⟩

theorem pension_scale_exact : pensionScale.IsExact 4000 := by
  unfold ProgressiveSchedule.IsExact pensionScale; simp [BracketsExact, euros]

/-- The scale has no minimum free of tax: a pension of 8,000 euros bears 640, one of 30,000 bears 7,490. -/
theorem pensions : pensionScale.eval (euros 8000) = euros 640 ∧ pensionScale.eval (euros 30000) = euros 7490 := by decide

/-- Each income is taxed apart, when it becomes due, and a loss lowers nothing else.
    [RDLEG:2004:5 art. 15] «tributarán de forma separada por cada devengo total o parcial de renta sometida a gravamen, sin que sea posible compensación alguna entre aquéllas»
    [RDLEG:2004:5 art. 27] «Tratándose de rendimientos, cuando resulten exigibles o en la fecha del cobro si ésta fuera anterior.» «Tratándose de ganancias patrimoniales, cuando tenga lugar la alteración patrimonial.»
    «Tratándose de rentas imputadas correspondientes a los bienes inmuebles urbanos, el 31 de diciembre de cada año.» -/
def taxOnGains (home : Home) (results : List Int) : NatCents := (results.map fun r => tax home .gainOnTransfer r.toNat 0).sum

/-- FINDING: who sells two flats, one with a gain of 50,000 euros and one with a loss of 50,000, has gained nothing and owes 9,500 euros, wherever he lives. A resident would set one against the other. -/
theorem losses_are_lost (h : Home) : taxOnGains h [5000000, -5000000] = euros 9500 := by
  cases h with
  | economicArea e => cases e <;> decide
  | _ => decide

/-! ## Income from Spain, and what is exempt -/

/-- Where a thing or a payer is.
    [RDLEG:2004:5 art. 13] «Cuando deriven, directa o indirectamente, de una actividad personal desarrollada en territorio español.» «Los rendimientos derivados, directa o indirectamente, de bienes inmuebles situados en territorio español o de derechos relativos a éstos.»
    «Cuando se deriven de valores emitidos por personas o entidades residentes en territorio español.» «Las ganancias patrimoniales derivadas de derechos o participaciones en una entidad, residente o no, cuyo activo esté constituido principalmente, de forma directa o indirecta, por bienes inmuebles situados en
    territorio español.» «cuando deriven de un empleo prestado en territorio español o cuando se satisfagan por una persona o entidad residente en territorio español»
    [RDLEG:2004:5 art. 12] «No estarán sujetas a este impuesto las rentas que se encuentren sujetas al Impuesto sobre Sucesiones y Donaciones.» -/
inductive Source where
  | workDoneInSpain
  /-- Immovable, or a right on it; or a gain on a company, resident or not, whose assets are mainly Spanish immovables. -/
  | spanishImmovable
  | companyOfSpanishImmovables
  /-- Dividend, interest, or gain on securities of a resident issuer. -/
  | residentIssuer
  /-- Pension. -/
  | pension (earnedInSpain paidFromSpain : Bool)
  | inheritanceOrGift
  /-- None of the cases of the law. -/
  | other
  deriving DecidableEq, Repr

def Source.taxable : Source → Bool
  | .pension e p => e || p
  | .inheritanceOrGift | .other => false
  | _ => true

/-- The stake in a company sold by a natural person. -/
structure Sale where
  mainlySpanishImmovables : Bool
  /-- Largest share held, directly or not, at any time in the twelve months before the sale, in basis points. -/
  largestShare : BasisPoints
  deriving DecidableEq, Repr

inductive Holding where
  | publicDebt
  | bankAccountOfNonResident
  /-- Other loans and bonds. -/
  | loan
  /-- Gain on shares not on a Spanish official market. -/
  | shares (s : Sale)
  /-- Gain on shares sold on a Spanish official secondary market. -/
  | sharesOnOfficialMarket (s : Sale) (treatyWithInformation : Bool)
  | dividend
  | immovable
  deriving DecidableEq, Repr

/-- Exemption for a natural person without permanent establishment. `throughTaxHaven`: the income is obtained through a tax haven.
    [RDLEG:2004:5 art. 14] «Los intereses y demás rendimientos obtenidos por la cesión a terceros de capitales propios» «así como las ganancias patrimoniales derivadas de bienes muebles obtenidos sin mediación de establecimiento permanente, por residentes en otro Estado miembro de la Unión Europea»
    «Lo dispuesto en los párrafos anteriores no resultará de aplicación a las ganancias patrimoniales derivadas de la transmisión de acciones, participaciones u otros derechos en una entidad en los siguientes casos: 1. Que el activo de la entidad consista principalmente, directa o indirectamente, en bienes
    inmuebles situados en territorio español.» «durante el periodo de 12 meses precedente a la transmisión, el contribuyente haya participado, directa o indirectamente, en al menos el 25 por ciento del capital o patrimonio de la entidad»
    «Los rendimientos derivados de la Deuda Pública, obtenidos sin mediación de establecimiento permanente en España.» «Los rendimientos de las cuentas de no residentes»
    «realizados en alguno de los mercados secundarios oficiales de valores españoles» «que sean residentes en un Estado que tenga suscrito con España un convenio para evitar la doble imposición con cláusula de intercambio de información»
    «En ningún caso será de aplicación lo dispuesto en las letras c), i) y j) del apartado anterior a los rendimientos y ganancias patrimoniales obtenidos a través de los países o territorios que tengan la consideración de paraíso fiscal.» -/
def exempt (home : Home) (throughTaxHaven : Bool) : Holding → Bool
  | .publicDebt | .bankAccountOfNonResident => true
  | .loan => home.favoured && !throughTaxHaven
  | .shares s => home.favoured && !throughTaxHaven && !s.mainlySpanishImmovables && decide (s.largestShare < 2500)
  | .sharesOnOfficialMarket s treaty => !throughTaxHaven && (treaty || (home.favoured && !s.mainlySpanishImmovables && decide (s.largestShare < 2500)))
  | .dividend | .immovable => false

/-- A stake of a quarter in the last year ends the exemption, even if it was sold down before; on the official market of a treaty state it does not matter. -/
theorem quarter_of_the_company :
    exempt .europeanUnion false (.shares ⟨false, 2499⟩) = true ∧ exempt .europeanUnion false (.shares ⟨false, 2500⟩) = false ∧
    exempt .elsewhere false (.sharesOnOfficialMarket ⟨false, 6000⟩ true) = true := by decide

/-- Interest and dividends bear the same rate, yet only the dividend of a natural person from the Union is taxed. -/
theorem interest_free_dividend_taxed : exempt .europeanUnion false .loan = true ∧ exempt .europeanUnion false .dividend = false ∧ rate .europeanUnion .interest = rate .europeanUnion .dividend := by decide

/-- Profits paid by a Spanish subsidiary to its parent in the Union (or in a state of the Area with exchange of information): at least 5 per cent, held for a year, which may be completed afterwards. `conditions`: form and taxation of both, not paid on liquidation.
    [RDLEG:2004:5 art. 14] «Tendrá la consideración de sociedad matriz aquella entidad que posea en el capital de otra sociedad una participación directa o indirecta de, al menos, el 5 por ciento.»
    «deberá haberse mantenido de forma ininterrumpida durante el año anterior al día en que sea exigible el beneficio que se distribuya o, en su defecto, que se mantenga durante el tiempo que sea necesario para completar un año» «la cuota tributaria ingresada será devuelta una vez cumplido dicho plazo»
    «Tampoco será de aplicación lo previsto en la letra h) del apartado anterior cuando la sociedad matriz tenga su residencia fiscal, o el establecimiento permanente esté situado, en un país o territorio que tenga la consideración de paraíso fiscal.» -/
def parentExempt (home : Home) (inTaxHaven conditions : Bool) (share : BasisPoints) (heldSince : Date) (heldUntil : Date) : Bool :=
  home.favoured && !inTaxHaven && conditions && decide (500 ≤ share) && decide (heldSince.addYears 1 ≤ heldUntil)

/-! ## Sale of real estate -/

/-- What the buyer must withhold: 3 per cent of the price, not of the gain. Nothing if the seller proves by certificate that he is subject to the tax of residents, or if the thing is put into the capital of a resident company.
    [RDLEG:2004:5 art. 25] «el adquirente estará obligado a retener e ingresar el 3 por ciento, o a efectuar el ingreso a cuenta correspondiente, de la contraprestación acordada, en concepto de pago a cuenta del impuesto correspondiente a aquéllos»
    «No procederá el ingreso a cuenta a que se refiere este apartado en los casos de aportación de bienes inmuebles, en la constitución o aumento de capitales de sociedades residentes en territorio español.»
    [RD:2004:1776 art. 14] «Cuando el transmitente acredite su sujeción al Impuesto sobre la Renta de las Personas Físicas o al Impuesto sobre Sociedades mediante certificación expedida por el órgano competente de la Administración tributaria.» -/
def withheld (price : NatCents) (certificateOfResidence contributedToCapital : Bool) : NatCents := if certificateOfResidence || contributedToCapital then 0 else applyBpsHalfUp price 300

/-- What the seller still owes (positive) or gets back (negative).
    [RD:2004:1776 art. 14] «compensando en la cuota el importe retenido o ingresado a cuenta por el adquirente» «a la devolución al contribuyente del exceso retenido o ingresado a cuenta»
    [RDLEG:2004:5 art. 26] «Las retenciones e ingresos a cuenta que se hubieran practicado sobre las rentas del contribuyente.» -/
def balance (home : Home) (gain : Int) (heldBack : NatCents) : Int := (tax home .gainOnTransfer gain.toNat 0 : Int) - heldBack

/-- A flat sold for 200,000: 6,000 are withheld. With a gain of 50,000 he owes 3,500 more; with a loss all comes back. -/
theorem sale_of_a_flat :
    withheld (euros 200000) false false = euros 6000 ∧ balance .elsewhere 5000000 (euros 6000) = 350000 ∧ balance .elsewhere (-1000000) (euros 6000) = -600000 := by decide

/-- If the buyer did not pay in what he should have withheld, the thing he bought answers for the smaller of that sum and the seller's tax. The registrar notes the charge in the margin of the entry.
    [RDLEG:2004:5 art. 25] «los bienes transmitidos quedarán afectos al pago del importe que resulte menor entre dicha retención o ingreso a cuenta y el impuesto correspondiente»
    [RD:2004:1776 art. 14] «el registrador de la propiedad así lo hará constar por nota al margen de la inscripción respectiva, señalando la cantidad de que responda la finca» -/
def chargeOnTheThing (shouldHaveWithheld sellersTax : NatCents) (paidIn : Bool) : NatCents := if paidIn then 0 else min shouldHaveWithheld sellersTax

/-- A buyer who withheld nothing from a seller at a loss does not risk the house, but may still be fined and owes what he should have withheld. -/
theorem no_charge_without_gain (w : NatCents) : chargeOnTheThing w 0 false = 0 := by simp [chargeOnTheThing]

/-- Joint liability for the tax of a person abroad without establishment: who paid him, or keeps or manages his goods, such as the agent of his flat. Not where there is a duty to withhold, which has its own liability, nor for who only passes the money on.
    [RDLEG:2004:5 art. 9] «el pagador de los rendimientos devengados sin mediación de establecimiento permanente por los contribuyentes o el depositario o gestor de los bienes o derechos de los contribuyentes no afectos a un establecimiento permanente» «Esta responsabilidad no existirá cuando resulte de aplicación la obligación de retener e ingresar a cuenta»
    «No se entenderá que una persona o entidad satisface un rendimiento cuando se limite a efectuar una simple mediación de pago.» -/
def answersWithHim (paidHim keepsOrManagesHisGoods withholdingDuty onlyPassedMoneyOn : Bool) : Bool :=
  !withholdingDuty && ((paidHim && !onlyPassedMoneyOn) || keepsOrManagesHisGoods)

/-- A private tenant, who withholds nothing, answers for the income tax of a landlord abroad on the rent he pays. -/
theorem private_tenant_answers : answersWithHim true false false false = true := by decide

/-- Duty to name a representative in Spain before the return is due, for who lives outside the Union. `establishment`: with one, or with income of the kinds in arts. 24.2 and 38. `noExchangeOfInformation`: lives in a place without real exchange of tax information and has goods in Spain, other than listed securities.
    [RDLEG:2004:5 art. 10] «Los contribuyentes por este Impuesto que no sean residentes en otro Estado miembro de la Unión Europea estarán obligados a nombrar, antes del fin del plazo de declaración de la renta obtenida en España, una persona física o jurídica con residencia en España»
    «cuando, debido a la cuantía y características de la renta obtenida o a la posesión de un bien inmueble en territorio español, así lo requiera la Administración Tributaria» «excluidos los valores negociados en mercados secundarios oficiales» -/
def mustNameRepresentative (inUnion establishment requiredByAdministration noExchangeOfInformation : Bool) : Bool :=
  !inUnion && (establishment || requiredByAdministration || noExchangeOfInformation)

/-- Fine for not doing it. [RDLEG:2004:5 art. 10] «multa pecuniaria fija de 2.000 euros» «dicha multa ascenderá a 6.000 euros» -/
def fineWithoutRepresentative (noExchangeOfInformation : Bool) : NatCents := if noExchangeOfInformation then euros 6000 else euros 2000

/-- A person outside the Union with a flat in Spain needs no representative until the administration asks for one. -/
theorem flat_owner_waits_for_request : mustNameRepresentative false false false false = false ∧ mustNameRepresentative false false true false = true := by decide

/-- Last day for the buyer to pay in, and for the seller to declare: a month from the transfer, then three months from the end of that term. The rules for a last day that is no working day are not applied here.
    [RD:2004:1776 art. 14] «en el plazo de un mes a partir de la fecha de la transmisión» «en el plazo de tres meses contados a partir del término del plazo establecido para el ingreso de la retención» -/
def buyerDeadline (transfer : Date) : Date := transfer.addMonths 1
def sellerDeadline (transfer : Date) : Date := (buyerDeadline transfer).addMonths 3

/-- FINDING: two terms in a row lose a day where one of four months would not: for a sale on 31 January 2027 the seller has until 28 May, and four months from the sale would end on 31 May. On my reading, that the second term counts from the last day of the first. -/
theorem two_terms_are_shorter : sellerDeadline ⟨2027, 1, 31⟩ = ⟨2027, 5, 28⟩ ∧ (⟨2027, 1, 31⟩ : Date).addMonths 4 = ⟨2027, 5, 31⟩ := by decide

/-- Gain on a former main home in Spain, free as far as the price goes into a new main home. Only for residents of the Union, and of the Area with exchange of information. The buyer must still withhold; a new home bought before the day for the return is taken into account in it, otherwise the tax comes back later.
    [RDLEG:2004:5 art. da-7] «por la transmisión de la que haya sido su vivienda habitual en España, siempre que el importe total obtenido por la transmisión se reinvierta en la adquisición de una nueva vivienda habitual» «únicamente se excluirá de tributación la parte proporcional de la ganancia patrimonial
    obtenida que corresponda a la cantidad reinvertida» «También resultarán de aplicación la obligación de retención prevista en el apartado 2 del artículo 25» «No obstante lo anterior, cuando la reinversión se haya producido con anterioridad a la fecha en la que se deba presentar la mencionada declaración, la reinversión, total o parcial, podrá tenerse en cuenta» -/
def exemptByReinvestment (home : Home) (gain price reinvested : NatCents) : NatCents := if home.favoured ∧ 0 < price then gain * min reinvested price / price else 0

theorem reinvestment (g p : NatCents) (h : 0 < p) : exemptByReinvestment .europeanUnion g p p = g ∧ exemptByReinvestment .elsewhere g p p = 0 := by
  simp [exemptByReinvestment, Home.favoured, h]

/-! ## Withholding and return -/

/-- Who pays income to a non-resident withholds the whole tax, without regard to costs; then no return is due. A natural person who does not pay in the course of a business withholds nothing (save when he buys real estate), and the non-resident must file.
    [RDLEG:2004:5 art. 31] «Las entidades, incluidas las entidades en régimen de atribución, residentes en territorio español.» «Las personas físicas residentes en territorio español que realicen actividades económicas, respecto de las rentas que satisfagan o abonen en el ejercicio de aquéllas.»
    «sin tener en consideración lo dispuesto en los artículos 24.2, 24.6, 26 y 44» «Las rentas que estén exentas en virtud de lo dispuesto en el artículo 14 o en un convenio para evitar la doble imposición que resulte aplicable» «cuando se acredite el pago del impuesto o la procedencia de exención»
    [RDLEG:2004:5 art. 28] «No se exigirá a los contribuyentes por este impuesto la presentación de la declaración correspondiente a las rentas respecto de las que se hubiese practicado la retención» -/
def withholding (payerIsCompanyOrBusiness exemptOrPaid : Bool) (home : Home) (k : Income) (gross : NatCents) : NatCents :=
  if payerIsCompanyOrBusiness && !exemptOrPaid then applyBpsHalfUp gross (rate home k) else 0

/-- A landlord from the Union let to a company: 1,900 are kept from 10,000 of rent, but with 8,000 of costs he owes 380. Only a return brings the rest back. -/
theorem costs_only_by_return :
    withholding true false .europeanUnion .general (euros 10000) = euros 1900 ∧ withholding true false .europeanUnion .general (euros 10000) - tax .europeanUnion .general (euros 10000) (euros 8000) = euros 1520 := by decide

/-! ## Permanent establishment -/

/-- Where goods or people work for him in Spain. A building site counts only beyond six months.
    [RDLEG:2004:5 art. 13] «cuando por cualquier título disponga en éste, de forma continuada o habitual, de instalaciones o lugares de trabajo de cualquier índole, en los que realice toda o parte de su actividad, o actúe en él por medio de un agente autorizado para contratar, en nombre y por cuenta del
    contribuyente, que ejerza con habitualidad dichos poderes» «las obras de construcción, instalación o montaje cuya duración exceda de seis meses» -/
inductive Presence where
  | fixedPlace
  | agentWhoHabituallyContracts
  | buildingSite (start finish : Date)
  | none
  deriving DecidableEq, Repr

def Presence.permanentEstablishment : Presence → Bool
  | .fixedPlace | .agentWhoHabituallyContracts => true
  | .buildingSite s f => decide (s.addMonths 6 < f)
  | .none => false

/-- Extra tax on what an establishment of a foreign company sends abroad: 19 per cent, unless the company is resident in another state of the Union that is no tax haven, or in a treaty state that treats Spain alike.
    [RDLEG:2004:5 art. 19] «será exigible una imposición complementaria, al tipo de gravamen del 19 por ciento, sobre las cuantías transferidas con cargo a las rentas del establecimiento permanente» «salvo que se trate de un país o territorio considerado como paraíso fiscal»
    «en un Estado que haya suscrito con España un convenio para evitar la doble imposición, en el que no se establezca expresamente otra cosa, siempre que exista un tratamiento recíproco» -/
def branchTax (unionNotTaxHaven treatyWithReciprocity : Bool) (sentAbroad : NatCents) : NatCents := if unionNotTaxHaven || treatyWithReciprocity then 0 else applyBpsHalfUp sentAbroad 1900

/-! ## Special charge on real estate of companies in tax havens -/

structure Owner where
  companyInTaxHaven : Bool
  /-- Foreign state, public institution or international organisation; a company with a real business in Spain beyond holding or letting the thing; a listed company. -/
  excepted : Bool
  deriving DecidableEq, Repr

/-- 3 per cent each year of the cadastral value, on 31 December, to be paid in January.
    [RDLEG:2004:5 art. 40] «Las entidades residentes en un país o territorio que tenga la consideración de paraíso fiscal, que sean propietarias o posean en España, por cualquier título, bienes inmuebles o derechos reales de goce o disfrute sobre éstos, estarán sujetas al impuesto mediante un gravamen especial.»
    [RDLEG:2004:5 art. 41] «estará constituida por el valor catastral de los bienes inmuebles» «se utilizará el valor determinado con arreglo a las disposiciones aplicables a efectos del Impuesto sobre el Patrimonio»
    [RDLEG:2004:5 art. 42] «explotaciones económicas diferenciables de la simple tenencia o arrendamiento del inmueble» «Las sociedades que coticen en mercados secundarios de valores oficialmente reconocidos.» [RDLEG:2004:5 art. 43] «El tipo del gravamen especial será del 3 por ciento.»
    [RDLEG:2004:5 art. 44] «tendrá la consideración de gasto deducible»
    [RDLEG:2004:5 art. 45] «se devengará a 31 de diciembre de cada año y deberá declararse e ingresarse en el mes de enero siguiente al devengo» «los bienes transmitidos quedarán afectos al pago del importe de dicho gravamen especial»
    The last words hold when such an entity sells: the buyer takes the immovable with the charge of the unpaid levy. -/
def specialCharge (o : Owner) (cadastral : Option NatCents) (wealthTaxValue : NatCents) : NatCents :=
  if o.companyInTaxHaven && !o.excepted then applyBpsHalfUp (cadastral.getD wealthTaxValue) 300 else 0

/-! ## Choice of a resident of the Union -/

/-- He may ask to be taxed as a resident would be, at the average rate on his world income, if at least 75 per cent of all his income is work or business income from Spain, or if his Spanish income is under 90 per cent of the personal and family minimum and his foreign income is under that minimum. In both cases the
    Spanish income must have borne the tax of non-residents.
    [RDLEG:2004:5 art. 46] «como mínimo, el 75 por ciento de la totalidad de su renta siempre que tales rentas hayan tributado efectivamente durante el período» «haya sido inferior al 90 por ciento del mínimo personal y familiar que le hubiese correspondido»
    «que la renta obtenida fuera de España haya sido, asimismo, inferior a dicho mínimo» «no será aplicable en ningún caso a los contribuyentes residentes en países o territorios calificados reglamentariamente como paraísos fiscales»
    [RD:2004:1776 art. 21] «Las rentas se computarán por sus importes netos» -/
def mayChooseResidentsTax (home : Home) (taxHaven taxed : Bool) (spanishWorkAndBusiness spanish foreign minimum : NatCents) : Bool :=
  home.favoured && !taxHaven && taxed && (decide (75 * (spanish + foreign) ≤ 100 * spanishWorkAndBusiness) || (decide (100 * spanish < 90 * minimum) && decide (foreign < minimum)))

/-- Tax under the choice; `averageRateBps` is the average rate on the world income, with two decimals.
    [RDLEG:2004:5 art. 46] «El tipo medio de gravamen se expresará con dos decimales.» «aplicar el tipo medio de gravamen a la parte de base liquidable» -/
def chosenTax (averageRateBps : BasisPoints) (spanishBase : NatCents) : NatCents := applyBpsHalfUp spanishBase averageRateBps

/-- A cross-border worker with exactly three quarters of his income from Spain may choose; with rents only, whatever their share, he may not, unless he is poor. -/
theorem rents_do_not_count :
    mayChooseResidentsTax .europeanUnion false true (euros 15000) (euros 15000) (euros 5000) (euros 5550) = true ∧
    mayChooseResidentsTax .europeanUnion false true 0 (euros 20000) 0 (euros 5550) = false ∧ mayChooseResidentsTax .europeanUnion false true 0 (euros 4994) 0 (euros 5550) = true := by decide

/-! ## Special regime for people who move to Spain -/

/-- Why he moved. -/
inductive Move where
  /-- Employment, a posting, or remote work by computer only for an employer. Professional sportsmen are shut out. -/
  | employment (professionalSportsman : Bool)
  | companyAdministrator
  | entrepreneurialActivity
  | highlyQualifiedProfessional
  | other
  deriving DecidableEq, Repr

/-- [L:2006:35 art. 93] «Que no hayan sido residentes en España durante los cinco períodos impositivos anteriores a aquél en el que se produzca su desplazamiento a territorio español.» «con excepción de la relación laboral especial de los deportistas profesionales»
    «la actividad laboral se preste a distancia, mediante el uso exclusivo de medios y sistemas informáticos, telemáticos y de telecomunicación» -/
def Move.qualifies : Move → Bool
  | .employment sportsman => !sportsman
  | .other => false
  | _ => true

/-- Whether the regime may be chosen and still runs: the period of the change and the five after it. `periodsSince`: 0 for the period of the change.
    [L:2006:35 art. 93] «durante el período impositivo en que se efectúe el cambio de residencia y durante los cinco períodos impositivos siguientes» -/
def specialRegime (m : Move) (lastPeriodsNotResident periodsSince : Nat) : Bool := m.qualifies && decide (5 ≤ lastPeriodsNotResident) && decide (periodsSince ≤ 5)

/-- Spouse, or the other parent, and children under twenty-five or disabled may join if they have not been resident for five periods either and earn together less than he does.
    [L:2006:35 art. 93] «sus hijos, menores de veinticinco años o cualquiera que sea su edad en caso de discapacidad» «sea inferior a la base liquidable del contribuyente a que se refiere el apartado 1 anterior» «siempre que no hubiera finalizado el primer período impositivo en el que a este le resulte de aplicación
    el régimen especial» -/
def familyMayJoin (movedWithinHisFirstPeriod : Bool) (notResidentPeriods : Nat) (theirBases hisBase : NatCents) : Bool := movedWithinHisFirstPeriod && decide (5 ≤ notResidentPeriods) && decide (theirBases < hisBase)

/-- Work and other income: 24 per cent up to 600,000 euros, 47 above, on the gross sum, without set-off. All his income from work, wherever done, counts as Spanish. Dividends, interest and gains follow the savings scale.
    [L:2006:35 art. 93] «Hasta 600.000 euros. | 24 // Desde 600.000,01 euros en adelante. | 47» «los rendimientos del trabajo obtenidos por el contribuyente durante la aplicación del régimen especial se entenderán obtenidos en territorio español» «sin que sea posible compensación alguna entre aquellas»
    «quedará sujeto por obligación real en el Impuesto sobre el Patrimonio»
    «0 | 0 | 6.000 | 19 // 6.000,00 | 1.140 | 44.000 | 21 // 50.000,00 | 10.380 | 150.000 | 23 // 200.000,00 | 44.880 | 100.000 | 27 // 300.000,00 | 71.880 | En adelante | 30» -/
def specialScale : ProgressiveSchedule := ⟨2400, [⟨euros 600000, euros 144000, 4700⟩]⟩

def specialTax (workAndOther savings : NatCents) : NatCents := specialScale.eval workAndOther + savingsScaleAbroad.eval savings

theorem special_scale_exact : specialScale.IsExact 4700 := by
  unfold ProgressiveSchedule.IsExact specialScale; simp [BracketsExact, euros]

/-- A wage of 100,000 bears 24,000; there is no minimum, so a wage of 15,000 bears 3,600. -/
theorem special_regime_examples :
    specialTax (euros 100000) 0 = euros 24000 ∧ specialTax (euros 15000) 0 = euros 3600 ∧ specialTax (euros 700000) (euros 6000) = euros 192140 := by decide

/-- Six periods in all, and a year of residence in the five before shuts the door. -/
theorem six_periods : specialRegime (.employment false) 5 5 = true ∧ specialRegime (.employment false) 5 6 = false ∧ specialRegime (.employment false) 4 0 = false := by decide

end SpanishLaw.Tax.NonResidentTax
