import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days
import SpanishLaw.Business.Leasing

/-!
# Loan and share platforms (crowdfunding): what the Spanish acts themselves say

Licence, register, national platforms, powers of the securities commission (*CNMV*), penalties beside the fine, the change of 10 November 2022, and the limits for small investors that ended that day.
Information sheets, their liability, the fines and the grouping of investors after the financing are in `Business/SecuritiesOffers`; the line between harmonised and national platforms is in `Business/Leasing`.

COVERS L:2015:5 46-49, 53-56
COVERS L:2022:18 14, dt-4, dd-unica, df-8
LEFT OUT L:2015:5 49: powers to ask for information, to inspect and to warn the public
LEFT OUT L:2015:5 50: cooperation of the Banco de España with the commission
LEFT OUT L:2015:5 53: the list of articles of the EU regulation
LEFT OUT L:2022:18 df-8: the start of electronic invoicing
The rules of today on limits, tests, warnings, time to reflect and conflicts of interest are only in Regulation (EU) 2020/1503, which is not among the texts: `none`.
-/

namespace SpanishLaw.Business.Crowdfunding

open SpanishLaw.Core
open SpanishLaw.Business.Leasing (Platform platformFor)

/-! ## Which law, by date -/

inductive Regime where
  /-- Title V of the act of 2015 as first made. -/
  | former
  /-- EU regulation, with the new title V. -/
  | european
  deriving DecidableEq, Repr

/-- [L:2022:18 art. 14] «queda derogado con efectos desde el 10 de noviembre de 2022.» [L:2022:18 art. dd-unica] «con excepción del título V de la Ley 5/2015, de 27 de abril, de fomento de la financiación empresarial, que quedará derogado con efectos desde el 10 de noviembre de 2022.» No transitional rule speaks of investments already made. READING: an investment is judged by the rules of the day on which it was agreed. -/
def regimeOn (d : Date) : Regime := if d < ⟨2022, 11, 10⟩ then .former else .european

/-! ## Licence and register -/

/-- Whether the platform must ask the commission for a licence. [L:2015:5 art. 47] «y que no haya sido previamente autorizada para prestar servicios de financiación participativa en otro Estado miembro de la Unión Europea solicitará a la CNMV autorización para operar como proveedor de servicios de financiación participativa.» A national platform asks here in any case, READING: the exception is for services under the regulation, and article 55 wants a declaration in its application; see `NationalPlatform`. -/
def needsSpanishLicence (p : Platform) (licensedInOtherMemberState : Bool) : Bool :=
  match p with
  | .harmonised => !licensedInOtherMemberState
  | .national => true

/-- When it is put into the public register. [L:2015:5 art. 48] «La inscripción se practicará una vez otorgada la preceptiva autorización y tras su constitución e inscripción en el registro público que corresponda según su naturaleza.» The register shows name, website, seat, directors and holders of a significant share. -/
def entryMade (licensed founded inCompanyRegister : Bool) : Bool := licensed && founded && inCompanyRegister

/-- What a national platform does and says. It is outside the regulation because the promoters are consumers, or because each offer is above five million euros. -/
structure NationalPlatform where
  consumerPromoters : Bool
  offersAboveFiveMillion : Bool
  /-- Other projects are on it too. -/
  otherProjects : Bool
  /-- Its application said that it submits to these rules. -/
  declaredInApplication : Bool
  worksAcrossBorders : Bool
  toldClientsNoCrossBorder : Bool
  deriving DecidableEq, Repr

/-- Whether it keeps article 55. READING: the text puts the two kinds as alternatives, each exclusive, so one platform cannot have both.
[L:2015:5 art. 55] «Estas entidades prestarán exclusivamente los servicios recogidos en el artículo 1.2.a) o intermediarán exclusivamente ofertas de financiación participativa previstas en el artículo 1.2.c)» «En su solicitud de autorización deberán manifestar expresamente su intención de someterse al régimen jurídico previsto en este artículo.» «No podrán prestar servicios de financiación participativa de forma transfronteriza» «Informarán a sus clientes de que no están autorizadas a prestar sus servicios de financiación participativa de forma transfronteriza.» -/
def NationalPlatform.lawful (p : NationalPlatform) : Bool :=
  (p.consumerPromoters != p.offersAboveFiveMillion) && !p.otherProjects && p.declaredInApplication && !p.worksAcrossBorders && p.toldClientsNoCrossBorder

/-- The substantive rules for such a platform: the same regulation, by order of Spanish law, and the same penalties. [L:2015:5 art. 55] «se someterán íntegramente al régimen jurídico establecido en el Reglamento (UE) 2020/1503 del Parlamento Europeo y del Consejo, de 7 de octubre de 2020 y en esta ley.» «les resultará de aplicación el régimen sancionador previsto en los artículos 53 y 54.» -/
def followsRegulation (_ : Platform) : Bool := true

/-! ## The platforms licensed under the old act -/

/-- What an old platform handed in to go on after 10 November 2022. -/
structure Continuation where
  /-- Receipt of the papers by the commission. -/
  receipt : Date
  /-- Objection, and the day on which the papers that answer it were handed in; `some none`: never answered. -/
  objection : Option (Option Date)
  deriving DecidableEq, Repr

/-- Last day of the two months after which silence counts as the licence: they run from the receipt; after an objection they begin again with the answer. A term of administrative procedure. `none`: no licence by silence.
[L:2022:18 art. dt-4] «Si transcurridos dos meses desde el acuse de recibo de la documentación por la CNMV esta no comunica objeción alguna a la entidad, se entenderá concedida la autorización por el procedimiento simplificado» «En caso de que se comunique una objeción por la CNMV, el plazo de dos meses anteriormente referido volverá a contar desde que se presentó la documentación necesaria para solventar la objeción.» -/
def Continuation.licensedAfter (p : Place) (c : Continuation) : Option Date :=
  match c.objection with
  | none => some (adminExpiry p c.receipt (.months 2))
  | some none => none
  | some (some answered) => some (adminExpiry p answered (.months 2))

/-! ## Powers of the commission -/

inductive Trouble where
  /-- Founded suspicion that the regulation was broken. -/
  | suspectedBreach
  /-- A breach was found. -/
  | breachFound
  /-- Founded suspicion that it is going to be broken. -/
  | breachAhead
  /-- The state of the provider makes its services harmful to investors. -/
  | providerUnsound
  deriving DecidableEq, Repr

/-- What the commission can do to an offer: suspend it, or forbid it. [L:2015:5 art. 49] «Suspender una oferta de financiación participativa por un período máximo de diez días hábiles consecutivos, cada vez que existan sospechas fundadas de que se ha infringido» «Prohibir una oferta de financiación participativa si se descubre una infracción» «o si se tienen sospechas fundadas de que se va a infringir.» -/
def offerMayBeForbidden : Trouble → Bool
  | .breachFound | .breachAhead => true
  | _ => false

/-- What it can do to the whole service. [L:2015:5 art. 49] «Suspender la prestación de servicios de financiación participativa por un período máximo de diez días hábiles consecutivos» «prohibir la prestación de servicios de financiación participativa si se descubre una infracción» «cuando la CNMV considere que la situación del proveedor de servicios de financiación participativa es tal que la prestación de servicios de financiación participativa sería perjudicial para los intereses de los inversores.» -/
def serviceMayBeForbidden : Trouble → Bool
  | .breachFound => true
  | _ => false

/-- How long a suspension can last. -/
inductive Suspension where
  /-- The article foresees no suspension for this reason. -/
  | notForeseen
  | lastDay (d : Date)
  /-- Foreseen, and no limit is written. -/
  | noLimit
  deriving DecidableEq, Repr

/-- The suspension of an offer or of the service begun on `start`, by reason. READING: a breach that was found gives at least a founded suspicion. [L:2015:5 art. 49] «cada vez que existan sospechas fundadas de que se ha infringido el Reglamento (UE) 2020/1503» -/
def suspensionOf (p : Place) (start : Date) : Trouble → Suspension
  | .providerUnsound => .noLimit
  | .breachAhead => .notForeseen
  | .suspectedBreach | .breachFound => .lastDay (adminDaysExpiry p start 10)

/-- Whether the commission can pass the running contracts to another platform. `licenceWithdrawn`: on the ground of article 17.1, first paragraph, letter c), of the regulation, the only one that the article names. [L:2015:5 art. 49] «en el caso de que se revoque la autorización del proveedor de servicios de financiación participativa de conformidad con el artículo 17, apartado 1, párrafo primero, letra c)» [L:2015:5 art. 49] «previo acuerdo de los clientes y del proveedor de servicios de financiación participativa receptor.» -/
def contractsMayPass (licenceWithdrawn clientsAgree receiverAgrees : Bool) : Bool := licenceWithdrawn && clientsAgree && receiverAgrees

/-- Longest ban, in years, beside the fine: on asking for a new licence, and on managing any such provider. [L:2015:5 art. 54] «por un plazo no inferior a un año ni superior a cinco.» «ejercer funciones directivas en proveedores de servicios de financiación participativa por plazo no superior a diez años.» and for a grave breach «Suspensión de la autorización para operar como plataforma de financiación participativa por un plazo no superior a un año.» «por plazo no superior a un año.» -/
def longestBan (veryGrave onManager : Bool) : Nat :=
  if !veryGrave then 1 else if onManager then 10 else 5

/-- Only a very grave breach costs the licence itself. [L:2015:5 art. 54] «Revocación de la autorización.» -/
def licenceMayBeRevoked (veryGrave : Bool) : Bool := veryGrave

/-! ## Investors: the rules until 9 November 2022 -/

inductive Project where
  /-- Bonds, shares and the like. -/
  | securities
  /-- Shares of a private limited company (*sociedad limitada*). -/
  | limitedCompanyShares
  | loan
  deriving DecidableEq, Repr

/-- What was no crowdfunding at all, if the money came only by these. [L:2015:5@2022-10-01 art. 46] «Donaciones.» «Venta de bienes y servicios.» «Préstamos sin intereses.» Today the scope is that of the regulation: [L:2015:5 art. 46] «quedarán sujetas a este Reglamento y a la presente ley.» For shares of limited companies see `SecuritiesOffers.limitedCompanySharesOnPlatform`: [L:2015:5 art. 46] «Sin perjuicio de su no consideración como valores negociables» -/
inductive NoReturn where
  | gift | saleOfGoodsOrServices | loanWithoutInterest
  deriving DecidableEq, Repr
def formerlyCovered (_ : NoReturn) : Bool := false

structure Investor where
  /-- One of the institutional professionals named by the act on securities. -/
  institutional : Bool
  naturalPerson : Bool
  /-- An entrepreneur, with these figures. -/
  entrepreneur : Bool
  assets : NatCents
  turnover : NatCents
  ownFunds : NatCents
  yearlyIncome : NatCents
  financialAssets : NatCents
  /-- Asked beforehand and gave up the treatment as a small investor. -/
  askedAndWaived : Bool
  /-- The platform tested his experience and knowledge; asked of natural persons. -/
  tested : Bool
  /-- Has advice by a licensed investment firm on the instruments of the platform. -/
  advisedByFirm : Bool
  /-- Put no money in a project of the platform for twelve months, or asked in writing to be treated as small. -/
  lapsed : Bool
  deriving DecidableEq, Repr

/-- Entrepreneurs: two of three marks. [L:2015:5@2022-10-01 art. 81] «Los empresarios que individualmente reúnan, al menos, dos de las siguientes condiciones» «igual o superior a 1 millón de euros» «igual o superior a 2 millones de euros» «iguales o superiores a 300.000 euros.» -/
def Investor.bigEntrepreneur (i : Investor) : Bool :=
  let marks := (decide (euros 1000000 ≤ i.assets)).toNat + (decide (euros 2000000 ≤ i.turnover)).toNat + (decide (euros 300000 ≤ i.ownFunds)).toNat
  i.entrepreneur && decide (2 ≤ marks)

/-- Whether the investor was accredited (*acreditado*). The definition of paragraph 2 was written for loans and for shares of limited companies; for securities it said nothing: `none`, unless he was advised. (Paragraph 4 calls everybody else not accredited, but by reference to the same paragraph 2: [L:2015:5@2022-10-01 art. 81] «Todo inversor que no cumpla con lo dispuesto en los apartados 2 y 3 de este artículo tendrá la consideración de no acreditado.»)
[L:2015:5@2022-10-01 art. 81] «En el caso de proyectos a los que se refiere el artículo 50.1.b) y c) de esta Ley» «Acreditar unos ingresos anuales superiores a 50.000 euros o bien un patrimonio financiero superior a 100.000 euros, y» «solicitar ser considerados como inversores acreditados con carácter previo, y renunciar de forma expresa a su tratamiento como cliente no acreditado.» «que acrediten la contratación del servicio de asesoramiento financiero sobre los instrumentos de financiación de la plataforma por parte de una empresa de servicios de inversión autorizada.» «que no proporcionen financiación a un proyecto de la plataforma de financiación participativa en el plazo de doce meses, perderán la condición de acreditados» -/
def Investor.accredited (i : Investor) (p : Project) : Option Bool :=
  if i.advisedByFirm then some true
  else if p == .securities then none
  else
    let byRequest := i.askedAndWaived && !i.lapsed && (!i.naturalPerson || (i.tested && (decide (euros 50000 < i.yearlyIncome) || decide (euros 100000 < i.financialAssets))))
    some (i.institutional || i.bigEntrepreneur || byRequest)

/-- Whether a further investment was within the limits, in cents. `sameProject`, `platformYear`: already put by him in this project, and through this platform in twelve months. `none` under the European rules, whose text is not here, and before 29 April 2015, when the act began.
[L:2015:5@2022-10-01 art. 82] «Se comprometa a invertir o invierta a través de ella más de 3.000 euros en el mismo proyecto publicado por una misma plataforma de financiación participativa.» «Se comprometa a invertir o invierta a través de ella más de 10.000 euros en un periodo de doce meses, en proyectos publicados por una misma plataforma de financiación participativa.» Over all platforms together he had only to declare that he was within 10 000: [L:2015:5@2022-10-01 art. 84] «no supera el umbral de 10.000 euros.» -/
def withinInvestorLimits (on : Date) (accredited : Bool) (amount sameProject platformYear : NatCents) : Option Bool :=
  if on < ⟨2015, 4, 29⟩ then none
  else match regimeOn on with
  | .european => none
  | .former => some (accredited || (decide (sameProject + amount ≤ euros 3000) && decide (platformYear + amount ≤ euros 10000)))

/-- Most that one project could raise on a platform in a year. [L:2015:5@2022-10-01 art. 68] «no podrá ser superior a 2.000.000 de euros» «Cuando los proyectos se dirijan exclusivamente a inversores acreditados, el importe máximo anterior podrá alcanzar los 5.000.000 de euros.» Today the five million of the regulation are not a ceiling but the line to the national platforms. -/
def formerProjectCap (onlyAccredited : Bool) : NatCents := if onlyAccredited then euros 5000000 else euros 2000000

/-- Whether the money went to the promoter: the target reached, or nine tenths of it if the rules of the platform allowed it and the investors had been told. Else it went back. The share of the platform itself is not counted for the nine tenths.
[L:2015:5@2022-10-01 art. 69] «Si no se alcanzara el objetivo de financiación dentro del plazo temporal fijado o, en su caso, superado de acuerdo con el apartado 2, se procederá a la devolución de las cantidades aportadas.» «cuando se hubiere alcanzado al menos el 90 por ciento del objetivo de financiación, una vez descontada la participación en el proyecto que pudiera tener la propia plataforma» «siempre que se informe, con carácter previo a la inversión, de tal posibilidad» -/
def formerlyPaidOut (target raised byPlatform : NatCents) (ninetyRuleTold : Bool) : Bool :=
  decide (target ≤ raised) || (ninetyRuleTold && decide (90 * target ≤ 100 * (raised - byPlatform)))

/-- How long the platform had to keep the declarations of the investors. The article is gone since 10 November 2022; whether the rest of the five years still runs for old papers no rule says. [L:2015:5@2022-10-01 art. 84] «durante, al menos, cinco años.» -/
def declarationsKeptUntil (made : Date) : Date := civilExpiry made (.years 5)

/-! ## Theorems -/

/-- FINDING: since 10 November 2022 no Spanish act sets a limit for the small investor; both the 3 000 euros per project and the 10 000 a year ended with the old title. A contract form that still quotes them cites repealed law. -/
theorem no_spanish_limit_today (d : Date) (h : ¬ d < ⟨2022, 11, 10⟩) (a : Bool) (x y z : NatCents) : withinInvestorLimits d a x y z = none := by
  simp [withinInvestorLimits, regimeOn, h]

/-- FINDING: a platform with loans to consumers and loans to firms cannot be one platform: with any other project the national one breaks the exclusivity of article 55. [L:2015:5 art. 55] «prestarán exclusivamente» -/
theorem mixed_platform_unlawful (p : NationalPlatform) (h : p.otherProjects = true) : p.lawful = false := by
  simp [NationalPlatform.lawful, h]

/-- FINDING: a suspension on suspicion of a breach ends after ten working days; one because the provider is unsound has no end in the text, though it is no penalty and needs no breach. -/
theorem open_ended_suspension (p : Place) (d : Date) :
    suspensionOf p d .providerUnsound = .noLimit ∧ suspensionOf p d .suspectedBreach = .lastDay (adminDaysExpiry p d 10) := ⟨rfl, rfl⟩

/-- FINDING: on a founded suspicion that a breach is still to come the commission can forbid the offer, but the article gives it no milder suspension; on a suspicion that a breach already happened it can only suspend. -/
theorem coming_breach_forbidden_not_suspended (p : Place) (d : Date) :
    offerMayBeForbidden .breachAhead = true ∧ suspensionOf p d .breachAhead = .notForeseen ∧ offerMayBeForbidden .suspectedBreach = false := ⟨rfl, rfl, rfl⟩

/-- The offer to a consumer borrower stays national at any sum, and cannot go abroad. -/
theorem consumer_offer_stays_home (x : NatCents) : (platformFor true x).acrossBorders = false := by simp [platformFor, Platform.acrossBorders]

/-- The licence of another member state never frees a national platform. -/
theorem no_passport_for_national (b : Bool) : needsSpanishLicence .national b = true := rfl

/-- Three marks or two, one is never enough: assets alone do not make an accredited entrepreneur. -/
theorem one_mark_not_enough (i : Investor) (h1 : i.turnover < euros 2000000) (h2 : i.ownFunds < euros 300000) : i.bigEntrepreneur = false := by
  have a : ¬ euros 2000000 ≤ i.turnover := Nat.not_le.mpr h1
  have b : ¬ euros 300000 ≤ i.ownFunds := Nat.not_le.mpr h2
  by_cases c : euros 1000000 ≤ i.assets <;> simp [Investor.bigEntrepreneur, a, b, c]

/-! ## Grouping of investors -/

/-- The vehicle in which a platform groups its investors. The list of the article is one of examples. -/
inductive GroupingVehicle where
  /-- Private limited company. `onlyActivity`: its object and only activity is to hold the shares of the company invested in, or to lend to it. -/
  | limitedCompany (onlyActivity : Bool)
  /-- Entity supervised by the securities commission, the Banco de España or the authority for insurance and pension funds. -/
  | supervisedEntity
  /-- `usualInTheUnion`: a figure in habitual use for this end in other countries of the Union. -/
  | another (usualInTheUnion : Bool)
  deriving DecidableEq, Repr

/-- [L:2015:5 art. 56] «tales como una sociedad de responsabilidad limitada, cuyo objeto social y única actividad consista en ser tenedora de las participaciones de la empresa en que se invierte o en la concesión de préstamos a dicha empresa, una entidad sujeta a la supervisión de la CNMV, del Banco de España o de la DGSFP, así como otras figuras que se utilicen habitualmente para estos fines en otros países de la Unión Europea»
    `none`: a vehicle that the article does not name; the list is one of examples, and does not forbid it in words. -/
def GroupingVehicle.named : GroupingVehicle → Option Bool
  | .limitedCompany true | .supervisedEntity | .another true => some true
  | .limitedCompany false | .another false => none

/-- Whether a platform may group the investors so. `authorised`: licensed under the act of 2015 (`false`: no licence at all); `runByPlatform`: the platform itself runs the vehicle; `afterFinancing`: the grouping comes when the financing is over; `foreseen`: the contracts of the platform with the investors provided for it.
    [L:2015:5 art. 56] «Las plataformas de financiación participativa autorizadas conforme a la presente ley podrán utilizar mecanismos, gestionados por la propia plataforma de financiación participativa, para agrupar a los inversores» «podrá tener lugar una vez finalizada la financiación, siempre que la posibilidad de agrupación se hubiera previsto en los contratos de la PFP con los inversores»
    The article is in force from 10 November 2022; earlier the act had no rule on it (`none`). Whether a platform licensed only under the EU regulation may do the same this article does not say, and this function is not for it; harmonised platforms are under that regulation. A vehicle that somebody else runs is not covered by the permission, nor forbidden in words: `none`. -/
def groupingLawful (on : Date) (v : GroupingVehicle) (authorised runByPlatform afterFinancing foreseen : Bool) : Option Bool :=
  if on < ⟨2022, 11, 10⟩ then none
  else if !authorised || (afterFinancing && !foreseen) then some false
  else if !runByPlatform then none
  else v.named

/-- How an investor takes part in the vehicle: by any means that both the vehicle and its own law allow. [L:2015:5 art. 56] «se podrá realizar por cualquier medio permitido por el mecanismo utilizado y por la legislación aplicable a dicho mecanismo» -/
def participationMeansAllowed (byVehicle byItsLaw : Bool) : Bool := byVehicle && byItsLaw

/-- A holding company run by the platform: good while the money is raised, also without a word in the contracts; afterwards only if the contracts foresaw it. A company with another business on the side is not among the examples. -/
theorem holding_company_examples :
    groupingLawful ⟨2026, 5, 4⟩ (.limitedCompany true) true true false false = some true ∧ groupingLawful ⟨2026, 5, 4⟩ (.limitedCompany true) true true true false = some false ∧
    groupingLawful ⟨2026, 5, 4⟩ (.limitedCompany true) true false false true = none ∧ groupingLawful ⟨2026, 5, 4⟩ (.limitedCompany false) true true false false = none := by decide

/-- After the financing this rule asks at least what `SecuritiesOffers.laterGroupingLawful` asks. -/
theorem later_grouping_needs_the_contract (on : Date) (v : GroupingVehicle) (a r : Bool) (h : groupingLawful on v a r true false = some true) : False := by
  revert h; unfold groupingLawful; split <;> simp

/-! ## Worked cases -/

/-- A small investor of October 2022 with 2 000 euros in a project puts in another 1 500: too much. The same in 2026: the Spanish text does not say. -/
example : withinInvestorLimits ⟨2022, 10, 3⟩ false (euros 1500) (euros 2000) (euros 2000) = some false ∧
    withinInvestorLimits ⟨2026, 10, 3⟩ false (euros 1500) (euros 2000) (euros 2000) = none := by decide

/-- Papers received on 15 September 2022, objection, answered on 20 October: licensed by silence after 20 December 2022. -/
example : (Continuation.mk ⟨2022, 9, 15⟩ (some (some ⟨2022, 10, 20⟩))).licensedAfter .plain = some ⟨2022, 12, 20⟩ := by decide

/-- A project of 100 000 euros with 92 000 raised, 5 000 of them by the platform: 87 per cent, the money goes back. -/
example : formerlyPaidOut (euros 100000) (euros 92000) (euros 5000) true = false := by decide

end SpanishLaw.Business.Crowdfunding
