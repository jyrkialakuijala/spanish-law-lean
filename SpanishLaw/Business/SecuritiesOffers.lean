import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Offers of securities to the public: when a prospectus is due and who must take part

Exceptions of the Spanish law, the duty to have an authorised firm in small offers that are advertised, liability for the prospectus. Takeover bids are in
`TakeoverBids`, notices of holdings in `MajorHoldings`. Crowdfunding platforms: the fact sheet, its liability and the fines; which platform is national stands in `Leasing`.

COVERS L:2023:6 35-36, 38
COVERS L:2015:5 46, 51-54, 56
LEFT OUT L:2015:5 46, 51, 52, 53, 54: contents of the EU regulation 2020/1503 (caps, warnings, days to reflect), the list of its articles, penalties beside the fine (`Business/Crowdfunding`)
LEFT OUT L:2023:6 35: exceptions that stand only in article 1, paragraphs 4 and 5, of the EU regulation (qualified investors, fewer than 150 persons, 100 000 euros a unit and others): an input here
LEFT OUT L:2023:6 37: papers for the admission to a regulated market
LEFT OUT L:2023:6 38: details left to a decree
-/

namespace SpanishLaw.Business.SecuritiesOffers

open SpanishLaw.Core

/-- An offer of transferable securities to the public in Spain, or their admission to a regulated market. -/
structure Offer where
  /-- Admission to trading on a regulated market is asked for. -/
  admissionToRegulatedMarket : Bool
  /-- Commercial paper (*pagarés*). -/
  commercialPaper : Bool
  maturityDays : Nat
  /-- Total amount of the offers in the Union over twelve months, this one included. -/
  totalTwelveMonths : NatCents
  /-- The offer must be notified to another state (article 25 of the regulation). -/
  notifiedAbroad : Bool
  byCreditInstitution : Bool
  /-- Persons approached in each member state who are not qualified investors. -/
  nonQualifiedPerState : Nat
  /-- Least investment for each investor. -/
  minimumInvestment : NatCents
  /-- An exemption of article 1, paragraphs 4 or 5, of the EU regulation holds. -/
  exemptUnderRegulation : Bool
  /-- Any form of advertising to the public in general. -/
  advertisedToPublic : Bool
  /-- The issuer does the business proper to a crowdfunding platform. -/
  crowdfunding : Bool
  deriving DecidableEq, Repr

/-- Free both when offered and when admitted to trading. [L:2023:6 art. 35] «En el caso de ofertas al público o admisiones a negociación en mercados regulados de pagarés con plazo de vencimiento inferior a 365 días.» -/
def Offer.shortPaper (o : Offer) : Bool := o.commercialPaper && decide (o.maturityDays < 365)

/-- Only for offers: the law names admissions for short paper alone. [L:2023:6 art. 35] «cuando las ofertas de valores negociables no estén sujetas a notificación de conformidad con el artículo 25 de dicho Reglamento, y el importe total de cada una de esas ofertas en la Unión sea inferior a ocho millones de euros, límite que se calculará sobre un período de doce meses» «En el caso de las entidades de crédito, no existirá obligación de publicar un folleto cuando las ofertas de valores negociables no estén sujetas a notificación de conformidad con el artículo 25 de dicho Reglamento, y el importe total de cada una de esas ofertas en la Unión sea inferior a cinco millones de euros»
    Reading adopted: letter c) takes the place of letter b) for banks; else it would say nothing. -/
def Offer.smallAmount (o : Offer) : Bool :=
  !o.admissionToRegulatedMarket && !o.notifiedAbroad && decide (o.totalTwelveMonths < (if o.byCreditInstitution then euros 5000000 else euros 8000000))

/-- Placings of the four kinds of article 36: [L:2023:6 art. 36] «por ir dirigidas a menos de ciento cincuenta inversores por Estado miembro excluyendo a los inversores cualificados, por requerirse una inversión mínima igual o superior a cien mil euros o por ser su importe total en la Unión Europea inferior a ocho millones de euros» -/
def Offer.ofNamedKind (o : Offer) : Bool :=
  o.shortPaper || decide (o.nonQualifiedPerState < 150) || decide (euros 100000 ≤ o.minimumInvestment) || decide (o.totalTwelveMonths < euros 8000000)

/-- [L:2023:6 art. 35] «únicamente podrán ofertarse al público o admitirse a cotización en un mercado regulado tras la previa publicación de un folleto de conformidad con el Reglamento (UE) n.º 2017/1129 del Parlamento Europeo y del Consejo, de 14 de junio de 2017, sin perjuicio de lo dispuesto en los apartados 4 y 5 del artículo 1 del mismo» The commission may ask for one besides, but only for the advertised placings of article 36:
    [L:2023:6 art. 36] «la CNMV podrá exigir que estas colocaciones, atendiendo a la complejidad del emisor o del instrumento financiero en cuestión, cumplan con la obligación de publicar folleto» -/
def prospectusRequired (o : Offer) (demandedByCommission : Bool) : Bool :=
  (demandedByCommission && o.ofNamedKind && o.advertisedToPublic) || !(o.exemptUnderRegulation || o.shortPaper || o.smallAmount)

/-- An authorised investment firm must take part. [L:2023:6 art. 36] «que se dirijan al público en general empleando cualquier forma de comunicación publicitaria, deberá intervenir una entidad autorizada para prestar servicios de inversión»
    [L:2023:6 art. 36] «no será de aplicación cuando el emisor realice la actividad propia de las plataformas de financiación participativa, así como de los proveedores de servicios de financiación participativa autorizados» -/
def authorisedFirmNeeded (o : Offer) (demandedByCommission : Bool) : Bool :=
  !prospectusRequired o demandedByCommission && o.ofNamedKind && o.advertisedToPublic && !o.crowdfunding

/-- What that firm does at least: [L:2023:6 art. 36] «la validación de la información a entregar a los inversores y la supervisión de modo general del proceso de comercialización» -/
def firmsWorkDone (informationValidated marketingSupervised : Bool) : Bool := informationValidated && marketingSupervised

/-- Whether the offer may go on. -/
def offerLawful (o : Offer) (demanded prospectusPublishedBefore firmTakesPart validated supervised : Bool) : Bool :=
  (!prospectusRequired o demanded || prospectusPublishedBefore) && (!authorisedFirmNeeded o demanded || (firmTakesPart && firmsWorkDone validated supervised))

/-! ## Liability for the prospectus -/

inductive Person where
  /-- Issuer, offeror or who asks for the admission, and their directors. -/
  | issuerOfferorOrDirectors
  /-- For the information that he had to draw up. -/
  | guarantor (ownInformation : Bool)
  /-- The lead manager, for its checks. -/
  | leadManager (ownChecks : Bool)
  /-- Accepted responsibility, and the prospectus says so, or authorised its contents. -/
  | acceptedOrAuthorised
  /-- The firm that only sells. -/
  | mereDistributor
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 38] «La entidad directora respecto de las labores de comprobación que realice.» [L:2023:6 art. 38] «siempre que así conste en dicho documento» A firm that only sells is not in the list. -/
def Person.answers : Person → Bool
  | .issuerOfferorOrDirectors => true
  | .guarantor own => own
  | .leadManager own => own
  | .acceptedOrAuthorised => true
  | .mereDistributor => false

/-- Where the fault stands. [L:2023:6 art. 38] «No se podrá exigir ninguna responsabilidad» for the summary alone, [L:2023:6 art. 38] «salvo que: a) sea engañosa, inexacta o incoherente con las demás partes del folleto» -/
def faultCounts (onlyInSummary summaryMisleadingOrInconsistent summaryLacksKeyInformation : Bool) : Bool :=
  !onlyInSummary || summaryMisleadingOrInconsistent || summaryLacksKeyInformation

/-- Last day to claim. [L:2023:6 art. 38] «prescribirá a los tres años desde que el reclamante hubiera podido tener conocimiento de la falsedad o de las omisiones» -/
def claimUntil (couldKnow : Date) : Date := civilExpiry couldKnow (.years 3)

/-! ## Crowdfunding platforms -/

inductive Sheet where
  /-- Of the project (*ficha de datos fundamentales de la inversión*). -/
  | project
  /-- Of the platform that manages portfolios of loans. -/
  | platform
  deriving DecidableEq, Repr

inductive SheetAuthor where
  /-- Who seeks the money, or its bodies of management. -/
  | promoter
  /-- The provider of the crowdfunding service. -/
  | provider
  deriving DecidableEq, Repr

/-- [L:2015:5 art. 51] «recaerá en el promotor del proyecto o en sus órganos de administración, dirección o supervisión» [L:2015:5 art. 52] «recaerá en el proveedor de servicios de financiación participativa» -/
def Sheet.author : Sheet → SheetAuthor
  | .project => .promoter
  | .platform => .provider

/-- Civil liability for the sheet and its translation. [L:2015:5 art. 51] «Cuando la información sea engañosa o inexacta.» «Cuando la ficha de datos fundamentales de la inversión omita datos fundamentales necesarios para ayudar a los inversores» -/
def sheetLiability (misleadingOrWrong keyDataMissing : Bool) : Bool := misleadingOrWrong || keyDataMissing

/-- Shares of private limited companies can be offered on a platform, although they are no transferable securities. [L:2015:5 art. 46] «Sin perjuicio de su no consideración como valores negociables» «se considerarán valores aptos para el desarrollo de las actividades de las plataformas de financiación participativa» -/
def limitedCompanySharesOnPlatform : Bool := true

/-- Grouping the investors (in a holding company, say) after the financing is over. [L:2015:5 art. 56] «podrá tener lugar una vez finalizada la financiación, siempre que la posibilidad de agrupación se hubiera previsto en los contratos de la PFP con los inversores» -/
def laterGroupingLawful (foreseenInContracts : Bool) : Bool := foreseenInContracts

/-- A breach of the EU regulation is very grave with one of these marks, else grave. [L:2015:5 art. 53] «se considerarán muy graves cuando concurra un alto grado de responsabilidad de la persona responsable, la infracción se haya extendido en el tiempo, se haya puesto en grave riesgo el funcionamiento del mercado o se haya producido graves consecuencias para los intereses de los pequeños inversores» -/
def platformBreachVeryGrave (highResponsibility prolonged marketEndangered smallInvestorsHurt : Bool) : Bool :=
  highResponsibility || prolonged || marketEndangered || smallInvestorsHurt

/-- Highest fine. `gain`: 0 when it cannot be reckoned; `turnover`: `none` for a natural person. [L:2015:5 art. 54] «Multa por importe de hasta la mayor de las siguientes cantidades» «El triple de los beneficios derivados de la infracción» «700.000 euros, o el 7 por ciento de su volumen de negocios total durante el ejercicio precedente» «El doble de los beneficios derivados de la infracción» «500.000 euros, o el 5 por ciento de su volumen de negocios total durante el ejercicio precedente» -/
def platformFineCap (veryGrave : Bool) (gain : NatCents) (turnover : Option NatCents) : NatCents :=
  let (times, sum, rate) := if veryGrave then (3, euros 700000, 700) else (2, euros 500000, 500)
  max (times * gain) (max sum (applyBpsFloor (turnover.getD 0) rate))

/-! ## Theorems -/

/-- FINDING: between five and eight million euros a bank needs a prospectus where any other issuer does not, although it is the supervised one. It rests on the reading of `Offer.smallAmount`. -/
theorem banks_five_million (o : Offer) (h1 : euros 5000000 ≤ o.totalTwelveMonths) (h2 : o.totalTwelveMonths < euros 8000000)
    (he : o.exemptUnderRegulation = false) (hs : o.commercialPaper = false) (hn : o.notifiedAbroad = false) (hm : o.admissionToRegulatedMarket = false) :
    prospectusRequired { o with byCreditInstitution := true } false = true ∧ prospectusRequired { o with byCreditInstitution := false } false = false := by
  have h3 : ¬ o.totalTwelveMonths < euros 5000000 := Nat.not_lt.mpr h1
  simp [prospectusRequired, Offer.shortPaper, Offer.smallAmount, he, hs, hn, hm, h2, h3]

/-- A greater total over the twelve months never takes the duty of the law away: splitting an offer in parts does not help. -/
theorem greater_total_keeps_duty (o : Offer) (t : NatCents) (h : o.totalTwelveMonths ≤ t) (hp : prospectusRequired o false = true) :
    prospectusRequired { o with totalTwelveMonths := t } false = true := by
  simp only [prospectusRequired, Offer.shortPaper, Offer.smallAmount, Bool.false_and, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff] at *
  refine ⟨hp.1, ?_⟩
  have h2 := hp.2
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2 ⊢
  exact h2.imp id (fun h3 hc => h3 (Nat.lt_of_le_of_lt h hc))

/-- An admission to a regulated market never profits from the small amount. -/
theorem admission_not_small (o : Offer) (hm : o.admissionToRegulatedMarket = true) : o.smallAmount = false := by simp [Offer.smallAmount, hm]

/-- The commission cannot ask for a prospectus where the placing is not advertised to the public. -/
theorem no_demand_without_advertising (o : Offer) (ha : o.advertisedToPublic = false) : prospectusRequired o true = prospectusRequired o false := by
  simp [prospectusRequired, ha]

/-- An advertised placing of short paper is unlawful without an authorised firm. -/
theorem advertised_paper_needs_firm (o : Offer) (hs : o.shortPaper = true) (ha : o.advertisedToPublic = true) (hc : o.crowdfunding = false) (p v s : Bool) :
    offerLawful o false p false v s = false := by
  simp [offerLawful, authorisedFirmNeeded, prospectusRequired, Offer.ofNamedKind, hs, ha, hc]

/-! ## Worked cases -/

/-- Paper of 364 days: free of the prospectus; of 365 days: not. -/
example : prospectusRequired ⟨false, true, 364, euros 50000000, false, false, 5000, euros 1000, false, true, false⟩ false = false ∧
    prospectusRequired ⟨false, true, 365, euros 50000000, false, false, 5000, euros 1000, false, true, false⟩ false = true := by decide

/-- Exactly eight million is no longer under eight million. -/
example : prospectusRequired ⟨false, false, 0, euros 8000000, false, false, 5000, euros 1000, false, false, false⟩ false = true := by decide

/-- A platform with a turnover of 20 million, very grave breach without reckonable gain: 1.4 million; one of 5 million: 700 000. -/
example : platformFineCap true 0 (some (euros 20000000)) = euros 1400000 ∧ platformFineCap true 0 (some (euros 5000000)) = euros 700000 := by decide

end SpanishLaw.Business.SecuritiesOffers
