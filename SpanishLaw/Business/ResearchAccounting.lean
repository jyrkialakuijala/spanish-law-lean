import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Research, development, goodwill and other intangible assets in the annual accounts

Commercial Code, arts. 38-39; the general accounting plan (Real Decreto 1514/2007), its norms 5 and 6 on intangible assets, 2 on impairment and 19 on business combinations; and the resolution of the accounting institute (ICAC) of 28 May 2013 on intangible assets.
The plan numbers its parts anew: `art. 5` and `art. 6` stand for the recognition norms 5.ª and 6.ª, among others of the same number. The plan for small and medium-sized firms and the plans of single sectors are outside; dividends and reserves are in `Business/AnnualAccounts.lean`. Amounts are cents, lives months.

COVERS CCOM 38-39
COVERS RD:2007:1514 2, 5-6, 19
COVERS BOE-A-2013-5827 1-7
COVERS RDLEG:2010:1 273
COVERS RD:2016:602 da-1, da-2, dt-unica
LEFT OUT CCOM 38: presumption of a going concern, currency, set-off, small amounts, risks known after the end of the year
LEFT OUT CCOM 38-bis: fair value of financial and other assets
LEFT OUT RD:2007:1514 2: exchanges of assets, parts with a life of their own, dismantling; the plan for small firms, non-binding parts
LEFT OUT RD:2007:1514 5, 6: the other parts of the plan with these numbers (measurement criteria, balance sheet, notes)
LEFT OUT RD:2007:1514 19: combinations within a group; who is the acquirer, reverse and staged acquisitions, transitional items, notes
LEFT OUT BOE-A-2013-5827 1: tangible assets by reference
LEFT OUT BOE-A-2013-5827 2: criteria by reference to the framework of the plan
LEFT OUT BOE-A-2013-5827 3: hierarchy of fair values; assets that are partly tangible
LEFT OUT BOE-A-2013-5827 4: residual value, pattern of consumption
LEFT OUT BOE-A-2013-5827 5: rights of use received free of charge
LEFT OUT BOE-A-2013-5827 6: stocks of books, renewals under a concession, concessions of public infrastructure (rules of their own), compensation paid by a landlord, provision for emissions
LEFT OUT BOE-A-2013-5827 7: sport events, planting rights of vineyards, wages of players
LEFT OUT RD:2016:602 da-2, dt-unica: comparative figures, consolidated accounts, the option to write old goodwill off against reserves
LEFT OUT RDLEG:2010:1 273: other limits on dividends, in `Business/AnnualAccounts.lean`
-/

namespace SpanishLaw.Business.ResearchAccounting

open SpanishLaw.Core

/-! ## What may be an intangible asset at all -/

/-- Identifiable: separable from the firm, or born of legal or contractual rights.
    [RD:2007:1514 art. 5] «Sea separable, esto es, susceptible de ser separado de la empresa y vendido, cedido, entregado para su explotación, arrendado o intercambiado.» «Surja de derechos legales o contractuales, con independencia de que tales derechos sean transferibles o separables de la empresa o de otros derechos u obligaciones.»
    [BOE-A-2013-5827 art. 2] «Sea probable la obtención a partir del mismo de beneficios o rendimientos económicos para la empresa en el futuro» «se pueda valorar de manera fiable» -/
def recognisable (benefitsProbable reliablyMeasured separable fromRights : Bool) : Bool :=
  benefitsProbable && reliablyMeasured && (separable || fromRights)

inductive Outlay where
  /-- Setting up the firm or a new line of business: fees, preliminary studies, launch advertising, recruiting. -/
  | settingUp
  | brandMadeInHouse
  | customerListMadeInHouse
  /-- Training for an asset made in house, or general costs; `preparesAsset`: directly attributable to making it ready for use. For software and websites use `softwareTraining`. -/
  | staffTraining (preparesAsset : Bool)
  | generalOverheads (preparesAsset : Bool)
  | advertising
  /-- Maintenance, consulting and general reviews of software or websites. -/
  | softwareMaintenance
  | softwareTraining
  /-- Changing or modernising software in use; `improvement`: it can be told apart as an extension or improvement. -/
  | softwareChange (improvement : Bool)
  /-- A website made mainly to promote the goods of the firm. -/
  | promotionalWebsite
  | trainingOfYouthPlayers
  | goodwillMadeInHouse
  /-- Bought from others, or made in house and passing the tests. -/
  | brandBought | customerListBought | softwareForSeveralYears | entranceFeeOfFranchise
  deriving DecidableEq, Repr

/-- Outlays that never become an asset, however useful they are. General costs never enter the cost of research or development, see `CostItem`.
    [RD:2007:1514 art. 5] «En ningún caso se reconocerán como inmovilizados intangibles los gastos ocasionados con motivo del establecimiento, las marcas, cabeceras de periódicos o revistas, los sellos o denominaciones editoriales, las listas de clientes u otras partidas similares, que se hayan generado internamente.»
    [RD:2007:1514 art. 6] «En ningún caso podrán figurar en el activo los gastos de mantenimiento de la aplicación informática.» «Sólo podrá figurar en el activo, cuando su valor se ponga de manifiesto en virtud de una adquisición onerosa, en el contexto de una combinación de negocios.»
    [CCOM art. 39] «El fondo de comercio únicamente podrá figurar en el activo del balance cuando se haya adquirido a título oneroso.»
    [BOE-A-2013-5827 art. 2] «honorarios, gastos de viaje y otros para estudios previos de naturaleza técnica y económica; publicidad de lanzamiento; captación y formación del personal»
    [BOE-A-2013-5827 art. 3] «En ningún caso formarán parte del coste de los activos intangibles generados internamente por la propia empresa, salvo que puedan ser directamente atribuidos a la preparación del activo para su uso, los siguientes desembolsos» «serán gastos del ejercicio en que se incurran los gastos de publicidad y actividades promocionales y los gastos de traslado o reorganización de la empresa»
    [BOE-A-2013-5827 art. 6] «Los costes devengados como consecuencia de la modificación o modernización de aplicaciones o sistemas informáticos o páginas web ya existentes dentro de la estructura operativa de la empresa, salvo que se pudieran identificar de forma específica e individualmente como ampliaciones o mejoras del citado activo, en cuyo caso se contabilizarán como un mayor valor del intangible.» «Los costes derivados de la formación del personal para la aplicación del sistema informático o páginas web.» «Los desembolsos realizados para el desarrollado de una página web, básicamente, con el objetivo de promocionar y anunciar los productos o servicios de la empresa.»
    [BOE-A-2013-5827 art. 7] «En ningún caso se reconocerán como inmovilizados intangibles los gastos de formación de los jugadores que provengan de la cantera de la entidad.» -/
def Outlay.neverAsset : Outlay → Bool
  | .brandBought | .customerListBought | .softwareForSeveralYears | .entranceFeeOfFranchise => false
  | .staffTraining prepares | .generalOverheads prepares => !prepares
  | .softwareChange improvement => !improvement
  | _ => true

/-- The same brand is an asset for its buyer and none for its maker. -/
theorem brand_only_when_bought : Outlay.brandMadeInHouse.neverAsset = true ∧ Outlay.brandBought.neverAsset = false := by decide

/-! ## Research and development -/

inductive Phase where
  | research | development
  /-- The firm cannot tell the two phases apart. -/
  | indistinct
  deriving DecidableEq, Repr

/-- [BOE-A-2013-5827 art. 6] «Es la indagación original y planificada que persigue descubrir nuevos conocimientos y superior comprensión de los existentes» «Es la aplicación concreta de los logros obtenidos de la investigación a un plan o diseño en particular» «hasta que se inicia la producción comercial» «tratará los desembolsos que ocasione ese proyecto como si hubiesen sido soportados solo en la fase de investigación» -/
def Phase.treatedAs : Phase → Phase
  | .development => .development
  | _ => .research

/-- State of a project in a year. -/
structure Project where
  /-- Project singled out, its cost clearly set and spread over time. -/
  individualised : Bool
  /-- Well-founded grounds for technical success and for economic and commercial profit. -/
  success : Finding
  /-- Research only: strict relation between the project and the aims pursued and reached. -/
  strictRelationToAims : Bool
  /-- Development only: funds and technical means to finish it are reasonably assured. -/
  fundsAssured : Bool
  /-- Development only: the firm means to finish the asset, to use or to sell it. -/
  intentToFinish : Bool
  deriving DecidableEq, Repr

/-- Whether outlays of the year may (research) or must (development) go to the asset side. For research capitalising is a choice, for development an order.
    [RD:2007:1514 art. 6] «Los gastos de investigación serán gastos del ejercicio en que se realicen. No obstante podrán activarse como inmovilizado intangible desde el momento en que cumplan las siguientes condiciones» «Estar específicamente individualizados por proyectos y su coste claramente establecido para que pueda ser distribuido en el tiempo.» «Tener motivos fundados del éxito técnico y de la rentabilidad económico-comercial del proyecto o proyectos de que se trate.» «Los gastos de desarrollo, cuando se cumplan las condiciones indicadas para la activación de los gastos de investigación, se reconocerán en el activo»
    [BOE-A-2013-5827 art. 6] «Se pueda establecer una relación estricta entre «proyecto» de investigación y objetivos perseguidos y obtenidos.» «La financiación de los distintos proyectos debe estar razonablemente asegurada para completar la realización de los mismos.» «Debe existir una intención de completar el activo intangible en cuestión, para usarlo o venderlo.» -/
inductive Treatment where
  | expenseOfYear
  /-- The firm may choose between asset and expense. -/
  | mayBeAsset
  | mustBeAsset
  deriving DecidableEq, Repr

def treatment (ph : Phase) (p : Project) : Option Treatment :=
  match ph.treatedAs with
  | .development =>
      if p.individualised && p.fundsAssured && p.intentToFinish then p.success.decide .mustBeAsset .expenseOfYear else some .expenseOfYear
  | _ =>
      if p.individualised && p.strictRelationToAims then p.success.decide .mayBeAsset .expenseOfYear else some .expenseOfYear

/-- Without well-founded grounds for success nothing goes to the asset side, in either phase. -/
theorem no_success_no_asset (ph : Phase) (p : Project) (h : p.success = .denied) : treatment ph p = some .expenseOfYear := by
  unfold treatment
  split <;> split <;> simp [h, Finding.decide]

/-- A firm that cannot keep the phases apart never has the duty to capitalise. -/
theorem indistinct_never_compulsory (p : Project) : treatment .indistinct p ≠ some .mustBeAsset := by
  unfold treatment
  simp only [Phase.treatedAs]
  split
  · cases p.success <;> simp [Finding.decide]
  · simp

/-- An outlay of a project: the amount, and whether the conditions were met when it was made. What was once an expense stays one: only outlays from the day on which the conditions are met count.
    [BOE-A-2013-5827 art. 6] «siendo el importe a activar el que se produzca a partir del momento en que se cumplan dichas condiciones» «En ningún caso se podrán activar los desembolsos reconocidos inicialmente como gastos del ejercicio y que posteriormente cumplan las condiciones mencionadas para su activación.» -/
def capitalised (outlays : List (NatCents × Bool)) : NatCents := ((outlays.filter (·.2)).map (·.1)).sum

theorem earlier_expense_not_brought_back (early : List NatCents) (later : List (NatCents × Bool)) :
    capitalised (early.map (fun a => (a, false)) ++ later) = capitalised later := by
  have h : (early.map (fun a => (a, false))).filter (·.2) = [] := by simp
  simp only [capitalised, List.filter_append, h, List.nil_append]

/-- What goes into the cost of a project made in house: direct staff, material, depreciation, and a rational share of indirect costs; never idle capacity or the general structure of the firm. Interest never for research; for development as for any fixed asset that needs more than a year to be ready.
    [BOE-A-2013-5827 art. 6] «Costes del personal afecto directamente a las actividades del proyecto de investigación y desarrollo.» «La parte de costes indirectos que razonablemente afecten a las actividades del proyecto de investigación y desarrollo, siempre que respondan a una imputación racional de los mismos.» «En ningún caso se imputarán a los proyectos de investigación y desarrollo los costes de subactividad y los de estructura general de la empresa.» «tampoco se activarán gastos financieros a pesar de que los proyectos tengan una duración superior al año» «Los proyectos de investigación y desarrollo encargados a otras empresas o instituciones se valorarán por su precio de adquisición.»
    [RD:2007:1514 art. 5] «Los criterios contenidos en las normas relativas al inmovilizado material, se aplicarán a los elementos del inmovilizado intangible, sin perjuicio de lo dispuesto a continuación» [RD:2007:1514 art. 2] «En los inmovilizados que necesiten un periodo de tiempo superior a un año para estar en condiciones de uso, se incluirán en el precio de adquisición o coste de producción los gastos financieros que se hayan devengado antes de la puesta en condiciones de funcionamiento del inmovilizado material y que hayan sido girados por el proveedor o correspondan a préstamos u otro tipo de financiación ajena, específica o genérica, directamente atribuible a la adquisición, fabricación o construcción.» -/
inductive CostItem where
  | directStaff | material | directDepreciation | indirectShare (rational : Bool) | idleCapacity | generalStructure
  /-- Interest due before the asset is ready, on outside finance attributable to it; `overAYear`: it needs more than a year to be ready. -/
  | interest (overAYear : Bool)
  deriving DecidableEq, Repr

def CostItem.inCost (ph : Phase) : CostItem → Bool
  | .directStaff | .material | .directDepreciation => true
  | .indirectShare r => r
  | .idleCapacity | .generalStructure => false
  | .interest overAYear => ph.treatedAs = .development && overAYear

/-- A firm that cannot tell research from development loses the interest too. -/
theorem interest_only_for_development : CostItem.inCost .development (.interest true) = true ∧ CostItem.inCost .indistinct (.interest true) = false ∧ CostItem.inCost .development (.interest false) = false := by decide

/-! ## Writing off -/

/-- Book value of a cost after `elapsed` months of a life of `life` months, in a straight line, whole cents. -/
def bookValue (cost life elapsed : Nat) : Nat := cost - cost * min elapsed life / life

theorem fully_written_off (cost life elapsed : Nat) (hl : 0 < life) (h : life ≤ elapsed) : bookValue cost life elapsed = 0 := by
  unfold bookValue
  rw [Nat.min_eq_right h, Nat.mul_div_cancel _ hl]
  omega

/-- A straight line only goes down. -/
theorem book_value_falls (cost life a b : Nat) (h : a ≤ b) : bookValue cost life b ≤ bookValue cost life a := by
  unfold bookValue
  have : cost * min a life / life ≤ cost * min b life / life := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  omega

inductive Asset where
  | research | development | software
  | goodwill
  | industrialProperty
  /-- Film or literary work held for use. -/
  | audiovisualOrLiteraryWork
  /-- Price paid to a tenant for his lease; months left with the extensions agreed. -/
  | leaseTransfer (leaseMonths : Nat)
  /-- Entrance fee of a franchise; months of the contract with the extensions agreed. -/
  | franchise (contractMonths : Nat)
  | concession (concessionMonths : Nat)
  /-- Price paid for the rights on a player; months of his contract, a renewal before it ends included. -/
  | player (contractMonths : Nat)
  | placeInCompetition
  | other
  deriving DecidableEq, Repr

/-- The months over which an asset is written off, from the life estimated by the firm (`none`: it cannot be estimated reliably). `proved`: a life longer than the presumption has been shown and explained in the notes.
    Research: never more than five years. Development, software, works, places in competitions: presumed five at most, open to proof (reading adopted: five also where no estimate is possible, since the general ten years yield to particular terms). Goodwill: ten years presumed, open to proof both ways. Everything else whose life cannot be estimated: ten years.
    [CCOM art. 39] «Los inmovilizados intangibles son activos de vida útil definida. Cuando la vida útil de estos activos no pueda estimarse de manera fiable se amortizarán en un plazo de diez años, salvo que otra disposición legal o reglamentaria establezca un plazo diferente.» «Se presumirá, salvo prueba en contrario, que la vida útil del fondo de comercio es de diez años.»
    [RD:2007:1514 art. 6] «Los gastos de investigación que figuren en el activo deberán amortizarse durante su vida útil, y siempre dentro del plazo de cinco años» «se presume, salvo prueba en contrario, que no es superior a cinco años» «Se presumirá, salvo prueba en contrario, que la vida útil del fondo de comercio es de diez años y que su recuperación es lineal.» «Se aplicarán los mismos criterios de registro y amortización que los establecidos para los gastos de desarrollo»
    [BOE-A-2013-5827 art. 6] «plazo que no podrá ser superior a la duración del contrato de arrendamiento teniendo en cuenta, en su caso, las posibles prórrogas que se pudiesen acordar» «no pudiendo exceder el plazo de duración del contrato de franquicia» «durante un plazo que no podrá superar el período concesional» «Salvo prueba en contrario, este plazo no será superior a cinco años»
    [BOE-A-2013-5827 art. 7] «Su plazo de amortización será el de la duración del correspondiente contrato» «que, en principio, se presume, salvo prueba en contrario, que no es superior a cinco años» -/
def writeOffMonths (a : Asset) (estimate : Option Nat) (proved : Bool) : Nat :=
  let presumedFive := match estimate with
    | some m => if proved then m else min m 60
    | none => 60
  match a with
  | .research => min 60 (estimate.getD 60)
  | .development | .software | .audiovisualOrLiteraryWork | .placeInCompetition => presumedFive
  | .goodwill => match estimate with
      | some m => if proved then m else 120
      | none => 120
  | .leaseTransfer c | .franchise c | .concession c => min c (estimate.getD 120)
  | .player c => c
  | .industrialProperty | .other => estimate.getD 120

theorem research_never_beyond_five_years (e : Option Nat) (p : Bool) : writeOffMonths .research e p ≤ 60 := Nat.min_le_left _ _

/-- An entrance fee is never carried beyond the end of the franchise, whatever the firm estimates. -/
theorem franchise_fee_ends_with_contract (c : Nat) (e : Option Nat) (p : Bool) : writeOffMonths (.franchise c) e p ≤ c := Nat.min_le_left _ _

/-- Goodwill of twenty years by mere estimate: ten; shown and explained: twenty; a shorter life must be shown too. -/
theorem goodwill_presumption :
    writeOffMonths .goodwill (some 240) false = 120 ∧ writeOffMonths .goodwill (some 240) true = 240 ∧
    writeOffMonths .goodwill (some 60) false = 120 ∧ writeOffMonths .development (some 96) false = 60 := by decide

/-- When writing off begins: research as soon as it is on the balance sheet, development when the project ends.
    [BOE-A-2013-5827 art. 6] «La amortización de los gastos comenzará a realizarse desde el momento en que se activen en el balance de la empresa.» «comenzando la amortización a partir de la fecha de terminación del proyecto» -/
def writeOffStarts (ph : Phase) (capitalisedOn finishedOn : Date) : Date := if ph.treatedAs = .development then finishedOn else capitalisedOn

/-- If doubts on success arise later, what is left goes to the loss of the year at once. [RD:2007:1514 art. 6] «en el caso en que existan dudas razonables sobre el éxito técnico o la rentabilidad económico-comercial del proyecto, los importes registrados en el activo, deberán imputarse directamente a pérdidas del ejercicio» -/
def afterDoubts (bookValueBefore : NatCents) (reasonableDoubts : Bool) : NatCents × NatCents :=
  if reasonableDoubts then (0, bookValueBefore) else (bookValueBefore, 0)

theorem doubts_lose_nothing (b : NatCents) (d : Bool) : (afterDoubts b d).1 + (afterDoubts b d).2 = b := by cases d <;> simp [afterDoubts]

/-- Rules on useful life, old and new. The resolution of 2013 knows assets of indefinite life, which are not written off; since 2016 the Code says that every intangible asset has a definite one.
    [BOE-A-2013-5827 art. 4] «Los inmovilizados intangibles con vida útil indefinida no se amortizarán, pero todos los años existe la obligación de analizar su posible deterioro al margen de que no existan indicios» -/
def indefiniteLifeAllowed (yearBegins : Date) : Bool := decide (yearBegins < ⟨2016, 1, 1⟩)

/-- FINDING: the resolution of 2013 still says that intangible assets of indefinite life are not written off, against the Code and the plan as they stand for the years that begin from 2016 on, under which no such asset exists: a brand bought today is written off, over ten years if its life cannot be estimated. The resolution was never adapted; the Code prevails.
    [CCOM art. 39] «Los inmovilizados intangibles son activos de vida útil definida.» [RD:2007:1514 art. 5] «Los inmovilizados intangibles son activos de vida útil definida y, por lo tanto, deberán ser objeto de amortización sistemática» [BOE-A-2013-5827 art. 4] «Los inmovilizados intangibles con vida útil indefinida no se amortizarán» -/
theorem no_indefinite_life_today : indefiniteLifeAllowed ⟨2026, 1, 1⟩ = false ∧ writeOffMonths .other none false = 120 := by decide

/-- FINDING: the resolution of 2013 still treats rights to emit greenhouse gases as intangible assets that are not written off, but a decree of 2016 moved them to the stocks of the firm for the years that begin from 2016 on. The words of the resolution are left over.
    [BOE-A-2013-5827 art. 6] «Los derechos de emisión no se amortizarán.» [RD:2016:602 art. da-1] «Al inicio del primer ejercicio en que resulte de aplicación este real decreto el valor en libros de los derechos de emisión de gases con efecto invernadero contabilizado como inmovilizado intangible se reclasificará a las existencias.» [RD:2016:602 art. da-2] «Este real decreto será de aplicación para los ejercicios que se inicien a partir del 1 de enero de 2016.» -/
inductive EmissionRightsAre where
  | intangibleNotWrittenOff | stocks
  deriving DecidableEq, Repr

def emissionRights (yearBegins : Date) : EmissionRightsAre := if yearBegins < ⟨2016, 1, 1⟩ then .intangibleNotWrittenOff else .stocks

theorem emission_rights_are_stocks_today : emissionRights ⟨2015, 7, 1⟩ = .intangibleNotWrittenOff ∧ emissionRights ⟨2026, 1, 1⟩ = .stocks := by decide

/-- Goodwill from before the reform is written off from the first year that began in 2016 or later, on what then stood in the books. (Instead the firm could write it off against reserves over ten years from the purchase; not modelled.) `firstYear`: the day that year began.
    [RD:2016:602 art. dt-unica] «A partir del inicio del primer ejercicio en que resulte de aplicación este real decreto, el valor en libros del fondo de comercio existente al cierre del periodo anterior y de los elementos del inmovilizado que se hubieran calificado como intangibles de vida útil indefinida se amortizarán de forma prospectiva siguiendo los nuevos criterios aprobados por este real decreto.» -/
def goodwillWriteOffFrom (acquired firstYear : Date) : Date := if acquired < firstYear then firstYear else acquired

/-- A patent takes over the book value of the development that led to it, with the cost of registration; research never enters it.
    [RD:2007:1514 art. 6] «los gastos de desarrollo capitalizados cuando se obtenga la correspondiente patente o similar, incluido el coste de registro y formalización de la propiedad industrial»
    [BOE-A-2013-5827 art. 6] «Los gastos de investigación seguirán su ritmo de amortización y en ningún caso se incorporarán al valor contable de la propiedad industrial.» -/
def patentCost (_researchBookValue developmentBookValue registration : NatCents) : NatCents := developmentBookValue + registration

/-! ## Goodwill -/

/-- Cost against net assets at the day of acquisition: goodwill, or a gain of the year after a second check of all values.
    [RD:2007:1514 art. 19] «El exceso, en la fecha de adquisición, del coste de la combinación de negocios sobre el valor de los activos identificables adquiridos menos el de los pasivos asumidos en los términos recogidos en el apartado anterior, se reconocerá como un fondo de comercio.» «No obstante, antes de reconocer el citado ingreso la empresa evaluará nuevamente si ha identificado y valorado correctamente tanto los activos identificables adquiridos y pasivos asumidos, como el coste de la combinación.» -/
inductive Difference where
  | goodwill (amount : NatCents)
  | gain (amount : NatCents)
  deriving DecidableEq, Repr

def difference (cost assets liabilities : Nat) : Difference :=
  if assets ≤ cost + liabilities then .goodwill (cost + liabilities - assets) else .gain (assets - liabilities - cost)

/-- An intangible asset without an active market may not create or raise the gain: its value is cut by the gain first computed. Result: (value of the intangible in the books, gain).
    [RD:2007:1514 art. 19] «dicho activo se valorará deduciendo la diferencia negativa, inicialmente calculada, del importe de su valor razonable. Si el importe de dicha diferencia negativa fuera superior al valor total del inmovilizado intangible, dicho activo no deberá ser registrado.» -/
def cutUnlistedIntangible (gain intangible : NatCents) : NatCents × NatCents := (intangible - gain, gain - intangible)

/-- The gain survives only if the intangible is gone. -/
theorem no_gain_beside_unlisted_intangible (gain intangible : Nat) :
    (cutUnlistedIntangible gain intangible).1 = 0 ∨ (cutUnlistedIntangible gain intangible).2 = 0 := by
  show intangible - gain = 0 ∨ gain - intangible = 0
  omega

/-- What is bought. Shares of a company that is a business: the buyer shows the shares in its own accounts, and goodwill only in consolidated ones. -/
inductive Bought where
  | wholeBusiness | sharesInCompany | singleAssets
  deriving DecidableEq, Repr

/-- Own accounts of the buyer: goodwill, and fees shown as an expense of the year. `none`: shares follow the norm on financial instruments, which is not here. Buying single assets that are no business gives no goodwill: the price is spread over them. Fees of lawyers and advisers in the purchase of a business are an expense of the year, not part of the cost.
    [RD:2007:1514 art. 19] «En las combinaciones de negocios a que se refieren las letras c) y d) anteriores, la empresa inversora, en sus cuentas anuales individuales, valorará la inversión en el patrimonio de otras empresas del grupo conforme a lo previsto para dichas empresas en el apartado 2.5 de la norma relativa a instrumentos financieros. En las cuentas anuales consolidadas, estas combinaciones de negocios se contabilizarán de acuerdo con lo que dispongan las normas de consolidación aplicables.» «Estas operaciones no darán lugar a un fondo de comercio ni a una diferencia negativa» «Los restantes honorarios abonados a asesores legales, u otros profesionales que intervengan en la operación se contabilizarán como un gasto en la cuenta de pérdidas y ganancias.» -/
def goodwillOnBalance (b : Bought) (cost advisersFees assets liabilities : Nat) : Option (NatCents × NatCents) :=
  match b with
  | .singleAssets => some (0, 0)
  | .sharesInCompany => none
  | .wholeBusiness => some (match difference cost assets liabilities with
      | .goodwill g => (g, advisersFees)
      | .gain _ => (0, advisersFees))

theorem fees_are_no_goodwill : goodwillOnBalance .wholeBusiness (euros 500000) (euros 15000) (euros 620000) (euros 200000) = some (euros 80000, euros 15000) := by decide

theorem price_of_a_business :
    difference (euros 500000) (euros 620000) (euros 200000) = .goodwill (euros 80000) ∧ difference (euros 400000) (euros 620000) (euros 200000) = .gain (euros 20000) := by decide

/-- Conservation: price and debts taken over equal assets plus goodwill, or assets less the gain. -/
theorem difference_balances (cost assets liabilities : Nat) :
    match difference cost assets liabilities with
    | .goodwill g => cost + liabilities = assets + g
    | .gain g => cost + liabilities + g = assets := by
  unfold difference
  by_cases h : assets ≤ cost + liabilities
  · simp only [h, ite_true]
    show cost + liabilities = assets + (cost + liabilities - assets)
    omega
  · simp only [h, ite_false]
    show cost + liabilities + (assets - liabilities - cost) = assets
    omega

/-- Last day for provisional values. An earn-out that changes because of later events (a target reached) is no adjustment of the goodwill.
    [RD:2007:1514 art. 19] «Dicho periodo en ningún caso será superior a un año desde la fecha de adquisición.» «los cambios en la contraprestación contingente que procedan de sucesos ocurridos tras la fecha de adquisición, tales como alcanzar un precio por acción determinado o un hito concreto en un proyecto de investigación y desarrollo, no son ajustes del periodo de valoración» -/
def adjustsGoodwill (acquired informationOn : Date) (factsExistedAtAcquisition : Bool) : Bool :=
  factsExistedAtAcquisition && decide (informationOn ≤ civilExpiry acquired (.years 1))

theorem milestone_is_no_adjustment (a b : Date) : adjustsGoodwill a b false = false := rfl

/-! ## Impairment -/

/-- Recoverable amount and loss. [RD:2007:1514 art. 2] «cuando su valor contable supere a su importe recuperable, entendido éste como el mayor importe entre su valor razonable menos los costes de venta y su valor en uso» -/
def recoverable (fairLessCosts inUse : NatCents) : NatCents := max fairLessCosts inUse

def impairment (bookValue fairLessCosts inUse : NatCents) : NatCents := bookValue - recoverable fairLessCosts inUse

/-- Loss of a cash-generating unit: goodwill first, the rest on the other assets in proportion to their book value (each not below its own recoverable amount, which is not modelled).
    [RD:2007:1514 art. 2] «reducirá en primer lugar el valor contable del fondo de comercio correspondiente a dicha unidad. Si el deterioro superase el importe de éste, en segundo lugar, reducirá en proporción a su valor contable el del resto de activos de la unidad generadora de efectivo» -/
def spreadLoss (loss goodwill : Nat) : Nat × Nat := (min loss goodwill, loss - goodwill)

theorem loss_is_spread_whole (loss goodwill : Nat) : (spreadLoss loss goodwill).1 + (spreadLoss loss goodwill).2 = loss := by
  simp only [spreadLoss]; omega

/-- Book value after the reasons of an impairment are gone: other assets go back up, at most to what they would be without it; goodwill never.
    [RD:2007:1514 art. 6] «Las correcciones valorativas por deterioro reconocidas en el fondo de comercio no serán objeto de reversión en los ejercicios posteriores.»
    [RD:2007:1514 art. 2] «La reversión del deterioro tendrá como límite el valor contable del inmovilizado que estaría reconocido en la fecha de reversión si no se hubiese registrado el deterioro del valor.»
    [CCOM art. 39] «No obstante, aun cuando su vida útil no esté temporalmente limitada, cuando se produzca el deterioro de esos activos se efectuarán las correcciones valorativas necesarias» «no podrá mantenerse si las razones que motivaron las correcciones de valor hubieren dejado de existir, salvo cuando deban calificarse como pérdidas irreversibles» -/
def afterRecovery (isGoodwill : Bool) (impairedValue recoverableNow valueWithoutImpairment : Nat) : Nat :=
  if isGoodwill then impairedValue else max impairedValue (min recoverableNow valueWithoutImpairment)

/-- FINDING: article 39 of the Code forbids to keep a lower value when its reasons are gone, save for irreversible losses, and makes no exception for goodwill; the plan, a regulation, bars every reversal for goodwill. The two agree only if an impairment of goodwill is always taken as irreversible, which the text of the Code does not say. The rule of the plan is what `afterRecovery` follows.
    [CCOM art. 39] «La valoración por el valor inferior, en aplicación de lo dispuesto en los apartados anteriores, no podrá mantenerse si las razones que motivaron las correcciones de valor hubieren dejado de existir» [RD:2007:1514 art. 6] «no serán objeto de reversión en los ejercicios posteriores» -/
theorem goodwill_never_recovers (i r v : Nat) (h : i < min r v) : afterRecovery true i r v = i ∧ i < afterRecovery false i r v := by
  simp only [afterRecovery, ite_true]
  exact ⟨trivial, Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)⟩

/-! ## Effect on dividends -/

/-- Capitalised research and development blocks profits: nothing is distributed unless free reserves reach what stands on the asset side. Goodwill no longer does (paragraph 4 of the article is gone since 2016).
    [RDLEG:2010:1 art. 273] «Se prohíbe igualmente toda distribución de beneficios a menos que el importe de las reservas disponibles sea, como mínimo, igual al importe de los gastos de investigación y desarrollo que figuren en el activo del balance.» -/
def dividendNotBlocked (freeReserves researchAndDevelopmentOnBalance : NatCents) : Bool := decide (researchAndDevelopmentOnBalance ≤ freeReserves)

/-- Writing the project off can only free the dividend, never block it. -/
theorem writing_off_frees (r cost life a b : Nat) (h : a ≤ b) (hd : dividendNotBlocked r (bookValue cost life a) = true) : dividendNotBlocked r (bookValue cost life b) = true := by
  simp only [dividendNotBlocked, decide_eq_true_eq] at *
  exact Nat.le_trans (book_value_falls cost life a b h) hd

/-- Prudence: only profits made by the end of the year count, but also risks born in it that came to light before the accounts were drawn up. (Later ones, up to the approval, only if they change the true picture very much; not modelled.)
    [CCOM art. 38] «Este principio obligará a contabilizar sólo los beneficios obtenidos hasta la fecha de cierre del ejercicio.» «se deberán tener en cuenta todos los riesgos con origen en el ejercicio o en otro anterior, incluso si sólo se conocieran entre la fecha de cierre del balance y la fecha en que éste se formule» -/
def countsForYear (isProfit bornByYearEnd knownBeforeDrawingUp : Bool) : Bool := bornByYearEnd && (isProfit || knownBeforeDrawingUp)

end SpanishLaw.Business.ResearchAccounting
