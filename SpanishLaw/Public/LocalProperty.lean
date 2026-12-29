import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Public.LocalGovernment
import SpanishLaw.Public.PublicProperty

/-!
# Property of municipalities and provinces: classes, change of quality, use, lease, sale, exchange, free transfer, recovery

Statutes and regulations of the regions can go further; `none` or an input stands for them. The regulation of 1986 is older than the basic act on public property of 2003.
COVERS L:1985:7 80-82
COVERS RDLEG:1986:781 74-83, 85
COVERS RD:1986:1372 7-8, 70-71, 75, 77-80, 92, 109-115, 118, 120
LEFT OUT RD:1986:1372 1-6, 9-69, 72-74, 76, 81-91, 93-108, 116-117, 119, 121-140: inventory, defence, conduct of the tender for concessions, common land in detail, staff housing
LEFT OUT RD:1986:1372 80: terms that a concession must contain
LEFT OUT RDLEG:1986:781 74, 75, 77, 81, 82: examples of public goods; sharing of common land and its fee; monuments; gifts
LEFT OUT L:2003:33 92, 93: treated in `PublicProperty`
LEFT OUT L:2003:33 df-2: see `PublicProperty.Rule.basic`
LEFT OUT L:1985:7 47: treated in `LocalGovernment`
-/

namespace SpanishLaw.Public.LocalProperty

open SpanishLaw.Core
open SpanishLaw.Public.PublicProperty (Use Title Award)
open SpanishLaw.Public.LocalGovernment (Ballot Regime)

/-! ## Classes -/

/-- [RDLEG:1986:781 art. 76] «Son bienes patrimoniales o de propios los que, siendo propiedad de la Entidad local, no estén destinados a uso público ni afectados a algún servicio público y puedan constituir fuente de ingresos para el erario de la Entidad.» -/
inductive LocalKind where
  | publicUse | publicService | commonLand | patrimonial
  deriving DecidableEq, Repr

/-- [L:1985:7 art. 80] «Los bienes comunales y demás bienes de dominio público son inalienables, inembargables e imprescriptibles y no están sujetos a tributo alguno.» -/
def LocalKind.shielded : LocalKind → Bool
  | .patrimonial => false
  | _ => true

/-- Ways in which public goods become patrimonial or the reverse. [L:1985:7 art. 81] «requiere expediente en el que se acrediten su oportunidad y legalidad» «No obstante, la alteración se produce automáticamente en los siguientes supuestos» «Adscripción de bienes patrimoniales por más de veinticinco años a un uso o servicio públicos.»
    [RD:1986:1372 art. 8] «previa información publica durante un mes» «con el voto favorable de la mayoría absoluta del número legal de miembros de la misma» (in a large city a simple one: article 123.2 of Act 7/1985, later and of higher rank, reading adopted) «La entidad adquiera por usucapión, con arreglo al derecho civil, el dominio de una cosa que viniere estando destinada a un uso o servicio público o comunal.»
    `receivedFormally`: a released good enters the patrimony only then: [RD:1986:1372 art. 8] «no se entenderá efectuada hasta la recepción formal por el órgano competente de la Corporación de los bienes que se trate, y en tanto la misma no tenga lugar seguirán teniendo aquellos el carácter de dominio público» -/
inductive Change where
  | byResolution (oneMonthOfPublicInformation : Bool) (regime : Regime) (vote : Ballot) (receivedFormally : Bool)
  | byFinalPlan
  | byYearsInPublicUse (years : Nat)
  | byMereDisuse
  deriving DecidableEq, Repr

/-- Whether the change to patrimonial is complete. A plan changes the class, but the formal reception is needed here too; it is given by `received`. -/
def becomesPatrimonial (received : Bool) : Change → Bool
  | .byResolution month r v formal => month && LocalGovernment.adopted r .changeOfLegalQuality v && formal
  | .byFinalPlan => received
  | .byYearsInPublicUse _ | .byMereDisuse => false

/-- Whether a patrimonial good has become public without a resolution. Exactly twenty-five years are too few. [RD:1986:1372 art. 8] «No obstante, la alteración se produce automáticamente en los siguientes supuestos» «Adscripción de bienes patrimoniales por más de veinticinco años a un uso o servicio público o comunal.» -/
def becomesPublic : Change → Bool
  | .byFinalPlan => true
  | .byYearsInPublicUse y => decide (25 < y)
  | _ => false

/-- The path is one way: years in public use make a good public, years out of use never make it patrimonial. -/
theorem time_works_one_way (y : Nat) (r : Bool) : becomesPublic (.byYearsInPublicUse 26) = true ∧ becomesPatrimonial r (.byYearsInPublicUse y) = false ∧ becomesPatrimonial r .byMereDisuse = false := ⟨by decide, rfl, rfl⟩

/-- Common land not used as such for more than ten years. [RDLEG:1986:781 art. 78] «no hubieren sido objeto de disfrute de esta índole durante más de diez años, aunque en alguno de ellos se haya producido acto aislado de aprovechamiento, podrán ser desprovistos de su carácter comunal» «el voto favorable de la mayoría absoluta del número legal de miembros de la Corporación y posterior aprobación de la Comunidad Autónoma» -/
def commonLandReleased (yearsUnused : Nat) (publicInformation : Bool) (vote : Ballot) (regionApproves : Bool) : Bool := decide (10 < yearsUnused) && publicInformation && vote.absolute && regionApproves

/-! ## Recovery -/

/-- [L:1985:7 art. 82] «La de recuperar por sí mismas su posesión en cualquier momento cuando se trate de los de dominio público, y en el plazo de un año, los patrimoniales.»
    [RD:1986:1372 art. 70] «el plazo para recobrarlos será de un año, a contar del día siguiente de la fecha en que se hubiera producido la usurpación, y transcurrido ese tiempo procederá la acción correspondiente ante los Tribunales ordinarios» A resolution of the council comes first: [RD:1986:1372 art. 71] «salvo que se tratare de repeler usurpaciones recientes»; «sin perjuicio de que si los hechos usurpatorios tienen apariencia de delito se pongan en conocimiento de la autoridad judicial».
    The basic act of 2003 fixes what must happen within the year: notice of the opening. -/
def recoversItself (k : LocalKind) (usurped openingNotified : Date) : Bool := PublicProperty.byItself (if k.shielded then .publicDomain else .patrimonial) usurped openingNotified

/-! ## Use of public goods -/

/-- [RD:1986:1372 art. 75] «Uso normal, el que fuere conforme con el destino principal del dominio público a que afecte.» «Uso anormal, si no fuere conforme con dicho destino.»
    [RD:1986:1372 art. 77] «El uso común especial normal de los bienes de dominio público se sujetará a licencia» [RD:1986:1372 art. 78] «El uso privativo de bienes de dominio público.» «El uso anormal de los mismos.» -/
def localTitle (u : Use) (conformsToDestination : Bool) : Title :=
  if !conformsToDestination then .concession else match u with
    | .common => .none
    | .special => .authorisation
    | .exclusive _ => .concession

/-- For the State a use that occupies ground with things easily removed needs only an authorisation up to four years; the regulation for municipalities asks for a concession from the first day. The article of the State act that draws that line is not basic. -/
theorem removable_occupation_differs (m : Nat) (h : m ≤ 48) : localTitle (.exclusive false) true = .concession ∧ (Use.exclusive false).title m = .authorisation := by
  refine ⟨rfl, ?_⟩; simp only [Use.title]; rw [ite_eq_right (by omega)]

/-- [RD:1986:1372 art. 77] «Las licencias se otorgarán directamente, salvo si por cualquier circunstancia se limitare el número de las mismas, en cuyo caso lo serán por licitación y, si no fuere posible, porque todos los autorizados hubieren de reunir las mismas condiciones, mediante sorteo.»
    [RD:1986:1372 art. 78] «Las concesiones se otorgarán previa licitación»
    `directGround`: a ground of article 93.1 of the act of 2003, which is basic law and later. Reading adopted: it opens the direct award to towns too. [L:2003:33 art. 93] «podrá acordarse el otorgamiento directo en los supuestos previstos en el artículo 137.4 de esta ley, cuando se den circunstancias excepcionales, debidamente justificadas, o en otros supuestos establecidos en las leyes» -/
def localAward (t : Title) (numberLimited allAlike directGround : Bool) : Option Award :=
  match t with
  | .none => Option.none
  | .authorisation => some (if !numberLimited then .direct else if allAlike then .lot else .competition)
  | .concession => some (if directGround then .direct else .competition)

/-- Longest concession in years by the regulation. [RD:1986:1372 art. 79] «En ningún caso podrá otorgarse concesión o licencia alguna por tiempo indefinido. El plazo de duración máximo de las concesiones será de noventa y nueve años, a no ser que por la normativa especial se señale otro menor.»
    It cannot be extended: [RD:1986:1372 art. 80] «tendrá carácter improrrogable, sin perjuicio de lo dispuesto en la normativa especial» -/
def concessionYearsByRegulation : Nat := 99

/-- Longest concession that stands. Article 93.3 of the act of 2003 is basic law for municipalities too. [L:2003:33 art. 93] «no podrá exceder de 75 años, salvo que se establezca otro menor en las normas especiales que sean de aplicación» -/
def concessionYearsMax (special : Option Nat) : Nat := min (min 75 concessionYearsByRegulation) (special.getD 75)

/-- Whether a clause on the time of a concession stands. An extension needs a special rule: the regulation makes the time *improrrogable*. -/
def concessionTermLawful (years extension : Nat) (special : Option Nat) (specialRuleAllowsExtension : Bool) : Bool :=
  decide (0 < years) && decide (years + extension ≤ concessionYearsMax special) && (extension == 0 || specialRuleAllowsExtension)

/-- Fifty years stand; fifty with ten more do not, though the sum is below seventy-five; eighty never do. -/
example : concessionTermLawful 50 0 none false = true ∧ concessionTermLawful 50 10 none false = false ∧ concessionTermLawful 80 0 none true = false := by decide

/-- FINDING: the regulation on local property still allows ninety-nine years, in force in the source, while the basic act allows seventy-five; so its number never decides a case.
    [RD:1986:1372 art. 79] «noventa y nueve años» [L:2003:33 art. df-2] «artículo 93, apartados 1, 2, 3 y 4» -/
theorem ninety_nine_never_reached (s : Option Nat) : concessionYearsMax s ≤ 75 ∧ 75 < concessionYearsByRegulation := by
  refine ⟨?_, by decide⟩; unfold concessionYearsMax; exact Nat.le_trans (Nat.min_le_left _ _) (by decide)

/-! ## Lease -/

/-- Whether the lease must go to auction. [RDLEG:1986:781 art. 83] «se regirá, en todo caso, en cuanto a su preparación y adjudicación por las normas jurídico-públicas que regulen la contratación»
    [RD:1986:1372 art. 92] «Será necesaria la realización de subasta siempre que la duración de la cesión fuera superior a cinco años o el precio estipulado exceda del 5 por 100 de los recursos ordinarios del presupuesto.» In other cases the basic rule of the act of 2003 still asks for a tender on several criteria (*concurso*), save grounds of a direct award (`PublicProperty.directContract`). -/
def leaseByAuction (months : Nat) (price ordinaryRevenue : NatCents) : Bool := decide (60 < months) || decide (5 * ordinaryRevenue < 100 * price)

/-- FINDING: for a lease of more than five years the two texts in force name different forms of award: the regulation of 1986 an auction, the basic act of 2003 a *concurso*, or a direct award on its grounds. The code gives the rule of the regulation; which one prevails is a question of rank and time that no text settles in words.
    [L:2003:33 art. 107] «se adjudicarán por concurso salvo que» [RD:1986:1372 art. 92] «Será necesaria la realización de subasta siempre que la duración de la cesión fuera superior a cinco años» -/
theorem auction_or_concurso (m : Nat) (h : 60 < m) (p r : NatCents) : leaseByAuction m p r = true ∧ PublicProperty.Rule.basic .leaseByTender1071 = true := by
  simp [leaseByAuction, h, PublicProperty.Rule.basic]

/-- Least yearly rent. Reading adopted: by the year; the article gives only the rate. [RD:1986:1372 art. 92] «En todo caso, el usuario habrá de satisfacer un canon no inferior al 6 por 100 del valor en venta de los bienes.» -/
def leastRent (saleValue : NatCents) : NatCents := (saleValue * 6 + 99) / 100

/-- So letting for nothing is never a lease under this article. -/
theorem no_free_lease (v : Nat) (h : 0 < v) : 0 < leastRent v := by show 0 < (v * 6 + 99) / 100; omega

/-! ## Sale, exchange and gift of patrimonial goods -/

inductive Buyer where
  | anyone
  /-- [RD:1986:1372 art. 115] «serán enajenadas por venta directa al propietario o propietarios colindantes o permutadas con terrenos de los mismos» -/
  | neighbourOfLeftoverPlot
  | byExchange (handedOver received : NatCents) (needShown : Bool)
  deriving DecidableEq, Repr

/-- Whether no auction is needed. [RDLEG:1986:781 art. 80] «Las enajenaciones de bienes patrimoniales habrán de realizarse por subasta pública. Se exceptúa el caso de enajenación mediante permuta con otros bienes de carácter inmobiliario.»
    [RD:1986:1372 art. 112] «previo expediente que acredite la necesidad de efectuarla y que la diferencia del valor entre los bienes que se trate de permutar no sea superior al 40 por 100 del que lo tenga mayor»
    Leftover plots: [RD:1986:1372 art. 7] «por su reducida extensión, forma irregular o emplazamiento, no fueren susceptibles de uso adecuado» -/
def Buyer.withoutAuction : Buyer → Bool
  | .anyone => false
  | .neighbourOfLeftoverPlot => true
  | .byExchange g r need => need && decide (5 * (max g r - min g r) ≤ 2 * max g r)

/-- A municipality can exchange land worth 100 only for land worth 60 or more; the State could take 50. -/
example : Buyer.withoutAuction (.byExchange 100 60 true) = true ∧ Buyer.withoutAuction (.byExchange 100 59 true) = false ∧ PublicProperty.exchangeAllowed 100 50 = true := by decide

/-- A sale of immovables by a town of the common regime. `share`: value in basis points of the ordinary revenue of the budget. -/
structure LocalSale where
  kind : LocalKind
  buyer : Buyer
  auction : Bool
  share : BasisPoints
  regime : Regime
  vote : Ballot
  /-- [RD:1986:1372 art. 118] «Será requisito previo a toda venta o permuta de bienes patrimoniales la valoración técnica de los mismos que acredite de modo fehaciente su justiprecio.» -/
  valued : Bool
  /-- [RD:1986:1372 art. 113] «se procederá a depurar la situación física y jurídica del mismo» -/
  titleCleared : Bool
  reportedToRegion : Bool
  regionAuthorises : Bool
  deriving DecidableEq, Repr

inductive LocalSaleFault where
  | inalienable | noAuction | notValued | titleNotCleared | majorityMissing | notReported | regionNotAsked
  deriving DecidableEq, Repr

/-- [RDLEG:1986:781 art. 79] «Toda enajenación, gravamen o permuta de bienes inmuebles habrá de comunicarse al órgano competente de la Comunidad Autónoma. Si su valor excediera del 25 por 100 de los recursos ordinarios del presupuesto anual de la Corporación requerirá, además, autorización de aquél.»
    [RD:1986:1372 art. 109] «No obstante, se dará cuenta al órgano competente de la Comunidad Autónoma de toda enajenación de bienes inmuebles que se produzca.» The majority is that of the statute (above 20 per cent); see `ten_or_twenty` for the regulation. -/
def LocalSale.faults (s : LocalSale) : List LocalSaleFault :=
  (if s.kind.shielded then [.inalienable] else []) ++ (if !s.auction && !s.buyer.withoutAuction then [.noAuction] else []) ++ (if !s.valued then [.notValued] else []) ++
  (if !s.titleCleared then [.titleNotCleared] else []) ++ (if !LocalGovernment.adopted s.regime (.sale s.share) s.vote then [.majorityMissing] else []) ++
  (if !s.reportedToRegion then [.notReported] else []) ++ (if 2500 < s.share ∧ !s.regionAuthorises then [.regionNotAsked] else [])

example : (LocalSale.faults ⟨.patrimonial, .anyone, true, 2000, .common, ⟨13, 6, 5, (0, 0), false⟩, true, true, true, false⟩ = [])
    ∧ (LocalSale.faults ⟨.patrimonial, .anyone, false, 2600, .common, ⟨13, 6, 5, (0, 0), false⟩, true, true, true, false⟩ = [.noAuction, .majorityMissing, .regionNotAsked])
    ∧ (LocalSale.faults ⟨.commonLand, .neighbourOfLeftoverPlot, false, 10, .common, ⟨13, 13, 0, (0, 0), false⟩, true, true, true, false⟩ = [.inalienable]) := by decide

/-- Whether the regulation alone asks for the absolute majority. [RD:1986:1372 art. 114] «las enajenaciones de bienes cuyo valor exceda del 10 por 100 de los recursos ordinarios del presupuesto deberán ser acordadas con el voto favorable de la mayoría absoluta del número legal de miembros de la Corporación» -/
def absoluteByRegulation (share : BasisPoints) : Bool := decide (1000 < share)

/-- FINDING: regulation and statute draw the line at different places. From more than ten to twenty per cent of the ordinary revenue the regulation of 1986 asks for an absolute majority and article 47.2.m of the Act for a simple one; article 47.2.o adds only matters fixed by statute.
    [L:1985:7 art. 47] «Enajenación de bienes, cuando su cuantía exceda del 20 por ciento de los recursos ordinarios de su presupuesto.» «Las restantes determinadas por la ley.» The code follows the statute. -/
theorem ten_or_twenty (share : Nat) : (absoluteByRegulation share = true ∧ (LocalGovernment.Matter.sale share).needsAbsolute .common = false) ↔ (1000 < share ∧ share ≤ 2000) := by
  simp only [absoluteByRegulation, LocalGovernment.Matter.needsAbsolute, decide_eq_true_eq, decide_true, Bool.true_and, decide_eq_false_iff_not]
  exact ⟨fun ⟨a, b⟩ => ⟨a, Nat.le_of_not_lt b⟩, fun ⟨a, b⟩ => ⟨a, Nat.not_lt_of_le b⟩⟩

/-- Free transfer. [RDLEG:1986:781 art. 79] «Los bienes inmuebles patrimoniales no podrán cederse gratuitamente salvo a Entidades o Instituciones públicas y para fines que redunden en beneficio de los habitantes del término municipal, así como a las instituciones privadas de interés público sin ánimo de lucro.»
    [RD:1986:1372 art. 109] «no podrán cederse gratuitamente sino a Entidades o Instituciones publicas»
    [RD:1986:1372 art. 110] «En todo caso, la cesión gratuita de los bienes requerirá acuerdo adoptado con el voto favorable de la mayoría absoluta del número legal de miembros de la Corporación» «Información pública por plazo no inferior a quince días.» «no son necesarios para la Entidad local ni es previsible que lo sean en los diez años inmediatos» «los bienes se hallan debidamente inscritos en concepto de patrimoniales de la Entidad local» «los bienes figuran en el inventario aprobado por la Corporación»
    Nor may the land lie in a planning scheme: «no se hallan comprendidos en ningún plan de ordenación, reforma o adaptación». -/
structure Gift where
  toPublicBody : Bool
  toNonProfitOfPublicInterest : Bool
  benefitsInhabitants : Finding
  patrimonialInRegisterAndInventory : Bool
  outsidePlanningSchemes : Bool
  regime : Regime
  vote : Ballot
  publicInformationDays : Nat
  notNeededForTenYears : Bool
  noDebtOnBudget : Bool
  forSocialHousing : Bool
  deriving DecidableEq, Repr

/-- In a large city article 123.2 of Act 7/1985 asks for a simple majority only (reading adopted: it goes before the regulation).
    The proof that no debt is pending is spared for land given to build social housing: [RD:1986:1372 art. 110] «la cesión gratuita no precisará el cumplimiento del requisito d) del párrafo precedente» -/
def Gift.valid (g : Gift) : Option Bool :=
  if (g.toPublicBody || g.toNonProfitOfPublicInterest) && g.patrimonialInRegisterAndInventory && g.outsidePlanningSchemes && LocalGovernment.adopted g.regime .freeTransferToPublicBody g.vote && decide (15 ≤ g.publicInformationDays) && g.notNeededForTenYears && (g.noDebtOnBudget || g.forSocialHousing)
  then g.benefitsInhabitants.decide true false else some false

/-- A gift to a firm or a private person is not allowed whatever the council votes. -/
theorem no_gift_to_private_profit (g : Gift) (a : g.toPublicBody = false) (b : g.toNonProfitOfPublicInterest = false) : g.valid = some false := by simp [Gift.valid, a, b]

/-- A public square cannot be given away before it has become patrimonial and is registered so. -/
theorem no_gift_of_public_land (g : Gift) (a : g.patrimonialInRegisterAndInventory = false) : g.valid = some false := by simp [Gift.valid, a]

/-- Reversion. [RD:1986:1372 art. 111] «Si los bienes cedidos no fuesen destinados al uso dentro del plazo señalado en el acuerdo de cesión o dejasen de serlo posteriormente se considerará resuelta la cesión y revertirán aquéllos a la Corporación local»
    «Si en el acuerdo de cesión no se estipula otra cosa, se entenderá que los fines para los cuales se hubieran otorgado deberán cumplirse en el plazo máximo de cinco años, debiendo mantenerse su destino durante los treinta años siguientes.»
    `agreed`: years to begin and years to keep, if the agreement sets them. The aim ended on `ended`. Reading adopted: the thirty years run from the day the aim was begun. -/
def reverts (gift : Date) (agreed : Option (Nat × Nat)) (begun ended : Option Date) (today : Date) : Bool :=
  let (start, keep) := agreed.getD (5, 30)
  match begun with
  | none => decide (gift.addYears start < today)
  | some b => decide (gift.addYears start < b) || (match ended with | some e => decide (e < b.addYears keep) | none => false)

/-- Land given in 2015 for a school: not built by 2021 it returns; built in 2018 and closed in 2040 it returns too; closed in 2049 it does not. -/
example : reverts ⟨2015, 5, 4⟩ none none none ⟨2021, 1, 1⟩ = true ∧ reverts ⟨2015, 5, 4⟩ none (some ⟨2018, 9, 1⟩) (some ⟨2040, 6, 30⟩) ⟨2041, 1, 1⟩ = true
    ∧ reverts ⟨2015, 5, 4⟩ none (some ⟨2018, 9, 1⟩) (some ⟨2049, 6, 30⟩) ⟨2050, 1, 1⟩ = false := by decide

/-- Rights of third persons on public or common goods end by administrative act, with or without compensation as the law of the title says.
    [RD:1986:1372 art. 120] «se efectuará por las Corporaciones, en todo caso, por vía administrativa, mediante el ejercicio de sus facultades coercitivas, previa indemnización o sin ella, según proceda, con arreglo a derecho» -/
def endsByItsOwnAct (k : LocalKind) : Bool := k.shielded

/-- A town registers its land on the certificate of its own secretary, with the force of a public deed.
    [RDLEG:1986:781 art. 85] «siendo suficiente a tal efecto la certificación que, con relación al inventario aprobado por la respectiva Corporación, expida el Secretario, con el visto bueno del Alcalde o Presidente y que producirá iguales efectos que una escritura pública» -/
def registrationTitle (publicDeed secretaryCertificate mayorApproval inInventory : Bool) : Bool := publicDeed || (secretaryCertificate && mayorApproval && inInventory)

end SpanishLaw.Public.LocalProperty
