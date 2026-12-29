import SpanishLaw.Core.Sources
import SpanishLaw.Core.Money
import SpanishLaw.Family.Marriage
import SpanishLaw.Family.Support

/-!
# Property of the spouses

Civil Code, artt. 1315-1444: marriage settlements (*capitulaciones*), the family home, contracts between spouses, community of acquisitions
(*sociedad de gananciales*), participation in gains, separation of property. The law of some regions has its own regimes: the answers that a
regional law can change go through `CivilLaw.answer`.

COVERS CC 1315-1444
LEFT OUT CC 1318: precautionary measures against a spouse who does not contribute
LEFT OUT CC 1332: note on the deed that was changed
LEFT OUT CC 1337: reference to the ordinary rules on gifts
LEFT OUT CC 1340: warranty of the donor
LEFT OUT CC 1343: revocation of gifts made for the marriage
LEFT OUT CC 1349, 1350: usufruct and heads of cattle
LEFT OUT CC 1360: increase of a business
LEFT OUT CC 1371: gambling losses already paid
LEFT OUT CC 1380: legacy of a common thing
LEFT OUT CC 1383: duty to inform each other
LEFT OUT CC 1385: who exercises claims
LEFT OUT CC 1402: rights of creditors, by reference to the rules on inheritance
LEFT OUT CC 1405: claim between the spouses paid in common goods
LEFT OUT CC 1408-1410: support during the liquidation, several marriages, reference to the rules on inheritance
LEFT OUT CC 1413, 1414: reference to the rules of separation; joint purchase under participation
LEFT OUT CC 1421: valuation of the initial estate
LEFT OUT CC 1425, 1426: valuation of the final estate; claims between the spouses
LEFT OUT CC 1432, 1433: payment of the claim in goods, challenge of gifts
LEFT OUT CC 1436: entry of the judgment in the registers
LEFT OUT CC 1439: management of the other's property
LEFT OUT CC 1442: insolvency
-/

namespace SpanishLaw.Family.PropertyRegime

open SpanishLaw.Core SpanishLaw.Family.Marriage

/-! ## Which regime -/

inductive Regime where
  | community        -- sociedad de gananciales
  | participation    -- régimen de participación
  | separation       -- separación de bienes
  | other            -- another one that the spouses wrote down
  deriving DecidableEq, Repr

/-- What the settlement says on the regime. -/
inductive Clause where
  | chooses (r : Regime)
  /-- Only that the community shall not apply. -/
  | excludesCommunity
  /-- Nothing on the regime. -/
  | silent
  deriving DecidableEq, Repr

/-- The facts of a settlement.
    [CC art. 1325] «En capitulaciones matrimoniales podrán los otorgantes estipular, modificar o sustituir el régimen económico de su matrimonio o cualesquiera
    otras disposiciones por razón del mismo.»
    [CC art. 1326] «Las capitulaciones matrimoniales podrán otorgarse antes o después de celebrado el matrimonio.» -/
structure Settlement where
  signed : Date
  publicDeed : Bool
  clause : Clause
  deriving Repr

/-- Whether the settlement has effect for a marriage of the day `married`.
    [CC art. 1327] «Para su validez, las capitulaciones habrán de constar en escritura pública.»
    [CC art. 1334] «Todo lo que se estipule en capitulaciones bajo el supuesto de futuro matrimonio quedará sin efecto en el caso de no contraerse en el plazo de un
    año.»
    [CC art. 1335] «La invalidez de las capitulaciones matrimoniales se regirá por las reglas generales de los contratos. Las consecuencias de la anulación no
    perjudicarán a terceros de buena fe.» Reading adopted: the year runs from the deed. A settlement signed after the wedding has effect too, but its regime rules only from
    then on (`communityBegins`, `changeBindsThird`). -/
def Settlement.effective (s : Settlement) (married : Date) : Bool := s.publicDeed && decide (married ≤ civilExpiry s.signed (.years 1))

/-- The regime of the marriage under the Code, from the wedding or from a later settlement; `none` where a regional law can have another default or other limits.
    [CC art. 1315] «El régimen económico del matrimonio será el que los cónyuges estipulen en capitulaciones matrimoniales, sin otras limitaciones que las
    establecidas en este Código.»
    [CC art. 1316] «A falta de capitulaciones o cuando éstas sean ineficaces, el régimen será el de la sociedad de gananciales.»
    [CC art. 1435] «Existirá entre los cónyuges separación de bienes. 1.° Cuando así lo hubiesen convenido. 2.° Cuando los cónyuges hubieren pactado en
    capitulaciones matrimoniales que no regirá entre ellos la sociedad de gananciales, sin expresar las reglas por que hayan de regirse sus bienes.» -/
def regime (l : CivilLaw) (s : Option Settlement) (married : Date) : Option Regime :=
  l.answer <| match s with
    | none => .community
    | some s =>
        if s.effective married then
          match s.clause with
          | .chooses r => r
          | .excludesCommunity => .separation
          | .silent => .community
        else .community

/-- A private paper that chooses separation leaves the spouses in the community, as if there were none. -/
theorem private_settlement_is_nothing (d m : Date) (c : Clause) :
    regime .common (some ⟨d, false, c⟩) m = regime .common none m := by simp [regime, Settlement.effective, CivilLaw.answer]

/-- The Code does not answer for spouses under a regional law. -/
theorem regional_not_answered (s : Option Settlement) (m : Date) : regime .regional s m = none := rfl

/-- Separation agreed on 3 March 2025: a wedding on 3 March 2026 keeps it, one day later the community rules. -/
theorem settlement_lapses :
    regime .common (some ⟨⟨2025, 3, 3⟩, true, .excludesCommunity⟩) ⟨2026, 3, 3⟩ = some .separation ∧
    regime .common (some ⟨⟨2025, 3, 3⟩, true, .excludesCommunity⟩) ⟨2026, 3, 4⟩ = some .community := by decide

/-- A single clause. [CC art. 1328] «Será nula cualquier estipulación contraria a las Leyes o a las buenas costumbres o limitativa de la igualdad de derechos que
    corresponda a cada cónyuge.» -/
structure ClauseReview where
  againstLaw : Finding
  againstMorals : Finding
  limitsEqualRights : Finding
  deriving DecidableEq, Repr

def ClauseReview.void (c : ClauseReview) : Option Bool :=
  if c.againstLaw == .established || c.againstMorals == .established || c.limitsEqualRights == .established then some true
  else if c.againstLaw == .denied && c.againstMorals == .denied && c.limitsEqualRights == .denied then some false
  else none

/-- Whether a later change binds. `others`: persons who took part in the settlement, still live, and gave rights that the change touches.
    [CC art. 1331] «Para que sea válida la modificación de las capitulaciones matrimoniales deberá realizarse con la asistencia y concurso de las personas que en
    éstas intervinieron como otorgantes si vivieren y la modificación afectare a derechos concedidos por tales personas.» -/
def changeValid (publicDeed : Bool) (othersTookPart : List Bool) : Bool := publicDeed && othersTookPart.all id

/-- Whether a change of regime during the marriage can be held against a third party.
    [CC art. 1317] «La modificación del régimen económico matrimonial realizada durante el matrimonio no perjudicará en ningún caso los derechos ya adquiridos por
    terceros.»
    [CC art. 1333] «En toda inscripción de matrimonio en el Registro Civil se hará mención, en su caso, de las capitulaciones matrimoniales que se hubieren otorgado, así
    como de los pactos, resoluciones judiciales y demás hechos que modifiquen el régimen económico del matrimonio.»
    [L:2011:20 art. 60] «Sin perjuicio de lo previsto en el artículo 1333 del Código Civil, en ningún caso el tercero de buena fe resultará perjudicado sino desde la
    fecha de la inscripción del régimen económico matrimonial o de sus modificaciones.» -/
def changeBindsThird (rightAcquired : Date) (changed : Date) (registered : Option Date) (goodFaith : Bool) : Bool :=
  decide (changed ≤ rightAcquired) && (!goodFaith || match registered with
    | none => false
    | some r => decide (r ≤ rightAcquired))

/-- Good faith or not, registered or not: no change reaches a right acquired before it. -/
theorem acquired_rights_safe (a c : Date) (r : Option Date) (g : Bool) (h : a < c) : changeBindsThird a c r g = false := by
  have : ¬ c ≤ a := by
    intro k
    have h1 : a.toEpochDays < c.toEpochDays := h
    have h2 : c.toEpochDays ≤ a.toEpochDays := k
    omega
  simp [changeBindsThird, this]

/-- Consent needed for a settlement by a minor who is not emancipated.
    [CC art. 1329] «El menor no emancipado que con arreglo a la Ley pueda casarse podrá otorgar capitulaciones, pero necesitará el concurso y consentimiento de sus
    padres o tutor, salvo que se limite a pactar el régimen de separación o el de participación.»
    [CC art. 1338] «El menor no emancipado que con arreglo a la Ley pueda casarse, también puede en capitulaciones matrimoniales o fuera de ellas hacer donaciones por
    razón de su matrimonio, con la autorización de sus padres o del tutor.» -/
def minorSettlementValid (canMarry : Bool) (parentsConsent : Bool) (r : Regime) : Bool :=
  canMarry && (parentsConsent || r == .separation || r == .participation)

/-- FINDING: artt. 1329 and 1338 give rules for a person whom the Code no longer knows: [CC art. 1329] «El menor no emancipado que con
    arreglo a la Ley pueda casarse». Under the Code there is no such person any more: art. 46 bars every minor who is not emancipated, and no dispensation of art. 48 lifts that bar.
    Both articles are dead letter. -/
theorem no_unemancipated_minor_can_marry (p : Party) (on : Date) (hm : p.minor on = true) (he : p.emancipated = false) (ds : List Impediment) :
    mayMarry (p.impediments on) ds = false :=
  no_dispensation_for_the_others _ ds .notEmancipated (by simp [Party.impediments, hm, he]) rfl

/-! ## Rules for every regime -/

/-- What is sold, mortgaged or given away. -/
inductive Asset where
  /-- Rights over the family's habitual home, or furniture of ordinary use in it. -/
  | familyHome
  | otherOwn
  deriving DecidableEq, Repr

/-- Whether the spouse who alone owns the thing can dispose of it alone.
    [CC art. 1320] «Para disponer de los derechos sobre la vivienda habitual y los muebles de uso ordinario de la familia, aunque tales derechos pertenezcan a uno solo de los
    cónyuges, se requerirá el consentimiento de ambos o, en su caso, autorización judicial.» -/
def ownerMayDispose (l : CivilLaw) (a : Asset) (otherConsents courtAuthorises : Bool) : Option Bool :=
  l.answer (match a with
    | .familyHome => otherConsents || courtAuthorises
    | .otherOwn => true)

/-- A lawsuit of a spouse without sufficient means. -/
inductive Lawsuit where
  | againstSpouse (badFaithOrRecklessness : Bool)
  | againstThird (forTheGoodOfTheFamily : Bool)
  deriving DecidableEq, Repr

/-- Who bears the necessary costs in the end. -/
inductive CostsBorneBy where
  | litigant | common | otherSpouse
  deriving DecidableEq, Repr

/-- [CC art. 1318] «Cuando un cónyuge carezca de bienes propios suficientes, los gastos necesarios causados en litigios que sostenga contra el otro cónyuge sin mediar mala fe o temeridad, o contra
    tercero si redundan en provecho de la familia, serán a cargo del caudal común y, faltando éste, se sufragarán a costa de los bienes propios del otro cónyuge cuando la posición
    económica de éste impida al primero, por imperativo de la Ley de Enjuiciamiento Civil, la obtención del beneficio de justicia gratuita.» -/
def Lawsuit.costs (l : Lawsuit) (ownMeansEnough commonFunds otherSpouseBarsLegalAid : Bool) : CostsBorneBy :=
  let covered := match l with
    | .againstSpouse bad => !bad
    | .againstThird family => family
  if ownMeansEnough || !covered then .litigant
  else if commonFunds then .common
  else if otherSpouseBarsLegalAid then .otherSpouse
  else .litigant

/-- Under separation, without common funds, a spouse can have to pay for the lawsuit against himself; not for one brought in bad faith. -/
theorem paying_the_opponent : Lawsuit.costs (.againstSpouse false) false false true = .otherSpouse ∧
    Lawsuit.costs (.againstSpouse true) false true true = .litigant ∧ Lawsuit.costs (.againstThird false) false true true = .litigant := by decide

/-- Whether a thing in the home goes to the surviving spouse on top of the share, whatever the regime.
    [CC art. 1321] «Fallecido uno de los cónyuges, las ropas, el mobiliario y enseres que constituyan el ajuar de la vivienda habitual común de los esposos se entregarán al que sobreviva, sin
    computárselo en su haber. No se entenderán comprendidos en el ajuar las alhajas, objetos artísticos, históricos y otros de extraordinario valor.» -/
def survivorTakes (householdGoodsOfCommonHome jewelArtHistoricOrExtraordinary : Bool) : Bool :=
  householdGoodsOfCommonHome && !jewelArtHistoricOrExtraordinary

/-- The fate of an act done without the consent that the law asks for.
    [CC art. 1322] «Cuando la Ley requiera para un acto de administración o disposición que uno de los cónyuges actúe con el consentimiento del otro, los realizados sin él y
    que no hayan sido expresa o tácitamente confirmados podrán ser anulados a instancia del cónyuge cuyo consentimiento se haya omitido o de sus herederos. No
    obstante, serán nulos los actos a título gratuito sobre bienes comunes si falta, en tales casos, el consentimiento del otro cónyuge.» -/
inductive Fate where
  | valid
  | voidable
  | void
  deriving DecidableEq, Repr

def withoutConsent (gratuitous commonProperty confirmed : Bool) : Fate :=
  if gratuitous && commonProperty then .void else if confirmed then .valid else .voidable

/-- Confirmation saves the sale, never the gift, of common property; a gift of one's own home without consent is only voidable. -/
theorem confirmation (c : Bool) :
    withoutConsent true true c = .void ∧ withoutConsent false true true = .valid ∧ withoutConsent true false false = .voidable := by cases c <;> decide

/-- Whether the buyer of a home sold without consent keeps it.
    [CC art. 1320] «La manifestación errónea o falsa del disponente sobre el carácter de la vivienda no perjudicará al adquirente de buena fe.» -/
def homeBuyerSafe (sellerDeniedItIsFamilyHome goodFaith : Bool) : Bool := sellerDeniedItIsFamilyHome && goodFaith

/-- Last day to ask for annulment of an act done without the consent of the other.
    [CC art. 1301] «La acción de nulidad caducará a los cuatro años.» «5.º Si la acción se dirigiese a invalidar actos o contratos realizados por uno de los cónyuges sin
    consentimiento del otro, cuando este consentimiento fuere necesario, desde el día de la disolución de la sociedad conyugal o del matrimonio salvo que antes
    hubiese tenido conocimiento suficiente de dicho acto o contrato.» `none`: no term is running yet. -/
def annulmentUntil (dissolved knew : Option Date) : Option Date :=
  match dissolved, knew with
  | none, none => none
  | some d, none => some (civilExpiry d (.years 4))
  | none, some d => some (civilExpiry d (.years 4))
  | some d, some k => some (civilExpiry (Date.min d k) (.years 4))

/-- A spouse who knows nothing loses nothing while the marriage and the community last. -/
theorem ignorance_and_marriage : annulmentUntil none none = none := rfl

/-- Debts for the ordinary needs of the family.
    [CC art. 1319] «Cualquiera de los cónyuges podrá realizar los actos encaminados a atender las necesidades ordinarias de la familia, encomendadas a su cuidado,
    conforme al uso del lugar y a las circunstancias de la misma. De las deudas contraídas en el ejercicio de esta potestad responderán solidariamente los bienes
    comunes y los del cónyuge que contraiga la deuda y, subsidiariamente, los del otro cónyuge.»
    [CC art. 1440] «Las obligaciones contraídas por cada cónyuge serán de su exclusiva responsabilidad. En cuanto a las obligaciones contraídas en el ejercicio de la
    potestad doméstica ordinaria responderán ambos cónyuges en la forma determinada por los artículos 1.319 y 1.438 de este Código.» -/
inductive Reach where
  | direct        -- the creditor can go for it at once
  | subsidiary    -- only when the others do not suffice
  | none
  deriving DecidableEq, Repr

/-- Contracts between the spouses, by the kind of contract: all are open.
    [CC art. 1323] «Los cónyuges podrán transmitirse por cualquier título bienes y derechos y celebrar entre sí toda clase de contratos.»
    [CC art. 1458] «Los cónyuges podrán venderse bienes recíprocamente.» -/
inductive SpousalContract where
  | sale | gift | loan | partnership | other
  deriving DecidableEq, Repr

def SpousalContract.allowed (_ : SpousalContract) : Bool := true

/-- Whom the admission that a thing belongs to the other spouse binds by itself.
    [CC art. 1324] «Para probar entre cónyuges que determinados bienes son propios de uno de ellos, será bastante la confesión del otro, pero tal confesión por sí sola no
    perjudicará a los herederos forzosos del confesante, ni a los acreedores, sean de la comunidad o de cada uno de los cónyuges.» -/
inductive Affected where
  | spouses | forcedHeirs | creditors
  deriving DecidableEq, Repr

def admissionBinds : Affected → Bool
  | .spouses => true
  | .forcedHeirs | .creditors => false

/-- Gifts for the marriage: what future spouses can give one another.
    [CC art. 1336] «Son donaciones por razón de matrimonio las que cualquier persona hace, antes de celebrarse, en consideración al mismo y en favor de uno o de los dos
    esposos.»
    [CC art. 1341] «Por razón de matrimonio los futuros esposos podrán donarse bienes presentes. Igualmente podrán donarse antes del matrimonio en capitulaciones bienes
    futuros, sólo para el caso de muerte, y en la medida marcada por las disposiciones referentes a la sucesión testada.»
    [CC art. 1342] «Quedarán sin efecto las donaciones por razón de matrimonio si no llegara a contraerse en el plazo de un año.» -/
def giftForMarriageValid (futureProperty inSettlement onlyOnDeath : Bool) (giftDay : Date) (married : Option Date) : Bool :=
  (!futureProperty || (inSettlement && onlyOnDeath)) && match married with
    | none => false
    | some m => decide (giftDay ≤ m) && decide (m ≤ civilExpiry giftDay (.years 1))

/-! ## Community: what belongs to whom -/

inductive Owner where
  | privateOf     -- privativo
  | common        -- ganancial
  deriving DecidableEq, Repr

/-- How a thing came to a spouse. Purchases with money of both kinds are in `Purchase`. -/
inductive Origin where
  | ownedBefore
  | gratuitous
  /-- Bought with private money or in place of private property. -/
  | replacesPrivate
  | rightOfRedemption (commonRight : Bool)
  | inherentToPerson
  | compensationForPersonOrPrivateGoods
  | personalEffects (extraordinaryValue : Bool)
  | toolsOfTrade (partOfCommonBusiness : Bool)
  | work
  | fruits
  | boughtWithCommonMoney
  | instalmentOfPrivateClaim
  | gambling
  | businessFoundedWithCommonMoney
  | sharesFromPrivateShares
  /-- Given or left to both together without shares. -/
  | giftToBoth (acceptedByBoth donorSaysOtherwise : Bool)
  /-- Nobody can prove where it comes from. -/
  | unproven
  deriving DecidableEq, Repr

/-- `none`: the articles below leave the case to the other rules.
    [CC art. 1346] «Son privativos de cada uno de los cónyuges: 1.° Los bienes, animales y derechos que le pertenecieran al comenzar la sociedad. 2.° Los que adquiera después por
    título gratuito. 3.° Los adquiridos a costa o en sustitución de bienes privativos. 4.° Los adquiridos por derecho de retracto perteneciente a uno solo de los
    cónyuges. 5.° Los bienes y derechos patrimoniales inherentes a la persona y los no transmisibles ínter vivos. 6.° El resarcimiento por daños inferidos a la persona de
    uno de los cónyuges o a sus bienes privativos. 7.° Las ropas y objetos de uso personal que no sean de extraordinario valor. 8.° Los instrumentos necesarios para el
    ejercicio de la profesión u oficio, salvo cuando éstos sean parte integrante o pertenencias de un establecimiento o explotación de carácter común.»
    [CC art. 1347] «Son bienes gananciales: 1.° Los obtenidos por el trabajo o la industria de cualquiera de los cónyuges. 2.° Los frutos, rentas o intereses que produzcan
    tanto los bienes privativos como los gananciales. 3.° Los adquiridos a título oneroso a costa del caudal común, bien se haga la adquisición para la comunidad, bien
    para uno solo de los esposos. 4.° Los adquiridos por derecho de retracto de carácter ganancial, aun cuando lo fueran con fondos privativos, en cuyo caso la sociedad
    será deudora del cónyuge por el valor satisfecho. 5.° Las Empresas y establecimientos fundados durante la vigencia de la sociedad por uno cualquiera de los cónyuges
    a expensas de los bienes comunes.»
    [CC art. 1348] «no serán gananciales las sumas que se cobren en los plazos vencidos durante el matrimonio, sino que se estimarán capital de uno u otro cónyuge»
    [CC art. 1351] «Las ganancias obtenidas por cualquiera de los cónyuges en el juego o las procedentes de otras causas que eximan de la restitución pertenecerán a la
    sociedad de gananciales.»
    [CC art. 1352] «Las nuevas acciones u otros títulos o participaciones sociales suscritos como consecuencia de la titularidad de otros privativos serán también
    privativos.»
    [CC art. 1353] «Los bienes donados o dejados en testamento a los cónyuges conjuntamente y sin especial designación de partes, constante la sociedad, se entenderán
    gananciales, siempre que la liberalidad fuera aceptada por ambos y el donante o testador no hubiere dispuesto lo contrario.»
    [CC art. 1361] «Se presumen gananciales los bienes existentes en el matrimonio mientras no se pruebe que pertenecen privativamente a uno de los dos cónyuges.» -/
def Origin.owner : Origin → Option Owner
  | .ownedBefore | .gratuitous | .replacesPrivate | .inherentToPerson | .compensationForPersonOrPrivateGoods
  | .instalmentOfPrivateClaim | .sharesFromPrivateShares => some .privateOf
  | .rightOfRedemption c => some (if c then .common else .privateOf)
  | .personalEffects x => if x then none else some .privateOf
  | .toolsOfTrade p => if p then none else some .privateOf
  | .work | .fruits | .boughtWithCommonMoney | .gambling | .businessFoundedWithCommonMoney | .unproven => some .common
  | .giftToBoth a d => if a && !d then some .common else none

/-- Income of private property is common although the property stays private. -/
theorem fruits_leave_the_estate : Origin.owner .fruits = some .common ∧ Origin.owner .ownedBefore = some .privateOf := by decide

/-- Gifts to both spouses: before the marriage an ordinary co-ownership in halves, during the community common property.
    [CC art. 1339] «Los bienes donados conjuntamente a los esposos pertenecerán a ambos en pro indiviso ordinario y por partes iguales, salvo que el donante haya dispuesto
    otra cosa.» -/
inductive JointGift where
  | ordinaryHalves
  | communityProperty
  deriving DecidableEq, Repr

def jointGift (forTheMarriageBeforeIt : Bool) : JointGift := if forTheMarriageBeforeIt then .ordinaryHalves else .communityProperty

/-! ### Purchases with private and common money -/

/-- A purchase against a price, in cents. -/
structure Purchase where
  commonMoney : NatCents
  privateMoney : NatCents
  /-- `some true` if it is paid in instalments and the first payment was common money, `some false` if private; `none` without deferred price. -/
  firstInstalmentCommon : Option Bool
  /-- Bought in instalments by one spouse before the community began. -/
  beforeCommunity : Bool
  isFamilyHome : Bool
  /-- The spouses attribute it to the community. -/
  attributedToCommunity : Bool
  deriving DecidableEq, Repr

def Purchase.price (p : Purchase) : NatCents := p.commonMoney + p.privateMoney

/-- Who owns what is bought: all common, all private, or both in proportion to what each paid. -/
inductive Shares where
  | allCommon
  | allPrivate
  | inProportion
  deriving DecidableEq, Repr

/-- [CC art. 1354] «Los bienes adquiridos mediante precio o contraprestación, en parte ganancial y en parte privativo, corresponderán pro indiviso a la sociedad de
    gananciales y al cónyuge o cónyuges en proporción al valor de las aportaciones respectivas.»
    [CC art. 1355] «Podrán los cónyuges, de común acuerdo, atribuir la condición de gananciales a los bienes que adquieran a título oneroso durante el matrimonio, cualquiera
    que sea la procedencia del precio o contraprestación y la forma y plazos en que se satisfaga. Si la adquisición se hiciere en forma conjunta y sin atribución de
    cuotas, se presumirá su voluntad favorable al carácter ganancial de tales bienes.»
    [CC art. 1356] «Los bienes adquiridos por uno de los cónyuges, constante la sociedad por precio aplazado, tendrán naturaleza ganancial si el primer desembolso tuviera tal
    carácter, aunque los plazos restantes se satisfagan con dinero privativo. Si el primer desembolso tuviere carácter privativo, el bien será de esta naturaleza.»
    [CC art. 1357] «Los bienes comprados a plazos por uno de los cónyuges antes de comenzar la sociedad tendrán siempre carácter privativo, aun cuando la totalidad o parte
    del precio aplazado se satisfaga con dinero ganancial. Se exceptúan la vivienda y ajuar familiares, respecto de los cuales se aplicará el artículo 1.354.» -/
def Purchase.shares (p : Purchase) : Shares :=
  if p.beforeCommunity then (if p.isFamilyHome then .inProportion else .allPrivate)
  else if p.attributedToCommunity then .allCommon
  else match p.firstInstalmentCommon with
    | some true => .allCommon
    | some false => .allPrivate
    | none => .inProportion

/-- What the community gets out of a sale for `v`, whole cents. -/
def Purchase.commonPartOf (p : Purchase) (v : NatCents) : NatCents :=
  match p.shares with
  | .allCommon => v
  | .allPrivate => 0
  | .inProportion => v * p.commonMoney / p.price

/-- What is to be paid back in the liquidation, before it is brought up to date.
    [CC art. 1358] «habrá de reembolsarse el valor satisfecho a costa, respectivamente, del caudal común o del propio, mediante el reintegro de su importe actualizado al tiempo
    de la liquidación» -/
def Purchase.owedToCommunity (p : Purchase) : NatCents := if p.shares = .allPrivate then p.commonMoney else 0
def Purchase.owedToSpouse (p : Purchase) : NatCents := if p.shares = .allCommon then p.privateMoney else 0

/-- Nobody is owed anything where the thing is shared, and never both sides at once. -/
theorem one_reimbursement (p : Purchase) : p.owedToCommunity = 0 ∨ p.owedToSpouse = 0 := by
  unfold Purchase.owedToCommunity Purchase.owedToSpouse
  cases p.shares <;> simp

/-- FINDING: for a thing bought in instalments during the community the first payment, however small, decides on the whole. A flat for 300 000 euros, one cent of
    private money first and the rest from the community, sold for 500 000: it is private, and the community gets back what it paid; had the cent been paid last,
    everything would be common. In a purchase without deferred price each cent counts in proportion. -/
theorem first_cent_decides :
    let private_first : Purchase := ⟨euros 300000 - 1, 1, some false, false, false, false⟩
    let private_last : Purchase := { private_first with firstInstalmentCommon := some true }
    let at_once : Purchase := { private_first with firstInstalmentCommon := none }
    private_first.commonPartOf (euros 500000) + private_first.owedToCommunity = euros 300000 - 1 ∧
    private_last.commonPartOf (euros 500000) - private_last.owedToSpouse = euros 500000 - 1 ∧
    at_once.commonPartOf (euros 500000) = euros 500000 - 2 := by decide

/-- FINDING: the family home bought in instalments before the marriage is shared in proportion to the payments, the one bought during the marriage is not: there the
    first payment decides, because the exception for the home stands only in art. 1357. -/
theorem home_before_and_after (c q : NatCents) (f : Bool) :
    (Purchase.mk c q (some f) true true false).shares = .inProportion ∧
    (Purchase.mk c q (some f) false true false).shares ≠ .inProportion := by cases f <;> simp [Purchase.shares]

/-- Works on a thing follow the thing; the community has a claim for the rise in value of private property.
    [CC art. 1359] «Las edificaciones, plantaciones y cualesquiera otras mejoras que se realicen en los bienes gananciales y en los privativos tendrán el carácter correspondiente a
    los bienes a que afecten, sin perjuicio del reembolso del valor satisfecho. No obstante, si la mejora hecha en bienes privativos fuese debida a la inversión de fondos
    comunes o a la actividad de cualquiera de los cónyuges, la sociedad será acreedora del aumento del valor que los bienes tengan como consecuencia de la mejora, al
    tiempo de la disolución de la sociedad o de la enajenación del bien mejorado.» -/
def improvementClaim (thing : Owner) (commonMoneyOrWork : Bool) (riseInValue : NatCents) : NatCents :=
  if thing = .privateOf ∧ commonMoneyOrWork = true then riseInValue else 0

/-! ## Community: debts -/

inductive Debt where
  /-- For the ordinary needs of the family (art. 1319). -/
  | household
  /-- In the management or disposal of common property that belongs to the spouse who acts. -/
  | managementOfCommon
  /-- In the profession, art or trade, or the ordinary administration of one's own property. -/
  | professionOrOwnAdministration
  | bothTogether
  | withExpressConsent
  /-- By one spouse in a separation in fact, for children at the charge of the community. -/
  | childrenInSeparation
  /-- Liability in tort for conduct to the benefit of the community or in the administration of property. -/
  | tortForCommunity (intentOrGrossFault : Bool)
  /-- Lost and not paid in a game for which the law gives an action. -/
  | gamblingUnpaid
  /-- Any other debt of one spouse. -/
  | own
  deriving DecidableEq, Repr

inductive Estate where
  | common | debtor | otherSpouse
  deriving DecidableEq, Repr

/-- What the creditor of one spouse can reach. For a debt of both, `debtor` and `otherSpouse` are the two of them.
    [CC art. 1365] «Los bienes gananciales responderán directamente frente al acreedor de las deudas contraídas por un cónyuge: 1.° En el ejercicio de la potestad doméstica o de la
    gestión o disposición de gananciales, que por ley o por capítulos le corresponda. 2.º En el ejercicio de la profesión, arte u oficio o en la administración ordinaria
    de los propios bienes.»
    [CC art. 1366] «Las obligaciones extracontractuales de un cónyuge, consecuencia de su actuación en beneficio de la sociedad conyugal o en el ámbito de la administración de los
    bienes, serán de la responsabilidad y cargo de aquélla, salvo si fuesen debidas a dolo o culpa grave del cónyuge deudor.»
    [CC art. 1367] «Los bienes gananciales responderán en todo caso de las obligaciones contraídas por los dos cónyuges conjuntamente o por uno de ellos con el consentimiento
    expreso del otro.»
    [CC art. 1368] «También responderán los bienes gananciales de las obligaciones contraídas por uno solo de los cónyuges en caso de separación de hecho para atender a los
    gastos de sostenimiento, previsión y educación de los hijos que estén a cargo de la sociedad de gananciales.»
    [CC art. 1369] «De las deudas de un cónyuge que sean, además, deudas de la sociedad responderán también solidariamente los bienes de ésta.»
    [CC art. 1372] «De lo perdido y no pagado por alguno de los cónyuges en los juegos en que la ley concede acción para reclamar lo que se gane responden exclusivamente los
    bienes privativos del deudor.»
    [CC art. 1373] «Cada cónyuge responde con su patrimonio personal de las deudas propias y, si sus bienes privativos no fueran suficientes para hacerlas efectivas, el acreedor podrá
    pedir el embargo de bienes gananciales, que será inmediatamente notificado al otro cónyuge y éste podrá exigir que en la traba se sustituyan los bienes comunes por la
    parte que ostenta el cónyuge deudor en la sociedad conyugal, en cuyo caso el embargo llevará consigo la disolución de aquélla.» -/
def Debt.reach (d : Debt) (e : Estate) : Reach :=
  match e, d with
  | .debtor, _ => .direct
  | .common, .gamblingUnpaid => .none
  | .common, .own | .common, .tortForCommunity true => .subsidiary
  | .common, _ => .direct
  | .otherSpouse, .household => .subsidiary
  | .otherSpouse, .bothTogether => .direct
  | .otherSpouse, _ => .none

/-- Consent to the debt of the other opens the common property, not one's own. -/
theorem consent_is_not_joining : Debt.reach .withExpressConsent .common = .direct ∧ Debt.reach .withExpressConsent .otherSpouse = .none ∧
    Debt.reach .bothTogether .otherSpouse = .direct := by decide

/-- The private property of the spouse who did not act is reached only for the household and for debts of both. -/
theorem other_spouse_reached (d : Debt) : d.reach .otherSpouse ≠ .none ↔ d = .household ∨ d = .bothTogether := by
  cases d <;> simp [Debt.reach]

/-- Unpaid gambling debts are the only ones that never touch the common property. -/
theorem only_gambling_spares_common (d : Debt) : d.reach .common = .none ↔ d = .gamblingUnpaid := by
  cases d with
  | tortForCommunity b => cases b <;> simp [Debt.reach]
  | _ => simp [Debt.reach]

/-- The thing itself always answers for its price. [CC art. 1370] «Por el precio aplazado del bien ganancial adquirido por un cónyuge sin el consentimiento del otro responderá siempre el
    bien adquirido, sin perjuicio de la responsabilidad de otros bienes según las reglas de este Código.» -/
def answersForPrice (theThingItself : Bool) (d : Debt) (e : Estate) : Reach := if theThingItself then .direct else d.reach e

/-- Last day for the spouse of the debtor to choose a new community after the seizure dissolved the old one.
    [CC art. 1374] «Tras la disolución a que se refiere el artículo anterior se aplicará el régimen de separación de bienes, salvo que, en el plazo de tres meses, el cónyuge del
    deudor opte en documento público por el comienzo de una nueva sociedad de gananciales.» -/
def newCommunityUntil (dissolved : Date) : Date := civilExpiry dissolved (.months 3)

def regimeAfterSeizure (dissolved : Date) (choice : Option Date) (publicDocument : Bool) : Regime :=
  match choice with
  | some c => if publicDocument && decide (c ≤ newCommunityUntil dissolved) then .community else .separation
  | none => .separation

/-- Expenses that the community bears in the end, and claims for what was paid from the wrong estate.
    [CC art. 1362] «Serán de cargo de la sociedad de gananciales los gastos que se originen por alguna de las siguientes causas: 1.ª El sostenimiento de la familia, la alimentación y
    educación de los hijos comunes» «La alimentación y educación de los hijos de uno solo de los cónyuges correrá a cargo de la sociedad de gananciales cuando convivan en el
    hogar familiar. En caso contrario, los gastos derivados de estos conceptos serán sufragados por la sociedad de gananciales, pero darán lugar a reintegro en el momento de
    la liquidación. 2.ª La adquisición, tenencia y disfrute de los bienes comunes. 3.ª La administración ordinaria de los bienes privativos de cualquiera de los cónyuges.
    4.ª La explotación regular de los negocios o el desempeño de la profesión, arte u oficio de cada cónyuge.»
    [CC art. 1363] «Serán también de cargo de la sociedad las cantidades donadas o prometidas por ambos cónyuges de común acuerdo»
    [CC art. 1364] «El cónyuge que hubiere aportado bienes privativos para los gastos o pagos que sean de cargo de la sociedad tendrá derecho a ser reintegrado del valor a costa
    del patrimonio común.» -/
inductive Expense where
  | familyAndCommonChildren
  /-- Children of one spouse only; do they live in the family home? -/
  | childrenOfOne (inFamilyHome : Bool)
  | commonProperty
  | ordinaryAdministrationOfPrivateProperty
  | businessOrProfession
  | giftAgreedByBoth
  deriving DecidableEq, Repr

/-- The community pays, but the spouse owes it back at the end. -/
def Expense.paidBackAtTheEnd : Expense → Bool
  | .childrenOfOne inHome => !inHome
  | _ => false

/-! ## Community: who may act -/

inductive CommonAct where
  | saleOrMortgage
  | gift
  | customaryGift
  | administration
  /-- Administration, or disposal of money or securities, by the spouse in whose name they stand or who holds them. -/
  | moneyOrSecuritiesByHolder
  | urgentNecessaryExpense
  /-- Taking common money needed for one's profession, with the knowledge of the other. -/
  | advanceForProfession
  | willOverOwnHalf
  /-- Disposal of the fruits of one's own property, only to manage that property. -/
  | fruitsToManageOwnProperty
  deriving DecidableEq, Repr

/-- Whether one spouse needs the other, unless the settlement says otherwise on management.
    [CC art. 1375] «En defecto de pacto en capitulaciones, la gestión y disposiciones de los bienes gananciales corresponde conjuntamente a los cónyuges, sin perjuicio de lo que se
    determina en los artículos siguientes.»
    [CC art. 1377] «Para realizar actos de disposición a título oneroso sobre bienes gananciales se requerirá el consentimiento de ambos cónyuges.»
    [CC art. 1378] «Serán nulos los actos a título gratuito si no concurre el consentimiento de ambos cónyuges. Sin embargo, podrá cada uno de ellos realizar con los bienes gananciales
    liberalidades de uso.»
    [CC art. 1379] «Cada uno de los cónyuges podrá disponer por testamento de la mitad de los bienes gananciales.»
    [CC art. 1381] «Sin embargo, cada cónyuge, como administrador de su patrimonio privativo, podrá a este solo efecto disponer de los frutos y productos de sus bienes.»
    [CC art. 1382] «Cada cónyuge podrá, sin el consentimiento del otro, pero siempre con su conocimiento, tomar como anticipo el numerario ganancial que le sea necesario, de acuerdo con
    los usos y circunstancias de la familia, para el ejercicio de su profesión o la administración ordinaria de sus bienes.»
    [CC art. 1384] «Serán válidos los actos de administración de bienes y los de disposición de dinero o títulos valores realizados por el cónyuge a cuyo nombre figuren o en cuyo poder se
    encuentren.»
    [CC art. 1386] «Para realizar gastos urgentes de carácter necesario, aun cuando sean extraordinarios, bastará el consentimiento de uno sólo de los cónyuges.» -/
def CommonAct.needsBoth : CommonAct → Bool
  | .saleOrMortgage | .gift | .administration => true
  | _ => false

/-- Whether a judge can stand in for the spouse who refuses or cannot consent.
    [CC art. 1376] «Cuando en la realización de actos de administración fuere necesario el consentimiento de ambos cónyuges y uno se hallare impedido para prestarlo, o se negare
    injustificadamente a ello, podrá el Juez suplirlo si encontrare fundada la petición.»
    [CC art. 1377] «Si uno lo negare o estuviere impedido para prestarlo, podrá el Juez autorizar uno o varios actos dispositivos cuando lo considere de interés para la familia.» -/
def CommonAct.judgeCanAuthorise : CommonAct → Bool
  | .saleOrMortgage | .administration => true
  | _ => false

/-- The fate of an act on common property. -/
def CommonAct.fate (a : CommonAct) (bothConsent judgeAuthorised confirmed : Bool) : Fate :=
  if !a.needsBoth || bothConsent || (a.judgeCanAuthorise && judgeAuthorised) then .valid
  else withoutConsent (a == .gift) true confirmed

/-- For a gift of common property nothing takes the place of the consent of both: not a judge, not a later confirmation. -/
theorem gift_needs_both (j c : Bool) : CommonAct.fate .gift false j c = .void ∧ CommonAct.fate .gift true j c = .valid := by
  cases j <;> cases c <;> decide

/-- A sale by one alone can be annulled, not more; and a judge or a confirmation makes it good. -/
theorem sale_by_one : CommonAct.fate .saleOrMortgage false false false = .voidable ∧ CommonAct.fate .saleOrMortgage false true false = .valid ∧
    CommonAct.fate .saleOrMortgage false false true = .valid := by decide

/-- An act of management or disposal by one spouse alone. -/
structure ActAlone where
  /-- Gain for that spouse only, and wilful damage to the community, in cents. -/
  exclusiveGain : NatCents
  wilfulDamage : NatCents
  inFraudOfOther : Finding
  acquirerInBadFaith : Bool
  deriving DecidableEq, Repr

/-- Whether the spouse is a debtor of the community, valid as the act may be.
    [CC art. 1390] «Si como consecuencia de un acto de administración o de disposición llevado a cabo por uno solo de los cónyuges hubiere éste obtenido un beneficio o lucro exclusivo para él u ocasionado
    dolosamente un daño a la sociedad, será deudor a la misma por su importe, aunque el otro cónyuge no impugne cuando proceda la eficacia del acto.» Where there are both gain and damage the article does
    not say whether they add up, so no sum is given. -/
def ActAlone.debtorToCommunity (a : ActAlone) : Bool := decide (0 < a.exclusiveGain) || decide (0 < a.wilfulDamage)

/-- Whether the act itself can be rescinded for fraud.
    [CC art. 1391] «Cuando el cónyuge hubiere realizado un acto en fraude de los derechos de su consorte será, en todo caso, de aplicación lo dispuesto en el artículo anterior y, además, si el adquirente
    hubiere procedido de mala fe, el acto será rescindible.» -/
def ActAlone.rescindable (a : ActAlone) : Option Bool := if a.acquirerInBadFaith then a.inFraudOfOther.decide true false else some false

/-- An acquirer in good faith keeps the thing in spite of the fraud; the spouse owes the gain all the same. -/
theorem fraud_and_good_faith (g d : NatCents) (f : Finding) (h : 0 < g) :
    (ActAlone.mk g d f false).rescindable = some false ∧ (ActAlone.mk g d f false).debtorToCommunity = true := by
  have : decide (0 < g) = true := decide_eq_true h
  simp [ActAlone.rescindable, ActAlone.debtorToCommunity, this]

/-- When the administration has gone to one spouse alone.
    [CC art. 1387] «La administración y disposición de los bienes de la sociedad de gananciales se transferirá por ministerio de la ley al cónyuge nombrado curador de su consorte con
    discapacidad, cuando le hayan sido atribuidas facultades de representación plena.»
    [CC art. 1388] «Los Tribunales podrán conferir la administración a uno solo de los cónyuges cuando el otro se encontrare en imposibilidad de prestar consentimiento o hubiere
    abandonado la familia o existiere separación de hecho.»
    [CC art. 1389] «para realizar actos de disposición sobre inmuebles, establecimientos mercantiles, objetos preciosos o valores mobiliarios, salvo el derecho de suscripción preferente,
    necesitará autorización judicial» «tendrá para ello plenas facultades, salvo que el Juez, cuando lo considere de interés para la familia, establezca cautelas o
    limitaciones» -/
def soleAdministratorNeedsCourt (realEstateBusinessPreciousOrSecurities subscriptionRight : Bool) : Bool :=
  realEstateBusinessPreciousOrSecurities && !subscriptionRight

/-! ## Community: beginning, end, division -/

/-- [CC art. 1345] «La sociedad de gananciales empezará en el momento de la celebración del matrimonio o, posteriormente, al tiempo de pactarse en capitulaciones.» -/
def communityBegins (married : Date) (agreedLater : Option Date) : Date := agreedLater.getD married

/-- [CC art. 1392] «La sociedad de gananciales concluirá de pleno derecho: 1.º Cuando se disuelva el matrimonio. 2.º Cuando sea declarado nulo. 3.º Cuando se acuerde la separación legal de los
    cónyuges. 4.º Cuando los cónyuges convengan un régimen económico distinto en la forma prevenida en este Código.»
    [CC art. 1393] «También concluirá por decisión judicial la sociedad de gananciales, a petición de uno de los cónyuges, en alguno de los casos siguientes: 1.° Si respecto del otro
    cónyuge se hubieren dispuesto judicialmente medidas de apoyo que impliquen facultades de representación plena en la esfera patrimonial, si hubiere sido declarado ausente
    o en concurso, o condenado por abandono de familia.» «2.° Venir el otro cónyuge realizando por sí solo actos dispositivos o de gestión patrimonial que entrañen fraude, daño o
    peligro para los derechos del otro en la sociedad. 3.° Llevar separado de hecho más de un año por acuerdo mutuo o por abandono del hogar. 4.° Incumplir grave y
    reiteradamente el deber de informar sobre la marcha y rendimientos de sus actividades económicas.»
    [CC art. 1394] «Los efectos de la disolución prevista en el artículo anterior se producirán desde la fecha en que se acuerde.» -/
inductive EndOfCommunity where
  | marriageDissolved | nullity | legalSeparation | otherRegimeAgreed
  | supportWithFullRepresentation | absence | insolvency | convictedOfAbandonment
  | fraudOrDanger | separatedInFactOverAYear | noInformation
  /-- Separation in fact of a year or less. -/
  | separatedInFactShorter
  deriving DecidableEq, Repr

inductive HowItEnds where
  | byLaw | byJudgmentOnRequest | notAtAll
  deriving DecidableEq, Repr

def EndOfCommunity.how : EndOfCommunity → HowItEnds
  | .marriageDissolved | .nullity | .legalSeparation | .otherRegimeAgreed => .byLaw
  | .separatedInFactShorter => .notAtAll
  | _ => .byJudgmentOnRequest

/-- Spouses who only live apart, however long, stay in the community until a court ends it: what one earns meanwhile is common. -/
theorem living_apart_is_not_enough : EndOfCommunity.how .separatedInFactOverAYear ≠ .byLaw ∧ EndOfCommunity.how .separatedInFactShorter = .notAtAll := by decide

/-- The regime of spouses still married after the community or the participation has ended.
    [CC art. 1435] «3.° Cuando se extinga, constante matrimonio, la sociedad de gananciales o el régimen de participación, salvo que por voluntad de los interesados fuesen sustituidos
    por otro régimen distinto.»
    [CC art. 1443] «La separación de bienes decretada no se alterará por la reconciliación de los cónyuges en caso de separación personal o por la desaparición de cualquiera de las demás
    causas que la hubiesen motivado.»
    [CC art. 1444] «No obstante lo dispuesto en el artículo anterior, los cónyuges pueden acordar en capitulaciones que vuelvan a regir las mismas reglas que antes de la separación de
    bienes.» -/
def regimeAfterEnd (agreedInDeed : Option Regime) (_reconciled : Bool) : Regime := agreedInDeed.getD .separation

/-- Reconciliation gives the spouses their marriage back, not the community. -/
theorem reconciliation_leaves_separation (r : Bool) : regimeAfterEnd none r = .separation := rfl

/-- The figures of a liquidation, brought up to date.
    [CC art. 1396] «Disuelta la sociedad se procederá a su liquidación, que comenzará por un inventario del activo y pasivo de la sociedad.»
    [CC art. 1397] «Habrán de comprenderse en el activo: 1.° Los bienes gananciales existentes en el momento de la disolución. 2.° El importe actualizado del valor que tenían los bienes al
    ser enajenados por negocio ilegal o fraudulento si no hubieran sido recuperados. 3.° El importe actualizado de las cantidades pagadas por la sociedad que fueran de cargo
    sólo de un cónyuge y en general las que constituyen créditos de la sociedad contra éste.»
    [CC art. 1398] «El pasivo de la sociedad estará integrado por las siguientes partidas: 1.ª Las deudas pendientes a cargo de la sociedad.» «3.ª El importe actualizado de las cantidades
    que, habiendo sido pagadas por uno solo de los cónyuges, fueran de cargo de la sociedad y, en general, las que constituyan créditos de los cónyuges contra la sociedad.» -/
structure Liquidation where
  goods : NatCents
  fraudulentlyAlienated : NatCents
  /-- What each spouse owes the community. -/
  owedBy : Fin 2 → NatCents
  debts : NatCents
  /-- What the community owes each spouse. -/
  owedTo : Fin 2 → NatCents

def Liquidation.assets (x : Liquidation) : NatCents := x.goods + x.fraudulentlyAlienated + x.owedBy 0 + x.owedBy 1

/-- What is divided. [CC art. 1399] «Terminado el inventario se pagarán en primer lugar las deudas de la sociedad, comenzando por las alimenticias que, en cualquier caso, tendrán
    preferencia.»
    [CC art. 1403] «Pagadas las deudas y cargas de la sociedad se abonarán las indemnizaciones y reintegros debidos a cada cónyuge hasta donde alcance el caudal inventariado»
    [CC art. 1404] «el remanente constituirá el haber de la sociedad de gananciales, que se dividirá por mitad entre los cónyuges o sus respectivos herederos»
    [CC art. 1344] «Mediante la sociedad de gananciales se hacen comunes para los cónyuges las ganancias o beneficios obtenidos indistintamente por cualquiera de ellos, que les serán
    atribuidos por mitad al disolverse aquella.» -/
def Liquidation.remainder (x : Liquidation) : NatCents := x.assets - x.debts - (x.owedTo 0 + x.owedTo 1)

/-- One half; the odd cent, on which the Code is silent, goes to nobody here. -/
def Liquidation.half (x : Liquidation) : NatCents := x.remainder / 2

/-- Nothing is lost: debts, reimbursements and halves use up the assets when these suffice, but for the odd cent. -/
theorem liquidation_balances (x : Liquidation) (h : x.debts + (x.owedTo 0 + x.owedTo 1) ≤ x.assets) :
    x.debts + (x.owedTo 0 + x.owedTo 1) + 2 * x.half + x.remainder % 2 = x.assets := by
  have key : ∀ a d r : Nat, d + r ≤ a → d + r + 2 * ((a - d - r) / 2) + (a - d - r) % 2 = a := by omega
  exact key x.assets x.debts (x.owedTo 0 + x.owedTo 1) h

/-- More debts never raise the half. -/
theorem half_antitone (x : Liquidation) (d : NatCents) (h : x.debts ≤ d) : ({ x with debts := d } : Liquidation).half ≤ x.half := by
  show (x.assets - d - (x.owedTo 0 + x.owedTo 1)) / 2 ≤ (x.assets - x.debts - (x.owedTo 0 + x.owedTo 1)) / 2
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left h _) _)

/-- A home worth 300 000 and 20 000 in the bank, a mortgage of 100 000, and 40 000 that one spouse put in from an inheritance: 90 000 each, and 40 000 back. -/
theorem liquidation_example :
    (Liquidation.mk (euros 320000) 0 (fun _ => 0) (euros 100000) (fun i => if i = 0 then euros 40000 else 0)).half = euros 90000 := by decide

/-- Whether the debts can be paid with goods instead of money.
    [CC art. 1400] «Cuando no hubiera metálico suficiente para el pago de las deudas podrán ofrecerse con tal fin adjudicaciones de bienes gananciales, pero si cualquier partícipe o acreedor lo pide se
    procederá a enajenarlos y pagar con su importe.» -/
def debtsPaidInGoods (enoughCash anyoneAsksForSale : Bool) : Bool := !enoughCash && !anyoneAsksForSale

/-- How far the spouse who did not contract the debt answers for a debt of the community left unpaid after the division. `none`: without a due inventory; the article gives the limit only with one and does not
    say what holds otherwise. Reading adopted: answering with the goods awarded is a limit, given here by their value. The spouse who contracted the debt goes on owing all of it.
    [CC art. 1401] «Mientras no se hayan pagado por entero las deudas de la sociedad, los acreedores conservarán sus créditos contra el cónyuge deudor. El cónyuge no deudor responderá con los bienes que le
    hayan sido adjudicados, si se hubiere formulado debidamente, inventario judicial o extrajudicial.» -/
def otherSpouseAnswersAfterDivision (inventoryDulyMade : Bool) (unpaid awarded : NatCents) : Option NatCents :=
  if inventoryDulyMade then some (min unpaid awarded) else none

/-- [CC art. 1401] «Si como consecuencia de ello resultare haber pagado uno de los cónyuges mayor cantidad de la que le fuere imputable, podrá repetir contra el otro.» -/
def recourse (paid ownPart : NatCents) : NatCents := paid - ownPart

/-- The agreement by which one spouse takes over all the debts does not free the other: with 90 000 euros awarded and 100 000 unpaid, 90 000 can be claimed. -/
theorem division_does_not_bind_creditors : otherSpouseAnswersAfterDivision true (euros 100000) (euros 90000) = some (euros 90000) ∧
    recourse (euros 90000) 0 = euros 90000 := by decide

/-- Things a spouse can have put into the half first.
    [CC art. 1406] «Cada cónyuge tendrá derecho a que se incluyan con preferencia en su haber, hasta donde éste alcance: 1.° Los bienes de uso personal no incluidos en el número 7 del
    artículo 1.346. 2.° La explotación económica que gestione efectivamente. 3.° El local donde hubiese venido ejerciendo su profesión. 4.° En caso de muerte del otro
    cónyuge, la vivienda donde tuviese la residencia habitual.»
    [CC art. 1407] «En los casos de los números 3 y 4 del artículo anterior podrá el cónyuge pedir, a su elección, que se le atribuyan los bienes en propiedad o que se constituya sobre
    ellos a su favor un derecho de uso o habitación. Si el valor de los bienes o el derecho superara al del haber del cónyuge adjudicatario, deberá éste abonar la
    diferencia en dinero.» -/
inductive Preferred where
  | personalEffects | businessRun | premises | home (otherSpouseDead : Bool)
  deriving DecidableEq, Repr

def Preferred.mayClaim : Preferred → Bool
  | .home dead => dead
  | _ => true

/-- Money to be added when the thing is worth more than the half; `none` where the preference ends with the half. -/
def Preferred.toPay (p : Preferred) (value half : NatCents) : Option NatCents :=
  match p with
  | .premises | .home true => some (value - half)
  | _ => if value ≤ half then some 0 else none

/-- The survivor has a preference for the home, the divorced spouse has none. -/
theorem home_only_for_survivor : Preferred.mayClaim (.home true) = true ∧ Preferred.mayClaim (.home false) = false := by decide

/-- The innocent spouse in a void marriage. [CC art. 1395] «podrá el otro optar por la liquidación del régimen matrimonial según las normas de esta Sección o por las disposiciones relativas al
    régimen de participación, y el contrayente de mala fe no tendrá derecho a participar en las ganancias obtenidas por su consorte» -/
def liquidationChoice (otherDeclaredInBadFaith : Bool) : List Regime := if otherDeclaredInBadFaith then [.community, .participation] else [.community]

/-! ## Participation in gains -/

/-- The figures of one spouse, valued as artt. 1421 and 1425 say.
    [CC art. 1418] «Se estimará constituido el patrimonio inicial de cada cónyuge: 1.° Por los bienes y derechos que le pertenecieran al empezar el régimen. 2.° Por los adquiridos después
    a título de herencia, donación o legado.»
    [CC art. 1419] «Se deducirán las obligaciones del cónyuge al empezar el régimen y, en su caso, las sucesorias o las cargas inherentes a la donación o legado, en cuanto no excedan de los
    bienes heredados o donados.» (`initialDebts` counts the latter only up to that limit.)
    [CC art. 1422] «El patrimonio final de cada cónyuge estará formado por los bienes y derechos de que sea titular en el momento de la terminación del régimen, con deducción de las
    obligaciones todavía no satisfechas.»
    [CC art. 1423] «Se incluirá en el patrimonio final el valor de los bienes de que uno de los cónyuges hubiese dispuesto a título gratuito sin el consentimiento de su consorte, salvo
    si se tratase de liberalidades de uso.»
    [CC art. 1424] «La misma regla se aplicará respecto de los actos realizados por uno de los cónyuges en fraude de los derechos del otro.» -/
structure Gains where
  initialAssets : NatCents
  initialDebts : NatCents
  finalAssets : NatCents
  finalDebts : NatCents
  /-- Given away without consent, customary gifts apart, or alienated in fraud. -/
  addedBack : NatCents
  deriving DecidableEq, Repr

/-- [CC art. 1420] «Si el pasivo fuese superior al activo no habrá patrimonio inicial.» Subtraction stops at zero. -/
def Gains.initial (g : Gains) : NatCents := g.initialAssets - g.initialDebts

def Gains.final (g : Gains) : Int := (g.finalAssets : Int) + g.addedBack - g.finalDebts

/-- [CC art. 1417] «Producida la extinción se determinarán las ganancias por las diferencias entre los patrimonios inicial y final de cada cónyuge.» -/
def Gains.increase (g : Gains) : Int := g.final - g.initial

/-- What the first spouse can claim from the second.
    [CC art. 1411] «En el régimen de participación cada uno de los cónyuges adquiere derecho a participar en las ganancias obtenidas por su consorte durante el tiempo en que dicho régimen
    haya estado vigente.»
    [CC art. 1427] «Cuando la diferencia entre los patrimonios final e inicial de uno y otro cónyuge arroje resultado positivo, el cónyuge cuyo patrimonio haya experimentado menor
    incremento percibirá la mitad de la diferencia entre su propio incremento y el del otro cónyuge.»
    [CC art. 1428] «Cuando únicamente uno de los patrimonios arroje resultado positivo, el derecho de la participación consistirá, para el cónyuge no titular de dicho patrimonio, en la mitad
    de aquel incremento.» -/
def claim (mine others : Int) : NatCents :=
  if others ≤ 0 then 0
  else if mine ≤ 0 then (others / 2).toNat
  else if mine < others then ((others - mine) / 2).toNat
  else 0

/-- Only one of the two ever has a claim. -/
theorem claim_one_way (a b : Int) : claim a b = 0 ∨ claim b a = 0 := by
  unfold claim
  by_cases h1 : b ≤ 0
  · simp [h1]
  · by_cases h2 : a ≤ 0
    · simp [h2]
    · by_cases h3 : a < b
      · right; have : ¬ b < a := by omega
        simp [h1, h2, this]
      · left; simp [h1, h2, h3]

/-- The two cases of the Code are one rule: half of the difference, a loss counted as no gain. A loss is never shared. -/
theorem claim_is_half_difference (a b : Int) (hb : 0 < b) (h : a ≤ b) : (claim a b : Int) = (b - max a 0) / 2 := by
  unfold claim
  have h1 : ¬ b ≤ 0 := by omega
  by_cases h2 : a ≤ 0
  · have : max a 0 = 0 := by omega
    simp [h1, h2, this]; omega
  · have : max a 0 = a := by omega
    by_cases h3 : a < b
    · simp [h1, h2, h3, this]; omega
    · have : a = b := by omega
      subst this; simp [h1]; omega

/-- After payment both have gained the same, but for one cent. -/
theorem gains_levelled (a b : Int) (ha : 0 ≤ a) (h : a ≤ b) : 0 ≤ (b - claim a b) - (a + claim a b) ∧ (b - claim a b) - (a + claim a b) ≤ 1 := by
  by_cases hb : 0 < b
  · have := claim_is_half_difference a b hb h
    have m : max a 0 = a := by omega
    rw [m] at this; omega
  · have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; decide

/-- What was given away behind the other's back is counted as if still there. -/
theorem secret_gift_changes_nothing (g : Gains) (x : NatCents) (h : x ≤ g.finalAssets) :
    ({ g with finalAssets := g.finalAssets - x, addedBack := g.addedBack + x } : Gains).increase = g.increase := by
  have key : ∀ (f x b : Nat) (d i : Int), x ≤ f → ((f - x : Nat) : Int) + ((b + x : Nat) : Int) - d - i = (f : Int) + b - d - i := by omega
  exact key g.finalAssets x g.addedBack g.finalDebts g.initial h

/-- FINDING: because an initial estate below nothing counts as nothing, a spouse who begins with debts and works them off has gained nothing in the eyes of the regime, while the
    one who began with nothing and saved the same sum must share. Both improve by 100 000 euros; the first owes nothing, the second 50 000. -/
theorem debts_paid_off_are_no_gain :
    let indebted : Gains := ⟨0, euros 100000, 0, 0, 0⟩
    let saver : Gains := ⟨0, 0, euros 100000, 0, 0⟩
    claim 0 indebted.increase = 0 ∧ claim 0 saver.increase = euros 50000 := by decide

/-- Whether another share than one half can be agreed.
    [CC art. 1429] «Al constituirse el régimen podrá pactarse una participación distinta de la que establecen los dos artículos anteriores, pero deberá regir por igual y en la misma proporción
    respecto de ambos patrimonios y en favor de ambos cónyuges.»
    [CC art. 1430] «No podrá convenirse una participación que no sea por mitad si existen descendientes no comunes.» In basis points for each side. -/
def shareAllowed (forA forB : BasisPoints) (atTheBeginning descendantsNotCommon : Bool) : Bool :=
  (forA == 5000 && forB == 5000) || (atTheBeginning && forA == forB && !descendantsNotCommon)

/-- With a child of one spouse only the half is mandatory. -/
theorem half_with_stepchild (a b : BasisPoints) (t : Bool) (h : shareAllowed a b t true = true) : a = 5000 ∧ b = 5000 := by
  simp [shareAllowed] at h; exact h

/-- Terms of the claim.
    [CC art. 1431] «El crédito de participación deberá ser satisfecho en dinero. Si mediaren dificultades graves para el pago inmediato, el Juez podrá conceder aplazamiento, siempre que no exceda
    de tres años y que la deuda y sus intereses legales queden suficientemente garantizados.»
    [CC art. 1434] «Las acciones de impugnación a que se refiere el artículo anterior caducarán a los dos años de extinguido el régimen de participación y no se darán contra los
    adquirentes a título oneroso y de buena fe.»
    [CC art. 1415] «El régimen de participación se extingue en los casos prevenidos para la sociedad de gananciales, aplicándose lo dispuesto en los artículos 1.394 y 1.395.»
    [CC art. 1416] «Podrá pedir un cónyuge la terminación del régimen de participación cuando la irregular administración del otro comprometa gravemente sus intereses.»
    [CC art. 1412] «A cada cónyuge le corresponde la administración, el disfrute y la libre disposición tanto de los bienes que le pertenecían en el momento de contraer matrimonio como de los
    que pueda adquirir después por cualquier título.» -/
def deferralUntilAtMost (due : Date) : Date := civilExpiry due (.years 3)
def challengeOfGiftsUntil (regimeEnded : Date) : Date := civilExpiry regimeEnded (.years 2)

/-! ## Separation of property -/

/-- [CC art. 1437] «En el régimen de separación pertenecerán a cada cónyuge los bienes que tuviese en el momento inicial del mismo y, los que después adquiera por cualquier título. Asimismo
    corresponderá a cada uno la administración, goce y libre disposición de tales bienes.»
    [CC art. 1441] «Cuando no sea posible acreditar a cuál de los cónyuges pertenece algún bien o derecho, corresponderá a ambos por mitad.» The share of a spouse in a thing, in basis points. -/
def separateShare (provenOwner : Option (Fin 2)) (spouse : Fin 2) : BasisPoints :=
  match provenOwner with
  | none => 5000
  | some o => if o = spouse then 10000 else 0

theorem separate_shares_complete (o : Option (Fin 2)) : separateShare o 0 + separateShare o 1 = 10000 := by
  cases o with
  | none => simp [separateShare]
  | some x =>
      by_cases h : x = 0
      · simp [separateShare, h]
      · have h1 : x = 1 := by omega
        simp [separateShare, h1]

/-- What each pays of the costs of the marriage without an agreement.
    [CC art. 1438] «Los cónyuges contribuirán al sostenimiento de las cargas del matrimonio. A falta de convenio lo harán proporcionalmente a sus respectivos recursos económicos. El trabajo para la
    casa será computado como contribución a las cargas y dará derecho a obtener una compensación que el Juez señalará, a falta de acuerdo, a la extinción del régimen de
    separación.» -/
def contribution (costs mine others : NatCents) : NatCents := Support.part costs (mine + others) mine

/-- The two contributions cover the costs, but for the cents lost in rounding down. -/
theorem contributions_cover (c a b : NatCents) (h : 0 < a + b) :
    contribution c a b + contribution c b a ≤ c ∧ c ≤ contribution c a b + contribution c b a + 2 := by
  have := Support.parts_add_up c [a, b] (by simpa using h)
  have e : (Support.parts c [a, b]).sum = contribution c a b + contribution c b a := by
    simp [Support.parts, contribution, Nat.add_comm b a]
  rw [e] at this
  exact this

/-- Compensation for work in the house exists only under separation, and only when that regime ends. -/
def houseworkCompensation (r : Regime) (regimeEnded workedForTheHouse : Bool) : Bool := r == .separation && regimeEnded && workedForTheHouse

/-- FINDING: the claim of art. 1438 for work in the house stands in the chapter on separation alone. Under participation nothing like it is written; whether art. 1413, which refers to the
    rules of separation only while the regime lasts, carries it over, the text leaves open: [CC art. 1413] «se aplicarán, durante la vigencia del régimen de participación, las normas
    relativas al de separación de bienes». -/
theorem housework_only_under_separation (r : Regime) : houseworkCompensation r true true = true ↔ r = .separation := by cases r <;> decide

end SpanishLaw.Family.PropertyRegime
