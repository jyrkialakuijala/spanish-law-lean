import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Civil partnership

COVERS CC 1665-1708
LEFT OUT CC 1665, 1671-1675, 1678: definitions, universal and particular partnership and what it takes in
LEFT OUT CC 1681, 1684-1688: warranty for contributions, imputation of payments, risk, claims between partner and partnership
LEFT OUT CC 1690: division of profits by a third person
-/

namespace SpanishLaw.Business.CivilPartnership

open SpanishLaw.Core

/-! ## Formation and personality -/

structure Contract where
  lawfulPurpose : Bool
  /-- Land or rights in land are put in. -/
  landContributed : Bool
  /-- Rights *in rem* over other things are put in. -/
  otherRealRightsContributed : Bool
  publicDeed : Bool
  /-- Inventory of the land, signed by the parties and joined to the deed. -/
  signedInventory : Bool

/-- [CC art. 1666] «La sociedad debe tener un objeto lícito y establecerse en interés común de los socios.»
    [CC art. 1667] «La sociedad civil se podrá constituir en cualquier forma, salvo que se aportaren a ella bienes inmuebles o derechos reales, en cuyo caso será necesaria la escritura pública.»
    [CC art. 1668] «Es nulo el contrato de sociedad, siempre que se aporten bienes inmuebles, si no se hace un inventario de ellos, firmado por las partes, que deberá unirse a la escritura.» Reading adopted: a contract without the deed that is "necessary" is not valid; the text says *nulo* only of the missing inventory, which land alone needs. -/
def Contract.valid (c : Contract) : Bool :=
  c.lawfulPurpose && (!(c.landContributed || c.otherRealRightsContributed) || c.publicDeed) && (!c.landContributed || c.signedInventory)

/-- A spoken agreement makes a partnership until land or a right *in rem* comes in. -/
theorem land_needs_form (c : Contract) (h : c.publicDeed = false) (l : c.lawfulPurpose = true) : c.valid = !(c.landContributed || c.otherRealRightsContributed) := by
  cases hl : c.landContributed <;> simp [Contract.valid, h, l, hl]

/-- Whether it is a person. [CC art. 1669] «No tendrán personalidad jurídica las sociedades cuyos pactos se mantengan secretos entre los socios, y en que cada uno de éstos contrate en su propio nombre con los terceros. Esta clase de sociedades se regirá por las disposiciones relativas a la comunidad de bienes.» Both facts are needed in the text. -/
def hasPersonality (pactsSecret eachContractsInOwnName : Bool) : Bool := !(pactsSecret && eachContractsInOwnName)

/-- Which rules govern. [CC art. 1670] «Las sociedades civiles, por el objeto a que se consagren, pueden revestir todas las formas reconocidas por el Código de Comercio. En tal caso, les serán aplicables sus disposiciones en cuanto no se opongan a las del presente Código.» -/
inductive Rules where
  | civilCode
  | civilCodeThenCommerce
  | commonOwnership
  deriving DecidableEq, Repr

def rules (personality commercialForm : Bool) : Rules := if !personality then .commonOwnership else if commercialForm then .civilCodeThenCommerce else .civilCode

/-- [CC art. 1676] «El contrato de sociedad universal, celebrado sin determinar su especie, sólo constituye la sociedad universal de ganancias.»
    [CC art. 1677] «No pueden contraer sociedad universal entre sí las personas a quienes está prohibido otorgarse recíprocamente alguna donación o ventaja.» -/
def universalAllowed (giftsBetweenThemForbidden : Bool) : Bool := !giftsBetweenThemForbidden

/-- [CC art. 1679] «La sociedad comienza desde el momento mismo de la celebración del contrato, si no se ha pactado otra cosa.» -/
def begins (contract : Date) (agreed : Option Date) : Date := agreed.getD contract

/-- [CC art. 1682] «es de derecho deudor de los intereses desde el día en que debió aportarla, sin perjuicio de indemnizar, además, los daños que hubiese causado» No demand is needed; so too for money taken from the common purse. -/
def interestSince (dueOrTaken : Date) : Date := dueOrTaken

/-! ## Profits and losses -/

/-- What a partner puts in: capital, work, or both. -/
structure Partner where
  capital : Nat
  work : Bool
  deriving DecidableEq, Repr

/-- Least capital that a partner with capital has put in. -/
def leastCapital (ps : List Partner) : Option Nat := ((ps.map Partner.capital).filter (0 < ·)).min?

/-- Weight of a partner where nothing was agreed: his capital and, if he gives his work, as much as the smallest contributor of capital. Reading adopted: this weight counts in the whole too. [CC art. 1689] «A falta de pacto, la parte de cada socio en las ganancias y pérdidas debe ser proporcionada a lo que haya aportado. El socio que lo fuere sólo de industria tendrá una parte igual a la del que menos haya aportado. Si además de su industria
    hubiere aportado capital, recibirá también la parte proporcional que por él le corresponda.» -/
def weight (least : Nat) (p : Partner) : Nat := p.capital + if p.work then least else 0

/-- Share of a partner, `none` where nobody has put in capital: then the text has no measure. -/
def share (ps : List Partner) (p : Partner) (amount : Nat) : Option Nat :=
  (leastCapital ps).map (fun l => amount * weight l p / (ps.map (weight l)).sum)

/-- Two partners with 30 000 and 10 000 and a third with his work only: the work counts as the 10 000. -/
theorem share_example :
    let ps := [Partner.mk 30000 false, Partner.mk 10000 false, Partner.mk 0 true]
    ps.map (fun p => share ps p 50000) = [some 30000, some 10000, some 10000] := by decide

/-- FINDING: a partnership of people who bring only their work, with nothing agreed on the profits, has no rule for them: the work is measured by the smallest contribution of capital, and there is none. -/
theorem workers_only_have_no_measure (n a : Nat) (p : Partner) : share (List.replicate n ⟨0, true⟩) p a = none := by
  have : ((List.replicate n (Partner.mk 0 true)).map Partner.capital).filter (0 < ·) = [] := by
    simp
  simp only [share, leastCapital, this]; rfl

/-- How losses follow. [CC art. 1689] «Las pérdidas y ganancias se repartirán en conformidad a lo pactado. Si sólo se hubiera pactado la parte de cada uno en las ganancias, será igual su parte en las pérdidas.» In basis points; `none`: the rule on what was put in. -/
def lossShare (agreedProfit agreedLoss : Option BasisPoints) : Option BasisPoints := agreedLoss.orElse (fun _ => agreedProfit)

/-- Clause that takes a partner out. [CC art. 1691] «Es nulo el pacto que excluye a uno o más socios de toda parte en las ganancias o en las pérdidas. Sólo el socio de industria puede ser eximido de toda responsabilidad en las pérdidas.» -/
structure Exclusion where
  fromAllProfits : Bool
  fromAllLosses : Bool
  /-- He gives only his work. -/
  onlyWork : Bool

def Exclusion.valid (e : Exclusion) : Bool := !e.fromAllProfits && (!e.fromAllLosses || e.onlyWork)

theorem lion_clause_void (l w : Bool) : Exclusion.valid ⟨true, l, w⟩ = false := by simp [Exclusion.valid]

/-! ## Management and debts -/

/-- Who manages. -/
inductive Management where
  | nothingAgreed
  /-- Named in the contract. -/
  | namedInContract
  /-- Given a power later; `foreseen`: the contract had agreed that it would be given. -/
  | namedLater (foreseen : Bool)
  deriving DecidableEq, Repr

/-- Whether the power can be taken back. [CC art. 1692] «su poder es irrevocable sin causa legítima. El poder otorgado después del contrato, sin que en éste se hubiera acordado conferirlo, puede revocarse en cualquier tiempo» For a later power that the contract had foreseen the text has no rule: `none`. -/
def revocable (m : Management) (lawfulCause : Bool) : Option Bool :=
  match m with
  | .namedInContract => some lawfulCause
  | .namedLater foreseen => if foreseen then none else some true
  | .nothingAgreed => none

/-- Whether the objection of another partner stops an act that has not yet had legal effect. The text on one manager speaks of him who is named in the contract; one named later is treated alike, a reading adopted here. [CC art. 1692] «puede ejercer todos los actos administrativos sin embargo de la oposición de sus compañeros, a no ser que proceda de mala fe»
    [CC art. 1693] «cada uno puede ejercer todos los actos de administración separadamente; pero cualquiera de ellos puede oponerse a las operaciones del otro antes de que éstas hayan producido efecto legal»
    [CC art. 1695] «Todos los socios se considerarán apoderados, y lo que cualquiera de ellos hiciere por sí solo, obligará a la sociedad; pero cada uno podrá oponerse a las operaciones de los demás antes que hayan producido efecto legal.» -/
def objectionStops (m : Management) (objectorManages managerInBadFaith : Bool) : Bool :=
  match m with
  | .nothingAgreed => true
  | .namedInContract => objectorManages || managerInBadFaith
  | .namedLater _ => objectorManages || managerInBadFaith

/-- Managers who must act together. [CC art. 1694] «se necesita el concurso de todos para la validez de los actos, sin que pueda alegarse la ausencia o imposibilidad de alguno de ellos, salvo si hubiere peligro inminente de un daño grave o irreparable para la sociedad» -/
def jointActValid (allConcur imminentGraveDanger : Bool) : Bool := allConcur || imminentGraveDanger

/-- Changes to land need every partner where nothing was agreed on the management. [CC art. 1695] «Ninguno de los socios puede, sin el consentimiento de los otros, hacer novedad en los bienes inmuebles sociales, aunque alegue que es útil a la sociedad.» -/
def mayChangeLand (allConsent : Bool) : Bool := allConsent

/-- Act of a partner towards a third person. [CC art. 1697] «Que el socio haya obrado en su carácter de tal, por cuenta de la sociedad. 2.º Que tenga poder para obligar a la sociedad en virtud de un mandato expreso o tácito. 3.º Que haya obrado dentro de los límites que le señala su poder o mandato.» -/
def bindsPartnership (onItsAccount hasPower withinLimits : Bool) : Bool := onItsAccount && hasPower && withinLimits

/-- What a creditor of the partnership can ask of one partner out of a debt that the common goods do not cover: his part, never the whole. [CC art. 1698] «Los socios no quedan obligados solidariamente respecto de las deudas de la sociedad» Reading adopted: his part is that in the losses, and the common goods come first; the text says neither. «Lo dispuesto en este artículo se entiende sin perjuicio de lo establecido en la regla 1.ª del artículo 1.695.» -/
def partnerOwesCreditor (uncovered : Nat) (lossPart : BasisPoints) : Nat := uncovered * lossPart / 10000

/-- [CC art. 1699] «Los acreedores de la sociedad son preferentes a los acreedores de cada socio sobre los bienes sociales. Sin perjuicio de este derecho, los acreedores particulares de cada socio pueden pedir el embargo y remate de la parte de éste en el fondo social.» What is left of the common goods for the creditors of the partners. -/
def leftForPrivateCreditors (commonGoods partnershipDebts : Nat) : Nat := commonGoods - partnershipDebts

/-- [CC art. 1696] «Cada socio puede por sí solo asociarse un tercero en su parte; pero el asociado no ingresará en la sociedad sin el consentimiento unánime de los socios, aunque aquél sea administrador.»
    [CC art. 1683] «El socio industrial debe a la sociedad las ganancias que durante ella haya obtenido en el ramo de industria que sirve de objeto a la misma.» -/
def newPartnerEnters (allConsent : Bool) : Bool := allConsent

/-! ## End -/

/-- How long it lasts. [CC art. 1680] «La sociedad dura por el tiempo convenido; a falta de convenio, por el tiempo que dure el negocio que haya servido exclusivamente de objeto a la sociedad, si aquél por su naturaleza tiene una duración limitada; y en cualquier otro caso, por toda la vida de los asociados, salvo la facultad que se les reserva en el artículo 1.700 y lo dispuesto en el artículo 1.704.» -/
inductive Duration where
  | fixed (d : Date)
  | byNatureOfBusiness
  | openEnded
  deriving DecidableEq, Repr

/-- How a partner gives notice. -/
structure Renunciation where
  toldToOthers : Bool
  /-- He wants for himself alone the profit that should be common. -/
  badFaith : Finding
  /-- The affairs are not whole and the partnership has an interest in going on. -/
  untimely : Finding

/-- Whether one partner's will ends it. [CC art. 1705] «únicamente tiene lugar cuando no se ha señalado término para su duración, o no resulta éste de la naturaleza del negocio. Para que la renuncia surta efecto, debe ser hecha de buena fe en tiempo oportuno; además debe ponerse en conocimiento de los otros socios.»
    [CC art. 1706] «En este caso el renunciante no se libra para con sus socios, y éstos tienen facultad para excluirle de la sociedad.» «En este caso continuará la sociedad hasta la terminación de los negocios pendientes.»
    [CC art. 1707] «a no intervenir justo motivo, como el de faltar uno de los compañeros a sus obligaciones, el de inhabilitarse para los negocios sociales, u otro semejante, a juicio de los Tribunales» For the forms of the Code of Commerce that code decides (art. 1700, last paragraph): `none`. -/
def endsByWill (commercialForm : Bool) (d : Duration) (r : Renunciation) (justReason : Finding) : Option Bool :=
  if commercialForm then none else match d with
  | .openEnded =>
      if !r.toldToOthers then some false
      else match r.badFaith, r.untimely with
        | .established, _ | _, .established => some false
        | .denied, .denied => some true
        | _, _ => none
  | _ => justReason.decide true false

theorem fixed_term_holds (d : Date) (r : Renunciation) : endsByWill false (.fixed d) r .denied = some false ∧ endsByWill false .openEnded ⟨true, .denied, .denied⟩ .unassessed = some true := ⟨rfl, rfl⟩

/-- Events that end it. [CC art. 1700] «Cuando expira el término por que fue constituida. 2.º Cuando se pierde la cosa, o se termina el negocio que le sirve de objeto. 3.º Por muerte o concurso de cualquiera de los socios y en el caso previsto en el artículo 1699.» «Cuando respecto de alguno de los socios se hubieren dispuesto medidas de apoyo que impliquen facultades de representación plena en la esfera patrimonial.» «Se exceptúan de lo
    dispuesto en los números 3.º, 4.º y 5.º de este artículo las sociedades a que se refiere el artículo 1670, en los casos en que deban subsistir con arreglo al Código de Comercio.»
    [CC art. 1701] «Pero no se disuelve la sociedad por la pérdida de la cosa cuando ésta ocurre después que la sociedad ha adquirido la propiedad de ella.» -/
inductive Event where
  | termOver
  | purposeAchieved
  | thingLost (ownedByPartnership : Bool)
  | death (agreedToGoOn : Bool)
  | insolvencyOfPartner
  | shareSeizedByCreditor
  | fullRepresentationOfPartner
  deriving DecidableEq, Repr

/-- For the forms of the Code of Commerce events that touch the person of a partner are judged by that code: `none`. -/
def ends (e : Event) (commercialForm : Bool) : Option Bool :=
  match e with
  | .termOver | .purposeAchieved => some true
  | .thingLost owned => some (!owned)
  | .death goOn => if commercialForm then none else some (!goOn)
  | .insolvencyOfPartner | .shareSeizedByCreditor | .fullRepresentationOfPartner => if commercialForm then none else some true

/-- Of the events that touch one partner the act lets the others go on by agreement only after a death; for insolvency or loss of the management of his goods it has no such rule. -/
theorem only_death_can_be_agreed : ends (.death true) false = some false ∧ ends .insolvencyOfPartner false = some true ∧ ends .fullRepresentationOfPartner false = some true := ⟨rfl, rfl, rfl⟩

/-- What the heir gets where the others go on. [CC art. 1704] «Es válido el pacto de que, en el caso de morir uno de los socios, continúe la sociedad entre los que sobrevivan. En este caso el heredero del que haya fallecido sólo tendrá derecho a que se haga la partición, fijándola en el día de la muerte de su causante» «Si el pacto fuere que la sociedad ha de continuar con el heredero, será guardado, sin perjuicio de lo que se determina en el número
    4.º del artículo 1.700.» -/
def heirsPartFixedOn (death : Date) (heirEnters : Bool) : Option Date := if heirEnters then none else some death

/-- What a decision to go on makes. [CC art. 1702] «puede prorrogarse por consentimiento de todos los socios. El consentimiento puede ser expreso o tácito»
    [CC art. 1703] «Si la sociedad se prorroga después de expirado el término, se entiende que se constituye una nueva sociedad. Si se prorroga antes de expirado el término, continúa la sociedad primitiva.» -/
inductive Extension where
  | same
  | newPartnership
  | noExtension
  deriving DecidableEq, Repr

def extension (allConsent : Bool) (ends decided : Date) : Extension := if !allConsent then .noExtension else if decided ≤ ends then .same else .newPartnership

theorem one_day_makes_a_new_one : extension true ⟨2026, 12, 31⟩ ⟨2026, 12, 31⟩ = .same ∧ extension true ⟨2026, 12, 31⟩ ⟨2027, 1, 1⟩ = .newPartnership := by decide

/-- Division. [CC art. 1708] «Al socio de industria no puede aplicarse ninguna parte de los bienes aportados, sino sólo sus frutos y los beneficios, conforme a lo dispuesto en el artículo 1.689, a no haberse pactado expresamente lo contrario.» -/
def takesPartInCapital (onlyWork expresslyAgreed : Bool) : Bool := !onlyWork || expresslyAgreed

end SpanishLaw.Business.CivilPartnership
