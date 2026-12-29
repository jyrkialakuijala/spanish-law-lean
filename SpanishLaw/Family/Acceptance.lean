import SpanishLaw.Core.Terms
import SpanishLaw.Core.Sources
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Months

/-!
# Acceptance and repudiation of an inheritance

Who may accept or repudiate, which acts count as acceptance, the demand of an interested person and the price of silence, the benefit of
inventory with its time limits, its loss, and the order in which creditors, legatees and heir are paid.
The rules are those of the Civil Code. A regional civil law on successions displaces them and can set other terms, or limit the liability of
the heir without inventory: `outcomeUnder` then answers `none`, and the other definitions hold only where the Code governs.

COVERS CC 988-1034
COVERS L:2015:15 93-95
LEFT OUT CC 992, 996: acceptance for the poor, and by a person with support measures, for whom those measures decide
LEFT OUT CC 998: the two kinds of acceptance; they are `Kind`
LEFT OUT CC 1012, 1020, 1025: declaration before a consul, care of the goods and stay of the legacies while the inventory is made
LEFT OUT CC 1022: the times of the substitute and the heir of the law after a repudiation run anew from their knowledge of it
LEFT OUT CC 1026, 1031, 1033: administration of the estate, accounts, costs
LEFT OUT L:2015:15 94: which court decides, and who may apply
LEFT OUT CC 166: other acts of the parents on the goods of the child
LEFT OUT BOE-A-1862-4073 68: contents of the inventory; rights of third persons
LEFT OUT BOE-A-1862-4073 67: which notary makes the inventory
-/

namespace SpanishLaw.Family.Acceptance

open SpanishLaw.Core

/-! ## The act -/

inductive Kind where
  | pure
  | withInventory
  deriving DecidableEq, Repr

inductive Answer where
  | accepts (k : Kind)
  | repudiates
  deriving DecidableEq, Repr

/-- Whether an acceptance or repudiation of this shape is possible at all.
    [CC art. 988] «La aceptación y repudiación de la herencia son actos enteramente voluntarios y libres.»
    [CC art. 990] «La aceptación o la repudiación de la herencia no podrá hacerse en parte, a plazo, ni condicionalmente.»
    [CC art. 991] «Nadie podrá aceptar ni repudiar sin estar cierto de la muerte de la persona a quien haya de heredar y de su derecho a la
    herencia.» -/
def actPossible (partly withTerm conditional certainOfDeathAndRight : Bool) : Bool :=
  !partly && !withTerm && !conditional && certainOfDeathAndRight

/-- The form that the act needs.
    [CC art. 999] «Expresa es la que se hace en documento público o privado.»
    [CC art. 1008] «La repudiación de la herencia deberá hacerse ante Notario en instrumento público.»
    [CC art. 1011] «La declaración de hacer uso del beneficio de inventario deberá hacerse ante Notario.» -/
inductive Form where
  | conduct | privateWriting | beforeNotary
  deriving DecidableEq, Repr

def formSuffices (a : Answer) (f : Form) : Bool :=
  match a with
  | .accepts .pure => true
  | .accepts .withInventory | .repudiates => f == .beforeNotary

/-- Only the choice that puts one's own goods at risk needs no notary. -/
theorem only_the_dangerous_choice_is_informal (a : Answer) : formSuffices a .conduct = true ↔ a = .accepts .pure := by
  cases a with
  | accepts k => cases k <;> decide
  | repudiates => decide

/-- From when it works. [CC art. 989] «Los efectos de la aceptación y de la repudiación se retrotraen siempre al momento de la muerte de la persona a
    quien se hereda.» -/
def effectiveFrom (death _act : Date) : Date := death

/-- [CC art. 997] «La aceptación y la repudiación de la herencia, una vez hechas, son irrevocables, y no podrán ser impugnadas sino cuando
    adoleciesen de algunos de los vicios que anulan el consentimiento, o apareciese un testamento desconocido.» -/
def attackable (vitiatedConsent : Finding) (unknownWillFound : Bool) : Bool := vitiatedConsent.isEstablished || unknownWillFound

/-- What an heir does with the inheritance before any declaration. -/
inductive Conduct where
  /-- Sells, gives or cedes the right to a stranger, to all co-heirs or to one. -/
  | disposesOfRight
  /-- Renounces in favour of one or more co-heirs, for a price or not. -/
  | renouncesForSome (free : Bool)
  /-- Renounces in favour of all co-heirs alike. `theyWouldAccrue`: they are those to whom the share would accrue anyway. -/
  | renouncesForAll (free theyWouldAccrue : Bool)
  /-- Acts of mere conservation or provisional administration. -/
  | conserves (tookTheTitleOfHeir : Bool)
  /-- Any other act that supposes the will to accept, or that only an heir may do. -/
  | actsAsHeir
  /-- Takes or hides goods of the estate. -/
  | hidesGoods
  deriving DecidableEq, Repr

/-- Whether the conduct makes the person a pure and simple heir.
    [CC art. 999] «Tácita es la que se hace por actos que suponen necesariamente la voluntad de aceptar, o que no habría derecho a ejecutar sino con la
    cualidad de heredero. Los actos de mera conservación o administración provisional no implican la aceptación de la herencia, si con ellos no se
    ha tomado el título o la cualidad de heredero.»
    [CC art. 1000] «Entiéndese aceptada la herencia: 1.º Cuando el heredero vende, dona o cede su derecho a un extraño, a todos sus coherederos o a
    alguno de ellos. 2.º Cuando el heredero la renuncia, aunque sea gratuitamente, a beneficio de uno o más de sus coherederos. 3.º Cuando la renuncia
    por precio a favor de todos sus coherederos indistintamente; pero, si esta renuncia fuere gratuita y los coherederos a cuyo favor se haga son
    aquellos a quienes debe acrecer la porción renunciada, no se entenderá aceptada la herencia.»
    [CC art. 1002] «Los herederos que hayan sustraído u ocultado algunos efectos de la herencia pierden la facultad de renunciarla y quedan con el
    carácter de herederos puros y simples, sin perjuicio de las penas en que hayan podido incurrir.» -/
def Conduct.accepts : Conduct → Bool
  | .disposesOfRight | .renouncesForSome _ | .actsAsHeir | .hidesGoods => true
  | .renouncesForAll free accrue => !(free && accrue)
  | .conserves title => title

/-- To renounce in favour of a brother is to accept, with the debts, even if nothing is paid for it. -/
theorem renouncing_for_one_is_accepting (free : Bool) : (Conduct.renouncesForSome free).accepts = true := rfl

/-! ## Who needs an authorisation -/

/-- Who acts for the heir. -/
inductive Actor where
  | heir
  /-- Parents for a child; the child's age, and whether a child of sixteen or more consents (in a public document). -/
  | parents (childAge : Nat) (childConsents : Bool)
  /-- Guardian, *curador* with powers of representation, or *defensor judicial*. -/
  | guardian
  /-- Representatives of associations, corporations and foundations. -/
  | legalPerson
  /-- Official public establishments. -/
  | publicEstablishment
  /-- Creditors of an heir who repudiated to their harm. -/
  | creditorsOfHeir
  deriving DecidableEq, Repr

inductive Permission where
  | none | court | government
  deriving DecidableEq, Repr

/-- [CC art. 166] «Los padres deberán recabar autorización judicial para repudiar la herencia o legado deferidos al hijo.» «No será necesaria autorización
    judicial si el menor hubiese cumplido dieciséis años y consintiere en documento público»
    [L:2015:15 art. 93] «Los progenitores que ejerzan la patria potestad para repudiar la herencia o legados en nombre de sus hijos menores de 16 años, o si
    aun siendo mayores de esa edad, sin llegar a la mayoría, no prestaren su consentimiento.» «Los tutores, los curadores representativos y, en su
    caso, los defensores judiciales, para aceptar sin beneficio de inventario cualquier herencia o legado o para repudiar los mismos.»
    [CC art. 993] «Los legítimos representantes de las asociaciones, corporaciones y fundaciones capaces de adquirir podrán aceptar la herencia que a las
    mismas se dejare; mas para repudiarla necesitan la aprobación judicial, con audiencia del Ministerio público.»
    [CC art. 994] «Los establecimientos públicos oficiales no podrán aceptar ni repudiar herencia sin la aprobación del Gobierno.»
    [CC art. 1001] «Si el heredero repudia la herencia en perjuicio de sus propios acreedores, podrán éstos pedir al Juez que los autorice para aceptarla en
    nombre de aquél.» -/
def permissionNeeded : Actor → Answer → Permission
  | .heir, _ => .none
  | .parents age consents, .repudiates => if 16 ≤ age ∧ consents then .none else .court
  | .parents _ _, .accepts _ => .none
  | .guardian, .accepts .withInventory => .none
  | .guardian, _ => .court
  | .legalPerson, .repudiates => .court
  | .legalPerson, .accepts _ => .none
  | .publicEstablishment, _ => .government
  | .creditorsOfHeir, _ => .court

/-- The acceptance with inventory never needs a court for those who act for others. -/
theorem inventory_is_the_safe_way (a : Actor) (h : permissionNeeded a (.accepts .withInventory) = .court) : a = .creditorsOfHeir := by
  cases a <;> simp_all [permissionNeeded]

/-- FINDING: a gap in the protection of children. A guardian needs the court to accept a ward's inheritance without inventory, which makes the
    ward liable with all he or she has; parents do not. Neither art. 166 nor art. 93 of the act on voluntary jurisdiction asks anything of parents who accept, so that they can burden a
    child with the debts of the deceased by an act that a guardian could not do alone. -/
theorem parents_may_accept_debts (age : Nat) (c : Bool) :
    permissionNeeded (.parents age c) (.accepts .pure) = .none ∧ permissionNeeded .guardian (.accepts .pure) = .court := ⟨rfl, rfl⟩

/-- What remains if the court refuses.
    [L:2015:15 art. 95] «En el caso de haberse solicitado autorización o aprobación para aceptar sin beneficio de inventario o repudiar la herencia, si no
    fuera concedida por el Juez, sólo podrá ser aceptada a beneficio de inventario.» -/
def afterRefusal : Answer := .accepts .withInventory

/-- What the creditors of an heir who repudiated get, and what goes on to the others called.
    [CC art. 1001] «La aceptación sólo aprovechará a los acreedores en cuanto baste a cubrir el importe de sus créditos. El exceso, si lo hubiere, no
    pertenecerá en ningún caso al renunciante, sino que se adjudicará a las personas a quienes corresponda según las reglas establecidas en este
    Código.» -/
def creditorsTake (credits share : Nat) : Nat × Nat := (min credits share, share - credits)

theorem creditors_and_next_heirs_make_the_share (c s : Nat) : (creditorsTake c s).1 + (creditorsTake c s).2 = s := by
  unfold creditorsTake; simp only; omega

/-! ## Several heirs, several titles -/

/-- [CC art. 1006] «Por muerte del heredero sin aceptar ni repudiar la herencia pasará a los suyos el mismo derecho que él tenía.»
    [CC art. 1007] «Cuando fueren varios los herederos llamados a la herencia, podrán los unos aceptarla y los otros repudiarla. De igual libertad gozará
    cada uno de los herederos para aceptarla pura y simplemente o a beneficio de inventario.» So the heirs of an heir who had not answered each answer for themselves. -/
def heirsOfHeirMayAnswer (answeredBeforeDeath : Bool) : Bool := !answeredBeforeDeath

/-- What is left of the other title after a repudiation. `knewOfWill`: the heir knew that he or she was called by will too.
    Reading adopted: who knew of it has lost both titles, since the article saves only the heir who did not know.
    [CC art. 1009] «El que es llamado a una misma herencia por testamento y ab intestato y la repudia por el primer título, se entiende haberla repudiado
    por los dos. Repudiándola como heredero ab intestato y sin noticia de su título testamentario, podrá todavía aceptarla por éste.» -/
def otherTitleOpen (repudiatedTestateTitle knewOfWill : Bool) : Bool := !repudiatedTestateTitle && !knewOfWill

/-! ## Time limits -/

/-- First day on which the heir can be sued to accept or repudiate.
    [CC art. 1004] «Hasta pasados nueve días después de la muerte de aquel de cuya herencia se trate, no podrá intentarse acción contra el heredero para que
    acepte o repudie.» -/
def suitFrom (death : Date) : Date := (civilExpiry death (.days 9)).addDays 1

/-- Last day to answer the notary, at the demand of anybody with an interest. The days are calendar days.
    [CC art. 1005] «Cualquier interesado que acredite su interés en que el heredero acepte o repudie la herencia podrá acudir al Notario para que éste
    comunique al llamado que tiene un plazo de treinta días naturales para aceptar pura o simplemente, o a beneficio de inventario, o repudiar la
    herencia. El Notario le indicará, además, que si no manifestare su voluntad en dicho plazo se entenderá aceptada la herencia pura y
    simplemente.» -/
def answerUntil (notified : Date) : Date := civilExpiry notified (.days 30)

/-- What counts as the heir's answer on day `today`; `none` while it is open. Without a demand no time runs: `notified` is `none`. -/
def outcome (notified : Option Date) (answered : Option (Date × Answer)) (today : Date) : Option Answer :=
  match notified, answered with
  | none, none => none
  | none, some (_, a) => some a
  | some n, some (d, a) => if d ≤ answerUntil n then some a else some (.accepts .pure)
  | some n, none => if today ≤ answerUntil n then none else some (.accepts .pure)

/-- Silence after a demand makes a pure heir; silence without one makes nothing, however long it lasts. -/
theorem silence (n today : Date) (h : answerUntil n < today) :
    outcome (some n) none today = some (.accepts .pure) ∧ outcome none none today = none := by
  have : ¬ today ≤ answerUntil n := fun k => by
    have h1 : (answerUntil n).toEpochDays < today.toEpochDays := h
    have h2 : today.toEpochDays ≤ (answerUntil n).toEpochDays := k
    omega
  simp [outcome, this]

/-- A demand received on 3 December 2026 ends on 2 January 2027, a holiday or not. A repudiation on 4 January is too late: the heir has accepted. -/
theorem late_repudiation_is_acceptance :
    answerUntil ⟨2026, 12, 3⟩ = ⟨2027, 1, 2⟩ ∧
    outcome (some ⟨2026, 12, 3⟩) (some (⟨2027, 1, 4⟩, .repudiates)) ⟨2027, 1, 5⟩ = some (.accepts .pure) := by decide

/-- From when the thirty days to ask for the inventory run. -/
inductive InventoryStart where
  /-- The heir holds goods of the estate: from the day on which the heir learnt of being one. -/
  | holdsGoods (learnt : Date)
  /-- No goods and no act as heir: from the day after the end of the time that was set under art. 1005. -/
  | afterDemand (notified : Date)
  /-- No goods: from the acceptance, or the first act as heir. -/
  | fromAcceptance (accepted : Date)
  /-- None of these and no suit: open until the claim to the inheritance is time-barred. -/
  | noDemandNoGoods
  deriving DecidableEq, Repr

/-- Last day to ask the notary for the inventory; `none` if the article gives no number.
    [CC art. 1014] «El heredero que tenga en su poder la herencia o parte de ella y quiera utilizar el beneficio de inventario o el derecho de deliberar,
    deberá comunicarlo ante Notario y pedir en el plazo de treinta días a contar desde aquél en que supiere ser tal heredero la formación de
    inventario notarial con citación a los acreedores y legatarios para que acudan a presenciarlo si les conviniere.»
    [CC art. 1015] «Cuando el heredero no tenga en su poder la herencia o parte de ella, ni haya practicado gestión alguna como tal heredero, el plazo expresado
    en el artículo anterior se contará desde el día siguiente a aquel en que expire el plazo que se le hubiese fijado para aceptar o repudiar la
    herencia conforme al artículo 1005, o desde el día en que la hubiese aceptado o hubiera gestionado como heredero.»
    [CC art. 1016] «Fuera de los casos a que se refieren los dos anteriores artículos, si no se hubiere presentado ninguna demanda contra el heredero, podrá
    éste aceptar a beneficio de inventario, o con el derecho de deliberar, mientras no prescriba la acción para reclamar la herencia.»
    Reading adopted: the day after the end of the first time is itself the first of the thirty. -/
def InventoryStart.until : InventoryStart → Option Date
  | .holdsGoods learnt => some (civilExpiry learnt (.days 30))
  | .afterDemand notified => some (civilExpiry (answerUntil notified) (.days 30))
  | .fromAcceptance d => some (civilExpiry d (.days 30))
  | .noDemandNoGoods => none

/-- FINDING: art. 1005 makes a silent heir a pure heir on the day after the thirty days, and art. 1015 lets the thirty days to ask for the inventory begin on that
    very day. By art. 997 (`attackable`) the acceptance cannot be taken back, so the second time is of use only to an heir who answered in the first
    that he or she accepts with inventory; art. 1015 does not say so. Demand on 1 June 2026, silence: on 15 July pure heir, and still within the time of
    art. 1015. -/
theorem inventory_after_silence :
    let today : Date := ⟨2026, 7, 15⟩
    outcome (some ⟨2026, 6, 1⟩) none today = some (.accepts .pure) ∧
    (InventoryStart.afterDemand ⟨2026, 6, 1⟩).until = some ⟨2026, 7, 31⟩ := by decide

/-- Last day to begin the inventory after the creditors and legatees were summoned, and last day to end it by the Code and by the Notarial Act.
    [CC art. 1017] «El inventario se principiará dentro de los treinta días siguientes a la citación de los acreedores y legatarios, y concluirá dentro de
    otros sesenta.»
    [BOE-A-1862-4073 art. 68] «El inventario deberá concluir dentro de los sesenta días a contar desde su comienzo.»
    Reading adopted for the Code: the sixty days follow the thirty. -/
def inventoryBeginsUntil (summoned : Date) : Date := civilExpiry summoned (.days 30)
def inventoryEndsUntilCode (summoned : Date) : Date := civilExpiry (inventoryBeginsUntil summoned) (.days 60)
def inventoryEndsUntilNotarialAct (begun : Date) : Date := civilExpiry begun (.days 60)

/-- FINDING: Code and Notarial Act count the sixty days from different days. An inventory begun five days after the summons must end 25 days earlier by the
    Notarial Act; if it began on the last possible day, the two agree. The finding rests on the reading that the *otros sesenta* of the Code
    follow the thirty; if they too count from the beginning, there is no difference. -/
theorem two_ends_of_the_inventory :
    let summoned : Date := ⟨2026, 3, 2⟩
    inventoryEndsUntilCode summoned = ⟨2026, 5, 31⟩ ∧ inventoryEndsUntilNotarialAct ⟨2026, 3, 7⟩ = ⟨2026, 5, 6⟩ ∧
    inventoryEndsUntilNotarialAct (inventoryBeginsUntil summoned) = inventoryEndsUntilCode summoned := by decide

/-- Longest time that the notary can give for just cause.
    [CC art. 1017] «podrá el Notario prorrogar este término por el tiempo que estime necesario, sin que pueda exceder de un año»
    [BOE-A-1862-4073 art. 68] «Si por justa causa se considerase insuficiente el plazo de sesenta días, podrá el Notario prorrogar el mismo hasta el máximo de
    un año.» Reading adopted: a year from the beginning, sixty days included. -/
def inventoryLongestEnd (begun : Date) : Date := civilExpiry begun (.years 1)

/-- What a late inventory does.
    [CC art. 1018] «Si por culpa o negligencia del heredero no se principiare o no se concluyere el inventario en los plazos y con las solemnidades prescritas en los
    artículos anteriores, se entenderá que acepta la herencia pura y simplemente.»
    [CC art. 1013] «La declaración a que se refieren los artículos anteriores no producirá efecto alguno si no va precedida o seguida de un inventario fiel y
    exacto de todos los bienes de la herencia» `none`: an inventory that is not faithful takes the effect from the declaration, and the article does not say
    what the heir then is; who left goods out knowingly loses the benefit (`losesBenefit`). -/
def kindAfterInventory (inTimeAndForm heirAtFault faithful : Bool) : Option Kind :=
  if !inTimeAndForm && heirAtFault then some .pure
  else if faithful then some .withInventory else none

/-- A delay that is not the heir's fault costs nothing. -/
theorem blameless_delay (t : Bool) : kindAfterInventory t false true = some .withInventory := by cases t <;> rfl

/-- Last day to declare after the inventory, for an heir who kept the right to deliberate; silence is again a pure acceptance.
    [CC art. 1019] «deberá manifestar al Notario, dentro de treinta días contados desde el siguiente a aquel en que se hubiese concluido el inventario, si
    repudia o acepta la herencia y si hace uso o no del beneficio de inventario. Pasados los treinta días sin hacer dicha manifestación, se entenderá que
    la acepta pura y simplemente.» -/
def deliberateUntil (inventoryDone : Date) : Date := civilExpiry inventoryDone (.days 30)

/-- A testator cannot forbid the inventory. [CC art. 1010] «Todo heredero puede aceptar la herencia a beneficio de inventario, aunque el testador se lo haya
    prohibido.» -/
def inventoryAllowed (_forbiddenByTestator : Bool) : Bool := true

/-- Who wins an inheritance in court that another held for more than a year is protected without inventory.
    [CC art. 1021] «El que reclame judicialmente una herencia de que otro se halle en posesión por más de un año, si venciere en el juicio, no tendrá obligación de
    hacer inventario para gozar de este beneficio, y sólo responderá de las cargas de la herencia con los bienes que le sean entregados.» -/
def inventoryNeeded (wonInCourt : Bool) (otherInPossessionSince claimed : Date) : Bool :=
  !(wonInCourt && decide (civilExpiry otherInPossessionSince (.years 1) < claimed))

/-! ## Liability -/

/-- How an heir lost the benefit.
    [CC art. 1024] «El heredero perderá el beneficio de inventario: 1.º Si a sabiendas dejare de incluir en el inventario alguno de los bienes, derechos o acciones de
    la herencia. 2.º Si antes de completar el pago de las deudas y legados enajenase bienes de la herencia sin autorización de todos los interesados, o no
    diese al precio de lo vendido la aplicación determinada al concederle la autorización.» «No obstante, podrá disponer de valores negociables que coticen en
    un mercado secundario a través de la enajenación en dicho mercado, y de los demás bienes mediante su venta en subasta pública notarial previamente
    notificada a todos los interesados, especificando en ambos casos la aplicación que se dará al precio obtenido.» -/
inductive Sale where
  | none
  | authorisedByAll (priceUsedAsSet : Bool)
  | listedSecuritiesOnTheMarket (useOfPriceStated : Bool)
  | notarialAuction (notifiedToAll useOfPriceStated : Bool)
  | other
  deriving DecidableEq, Repr

def losesBenefit (knowinglyLeftOut paymentsComplete : Bool) (s : Sale) : Bool :=
  knowinglyLeftOut || (!paymentsComplete && match s with
    | .none => false
    | .authorisedByAll used => !used
    | .listedSecuritiesOnTheMarket stated => !stated
    | .notarialAuction notified stated => !(notified && stated)
    | .other => true)

/-- After everybody is paid the heir may sell as he or she likes. -/
theorem free_after_payment (s : Sale) : losesBenefit false true s = false := by cases s <;> rfl

/-- How much an heir must pay in the end from the estate and from his or her own goods.
    [CC art. 1003] «Por la aceptación pura y simple, o sin beneficio de inventario, quedará el heredero responsable de todas las cargas de la herencia, no sólo con
    los bienes de ésta, sino también con los suyos propios.»
    [CC art. 1023] «El heredero no queda obligado a pagar las deudas y demás cargas de la herencia sino hasta donde alcancen los bienes de la misma.» «Conserva
    contra el caudal hereditario todos los derechos y acciones que tuviera contra el difunto.» «No se confunden para ningún efecto, en daño del heredero, sus
    bienes particulares con los que pertenezcan a la herencia.» -/
def owedFromOwnGoods (k : Kind) (estate charges : Nat) : Nat :=
  match k with
  | .pure => charges - estate
  | .withInventory => 0

/-- The kind of acceptance matters exactly when the charges exceed the estate. -/
theorem inventory_matters_iff (e c : Nat) : owedFromOwnGoods .pure e c ≠ owedFromOwnGoods .withInventory e c ↔ e < c := by
  simp only [owedFromOwnGoods]; omega

/-- Which goods answer for the debts if a married person accepts without inventory. That they answer if the other consented follows from
    the article by contrast only.
    [CC art. 995] «Cuando la herencia sea aceptada sin beneficio de inventario, por persona casada y no concurra el otro cónyuge, prestando su consentimiento a la
    aceptación, no responderán de las deudas hereditarias los bienes de la sociedad conyugal.» -/
def communityGoodsLiable (k : Kind) (otherSpouseConsented : Bool) : Bool := k == .pure && otherSpouseConsented

/-- Payment out of an estate accepted with inventory: creditors, legatees, heir.
    [CC art. 1027] «El administrador no podrá pagar los legados sino después de haber pagado a todos los acreedores.»
    [CC art. 1032] «Pagados los acreedores y legatarios, quedará el heredero en el pleno goce del remanente de la herencia.» -/
structure Paid where
  creditors : Nat
  legatees : Nat
  heir : Nat
  deriving DecidableEq, Repr

def pay (estate debts legacies : Nat) : Paid :=
  ⟨min debts estate, min legacies (estate - debts), estate - debts - legacies⟩

theorem payment_makes_the_estate (e d l : Nat) : (pay e d l).creditors + (pay e d l).legatees + (pay e d l).heir = e := by
  unfold pay; simp only; omega

/-- A legatee gets nothing while a creditor is not paid in full, and the heir nothing while a legatee is not. -/
theorem order_of_payment (e d l : Nat) :
    (0 < (pay e d l).legatees → (pay e d l).creditors = d) ∧ (0 < (pay e d l).heir → (pay e d l).legatees = l) := by
  unfold pay; simp only; omega

/-- How the creditors of the estate are served among themselves. -/
inductive CreditorOrder where
  | byRankingJudgment
  /-- Who comes first is paid first; whether the holder of a known better credit must be given security before. -/
  | asTheyCome (securityForBetterCredit : Bool)
  deriving DecidableEq, Repr

/-- [CC art. 1028] «Cuando haya juicio pendiente entre los acreedores sobre la preferencia de sus créditos, serán pagados por el orden y según el grado que
    señale la sentencia firme de graduación. No habiendo juicio pendiente entre los acreedores, serán pagados los que primero se presenten; pero, constando que
    alguno de los créditos conocidos es preferente, no se hará el pago sin previa caución a favor del acreedor de mejor derecho.» -/
def creditorOrder (rankingSuitPending betterCreditKnown : Bool) : CreditorOrder :=
  if rankingSuitPending then .byRankingJudgment else .asTheyCome betterCreditKnown

/-- What the heir's own creditors can have seized: only the remainder, and nothing before the creditors of the estate and the legatees are paid.
    [CC art. 1034] «Los acreedores particulares del heredero no podrán mezclarse en las operaciones de la herencia aceptada por éste a beneficio de inventario
    hasta que sean pagados los acreedores de la misma y los legatarios; pero podrán pedir la retención o embargo del remanente que pueda resultar a favor
    del heredero.» -/
def seizableByOwnCreditors (estate debts legacies : Nat) : Nat := (pay estate debts legacies).heir

/-- The heir's own creditors never compete with those of the estate, nor with the legatees. -/
theorem own_creditors_come_last (e d l : Nat) : 0 < seizableByOwnCreditors e d l ↔ d + l < e := by
  unfold seizableByOwnCreditors pay; simp only; omega

/-- A creditor who turns up after the legacies were paid.
    [CC art. 1029] «Si después de pagados los legados aparecieren otros acreedores, éstos sólo podrán reclamar contra los legatarios en el caso de no quedar en la
    herencia bienes suficientes para pagarles.» -/
def lateCreditorFromLegatees (credit leftInEstate legaciesPaid : Nat) : Nat := min (credit - leftInEstate) legaciesPaid

/-- How the goods are sold to pay. [CC art. 1030] «se realizará ésta en la forma establecida en el párrafo segundo del número 2.º del artículo 1024 de este Código, salvo si
    todos los herederos, acreedores y legatarios acordaren otra cosa» -/
def saleInOtherForm (heirsAgree creditorsAgree legateesAgree : Bool) : Bool := heirsAgree && creditorsAgree && legateesAgree

/-- The rules of the Code answer only where no regional civil law governs. -/
def outcomeUnder (law : CivilLaw) (n : Option Date) (a : Option (Date × Answer)) (today : Date) : Option (Option Answer) :=
  law.answer (outcome n a today)

end SpanishLaw.Family.Acceptance
