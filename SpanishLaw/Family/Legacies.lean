import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Legacies and accretion

What can be left as a legacy, legacies of things of others, loss of the legacy, debts and pensions, when the legatee owns and what the heir must hand
over, the order of payment, and the right of accretion among heirs and legatees.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 858-891, 981-987
LEFT OUT CC 864: a legacy of a thing of which only a part or a right belongs to the testator, the heir or the legatee
LEFT OUT CC 867, 868: pledge, mortgage and usufruct on the thing left
LEFT OUT CC 874: alternative legacies follow the law of alternative obligations
LEFT OUT CC 883: accessories, and the state at the death
-/

namespace SpanishLaw.Family.Legacies

open SpanishLaw.Core

/-! ## Who is charged -/

/-- The part of a legacy that each heir pays. `shares`: fractions of the heirs; `charged`: the one whom the testator charged.
    [CC art. 859] «Cuando el testador grave con un legado a uno de los herederos, él sólo quedará obligado a su cumplimiento. Si no gravare a ninguno en particular, quedarán
    obligados todos en la misma proporción en que sean herederos.» -/
def paidBy (legacy : Rat) (shares : List Rat) (charged : Option Nat) : List Rat :=
  match charged with
  | none => shares.map (legacy * ·)
  | some i => shares.mapIdx fun j _ => if j = i then legacy else 0

private theorem sum_mul (l : List Rat) (c : Rat) : (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- If nobody was named, the heirs pay the legacy exactly. -/
theorem heirs_pay_the_legacy (l : Rat) (shares : List Rat) (h : shares.sum = 1) : (paidBy l shares none).sum = l := by
  simp only [paidBy, sum_mul, h]; grind

/-- A legatee can be charged too, up to what he or she gets.
    [CC art. 858] «El testador podrá gravar con mandas y legados no sólo a su heredero, sino también a los legatarios. Éstos no estarán obligados a responder del gravamen sino
    hasta donde alcance el valor del legado.» -/
def legateePays (charge ownLegacy : Nat) : Nat := min charge ownLegacy

/-! ## Whose thing -/

/-- Who owned the thing when the will was made. -/
inductive OwnedBy where
  | testator
  | heirOrLegatee
  | legateeHimself
  /-- Somebody else; whether the testator is proved to have known it, and whether the testator bought it later. -/
  | stranger (testatorKnew : Finding) (acquiredLater : Bool)
  | outOfCommerce
  deriving DecidableEq, Repr

/-- What the legatee gets. -/
inductive Gets where
  | thing
  /-- The heir must buy it, or pay its just value if that is impossible. -/
  | thingOrValue
  | nothing
  deriving DecidableEq, Repr

/-- [CC art. 861] «El legado de cosa ajena si el testador, al legarla, sabía que lo era, es válido. El heredero estará obligado a adquirirla para entregarla al legatario; y, no
    siéndole posible, a dar a éste su justa estimación. La prueba de que el testador sabía que la cosa era ajena corresponde al legatario.»
    [CC art. 862] «Si el testador ignoraba que la cosa que legaba era ajena, será nulo el legado. Pero será válido si la adquiere después de otorgado el testamento.»
    [CC art. 863] «Será válido el legado hecho a un tercero de una cosa propia del heredero o de un legatario, quienes, al aceptar la sucesión, deberán entregar la cosa legada
    o su justa estimación, con la limitación establecida en el artículo siguiente. Lo dispuesto en el párrafo anterior se entiende sin perjuicio de la legítima de
    los herederos forzosos.»
    [CC art. 865] «Es nulo el legado de cosas que están fuera del comercio.»
    [CC art. 866] «No producirá efecto el legado de cosa que al tiempo de hacerse el testamento fuera ya propia del legatario, aunque en ella tuviese algún derecho otra persona. Si el
    testador dispone expresamente que la cosa sea liberada de este derecho o gravamen, valdrá en cuanto a esto el legado.» That release is not modelled.
    [CC art. 878] «Si la cosa legada era propia del legatario a la fecha del testamento, no vale el legado, aunque después haya sido enajenada.» -/
def OwnedBy.gets : OwnedBy → Gets
  | .testator => .thing
  | .heirOrLegatee => .thingOrValue
  | .legateeHimself | .outOfCommerce => .nothing
  | .stranger knew later => if later then .thing else if knew.isEstablished then .thingOrValue else .nothing

/-- Error voids the legacy and knowledge saves it; in doubt the legatee, who has to prove, gets nothing. -/
theorem doubt_harms_the_legatee : (OwnedBy.stranger .unassessed false).gets = .nothing ∧ (OwnedBy.stranger .established false).gets = .thingOrValue := by
  decide

/-- The legatee who acquired the thing after the will.
    [CC art. 878] «Si el legatario la hubiese adquirido por título lucrativo después de aquella fecha, nada podrá pedir por ello; mas, si la adquisición se hubiese hecho por
    título oneroso, podrá pedir al heredero que le indemnice de lo que haya dado por adquirirla.» -/
def refundForPurchase (gratuitous : Bool) (price : Nat) : Nat := if gratuitous then 0 else price

/-- Things named by kind only.
    [CC art. 875] «El legado de cosa mueble genérica será válido aunque no haya cosas de su género en la herencia. El legado de cosa inmueble no determinada sólo será válido si la
    hubiere de su género en la herencia. La elección será del heredero, quien cumplirá con dar una cosa que no sea de la calidad inferior ni de la superior.»
    [CC art. 876] «Siempre que el testador deje expresamente la elección al heredero o al legatario, el primero podrá dar, o el segundo elegir, lo que mejor les pareciere.»
    [CC art. 877] «una vez hecha la elección, será irrevocable» -/
def genericValid (movable inEstate : Bool) : Bool := movable || inEstate

theorem a_flat_in_general : genericValid false false = false ∧ genericValid true false = true := by decide

/-! ## Loss -/

/-- What happened to the thing after the will. -/
inductive Event where
  /-- Transformed so that it has neither its form nor its name any more. -/
  | transformed
  /-- Alienated in whole or in part (the fraction), by whatever title. `back`: the testator got it back,
      by a pact of repurchase or otherwise. -/
  | alienated (part : Rat) (back backByRepurchasePact : Bool)
  /-- Perished in the testator's life, or later without fault of the heir. -/
  | perished
  | perishedByFaultOfHeir
  | nothing

/-- The fraction of the thing that the legatee can still claim.
    [CC art. 869] «El legado quedará sin efecto: 1.º Si el testador transforma la cosa legada, de modo que no conserve ni la forma ni la denominación que tenía. 2.º Si el testador
    enajena, por cualquier título o causa, la cosa legada o parte de ella, entendiéndose en este último caso que el legado queda sólo sin efecto respecto a la parte
    enajenada. Si después de la enajenación volviere la cosa al dominio del testador, aunque sea por la nulidad del contrato, no tendrá después de este hecho fuerza el
    legado, salvo el caso en que la readquisición se verifique por pacto de retroventa. 3.º Si la cosa legada perece del todo viviendo el testador o después de su muerte
    sin culpa del heredero.» For the fault of the heir the article keeps the claim; its amount is an indemnity. -/
def Event.leaves : Event → Rat
  | .transformed | .perished => 0
  | .alienated part back byPact => if back && byPact then 1 else 1 - part
  | .perishedByFaultOfHeir | .nothing => 1

/-- A sale revokes the legacy even if it was void from the start. The testator who sold under a void contract and has the thing back never ceased to own it, and the
    legacy is lost all the same; the same thing sold with a pact of repurchase and bought back stays left to the legatee. -/
theorem void_sale_revokes : (Event.alienated 1 true false).leaves = 0 ∧ (Event.alienated 1 true true).leaves = 1 := by
  constructor <;> decide +kernel

/-! ## Claims, debts, pensions -/

/-- A legacy of a claim against a third person, or of the release of the legatee's own debt.
    [CC art. 870] «sólo surtirá efecto en la parte del crédito o de la deuda subsistente al tiempo de morir el testador» «En ambos casos, el legado comprenderá los intereses que por
    el crédito o la deuda se debieren al morir el testador.»
    [CC art. 871] «Caduca el legado de que se habla en el artículo anterior si el testador, después de haberlo hecho, demandare judicialmente al deudor para el pago de su deuda,
    aunque éste no se haya realizado al tiempo del fallecimiento.» -/
def claimLeft (subsistingAtDeath interestDue : Nat) (testatorSuedDebtor : Bool) : Nat := if testatorSuedDebtor then 0 else subsistingAtDeath + interestDue

/-- [CC art. 872] «El legado genérico de liberación o perdón de las deudas comprende las existentes al tiempo de hacerse el testamento, no las posteriores.» -/
def releasedByGeneralWords (debtBorn will : Date) : Bool := decide (debtBorn ≤ will)

/-- What a creditor gets who is also a legatee. [CC art. 873] «El legado hecho a un acreedor no se imputará en pago de su crédito, a no ser que el testador lo declare
    expresamente. En este caso, el acreedor tendrá derecho a cobrar el exceso del crédito o del legado.» -/
def creditorGets (credit legacy : Nat) (saidToPay : Bool) : Nat := if saidToPay then max credit legacy else credit + legacy

theorem silence_gives_both (c l : Nat) : creditorGets c l true ≤ creditorGets c l false := by simp [creditorGets]; omega

inductive Support where
  | education | maintenance
  deriving DecidableEq, Repr

/-- [CC art. 879] «El legado de educación dura hasta que el legatario sea mayor de edad. El de alimentos dura mientras viva el legatario, si el testador no dispone otra cosa.» -/
def supportRuns (s : Support) (age : Nat) (alive : Bool) : Bool :=
  alive && match s with
    | .education => decide (age < 18)
    | .maintenance => true

/-- Number of instalments due for a pension from the death. `begun`: periods begun in the legatee's life, the first included.
    [CC art. 880] «el legatario podrá exigir la del primer período, así que muera el testador, y la de los siguientes en el principio de cada uno de ellos, sin que haya lugar a la
    devolución aunque el legatario muera antes que termine el período comenzado» -/
def instalments (begun amount : Nat) : Nat := begun * amount

/-! ## Ownership and delivery -/

/-- From when the legacy belongs to the legatee and passes to his or her heirs.
    [CC art. 881] «El legatario adquiere derecho a los legados puros y simples desde la muerte del testador, y lo transmite a sus herederos.»
    [CC art. 882] «Cuando el legado es de cosa específica y determinada, propia del testador, el legatario adquiere su propiedad desde que aquél muere, y hace suyos los frutos o
    rentas pendientes, pero no las rentas devengadas y no satisfechas antes de la muerte. La cosa legada correrá desde el mismo instante a riesgo del legatario»
    [CC art. 884] «Si el legado no fuere de cosa específica y determinada, sino genérico o de cantidad, sus frutos e intereses desde la muerte del testador corresponderán al
    legatario cuando el testador lo hubiese dispuesto expresamente.» -/
def fruitsFromDeath (specificThingOfTestator saidExpressly : Bool) : Bool := specificThingOfTestator || saidExpressly

/-- Owner from the death, and yet not free to take: the thing must be asked for.
    [CC art. 885] «El legatario no puede ocupar por su propia autoridad la cosa legada, sino que debe pedir su entrega y posesión al heredero o al albacea, cuando éste se halle
    autorizado para darla.» -/
def mayTakePossessionAlone : Bool := false

/-- What the heir can hand over instead.
    [CC art. 886] «El heredero debe dar la misma cosa legada, pudiendo hacerlo, y no cumple con dar su estimación. Los legados en dinero deberán ser pagados en esta especie, aunque
    no lo haya en la herencia. Los gastos necesarios para la entrega de la cosa legada serán a cargo de la herencia, pero sin perjuicio de la legítima.» -/
def valueInsteadOfThing (thingCanBeGiven : Bool) : Bool := !thingCanBeGiven

/-- Warranty for eviction only if the thing was named by kind. [CC art. 860] «El obligado a la entrega del legado responderá en caso de evicción, si la cosa fuere indeterminada y se
    señalase sólo por género o especie.» -/
def warrantyOwed (namedByKindOnly : Bool) : Bool := namedByKindOnly

/-- Taking one of two legacies and refusing the other.
    [CC art. 889] «El legatario no podrá aceptar una parte del legado y repudiar la otra, si ésta fuere onerosa.»
    [CC art. 890] «El legatario de dos legados, de los que uno fuere oneroso, no podrá renunciar éste y aceptar el otro. Si los dos son onerosos o gratuitos, es libre para
    aceptarlos todos o repudiar el que quiera. El heredero que sea al mismo tiempo legatario podrá renunciar la herencia y aceptar el legado, o renunciar éste y aceptar
    aquélla.» -/
def mayRefuseOnly (refusedIsOnerous keptIsOnerous : Bool) : Bool := !refusedIsOnerous || keptIsOnerous

/-- The same for a part of one legacy, by art. 889: an onerous part can never be refused alone, whatever the rest is. -/
def mayRefusePart (refusedIsOnerous : Bool) : Bool := !refusedIsOnerous

/-- Two burdens in two legacies can be parted, two burdens in one legacy cannot. -/
theorem two_legacies_or_one : mayRefuseOnly true true = true ∧ mayRefusePart true = false := by decide

/-- One can never keep the free gift and throw away the charged one; the other way round one can. -/
theorem no_cherry_picking : mayRefuseOnly true false = false ∧ mayRefuseOnly false true = true := by decide

/-! ## Order of payment -/

inductive LegacyKind where
  | remuneratory | certainThingOfEstate | declaredPreferred | maintenance | education | other
  deriving DecidableEq, Repr

/-- [CC art. 887] «Si los bienes de la herencia no alcanzaren para cubrir todos los legados, el pago se hará en el orden siguiente: 1.º Los legados remuneratorios. 2.º Los legados de
    cosa cierta y determinada, que forme parte del caudal hereditario. 3.º Los legados que el testador haya declarado preferentes. 4.º Los de alimentos. 5.º Los de
    educación. 6.º Los demás a prorrata.» -/
def LegacyKind.rank : LegacyKind → Nat
  | .remuneratory => 1
  | .certainThingOfEstate => 2
  | .declaredPreferred => 3
  | .maintenance => 4
  | .education => 5
  | .other => 6

/-- Payment of the sums of the six ranks, in their order, from what there is. -/
def payInOrder : Nat → List Nat → List Nat
  | _, [] => []
  | have_, l :: ls => min have_ l :: payInOrder (have_ - l) ls

theorem payInOrder_sum (h : Nat) (ls : List Nat) : (payInOrder h ls).sum = min h ls.sum := by
  induction ls generalizing h with
  | nil => simp [payInOrder]
  | cons l ls ih => simp only [payInOrder, List.sum_cons, ih]; omega

/-- In which order legacies are cut to make up the forced portion: only the preferred one waits.
    [CC art. 820] «La reducción de éstas se hará a prorrata, sin distinción alguna.» «Si el testador hubiere dispuesto que se pague cierto legado con preferencia a otros, no sufrirá
    aquél reducción sino después de haberse aplicado éstos por entero al pago de la legítima.» -/
def LegacyKind.rankForPortion : LegacyKind → Nat
  | .declaredPreferred => 1
  | _ => 2

/-- FINDING: two orders for one shortage. If the estate cannot pay all legacies, art. 887 pays a remuneratory legacy before one that the testator declared preferred; if the shortage
    comes from a forced portion, art. 820 cuts the remuneratory one first and the preferred one last. The word of the testator weighs less than the kind in the one
    case and more in the other, and nothing says which order holds if both causes meet. -/
theorem two_orders :
    LegacyKind.remuneratory.rank < LegacyKind.declaredPreferred.rank ∧
    LegacyKind.declaredPreferred.rankForPortion < LegacyKind.remuneratory.rankForPortion := by decide

/-- Debts if everything is left in legacies. [CC art. 891] «Si toda la herencia se distribuye en legados, se prorratearán las deudas y gravámenes de ella entre los legatarios a
    proporción de sus cuotas, a no ser que el testador hubiera dispuesto otra cosa.» -/
def debtOfLegatee (debts own all : Rat) : Rat := debts * own / all

/-! ## Accretion -/

/-- Whether a vacant share goes to those called with the one who fails.
    [CC art. 982] «1.º Que dos o más sean llamados a una misma herencia, o a una misma porción de ella, sin especial designación de partes. 2.º Que uno de los llamados muera antes que el
    testador, o que renuncie la herencia, o sea incapaz de recibirla.»
    [CC art. 983] «Se entenderá hecha la designación por partes sólo en el caso de que el testador haya determinado expresamente una cuota para cada heredero. La frase “por mitad o por
    partes iguales” u otras que, aunque designen parte alícuota, no fijan ésta numéricamente o por señales que hagan a cada uno dueño de un cuerpo de bienes
    separado, no excluyen el derecho de acrecer.» -/
inductive Wording where
  | noParts
  /-- The words "in halves" or "in equal parts". -/
  | equalPartsInWords
  /-- A quota for each in numbers, or goods for each. -/
  | quotaForEach
  deriving DecidableEq, Repr

inductive Vacant where
  | toCoheirs | toSubstitute | toHeirsOfTheLaw
  /-- Back into the mass of the estate. -/
  | toEstate
  deriving DecidableEq, Repr

/-- [CC art. 986] «En la sucesión testamentaria, cuando no tenga lugar el derecho de acrecer, la porción vacante del instituido, a quien no se hubiese designado sustituto, pasará a los
    herederos legítimos del testador, los cuales la recibirán con las mismas cargas y obligaciones.»
    [CC art. 888] «Cuando el legatario no pueda o no quiera admitir el legado, o éste, por cualquier causa, no tenga efecto, se refundirá en la masa de la herencia, fuera de
    los casos de sustitución y derecho de acrecer.»
    [CC art. 987] «El derecho de acrecer tendrá también lugar entre los legatarios y los usufructuarios en los términos establecidos para los herederos.» -/
def vacantShare (legacy substituteNamed calledTogether : Bool) (w : Wording) : Vacant :=
  if substituteNamed then .toSubstitute
  else if calledTogether && w != .quotaForEach then .toCoheirs
  else if legacy then .toEstate
  else .toHeirsOfTheLaw

/-- A legacy that fails helps the heirs named, a share that fails helps the heirs of the law. -/
theorem failed_legacy_and_failed_share (t : Bool) :
    vacantShare true false t .quotaForEach = .toEstate ∧ vacantShare false false t .quotaForEach = .toHeirsOfTheLaw := by cases t <;> decide

/-- "In equal parts" and "a half to each" sound alike; the first keeps the vacant share among the heirs named, the second, written as 50 %, sends it to the heirs of the law. -/
theorem equal_parts_or_fifty_percent :
    vacantShare false false true .equalPartsInWords = .toCoheirs ∧ vacantShare false false true .quotaForEach = .toHeirsOfTheLaw := by decide

/-- Among forced heirs the vacant portion goes by another road to the same persons.
    [CC art. 985] «Entre los herederos forzosos el derecho de acrecer sólo tendrá lugar cuando la parte de libre disposición se deje a dos o más de ellos, o a alguno de ellos y a un
    extraño. Si la parte repudiada fuere la legítima, sucederán en ella los coherederos por su derecho propio, y no por el derecho de acrecer.»
    [CC art. 984] «Los herederos a quienes acrezca la herencia sucederán en todos los derechos y obligaciones que tendría el que no quiso o no pudo recibirla.»
    [CC art. 981] «En las sucesiones legítimas la parte del que repudia la herencia acrecerá siempre a los coherederos.» -/
def byOwnRight (repudiatedIsForcedPortion : Bool) : Bool := repudiatedIsForcedPortion

end SpanishLaw.Family.Legacies
