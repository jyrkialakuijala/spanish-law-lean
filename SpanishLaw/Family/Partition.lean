import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Family.Acceptance

/-!
# Partition of the inheritance

Who can ask for the division and when it must wait, the ban of the testator, partition by the testator, by a *contador-partidor* and by the
heirs, approval for minors, the right to buy back a share sold to a stranger, warranty, rescission, and the creditors.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 397-399, 959-967, 999, 1000, 1024, 1051-1087
COVERS L:2000:1 782, 786-787
LEFT OUT CC 999, 1000, 1024: only as far as a sale before the partition touches them; the rest is in `Family/Acceptance`
LEFT OUT CC 960, 961, 962, 963, 965, 967: notices, precautions and administration while a widow is pregnant
LEFT OUT CC 1065, 1066: who keeps the title deeds
LEFT OUT CC 1086: land charged with a perpetual rent
LEFT OUT CC 1700: companies with a form of the Commercial Code, and other causes that end a company
LEFT OUT L:2000:1 787: the hearing after an opposition
-/

namespace SpanishLaw.Family.Partition

open SpanishLaw.Core

/-! ## Who can ask, and when -/

/-- Somebody who wants the division. -/
structure Applicant where
  coheir : Bool
  /-- Free administration and disposal of one's goods; if not, a legal representative acts, or what the support measures say. -/
  freeDisposal : Bool
  representedAsTheLawAsks : Bool
  /-- Heir under a condition that is not yet met. -/
  conditionPending : Bool
  deriving DecidableEq, Repr

/-- No time bars the claim, and the spouse of an heir is not needed.
    [CC art. 1052] «Todo coheredero que tenga la libre administración y disposición de sus bienes podrá pedir en cualquier tiempo la partición de la
    herencia. Lo harán sus representantes legales si el coheredero está en situación de ausencia. Si el coheredero contase con medidas de apoyo por
    razón de discapacidad, se estará a lo que se disponga en estas.»
    [CC art. 1053] «Cualquiera de los cónyuges podrá pedir la partición de la herencia sin intervención del otro.»
    [CC art. 1054] «Los herederos bajo condición no podrán pedir la partición hasta que aquélla se cumpla.»
    [CC art. 1965] «No prescribe entre coherederos, condueños o propietarios de fincas colindantes la acción para pedir la partición de la herencia» -/
def Applicant.mayAsk (a : Applicant) : Bool := a.coheir && (a.freeDisposal || a.representedAsTheLawAsks) && !a.conditionPending

/-- The other heirs need not wait for the condition of one: they give security and the partition is provisional.
    [CC art. 1054] «Pero podrán pedirla los otros coherederos, asegurando competentemente el derecho de los primeros para el caso de cumplirse la condición; y,
    hasta saberse que ésta ha faltado o no puede ya verificarse, se entenderá provisional la partición.» -/
def othersMayAsk (conditionalCoheir securityGiven : Bool) : Bool := !conditionalCoheir || securityGiven

/-- The heirs of a co-heir who died before the partition: any one of them can ask, and those who take part do so by one representative.
    [CC art. 1055] «Si antes de hacerse la partición muere uno de los coherederos, dejando dos o más herederos, bastará que uno de éstos la pida; pero todos los que
    intervengan en este último concepto deberán comparecer bajo una sola representación.» -/
def heirsOfCoheirMayAsk (asking representatives : Nat) : Bool := decide (0 < asking) && representatives == 1

/-- No majority among them is needed, only one voice. -/
theorem one_voice (n r : Nat) : heirsOfCoheirMayAsk (n + 1) r = true ↔ r = 1 := by simp [heirsOfCoheirMayAsk]

/-- The ban of the testator on dividing. -/
structure Ban where
  express : Bool
  /-- A time is set, or follows from the nature of the matter. -/
  forATime : Bool
  deriving DecidableEq, Repr

/-- What puts an end to the ban: causes that end a company. -/
inductive EndCause where
  | none
  | timeRunOut
  | thingLost
  | deathOrInsolvencyOfCoheir
  /-- The will of one co-heir, declared in good faith and in due time, with or without a just reason as a court finds it. -/
  | willOfOne (justReason : Bool)
  deriving DecidableEq, Repr

/-- [CC art. 1051] «Ningún coheredero podrá ser obligado a permanecer en la indivisión de la herencia, a menos que el testador prohíba expresamente la
    división. Pero, aun cuando la prohíba, la división tendrá siempre lugar mediante alguna de las causas por las cuales se extingue la sociedad.»
    [CC art. 1700] «Cuando expira el término por que fue constituida.» «Cuando se pierde la cosa, o se termina el negocio que le sirve de objeto.» «Por muerte o
    concurso de cualquiera de los socios» «Por la voluntad de cualquiera de los socios, con sujeción a lo dispuesto en los artículos 1.705 y 1.707.»
    [CC art. 1705] «La disolución de la sociedad por la voluntad o renuncia de uno de los socios únicamente tiene lugar cuando no se ha señalado término para
    su duración, o no resulta éste de la naturaleza del negocio.»
    [CC art. 1707] «ha sido constituida por tiempo determinado, a no intervenir justo motivo» -/
def Ban.binds (b : Ban) (c : EndCause) : Bool :=
  b.express && match c with
    | .none => true
    | .timeRunOut | .thingLost | .deathOrInsolvencyOfCoheir => false
    | .willOfOne just => b.forATime && !just

/-- FINDING: a ban without a time binds nobody, though art. 1051 lets the testator forbid the division. The article sends it to the causes that end a company, and a company without a term ends by the will of
    any partner; so each co-heir can divide by saying so in good faith and in due
    time. This rests on applying artt. 1700, 1705 and 1707 to co-heirs as they stand. Only a ban for a time holds, and against that a just reason is enough. The article sets
    no longest time, while the agreement of co-owners is limited to ten years.
    [CC art. 400] «Esto no obstante, será válido el pacto de conservar la cosa indivisa por tiempo determinado, que no exceda de diez años» -/
theorem ban_without_a_time_binds_nobody (express just : Bool) : (Ban.mk express false).binds (.willOfOne just) = false := by
  cases express <;> rfl

theorem ban_binds_iff (b : Ban) (just : Bool) : b.binds (.willOfOne just) = true ↔ b.express = true ∧ b.forATime = true ∧ just = false := by
  obtain ⟨e, f⟩ := b; cases e <;> cases f <;> cases just <;> decide

/-- While a widow, or a surviving spouse who can bear the child, is pregnant, nothing is divided.
    [CC art. 959] «Cuando la viuda crea haber quedado encinta, deberá ponerlo en conocimiento de los que tengan a la herencia un derecho de tal naturaleza que
    deba desaparecer o disminuir por el nacimiento del póstumo.»
    [CC art. 966] «La división de la herencia se suspenderá hasta que se verifique el parto o el aborto, o resulte por el transcurso del tiempo que la viuda no
    estaba encinta. Sin embargo, el administrador podrá pagar a los acreedores, previo mandato judicial.»
    [CC art. 964] «La viuda que quede encinta, aun cuando sea rica, deberá ser alimentada de los bienes hereditarios»
    [CC art. 958-bis] «Todas las referencias realizadas a la viuda en esta sección, se entenderán hechas a la viuda o al cónyuge supérstite gestante.» -/
def suspendedByPregnancy (pregnant ended : Bool) : Bool := pregnant && !ended

/-! ## Who divides -/

inductive Divider where
  /-- The testator, among the living or in the will. -/
  | testator
  /-- A person named by the testator (*contador-partidor*); whether that person is a co-heir. -/
  | namedByTestator (isCoheir : Bool)
  /-- Appointed by the court clerk or a notary at the request of heirs and legatees with this share of the estate. -/
  | appointed (shareOfApplicants : Rat) (dividerInOffice : Bool)
  /-- The heirs themselves: all of age with free administration of their goods, or represented as the law asks (`Representative`); whether the
      testator divided or named somebody to do it. -/
  | heirs (allFreeOrRepresented allAgree testatorProvided : Bool)
  deriving DecidableEq

/-- [CC art. 1056] «Cuando el testador hiciere, por acto entre vivos o por última voluntad, la partición de sus bienes, se pasará por ella, en cuanto no perjudique
    a la legítima de los herederos forzosos.»
    [CC art. 1057] «El testador podrá encomendar por acto “inter vivos” o “mortis causa” para después de su muerte la simple facultad de hacer la partición a
    cualquier persona que no sea uno de los coherederos. No habiendo testamento, contador-partidor en él designado o vacante el cargo, el Secretario judicial o el
    Notario, a petición de herederos y legatarios que representen, al menos, el 50 por 100 del haber hereditario, y con citación de los demás interesados, si su
    domicilio fuere conocido, podrá nombrar un contador-partidor dativo»
    [CC art. 1058] «Cuando el testador no hubiese hecho la partición, ni encomendado a otro esta facultad, si los herederos fueren mayores y tuvieren la libre
    administración de sus bienes, podrán distribuir la herencia de la manera que tengan por conveniente.»
    [CC art. 1060] «Cuando los menores estén legalmente representados en la partición, no será necesaria la intervención ni la autorización judicial»
    [CC art. 1059] «Cuando los herederos mayores de edad no se entendieren sobre el modo de hacer la partición, quedará a salvo su derecho para que lo ejerciten en la
    forma prevenida en la Ley de Enjuiciamiento Civil.» -/
def Divider.mayDivide : Divider → Bool
  | .testator => true
  | .namedByTestator isCoheir => !isCoheir
  | .appointed share inOffice => decide (1 / 2 ≤ share) && !inOffice
  | .heirs free agree provided => free && agree && !provided

/-- Half of the estate is enough to have a divider appointed; no majority of heads is asked. -/
theorem half_is_enough : (Divider.appointed (1 / 2) false).mayDivide = true ∧ (Divider.appointed (49 / 100) false).mayDivide = false := by
  constructor <;> decide +kernel

/-- Whether the partition of an appointed divider needs approval.
    [CC art. 1057] «La partición así realizada requerirá aprobación del Secretario judicial o del Notario, salvo confirmación expresa de todos los herederos y
    legatarios.» -/
def appointedNeedsApproval (allConfirm : Bool) : Bool := !allConfirm

/-- An heir under parental authority or guardianship does not stop the divider, but the goods must be listed.
    [CC art. 1057] «Lo dispuesto en este artículo y en el anterior se observará aunque entre los coherederos haya alguno sujeto a patria potestad o tutela; pero el
    contador-partidor deberá en estos casos inventariar los bienes de la herencia, con citación de los representantes legales de dichas personas.» -/
def dividerNeedsInventory (minorOrWardAmongHeirs : Bool) : Bool := minorOrWardAmongHeirs

/-- Who represents an heir in the partition. -/
inductive Representative where
  | parents
  | guardian
  /-- *Curador* with powers of representation. -/
  | curator
  /-- *Defensor judicial*; whether the appointment dispensed with the approval. -/
  | specialRepresentative (dispensed : Bool)
  deriving DecidableEq, Repr

/-- Whether the finished partition needs the approval of the court. No permission is needed beforehand.
    [CC art. 1060] «Cuando los menores estén legalmente representados en la partición, no será necesaria la intervención ni la autorización judicial, pero el tutor
    necesitará aprobación judicial de la ya efectuada.» «Tampoco será necesaria autorización ni intervención judicial en la partición realizada por el curador con
    facultades de representación. La partición una vez practicada requerirá aprobación judicial. La partición realizada por el defensor judicial designado para
    actuar en la partición en nombre de un menor o de una persona a cuyo favor se hayan establecido medidas de apoyo, necesitará la aprobación judicial, salvo
    que se hubiera dispuesto otra cosa al hacer el nombramiento.» -/
def Representative.needsApproval : Representative → Bool
  | .parents => false
  | .guardian | .curator => true
  | .specialRepresentative dispensed => !dispensed

/-- Parents alone never need the court. -/
theorem parents_need_no_court (r : Representative) : r.needsApproval = false ↔ r = .parents ∨ r = .specialRepresentative true := by
  cases r with
  | specialRepresentative d => cases d <;> decide
  | _ => decide

/-- The testator who wants to keep a business whole or the control of a company pays the others in money, at the latest five years after the death.
    [CC art. 1056] «El testador que en atención a la conservación de la empresa o en interés de su familia quiera preservar indivisa una explotación económica o bien
    mantener el control de una sociedad de capital o grupo de éstas podrá usar de la facultad concedida en este artículo, disponiendo que se pague en metálico su
    legítima a los demás interesados. A tal efecto, no será necesario que exista metálico suficiente en la herencia para el pago, siendo posible realizar el
    abono con efectivo extrahereditario y establecer por el testador o por el contador-partidor por él designado aplazamiento, siempre que éste no supere cinco
    años a contar desde el fallecimiento del testador» «Si no se hubiere establecido la forma de pago, cualquier legitimario podrá exigir su legítima en bienes de la
    herencia.» The rules of artt. 843 and 844 on approval and notice do not hold (`ForcedHeirship.CashOrder`): «No será de aplicación a la partición así realizada
    lo dispuesto en el artículo 843 y en el párrafo primero del artículo 844.» -/
def businessDeferralValid (death lastPayment : Date) : Bool := decide (lastPayment ≤ civilExpiry death (.years 5))

theorem deferral_example : businessDeferralValid ⟨2026, 4, 1⟩ ⟨2031, 4, 1⟩ = true ∧ businessDeferralValid ⟨2026, 4, 1⟩ ⟨2031, 4, 2⟩ = false := by decide

/-- A thing that cannot be divided, or would lose much by it.
    [CC art. 1061] «En la partición de la herencia se ha de guardar la posible igualdad, haciendo lotes o adjudicando a cada uno de los coherederos cosas de la misma
    naturaleza, calidad o especie.»
    [CC art. 1062] «Cuando una cosa sea indivisible o desmerezca mucho por su división, podrá adjudicarse a uno, a calidad de abonar a los otros el exceso en dinero.
    Pero bastará que uno solo de los herederos pida su venta en pública subasta, y con admisión de licitadores extraños, para que así se haga.» -/
inductive Indivisible where
  | adjudicatedToOne | publicAuction
  deriving DecidableEq, Repr

def indivisibleThing (heirsAskingForAuction : Nat) : Indivisible := if 0 < heirsAskingForAuction then .publicAuction else .adjudicatedToOne

/-- One heir against all others can force the auction. -/
theorem one_forces_the_auction (n : Nat) : indivisibleThing (n + 1) = .publicAuction := by simp [indivisibleThing]

/-- What co-heirs settle among themselves. [CC art. 1063] «Los coherederos deben abonarse recíprocamente en la partición las rentas y frutos que cada uno haya percibido
    de los bienes hereditarios, las impensas útiles y necesarias hechas en los mismos, y los daños ocasionados por malicia o negligencia.»
    [CC art. 1064] «Los gastos de partición, hechos en interés común de todos los coherederos, se deducirán de la herencia; los hechos en interés particular de uno de
    ellos, serán a cargo del mismo.» Positive: the heir owes the estate. -/
def settlement (fruitsTaken usefulExpenses damageByFault : Int) : Int := fruitsTaken - usefulExpenses + damageByFault

/-! ## Sale of a share to a stranger -/

/-- A co-heir sold the hereditary right before the partition. -/
structure ShareSale where
  toStranger : Bool
  beforePartition : Bool
  notified : Option Date
  deriving DecidableEq, Repr

/-- Whether co-heirs can step into the place of the buyer on day `d` for the price. Without notice the month does not run.
    [CC art. 1067] «Si alguno de los herederos vendiere a un extraño su derecho hereditario antes de la partición, podrán todos o cualquiera de los coherederos
    subrogarse en lugar del comprador, reembolsándole el precio de la compra, con tal que lo verifiquen en término de un mes, a contar desde que esto se les haga
    saber.» -/
def ShareSale.redeemable (s : ShareSale) (d : Date) (pricePaid : Bool) : Bool :=
  s.toStranger && s.beforePartition && pricePaid && match s.notified with
    | none => true
    | some n => decide (d ≤ civilExpiry n (.months 1))

/-- Notice on 31 January 2027: until 28 February, a Sunday. -/
theorem redemption_example :
    let s : ShareSale := ⟨true, true, some ⟨2027, 1, 31⟩⟩
    s.redeemable ⟨2027, 2, 28⟩ true = true ∧ s.redeemable ⟨2027, 3, 1⟩ true = false := by decide

/-- A sale to a co-heir opens no right to anybody. -/
theorem sale_within_the_family (b : Bool) (n : Option Date) (d : Date) (p : Bool) : (ShareSale.mk false b n).redeemable d p = false := by
  simp [ShareSale.redeemable]

/-! ## Sale of goods before the partition -/

/-- What an heir sells before the partition. -/
inductive SoldThing where
  /-- The right as heir, or a part of it: `ShareSale`. -/
  | ownRight
  /-- A certain thing of the estate: the flat, the car, the shares. -/
  | certainThing
  deriving DecidableEq, Repr

/-- One heir in the sale. -/
structure Seller where
  /-- Signs, or somebody signs for him with power or by law. A surviving spouse who still owns a part of the thing, because the community property was not yet divided, counts as one of them. -/
  signs : Bool
  /-- Full age and no support measures that touch the sale; else the leave of the court that `ActsForOthers` or `CapacitySupport` ask for is there. -/
  capableOrAuthorised : Bool
  deriving DecidableEq, Repr

def Seller.binds (s : Seller) : Bool := s.signs && s.capableOrAuthorised

/-- Whether the sale passes the whole of what is sold. READING: the code has no rule on the sale of a certain thing of an undivided estate; it is taken from the co-ownership of article 397, a sale being more than an alteration. A majority, which is enough for the management, is not enough here.
    [CC art. 397] «Ninguno de los condueños podrá, sin consentimiento de los demás, hacer alteraciones en la cosa común, aunque de ellas pudieran resultar ventajas para todos.»
    [CC art. 398] «Para la administración y mejor disfrute de la cosa común serán obligatorios los acuerdos de la mayoría de los partícipes.»
    [CC art. 399] «Todo condueño tendrá la plena propiedad de su parte» «pudiendo en su consecuencia enajenarla, cederla o hipotecarla» «salvo si se tratare de derechos personales.» -/
def salePassesAll (what : SoldThing) (seller : Seller) (otherHeirs : List Seller) : Bool :=
  match what with
  | .ownRight => seller.binds
  | .certainThing => seller.binds && otherHeirs.all Seller.binds

/-- Whether the sale takes effect as to the thing when one heir sold alone: only so far as the thing falls to him in the partition.
    [CC art. 399] «el efecto de la enajenación o de la hipoteca con relación a los condueños estará limitado a la porción que se adjudique en la división al cesar la comunidad.» [CC art. 1068] «La partición legalmente hecha confiere a cada heredero la propiedad exclusiva de los bienes que le hayan sido adjudicados.» -/
def soloSaleEffective (thingFallsToSeller : Bool) : Bool := thingFallsToSeller

/-- Heirs who sell have accepted, even if none of them said so. The exception is a sale that only preserves the estate, such as that of goods that would spoil, made without taking the title of heir. [CC art. 1000] «Cuando el heredero vende, dona o cede su derecho a un extraño, a todos sus coherederos o a alguno de ellos.» [CC art. 999] «Tácita es la que se hace por actos que suponen necesariamente la voluntad de aceptar, o que no habría derecho a ejecutar sino con la cualidad de heredero.» «Los actos de mera conservación o administración provisional no implican la aceptación de la herencia, si con ellos no se ha tomado el título o la cualidad de heredero.» -/
def saleIsAcceptance (what : SoldThing) (merePreservation asHeir : Bool) : Bool :=
  match what with
  | .ownRight => true
  | .certainThing => !merePreservation || asHeir

/-- The flat is not sold without accepting; the fruit that would rot is, unless the seller calls himself heir. -/
theorem sale_of_what_would_spoil :
    saleIsAcceptance .certainThing false false = true ∧ saleIsAcceptance .certainThing true false = false ∧ saleIsAcceptance .certainThing true true = true := by decide

/-- How an heir with the benefit of inventory may sell before the debts and legacies are paid. -/
inductive SaleWay where
  /-- With leave of all who have an interest (creditors and legatees too), and the price used as the leave says. -/
  | leaveOfAll (priceUsedAsSet : Bool)
  /-- Listed securities, sold on their market. -/
  | listedOnMarket (useStated : Bool)
  /-- Public auction before a notary, announced to all who have an interest. -/
  | notarialAuction (announcedToAll useStated : Bool)
  | privateSale
  deriving DecidableEq, Repr

/-- Whether the heir keeps the benefit. [CC art. 1024] «Si antes de completar el pago de las deudas y legados enajenase bienes de la herencia sin autorización de todos los interesados, o no diese al precio de lo vendido la aplicación determinada al concederle la autorización.» «podrá disponer de valores negociables que coticen en un mercado secundario a través de la enajenación en dicho mercado, y de los demás bienes mediante su venta en subasta pública notarial previamente notificada a todos los interesados, especificando en ambos casos la aplicación que se dará al precio obtenido.» -/
def keepsInventoryBenefit (debtsPaid : Bool) : SaleWay → Bool
  | .leaveOfAll used => debtsPaid || used
  | .listedOnMarket stated => debtsPaid || stated
  | .notarialAuction told stated => debtsPaid || (told && stated)
  | .privateSale => debtsPaid

/-- What all heirs sell to a stranger opens no right to step in: the right of `ShareSale.redeemable` belongs to co-heirs of a seller of his hereditary right. The other right to step in, that of co-owners when one sells his share of a common thing to a stranger (article 1522), is not decided here. -/
def redemptionOpen : SoldThing → Bool
  | .ownRight => true
  | .certainThing => false

/-- One minor heir without the leave of the court stops the sale of the flat, though all others sign. -/
theorem one_minor_stops_the_sale (s : Seller) (others : List Seller) (m : Seller) (hm : m ∈ others) (h : m.capableOrAuthorised = false) :
    salePassesAll .certainThing s others = false := by
  have : others.all Seller.binds = false := by
    rw [List.all_eq_false]; exact ⟨m, hm, by simp [Seller.binds, h]⟩
  simp [salePassesAll, this]

/-- An heir with the benefit of inventory who sells the shares of the estate on the exchange and states what the price is for keeps it, and one who sells the flat privately loses it. -/
theorem shares_but_not_flat : keepsInventoryBenefit false (.listedOnMarket true) = true ∧ keepsInventoryBenefit false .privateSale = false := by decide

/-! ## Warranty -/

/-- What ends the warranty among co-heirs.
    [CC art. 1069] «Hecha la partición, los coherederos estarán recíprocamente obligados a la evicción y saneamiento de los bienes adjudicados.»
    [CC art. 1070] «1.º Cuando el mismo testador hubiese hecho la partición, a no ser que aparezca, o racionalmente se presuma, haber querido lo contrario, y salva
    siempre la legítima. 2.º Cuando se hubiese pactado expresamente al hacer la partición. 3.º Cuando la evicción proceda de causa posterior a la partición, o
    fuere ocasionada por culpa del adjudicatario.» -/
def warrantyOwed (byTestator testatorWantedWarranty harmsForcedPortion expresslyExcluded laterCause ownFault : Bool) : Bool :=
  !(byTestator && !testatorWantedWarranty && !harmsForcedPortion) && !expresslyExcluded && !laterCause && !ownFault

/-- The partition of the testator is without warranty, except where the loss reaches the forced portion. -/
theorem testators_partition_and_the_portion :
    warrantyOwed true false false false false false = false ∧ warrantyOwed true false true false false false = true := by decide

/-- What a solvent co-heir with the share `own` pays for the loss `loss`, if heirs with together `insolvent` of the estate cannot pay.
    [CC art. 1071] «La obligación recíproca de los coherederos a la evicción es proporcionada a su respectivo haber hereditario; pero si alguno de ellos resultare
    insolvente, responderán de su parte los demás coherederos en la misma proporción, deduciéndose la parte correspondiente al que deba ser indemnizado.» -/
def warrantyShare (loss own insolvent : Rat) : Rat := loss * own / (1 - insolvent)

/-- The payers and the part that the evicted heir bears make the whole loss, insolvent co-heirs or not. `payers` is the share of the solvent others. -/
theorem warranty_makes_the_loss (loss victim payers insolvent : Rat) (h : victim + payers + insolvent = 1) (hs : insolvent ≠ 1) :
    warrantyShare loss victim insolvent + warrantyShare loss payers insolvent = loss := by
  unfold warrantyShare
  have h1 : (1 : Rat) - insolvent ≠ 0 := by grind
  have h2 : victim + payers = 1 - insolvent := by grind
  have : loss * victim / (1 - insolvent) + loss * payers / (1 - insolvent) = loss * (victim + payers) / (1 - insolvent) := by grind
  rw [this, h2]; grind

/-- Whether the co-heirs answer if the debtor of a credit given to one of them cannot pay.
    [CC art. 1072] «Si se adjudicare como cobrable un crédito, los coherederos no responderán de la insolvencia posterior del deudor hereditario, y sólo serán
    responsables de su insolvencia al tiempo de hacerse la partición. Por los créditos calificados de incobrables no hay responsabilidad» -/
def answerForCredit (givenAsGood insolventAtPartition : Bool) : Bool := givenAsGood && insolventAtPartition

/-- What an heir with this share gets of a credit held for bad that is paid after all.
    [CC art. 1072] «pero, si se cobran en todo o en parte, se distribuirá lo percibido proporcionalmente entre los herederos» -/
def partOfBadCredit (collected share : Rat) : Rat := collected * share

/-- A credit taken as bad carries no warranty, but what it yields belongs to all, not to the one who holds it. -/
theorem bad_credit_is_shared (c s : Rat) (i : Bool) :
    answerForCredit false i = false ∧ partOfBadCredit c s + partOfBadCredit c (1 - s) = c := by
  refine ⟨rfl, ?_⟩; unfold partOfBadCredit; grind

/-! ## Rescission and other attacks -/

/-- Damage of more than a quarter of what the heir should have had, by the values at the adjudication.
    [CC art. 1074] «Podrán también ser rescindidas las particiones por causa de lesión en más de la cuarta parte, atendido el valor de las cosas cuando fueron
    adjudicadas.» -/
def lesion (due got : Nat) : Prop := 4 * got < 3 * due

instance (d g : Nat) : Decidable (lesion d g) := inferInstanceAs (Decidable (_ < _))

/-- Exactly a quarter is no lesion: of 100 000 due, 75 000 must be borne and one cent less need not. -/
theorem quarter_is_borne : ¬ lesion (100000 * 100) (75000 * 100) ∧ lesion (100000 * 100) (75000 * 100 - 1) := by decide

theorem lesion_mono (d g h : Nat) (hl : h ≤ g) (k : lesion d g) : lesion d h := by unfold lesion at *; omega

/-- A partition under attack. -/
structure Attack where
  due : Nat
  got : Nat
  partitionOn : Date
  /-- Made by the deceased. -/
  byDeceased : Bool
  harmsForcedPortion : Bool
  /-- It appears, or is reasonably presumed, that the testator wanted something else. -/
  otherWillPresumed : Bool
  /-- The applicant sold all or a considerable part of the immovables received. -/
  soldImmovables : Bool
  deriving DecidableEq, Repr

/-- Last day of the action. [CC art. 1076] «La acción rescisoria por causa de lesión durará cuatro años, contados desde que se hizo la partición.» -/
def rescissionUntil (partitionOn : Date) : Date := civilExpiry partitionOn (.years 4)

/-- [CC art. 1075] «La partición hecha por el difunto no puede ser impugnada por causa de lesión, sino en el caso de que perjudique la legítima de los herederos
    forzosos o de que aparezca, o racionalmente se presuma, que fue otra la voluntad del testador.»
    [CC art. 1078] «No podrá ejercitar la acción rescisoria por lesión el heredero que hubiese enajenado el todo o una parte considerable de los bienes inmuebles que le
    hubieren sido adjudicados.»
    Reading adopted: for harm to the forced portion a quarter is not needed; art. 1056 lets the partition of the testator stand only as far as it does not
    harm it. -/
def Attack.succeeds (a : Attack) (today : Date) : Bool :=
  !a.soldImmovables && decide (today ≤ rescissionUntil a.partitionOn) &&
    if a.byDeceased then a.harmsForcedPortion || (a.otherWillPresumed && decide (lesion a.due a.got)) else decide (lesion a.due a.got)

/-- An heir with no forced portion cannot attack an unequal partition of the testator, however unequal, unless the testator wanted something else. -/
theorem testator_may_be_unequal (due got : Nat) (p t : Date) (s : Bool) : (Attack.mk due got p true false false s).succeeds t = false := by
  simp [Attack.succeeds]

/-- What the defendant may choose.
    [CC art. 1077] «El heredero demandado podrá optar entre indemnizar el daño o consentir que se proceda a nueva partición. La indemnización puede hacerse en numerario o
    en la misma cosa en que resultó el perjuicio.» -/
inductive Remedy where
  | rescission
  /-- Indemnity or a new partition, at the choice of the defendant. -/
  | indemnityOrNewPartition
  | supplement
  | paymentOfShare
  | void
  | none
  deriving DecidableEq, Repr

/-- What went wrong in the partition. -/
inductive Defect where
  /-- A cause for which obligations are rescinded. -/
  | causeOfObligations
  | lesionOverAQuarter
  | goodsLeftOut
  | heirLeftOut (badFaithProved : Bool)
  | madeWithNonHeir
  deriving DecidableEq, Repr

/-- [CC art. 1073] «Las particiones pueden rescindirse por las mismas causas que las obligaciones.»
    [CC art. 1079] «La omisión de alguno o algunos objetos o valores de la herencia no da lugar a que se rescinda la partición por lesión, sino a que se complete o
    adicione con los objetos o valores omitidos.»
    [CC art. 1080] «La partición hecha con preterición de alguno de los herederos no se rescindirá, a no ser que se pruebe que hubo mala fe o dolo por parte de los
    otros interesados; pero éstos tendrán la obligación de pagar al preterido la parte que proporcionalmente le corresponda.»
    [CC art. 1081] «La partición hecha con uno a quien se creyó heredero sin serlo será nula.» -/
def Defect.remedy : Defect → Remedy
  | .causeOfObligations => .rescission
  | .lesionOverAQuarter => .indemnityOrNewPartition
  | .goodsLeftOut => .supplement
  | .heirLeftOut badFaith => if badFaith then .rescission else .paymentOfShare
  | .madeWithNonHeir => .void

/-- One person too many destroys the partition, one too few does not. If a stranger was taken for an heir the partition is void; if a true heir was
    forgotten in good faith it stands, and the heir is only paid. -/
theorem one_too_many_and_one_too_few :
    Defect.madeWithNonHeir.remedy = .void ∧ (Defect.heirLeftOut false).remedy = .paymentOfShare := ⟨rfl, rfl⟩

/-! ## Creditors -/

/-- Who may stop or watch the partition.
    [CC art. 1082] «Los acreedores reconocidos como tales podrán oponerse a que se lleve a efecto la partición de la herencia hasta que se les pague o afiance el
    importe de sus créditos.»
    [CC art. 1083] «Los acreedores de uno o más de los coherederos podrán intervenir a su costa en la partición para evitar que ésta se haga en fraude o perjuicio de
    sus derechos.»
    [L:2000:1 art. 782] «Los acreedores no podrán instar la división, sin perjuicio de las acciones que les correspondan contra la herencia, la comunidad hereditaria o
    los coherederos» «No obstante, los acreedores reconocidos como tales en el testamento o por los coherederos y los que tengan su derecho documentado en un título
    ejecutivo podrán oponerse a que se lleve a efecto la partición de la herencia hasta que se les pague o afiance el importe de sus créditos.» -/
inductive Creditor where
  | ofEstate (recognised enforceableTitle : Bool)
  | ofCoheir
  deriving DecidableEq, Repr

structure CreditorRights where
  askForDivision : Bool
  oppose : Bool
  intervene : Bool
  deriving DecidableEq, Repr

def Creditor.rights (c : Creditor) (paidOrSecured : Bool) : CreditorRights :=
  match c with
  | .ofEstate recognised title => ⟨false, (recognised || title) && !paidOrSecured, false⟩
  | .ofCoheir => ⟨false, false, true⟩

/-- No creditor can ask for the division itself. -/
theorem creditors_cannot_divide (c : Creditor) (p : Bool) : (c.rights p).askForDivision = false := by cases c <;> rfl

/-- What a creditor of the estate can ask of one heir after the partition. `portion`: value of what that heir got.
    [CC art. 1084] «Hecha la partición, los acreedores podrán exigir el pago de sus deudas por entero de cualquiera de los herederos que no hubiere aceptado la herencia a
    beneficio de inventario, o hasta donde alcance su porción hereditaria, en el caso de haberla admitido con dicho beneficio. En uno y otro caso el demandado
    tendrá derecho a hacer citar y emplazar a sus coherederos, a menos que por disposición del testador, o a consecuencia de la partición, hubiere quedado él solo
    obligado al pago de la deuda.» -/
def claimAgainst (k : Acceptance.Kind) (debt portion : Nat) : Nat :=
  match k with
  | .pure => debt
  | .withInventory => min debt portion

/-- An heir who accepted without inventory answers after the partition for the whole of every debt, however small the share: a tenth of an estate of
    100 000 can cost 80 000 to one heir, who then bears the risk that the others cannot pay back. -/
theorem small_heir_large_debt :
    claimAgainst .pure (euros 80000) (euros 10000) = euros 80000 ∧ claimAgainst .withInventory (euros 80000) (euros 10000) = euros 10000 := by decide

/-- What one who paid can ask back from the others together. `share` is the fraction of the payer.
    [CC art. 1085] «El coheredero que hubiese pagado más de lo que corresponda a su participación en la herencia podrá reclamar de los demás su parte proporcional.»
    «El adjudicatario, en este caso, podrá reclamar de sus coherederos sólo la parte proporcional, aunque el acreedor le haya cedido sus acciones y subrogándole en su
    lugar.»
    [CC art. 1087] «El coheredero acreedor del difunto puede reclamar de los otros el pago de su crédito, deducida su parte proporcional como tal heredero, y sin
    perjuicio de lo establecido en la sección 5.ª, capítulo VI, de este título.» That section is the benefit of inventory, under which the heir keeps the whole
    claim against the estate (art. 1023). -/
def recourse (paid share : Rat) : Rat := paid - paid * share

/-- The heir who paid and the heir who was the creditor end with the same burden, their own part. -/
theorem own_part_remains (d s : Rat) : d - recourse d s = d * s := by unfold recourse; grind

/-! ## Division in court -/

/-- [L:2000:1 art. 782] «Cualquier coheredero o legatario de parte alícuota podrá reclamar judicialmente la división de la herencia, siempre que esta no deba efectuarla un
    comisario o contador-partidor designado por el testador, por acuerdo entre los coherederos o por el Letrado de la Administración de Justicia o el Notario.» -/
def courtDivisionOpen (coheirOrShareLegatee dividerInCharge : Bool) : Bool := coheirOrShareLegatee && !dividerInCharge

/-- Last day for the divider appointed in court to present the work. Reading adopted: a time of the proceedings, counted as such.
    [L:2000:1 art. 786] «Las operaciones divisorias deberán presentarse en el plazo máximo de dos meses desde que fueron iniciadas» -/
def workUntil (p : Place) (begun : Date) : Date := courtExpiry p false begun (.months 2)

/-- Last day to oppose the division, in court days; silence approves it.
    [L:2000:1 art. 787] «emplazándolas por diez días para que formulen oposición» «Pasado dicho término sin hacerse oposición o luego que los interesados hayan
    manifestado su conformidad, el Letrado de la Administración de Justicia dictará decreto aprobando las operaciones divisorias, mandando
    protocolizarlas.» -/
def oppositionUntil (p : Place) (served : Date) : Date := courtDaysExpiry p false served 10

/-- The testator can set rules for the divider, not against the forced portion.
    [L:2000:1 art. 786] «si el testador hubiere establecido reglas distintas para el inventario, avalúo, liquidación y división de sus bienes, se atendrá a lo que resulte
    de ellas, siempre que no perjudiquen las legítimas de los herederos forzosos» -/
def testatorsRulesGovern (harmForcedPortion : Bool) : Bool := !harmForcedPortion

/-- [CC art. 1068] «La partición legalmente hecha confiere a cada heredero la propiedad exclusiva de los bienes que le hayan sido adjudicados.» -/
def exclusiveOwner (partitionLawful adjudicated : Bool) : Bool := partitionLawful && adjudicated

/-- Served on 24 July 2026: August does not count, the last day is 7 September. -/
theorem opposition_example : oppositionUntil .plain ⟨2026, 7, 24⟩ = ⟨2026, 9, 7⟩ := by decide

end SpanishLaw.Family.Partition
