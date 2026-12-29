import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Pre-emption by law on land and heritage, outside leases

Rights of the neighbouring farmer, of the State on protected heritage and of the public owner of forests to buy before others (*tanteo*) or to step into
a sale already made (*retracto*); smallest plot of farm land. Pre-emption of co-owners, co-heirs and neighbours of the Civil Code is in `Repurchase.lean`,
that of tenants in the modules on leases.

COVERS L:1995:19 24, 25, 27
COVERS L:1985:16 38
COVERS L:2003:43 25
LEFT OUT L:1995:19 25: access to ownership of old tenants and compulsory purchase, only named
LEFT OUT L:1985:16 38: rights of other public bodies and their order
-/

namespace SpanishLaw.Civil.Preemption

open SpanishLaw.Core

/-! ## Farm land -/

/-- Why a plot under the smallest size may still be split off. [L:1995:19 art. 25] «No obstante lo dispuesto en el artículo anterior, se permite la división o segregación en los
    siguientes supuestos: a) Si se trata de cualquier clase de disposición en favor de propietarios de fincas colindantes, siempre que como consecuencia de la división o
    segregación, tanto la finca que se divide o segrega como la colindante, no resulte de extensión inferior a la unidad mínima de cultivo. b) Si la porción segregada se
    destina de modo efectivo, dentro del año siguiente a cualquier tipo de edificación o construcción permanente, a fines industriales o a otros de carácter no agrario,
    siempre que se haya obtenido la licencia prevista en la legislación urbanística y posteriormente se acredite la finalización de la edificación o construcción, en el plazo que se
    establezca en la correspondiente licencia, de conformidad con dicha legislación.» -/
inductive SplitReason where
  | none
  /-- To a neighbour: size of his plot after joining the piece. -/
  | toNeighbour (neighbourAfter : Nat)
  | building (usedWithinOneYear licence completionShown : Bool)
  /-- Access of a tenant to ownership under the special law, or compulsory purchase. -/
  | accessOrExpropriation
  deriving DecidableEq, Repr

/-- Whether a division of a farm plot is valid. Areas in square metres; `minimum` is the smallest unit of cultivation that the region has fixed for the place.
    [L:1995:19 art. 24] «La división o segregación de una finca rústica sólo será válida cuando no dé lugar a parcelas de extensión inferior a la unidad mínima de cultivo. 2. Serán
    nulos y no producirán efecto entre las partes ni con relación a tercero, los actos o negocios jurídicos, sean o no de origen voluntario, por cuya virtud se produzca la
    división de dichas fincas, contraviniendo lo dispuesto en el apartado anterior.» -/
def divisionValid (minimum rest piece : Nat) (r : SplitReason) : Bool :=
  (decide (minimum ≤ rest) && decide (minimum ≤ piece)) ||
    match r with
    | .none => false
    | .toNeighbour after => decide (minimum ≤ rest) && decide (minimum ≤ after)
    | .building u l c => u && l && c
    | .accessOrExpropriation => true

/-- A plot smaller than twice the unit can never be cut in two without a special reason. -/
theorem small_plot_is_indivisible (m rest piece : Nat) (h : rest + piece < 2 * m) : divisionValid m rest piece .none = false := by
  simp [divisionValid]; omega

/-- A neighbouring owner who holds a priority farm (*explotación prioritaria*). -/
structure Neighbour where
  priorityFarm : Bool
  area : Nat
  deriving DecidableEq, Repr

/-- [L:1995:19 art. 27] «Tendrán el derecho de retracto los propietarios de fincas colindantes que sean titulares de explotaciones prioritarias, cuando se trate de la venta de una
    finca rústica de superficie inferior al doble de la unidad mínima de cultivo.» -/
def Neighbour.mayStepIn (n : Neighbour) (minimum sold : Nat) : Bool := n.priorityFarm && decide (sold < 2 * minimum)

/-- Whether of two neighbours with the right the first is preferred; `none` where the text gives no order.
    [L:1995:19 art. 27] «Si fueren varios colindantes, será preferido el dueño de la finca que con la adquisición iguale o supere la extensión de la unidad mínima de cultivo. Si más de un
    colindante cumple esta condición tendrá preferencia el dueño de la finca de menor extensión. 3. Cuando ninguna de las fincas colindantes iguale o supere, como consecuencia
    de la adquisición, la unidad mínima de cultivo, será preferido el dueño de la finca de mayor extensión.» -/
def firstPreferred (minimum sold : Nat) (a b : Neighbour) : Option Bool :=
  let ra := decide (minimum ≤ a.area + sold)
  let rb := decide (minimum ≤ b.area + sold)
  if ra != rb then some ra
  else if a.area = b.area then none
  else if ra then some (decide (a.area < b.area)) else some (decide (b.area < a.area))

/-- The order turns over at the threshold: among neighbours who reach the unit with the purchase the smallest wins, among those who do not the largest does. -/
theorem order_turns_over (m sold : Nat) (a b : Neighbour) (h : a.area < b.area) :
    (m ≤ a.area + sold → firstPreferred m sold a b = some true) ∧ (b.area + sold < m → firstPreferred m sold a b = some false) := by
  constructor <;> intro k
  · have k2 : m ≤ b.area + sold := by omega
    have : a.area ≠ b.area := by omega
    simp [firstPreferred, k, k2, this, h]
  · have k1 : ¬ m ≤ b.area + sold := by omega
    have k2 : ¬ m ≤ a.area + sold := by omega
    have : a.area ≠ b.area := by omega
    have k3 : ¬ b.area < a.area := by omega
    simp [firstPreferred, k1, k2, this, k3]

/-- Last day to step into the sale; `none` while the sale is neither registered nor notified.
    [L:1995:19 art. 27] «El plazo para ejercitar este derecho de retracto será el de un año contado desde la inscripción en el Registro de la Propiedad, salvo que antes se notifique
    fehacientemente a los propietarios de las fincas colindantes la venta de la finca, en cuyo caso el plazo será de sesenta días contados desde la notificación.»
    Reading adopted: "before" is before the registration. The words can also mean before the year has run out; a notice after the registration would then
    shorten the time to sixty days from it. -/
def farmDeadline (registered notified : Option Date) : Option Date :=
  match registered, notified with
  | none, none => none
  | some r, none => some (civilExpiry r (.years 1))
  | none, some n => some (civilExpiry n (.days 60))
  | some r, some n => if n < r then some (civilExpiry n (.days 60)) else some (civilExpiry r (.years 1))

/-- On this reading a notice sent after the registration shortens nothing. -/
theorem late_notice_is_useless (r n : Date) (h : ¬ n < r) : farmDeadline (some r) (some n) = farmDeadline (some r) none := by
  simp [farmDeadline, h]

/-- First day on which the neighbour may sell the plot he took. [L:1995:19 art. 27] «El propietario colindante que ejercite el derecho de retracto no podrá enajenar la finca retraída durante
    el plazo de seis años, a contar desde su adquisición.» -/
def mayResellFrom (acquired : Date) : Date := (civilExpiry acquired (.years 6)).addDays 1

/-! ## Heritage -/

/-- What the seller of a protected thing told the administration: the thing is of cultural interest or in the general inventory. -/
structure HeritageSale where
  /-- *Bien de interés cultural*, or in the *Inventario General*. -/
  listed : Bool
  /-- Day of a correct notice of the intention, with price and terms. -/
  notified : Option Date
  /-- Day on which the State knew for certain of a sale that was not notified correctly. -/
  known : Option Date
  deriving DecidableEq, Repr

/-- Last day on which the State can take the thing at the price; `none` if it has no right or its time has not begun.
    [L:1985:16 art. 38] «Quien tratare de enajenar un bien declarado de interés cultural o incluido en el Inventario General al que se refiere el artículo 26 deberá notificarlo a los Organismos
    mencionados en el artículo 6.º y declarar el precio y condiciones en que se proponga realizar la enajenación.» «Dentro de los dos meses siguientes a la notificación referida en el
    apartado anterior, la Administración del Estado podrá hacer uso del derecho de tanteo» «Cuando el propósito de enajenación no se hubiera notificado correctamente la
    Administración del Estado podrá ejercer, en los mismos términos previstos para el derecho de tanteo, el de retracto en el plazo de seis meses a partir de la fecha en que tenga
    conocimiento fehaciente de la enajenación.»
    Reading adopted: the terms are those of an administration that acts as such, so a last day that is a holiday is moved. -/
def HeritageSale.stateDeadline (p : Place) (s : HeritageSale) : Option Date :=
  if !s.listed then none
  else match s.notified with
    | some d => some (adminExpiry p d (.months 2))
    | none => s.known.map fun k => adminExpiry p k (.months 6)

/-- Silence towards the administration does not make the sale safe: while it does not know, no term runs. -/
theorem hidden_sale_never_settles (p : Place) : (⟨true, none, none⟩ : HeritageSale).stateDeadline p = none := rfl

/-- The register is closed to the deed. [L:1985:16 art. 38] «Los Registradores de la Propiedad y Mercantiles no inscribirán documento alguno por el que se transmita la propiedad o cualquier otro
    derecho real sobre los bienes a que hace referencia este artículo sin que se acredite haber cumplido cuantos requisitos en él se recogen.»
    For how long the State may take to pay: [L:1985:16 art. 38] «en un período no superior a dos ejercicios económicos, salvo acuerdo con el interesado en otra forma de pago» -/
def heritageRegistrable (s : HeritageSale) : Bool := !s.listed || s.notified.isSome

/-! ## Forests -/

structure ForestTransfer where
  forValue : Bool
  /-- Larger than the limit that the region has fixed. -/
  overRegionalLimit : Bool
  /-- Declared protective (*monte protector*). -/
  protective : Bool
  /-- Inside a public forest or next to one. -/
  nextToPublicForest : Bool
  /-- Contribution in kind to a company in which the transferor must keep the majority for at least five years. -/
  contributionKeepingMajority : Bool
  deriving DecidableEq, Repr

/-- Whether an administration has the first call. [L:2003:43 art. 25] «Las comunidades autónomas tendrán derecho de adquisición preferente, a reserva de lo dispuesto en el apartado 2, en los
    siguientes casos de transmisiones onerosas: a) De montes de superficie superior a un límite a fijar por la comunidad autónoma correspondiente. b) De montes declarados
    protectores conforme al artículo 24. 2. En el caso de fincas o montes enclavados en un monte público o colindantes con él, el derecho de adquisición preferente corresponderá a la
    Administración titular del monte colindante o que contiene al enclavado.» «No habrá derecho de adquisición preferente cuando se trate de aportación de capital en especie a una
    sociedad en la que los titulares transmitentes deberán ostentar una participación mayoritaria durante cinco años como mínimo.»
    Paragraph 2 does not repeat that the transfer is for value; the right to buy at the price of the transfer supposes one, and so it is read here. -/
def ForestTransfer.preempted (t : ForestTransfer) : Bool :=
  t.forValue && !t.contributionKeepingMajority && (t.overRegionalLimit || t.protective || t.nextToPublicForest)

/-- A small plot beside a public forest is caught although neither its size nor its class would do it. -/
theorem small_plot_beside_forest : (⟨true, false, false, true, false⟩ : ForestTransfer).preempted = true := by decide

/-- Whether the notary may authorize the deed and the registrar enter it when the administration has the first call.
    [L:2003:43 art. 25] «Los notarios y registradores no autorizarán ni inscribirán, respectivamente, las correspondientes escrituras sin que se les acredite previamente la
    práctica de dicha notificación de forma fehaciente.» -/
def ForestTransfer.deedAllowed (t : ForestTransfer) (noticeProved : Bool) : Bool := !t.preempted || noticeProved

/-- Last day for the administration: three months from the notice, or a year from the registration if there was no notice or its terms were not kept.
    [L:2003:43 art. 25] «dispondrá de un plazo de tres meses, a partir de dicha notificación, para ejercitar dicho derecho, mediante el abono o consignación de su importe en las referidas
    condiciones» «Si se llevara a efecto la transmisión sin la indicada notificación previa, o sin seguir las condiciones reflejadas en ella, la Administración titular del derecho de
    adquisición preferente podrá ejercer acción de retracto en el plazo de un año contado desde la inscripción de la transmisión en el Registro de la Propiedad o, en su defecto, desde
    que la Administración hubiera tenido conocimiento oficial de las condiciones reales de dicha transmisión.» It goes before the rights of co-owners and
    neighbours: [L:2003:43 art. 25] «El derecho de retracto al que se refiere este artículo es preferente a cualquier otro.»
    Reading adopted: a last day that is a holiday is moved, as in administrative procedure. -/
def forestDeadline (p : Place) (notified : Option Date) (termsKept : Bool) (registered officiallyKnown : Option Date) : Option Date :=
  match notified, termsKept with
  | some n, true => some (adminExpiry p n (.months 3))
  | _, _ => match registered with
    | some r => some (adminExpiry p r (.years 1))
    | none => officiallyKnown.map fun k => adminExpiry p k (.years 1)

/-- A notice whose terms were then changed is worth no notice. -/
theorem changed_terms_undo_the_notice (p : Place) (n : Date) (r k : Option Date) : forestDeadline p (some n) false r k = forestDeadline p none true r k := rfl

end SpanishLaw.Civil.Preemption
