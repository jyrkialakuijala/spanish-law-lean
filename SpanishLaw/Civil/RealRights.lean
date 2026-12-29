import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Sources

/-!
# Usufruct, use, habitation, right to build on the land of another (*usufructo, uso, habitación, superficie*)

How the rights arise, how long they last, who pays what, what the holder can do, what happens at the end; also the right to build further floors.

COVERS CC 467-529
COVERS RDLEG:2015:7 53-54
LEFT OUT CC 469, 473, 490, 496, 497, 498: conditions, last rent, usufruct of a share, start of the fruits, duty of care
LEFT OUT CC 475-479: rents, mines and accessions in usufruct
LEFT OUT CC 483, 484, 485, 486: trees, woods, claims in usufruct
LEFT OUT CC 487, 495: taking improvements away; furniture on oath without security
LEFT OUT CC 494: what the owner can ask while no security is given
LEFT OUT CC 499, 507: herds; collection of credits
LEFT OUT CC 505, 506, 508, 510: taxes on capital, debts of an estate, legacies of annuities
LEFT OUT CC 511, 512: notice of acts of third parties, costs of lawsuits
LEFT OUT CC 517, 518: interest when the owner builds again; insurance
LEFT OUT CC 526: use of a herd
LEFT OUT L:1994:29 13: its other cases, which are in `Civil/DwellingLeases.lean`
LEFT OUT CC 1604-1664: ground rents and emphyteusis (`Civil/GroundRents`)
-/

namespace SpanishLaw.Civil.RealRights

open SpanishLaw.Core

/-! ## The deed first -/

/-- Rules of the code are only for what the deed does not say; regional civil law may answer instead.
    [CC art. 470] «Los derechos y las obligaciones del usufructuario serán los que determine el título constitutivo del usufructo; en su defecto, o
    por insuficiencia de éste, se observarán las disposiciones contenidas en las dos secciones siguientes.»
    [CC art. 523] «Las facultades y obligaciones del usuario y del que tiene derecho de habitación se regularán por el título constitutivo de estos
    derechos; y, en su defecto, por las disposiciones siguientes.» -/
def answer {α : Type} (l : CivilLaw) (deed : Option α) (code : α) : Option α := if deed.isSome then deed else l.answer code

/-- How usufruct arises. [CC art. 468] «El usufructo se constituye por la ley, por la voluntad de los particulares manifestada en actos entre vivos o
    en última voluntad, y por prescripción.» -/
inductive Origin where
  | law
  | betweenLiving
  | will
  | prescription
  deriving DecidableEq, Repr

/-- The substance must be kept unless the deed or the law allows otherwise.
    [CC art. 467] «El usufructo da derecho a disfrutar los bienes ajenos con la obligación de conservar su forma y sustancia, a no ser que el título
    de su constitución o la ley autoricen otra cosa.» -/
def mayChangeSubstance (deedOrLawAllows : Bool) : Bool := deedOrLawAllows

/-! ## How long -/

/-- For whom the usufruct is. -/
inductive Holder where
  /-- One or more persons, all alive when it was constituted; days of death, `none` for the living. -/
  | persons (deaths : List (Option Date))
  /-- Town, corporation or company; day on which it was dissolved, if so. -/
  | entity (dissolved : Option Date)
  deriving DecidableEq, Repr

/-- The later of two ends, where `none` means that it still lasts. -/
def laterEnd : Option Date → Option Date → Option Date
  | some a, some b => some (Date.max a b)
  | _, _ => none

/-- The earlier of two ends. -/
def earlierEnd : Option Date → Option Date → Option Date
  | some a, some b => some (Date.min a b)
  | some a, none => some a
  | none, b => b

def lastDeath : List (Option Date) → Option Date
  | [] => none
  | [d] => d
  | d :: rest => laterEnd d (lastDeath rest)

/-- End by time or by the holder. `term`: end fixed in the deed.
    [CC art. 513] «Por muerte del usufructuario.» «Por expirar el plazo por el que se constituyó, o cumplirse la condición resolutoria consignada en
    el título constitutivo.»
    [CC art. 521] «El usufructo constituido en provecho de varias personas vivas al tiempo de su constitución, no se extinguirá hasta la muerte de la
    última que sobreviviere.»
    [CC art. 515] «No podrá constituirse el usufructo a favor de un pueblo o corporación o sociedad por más de treinta años. Si se hubiese
    constituido, y antes de este tiempo el pueblo quedara yermo, o la corporación o la sociedad se disolviera, se extinguirá por este hecho el
    usufructo.» Reading adopted: a longer usufruct of an entity ends after thirty years. -/
def usufructEnd (start : Date) (term : Option Date) : Holder → Option Date
  | .persons deaths => earlierEnd term (lastDeath deaths)
  | .entity dissolved => earlierEnd (some (start.addYears 30)) (earlierEnd term dissolved)

theorem earlier_le (a : Date) (b : Option Date) : ∃ e, earlierEnd (some a) b = some e ∧ e ≤ a := by
  cases b with
  | none => exact ⟨a, rfl, Date.le_refl a⟩
  | some b => exact ⟨Date.min a b, rfl, Date.min_le_left a b⟩

/-- No entity holds a usufruct longer than thirty years, whatever the deed says. -/
theorem entity_thirty_years (s : Date) (t d : Option Date) : ∃ e, usufructEnd s t (.entity d) = some e ∧ e ≤ s.addYears 30 := earlier_le _ _

/-- A term does not outlive the person: the usufruct for twenty years ends with the death in the third. Of a couple the survivor keeps it. -/
theorem end_examples :
    usufructEnd ⟨2020, 1, 1⟩ (some ⟨2040, 1, 1⟩) (.persons [some ⟨2023, 5, 6⟩]) = some ⟨2023, 5, 6⟩ ∧
    usufructEnd ⟨2020, 1, 1⟩ none (.persons [some ⟨2023, 5, 6⟩, none]) = none ∧
    usufructEnd ⟨2020, 1, 1⟩ (some ⟨2070, 1, 1⟩) (.entity none) = some ⟨2050, 1, 1⟩ := by decide

/-- Usufruct until a third person reaches an age: the death of that person does not shorten it.
    [CC art. 516] «El usufructo concedido por el tiempo que tarde un tercero en llegar a cierta edad, subsistirá el número de años prefijado, aunque
    el tercero muera antes, salvo si dicho usufructo hubiese sido expresamente concedido sólo en atención a la existencia de dicha persona.» -/
def untilAgeOf (birth : Date) (age : Nat) (died : Option Date) (onlyWhileAlive : Bool) : Date :=
  match died, onlyWhileAlive with
  | some d, true => Date.min d (birth.addYears age)
  | _, _ => birth.addYears age

/-- Other ends. [CC art. 513] «Por la reunión del usufructo y la propiedad en una misma persona.» «Por la renuncia del usufructuario.» «Por la pérdida
    total de la cosa objeto del usufructo.» «Por la resolución del derecho del constituyente.» «Por prescripción.» A partial loss leaves the rest:
    [CC art. 514] «Si la cosa dada en usufructo se perdiera sólo en parte, continuará este derecho en la parte restante.» A building that perishes is no
    total loss, not even when the usufruct was on the building alone: [CC art. 517] «el usufructuario tendrá derecho a disfrutar del suelo y de los
    materiales». Bad use is no end of
    usufruct, but it is of use and habitation.
    [CC art. 520] «El usufructo no se extingue por el mal uso de la cosa usufructuada; pero si el abuso infiriese considerable perjuicio al
    propietario, podrá éste pedir que se le entregue la cosa, obligándose a pagar anualmente al usufructuario el producto líquido de la misma, después
    de deducir los gastos y el premio que se le asignare por su administración.»
    [CC art. 529] «Los derechos de uso y habitación se extinguen por las mismas causas que el usufructo y además por abuso grave de la cosa y de la
    habitación.» -/
inductive RightKind where
  | usufruct
  | use
  | habitation
  deriving DecidableEq, Repr

inductive Event where
  | merger
  | waiver
  | totalLoss
  | partialLoss
  | buildingDestroyed
  | grantorsRightEnded
  | notUsedForThePrescriptionTime
  | graveAbuse
  deriving DecidableEq, Repr

def Event.ends (k : RightKind) : Event → Bool
  | .partialLoss | .buildingDestroyed => false
  | .graveAbuse => decide (k ≠ .usufruct)
  | _ => true

/-- The same abuse costs the holder of a habitation the right and the usufructuary only the possession. -/
theorem abuse_differs : Event.ends .habitation .graveAbuse = true ∧ Event.ends .usufruct .graveAbuse = false := by decide

/-! ## Fruits -/

/-- Share of the usufructuary in rents and interest, in cents, rounded down. [CC art. 474] «Los frutos civiles se entienden percibidos día por día, y
    pertenecen al usufructuario en proporción al tiempo que dure el usufructo.» -/
def civilFruits (amount : NatCents) (daysOfUsufruct daysOfPeriod : Nat) : NatCents := amount * daysOfUsufruct / daysOfPeriod

theorem civil_fruits_no_more_than_all (a u p : Nat) (h : u ≤ p) : civilFruits a u p ≤ a := by
  unfold civilFruits
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm p a]; exact Nat.mul_le_mul_left a h)

inductive Party where
  | usufructuary
  | owner
  deriving DecidableEq, Repr

/-- Crops still on the land go by the day, not by the time. [CC art. 472] «Los frutos naturales o industriales, pendientes al tiempo de comenzar el
    usufructo, pertenecen al usufructuario. Los pendientes al tiempo de extinguirse el usufructo pertenecen al propietario.» The owner then repays,
    «con el producto de los frutos pendientes, los gastos ordinarios de cultivo, simientes y otros semejantes, hechos por el usufructuario»; at the
    beginning nobody repays: «no tiene obligación de abonar al propietario ninguno de los gastos hechos». -/
def standingCrop (atTheEnd : Bool) : Party := if atTheEnd then .owner else .usufructuary

def owesForSeed (atTheEnd : Bool) (costs cropValue : NatCents) : NatCents := if atTheEnd then min costs cropValue else 0

/-- [CC art. 471] «El usufructuario tendrá derecho a percibir todos los frutos naturales, industriales y civiles de los bienes usufructuados. Respecto
    de los tesoros que se hallaren en la finca será considerado como extraño.» A found treasure is no fruit. -/
def isFruit (treasure : Bool) : Bool := !treasure

/-! ## What the holder can do -/

/-- Sale or letting of the right. [CC art. 480] «Podrá el usufructuario aprovechar por sí mismo la cosa usufructuada, arrendarla a otro y enajenar su
    derecho de usufructo, aunque sea a título gratuito»
    [CC art. 525] «Los derechos de uso y habitación no se pueden arrendar ni traspasar a otro por ninguna clase de título.» -/
def RightKind.transferable : RightKind → Bool
  | .usufruct => true
  | _ => false

/-- End of a lease granted by a usufructuary. [CC art. 480] «todos los contratos que celebre como tal usufructuario se resolverán al fin del
    usufructo, salvo el arrendamiento de las fincas rústicas, el cual se considerará subsistente durante el año agrícola» `farmYearEnd`: end of the
    running farm year, for farm land. -/
def leaseEnds (usufructEnd leaseEnd : Date) (farmYearEnd : Option Date) : Date :=
  Date.min leaseEnd (match farmYearEnd with | some f => Date.max usufructEnd f | none => usufructEnd)

/-- The tenant of a town dwelling loses the home with the usufruct, however long the contract was. -/
theorem dwelling_lease_falls (u l : Date) : leaseEnds u l none ≤ u := Date.min_le_right l u

/-- What each may take or occupy. [CC art. 524] «El uso da derecho a percibir de los frutos de la cosa ajena los que basten a las necesidades del
    usuario y de su familia, aunque ésta se aumente. La habitación da a quien tiene este derecho la facultad de ocupar en una casa ajena las piezas
    necesarias para sí y para las personas de su familia.» -/
def fruitsOfUser (all needs : Nat) : Nat := min all needs

/-- Improvements: no money, but they can be set off against damage. [CC art. 487] «podrá hacer en los bienes objeto del usufructo las mejoras útiles o
    de recreo que tuviere por conveniente, con tal que no altere su forma o su sustancia; pero no tendrá por ello derecho a indemnización»
    [CC art. 488] «El usufructuario podrá compensar los desperfectos de los bienes con las mejoras que en ellos hubiese hecho.» -/
def owedForDamage (damage improvements : NatCents) : NatCents := damage - improvements

theorem improvements_only_reduce (d m : Nat) : owedForDamage d m ≤ d := Nat.sub_le d m

/-- What is given back. [CC art. 481] «no estará obligado a restituirlas al concluir el usufructo sino en el estado en que se encuentren; pero con la
    obligación de indemnizar al propietario del deterioro que hubieran sufrido por su dolo o negligencia»
    [CC art. 482] «con la obligación de pagar el importe de su avalúo al terminar el usufructo si se hubiesen dado estimadas. Cuando no se hubiesen
    estimado, tendrá el derecho de restituirlas en igual cantidad y calidad, o pagar su precio corriente al tiempo de cesar el usufructo.» -/
inductive Restitution where
  | asItIs
  | valueAtTheStart
  | sameQuantityOrCurrentPrice
  deriving DecidableEq, Repr

def restitution (consumable valued : Bool) : Restitution := if !consumable then .asItIs else if valued then .valueAtTheStart else .sameQuantityOrCurrentPrice

/-- What the owner may do meanwhile. [CC art. 489] «El propietario de bienes en que otro tenga el usufructo podrá enajenarlos, pero no alterar su
    forma ni sustancia, ni hacer en ellos nada que perjudique al usufructuario.»
    [CC art. 503] «siempre que por tales actos no resulte disminuido el valor del usufructo, ni se perjudique el derecho del usufructuario» -/
def ownerMayBuild (lowersValueOfUsufruct harmsUsufructuary : Bool) : Bool := !lowersValueOfUsufruct && !harmsUsufructuary

/-! ## Inventory and security -/

/-- Whether the usufructuary must give security (*fianza*).
    [CC art. 491] «A formar, con citación del propietario o de su legítimo representante, inventario de todos ellos» «A prestar fianza,
    comprometiéndose a cumplir las obligaciones que le correspondan»
    [CC art. 492] «no es aplicable al vendedor o donante que se hubiere reservado el usufructo de los bienes vendidos o donados ni a los padres
    usufructuarios de los bienes de los hijos, ni al cónyuge sobreviviente respecto de la cuota legal usufructuaria, si no contrajeren los padres o el
    cónyuge ulterior matrimonio»
    [CC art. 493] «El usufructuario, cualquiera que sea el título del usufructo, podrá ser dispensado de la obligación de hacer inventario o de
    prestar fianza, cuando de ello no resultare perjuicio a nadie.» -/
inductive UsufructuaryRole where
  | sellerOrDonorWhoReserved
  | parentOfOwner (remarried : Bool)
  | survivingSpouse (remarried : Bool)
  | other
  deriving DecidableEq, Repr

def securityDue (r : UsufructuaryRole) (dispensedWithoutHarm : Bool) : Bool :=
  !dispensedWithoutHarm && match r with
  | .sellerOrDonorWhoReserved => false
  | .parentOfOwner m | .survivingSpouse m => m
  | .other => true

/-- FINDING: a new marriage brings back the duty to give security: the widow who marries again must give it for her share by law, a widow who lives
    with a partner need not. The exemption for the seller or giver has no such end. -/
theorem remarriage_costs_security :
    securityDue (.survivingSpouse false) false = false ∧ securityDue (.survivingSpouse true) false = true ∧
    securityDue .sellerOrDonorWhoReserved false = false := by decide

/-! ## Who pays -/

/-- [CC art. 500] «El usufructuario está obligado a hacer las reparaciones ordinarias que necesiten las cosas dadas en usufructo. Se considerarán
    ordinarias las que exijan los deterioros o desperfectos que procedan del uso natural de las cosas y sean indispensables para su conservación.»
    [CC art. 501] «Las reparaciones extraordinarias serán de cuenta del propietario.»
    [CC art. 504] «El pago de las cargas y contribuciones anuales y el de las que se consideran gravámenes de los frutos será de cuenta del
    usufructuario todo el tiempo que el usufructo dure.»
    [CC art. 505] «Las contribuciones que durante el usufructo se impongan directamente sobre el capital serán de cargo del propietario.»
    [CC art. 509] «El usufructuario de una finca hipotecada no estará obligado a pagar las deudas para cuya seguridad se estableció la hipoteca.» -/
inductive Cost where
  | ordinaryRepair
  | extraordinaryRepair
  | yearlyCharge
  | taxOnCapital
  | debtSecuredByMortgage
  deriving DecidableEq, Repr

def Cost.borneBy : Cost → Party
  | .ordinaryRepair | .yearlyCharge => .usufructuary
  | _ => .owner

/-- What the usufructuary owes yearly while the owner's money is in an extraordinary repair. `legalRate`: legal interest. [CC art. 502] «Si el
    propietario hiciere las reparaciones extraordinarias, tendrá derecho a exigir al usufructuario el interés legal de la cantidad invertida en ellas
    mientras dure el usufructo.» -/
def yearlyInterest (invested : NatCents) (legalRate : BasisPoints) : NatCents := applyBpsFloor invested legalRate

/-- What the usufructuary who did an extraordinary repair, because the owner did not, gets at the end: the increase of value, not the cost.
    [CC art. 502] «Si no las hiciere cuando fuesen indispensables para la subsistencia de la cosa, podrá hacerlas el usufructuario; pero tendrá
    derecho a exigir del propietario, al concluir el usufructo, el aumento de valor que tuviese la finca por efecto de las mismas obras. Si el
    propietario se negare a satisfacer dicho importe, tendrá el usufructuario derecho a retener la cosa hasta reintegrarse con sus productos.» -/
def repairClaimAtEnd (indispensable ownerDidNotDoIt : Bool) (valueIncrease : NatCents) : NatCents := if indispensable && ownerDidNotDoIt then valueIncrease else 0

/-- Whether the thing can be kept for that claim, until its products have paid it: only if the owner refuses to pay. -/
def mayKeepForRepair (claim : NatCents) (ownerRefusesToPay : Bool) : Bool := decide (0 < claim) && ownerRefusesToPay

/-- Costs of use and habitation. `usesAll`: all fruits taken or the whole house occupied; `restCovers`: the part left to the owner is enough for the
    costs.
    [CC art. 527] «estará obligado a los gastos de cultivo, a los reparos ordinarios de conservación y al pago de las contribuciones, del mismo modo
    que el usufructuario. Si sólo percibiera parte de los frutos o habitara parte de la casa, no deberá contribuir con nada, siempre que quede al
    propietario una parte de frutos o aprovechamientos bastantes para cubrir los gastos y las cargas. Si no fueren bastantes, suplirá aquél lo que
    falte.»
    [CC art. 528] «Las disposiciones establecidas para el usufructo son aplicables a los derechos de uso y habitación, en cuanto no se opongan a lo
    ordenado en el presente capítulo.» -/
def userPays (usesAll : Bool) (costs leftToOwner : NatCents) : NatCents := if usesAll then costs else costs - leftToOwner

/-- One room of a large house is free; the whole house is not. -/
theorem habitation_costs : userPays false (euros 1200) (euros 5000) = 0 ∧ userPays false (euros 1200) (euros 1000) = euros 200 ∧
    userPays true (euros 1200) 0 = euros 1200 := by decide

/-- After an expropriation the owner chooses. [CC art. 519] «o bien a subrogarla con otra de igual valor y análogas condiciones, o bien a abonar al
    usufructuario el interés legal del importe de la indemnización por todo el tiempo que deba durar el usufructo» -/
def expropriationInterest (compensation : NatCents) (legalRate : BasisPoints) : NatCents := applyBpsFloor compensation legalRate

/-- The thing can be kept until the usufructuary is repaid. [CC art. 522] «Terminado el usufructo, se entregará al propietario la cosa usufructuada,
    salvo el derecho de retención que compete al usufructuario o a sus herederos por los desembolsos de que deban ser reintegrados.» -/
def mustHandOver (repaid : Bool) : Bool := repaid

/-! ## Right to build on the land of another -/

/-- The right of superficies (*derecho de superficie*).
    [RDLEG:2015:7 art. 53] «Para que el derecho de superficie quede válidamente constituido se requiere su formalización en escritura pública y la
    inscripción de ésta en el Registro de la Propiedad. En la escritura deberá fijarse necesariamente el plazo de duración del derecho de superficie,
    que no podrá exceder de noventa y nueve años. El derecho de superficie sólo puede ser constituido por el propietario del suelo, sea público o
    privado.» «sin perjuicio de la propiedad separada del titular del suelo»
    It can be for a price, «sin perjuicio de la reversión total de lo edificado al finalizar el plazo pactado al constituir el derecho de superficie». -/
structure Superficies where
  publicDeed : Bool
  registered : Bool
  /-- Years fixed in the deed. -/
  years : Option Nat
  byOwnerOfLand : Bool
  deriving DecidableEq, Repr

def Superficies.valid (s : Superficies) : Bool :=
  s.publicDeed && s.registered && s.byOwnerOfLand && (match s.years with | some y => decide (0 < y ∧ y ≤ 99) | none => false)

/-- Without registration there is no such right. -/
theorem registration_makes_the_right (s : Superficies) (h : s.registered = false) : s.valid = false := by simp [Superficies.valid, h]

theorem superficies_examples :
    (⟨true, true, some 99, true⟩ : Superficies).valid = true ∧ (⟨true, true, some 100, true⟩ : Superficies).valid = false ∧
    (⟨true, true, none, true⟩ : Superficies).valid = false := by decide

/-- End of the right. `buildBy`: day by which the deed asks for the building. [RDLEG:2015:7 art. 54] «El derecho de superficie se extingue si no se
    edifica de conformidad con la ordenación territorial y urbanística en el plazo previsto en el título de constitución y, en todo caso, por el
    transcurso del plazo de duración del derecho.» -/
def Superficies.endsOn (constituted : Date) (years : Nat) (buildBy : Option Date) (built : Bool) : Date :=
  match buildBy, built with
  | some b, false => Date.min b (constituted.addYears years)
  | _, _ => constituted.addYears years

/-- What the owner of the land pays for the building at the end of the time. [RDLEG:2015:7 art. 54] «el propietario del suelo hace suya la propiedad
    de lo edificado, sin que deba satisfacer indemnización alguna cualquiera que sea el título en virtud del cual se hubiera constituido el derecho.
    No obstante, podrán pactarse normas sobre la liquidación del régimen del derecho de superficie.» -/
def compensationForBuilding (agreed : Option NatCents) : NatCents := agreed.getD 0

/-- Day until which leases and mortgages granted by the superficiary last. They fall with the time; if both properties meet in one hand before, they last on,
    but not longer than the right was to last. `endedOn`: day on which the right really ended.
    [RDLEG:2015:7 art. 54] «La extinción del derecho de superficie por el transcurso de su plazo de duración determina la de toda clase de derechos
    reales o personales impuestos por el superficiario. Si por cualquier otra causa se reunieran los derechos de propiedad del suelo y los del
    superficiario, las cargas que recayeren sobre uno y otro derecho continuarán gravándolos separadamente hasta el transcurso del plazo del derecho
    de superficie.» -/
def burdensLastUntil (term endedOn : Date) (metInOneHand : Bool) : Date := if metInOneHand then term else Date.min endedOn term

/-- A tenant of the superficiary is not protected at the end: the lease of a dwelling falls with the right, as with a usufructuary.
    [L:1994:29 art. 13] «Los arrendamientos otorgados por usufructuario, superficiario y cuantos tengan un análogo derecho de goce sobre el inmueble, se
    extinguirán al término del derecho del arrendador» Reading adopted: when both rights meet in one hand, the rule of the land act keeps the lease up too. -/
def tenantKeepsUntil (leaseEnd term endedOn : Date) (metInOneHand : Bool) : Date := Date.min leaseEnd (burdensLastUntil term endedOn metInOneHand)

/-- The lease falls with the right on 1 January 2027. If the superficiary buys the land in 2025 it lasts on, but to that same day and not to 2031. -/
theorem lease_falls_with_the_right :
    tenantKeepsUntil ⟨2031, 3, 1⟩ ⟨2027, 1, 1⟩ ⟨2027, 1, 1⟩ false = ⟨2027, 1, 1⟩ ∧
    tenantKeepsUntil ⟨2031, 3, 1⟩ ⟨2027, 1, 1⟩ ⟨2025, 6, 1⟩ true = ⟨2027, 1, 1⟩ := by decide

/-- No burden outlives the term of the right. -/
theorem no_burden_after_the_term (l t e : Date) (m : Bool) : tenantKeepsUntil l t e m ≤ t := by
  unfold tenantKeepsUntil burdensLastUntil
  cases m
  · exact Date.le_trans (Date.min_le_right _ _) (Date.min_le_right _ _)
  · exact Date.min_le_right _ _

/-- Sale of the right and pre-emption of the owner of the land only by agreement. [RDLEG:2015:7 art. 54] «El derecho de superficie es susceptible de
    transmisión y gravamen con las limitaciones fijadas al constituirlo.» «se podrán incluir cláusulas y pactos relativos a derechos de tanteo,
    retracto y retroventa a favor del propietario del suelo» The subsoil stays with the owner, «salvo que haya sido incluido en el derecho de
    superficie». -/
def landownerMayBuyFirst (agreed : Bool) : Bool := agreed

/-- What governs the right, in order. [RDLEG:2015:7 art. 53] «El derecho de superficie se rige por las disposiciones de este capítulo, por la
    legislación civil en lo no previsto por él y por el título constitutivo del derecho.» -/
inductive SuperficiesRule where
  | landAct
  | civilLaw
  | deed
  deriving DecidableEq, Repr

/-! ## Right to add floors -/

/-- The right to add floors to a building or to build below it (*vuelo y subsuelo*), which is no superficies: what is built belongs to the builder.
    [BOE-A-1947-3843 art. 16] «El derecho de elevar una o más plantas sobre un edificio o el de realizar construcciones bajo su suelo, haciendo suyas
    las edificaciones resultantes, que, sin constituir derecho de superficie, se reserve el propietario en caso de enajenación de todo o parte de la
    finca o transmita a un tercero, será inscribible» «Las cuotas que hayan de corresponder a las nuevas plantas en los elementos y gastos comunes o
    las normas para su establecimiento.» -/
structure RightToAddFloors where
  /-- Quotas of the new floors, or rules to fix them, are stated. -/
  quotasStated : Bool
  maximumYears : Option Nat
  deriving DecidableEq, Repr

def RightToAddFloors.registrable (r : RightToAddFloors) : Bool := r.quotasStated

/-- FINDING: letters b) and c) of the article were annulled by the Supreme Court and are empty; what is left asks for no time and no number of floors.
    A right to add floors for ever can be registered, while the superficies is void without a time and cannot pass 99 years. -/
theorem no_time_limit_for_added_floors :
    (⟨true, none⟩ : RightToAddFloors).registrable = true ∧ (⟨true, true, none, true⟩ : Superficies).valid = false := by decide

end SpanishLaw.Civil.RealRights
