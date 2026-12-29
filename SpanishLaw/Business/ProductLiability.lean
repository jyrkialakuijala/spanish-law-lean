import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Damage by defective products and services

The liability of producers (*productores*) for damage by defective products, that of those who provide services, and of builders and sellers of dwellings, under Book III of the consumer code.

COVERS RDLEG:2007:1 5
COVERS RDLEG:2007:1 128-130, 132-133, 135-149
LEFT OUT RDLEG:2007:1 5: who is an importer into the European Union is an input
LEFT OUT RDLEG:2007:1 128: other claims in contract and tort remain
LEFT OUT RDLEG:2007:1 129: damage by nuclear accidents that international conventions cover is outside the book
LEFT OUT RDLEG:2007:1 134: interest after the judgment, by reference to the act on civil procedure
LEFT OUT RDLEG:2007:1 dt-3: products put on the market before 8 July 1994
-/

namespace SpanishLaw.Business.ProductLiability

open SpanishLaw.Core

/-! ## Products and defects -/

/-- [RDLEG:2007:1 art. 136] «se considera producto cualquier bien mueble, aún cuando esté unido o incorporado a otro bien mueble o inmueble, así como el gas y la electricidad» -/
def isProduct (movable gasOrElectricity : Bool) : Bool := movable || gasOrElectricity

/-- Whether the product is defective. [RDLEG:2007:1 art. 137] «aquél que no ofrezca la seguridad que cabría legítimamente esperar, teniendo en cuenta todas las circunstancias» «En todo caso, un producto es defectuoso si no ofrece la seguridad normalmente ofrecida por los demás ejemplares de la misma serie.»
    `lacksExpectedSafety` is assessed at the time when it was put on the market; that a better version came later is not enough: «por el solo hecho de que tal producto se ponga posteriormente en circulación de forma más perfeccionada» -/
def defective (lessSafeThanItsSeries : Bool) (lacksExpectedSafety : Finding) : Option Bool :=
  if lessSafeThanItsSeries then some true else lacksExpectedSafety.decide true false

/-! ## Who answers -/

inductive Role where
  /-- Maker of a finished product, a part or a raw material. -/
  | maker
  | importerIntoUnion
  /-- Puts his name or mark on the product. -/
  | presentsAsProducer
  | supplier
  deriving DecidableEq, Repr

/-- Whether this person answers as a producer. `identified`: the producer (for an imported product the importer) can be identified. `namedAfter`: day on which the supplier named the producer or his own supplier, with the day of the request.
    [RDLEG:2007:1 art. 135] «Los productores serán responsables de los daños causados por los defectos de los productos que, respectivamente, fabriquen o importen.» [RDLEG:2007:1 art. 138] «el fabricante o importador en la Unión Europea de» «Si el productor no puede ser identificado, será considerado como tal el proveedor del producto, a menos que, dentro del plazo de tres meses, indique al dañado o perjudicado la identidad del productor o de quien le hubiera suministrado o
    facilitado a él dicho producto.» [RDLEG:2007:1 art. 146] «responderá, como si fuera el productor, cuando haya suministrado el producto a sabiendas de la existencia del defecto» [RDLEG:2007:1 art. 5] «Sin perjuicio de lo dispuesto en el artículo 138» «cualquier persona que se presente como tal al indicar en el bien»
    The same holds for an imported product that does not name the importer, even if it names the maker. Reading adopted: the text does not say from when the three months run; here from the request of the injured person. -/
def answersAsProducer (r : Role) (identified knewOfDefect : Bool) (asked : Date) (named : Option Date) : Bool :=
  match r with
  | .supplier => knewOfDefect || (!identified && (match named with
      | some d => !decide (d ≤ civilExpiry asked (.months 3))
      | none => true))
  | _ => true

/-- The shop that sold the thing without knowing of the defect does not answer when the producer is known. -/
theorem innocent_shop (asked : Date) (n : Option Date) : answersAsProducer .supplier true false asked n = false := by simp [answersAsProducer]

/-! ## Conditions and defences -/

/-- [RDLEG:2007:1 art. 139] «El perjudicado que pretenda obtener la reparación de los daños causados tendrá que probar el defecto, el daño y la relación de causalidad entre ambos.» Fault of the producer is not among them. -/
def proved (defect damage causation : Bool) : Bool := defect && damage && causation

inductive Defence where
  | notPutOnMarket
  /-- From the circumstances it can be presumed that the defect was not there when the product was put on the market. -/
  | defectCameLater | notForEconomicPurpose | mandatoryRules
  /-- The state of science and technology did not allow the defect to be found. -/
  | developmentRisk
  /-- Maker of a part: the defect is due to the design of the whole or to the instructions of its maker. -/
  | faultOfWhole
  deriving DecidableEq, Repr

/-- Whether a proved defence frees him. [RDLEG:2007:1 art. 140] «El productor no será responsable si prueba» «Que no había puesto en circulación el producto.» «Que el defecto se debió a que el producto fue elaborado conforme a normas imperativas existentes.» «En el caso de medicamentos, alimentos o productos alimentarios destinados al consumo humano,
    los sujetos responsables, de acuerdo con este capítulo, no podrán invocar la causa de exoneración del apartado 1, letra e).» -/
def Defence.frees (d : Defence) (medicineOrFood makerOfPart : Bool) : Bool :=
  match d with
  | .developmentRisk => !medicineOrFood
  | .faultOfWhole => makerOfPart
  | _ => true

/-- The maker of a medicine answers even for a risk that nobody could know. -/
theorem no_development_risk_for_medicine (part : Bool) : Defence.developmentRisk.frees true part = false := rfl

/-- Clauses that limit the liability are without effect. [RDLEG:2007:1 art. 130] «Son ineficaces frente al perjudicado las cláusulas de exoneración o de limitación de la responsabilidad civil prevista en este libro.» -/
def exemptionClauseEffective : Bool := false

/-! ## What is paid -/

/-- Damage of one person. -/
structure Damage where
  /-- Death and personal injury. -/
  personal : NatCents
  /-- Damage to other things. -/
  things : NatCents
  /-- These things are objectively meant for private use and were mainly so used. -/
  privateUse : Bool
  /-- Damage to the defective product itself. -/
  productItself : NatCents
  deriving DecidableEq, Repr

/-- The deductible: 500 euros. -/
def deductible : NatCents := euros 500

/-- What the producer pays under this chapter.
    [RDLEG:2007:1 art. 141] «De la cuantía de la indemnización de los daños materiales se deducirá una franquicia de 500,00 euros.» [RDLEG:2007:1 art. 129] «los daños materiales, siempre que éstos afecten a bienes o servicios objetivamente destinados al uso o consumo privados y en tal concepto hayan sido utilizados principalmente por el perjudicado»
    [RDLEG:2007:1 art. 142] «Los daños materiales en el propio producto no serán indemnizables conforme a lo dispuesto en este capítulo, tales daños darán derecho al perjudicado a ser indemnizado conforme a la legislación civil y mercantil.» -/
def Damage.payable (d : Damage) : NatCents := d.personal + if d.privateUse then d.things - deductible else 0

/-- A battery burns: hospital 3,000 euros, furniture 1,200, the battery 80. The producer pays 3,700; small damage to things is not paid at all. -/
theorem payable_examples : Damage.payable ⟨euros 3000, euros 1200, true, euros 80⟩ = euros 3700 ∧ Damage.payable ⟨0, euros 500, true, euros 80⟩ = 0 := by decide

/-- The global ceiling for death and injury by identical products with the same defect: 63,106,270.96 euros.
    [RDLEG:2007:1 art. 141] «La responsabilidad civil global del productor por muerte y lesiones personales causadas por productos idénticos que presenten el mismo defecto tendrá como límite la cuantía de 63.106.270,96 euros.» -/
def globalCeiling : NatCents := 6310627096

def personalLeft (claimed alreadyPaid : NatCents) : NatCents := min claimed (globalCeiling - alreadyPaid)

theorem ceiling_holds (claimed paid : NatCents) (h : paid ≤ globalCeiling) : paid + personalLeft claimed paid ≤ globalCeiling := by
  unfold personalLeft; exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) (by rw [Nat.add_sub_cancel' h]; exact Nat.le_refl _)

/-- Several liable persons and shared causes. [RDLEG:2007:1 art. 132] «lo serán solidariamente ante los perjudicados» [RDLEG:2007:1 art. 133] «no se reducirá cuando el daño sea causado conjuntamente por un defecto del bien o servicio y por la intervención de un tercero. No obstante, el sujeto responsable que hubiera satisfecho la indemnización podrá reclamar
    al tercero la parte que corresponda a su intervención en la producción del daño» [RDLEG:2007:1 art. 145] «podrá reducirse o suprimirse en función de las circunstancias del caso, si el daño causado fuera debido conjuntamente a un defecto del producto y a culpa del perjudicado o de una persona de la que éste deba responder civilmente»
    `victimShare` is the reduction that the court sets, in basis points; the part of a third person never counts against the victim. -/
def dueToVictim (payable : NatCents) (_thirdPersonShare victimShare : BasisPoints) : NatCents := payable - applyBpsFloor payable victimShare

theorem third_person_does_not_reduce (p : NatCents) (t : BasisPoints) : dueToVictim p t 0 = p := by simp [dueToVictim, applyBpsFloor]

/-! ## Time limits -/

/-- Whether the claim can still be brought.
    [RDLEG:2007:1 art. 143] «prescribirá a los tres años, a contar desde la fecha en que el perjudicado sufrió el perjuicio, ya sea por defecto del producto o por el daño que dicho defecto le ocasionó, siempre que se conozca al responsable de dicho perjuicio» [RDLEG:2007:1 art. 144] «se extinguirán transcurridos 10 años, a contar desde la fecha en que se hubiera
    puesto en circulación el producto concreto causante del daño, a menos que, durante ese período, se hubiese iniciado la correspondiente reclamación judicial»
    Reading adopted: as long as the liable person is not known the three years do not run. `sued` is the day of the claim in court; interruption of the three years is not modelled. -/
def inTime (harmed : Date) (liableKnown : Option Date) (onMarket sued : Date) : Bool :=
  decide (sued ≤ civilExpiry onMarket (.years 10)) &&
    match liableKnown with
    | none => true
    | some k => decide (sued ≤ civilExpiry (if harmed ≤ k then k else harmed) (.years 3))

/-- After ten years the claim is lost even when the damage has only just happened. -/
theorem ten_years_cut_off : inTime ⟨2026, 11, 1⟩ (some ⟨2026, 11, 1⟩) ⟨2016, 10, 1⟩ ⟨2026, 12, 1⟩ = false ∧ inTime ⟨2026, 11, 1⟩ (some ⟨2026, 11, 1⟩) ⟨2017, 10, 1⟩ ⟨2026, 12, 1⟩ = true := by decide

/-- Recourse against the others liable. [RDLEG:2007:1 art. 143] «prescribirá al año, a contar desde el día del pago de la indemnización» -/
def recourseUntil (paid : Date) : Date := civilExpiry paid (.years 1)

/-! ## Services and dwellings -/

/-- Services whose nature or rules guarantee a certain level of safety or effect. -/
inductive Service where
  | health | repairOfAppliancesLiftsOrVehicles | repairOfDwelling | gasOrElectricityInstallation | transport
  | other (guaranteesLevelWithControls : Bool)
  deriving DecidableEq, Repr

/-- [RDLEG:2007:1 art. 148] «En todo caso, se consideran sometidos a este régimen de responsabilidad los servicios sanitarios, los de reparación y mantenimiento de electrodomésticos, ascensores y vehículos de motor, servicios de rehabilitación y reparación de viviendas, servicios de revisión, instalación o similares de gas y electricidad y los relativos a medios de transporte.» -/
def Service.strict : Service → Bool
  | .other g => g
  | _ => true

/-- The ceiling of the strict liability: 3,005,060.52 euros. [RDLEG:2007:1 art. 148] «Sin perjuicio de lo establecido en otras disposiciones legales, las responsabilidades derivadas de este artículo tendrán como límite la cuantía de 3.005.060,52 euros.» -/
def serviceCeiling : NatCents := 300506052

/-- What a provider of services owes to a consumer.
    [RDLEG:2007:1 art. 147] «serán responsables de los daños y perjuicios causados a los consumidores y usuarios, salvo que prueben que han cumplido las exigencias y requisitos reglamentariamente establecidos y los demás cuidados y diligencias que exige la naturaleza del servicio»
    [RDLEG:2007:1 art. 148] «Se responderá de los daños originados en el correcto uso de los servicios» In the strict case proof of care does not free, but the amount is limited.
    Reading adopted: the ceiling is only for what follows from art. 148 («las responsabilidades derivadas de este artículo»); a provider who does not prove his care answers under art. 147 without it. -/
def serviceOwed (s : Service) (correctUse careProved : Bool) (damage : NatCents) : NatCents :=
  max (if careProved then 0 else damage) (if s.strict && correctUse then min damage serviceCeiling else 0)

/-- Care proved: a garage still answers, a hairdresser does not. -/
theorem care_does_not_free_the_garage :
    serviceOwed .repairOfAppliancesLiftsOrVehicles true true (euros 900) = euros 900 ∧ serviceOwed (.other false) true true (euros 900) = 0 := by decide

/-- Builders and sellers of dwellings in the course of business follow the strict rule, where no special law covers the damage. [RDLEG:2007:1 art. 149] «por los daños ocasionados por defectos de la vivienda que no estén cubiertos por un régimen legal específico» -/
def dwellingUnderStrictRule (inBusiness coveredBySpecialLaw : Bool) : Bool := inBusiness && !coveredBySpecialLaw

end SpanishLaw.Business.ProductLiability
