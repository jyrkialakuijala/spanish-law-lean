import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Property of the State: public domain and patrimonial goods, their use, lease, sale, gift, recovery and penalties

Which rules bind regions and municipalities too is in `Rule.basic`; municipal property has its own module, `LocalProperty`.
COVERS L:2003:33 2, 6, 7, 17-18, 20, 30, 50, 55-56, 58-59, 66, 69, 84-86, 92-94, 96-98, 100, 102-103, 106-107, 110, 116, 124, 131-132, 134-137, 143, 145-146, 148, 150-153, 192-194, df-2
LEFT OUT L:2003:33 1, 3-5, 8-16, 19, 21-29, 31-49, 51-54, 57, 60-65, 67-68, 70-83, 87-91, 95, 99, 101, 104-105, 108-109, 111-115, 117-123, 125-130, 133, 138-142, 144, 147, 149, 154-191, da-1, df-1: inventory, registration, investigation, organs, internal allocation, shares and companies, coordination of buildings
LEFT OUT L:2003:33 20: gifts and legacies for aims of other administrations
LEFT OUT L:2003:33 30: seizure settled between departments
LEFT OUT L:2003:33 56, 192: conduct of the proceeding; the lesser infringements are only named by degree
LEFT OUT L:2003:33 66: acts that work as a tacit assignment, apart from their consequence
LEFT OUT L:2003:33 92, 93: charge for the use, guarantee, contents of the act
LEFT OUT L:2003:33 96: opening of the proceeding
LEFT OUT L:2003:33 102: competence to extinguish
LEFT OUT L:2003:33 110: public business entities and ports
LEFT OUT L:2003:33 116, 124, 135-137: documents and competence inside the State; form of auctions
LEFT OUT L:2003:33 132: contribution of goods to companies and foundations
LEFT OUT L:2003:33 143, 148: gift of movables, control of the use
-/

namespace SpanishLaw.Public.PublicProperty

open SpanishLaw.Core

/-! ## Two classes of goods -/

/-- [L:2003:33 art. 7] «Son bienes y derechos de dominio privado o patrimoniales los que, siendo de titularidad de las Administraciones públicas, no tengan el carácter de demaniales.» -/
inductive Kind where
  | publicDomain | patrimonial
  deriving DecidableEq, Repr

/-- [L:2003:33 art. 30] «Los bienes y derechos de dominio público o demaniales son inalienables, imprescriptibles e inembargables.» «Los bienes y derechos patrimoniales podrán ser enajenados siguiendo el procedimiento y previo el cumplimiento de los requisitos legalmente establecidos.» The same in [L:2003:33 art. 6] «Inalienabilidad, inembargabilidad e imprescriptibilidad.» -/
def Kind.alienable : Kind → Bool
  | .publicDomain => false
  | .patrimonial => true

/-- Third persons can acquire by possession only patrimonial goods; the time is that of the Civil Code.
    [L:2003:33 art. 30] «podrán ser objeto de prescripción adquisitiva por terceros de acuerdo con lo dispuesto en el Código Civil y en las leyes especiales» -/
def Kind.usucapible (k : Kind) : Bool := k.alienable

/-- Patrimonial goods that no court may seize. [L:2003:33 art. 30] «cuando se encuentren materialmente afectados a un servicio público o a una función pública, cuando sus rendimientos o el producto de su enajenación estén legalmente afectados a fines determinados, o cuando se trate de valores o títulos representativos del capital de sociedades estatales que ejecuten políticas públicas o presten servicios de interés económico general» -/
structure SeizureShield where
  materiallyInPublicService : Bool
  proceedsBoundByStatute : Bool
  sharesOfPolicyCompany : Bool
  deriving DecidableEq, Repr

def seizable (k : Kind) (s : SeizureShield) : Bool := k.alienable && !s.materiallyInPublicService && !s.proceedsBoundByStatute && !s.sharesOfPolicyCompany

/-- How goods lose the quality of public domain. [L:2003:33 art. 69] «Salvo en los supuestos previstos en esta ley, la desafectación deberá realizarse siempre de forma expresa.» Mere disuse is no such act. They gain it by statute, by an express act or tacitly: [L:2003:33 art. 66] «La utilización pública, notoria y continuada por la Administración General del Estado o sus organismos públicos de bienes y derechos de su titularidad para un servicio público o para un uso general.» -/
structure History where
  assigned : Bool
  expressRelease : Bool
  otherReleaseByAct : Bool
  outOfUse : Bool
  deriving DecidableEq, Repr

def History.kind (h : History) : Kind := if h.assigned && !h.expressRelease && !h.otherReleaseByAct then .publicDomain else .patrimonial

/-- A road out of use for any time stays public domain, so nobody acquires it by possession. -/
theorem disuse_does_not_release (u : Bool) : (History.kind ⟨true, false, false, u⟩).usucapible = false := by cases u <;> rfl

/-- Goods of the public domain can be neither sold, nor acquired by possession, nor seized, whatever else is true of them. -/
theorem public_domain_shielded (s : SeizureShield) : Kind.alienable .publicDomain = false ∧ Kind.usucapible .publicDomain = false ∧ seizable .publicDomain s = false := ⟨rfl, rfl, by simp [seizable, Kind.alienable]⟩

/-- Land without owner. [L:2003:33 art. 17] «Pertenecen a la Administración General del Estado los inmuebles que carecieren de dueño.» «se producirá por ministerio de la ley, sin necesidad de que medie acto o declaración alguna»
    «siempre que no estuvieren siendo poseídos por nadie a título de dueño, y sin perjuicio de los derechos de tercero» «Si existiese un poseedor en concepto de dueño, la Administración General del Estado habrá de entablar la acción que corresponda ante los órganos del orden jurisdiccional civil.» -/
inductive VacantLandWay where
  | takesPossessionItself | civilAction
  deriving DecidableEq, Repr

/-- Taxes and liabilities of an owner begin only with the actual incorporation: [L:2003:33 art. 17] «No obstante, de esta atribución no se derivarán obligaciones tributarias o responsabilidades» -/
def vacantLand (possessedAsOwner : Bool) : VacantLandWay := if possessedAsOwner then .civilAction else .takesPossessionItself

/-- Money and securities in deposit that fall to the State. [L:2003:33 art. 18] «respecto de los cuales no se haya practicado gestión alguna por los interesados que implique el ejercicio de su derecho de propiedad en el plazo de veinte años» -/
def abandonedOn (lastAct : Date) : Date := lastAct.addYears 20

/-- Inheritances never burden the State beyond their worth. [L:2003:33 art. 20] «se entenderá hecha siempre a beneficio de inventario» -/
def debtsPaid (estate debts : NatCents) : NatCents := min estate debts

theorem inheritance_never_costs (e d : Nat) : debtsPaid e d ≤ e := Nat.min_le_left e d

/-! ## Recovery of possession -/

/-- The way back to possession. [L:2003:33 art. 55] «la potestad de recuperación podrá ejercitarse en cualquier tiempo» «requiere que la iniciación del procedimiento haya sido notificada antes de que transcurra el plazo de un año, contado desde el día siguiente al de la usurpación. Pasado dicho plazo, para recuperar la posesión de estos bienes deberán ejercitarse las acciones correspondientes ante los órganos del orden jurisdiccional civil.»
    It is the notice of the opening that counts, not the act that opens. -/
def byItself (k : Kind) (usurped openingNotified : Date) : Bool :=
  match k with
  | .publicDomain => true
  | .patrimonial => decide (openingNotified ≤ usurped.addYears 1)

example : byItself .patrimonial ⟨2025, 3, 10⟩ ⟨2026, 3, 10⟩ = true ∧ byItself .patrimonial ⟨2025, 3, 10⟩ ⟨2026, 3, 11⟩ = false ∧ byItself .publicDomain ⟨1985, 3, 10⟩ ⟨2026, 3, 11⟩ = true := by decide

/-- Occupants whose title has ended leave the public domain by an administrative act, after a declaration that the title is extinct and with at most eight days to go; for patrimonial goods no such power is given.
    [L:2003:33 art. 59] «será necesaria la previa declaración de extinción o caducidad del título» «sin perjuicio de los recursos que procedan» «se le concederá un plazo no superior a ocho días»
    [L:2003:33 art. 58] «podrán recuperar en vía administrativa la posesión de sus bienes demaniales cuando decaigan o desaparezcan el título, las condiciones o las circunstancias que legitimaban su ocupación por terceros» -/
def evictsItselfAfterTitle (extinctionDeclared : Bool) : Kind → Bool
  | .publicDomain => extinctionDeclared
  | .patrimonial => false

/-- Greatest coercive fine for each period of eight days. [L:2003:33 art. 56] The occupant is first told to leave within a time «no superior a ocho días»; then «multas coercitivas de hasta un cinco por 100 del valor de los bienes ocupados, reiteradas por períodos de ocho días hasta que se produzca el desalojo»; «serán de cuenta del usurpador los gastos» -/
def coerciveFineMax (value : NatCents) : NatCents := applyBpsFloor value 500

/-- While a demarcation is under way no court action with the same claim. [L:2003:33 art. 50] «cuando los límites entre ellos sean imprecisos o existan indicios de usurpación» «mientras dure su tramitación, no podrá instarse procedimiento judicial con igual pretensión» -/
def courtActionOnBoundary (demarcationPending sameClaim : Bool) : Bool := !(demarcationPending && sameClaim)

/-! ## Use of the public domain -/

/-- [L:2003:33 art. 85] «Se considera uso común de los bienes de dominio público el que corresponde por igual y de forma indistinta a todos los ciudadanos» «que determinan un exceso de utilización sobre el uso que corresponde a todos o un menoscabo de éste»
    «Es uso privativo el que determina la ocupación de una porción del dominio público, de modo que se limita o excluye la utilización del mismo por otros interesados.» -/
inductive Use where
  | common | special
  | exclusive (fixedWorks : Bool)
  deriving DecidableEq, Repr

inductive Title where
  | none | authorisation | concession
  deriving DecidableEq, Repr

/-- The title needed; `months`: whole duration of the use. The special statute of the kind of good goes first.
    [L:2003:33 art. 84] «Nadie puede, sin título que lo autorice otorgado por la autoridad competente, ocupar bienes de dominio público» «se regirán en primer término por la legislación especial reguladora de aquéllas»
    [L:2003:33 art. 86] «podrá realizarse libremente, sin más limitaciones que las derivadas de su naturaleza» «cuando la ocupación se efectúe únicamente con instalaciones desmontables o bienes muebles, estarán sujetos a autorización o, si la duración del aprovechamiento o uso excede de cuatro años, a concesión» «con obras o instalaciones fijas deberá estar amparado por la correspondiente concesión administrativa» -/
def Use.title (u : Use) (months : Nat) : Title :=
  match u with
  | .common => .none
  | .exclusive true => .concession
  | .special | .exclusive false => if 48 < months then .concession else .authorisation

/-- Longest duration in months, extensions counted. [L:2003:33 art. 92] «Su plazo máximo de duración, incluidas las prórrogas, será de cuatro años.»
    [L:2003:33 art. 93] «Su plazo máximo de duración, incluidas las prórrogas, no podrá exceder de 75 años, salvo que se establezca otro menor en las normas especiales que sean de aplicación.» -/
def Title.maxMonths (special : Option Nat) : Title → Option Nat
  | .none => Option.none
  | .authorisation => some 48
  | .concession => some (min 900 (special.getD 900))

/-- The two articles fit: whenever article 86 is content with an authorisation, the use is no longer than an authorisation can last. -/
theorem authorisation_long_enough (u : Use) (m : Nat) (h : u.title m = .authorisation) : m ≤ 48 := by
  cases u with
  | common => simp [Use.title] at h
  | special => simp only [Use.title] at h; split at h <;> simp_all
  | exclusive f => cases f <;> simp only [Use.title] at h; split at h <;> simp_all; simp at h

/-- A kiosk with fixed foundations for one summer needs a concession; a terrace of tables and chairs an authorisation. -/
example : (Use.exclusive true).title 3 = .concession ∧ (Use.exclusive false).title 3 = .authorisation ∧ (Use.exclusive false).title 49 = .concession := by decide

inductive Award where
  | direct | competition | lot
  deriving DecidableEq, Repr

/-- [L:2003:33 art. 92] «se otorgarán directamente a los peticionarios que reúnan las condiciones requeridas, salvo si, por cualquier circunstancia, se encontrase limitado su número, en cuyo caso lo serán en régimen de concurrencia y si ello no fuere procedente, por no tener que valorarse condiciones especiales en los solicitantes, mediante sorteo, si otra cosa no se hubiese establecido en las condiciones por las que se rigen» -/
def authorisationAward (numberLimited meritsToWeigh : Bool) : Award := if !numberLimited then .direct else if meritsToWeigh then .competition else .lot

/-- A transfer fails if the person mattered or the number was limited, [L:2003:33 art. 92] «salvo que las condiciones por las que se rigen admitan su transmisión» -/
def authorisationTransferable (personal numberLimited termsAllow : Bool) : Bool := termsAllow || (!personal && !numberLimited)

/-- Early end by the administration, and whether compensation is due. [L:2003:33 art. 92] «podrán ser revocadas unilateralmente por la Administración concedente en cualquier momento por razones de interés público, sin generar derecho a indemnización»
    [L:2003:33 art. 100] «Rescate de la concesión, previa indemnización, o revocación unilateral de la autorización.» For an authorisation the ground must be one of the listed: `none` = no such power without it. -/
def compensationOnEarlyEnd (t : Title) (listedGround : Bool) : Option Bool :=
  match t with
  | .none => Option.none
  | .authorisation => if listedGround then some false else Option.none
  | .concession => some true

/-- The same use of the same place is protected against early end for a concession only. -/
theorem title_decides_compensation (u : Use) (m : Nat) (h : u.title m = .concession) : compensationOnEarlyEnd (u.title m) true = some true := by rw [h]; rfl

/-- Direct grant of a concession. [L:2003:33 art. 93] «se efectuará en régimen de concurrencia. No obstante, podrá acordarse el otorgamiento directo en los supuestos previstos en el artículo 137.4 de esta ley, cuando se den circunstancias excepcionales, debidamente justificadas, o en otros supuestos establecidos en las leyes» -/
def concessionDirect (listOf137 otherStatute : Bool) (exceptional : Finding) : Option Bool := if listOf137 || otherStatute then some true else exceptional.decide true false

/-- Last day to decide on an application; silence refuses. The interested have thirty days to apply after the call.
    [L:2003:33 art. 96] «El plazo máximo para resolver el procedimiento será de seis meses. Podrá considerarse desestimada la solicitud en caso de no notificarse resolución dentro de ese plazo.» -/
def grantRefusedOn (p : Place) (start : Date) : Date := adminExpiry p start (.months 6)

/-- Who may hold a concession: nobody under a prohibition to contract with the administration, and one that comes later ends it. A transfer needs consent before: without it a merger or division of the company ends the title.
    [L:2003:33 art. 94] «En ningún caso podrán ser titulares de concesiones sobre bienes y derechos demaniales las personas en quienes concurra alguna de las prohibiciones de contratar» «se producirá la extinción de la concesión»
    [L:2003:33 art. 98] «a personas que cuenten con la previa conformidad de la autoridad competente para otorgar la concesión» [L:2003:33 art. 100] «Falta de autorización previa en los supuestos de transmisión o modificación, por fusión, absorción o escisión, de la personalidad jurídica del usuario o concesionario.» -/
def concessionTransferValid (buyerBarredFromContracts priorConsent : Bool) : Bool := !buyerBarredFromContracts && priorConsent

/-- No consent cures a prohibition to contract. -/
theorem barred_buyer_never (c : Bool) : concessionTransferValid true c = false := rfl

/-- The concessionaire owns the works for the time of the concession and can mortgage them only for one aim. [L:2003:33 art. 97] «durante el plazo de validez de la concesión» [L:2003:33 art. 98] «sólo podrán ser hipotecados como garantía de los préstamos contraídos por el titular de la concesión para financiar la realización, modificación o ampliación de las obras» «será necesaria la previa autorización de la autoridad competente»
    «Las hipotecas constituidas sobre dichos bienes y derechos se extinguen con la extinción del plazo de la concesión.» -/
structure WorksMortgage where
  securesLoanForTheWorks : Bool
  authorisedBefore : Bool
  concessionEnds : Date
  deriving DecidableEq, Repr

def WorksMortgage.standsOn (m : WorksMortgage) (d : Date) : Bool := m.securesLoanForTheWorks && m.authorisedBefore && decide (d ≤ m.concessionEnds)

/-- However long the loan, the security ends with the concession. -/
theorem mortgage_ends_with_concession (m : WorksMortgage) (d : Date) (h : ¬ d ≤ m.concessionEnds) : m.standsOn d = false := by simp [WorksMortgage.standsOn, h]

/-- Release of the good from the public domain while the concession runs: it goes on under private law, before the civil courts.
    [L:2003:33 art. 102] «En tanto no se proceda a su extinción, se mantendrán con idéntico contenido las relaciones jurídicas derivadas de dichas autorizaciones y concesiones. No obstante, dichas relaciones jurídicas pasarán a regirse por el Derecho privado, y corresponderá al orden jurisdiccional civil conocer de los litigios que surjan en relación con las mismas.»
    The holder may buy first. [L:2003:33 art. 103] «tendrán derecho preferente a su adquisición» «dentro de los 20 días naturales siguientes a aquel en que se les notifiquen en forma fehaciente la decisión de enajenar la finca, el precio y las demás condiciones esenciales de la transmisión. En caso de falta de notificación, o si la enajenación se efectúa en condiciones distintas de las notificadas, el derecho podrá ejercitarse dentro de los 30 días naturales siguientes a aquel en que se haya inscrito la venta»
    `none`: no right, as in a free transfer or one to public bodies: «El derecho de adquisición preferente no surgirá en caso de cesión gratuita del bien o de transferencia de titularidad, por cualquier negocio jurídico, a favor de Administraciones públicas» -/
def preferenceUntil (forValue toPublicBody : Bool) (properNotice : Option Date) (saleRegistered : Date) : Option Date :=
  if !forValue || toPublicBody then none else some (match properNotice with | some n => n.addDays 20 | none => saleRegistered.addDays 30)

/-! ## Lease and other exploitation of patrimonial goods -/

/-- [L:2003:33 art. 106] «no podrán tener una duración superior a 20 años, incluidas las prórrogas, salvo causas excepcionales debidamente justificadas»
    [L:2003:33 art. 107] «A petición del adjudicatario podrá prorrogarse el contrato para la explotación de bienes patrimoniales, por un plazo que no podrá exceder de la mitad del inicial, si el resultado de la explotación hiciera aconsejable esta medida.»
    With `extension` 0 it judges the first term alone. A third person takes the place of the tenant only with leave: «La subrogación de un tercero en los derechos y obligaciones del adjudicatario requerirá la autorización expresa del órgano competente para adjudicar el contrato.» -/
def leaseExtensionAllowed (initialMonths extension : Nat) (exceptional : Finding) : Option Bool :=
  if initialMonths < 2 * extension then some false
  else if initialMonths + extension ≤ 240 then some true
  else exceptional.decide true false

/-- Up to thirteen years and four months the limit of half never meets that of twenty years. -/
theorem half_fits_in_twenty_years (i e : Nat) (f : Finding) (hi : i ≤ 160) (he : 2 * e ≤ i) : leaseExtensionAllowed i e f = some true := by
  unfold leaseExtensionAllowed; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- An exceptional cause lifts the twenty years, but not the limit of half. -/
theorem half_is_firm (i e : Nat) (f : Finding) (h : i < 2 * e) : leaseExtensionAllowed i e f = some false := by simp [leaseExtensionAllowed, h]

/-- [L:2003:33 art. 107] «se adjudicarán por concurso salvo que, por las peculiaridades del bien, la limitación de la demanda, la urgencia resultante de acontecimientos imprevisibles o la singularidad de la operación, proceda la adjudicación directa» with the reason in the file. The State as a tenant and as a buyer: [L:2003:33 art. 124] «por las peculiaridades de la necesidad a satisfacer, las condiciones del mercado inmobiliario, la urgencia de la contratación debida a acontecimientos imprevisibles, o la especial idoneidad del bien»
    [L:2003:33 art. 116] «salvo que se acuerde la adquisición directa por las peculiaridades de la necesidad a satisfacer» -/
def directContract (ground : Finding) (reasonInFile : Bool) : Option Bool := if !reasonInFile then some false else ground.decide true false

inductive Court where
  | civil | administrative
  deriving DecidableEq, Repr

/-- [L:2003:33 art. 110] «El orden jurisdiccional civil será el competente para resolver las controversias que surjan sobre estos contratos entre las partes. No obstante, se considerarán actos jurídicos separables los que se dicten en relación con su preparación y adjudicación y, en consecuencia, podrán ser impugnados ante el orden jurisdiccional contencioso-administrativo» -/
def courtOf (aboutPreparationOrAward : Bool) : Court := if aboutPreparationOrAward then .administrative else .civil

/-! ## Sale -/

/-- Grounds of a direct sale. [L:2003:33 art. 137] «La enajenación de los inmuebles podrá realizarse mediante subasta, concurso o adjudicación directa.» «Se podrá acordar la adjudicación directa en los siguientes supuestos» -/
inductive DirectSale where
  /-- [L:2003:33 art. 137] «Cuando el adquirente sea otra Administración pública» -/
  | toPublicSector
  /-- [L:2003:33 art. 137] «una entidad sin ánimo de lucro, declarada de utilidad pública, o una iglesia, confesión o comunidad religiosa legalmente reconocida» -/
  | toPublicUtilityOrChurch
  | neededForPublicAim
  /-- [L:2003:33 art. 137] «siempre que no hubiese transcurrido más de un año desde la celebración de los mismos. En este caso, las condiciones de la enajenación no podrán ser inferiores de las anunciadas previamente» -/
  | failedTender (held : Date) (conditionsNotWorse : Bool)
  /-- [L:2003:33 art. 137] «solares que por su forma o pequeña extensión resulten inedificables y la venta se realice a un propietario colindante» -/
  | unbuildablePlotToNeighbour
  | uneconomicRuralPlotToNeighbour
  | shareToCoOwner
  | toHolderOfStatutoryPreference
  /-- [L:2003:33 art. 137] «Cuando por razones excepcionales se considere conveniente efectuar la venta a favor del ocupante del inmueble.» -/
  | toOccupant (exceptional : Finding)
  deriving DecidableEq, Repr

def DirectSale.holds (sale : Date) : DirectSale → Option Bool
  | .failedTender held ok => some (ok && decide (sale ≤ held.addYears 1))
  | .toOccupant f => f.decide true false
  | _ => some true

/-- A year after the failed auction the direct sale is closed, at whatever price. -/
example : (DirectSale.failedTender ⟨2025, 5, 20⟩ true).holds ⟨2026, 5, 20⟩ = some true ∧ (DirectSale.failedTender ⟨2025, 5, 20⟩ true).holds ⟨2026, 5, 21⟩ = some false ∧ (DirectSale.failedTender ⟨2025, 5, 20⟩ false).holds ⟨2025, 6, 1⟩ = some false := by decide

/-- Conditions common to all sales of the State. [L:2003:33 art. 131] «que no sean necesarios para el ejercicio de las competencias y funciones propias»; a temporary use can be kept: «No obstante, podrá acordarse la enajenación de bienes del Patrimonio del Estado con reserva del uso temporal de los mismos» A mortgage or other charge must meet the same conditions: [L:2003:33 art. 152] «sino con los requisitos exigidos para su enajenación». [L:2003:33 art. 132] «La enajenación a título gratuito sólo será admisible en los casos en que, conforme a las normas de la sección 5.ª de este capítulo, se acuerde su cesión.»
    [L:2003:33 art. 134] «por un período no superior a 10 años y siempre que el pago de las cantidades aplazadas se garantice suficientemente» «El interés de aplazamiento no podrá ser inferior al interés legal del dinero.»
    [L:2003:33 art. 135] «exceda de 20 millones de euros, la enajenación deberá ser autorizada por el Consejo de Ministros» [L:2003:33 art. 136] «se procederá a depurar la situación física y jurídica del mismo» «siempre que estas circunstancias se pongan en conocimiento del adquirente y sean aceptadas por éste» -/
structure Sale where
  kind : Kind
  needed : Bool
  valuation : NatCents
  authorisedByCouncilOfMinisters : Bool
  deferredMonths : Nat
  deferralSecured : Bool
  deferralRate : BasisPoints
  legalInterest : BasisPoints
  titleClean : Bool
  defectsDisclosedAndAccepted : Bool
  deriving DecidableEq, Repr

inductive SaleFault where
  | publicDomain | stillNeeded | councilOfMinisters | deferralTooLong | deferralUnsecured | interestTooLow | titleNotCleared
  deriving DecidableEq, Repr

def Sale.faults (s : Sale) : List SaleFault :=
  (if s.kind = .publicDomain then [.publicDomain] else []) ++ (if s.needed then [.stillNeeded] else []) ++
  (if euros 20000000 < s.valuation ∧ !s.authorisedByCouncilOfMinisters then [.councilOfMinisters] else []) ++
  (if 120 < s.deferredMonths then [.deferralTooLong] else []) ++ (if 0 < s.deferredMonths ∧ !s.deferralSecured then [.deferralUnsecured] else []) ++
  (if 0 < s.deferredMonths ∧ s.deferralRate < s.legalInterest then [.interestTooLow] else []) ++
  (if !s.titleClean && !s.defectsDisclosedAndAccepted then [.titleNotCleared] else [])

example : (Sale.faults ⟨.patrimonial, false, euros 20000000, false, 120, true, 325, 325, true, false⟩ = [])
    ∧ (Sale.faults ⟨.patrimonial, false, euros 20000001, false, 121, false, 300, 325, false, false⟩ = [.councilOfMinisters, .deferralTooLong, .deferralUnsecured, .interestTooLow, .titleNotCleared]) := by decide

/-- Guarantee to take part, which the organ may raise in special cases to ten per cent of the valuation. `base`: valuation in a direct sale, starting price in a tender.
    [L:2003:33 art. 137] «la constitución de una garantía de un 5 por 100 del valor de tasación en caso de ventas directas o del tipo de salida de los bienes en caso de procedimientos concurrenciales» -/
def guarantee (base : NatCents) : NatCents := applyBpsHalfUp base 500

/-- Least guarantee the terms can ask. [L:2003:33 art. 137] «en el supuesto de enajenación mediante subasta pública de inmuebles cuando el tipo de salida no supere la cantidad de 10.000 euros» «en las enajenaciones cuyo tipo de salida supere la cantidad de 2 millones de euros, se podrá establecer una garantía de cuantía inferior al 5 % del valor de tasación, con un mínimo de 100.000 euros» -/
def leastGuarantee (auction : Bool) (startingPrice : NatCents) : NatCents :=
  if auction ∧ startingPrice ≤ euros 10000 then 0 else if euros 2000000 < startingPrice then euros 100000 else guarantee startingPrice

/-- The minimum of 100,000 euros is just five per cent of two million, so the relief never raises the guarantee. -/
theorem relief_starts_level : guarantee (euros 2000000) = euros 100000 := by decide

/-- Movables go by auction too; direct sale if obsolete, perishable or worn. [L:2003:33 art. 143] «La enajenación tendrá lugar mediante subasta pública por bienes individualizados o por lotes. No obstante, cuando el ministerio u organismo considere de forma razonada que se trata de bienes obsoletos, perecederos o deteriorados por el uso»
    «aquellos bienes cuyo valor en el momento de su tasación para venta sea inferior al 25 por ciento del de adquisición» -/
def movableObsolete (valueNow purchaseValue : NatCents) : Bool := decide (4 * valueNow < purchaseValue)

/-- Exchange. [L:2003:33 art. 153] «no sea superior al 50 por ciento de los que lo tengan mayor. Si la diferencia fuese mayor, el expediente se tramitará como enajenación con pago de parte del precio en especie.» -/
def exchangeAllowed (a b : NatCents) : Bool := decide (2 * (max a b - min a b) ≤ max a b)

/-- The rule is: the lesser good is worth at least half the greater, in either order. -/
theorem exchange_iff (a b : Nat) : exchangeAllowed a b = true ↔ max a b ≤ 2 * min a b := by
  simp only [exchangeAllowed, decide_eq_true_eq]
  show 2 * (max (α := Nat) a b - min (α := Nat) a b) ≤ max (α := Nat) a b ↔ _
  omega

/-! ## Free transfer (*cesión gratuita*) -/

/-- [L:2003:33 art. 145] «a comunidades autónomas, entidades locales, fundaciones públicas o asociaciones declaradas de utilidad pública» «a Estados extranjeros y organizaciones internacionales, cuando la cesión se efectúe en el marco de operaciones de mantenimiento de la paz, cooperación policial o ayuda humanitaria» -/
inductive Receiver where
  | region | localBody | publicFoundation | publicUtilityAssociation
  | foreignStateOrOrganisation (forPeacePoliceOrAid : Bool)
  | other
  deriving DecidableEq, Repr

inductive Given where
  | ownership | use
  deriving DecidableEq, Repr

/-- For immovables, and for movables that could have been sold; worthless or unsaleable movables may go to any body without profit aim (article 143.3). [L:2003:33 art. 145] «cuya afectación o explotación no se juzgue previsible» «Cuando la cesión tenga por objeto la propiedad del bien o derecho sólo podrán ser cesionarios las comunidades autónomas, entidades locales o fundaciones públicas.» -/
def giftAllowed (r : Receiver) (g : Given) : Bool :=
  match r, g with
  | .region, _ | .localBody, _ | .publicFoundation, _ => true
  | .publicUtilityAssociation, .use => true
  | .foreignStateOrOrganisation aim, .use => aim
  | _, .ownership | .other, _ => false

/-- An association can have the use, never the ownership. -/
theorem association_never_owner : giftAllowed .publicUtilityAssociation .use = true ∧ giftAllowed .publicUtilityAssociation .ownership = false := by decide

/-- [L:2003:33 art. 146] «No obstante, cuando la cesión se efectúe a favor de fundaciones públicas y asociaciones declaradas de utilidad pública la competencia para acordarla corresponderá al Consejo de Ministros.» -/
def giftByCouncilOfMinisters : Receiver → Bool
  | .publicFoundation | .publicUtilityAssociation => true
  | _ => false

/-- State of a gift. Without registration a gift of an immovable has no effect: [L:2003:33 art. 151] «no surtirá efecto la cesión en tanto no se cumplimente este requisito»
    [L:2003:33 art. 150] «Si los bienes cedidos no fuesen destinados al fin o uso previsto dentro del plazo señalado en el acuerdo de cesión o dejaran de serlo posteriormente, se incumplieran las cargas o condiciones impuestas, o llegase el término fijado, se considerará resuelta la cesión, y revertirán los bienes a la Administración cedente.»
    [L:2003:33 art. 148] «si los muebles cedidos hubiesen sido destinados al fin previsto durante un plazo de cuatro años se entenderá cumplido el modo y la cesión pasará a tener el carácter de pura y simple, salvo que otra cosa se hubiese establecido en el pertinente acuerdo» -/
inductive GiftState where
  | noEffectYet | bound | reverts | pure
  deriving DecidableEq, Repr

/-- `deedKeepsBond`: the agreement on a movable says otherwise than article 148.4. Costs of the receiver for the aim are not paid back: [L:2003:33 art. 150] «sin que sean indemnizables los gastos en que haya incurrido para cumplir las cargas o condiciones impuestas» -/
def giftState (immovable registered usedForAim deedKeepsBond termReachedOrConditionBroken : Bool) (yearsUsedForAim : Nat) : GiftState :=
  if immovable && !registered then .noEffectYet
  else if !immovable && !deedKeepsBond && decide (4 ≤ yearsUsedForAim) then .pure
  else if usedForAim && !termReachedOrConditionBroken then .bound else .reverts

/-- Land given for an aim never becomes free of it, however long it was used so. -/
theorem land_never_pure (r u k t : Bool) (y : Nat) : giftState true r u k t y ≠ .pure := by cases r <;> cases u <;> cases t <;> simp [giftState]

/-! ## Infringements -/

inductive Degree where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Damage to the public domain by its amount. [L:2003:33 art. 192] «cuando su importe supere la cantidad de un millón de euros» «cuando su importe supere la cantidad de 10.000 euros y no exceda de 1.000.000 de euros» «cuando su importe no exceda de 10.000 euros» -/
def damageDegree (amount : NatCents) : Degree := if euros 1000000 < amount then .verySerious else if euros 10000 < amount then .serious else .minor

/-- Greatest fine. [L:2003:33 art. 193] «Las infracciones muy graves serán sancionadas con multa de hasta 10 millones de euros, las graves con multa de hasta un millón de euros, y las leves con multa de hasta cien mil euros.» -/
def Degree.maxFine : Degree → NatCents
  | .minor => euros 100000
  | .serious => euros 1000000
  | .verySerious => euros 10000000

/-- Limitation in months, of the infringement and of the penalty. [L:2003:33 art. 194] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis meses. Las sanciones impuestas por faltas muy graves prescribirán a los tres años, las impuestas por faltas graves a los dos años y las impuestas por faltas leves al año.» -/
def Degree.limitation : Degree → Nat × Nat
  | .minor => (6, 12)
  | .serious => (24, 24)
  | .verySerious => (36, 36)

/-- Use of the public domain without title is serious (192.2.d), its usurpation very serious (192.1.b), and restoration is due whatever the fine.
    [L:2003:33 art. 192] «El uso común especial o privativo de bienes de dominio público sin la correspondiente autorización o concesión.» «La usurpación de bienes de dominio público.»
    [L:2003:33 art. 193] «Con independencia de las sanciones que puedan imponérsele, el infractor estará obligado a la restitución y reposición de los bienes a su estado anterior» -/
def untitledUse (u : Use) (months : Nat) (hasTitle : Bool) : Option Degree := if u.title months = .none ∨ hasTitle then none else some .serious

theorem common_use_no_offence (m : Nat) (t : Bool) : untitledUse .common m t = none := by simp [untitledUse, Use.title]

/-- Correcting the state of things in the time of the demand lets the fine fall to half. [L:2003:33 art. 193] «permitirá reducir la cuantía de la multa hasta la mitad» -/
def leastAfterCorrection (fine : NatCents) : NatCents := (fine + 1) / 2

/-! ## Rules that bind regions and municipalities -/

/-- Rules of this module that are asked for by other administrations. -/
inductive Rule where
  | domainInalienable30 | noSeizurePatrimonial303 | recovery55 | eviction58 | noBarredHolder94 | titleNeeded84 | whichTitle86 | authorisationAward921 | fourYears923 | revocation924
  | seventyFiveYears933 | silence96 | mortgage98 | twentyYearsLease1063 | leaseByTender1071 | civilCourts1103 | directSale137 | gift145 | penalties193
  deriving DecidableEq, Repr

/-- [L:2003:33 art. 2] «Serán de aplicación a las comunidades autónomas, entidades que integran la Administración local y entidades de derecho público vinculadas o dependientes de ellas los artículos o partes de los mismos enumerados en la disposición final segunda.»
    [L:2003:33 art. df-2] «artículo 92, apartados 1, 2, y 4; artículo 93, apartados 1, 2, 3 y 4;» «artículo 94;» «artículo 106, apartado 1; artículo 107, apartado 1;» «son de aplicación general, sin perjuicio de lo dispuesto en los derechos civiles forales o especiales, allí donde existan» -/
def Rule.basic : Rule → Bool
  | .domainInalienable30 | .recovery55 | .eviction58 | .noBarredHolder94 | .titleNeeded84 | .authorisationAward921 | .revocation924 | .seventyFiveYears933 | .mortgage98 | .leaseByTender1071 | .civilCourts1103 => true
  | .noSeizurePatrimonial303 | .whichTitle86 | .fourYears923 | .silence96 | .twentyYearsLease1063 | .directSale137 | .gift145 | .penalties193 => false

/-- FINDING: the limits of duration are not alike. The seventy-five years of a concession bind every administration; the four years of an authorisation, and article 86 that draws the line between the two titles by the same four years, bind only the State.
    So the act alone does not stop a region or municipality from giving an authorisation for longer. [L:2003:33 art. df-2] names «artículo 92, apartados 1, 2, y 4», without paragraph 3. -/
theorem four_years_bind_only_the_state : Rule.basic .seventyFiveYears933 = true ∧ Rule.basic .fourYears923 = false ∧ Rule.basic .whichTitle86 = false := by decide

/-- A municipality or region must put its leases out to tender, but has no limit of twenty years from this act. -/
theorem lease_tender_binds_all : Rule.basic .leaseByTender1071 = true ∧ Rule.basic .twentyYearsLease1063 = false := by decide

end SpanishLaw.Public.PublicProperty
