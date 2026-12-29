import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.CustomerService
import SpanishLaw.Business.DistanceContracts
import SpanishLaw.Business.Consumers

/-!
# Commercial telephone calls: number, hour, opening words, objection, and the contract that comes of them

From which number a firm may call to sell, who may be called, what must be said, what is kept of an objection, how the client can shut such calls off, and what becomes of
a contract concluded in a call that broke the rules.

COVERS L:2022:11 66, 107
COVERS L:2025:10 16, dt-unica
COVERS RDLEG:2007:1 62, 96
COVERS BOE-A-2025-2870 9, 10
COVERS BOE-A-2026-8409 1-3, 6
COVERS BOE-A-2026-8408 1, 2, 5
COVERS RD:2009:899 24
LEFT OUT L:2022:11 66, 107: traffic and location data, directories, all other infringements
LEFT OUT L:2025:10 16: the technical criteria by which operators find irregular calls
LEFT OUT L:2025:10 dt-unica: non-profit entities, notice of the criteria by the operators
LEFT OUT RDLEG:2007:1 62: terms on duration and on leaving a contract (`Business/Consumers`)
LEFT OUT RDLEG:2007:1 96: electronic mail, fax, protection of minors
LEFT OUT BOE-A-2026-8409 3, 4, 5: interconnection, how operators get the numbers
LEFT OUT BOE-A-2026-8408 1, 3: what the calls to customer service cost
LEFT OUT RD:2009:899 24: how the bill mentions the right
Scope: calls to final users in Spain. Exclusion lists are in `Public/DataAfterObjection`. No circular of the data protection authority on such calls is among the texts.
-/

namespace SpanishLaw.Public.CommercialCalls

open SpanishLaw.Core
open SpanishLaw.Business (CustomerService.Company)

/-! ## The number -/

/-- The number that the called person sees. -/
inductive Range where
  /-- National number that begins with 400. -/
  | n400
  /-- 800 or 900, free for whoever calls. -/
  | n800or900
  | geographic
  | mobile
  /-- Short number that a telephone operator uses for its own services. -/
  | internalShort
  | hiddenOrFalse
  deriving DecidableEq, Repr

inductive CallKind where
  /-- To sell or advertise. -/
  | commercial
  /-- To handle a query, complaint or incident of a client. -/
  | customerService
  deriving DecidableEq, Repr

/-- Last day of the six months to get ready. [BOE-A-2026-8409 art. 6] «en el plazo de 6 meses desde la entrada en vigor de la presente resolución.» In force from 17 April 2026. The same months hold for customer service: [BOE-A-2026-8408 art. 5] «Una vez cumplido dicho plazo, las llamadas a realizar por los servicios de atención a la clientela afectadas sólo podrán efectuarse a través de los recursos públicos de numeración atribuidos en el apartado primero.1 de esta resolución» -/
def readyBy : Date := civilExpiry ⟨2026, 4, 17⟩ (.months 6)

/-- Whether the company is among the small sellers of electricity, gas or telephone services for whom the separation of numbers does not hold yet.
[L:2025:10 art. dt-unica] «no resultarán de aplicación en tanto en cuanto no alcance la empresa prestadora del servicio o grupo de empresas al que pertenezca una cuota del mercado nacional del 5 % y no pertenezca a la categoría de empresas que se definen en el apartado 2 del artículo 2.» -/
def smallSeller (sellsPowerGasOrTelephone : Bool) (marketShareBps : Nat) (large : Bool) : Bool :=
  sellsPowerGasOrTelephone && decide (marketShareBps < 500) && !large

/-- Whether a call of this kind may be made from this range on the day. For commercial calls since 18 October 2026 only 400 is left, for every firm: point 6 of the resolution does not limit it to the firms of the act on customer service.
`exempt`: the firm is one of `smallSeller`.
[BOE-A-2025-2870 art. 9] «Se prohíbe la utilización de rangos de numeración atribuidos al servicio de comunicaciones móviles para la prestación de servicios de atención al cliente y para la realización de llamadas comerciales no solicitadas.»
[BOE-A-2026-8409 art. 6] «las llamadas comerciales sólo podrán efectuarse a través del rango NXY = 400 no pudiendo utilizarse desde entonces ningún otro rango de numeración para la realización de llamadas comerciales.»
[BOE-A-2026-8409 art. 2] «no podrán utilizarse para la prestación de servicios de atención al cliente, ni para otros usos distintos»
[BOE-A-2026-8408 art. 1] «Para la prestación de servicios de atención a la clientela se atribuyen los siguientes recursos públicos de numeración»
[BOE-A-2026-8409 art. 1] «no podrán utilizar ningún otro rango de numeración distinto del rango NXY = 400 para la realización de llamadas comerciales, salvo en los casos exceptuados por la disposición transitoria única, apartado 4 de dicha Ley.»
For a hidden or false number: [RDLEG:2007:1 art. 96] «las llamadas deberán llevarse a cabo desde un número de teléfono identificable» is said of commercial offers; for customer service no text read here decides, `none`. READING: point 6 counts for every firm, though point 1 speaks only of those of the act on customer service.
For the exempt firms the resolution disagrees with itself (see `exempt_sellers_unsettled`): `none`. -/
def rangeAllowed (k : CallKind) (r : Range) (exempt : Bool) (day : Date) : Option Bool :=
  match r with
  | .hiddenOrFalse => if k == .commercial then some false else none
  | .mobile => some (decide (day < ⟨2025, 6, 7⟩))
  | _ => match k, r with
    | .commercial, .n400 => some (decide ((⟨2026, 4, 17⟩ : Date) ≤ day))
    | .commercial, _ => if day ≤ readyBy then some true else if exempt then none else some false
    | .customerService, .n400 => some false
    | .customerService, _ => some true

/-- What happens when somebody calls back a 400 number: nothing, for it takes no calls. A client who wants to answer or object by telephone needs another number.
[BOE-A-2026-8409 art. 2] «se destinarán exclusivamente como origen de llamadas comerciales salientes, sin habilitación para la recepción de llamadas entrantes.» [BOE-A-2026-8409 art. 3] «queda prohibido el establecimiento de llamadas que tengan como número de destino cualquier número perteneciente al rango NXY = 400» -/
def takesCallsBack : Range → Bool
  | .n400 | .hiddenOrFalse => false
  | _ => true

/-- Whether one number may serve customers and sell. Until 17 October 2026 (`readyBy`) for firms outside the act and exempt ones, yes. For a firm of the act: until 16 April 2026 it was still in the year for getting ready; from then to 17 October the ban of point 2 already stood, while the time to change numbers still ran, so `none`.
Since 18 October 2026 selling is left with 400 alone, which may not serve customers, so for nobody (by the reading of `rangeAllowed`); for exempt firms open, as there.
[L:2025:10 art. dt-unica] «deberán adaptar sus servicios de atención a la clientela a las disposiciones de la misma en el plazo de doce meses desde su entrada en vigor.» [BOE-A-2026-8408 art. 2] «no podrán utilizarse como identificadores de llamadas comerciales, salvo en los casos exceptuados por la disposición transitoria única, apartado 4 de dicha Ley.»
[L:2025:10 art. 16] «dicho servicio tendrá un código numérico específico y diferenciado del código utilizado para prestar servicios comerciales a través del canal telefónico, que también será específico para estos servicios.» -/
def sameNumberForBoth (company : CustomerService.Company) (exempt : Bool) (day : Date) : Option Bool :=
  if day ≤ readyBy then
    if !company.covered || exempt || decide (day < ⟨2026, 4, 17⟩) then some true else none
  else if exempt then none else some false

/-- No range is left that may do both. -/
theorem no_range_for_both (r : Range) :
    ¬ (rangeAllowed .commercial r false ⟨2026, 12, 29⟩ = some true ∧ rangeAllowed .customerService r false ⟨2026, 12, 29⟩ = some true) := by cases r <;> decide

/-- Whether the operator blocks the call. [L:2025:10 art. 16] «bloqueará por iniciativa propia, o cuando así sea solicitado por la autoridad competente, cualquier comunicación vocal dirigida desde un número de teléfono del que hubiera indicios de originar llamadas comerciales sin código numérico específico o sin cumplir con lo previsto en el apartado 1 del artículo 66 de la Ley 11/2022» «Su utilización requerirá autorización expresa» The leave is for the criteria of the operator, not for each number. -/
def operatorBlocks (signsOfUnlawfulSelling criteriaAuthorised : Bool) : Bool := signsOfUnlawfulSelling && criteriaAuthorised

/-- Can the client have all 400 calls shut off? The operator may offer it, says the resolution; the decree to which it refers makes disconnection a right for certain services, among which this one is not named. [BOE-A-2026-8409 art. 3] «podrán ofrecer a sus clientes, previa solicitud, la posibilidad de desconexión del servicio de llamadas comerciales prestado a través del rango NXY = 400.»
Where it is offered: [RD:2009:899 art. 24] «El operador habrá de proceder a dicha desconexión como máximo en el plazo de 10 días desde la recepción de la comunicación del abonado.» -/
def shutOffBy (offered : Bool) (asked : Date) : Option Date := if offered then some (civilExpiry asked (.days 10)) else none

/-- FINDING: the order of 2025 gave the ranges 800 and 900 also to unsolicited commercial calls and is still in force, while the resolution of 2026 leaves only 400 since October 2026. [BOE-A-2025-2870 art. 10] «además de a los servicios de cobro revertido automático, a los servicios de atención a clientes y a la realización de llamadas comerciales no solicitadas.» The code follows the later and more specific text. A resolution stands below an order, so a court could see it otherwise. -/
theorem free_numbers_no_longer_sell :
    rangeAllowed .commercial .n800or900 false ⟨2026, 10, 17⟩ = some true ∧ rangeAllowed .commercial .n800or900 false ⟨2026, 12, 29⟩ = some false ∧
    rangeAllowed .commercial .n400 false ⟨2026, 12, 29⟩ = some true := by decide

/-- FINDING: point 1 of the resolution spares the small sellers of electricity, gas and telephone, point 6 says of all commercial calls that only 400 may be used, without that exception. -/
theorem exempt_sellers_unsettled :
    smallSeller true 499 false = true ∧ smallSeller true 500 false = false ∧ rangeAllowed .commercial .geographic true ⟨2026, 12, 29⟩ = none := by decide

/-- Never from a mobile number since June 2025, whoever calls and for whatever of the two ends. -/
theorem no_mobile (k : CallKind) (e : Bool) : rangeAllowed k .mobile e ⟨2026, 12, 29⟩ = some false := by cases k <;> cases e <;> decide

/-! ## Who may be called -/

/-- Consent to be called. -/
structure CallConsent where
  /-- The day it was given or last renewed, expressly. -/
  given : Option Date
  withdrawn : Bool
  /-- He objected to this caller: no ground helps any more. -/
  objected : Bool
  /-- He left the public directories, forbade their use for advertising, or asked to be put on a common exclusion list: then only his consent helps. -/
  optedOutOfAll : Bool
  deriving DecidableEq, Repr

/-- Whether the consent still counts for a contract with a consumer. Two years after it was given or renewed it is as if there were none; this rule holds for calls since 28 December 2025.
[RDLEG:2007:1 art. 62] «se entenderá que no existe consentimiento para la realización de la llamada que da lugar a la contratación si este no ha sido obtenido o renovado de forma expresa en los dos años anteriores a la comunicación.» -/
def CallConsent.live (c : CallConsent) (call : Date) : Bool :=
  !c.withdrawn && !c.objected && match c.given with
    | none => false
    | some g => decide (g ≤ call) && (decide (call < ⟨2025, 12, 28⟩) || decide (call ≤ civilExpiry g (.years 2)))

/-- Whether the call may be made as to the person. `otherBasis`: another ground of article 6.1 of the EU regulation bears it, such as a legitimate interest; it never helps an automatic call, nor against an objection, nor for a consumer who opted out of all such calls. Whoever only withdraws his consent has not yet objected.
[L:2022:11 art. 66] «a no recibir llamadas automáticas sin intervención humana o mensajes de fax, con fines de comunicación comercial sin haber prestado su consentimiento previo para ello» «salvo que exista consentimiento previo del propio usuario para recibir este tipo de comunicaciones comerciales o salvo que la comunicación pueda ampararse en otra base de legitimación»
[RDLEG:2007:1 art. 96] «El consumidor y usuario tendrá derecho a oponerse a recibir ofertas comerciales no deseadas, por teléfono, fax u otros medios de comunicación equivalente.» «tendrá derecho a no recibir, sin su consentimiento, llamadas con fines de comunicación comercial» «cuando hubiera decidido no figurar en las guías de comunicaciones electrónicas disponibles al público, ejercido el derecho a que los datos que aparecen en ellas no sean utilizados con fines de publicidad o prospección comercial, o solicitado la incorporación a los ficheros comunes de exclusión de envío de comunicaciones comerciales» -/
def mayCallPerson (c : CallConsent) (automatic : Bool) (otherBasis : Finding) (day : Date) : Option Bool :=
  if c.objected then some false
  else if c.live day then some true
  else if automatic || c.optedOutOfAll then some false
  else otherBasis.decide true false

/-! ## The call itself -/

/-- What is done in the call to a consumer. -/
structure Call where
  day : Date
  /-- Minute of the day, from midnight. -/
  minute : Nat
  range : Range
  /-- At the beginning: who calls, or for whom, and that it is to sell. -/
  identityAndPurposeFirst : Bool
  /-- In the first offer: the right to object and to a reference number of the objection. -/
  toldOfRightToObject : Bool
  /-- First commercial offer of this sender to this person. -/
  firstOffer : Bool
  automatic : Bool
  consent : CallConsent
  otherBasis : Finding
  exemptSeller : Bool

/-- Whether the call keeps to the rules on unsolicited calls. `none`: a point is not assessed.
[RDLEG:2007:1 art. 96] «deberá precisarse explícita y claramente, al inicio de cualquier conversación con el consumidor y usuario, la identidad del empresario, o si procede, la identidad de la persona por cuenta de la cual efectúa la llamada, así como indicar la finalidad comercial de la misma.» «las llamadas deberán llevarse a cabo desde un número de teléfono identificable. Cuando el usuario reciba la primera oferta comercial del emisor, deberá ser informado tanto de su derecho a manifestar su oposición a recibir nuevas ofertas como a obtener el número de referencia de dicha oposición.» -/
def Call.lawful (c : Call) (p : Place) : Option Bool :=
  if !Business.DistanceContracts.callTimeOk p c.day c.minute || !c.identityAndPurposeFirst || (c.firstOffer && !c.toldOfRightToObject) then some false
  else match rangeAllowed .commercial c.range c.exemptSeller c.day, mayCallPerson c.consent c.automatic c.otherBasis c.day with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none

/-- After an objection: a number of reference, a proof within a month if asked, and the data kept for a year at least.
[RDLEG:2007:1 art. 96] «deberá remitirle en el plazo más breve posible y en todo caso en el plazo máximo de un mes.» «El emisor estará obligado a conservar durante al menos un año los datos relativos a los usuarios que hayan ejercido su derecho a oponerse a recibir ofertas comerciales, junto con el número de referencia otorgado a cada uno de ellos» -/
def proofOfObjectionBy (asked : Date) : Date := civilExpiry asked (.months 1)
def keepObjectionAtLeastUntil (objected : Date) : Date := civilExpiry objected (.years 1)

/-! ## The contract that comes of the call -/

/-- What the call does to the contract: `Business.Consumers.callEffect`, voidness or, for a loan already paid out, the legal rate. Here only the day is added, for contracts of before 28 December 2025 are not reached by this wording.
READING: the rules on unsolicited calls, whose breach counts, are all those of `Call.lawful`, the number included.
[RDLEG:2007:1 art. 62] «Se presumirá que no existe voluntad de contratar, deviniendo nulo el contrato, en aquellos contratos suscritos vía telefónica con incumplimiento de lo previsto en la normativa relativa a llamadas no solicitadas.» -/
def contractAfterCall (concluded : Date) (callLawful : Bool) (paidOutLoan : Option BasisPoints) (legalRate : BasisPoints) : Business.Consumers.CallEffect :=
  Business.Consumers.callEffect (callLawful || decide (concluded < ⟨2025, 12, 28⟩)) paidOutLoan legalRate

/-- The sanction for the wrong number by the act on telecommunications. [L:2022:11 art. 107] «El incumplimiento de las condiciones establecidas en los planes nacionales de numeración o sus disposiciones de desarrollo o en las atribuciones y asignaciones de los derechos de uso de los recursos de numeración» [BOE-A-2025-2870 art. 9] «será sancionado conforme a lo establecido en el artículo 107.19 de la Ley 11/2022» It is a grave infringement. -/
def wrongNumberIsGrave : Bool := true

/-- FINDING: the act on telecommunications lets a firm call without consent if it has a legitimate interest, and the code of consumers voids every contract from an unlawful call; but the same code says that consent for the call that led to the contract is taken not to exist after two years. So an old client may be called under a legitimate interest, while a firm that relies on his consent of three years ago has none. -/
theorem old_consent_and_legitimate_interest :
    let c : CallConsent := ⟨some ⟨2023, 11, 2⟩, false, false, false⟩
    c.live ⟨2026, 12, 1⟩ = false ∧ mayCallPerson c false .established ⟨2026, 12, 1⟩ = some true ∧ mayCallPerson c false .denied ⟨2026, 12, 1⟩ = some false := by decide

/-- After an objection nothing helps, neither consent nor interest. -/
theorem objection_ends_it (g : Option Date) (w l a : Bool) (f : Finding) (d : Date) : mayCallPerson ⟨g, w, true, l⟩ a f d = some false := rfl

/-- Who stands on a common exclusion list cannot be called for a legitimate interest, only with his own consent. -/
theorem list_beats_interest (g : Option Date) (a : Bool) (d : Date) : mayCallPerson ⟨g, true, false, true⟩ a .established d = some false := by
  simp [mayCallPerson, CallConsent.live]

/-- FINDING: only 400 may be shown and 400 takes no calls, so the right to object by calling back the number shown is gone; no text read here says which other way the caller must give. The order of 2025 had wanted the called user to be able to ring back free of charge: [BOE-A-2025-2870 art. 10] «con objeto de que el usuario llamado pueda devolver las llamadas a estos números de forma gratuita.» -/
theorem no_answer_to_the_number_shown (r : Range) (h : rangeAllowed .commercial r false ⟨2026, 12, 29⟩ = some true) : takesCallsBack r = false := by
  cases r <;> first | rfl | (revert h; decide)

/-! ## Worked cases -/

/-- A supplier calls an old client on Tuesday 1 December 2026 at noon from a mobile number, with a fresh consent: unlawful, and the contract is void. From a 400 number it is lawful. -/
example :
    let c : Range → Call := fun r => ⟨⟨2026, 12, 1⟩, 720, r, true, true, true, false, ⟨some ⟨2026, 9, 1⟩, false, false, false⟩, .unassessed, false⟩
    (c .mobile).lawful .plain = some false ∧ (c .n400).lawful .plain = some true ∧ contractAfterCall ⟨2026, 12, 1⟩ false none 325 = .void := by decide

/-- A loan at 18 % sold in such a call and paid out goes on at the legal rate of 3.25 %. -/
example : contractAfterCall ⟨2026, 12, 1⟩ false (some 1800) 325 = .loanAt 325 ∧ contractAfterCall ⟨2025, 12, 1⟩ false none 325 = .untouched := by decide

end SpanishLaw.Public.CommercialCalls
