import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Compulsory purchase (*expropiación forzosa*): declaration, need, just price, premium, payment, interest, urgency, reversion

Civil Governor, Provincial Jury and the like are the organs named in the text of 1954.
COVERS BOE-A-1954-15431 1-4, 9-13, 15, 17-31, 34-37, 43-44, 46-58, 71-72, 108-109, 112-113, 115, 124-126, da-unica
COVERS BOE-A-1957-7998 47, 51-52, 56, 58, 71-74
COVERS RDLEG:2015:7 47
LEFT OUT BOE-A-1954-15431 5-8, 14, 16, 32-33, 38-42, 45, 59-70, 73-107, 110-111, 114, 116-123, 127-128: representation, composition of the jury, valuation of shares, concessions and rights in land, special procedures, requisition, liability (see `PublicLiability`)
LEFT OUT BOE-A-1957-7998 1-46, 48-50, 53-55, 57, 59-70, 75-145: conduct of the proceeding; articles 64 to 70 stand only so far as they fit articles 54 and 55 of the act as rewritten in 1999
LEFT OUT CE 106: liability of the administration
LEFT OUT BOE-A-1954-15431 3: who counts as owner by the registers
LEFT OUT BOE-A-1954-15431 25-28: separate files for each owner and good
LEFT OUT BOE-A-1954-15431 51, 53: homes and closed premises, which need consent or a court order to enter; entry in the register
LEFT OUT BOE-A-1954-15431 115: choice of the administration to expropriate instead of a dear occupation
LEFT OUT BOE-A-1957-7998 51: list of cases of deposit
LEFT OUT RDLEG:2015:7 47: new valuation of land after a change of plan; airspace and subsoil
-/

namespace SpanishLaw.Public.Expropriation

open SpanishLaw.Core

/-! ## Who, for what, and the declaration -/

/-- [BOE-A-1954-15431 art. 1] «cualquier forma de privación singular de la propiedad privada o de derechos o intereses patrimoniales legítimos» «acordada imperativamente»
    [BOE-A-1954-15431 art. 2] «La expropiación forzosa sólo podrá ser acordada por el Estado, la Provincia o el Municipio.» «Además podrán ser beneficiarios de la expropiación forzosa por causa de utilidad pública las entidades y concesionarios a los que se reconozca legalmente esta condición.»
    A firm can only benefit; it never decides. This text does not name the regions: their power is an input. -/
inductive Authority where
  | state | province | municipality
  | region (powerByAnotherLaw : Bool)
  | privateBeneficiary
  deriving DecidableEq, Repr

def Authority.mayExpropriate : Authority → Bool
  | .state | .province | .municipality => true
  | .region p => p
  | .privateBeneficiary => false

inductive Object where
  | immovable | movable
  deriving DecidableEq, Repr

/-- How public utility was declared. -/
inductive Declaration where
  /-- [BOE-A-1954-15431 art. 10] «La utilidad pública se entiende implícita, en relación con la expropiación de inmuebles, en todos los planes de obras y servicios del Estado, Provincia y Municipio.» -/
  | planOfWorks
  /-- A statute declared the class and the Council of Ministers applied it. [BOE-A-1954-15431 art. 10] «su reconocimiento en cada caso concreto deberá hacerse por acuerdo del Consejo de Ministros, salvo que para categorías determinadas de obras, servicios o concesiones las Leyes que las regulan hubieren dispuesto otra cosa» -/
  | classByStatuteAndCouncil
  /-- [BOE-A-1954-15431 art. 11] «la declaración de utilidad pública deberá hacerse mediante Ley aprobada en Cortes» -/
  | singleStatute
  | administrativeActOnly
  deriving DecidableEq, Repr

/-- [BOE-A-1954-15431 art. 9] «será indispensable la previa declaración de utilidad pública o interés social del fin a que haya de afectarse el objeto expropiado» [BOE-A-1954-15431 art. 12] «la utilidad pública habrá de ser declarada expresa y singularmente mediante Ley en cada caso, a no ser que ésta u otra Ley hayan autorizado la expropiación para una categoría especial de bienes, en cuyo supuesto bastará el acuerdo del Consejo de Ministros»
    Social interest follows the rule for movables. [BOE-A-1954-15431 art. 13] «al mismo procedimiento previsto en el artículo anterior» -/
def Declaration.enough (socialInterest : Bool) (o : Object) : Declaration → Bool
  | .singleStatute | .classByStatuteAndCouncil => true
  | .planOfWorks => o == .immovable && !socialInterest
  | .administrativeActOnly => false

/-- The plan of works of a town carries the declaration for land, never for movables nor for social interest. -/
theorem plan_only_for_land (s : Bool) (o : Object) (h : Declaration.enough s o .planOfWorks = true) : o = .immovable ∧ s = false := by
  cases s <;> cases o <;> simp_all [Declaration.enough]

/-- Social function not fulfilled by the owner. [BOE-A-1954-15431 art. 71] «se haya declarado específicamente por una Ley la oportunidad de que un bien o una clase de bienes se utilicen en el sentido positivo de una determinada función social y el propietario incumpla esta directiva»
    [BOE-A-1954-15431 art. 72] «Que la Ley contenga inequívocamente la intimación de expropiación forzosa frente al incumplimiento.» «se haya fijado un plazo y a su vencimiento aquella función resultare total o sustancialmente incumplida por el propietario» -/
def forBreachOfSocialFunction (useOrderedByStatuteOrDecree statuteThreatensExpropriation termSet substantiallyUnfulfilledAtTerm : Bool) : Bool :=
  useOrderedByStatuteOrDecree && statuteThreatensExpropriation && termSet && substantiallyUnfulfilledAtTerm

/-! ## Need of occupation -/

/-- [BOE-A-1954-15431 art. 15] «sean estrictamente indispensables para el fin de la expropiación» [BOE-A-1954-15431 art. 17] «la necesidad de ocupación se entenderá implícita en la aprobación del proyecto»
    [BOE-A-1954-15431 art. 21] «El acuerdo de necesidad de ocupación inicia el expediente expropiatorio.» -/
inductive NeedShown where
  | ownDecision | detailedProjectApproved | urgencyDeclared | notDecided
  deriving DecidableEq, Repr

/-- Terms in days of the ordinary course. Public information: [BOE-A-1954-15431 art. 18] «durante un plazo de quince días»; objections by anybody: [BOE-A-1954-15431 art. 19] «Cualquier persona podrá aportar por escrito los datos oportunos»; decision on need: [BOE-A-1954-15431 art. 20] «en el plazo máximo de veinte días»; appeal: [BOE-A-1954-15431 art. 22] «El plazo para la interposición del recurso será de diez días»
    Agreement: [BOE-A-1954-15431 art. 24] «En caso de que en el plazo de quince días no se llegara a tal acuerdo se seguirá el procedimiento que se establece en los artículos siguientes, sin perjuicio de que en cualquier estado posterior de su tramitación puedan ambas parte llegar a dicho mutuo acuerdo.»
    Valuation sheet of the owner: [BOE-A-1954-15431 art. 29] «en el plazo de veinte días, a contar desde el siguiente al de la notificación»; answers of the administration and then of the owner: [BOE-A-1954-15431 art. 30] «en igual plazo de veinte días» «dentro de los diez días siguientes, podrá aceptarla lisa y llanamente o bien rechazarla» -/
inductive Step where
  | publicInformation | decisionOnNeed | appealOnNeed | friendlyAgreement | ownerSheet | administrationSheet | ownerAnswer
  deriving DecidableEq, Repr

def Step.days : Step → Nat
  | .publicInformation | .friendlyAgreement => 15
  | .decisionOnNeed | .ownerSheet | .administrationSheet => 20
  | .appealOnNeed | .ownerAnswer => 10

/-- Reading adopted: working days, by the general rule for administrative terms, since the act of 1954 names no other count. Whether the ten days of the appeal yield to the month of Act 39/2015 the texts do not say. -/
def Step.until (s : Step) (p : Place) (notified : Date) : Date := adminDaysExpiry p notified s.days

example : Step.until .ownerSheet .plain ⟨2026, 2, 2⟩ = ⟨2026, 3, 2⟩ := by decide

/-- The rest of a plot is not worth keeping: the owner may ask that all be taken; a refusal adds the harm to the price instead. `request`: `none` if the owner did not ask, else whether it was granted.
    [BOE-A-1954-15431 art. 23] «resulte antieconómica para el propietario la conservación de la parte de finca no expropiada, podrá éste solicitar de la Administración que dicha expropiación comprenda la totalidad de la finca» [BOE-A-1954-15431 art. 46] «se incluirá en el justiprecio la indemnización por los perjuicios que se produzcan a consecuencia de la expropiación parcial de la finca» -/
def priceOfPart (part harmToRest whole : NatCents) (uneconomic : Bool) (request : Option Bool) : NatCents :=
  match uneconomic, request with
  | true, some true => whole
  | true, some false => part + harmToRest
  | _, _ => part

/-! ## Just price -/

inductive PriceBy where
  | agreement | ownerSheetAccepted | administrationSheetAccepted | jury
  deriving DecidableEq, Repr

/-- [BOE-A-1954-15431 art. 30] «En el primer caso se entenderá determinado definitivamente el justo precio» [BOE-A-1954-15431 art. 31] «Si el propietario rechazara el precio fundado ofrecido por la Administración, se pasará el expediente de justiprecio al Jurado provincial de expropiación.»
    [BOE-A-1954-15431 art. 34] «decidirá ejecutoriamente sobre el justo precio» -/
def priceBy (agreed ownerSheetAccepted administrationSheetAccepted : Bool) : PriceBy :=
  if agreed then .agreement else if ownerSheetAccepted then .ownerSheetAccepted else if administrationSheetAccepted then .administrationSheetAccepted else .jury

/-- What counts in the value. [BOE-A-1954-15431 art. 36] «con arreglo al valor que tengan los bienes o derechos expropiables al tiempo de iniciarse el expediente de justiprecio, sin tenerse en cuenta las plusvalías que sean consecuencia directa del plano o proyecto de obras que dan lugar a la expropiación y las previsibles para el futuro»
    «no serán objeto de indemnización, a no ser que se demuestre que eran indispensables para la conservación de los bienes. Las anteriores son indemnizables, salvo cuando se hubieran realizado de mala fe.» -/
structure Improvement where
  value : NatCents
  afterOpening : Bool
  neededToPreserve : Bool
  badFaith : Bool
  deriving DecidableEq, Repr

def Improvement.counted (i : Improvement) : NatCents := if (if i.afterOpening then i.neededToPreserve else !i.badFaith) then i.value else 0

/-- `gainFromProject`: part of the value at the opening that the very project has caused. -/
def valueForPrice (valueAtOpening gainFromProject : NatCents) (is : List Improvement) : NatCents := valueAtOpening - gainFromProject + (is.map Improvement.counted).sum

/-- Free valuation by whatever criteria is closed for land. [BOE-A-1954-15431 art. 43] «No será en ningún caso de aplicación a las expropiaciones de bienes inmuebles, para la fijación de cuyo justiprecio se estará exclusivamente al sistema de valoración previsto en la ley que regule la valoración del suelo.» «Solo será de aplicación a las expropiaciones de bienes muebles cuando éstos no tengan criterio particular de valoración señalado por leyes especiales.» «No obstante lo dispuesto en los artículos anteriores, tanto el propietario como la Administración podrán llevar a cabo la tasación aplicando los criterios estimativos que juzguen más adecuados»
    [BOE-A-1954-15431 art. 37] «salvo lo previsto en el artículo cuarenta y tres de esta Ley» -/
def freeValuation (o : Object) (specialCriterion : Bool) : Bool := o == .movable && !specialCriterion

/-- Premium of five per cent. [BOE-A-1954-15431 art. 47] «En todos los casos de expropiación se abonará al expropiado, además del justo precio fijado en la forma establecida en los artículos anteriores, un cinco por ciento como premio de afección.»
    [BOE-A-1957-7998 art. 47] «se calculará exclusivamente sobre el importe final del justiprecio de los bienes o derechos expropiables, sin que proceda, por tanto, su abono sobre las indemnizaciones complementarias» «con la sola excepción de las indemnizaciones debidas a los arrendatarios en caso de privación definitiva para los mismos del uso y disfrute de los bienes o derechos arrendados»
    «Los propietarios carecerán, en cambio, de derecho al premio de afección cuando por la naturaleza de la expropiación conservan el uso y disfrute de los bienes o derechos expropiados.» -/
def premium (price : NatCents) (keepsUse : Bool) : NatCents := if keepsUse then 0 else applyBpsHalfUp price 500

/-- What the owner receives, without interest: price, premium on it and complementary compensation without premium. -/
def ownerReceives (price complementary : NatCents) (keepsUse : Bool) : NatCents := price + premium price keepsUse + complementary

/-- The tenant's compensation is fixed apart. [BOE-A-1954-15431 art. 44] «hará efectiva al arrendatario, previa fijación por el Jurado de Expropiación, la indemnización que corresponda» [BOE-A-1957-7998 art. 52] «La expropiación forzosa produce la extinción de los arrendamientos y de cualesquiera otros derechos relativos a la posesión y ocupación de los bienes expropiados.»
    The tenant is heard on asking or when a register shows the lease. [BOE-A-1954-15431 art. 4] «así como con los arrendatarios cuando se trate de inmuebles rústicos o urbanos» -/
def tenantReceives (compensation : NatCents) (losesForGood : Bool) : NatCents := compensation + (if losesForGood then applyBpsHalfUp compensation 500 else 0)

/-- 200,000 euros of price and 10,000 for removal: the premium is 10,000, not 10,500. -/
example : ownerReceives (euros 200000) (euros 10000) false = euros 220000 ∧ ownerReceives (euros 200000) 0 true = euros 200000 ∧ tenantReceives (euros 6000) true = euros 6300 := by decide

/-- Payment is free of taxes and charges and comes before the occupation. [BOE-A-1954-15431 art. 49] «El pago del precio estará exento de toda clase de gastos, de impuestos y gravámenes o arbitrios del Estado, Provincia o Municipio» [BOE-A-1954-15431 art. 51] «Hecho efectivo el justo precio, o consignado en la forma prevista en el artículo anterior, podrá ocuparse la finca»
    An owner who refuses to take the price finds the whole of it deposited.
    With a dispute the agreed part is paid at once and the rest deposited. [BOE-A-1954-15431 art. 50] «se consignará el justiprecio por la cantidad que sea objeto de discordia» «El expropiado tendrá derecho a que se le entregue, aunque exista litigio o recurso pendiente, la indemnización hasta el límite en que exista conformidad»
    [BOE-A-1957-7998 art. 51] «el interesado tendrá derecho a que se le entregue la indemnización hasta el límite en que exista conformidad» -/
def paidAndDeposited (offered fixed : NatCents) : NatCents × NatCents := (min offered fixed, fixed - offered)

theorem nothing_lost_in_dispute (o f : Nat) : (paidAndDeposited o f).1 + (paidAndDeposited o f).2 = f := by
  show min (α := Nat) o f + (f - o) = f; omega

/-! ## Interest for delay -/

/-- [BOE-A-1954-15431 art. 48] «se procederá al pago de la cantidad que resultare en el plazo máximo de seis meses» -/
def payUntil (priceFixed : Date) : Date := priceFixed.addMonths 6

/-- Spans of time that bear the legal interest, first and last day.
    First delay, in fixing the price: [BOE-A-1954-15431 art. 56] «Cuando hayan transcurrido seis meses desde la iniciación legal del expediente expropiatorio sin haberse determinado por resolución definitiva el justo precio» «consistirá en el interés legal del justo precio hasta el momento en que se haya determinado» [BOE-A-1957-7998 art. 71] «después de transcurrir seis meses contados desde la fecha en que sea firme el acuerdo de necesidad de ocupación»
    With urgency: [BOE-A-1954-15431 art. 52] «con la especialidad de que será fecha inicial para el cómputo correspondiente la siguiente a aquélla en que se hubiera producido la ocupación de que se trata»
    Second delay, in paying: [BOE-A-1954-15431 art. 57] «hasta que se proceda a su pago y desde el momento en que hayan transcurrido los seis meses a que se refiere el artículo cuarenta y ocho»
    The price is fixed when it is so in the administrative way, even if a court later changes the sum. [BOE-A-1957-7998 art. 73] «se entenderá definitivamente fijado el justo precio cuando lo haya sido en vía administrativa» «los intereses se devengarán sobre la cantidad determinada en la sentencia firme»
    None if the owner caused the delay. [BOE-A-1957-7998 art. 72] «En ningún caso habrá lugar al pago de intereses de demora si ésta fuere imputable al expropiado.» -/
def interestSpans (urgentOccupied : Option Date) (needFirm priceFixed paid : Date) (ownerCaused : Bool) : List (Date × Date) :=
  if ownerCaused then [] else
  let s1 := (match urgentOccupied with | some o => o | none => needFirm.addMonths 6).addDays 1
  let s2 := (payUntil priceFixed).addDays 1
  (if s1 ≤ priceFixed then [(s1, priceFixed)] else []) ++ (if s2 ≤ paid then [(s2, paid)] else [])

/-- Ordinary course: need firm on 15 January 2024, price on 15 October 2024, paid on 30 June 2025. -/
example : interestSpans none ⟨2024, 1, 15⟩ ⟨2024, 10, 15⟩ ⟨2025, 6, 30⟩ false = [(⟨2024, 7, 16⟩, ⟨2024, 10, 15⟩), (⟨2025, 4, 16⟩, ⟨2025, 6, 30⟩)] := by decide

/-- With urgency the first span begins on the day after the occupation. -/
example : interestSpans (some ⟨2024, 2, 1⟩) ⟨2024, 1, 15⟩ ⟨2024, 10, 15⟩ ⟨2025, 3, 1⟩ false = [(⟨2024, 2, 2⟩, ⟨2024, 10, 15⟩)] := by decide

/-- FINDING: the two articles leave a gap. Between the fixing of the price and the end of the six months for payment no article gives interest on the price, also when the land was taken by urgency long before. Only the preliminary deposit, a sum of its own and often far below the price, bears interest until the price is paid.
    [BOE-A-1954-15431 art. 52] «que devengará a favor del titular expropiado el interés legal» «Al efectuar el pago del justiprecio se hará la liquidación definitiva de intereses.»
    [BOE-A-1954-15431 art. 56] «hasta el momento en que se haya determinado» [BOE-A-1954-15431 art. 57] «desde el momento en que hayan transcurrido los seis meses»
    Whether article 52.8 must be read so that the interest goes on without a break is for the courts. -/
theorem gap_of_six_months (o n f paid : Date) (h : ¬ (payUntil f).addDays 1 ≤ paid) : ∀ s ∈ interestSpans (some o) n f paid false, s.2 = f := by
  intro s hs
  simp only [interestSpans, Bool.false_eq_true, ite_false, h, List.append_nil] at hs
  split at hs
  · simp only [List.mem_singleton] at hs; rw [hs]
  · simp at hs

/-- Simple interest for whole days at a yearly rate; the rate changes with the years, so each part of a span has its own. -/
def simpleInterest (sum : NatCents) (parts : List (Nat × BasisPoints)) : NatCents := (parts.map fun (days, bps) => sum * bps * days).sum / 3650000

example : simpleInterest (euros 100000) [(365, 325)] = euros 3250 := by decide

/-- New valuation after four years without payment or deposit. [BOE-A-1954-15431 art. 58] «Si transcurrieran cuatro años sin que el pago de la cantidad fijada como justo precio se haga efectivo o se consigne, habrá de procederse a evaluar de nuevo las cosas o derechos objeto de expropiación» «Una vez efectuado el pago o realizada la consignación, aunque haya trascurrido el plazo de cuatro años, no procederá el derecho a la retasación.»
    [BOE-A-1954-15431 art. 35] «La fecha del acuerdo constituirá el término inicial para la caducidad de la valoración» [BOE-A-1957-7998 art. 74] «se hará a instancia del expropiado, por quien se formulará nueva hoja de aprecio»
    Reading adopted: a payment made after the request does not take the new valuation away. -/
def newValuation (priceFixed requested : Date) (paidOrDeposited : Option Date) : Bool :=
  decide (priceFixed.addYears 4 < requested) && (match paidOrDeposited with | some d => decide (requested < d) | none => true)

/-- A late payment before the request closes the way, even after five years. -/
example : newValuation ⟨2020, 3, 2⟩ ⟨2025, 6, 1⟩ (some ⟨2025, 5, 1⟩) = false ∧ newValuation ⟨2020, 3, 2⟩ ⟨2025, 6, 1⟩ none = true ∧ newValuation ⟨2020, 3, 2⟩ ⟨2024, 3, 2⟩ none = false := by decide

/-! ## Urgent occupation -/

/-- [BOE-A-1954-15431 art. 52] «Excepcionalmente y mediante acuerdo del Consejo de Ministros, podrá declararse urgente la ocupación» «la oportuna retención de crédito» «Esta notificación se llevará a efecto con una antelación mínima de ocho días y mediante cédula.» «sin perjuicio de dar cumplimiento a lo dispuesto en el artículo quinto de esta Ley»
    «Efectuado el depósito y abonada o consignada, en su caso, la previa indemnización por perjuicios, la Administración procederá a la inmediata ocupación del bien de que se trate»
    [BOE-A-1957-7998 art. 56] «deberá estar debidamente motivado» «En estos casos no será procedente recurso alguno, pero los interesados, una vez publicada la relación y hasta el momento del levantamiento del acta previa, podrán formular por escrito ante el Organismo expropiante alegaciones»
    The affected must have been heard before: [BOE-A-1957-7998 art. 56] «al resultado de la información pública en la que por imposición legal, o en su defecto, por plazo de quince días, se haya oído a los afectados». `hasteDamagePaid`: paid, deposited, or nothing due.
    [BOE-A-1957-7998 art. 58] «el expropiado habrá de reintegrar el exceso»: a deposit above the final price is given back. The text names no organ of a region. -/
structure UrgentTaking where
  declaredByCompetentOrgan : Bool
  reasoned : Bool
  affectedHeard : Bool
  creditRetained : Bool
  noticeServed : Date
  preliminaryRecord : Date
  depositMade : Bool
  hasteDamagePaid : Bool
  deriving DecidableEq, Repr

inductive UrgentFault where
  | notDeclared | noReasons | notHeard | noCredit | noticeTooShort | noDeposit | noHasteDamage
  deriving DecidableEq, Repr

/-- Reading adopted: the record is made at the earliest on the eighth working day after the notice. -/
def UrgentTaking.faults (p : Place) (u : UrgentTaking) : List UrgentFault :=
  (if !u.declaredByCompetentOrgan then [.notDeclared] else []) ++ (if !u.reasoned then [.noReasons] else []) ++ (if !u.affectedHeard then [.notHeard] else []) ++ (if !u.creditRetained then [.noCredit] else []) ++
  (if u.preliminaryRecord < adminDaysExpiry p u.noticeServed 8 then [.noticeTooShort] else []) ++ (if !u.depositMade then [.noDeposit] else []) ++ (if !u.hasteDamagePaid then [.noHasteDamage] else [])

/-- When the administration may enter: ordinary course after payment or deposit of the price; urgent course after the preliminary deposit. -/
def mayOccupy (declared : Bool) (need : NeedShown) (pricePaidOrDeposited preliminaryDeposit : Bool) : Bool :=
  declared && match need with
    | .urgencyDeclared => preliminaryDeposit || pricePaidOrDeposited
    | .ownDecision | .detailedProjectApproved => pricePaidOrDeposited
    | .notDecided => false

/-- Entry without declaration, need or payment is a mere fact, against which the owner has the civil possessory actions.
    [BOE-A-1954-15431 art. 125] «el interesado podrá utilizar, aparte de los demás medios legales procedentes, los interdictos de retener y recobrar, para que los Jueces le amparen y, en su caso, le reintegren en su posesión amenazada o perdida»
    [BOE-A-1954-15431 art. 124] «nadie podrá ser expropiado, sino por causas de utilidad pública o interés social, previa la correspondiente indemnización» -/
def possessoryActionOpen (declared : Bool) (need : NeedShown) (paid preliminaryDeposit : Bool) : Bool := !mayOccupy declared need paid preliminaryDeposit

/-- Without the declaration no later payment repairs the entry. -/
theorem declaration_first (n : NeedShown) (a b : Bool) : possessoryActionOpen false n a b = true := rfl

/-- If the whole proceeding is void, the owner must prove a real harm. [BOE-A-1954-15431 art. da-unica] «estará justificado siempre que éste acredite haber sufrido por dicha causa un daño efectivo e indemnizable» -/
def compensationForNullity (harmProved : Finding) : Option Bool := harmProved.decide true false

/-! ## Court -/

inductive Reviewed where
  | orderOnNeed | refusalToTakeAll | justPrice | endOfFile
  deriving DecidableEq, Repr

/-- Review as the act of 1954 has it. [BOE-A-1954-15431 art. 22] «Contra la orden ministerial resolutoria del recurso no cabrá reclamar en la vía contencioso-administrativa.» [BOE-A-1954-15431 art. 23] «no se dará el recurso contencioso-administrativo»
    [BOE-A-1954-15431 art. 126] «con excepción del caso previsto en el número tercero del artículo veintidós» -/
def Reviewed.openByActOf1954 : Reviewed → Bool
  | .orderOnNeed | .refusalToTakeAll => false
  | .justPrice | .endOfFile => true

/-- FINDING: the source still carries a bar to the courts against the order on the need of occupation, though the Constitution puts the legality of administrative action under the courts. [CE art. 106] «Los Tribunales controlan la potestad reglamentaria y la legalidad de la actuación administrativa»
    [CE art. dd-unica] «quedan derogadas cuantas disposiciones se opongan a lo establecido en esta Constitución»
    [BOE-A-1954-15431 art. 22] «no cabrá reclamar en la vía contencioso-administrativa» So the answer of the act alone must not be given as the answer of the law. -/
theorem need_closed_by_old_text : (Reviewed.orderOnNeed).openByActOf1954 = false ∧ (Reviewed.justPrice).openByActOf1954 = true := by decide

/-- *Lesión* as ground against the price: more than a sixth away from what the claimant had asked. Defects of form and breach of the act are grounds in every case.
    [BOE-A-1954-15431 art. 126] «cuando la cantidad fijada como justo precio sea inferior o superior en más de una sexta parte al que en tal concepto se haya alegado por el recurrente» -/
def lesion (fixed claimed : NatCents) : Bool := decide (claimed < 6 * (max fixed claimed - min fixed claimed))

example : lesion (euros 100000) (euros 120000) = false ∧ lesion (euros 99999) (euros 120000) = true := by decide

/-! ## Reversion -/

/-- [BOE-A-1954-15431 art. 54] «En el caso de no ejecutarse la obra o no establecerse el servicio que motivó la expropiación, así como si hubiera alguna parte sobrante de los bienes expropiados, o desapareciese la afectación, el primitivo dueño o sus causahabientes podrán recobrar la totalidad o la parte sobrante de lo expropiado» -/
inductive Cause where
  | notBuilt (started : Bool) (suspendedOverTwoYearsByFault : Bool)
  | surplus
  | aimEnded
  deriving DecidableEq, Repr

/-- `newPublicAim`: at the same time as the end of the first aim another was fixed, with reasons, that is itself declared of public utility or social interest. `aimYears`: years of the aim since the end of the work.
    [BOE-A-1954-15431 art. 54] «No habrá derecho de reversión, sin embargo, en los casos siguientes» «Cuando simultáneamente a la desafectación del fin que justificó la expropiación se acuerde justificadamente una nueva afectación a otro fin que haya sido declarado de utilidad pública o interés social.»
    «Cuando la afectación al fin que justificó la expropiación o a otro declarado de utilidad pública o interés social se prolongue durante diez años desde la terminación de la obra o el establecimiento del servicio.»
    Time to ask after a notice: «tres meses, a contar desde la fecha en que la Administración hubiera notificado el exceso de expropiación, la desafectación del bien o derecho expropiados o su propósito de no ejecutar la obra o de no implantar el servicio»; without notice «no hubieran transcurrido veinte años desde la toma de posesión de aquéllos», «cinco años desde la toma de posesión del bien o derecho expropiados sin iniciarse la ejecución de la obra», «suspendidas más de dos años por causas imputables a la Administración o al beneficiario» «sin que se produjera por parte de éstos ningún acto expreso para su reanudación» (part of `suspendedOverTwoYearsByFault`)
    Reading adopted: the three months are an administrative term, so a last day that is not a working day moves on. -/
structure Reversion where
  cause : Cause
  newPublicAim : Bool
  aimYears : Nat
  possession : Date
  notified : Option Date
  requested : Date
  deriving DecidableEq, Repr

/-- Reading adopted: the two bars speak of land that was used for the aim, so a plot left over from the start is not caught by them. -/
def Reversion.barred (r : Reversion) : Bool := r.cause != .surplus && (r.newPublicAim || decide (10 ≤ r.aimYears))

def Reversion.inTime (p : Place) (r : Reversion) : Bool :=
  match r.notified with
  | some n => decide (r.requested ≤ adminExpiry p n (.months 3))
  | none => match r.cause with
    | .surplus | .aimEnded => decide (r.requested ≤ r.possession.addYears 20)
    | .notBuilt started suspended => (!started && decide (r.possession.addYears 5 < r.requested)) || suspended

def Reversion.granted (p : Place) (r : Reversion) : Bool := !r.barred && r.inTime p

/-- After ten years of the public aim the old owner has nothing to ask, whenever the aim ends. -/
theorem ten_years_close (p : Place) (r : Reversion) (h : 10 ≤ r.aimYears) (c : r.cause = .aimEnded) : r.granted p = false := by
  simp [Reversion.granted, Reversion.barred, c, h]

/-- A notice shortens the time: silent, the administration risks a request for twenty years. Notified on 3 February 2025, the last day is Monday 5 May, the third being a Saturday. -/
example : (Reversion.granted .plain ⟨.aimEnded, false, 6, ⟨2010, 4, 1⟩, some ⟨2025, 2, 3⟩, ⟨2025, 5, 5⟩⟩ = true) ∧ (Reversion.granted .plain ⟨.aimEnded, false, 6, ⟨2010, 4, 1⟩, some ⟨2025, 2, 3⟩, ⟨2025, 5, 6⟩⟩ = false) ∧ (Reversion.granted .plain ⟨.aimEnded, false, 6, ⟨2010, 4, 1⟩, none, ⟨2025, 5, 6⟩⟩ = true)
    ∧ (Reversion.granted .plain ⟨.notBuilt false false, false, 0, ⟨2020, 4, 1⟩, none, ⟨2025, 4, 1⟩⟩ = false) ∧ (Reversion.granted .plain ⟨.notBuilt false false, false, 0, ⟨2020, 4, 1⟩, none, ⟨2025, 4, 2⟩⟩ = true) := by decide

/-- What the old owner pays back: the compensation with the change of consumer prices, or a new valuation. `indexThen`, `indexNow` at the opening of the price file and at the exercise of the right.
    [BOE-A-1954-15431 art. 55] «la restitución de la indemnización expropiatoria percibida por el expropiado, actualizada conforme a la evolución del índice de precios al consumo» «Por excepción, si el bien o derecho expropiado hubiera experimentado cambios en su calificación jurídica que condicionaran su valor o hubieran incorporado mejoras aprovechables por el titular de aquel derecho o sufrido menoscabo de valor, se procederá a una nueva valoración» -/
def paysBack (received indexThen indexNow : Nat) (newValue : Option NatCents) : NatCents := newValue.getD ((received * indexNow + indexThen / 2) / indexThen)

/-- The right lapses if the sum is not paid or deposited in three months from its fixing, even while a court looks at it. [BOE-A-1954-15431 art. 55] «en el plazo máximo de tres meses desde su determinación en vía administrativa, bajo pena de caducidad del derecho de reversión y sin perjuicio de la interposición de recurso contencioso-administrativo» -/
def reversionKept (p : Place) (sumNotified paid : Date) : Bool := decide (paid ≤ adminExpiry p sumNotified (.months 3))

/-- Against a later buyer the right stands only if the register shows it. [BOE-A-1954-15431 art. 54] «sin cuya constancia registral el derecho de reversión no será oponible a los terceros adquirentes que hayan inscrito los títulos de sus respectivos derechos conforme a lo previsto en la Ley Hipotecaria» -/
def holdsAgainstBuyer (rightInRegister buyerRegisteredInGoodOrder : Bool) : Bool := rightInRegister || !buyerRegisteredInGoodOrder

/-- Land taken for town planning has a rule of its own when a new plan changes its use. [RDLEG:2015:7 art. 47] «procede la reversión salvo que concurra alguna de las siguientes circunstancias» «hubiera sido efectivamente implantado y mantenido durante ocho años, o bien que el nuevo uso asignado al suelo sea igualmente dotacional público»
    «cuando hayan transcurrido diez años desde la expropiación sin que la urbanización se haya concluido» The grounds of the general act that exclude reversion apply too. -/
inductive PlanningAim where
  | publicFacility (yearsKept : Nat) (newUseIsPublicFacility : Bool)
  | publicLandReserve (newUseCompatible : Bool)
  | urbanisation (yearsSinceTaking : Nat) (completed : Bool)
  | breachOfOwnersDuties
  deriving DecidableEq, Repr

def PlanningAim.reverts : PlanningAim → Bool
  | .publicFacility y same => decide (y < 8) && !same
  | .publicLandReserve ok => !ok
  | .urbanisation y done => decide (10 ≤ y) && !done
  | .breachOfOwnersDuties => false

/-- A school kept nine years blocks reversion after a new plan by the land act, though article 54 asks for ten years. -/
theorem planning_rule_shorter : (PlanningAim.publicFacility 9 false).reverts = false ∧ (Reversion.barred ⟨.aimEnded, false, 9, ⟨2010, 4, 1⟩, none, ⟨2020, 5, 4⟩⟩) = false := by decide

/-! ## Temporary occupation -/

/-- [BOE-A-1954-15431 art. 108] «estudios o practicar operaciones facultativas de corta duración» «estaciones y caminos provisionales, talleres, almacenes, depósitos de materiales» [BOE-A-1954-15431 art. 109] «Las viviendas quedan exceptuadas de la ocupación temporal e imposición de servidumbres.» «deberá obtenerse el permiso expreso de su morador» -/
def temporaryOccupation (listedAim dwelling residentConsents : Bool) : Bool := listedAim && (!dwelling || residentConsents)

/-- [BOE-A-1954-15431 art. 115] «los rendimientos que el propietario hubiere dejado de percibir por las rentas vencidas durante la ocupación, agregando, además, los perjuicios causados en la finca, o los gastos que suponga restituirla a su primitivo estado. Nunca deberá alcanzar la tasación de una ocupación el valor de la finca» -/
def occupationCompensation (lostIncome harm plotValue : NatCents) : NatCents := min (lostIncome + harm) (plotValue - 1)

/-- Silence accepts the offer for a temporary occupation for declared works (not for mere studies, article 110); only an express refusal leads to the jury. `answer`: given within ten days.
    [BOE-A-1954-15431 art. 112] «De aceptarse la oferta expresamente, o de no contestar en dicho plazo, se hará el pago o consignación de la cantidad ofrecida y la finca podrá ser ocupada» [BOE-A-1954-15431 art. 113] «Siempre que se rechace expresamente la oferta a que se alude en el artículo anterior, las partes elevarán al Jurado Provincial de Expropiación sus tasaciones» -/
def offerForOccupationAccepted (answer : Option Bool) : Bool := answer.getD true

theorem only_refusal_reaches_jury (a : Option Bool) : offerForOccupationAccepted a = false ↔ a = some false := by cases a with | none => simp [offerForOccupationAccepted] | some b => cases b <;> simp [offerForOccupationAccepted]

end SpanishLaw.Public.Expropriation
