import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# What platforms must ask of their sellers and report to the tax office

Operators of platforms for sales, services and lets: diligence (Real Decreto 117/2024), yearly return (article 54-ter of the regulation on tax procedures) and consequences (additional provision 25 of the general tax act). The definitions stand in an annex that is not among the texts: who is an "excluded seller" is an input. The reminders and small fines are also in `Tax.FinancialReporting`.

COVERS RD:2024:117 1-8, df-11
COVERS RD:2007:1065 54-ter
COVERS L:2003:58 da-25
LEFT OUT RD:2024:117 1: international agreements
LEFT OUT RD:2024:117 2: who is bound, in general words
LEFT OUT RD:2024:117 4: records on which the operator may rely
LEFT OUT RD:2024:117 5: confirmation by an official service of identification; states that issue no number
LEFT OUT RD:2024:117 6: how the data are checked; proof after a request of an authority
LEFT OUT RD:2024:117 df-11: other returns; the first return of all, for 2023, which had two months from the order with the form instead of January
LEFT OUT RD:2007:1065 54-ter: agreements with states outside the Union, choice between several states, currency; what a second operator files when another has already reported the same data; the establishment in Spain, which is no link under the model rules agreed beyond the Union; accounts of the sellers
LEFT OUT L:2003:58 da-25: general rules on penalties; protection of data; guarantees for a new registration
-/

namespace SpanishLaw.Tax.PlatformReporting

open SpanishLaw.Core

/-! ## Who reports to the Spanish tax office -/

structure Operator where
  /-- Shows that its model has no reportable sellers at all. -/
  excluded : Bool
  taxResidentInSpain : Bool
  taxResidentInOtherMemberState : Bool
  /-- Founded under Spanish law, managed from Spain, or with a permanent establishment here. -/
  otherLinkToSpain : Bool
  /-- One of these links with another member state. -/
  linkToOtherMemberState : Bool
  /-- From outside the Union, with sellers or lets in some member state. -/
  servesSellersInTheUnion : Bool
  registeredInSpain : Bool
  /-- From outside the Union, and all its activity is already exchanged by its own state. -/
  qualifiedOutsideTheUnion : Bool
  /-- By the model rules agreed beyond the Union: no link with any partner state, but sellers resident or property let in Spain, and no return filed in another partner state. -/
  boundByModelRules : Bool
  deriving DecidableEq, Repr

inductive Duty where
  | none
  /-- A yearly statement that it is excluded. -/
  | negativeReturn
  | fullReturn
  /-- It may report here or in the other state. Reporting there, it still files its own data here. -/
  | choiceOfState
  deriving DecidableEq, Repr
/-- Readings adopted: tax residence counts among the links that give the choice of state; the negative return, for which the text names no link, is owed by who has a link with Spain only or is registered here.
    [RD:2007:1065 art. 54-ter] «deberán presentar anualmente una declaración negativa» «Que el operador sea residente fiscal en España o, no siendo residente fiscal en España ni en ningún otro Estado miembro, cumpla alguno de los siguientes criterios de conexión» «podrán elegir presentar la declaración ante la Administración tributaria española» «Que el operador no cumpla ninguno de los criterios de conexión de la
    letra a) anterior en un Estado miembro» «siempre que dicho operador se hubiera registrado en España» «deberá presentar la declaración a la Administración tributaria española cuando facilite la realización de una “actividad pertinente” por parte de “vendedores sujetos a comunicación de información” residentes en España» «No estarán sujetos a la obligación de información los “operadores de plataforma cualificados externos a la Unión”» «el operador deberá presentar la declaración informativa, únicamente, con los datos previstos en la letra a) de este apartado 4»
    (An older wording of the article was annulled by the Supreme Court on 23 July 2020; this one is of 2024.) -/
def Operator.duty (o : Operator) : Duty :=
  if o.qualifiedOutsideTheUnion then .none
  else if o.taxResidentInSpain || (o.otherLinkToSpain && !o.taxResidentInOtherMemberState) then
    if o.excluded then .negativeReturn else if o.linkToOtherMemberState then .choiceOfState else .fullReturn
  else if o.taxResidentInOtherMemberState || o.linkToOtherMemberState then .none
  else if o.excluded then (if o.registeredInSpain then .negativeReturn else .none)
  else if o.boundByModelRules || (o.servesSellersInTheUnion && o.registeredInSpain) then .fullReturn else .none

/-- A platform resident in another member state reports there, though it has an establishment in Spain. -/
theorem resident_elsewhere : (Operator.mk false false true true false true false false false).duty = .none := by decide

/-- FINDING: by the rules of the Union a platform from outside owes the return only once it has registered, so one that registers nowhere has by this article no duty to report, unless the model rules agreed beyond the Union bind it; it is caught only by the act, which makes the total absence of registration a very serious breach. [L:2003:58 art. da-25] «Constituye infracción tributaria muy grave la ausencia absoluta de registro en la Unión Europea» -/
theorem unregistered_owes_no_return : (Operator.mk false false false false false true false false false).duty = .none ∧ (Operator.mk false false false false false true true false false).duty = .fullReturn := by decide

/-! ## Data of the seller -/

inductive Seller where
  | naturalPerson | entity
  deriving DecidableEq, Repr
inductive Datum where
  | name | address
  /-- Tax number and the state that gave it; for a person without one the place of birth. -/
  | taxNumber
  /-- If known and other than the tax number. -/
  | vatNumber
  | birthDate | companyNumber | establishments
  /-- For each thing let: address and number in the land register of values. -/
  | addressOfProperty | cadastralNumber
  /-- That a property let more than 2 000 times belongs to one owner. -/
  | proofOfOneOwner
  deriving DecidableEq, Repr
/-- [RD:2024:117 art. 5] «a obtener y recopilar del «vendedor» que no sea un «vendedor excluido» los siguientes datos» «o, en su ausencia, su lugar de nacimiento» «Fecha de nacimiento.» «Número de registro de la empresa, en su caso.» «No obstante lo dispuesto en el apartado anterior» «La dirección de cada «bien inmueble comercializado».» «haya facilitado más de 2.000 «actividades pertinentes» mediante el
    arrendamiento o cesión temporal de uso de un «bien inmueble comercializado» para un mismo «vendedor» que sea una «entidad»» -/
def dataToAsk (s : Seller) (excludedSeller letsProperty : Bool) (letsThroughPlatform : Nat) : List Datum :=
  if excludedSeller then [] else
  [.name, .address, .taxNumber, .vatNumber] ++ (match s with | .naturalPerson => [.birthDate] | .entity => [.companyNumber, .establishments]) ++
  (if letsProperty then [.addressOfProperty, .cadastralNumber] ++ (if s = .entity ∧ 2000 < letsThroughPlatform then [.proofOfOneOwner] else []) else [])

theorem host_with_one_flat : dataToAsk .naturalPerson false true 40 = [.name, .address, .taxNumber, .vatNumber, .birthDate, .addressOfProperty, .cadastralNumber] := by decide

/-- States where the seller counts as resident within the Union, without repetitions.
    [RD:2024:117 art. 8] «El Estado miembro de la «dirección principal» del «vendedor».» «El Estado miembro de expedición del número de identificación fiscal cuando este sea diferente» «El Estado miembro en donde estuviera localizado el establecimiento permanente» «No obstante lo dispuesto en el apartado anterior, un «operador de plataforma obligado a comunicar información» considerará que un «vendedor» es
    residente en cada Estado miembro o «Jurisdicción socia» que haya confirmado un servicio de identificación electrónica» -/
def residences (confirmed : List String) (address taxNumberFrom : String) (establishments : List String) : List String :=
  (if confirmed = [] then address :: taxNumberFrom :: establishments else confirmed).eraseDups

/-- One seller can be reported to three states. -/
theorem three_states : residences [] "ES" "PT" ["FR", "ES"] = ["ES", "PT", "FR"] := by decide

/-! ## Dates -/

/-- Last day for the diligence on a seller, by the first period of the operator. Diligence began to apply on 1 January 2023.
    [RD:2024:117 art. 7] «No obstante lo dispuesto en el apartado anterior» «completará los procedimientos de diligencia debida antes del 31 de diciembre del «período de referencia»» «en el caso de los vendedores que estén registrados en la plataforma el 1 de enero de 2023 o en la fecha en que una «entidad» se convierte en «operador de plataforma obligado a comunicar información»» «a más tardar el 31 de diciembre del segundo «período de referencia»»
    [RD:2024:117 art. 3] «podrá elegir realizar los procedimientos de diligencia debida únicamente con respecto a los «vendedores activos»»
    [RD:2024:117 art. df-11] «No obstante: a) Las normas y procedimientos de diligencia debida se aplicarán a partir de 1 de enero de 2023.» -/
def diligenceBy (year firstYearOfOperator : Int) (sellerThereFromTheStart : Bool) : Date :=
  if sellerThereFromTheStart then ⟨firstYearOfOperator + 1, 12, 31⟩ else ⟨year, 12, 30⟩

/-- FINDING: for new sellers the work must be done "before 31 December", for those there from the start "at the latest on 31 December": one day of difference that nothing explains. -/
theorem one_day_apart : diligenceBy 2026 2026 false = ⟨2026, 12, 30⟩ ∧ diligenceBy 2027 2026 true = ⟨2027, 12, 31⟩ := by decide

/-- Older checks may be used again for 36 months, if nothing makes them doubtful. [RD:2024:117 art. 7] «Sin perjuicio de lo dispuesto en el apartado 1» «haya sido obtenida y verificada o confirmada en los últimos treinta y seis meses» «carezca de motivo para creer que la información obtenida es o ha pasado a ser poco fiable o incorrecta» -/
def oldCheckUsable (checked today : Date) (reasonToDoubt : Bool) : Bool := !reasonToDoubt && decide (today ≤ checked.addMonths 36)

/-- The return is filed in January; only that for 2023 had a term of its own. [RD:2007:1065 art. 54-ter] «durante el mes de enero del año natural siguiente a aquel en el que el “vendedor” haya sido identificado como “vendedor sujeto a comunicación de información”» -/
def returnInTime (year : Int) (filed : Date) : Bool := decide ((⟨year + 1, 1, 1⟩ : Date) ≤ filed) && decide (filed ≤ ⟨year + 1, 1, 31⟩)

/-- Papers are kept ten years from the end of the period. [L:2003:58 art. da-25] «durante los 10 años siguientes a la finalización del período de referencia» -/
def keepUntil (year : Int) : Date := ⟨year + 10, 12, 31⟩

/-- What the return says of each seller, by quarters; for lets apart for each property, so the list is then that of one property.
    [RD:2007:1065 art. 54-ter] «La “contraprestación” total pagada o abonada durante cada trimestre del “período de referencia” y el número de “actividades pertinentes”» «Todas las comisiones, fianzas, tarifas, tributos y otras cantidades análogas retenidas o cobradas» «El número de días que se ha arrendado o cedido cada “bien inmueble comercializado”» -/
structure Sale where
  quarter : Nat
  paid : NatCents
  fees : NatCents
  daysLet : Nat
  deriving DecidableEq, Repr
def ofQuarter (l : List Sale) (q : Nat) : NatCents × NatCents × Nat :=
  let m := l.filter (·.quarter == q); ((m.map (·.paid)).sum, (m.map (·.fees)).sum, m.length)
def daysLetInYear (l : List Sale) : Nat := (l.map (·.daysLet)).sum

theorem host_year :
    let l : List Sale := [⟨1, euros 300, euros 45, 3⟩, ⟨1, euros 200, euros 30, 2⟩, ⟨3, euros 1400, euros 210, 14⟩]
    ofQuarter l 1 = (euros 500, euros 75, 2) ∧ ofQuarter l 2 = (0, 0, 0) ∧ daysLetInYear l = 19 := by decide

/-! ## Breaches -/

/-- A seller who does not answer: after two reminders and sixty calendar days the account is closed or the money kept back.
    [L:2003:58 art. da-25] «habiendo recibido dos recordatorios relativos a la solicitud inicial del operador y transcurrido un plazo de 60 días naturales desde la solicitud inicial» -/
def mustCloseOrHold (requested today : Date) (reminders : Nat) (informed : Bool) : Bool := !informed && decide (2 ≤ reminders) && decide (requested.addDays 60 < today)

/-- FINDING: time alone is not enough: the platform that never reminds a silent seller never has to close his account. A breach of diligence of its own costs it 200 euros a seller, less than the 300 of the seller. -/
theorem no_reminder_no_closing (r t : Date) (n : Nat) (i : Bool) (h : n < 2) : mustCloseOrHold r t n i = false := by
  have : ¬ 2 ≤ n := by omega
  simp [mustCloseOrHold, this]

/-- Fines: for each seller with whom the platform broke the diligence; for the seller. The outsourcing of the work changes nothing.
    [L:2003:58 art. da-25] «multa pecuniaria fija de 200 euros por cada “vendedor”» «multa pecuniaria fija de 300 euros»
    [RD:2024:117 art. 3] «No obstante lo dispuesto en el párrafo anterior» «En ningún caso, el cumplimiento por el tercero excluirá la responsabilidad del operador» -/
def platformFine (sellers : Nat) : NatCents := euros 200 * sellers
def sellerFine : NatCents := euros 300

/-- No registration anywhere in the Union, and Spain therefore not informed in time of sellers resident or property lying here: three times the fine for not giving the information.
    [L:2003:58 art. da-25] «siempre que de ello se derive la falta de recepción por la Administración tributaria española» «La sanción será una multa pecuniaria del triple de la que hubiera correspondido por la falta de suministro de dicha información» -/
def unregisteredFine (fineForMissingInformation : NatCents) (spainNotInformed : Bool) : NatCents := if spainNotInformed then 3 * fineForMissingInformation else 0

/-- A platform from outside the Union that does not inform after two requests is struck from the register: not before 30 days have run from the second, and by the ninetieth.
    [L:2003:58 art. da-25] «después de dos requerimientos. La baja se efectuará en un plazo máximo de 90 días naturales desde el segundo requerimiento, pero nunca antes de que transcurran 30 días naturales desde el mismo.» -/
def strikeWindow (secondRequest : Date) : Date × Date := (secondRequest.addDays 31, secondRequest.addDays 90)

theorem strike_example : strikeWindow ⟨2026, 3, 2⟩ = (⟨2026, 4, 2⟩, ⟨2026, 5, 31⟩) := by decide

end SpanishLaw.Tax.PlatformReporting
