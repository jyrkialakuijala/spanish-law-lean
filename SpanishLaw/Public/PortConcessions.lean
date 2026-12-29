import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Occupation of State ports: authorisations and concessions

Ports of general interest only: Texto refundido of the act on State ports and the merchant navy (Real Decreto Legislativo 2/2011). Ports of the regions have their own acts. Terms, extensions, transfer, lapse, buy-back and the occupation fee.

COVERS RDLEG:2011:2 72-76, 78, 79, 81, 82, 85, 88-93, 96-100, 114, 118, 173, 174, 176, 179
LEFT OUT RDLEG:2011:2 dt-10: longer initial term of concessions given before July 2014, to be asked for within a year
LEFT OUT RDLEG:2011:2 72: uses near lighthouses, hotels and offices on city fronts, fills
LEFT OUT RDLEG:2011:2 73, 76: general conditions and services outside the matter of this title
LEFT OUT RDLEG:2011:2 77, 80, 83, 84, 86, 87, 94, 95: papers, tender, content of the title, guarantee of operation
LEFT OUT RDLEG:2011:2 81: berths and their use by other providers
LEFT OUT RDLEG:2011:2 85: exemption from public information for existing buildings
LEFT OUT RDLEG:2011:2 99: mode of payment, partial buy-back
LEFT OUT RDLEG:2011:2 175, 177, 178: valuation and yearly update
LEFT OUT RDLEG:2011:2 180-182: reductions
LEFT OUT RDLEG:2011:2 114: renewal of licences on land under concession
-/

namespace SpanishLaw.Public.PortConcessions

open SpanishLaw.Core

/-! ## Which title -/

inductive OccupationTitle where | authorisation | concession deriving DecidableEq, Repr

/-- Fixed works, or more than three years: concession.
    [RDLEG:2011:2 art. 75] «por plazo no superior a tres años, incluidas prórrogas, con bienes muebles o instalaciones desmontables, o sin ellos» [RDLEG:2011:2 art. 74] «La utilización de instalaciones portuarias fijas por los buques, el pasaje y las mercancías» needs leave under the port rules
    [RDLEG:2011:2 art. 81] «Estará sujeta a previa concesión otorgada por la Autoridad Portuaria la ocupación del dominio público portuario, con obras o instalaciones no desmontables o usos por plazo superior a tres años.» -/
def titleNeeded (fixedWorks : Bool) (years : Nat) : OccupationTitle := if fixedWorks || decide (3 < years) then .concession else .authorisation

/-- Who decides on an authorisation: the board above one year, otherwise the chairman. [RDLEG:2011:2 art. 78] «corresponde al Consejo de Administración de la Autoridad Portuaria el otorgamiento o denegación con carácter discrecional y sin perjuicio de la oportuna motivación, de las autorizaciones cuyo plazo de vigencia sea superior a un año, y al Presidente el de aquellas que no excedan de dicho plazo» -/
def boardDecides (termDays oneYearDays : Nat) : Bool := decide (oneYearDays < termDays)

/-- Bids for an authorisation: at least twenty days, working days as in all administrative terms. [RDLEG:2011:2 art. 79] «no podrá ser inferior a 20 días» -/
def bidsOpenUntilAtLeast (p : Place) (published : Date) : Date := adminDaysExpiry p published 20

/-- What the public land of a port may not serve, whatever title is asked for. [RDLEG:2011:2 art. 72] «edificaciones para residencia o habitación, al tendido aéreo de líneas eléctricas de alta tensión y a la publicidad comercial a través de carteles o vallas, medios acústicos o audiovisuales situados en el exterior de las edificaciones» «no se considera publicidad los carteles informativos y rótulos indicadores de los propios establecimientos» Exceptions by the Council of Ministers (hotels) and the minister (power lines) are the input `liftedByState`. Uses joining port and town only on land out of port use: `conditionsMet`.
    [RDLEG:2011:2 art. 72] «hayan quedado en desuso o hayan perdido su funcionalidad o idoneidad técnica para la actividad portuaria, podrán admitirse en el dominio público portuario espacios destinados a usos vinculados a la interacción puerto-ciudad» «siempre que no se perjudique el desarrollo futuro del puerto y las operaciones de tráfico portuario y se ajusten a lo establecido en el planeamiento urbanístico» «La Autoridad Portuaria podrá autorizar la publicidad para actividades deportivas, sociales y culturales que ocasionalmente se desarrollen en el dominio público portuario.» -/
inductive PortUse where | commercial | fishing | boating | auxiliary | town (conditionsMet : Bool) | housing | hotel | powerLine | advertisingOutside | eventAdvertising (portAllows : Bool) | ownSign deriving DecidableEq, Repr
def PortUse.allowed (liftedByState : Bool) : PortUse → Bool
  | .housing | .advertisingOutside => false
  | .hotel | .powerLine => liftedByState
  | .town ok | .eventAdvertising ok => ok
  | _ => true

/-- The place must be free when the concession is given, or be handed over within two years of the grant. [RDLEG:2011:2 art. 81] «salvo en aquellos supuestos en los que, próxima la fecha de extinción de una concesión, se tramite el otorgamiento de una nueva» «No obstante, no podrán transcurrir más de dos años desde el acuerdo de otorgamiento de la concesión hasta la efectiva puesta a disposición de los terrenos.» -/
def handoverBy (p : Place) (granted : Date) : Date := adminExpiry p granted (.years 2)

/-! ## Term and extension of a concession -/

/-- Years are counted in months, so that halves are exact. `servicesLimitedTo`: the concession serves port services with a limited number of providers; then the term of article 114 is a further ceiling. -/
structure Concession where
  initialMonths : Nat
  /-- Months of extensions already granted, by their ground: foreseen in the title, for investment, exceptional. -/
  foreseenMonths : Nat
  investmentMonths : Nat
  exceptionalMonths : Nat
  /-- Updated value of the investment first planned in the title. -/
  plannedInvestment : NatCents
  upToDateWithDuties : Bool
  servicesLimitedTo : Option Nat
  deriving DecidableEq, Repr

def Concession.extendedMonths (c : Concession) : Nat := c.foreseenMonths + c.investmentMonths + c.exceptionalMonths

inductive ExtensionGround where
  /-- a) Foreseen in the title. -/
  | foreseen
  /-- b) Not foreseen or used up, with relevant investment authorised and of interest to the port. -/
  | investment (amount : NatCents)
  /-- c) Exceptional: strategic interest, binding report of *Puertos del Estado*; new investment, contribution, or both. -/
  | exceptional (bindingReportFavourable strategic : Bool) (amount : NatCents)
  deriving DecidableEq, Repr

/-- Whether an extension of `m` months stays within what the port authority may grant (it is never obliged to).
    [RDLEG:2011:2 art. 82] «sin que el plazo inicial unido al de las prórrogas pueda superar el plazo máximo de 50 años» «La suma de los plazos de las prórrogas que se otorguen en este supuesto no podrá ser superior a la mitad del plazo inicial.» «la suma del plazo inicial previsto en la concesión y el de las prórrogas no podrá exceder del establecido en el artículo 114.1» «sea superior al 20 por ciento del valor actualizado de la inversión inicialmente prevista en el título concesional» «El plazo de cada una de las prórrogas que se otorguen en este supuesto no podrá ser superior a la mitad del plazo inicial y la suma de los plazos de estas no podrá ser superior a una vez y media el plazo inicial de la concesión.» «Excepcionalmente, la Autoridad Portuaria, previo informe vinculante de Puertos del Estado, podrá autorizar prórrogas no previstas en el título concesional» «deberá ser superior al 50 por ciento del valor actualizado de la inversión inicialmente prevista en el título concesional, sin incluir las inversiones comprometidas en reposición» «no podrá superar, en ningún caso, los 75 años» «En todos los supuestos será necesario que el concesionario se encuentre al corriente del cumplimiento de las obligaciones derivadas de la concesión.» «será improrrogable salvo en los siguientes supuestos»
    Letter c) is only for what a) and b) cannot give: «superen en total el plazo de 50 años o que, no superando este plazo, la suma de las prórrogas ya otorgadas supere una vez y media el plazo inicial»
    In a) and b) the limits of a half and of one and a half run over the extensions of the same ground, those of 50 and 75 years over all. -/
def mayExtend (c : Concession) (g : ExtensionGround) (m : Nat) : Bool :=
  let total := c.initialMonths + c.extendedMonths + m
  c.upToDateWithDuties &&
  match g with
  | .foreseen => decide (total ≤ 600) && decide (2 * (c.foreseenMonths + m) ≤ c.initialMonths) &&
      (match c.servicesLimitedTo with | some x => decide (total ≤ x) | none => true)
  | .investment a => decide (total ≤ 600) && decide (2 * m ≤ c.initialMonths) && decide (2 * (c.investmentMonths + m) ≤ 3 * c.initialMonths) &&
      decide (20 * c.plannedInvestment < 100 * a)
  | .exceptional r s a => r && s && decide (total ≤ 900) && (decide (600 < total) || decide (3 * c.initialMonths < 2 * c.extendedMonths)) && decide (50 * c.plannedInvestment < 100 * a)

/-- However granted, a concession never lasts more than 75 years, and without the binding report never more than 50. -/
theorem never_above_75 (c : Concession) (g : ExtensionGround) (m : Nat) (h : mayExtend c g m = true) :
    c.initialMonths + c.extendedMonths + m ≤ 900 := by
  cases g <;> simp [mayExtend] at h <;> omega

theorem above_50_needs_state_report (c : Concession) (m : Nat) (a : NatCents) (h : 600 < c.initialMonths + c.extendedMonths + m) :
    mayExtend c .foreseen m = false ∧ mayExtend c (.investment a) m = false := by
  constructor <;> simp [mayExtend, show ¬ c.initialMonths + c.extendedMonths + m ≤ 600 by omega]

/-- Thirty years with five granted: foreseen extensions may add ten more, not eleven; with an investment of over a fifth fifteen more. -/
theorem worked_extension :
    let c : Concession := ⟨360, 60, 0, 0, euros 1000000, true, none⟩
    mayExtend c .foreseen 120 = true ∧ mayExtend c .foreseen 132 = false ∧ mayExtend c (.investment (euros 200000)) 180 = false ∧ mayExtend c (.investment (euros 200001)) 180 = true := by decide

/-- FINDING: a concession of ten years extended for investment by one and a half times its term, the most that letter b) gives, stands before a gap: no year more under b), and none under c) either, whose door opens only if the extensions granted already exceed one and a half times the initial term (or if the new end lies beyond fifty years). Letter b) alone can never bring it past that mark. By the letter it may get twenty-five years more and a month, but not one.
    Rests on taking the words on the extensions already granted literally, without the one now asked for. -/
theorem gap_at_one_and_a_half :
    let c : Concession := ⟨120, 0, 180, 0, euros 1000000, true, none⟩
    mayExtend c (.investment (euros 900000)) 12 = false ∧ mayExtend c (.exceptional true true (euros 900000)) 12 = false ∧
    mayExtend c (.exceptional true true (euros 900000)) 301 = true := by decide

/-- First grant: at most fifty years. [RDLEG:2011:2 art. 82] «ser superior a 50 años» -/
def mayGrantFor (months : Nat) : Bool := decide (months ≤ 600)

/-- Last day to pay a promised contribution: six months from the grant, and in any case before the extension begins. If it is not paid in full, the extension has no effect and the concession ends with its term.
    [RDLEG:2011:2 art. 82] «deberá satisfacerse en su totalidad en el plazo máximo de seis meses desde el otorgamiento de la prórroga de la concesión y, en todo caso, antes de la entrada en vigor de la prórroga» «no adquirirá eficacia la prórroga otorgada y se extinguirá la concesión por la finalización de su plazo» -/
def contributionDue (p : Place) (granted extensionBegins : Date) : Date :=
  let six := adminExpiry p granted (.months 6)
  let before := extensionBegins.addDays (-1)
  if six ≤ before then six else before

theorem contribution_before_extension (p : Place) (g b : Date) (h : ¬ adminExpiry p g (.months 6) ≤ b.addDays (-1)) :
    contributionDue p g b = b.addDays (-1) := by simp [contributionDue, h]

/-- Silence after eight months refuses the concession. [RDLEG:2011:2 art. 85] «El plazo máximo para notificar la resolución del expediente de la concesión será de ocho meses, transcurrido el cual sin que haya recaído resolución expresa, la correspondiente solicitud se entenderá desestimada.»
    An applicant who does not answer the conditions offered loses his guarantee: «Si éste no hiciera manifestación alguna al respecto en el plazo concedido, se procederá al archivo de todas las actuaciones, con pérdida de la garantía constituida.» -/
def refusedBySilenceAfter (p : Place) (applied : Date) : Date := adminExpiry p applied (.months 8)

/-! ## Change and revision -/

inductive Change where
  | object
  /-- Surface: percent times 100, summed with earlier changes. -/
  | surface (added : BasisPoints)
  | builtVolume (added : BasisPoints)
  /-- Extension under article 82.2 b) or c); one foreseen in the title is not substantial. -/
  | term (foreseenInTitle : Bool)
  | location
  | other
  deriving DecidableEq, Repr

/-- [RDLEG:2011:2 art. 88] «Ampliación de la superficie de la concesión en más de un 10 por ciento de la fijada en el acta de reconocimiento.» «Ampliación del volumen o superficie construida e inicialmente autorizada en más de un 10 por ciento.» «Ampliación del plazo de la concesión, en los supuestos establecidos en las letras b) y c) del artículo 82.2.» «En el cómputo de los límites establecidos, se tendrán en cuenta los valores acumulados de modificaciones anteriores.» -/
def Change.substantial : Change → Bool
  | .object | .location => true
  | .surface a | .builtVolume a => decide (1000 < a)
  | .term foreseen => !foreseen
  | .other => false

/-- Two enlargements of 6 % each are substantial together, though neither is alone. -/
theorem small_steps_add_up : (Change.surface 600).substantial = false ∧ (Change.surface (600 + 600)).substantial = true := by decide

/-- Grounds on which the authority revises a concession, and which of them give compensation.
    [RDLEG:2011:2 art. 89] «Cuando se hayan alterado los supuestos determinantes de su otorgamiento» «En caso de fuerza mayor.» «En los tres últimos supuestos, el concesionario perjudicado tendrá derecho a una indemnización» -/
inductive RevisionGround where | changedCircumstances | forceMajeure | zoningPlan | masterPlanWorks | securityOrEnvironment deriving DecidableEq, Repr
def RevisionGround.compensated : RevisionGround → Bool
  | .changedCircumstances | .forceMajeure => false
  | _ => true

/-- Merger of concessions of one holder: the remaining term is at most the weighted mean of the remaining terms. [RDLEG:2011:2 art. 90] «no será superior a la resultante de la media aritmética de los plazos pendientes de cada una de las concesiones ponderada» «Las concesiones han de ser contiguas o estar unidas por una instalación común.» «El plazo de cada una de las concesiones resultantes no será superior al que reste de la concesión primitiva» -/
def mergedTermAtMost (remaining₁ weight₁ remaining₂ weight₂ : Nat) : Nat := (remaining₁ * weight₁ + remaining₂ * weight₂) / (weight₁ + weight₂)

/-- Joining a short concession to a long one never gives more than the longer had left. -/
theorem merger_no_gain (r w s v : Nat) (h : r ≤ s) : mergedTermAtMost r w s v ≤ s := by
  unfold mergedTermAtMost
  have h1 : r * w ≤ s * w := Nat.mul_le_mul_right w h
  have h2 : r * w + s * v ≤ s * (w + v) := by rw [Nat.mul_add]; omega
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (w + v) s]; exact h2)

/-- A new concession for mines, energy or industry whose other State title runs longer: the rest of that title, at most 35 years at a time. [RDLEG:2011:2 art. 91] «por un plazo igual al que reste de vigencia a la concesión de la actividad extractiva, energética o industrial, con un máximo de 35 años» -/
def renewalYears (yearsLeftOfActivity : Nat) : Nat := min 35 yearsLeftOfActivity

/-! ## Transfer -/

/-- The heirs have a year to step in; after that they are taken to renounce. [RDLEG:2011:2 art. 92] «podrán subrogarse, en el plazo de un año, en los derechos y obligaciones de aquél. Transcurrido dicho plazo sin manifestación expresa a la Autoridad Portuaria, se entenderá que renuncian a la concesión.» -/
def heirsBy (p : Place) (death : Date) : Date := adminExpiry p death (.years 1)

/-- Conditions of a transfer between living persons. -/
structure Transfer where
  authorised : Bool
  holderUpToDate : Bool
  buyerQualified : Bool
  /-- Two years since the grant have passed. -/
  twoYears : Bool
  /-- Share of the approved works carried out, basis points; `none` if no works were approved. -/
  worksDone : Option BasisPoints
  marketDominance : Finding
  deriving DecidableEq, Repr

/-- Whether the authority may authorise the transfer. Before two years only exceptionally and with half of the works done.
    [RDLEG:2011:2 art. 92] «Que el concesionario se encuentre al corriente en el cumplimiento de todas las obligaciones derivadas de la concesión.» «Que, desde su fecha de otorgamiento, haya transcurrido, al menos, un plazo de dos años. Excepcionalmente, la Autoridad Portuaria podrá autorizar su transmisión antes de que transcurra dicho plazo, siempre que se hayan ejecutado al menos un 50 por ciento de las obras que, en su caso, hayan sido aprobadas.» «Que no se originen situaciones de dominio del mercado»
    Without approved works, before two years: the text gives no measure; no answer. -/
def Transfer.authorisable (t : Transfer) : Option Bool :=
  if !(t.holderUpToDate && t.buyerQualified) then some false else
  match t.marketDominance with
  | .established => some false
  | .unassessed => none
  | .denied => if t.twoYears then some true else t.worksDone.map (fun w => decide (5000 ≤ w))

/-- Transfer without authorisation does not merely fail: it is a ground of lapse. [RDLEG:2011:2 art. 92] «Previa autorización de la Autoridad Portuaria, las concesiones podrán transmitirse por actos inter vivos» [RDLEG:2011:2 art. 98] «Transferencia del título de otorgamiento, sin autorización de la Autoridad Portuaria.» -/
def Transfer.endangersTitle (t : Transfer) : Bool := !t.authorised

theorem early_transfer :
    let t : Transfer := ⟨true, true, true, false, some 4999, .denied⟩
    t.authorisable = some false ∧ { t with worksDone := some 5000 }.authorisable = some true ∧ { t with twoYears := true }.authorisable = some true := by decide

/-- Sale of shares of a company whose main activity is the concession: authorisation if the buyer may gain effective influence. [RDLEG:2011:2 art. 92] «exigirá la autorización de la Autoridad Portuaria siempre que pueda suponer que el adquirente obtenga una posición que le permita influir de manera efectiva en la gestión o control» «La constitución de hipotecas y otros derechos de garantía sobre las concesiones deberá ser previamente autorizada por la Autoridad Portuaria.» -/
def shareSaleNeedsLeave (mainActivityIsConcession : Bool) (influence : Finding) : Option Bool :=
  if mainActivityIsConcession then influence.decide true false else some false

/-- Pre-emption and redemption by the port: three months from the notice of the terms, or from express knowledge of the transfer. [RDLEG:2011:2 art. 92] «La Autoridad Portuaria podrá ejercer los derechos de tanteo y retracto en el plazo de tres meses.» «desde que tenga conocimiento expreso la Autoridad Portuaria» -/
def preemptionUntil (noticeOrKnowledge : Date) : Date := civilExpiry noticeOrKnowledge (.months 3)

/-- A buyer at a judicial sale or an heir who does not meet the conditions must pass the concession on within twelve months. [RDLEG:2011:2 art. 92] «deberán transferirla, en el plazo de 12 meses, a un nuevo concesionario que, a estos efectos, no presente limitación alguna» -/
def unqualifiedMustSellBy (acquired : Date) : Date := civilExpiry acquired (.months 12)

/-- Personal authorisations do not pass between living persons, but for the supports of discharge authorisations. [RDLEG:2011:2 art. 75] «se otorgarán, a título de precario» «se otorgarán con carácter personal e intransferible» «y su uso no podrá ser cedido a terceros, salvo las de ocupación de dominio público que constituyan soporte de una autorización de vertidos de tierra al mar» -/
def authorisationPasses (dischargeSupport : Bool) : Bool := dischargeSupport

/-! ## Guarantees -/

/-- With the application: 2 % of the budget of the works, at least 3000 euros. After the grant: 5 %.
    [RDLEG:2011:2 art. 93] «por un importe del dos por ciento del presupuesto de las obras e instalaciones adscritas a la concesión, cuya realización se proponga, que no podrá ser inferior a 3.000 euros» «equivalente al cinco por ciento del presupuesto total de las obras e instalaciones adscritas a la concesión» «salvo en los casos de renuncia y caducidad» -/
def provisionalGuarantee (budget : NatCents) : NatCents := max (euros 3000) (applyBpsHalfUp budget 200)
def finalGuarantee (budget : NatCents) : NatCents := applyBpsHalfUp budget 500

theorem guarantees : provisionalGuarantee (euros 100000) = euros 3000 ∧ finalGuarantee (euros 100000) = euros 5000 ∧ provisionalGuarantee (euros 1000000) = euros 20000 := by decide

/-- FINDING: the minimum stands only on the provisional guarantee: with works of less than 60000 euros the applicant deposits more to apply than he must once he holds the concession. -/
theorem provisional_above_final : provisionalGuarantee (euros 59000) = euros 3000 ∧ finalGuarantee (euros 59000) = euros 2950 := by decide

/-! ## End of the title -/

inductive EndGround where
  | term | annulled
  /-- Only if the port accepts, which it may not to its own or others' harm. -/
  | renounced (accepted : Bool)
  | agreement
  /-- Dissolution of the company, unless by merger or split. -/
  | dissolved (byMergerOrSplit : Bool)
  | revoked | lapsed
  /-- Buy-back: concessions only. -/
  | boughtBack
  | activityLicenceEnded
  deriving DecidableEq, Repr

/-- [RDLEG:2011:2 art. 96] «Disolución o extinción de la sociedad, salvo en los supuestos de fusión o escisión.» «Rescate, cuando se trate de concesiones.» «Renuncia del titular, que sólo podrá ser aceptada por la Autoridad Portuaria cuando no cause perjuicio a ésta o a terceros.» -/
def EndGround.ends (t : OccupationTitle) : EndGround → Bool
  | .dissolved m => !m
  | .boughtBack => t = .concession
  | .renounced accepted => accepted
  | _ => true

/-- Compensation for the end of the title; `none` where these articles do not speak of it (annulment, agreement, renunciation and others).
    [RDLEG:2011:2 art. 97] «Las autorizaciones podrán ser revocadas unilateralmente, en cualquier momento y sin derecho a indemnización, cuando resulten incompatibles con obras o planes» «Las concesiones pueden ser revocadas por la Autoridad Portuaria, sin derecho a indemnización, cuando se hayan alterado los supuestos determinantes de su otorgamiento que impliquen la imposibilidad material o jurídica de la continuación»
    [RDLEG:2011:2 art. 99] «previa indemnización del titular, podrá proceder al rescate de la concesión» [RDLEG:2011:2 art. 100] «revertirán gratuitamente y libre de cargas a la Autoridad Portuaria» -/
def compensated (t : OccupationTitle) (g : EndGround) : Option Bool :=
  match t, g with
  | .concession, .boughtBack => some true
  | _, .revoked | _, .term => some false
  | _, _ => none

/-- The same new quay works take an authorisation for nothing and a concession only against payment. -/
theorem authorisation_yields_free : compensated .authorisation .revoked = some false ∧ compensated .concession .boughtBack = some true := by decide

/-- Lost profit at a buy-back: the mean yearly profit of the last four years, or of the last two if better, for the time left, three years at most. Value of the works is added.
    [RDLEG:2011:2 art. 99] «con un máximo de tres anualidades» «se computará el beneficio medio anual de las actividades ordinarias realizadas en la concesión en los cuatro ejercicios anteriores, o en los dos últimos ejercicios si es más favorable para el concesionario» «No obstante, en el caso de que el concesionario aceptara el pago de la indemnización mediante el otorgamiento de una nueva concesión» there future profits are taken off: not modelled.
    Profits oldest first; time left in months. -/
def lostProfit (y1 y2 y3 y4 : NatCents) (monthsLeft : Nat) : NatCents :=
  max ((y1 + y2 + y3 + y4) * min 36 monthsLeft / 48) ((y3 + y4) * min 36 monthsLeft / 24)

theorem lostProfit_capped (a b c d : NatCents) (m : Nat) (h : 36 ≤ m) : lostProfit a b c d m = lostProfit a b c d 36 := by
  simp [lostProfit, Nat.min_eq_left h]

theorem worked_buyback : lostProfit (euros 100000) (euros 100000) (euros 200000) (euros 200000) 120 = euros 600000 := by decide

/-- Lapse for unpaid fees: six months for an authorisation, twelve for a concession. The same terms for lack of activity without cause.
    [RDLEG:2011:2 art. 98] «durante un plazo de seis meses, en el caso de las autorizaciones, y de 12 meses en el caso de las concesiones» «Falta de actividad o de prestación del servicio, durante un período de seis meses, en el caso de autorizaciones, y de 12 meses en el caso de las concesiones, a no ser que, a juicio de la Autoridad Portuaria, obedezca a causa justificada.» -/
def lapseMonths : OccupationTitle → Nat
  | .authorisation => 6
  | .concession => 12

/-- Whether lapse for unpaid fees may be declared. If before the decision the debt is paid and the guarantee given, the port may close the case, but need not: no answer. The case may be opened as soon as the period of voluntary payment is over. [RDLEG:2011:2 art. 98] «Para iniciar el expediente de caducidad será suficiente que no se haya efectuado el ingreso en período voluntario.» «se podrá acordar su archivo si antes de dictar resolución se produce el abono de lo adeudado, en el procedimiento de apremio, y se constituye la garantía» -/
def lapsesForDebt (t : OccupationTitle) (monthsUnpaid : Nat) (paidAndGuaranteedBeforeDecision : Bool) : Option Bool :=
  if monthsUnpaid < lapseMonths t then some false else if paidAndGuaranteedBeforeDecision then none else some true

/-- Other grounds of lapse, among them more than 10 % over the approved size, activity outside the object, use given to a third person or mortgage without leave. Same measure as for a substantial change, so an enlargement without leave up to 10 % is no ground of lapse by size, though land taken outside the title is.
    [RDLEG:2011:2 art. 98] «Incremento de la superficie, volumen o altura de las instalaciones en más del 10 por ciento sobre el proyecto autorizado.» «Ocupación del dominio público no otorgado.» «Desarrollo de actividades que no figuren en el objeto del título.» «Cesión a un tercero del uso total o parcial, sin autorización de la Autoridad Portuaria.» «Constitución de hipotecas y otros derechos de garantía, sin autorización de la Autoridad Portuaria.» «No iniciación, paralización o no terminación de las obras por causas no justificadas, durante el plazo que se fije en las condiciones del título.» «No reposición o complemento de la garantía definitiva o de explotación, previo requerimiento de la Autoridad Portuaria.» «Incumplimiento de otras condiciones cuya inobservancia esté expresamente prevista como causa de caducidad en el título de otorgamiento.» -/
inductive Breach where
  | tooLarge (over : BasisPoints) | landNotGranted | otherActivity | subletWithoutLeave | transferWithoutLeave | mortgageWithoutLeave
  /-- Works not begun, stopped or not finished in the time of the title. -/
  | worksNotDone (justified : Bool)
  /-- Guarantee not made up after a demand. -/
  | guaranteeNotRestored
  /-- Another condition whose breach the title itself makes a ground of lapse. -/
  | conditionNamedInTitle
  deriving DecidableEq, Repr
def Breach.lapse : Breach → Bool
  | .tooLarge o => decide (1000 < o)
  | .worksNotDone justified => !justified
  | _ => true

/-- The decision on lapse must be notified within six months of the opening. The guarantees are lost. [RDLEG:2011:2 art. 98] «debiendo notificarse la resolución expresa del mismo en el plazo de seis meses desde el acuerdo de incoación» «La declaración de caducidad comportará la pérdida de las garantías constituidas.» -/
def lapseDecisionBy (p : Place) (opened : Date) : Date := adminExpiry p opened (.months 6)

/-- At the end fixed works revert free of charge; silence of the port means that they stay. [RDLEG:2011:2 art. 100] «revertirán gratuitamente y libre de cargas a la Autoridad Portuaria» «Si la Autoridad Portuaria no se pronunciara expresamente, se entenderá que opta por su mantenimiento, sin perjuicio de que, previamente a la fecha de extinción, pueda decidir su levantamiento y retirada.» -/
def holderMustDemolish (portDecision : Option Bool) : Bool := portDecision.getD false

/-! ## Licences for port services -/

inductive PortService where
  | pilotage | mooring | towage
  /-- Passengers and cargo. -/
  | handlingNoInvestment
  | handlingEquipment (terminal ownBerth : Bool)
  | handlingFixedWorks (basicInfrastructure : Bool)
  | wasteNoInvestment | wasteInvestment
  deriving DecidableEq, Repr

/-- Longest licence in years. [RDLEG:2011:2 art. 114] «Servicio de practicaje: 10 años.» «Amarre y desamarre: 6 años.» «Remolque portuario: 10 años.» «con atraque en concesión o autorización: 20 años» «sin atraque en concesión o autorización: 15 años» «obras de relleno o de consolidación y mejora de terrenos en grandes superficies: 50 años» «En otro caso: 30 años.» «Con inversión significativa: 12 años.» -/
def PortService.years : PortService → Nat
  | .pilotage | .towage => 10
  | .mooring | .handlingNoInvestment | .wasteNoInvestment => 6
  | .handlingEquipment true true => 20
  | .handlingEquipment true false => 15
  | .handlingEquipment false _ => 10
  | .handlingFixedWorks true => 50
  | .handlingFixedWorks false => 30
  | .wasteInvestment => 12

/-- In months, with the number of providers limited: a quarter less, but for pilotage. [RDLEG:2011:2 art. 114] «Excepto en el caso del servicio de practicaje, cuando se encuentre limitado el número de prestadores de un servicio portuario, el plazo máximo será, al menos, un 25 por ciento inferior» -/
def PortService.licenceMonths (s : PortService) (limited : Bool) : Nat :=
  if limited && s ≠ .pilotage then s.years * 9 else s.years * 12

theorem limited_towage : PortService.towage.licenceMonths true = 90 ∧ PortService.pilotage.licenceMonths true = 120 := by decide

/-- FINDING: article 82.2 a) sends concessions for limited services to the ceiling of article 114.1, but only for extensions foreseen in the title. Letters b) and c) do not repeat it: by the letter the same concession, for a berth terminal limited to 15 years, may pass that ceiling with an investment above a fifth.
    Rests on the silence of letter b); that the end of the concession must coincide with that of the licence may hold it back. -/
theorem investment_passes_service_ceiling :
    let c : Concession := ⟨180, 0, 0, 0, euros 1000000, true, some ((PortService.handlingEquipment true true).licenceMonths true)⟩
    mayExtend c .foreseen 12 = false ∧ mayExtend c (.investment (euros 300000)) 12 = true := by decide

/-- Silence renews a licence after three months where providers are not limited, although it refuses a first concession. Asked in the last half year. [RDLEG:2011:2 art. 114] «Transcurrido el plazo de tres meses desde la solicitud sin que se notifique resolución expresa se entenderá otorgada la renovación.» «La solicitud de renovación deberá presentarse en el semestre anterior a la expiración del plazo de licencia.» «no será renovable cuando se haya limitado el número de prestadores de servicios, salvo el de las licencias relativas a los servicios al pasaje y de manipulación de mercancías» -/
def renewedBySilenceAfter (p : Place) (asked : Date) : Date := adminExpiry p asked (.months 3)

/-- A licence passes only with the conditions of the service, of its new holder and, if it goes with the land, those of the concession; where the competition authorities must agree, also with their leave. [RDLEG:2011:2 art. 118] «cuando la licencia se transmita junto con la concesión del dominio público en el que se desarrolla la actividad» «La transmisión estará en todo caso subordinada a la previa conformidad de la Autoridad Portuaria y, en su caso, a la preceptiva autorización de las autoridades de competencia» -/
def licencePasses (buyerQualified termsAllow portAgrees withConcession concessionConditionsMet competitionLeaveNeeded competitionLeaveGiven : Bool) : Bool :=
  buyerQualified && termsAllow && portAgrees && (!competitionLeaveNeeded || competitionLeaveGiven) && (!withConcession || concessionConditionsMet)

/-! ## Occupation fee -/

inductive Activity where
  /-- Transfer between modes of transport, port services, commercial, fishing and boating port uses. -/
  | port
  /-- Logistics, storage, industry and trade. -/
  | auxiliary
  /-- Uses joining port and town. -/
  | town
  /-- Building, repair or breaking of ships: 1.5 points below port activities. -/
  | shipyard
  deriving DecidableEq, Repr

/-- Yearly rate on the value of land and water, basis points.
    [RDLEG:2011:2 art. 176] «así como otras actividades portuarias comerciales, pesqueras y náutico-deportivas: el 5,5 por ciento» «y las que correspondan a empresas industriales o comerciales: el 6,5 por ciento» «Actividades relativas a usos vinculados a la interacción puerto-ciudad: 7,5 por ciento.» «serán 1,5 puntos porcentuales menores que los correspondientes a actividades portuarias» «salvo que su uso impida la utilización de la superficie» -/
def Activity.landRate : Activity → BasisPoints
  | .port => 550
  | .auxiliary => 650
  | .town => 750
  | .shipyard => 400

/-- On the value of works and installations. [RDLEG:2011:2 art. 176] «el 3,5 por ciento del valor de las obras e instalaciones y el 100 por ciento del valor de la depreciación anual asignada» «En el caso de lonjas pesqueras, y otras obras o instalaciones asociadas con la actividad pesquera, el tipo de gravamen aplicable al valor de la obra o instalación será del 0,5 por ciento.» «el 6,5 por ciento del valor de los terrenos, del espacio de agua y de las obras e instalaciones» -/
def Activity.worksRate (a : Activity) (fishing : Bool) : BasisPoints :=
  match a with
  | .port => if fishing then 50 else 350
  | .auxiliary => 650
  | .town => 750
  | .shipyard => 200

/-- Yearly fee before reductions and update. Space above or below the surface pays 2.75 % if the surface stays usable. Materials used up (their whole value) are not modelled.
    [RDLEG:2011:2 art. 176] «el 2,75 por ciento del valor de la base imponible que corresponda a los respectivos terrenos o aguas» [RDLEG:2011:2 art. 173] «la ocupación del dominio público portuario, y del vuelo y subsuelo del mismo, en virtud de una concesión o autorización» [RDLEG:2011:2 art. 174] «el concesionario o el titular de la autorización» -/
def yearlyFee (a : Activity) (fishing : Bool) (land works yearlyDepreciation : NatCents) : NatCents :=
  applyBpsHalfUp land a.landRate + applyBpsHalfUp works (a.worksRate fishing) + yearlyDepreciation
def aerialFee (a : Activity) (land : NatCents) (surfaceBlocked : Bool) : NatCents := applyBpsHalfUp land (if surfaceBlocked then a.landRate else 275)

theorem worked_fee : yearlyFee .port false (euros 1000000) (euros 200000) (euros 10000) = euros 72000 ∧ yearlyFee .auxiliary false (euros 1000000) (euros 200000) (euros 10000) = euros 88000 := by decide

/-- The more the use has to do with the port, the lower the rate. -/
theorem rates_ordered : Activity.shipyard.landRate < Activity.port.landRate ∧ Activity.port.landRate < Activity.auxiliary.landRate ∧ Activity.auxiliary.landRate < Activity.town.landRate := by decide

/-- The fee accrues with the notice of the grant, or when the land is handed over if the start hangs on the end of another concession or of works; it is paid in advance, for a year at most.
    [RDLEG:2011:2 art. 179] «El devengo de la tasa se producirá en el momento de notificación de la resolución de otorgamiento de la concesión o autorización, salvo en los supuestos de concesiones cuyo inicio se vincule a la fecha de extinción de otra concesión» «La tasa será exigible por adelantado y en los plazos que figuren en las cláusulas de la concesión o autorización, que no podrán ser superiores a un año. No obstante,» «Sin perjuicio del cumplimiento de los requisitos establecidos en la normativa tributaria» deferral may be allowed as an exception -/
def accrues (noticeOfGrant : Date) (handover : Option Date) : Date := handover.getD noticeOfGrant

end SpanishLaw.Public.PortConcessions
