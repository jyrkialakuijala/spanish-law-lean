import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Liability of the administration and its officials

When the administration pays for harm without a contract, until when it can be asked, how much, who shares, and when the official pays in the end. Harm
by the courts follows the organic law on the judiciary.

COVERS L:2015:40 32-37
COVERS L:2015:39 65, 67, 81, 91-92
COVERS LO:1985:6 292-296
LEFT OUT L:2015:40 32: compensation that the Council of Ministers fixes for delay of the Constitutional Court
LEFT OUT L:2015:40 36: length of each step in the procedure against the official, and the referral to the criminal courts
LEFT OUT L:2015:39 81: reports in detail; only when the opinion of the Council of State is needed
LEFT OUT L:2015:39 92: which body decides
LEFT OUT LO:1985:6 293: which chamber declares the judicial error
LEFT OUT LO:1985:6 296: how the fault of a judge is established
-/

namespace SpanishLaw.Public.PublicLiability

open SpanishLaw.Core

/-! ## Conditions -/

/-- Harm in the working of a public service. -/
structure Harm where
  /-- Real, measurable in money, and of a person or group. -/
  effective : Bool
  measurable : Bool
  individual : Bool
  causedByService : Finding
  forceMajeure : Bool
  /-- The person has a legal duty to bear it. -/
  dutyToBear : Finding
  /-- Could not be foreseen or avoided with the knowledge of science of the time. -/
  beyondScience : Bool
  deriving DecidableEq, Repr

/-- Whether compensation is due; `none`: something is not yet assessed. Fault is no condition: the normal working of the service is enough.
    The annulment of the act proves nothing by itself: [L:2015:40 art. 32] «La anulación en vía administrativa o por el orden jurisdiccional contencioso administrativo de los actos o disposiciones administrativas no presupone, por sí misma, derecho a la
    indemnización.» The same conditions hold in private-law relations and through a private entity: [L:2015:40 art. 35] «su responsabilidad se exigirá de conformidad con lo previsto en los artículos 32 y siguientes, incluso cuando concurra con sujetos de derecho privado o la responsabilidad se exija
    directamente a la entidad de derecho privado a través de la cual actúe la Administración o a la entidad que cubra su responsabilidad»
    [L:2015:40 art. 32] «Los particulares tendrán derecho a ser indemnizados por las Administraciones Públicas correspondientes, de toda lesión que sufran en cualquiera de sus bienes y derechos, siempre que la lesión sea consecuencia del funcionamiento normal o anormal de los
    servicios públicos salvo en los casos de fuerza mayor o de daños que el particular tenga el deber jurídico de soportar de acuerdo con la Ley.» «En todo caso, el daño alegado habrá de ser efectivo, evaluable
    económicamente e individualizado con relación a una persona o grupo de personas.»
    [L:2015:40 art. 34] «Sólo serán indemnizables las lesiones producidas al particular provenientes de daños que éste no tenga el deber jurídico de soportar de acuerdo con la Ley. No serán indemnizables los daños que se deriven de hechos o circunstancias
    que no se hubiesen podido prever o evitar según el estado de los conocimientos de la ciencia o de la técnica existentes en el momento de producción de aquéllos» -/
def Harm.due (h : Harm) : Option Bool :=
  if !(h.effective && h.measurable && h.individual) || h.forceMajeure || h.beyondScience then some false
  else match h.causedByService, h.dutyToBear with
    | .denied, _ | _, .established => some false
    | .established, .denied => some true
    | _, _ => none

theorem force_majeure_excludes (h : Harm) (k : h.forceMajeure = true) : h.due = some false := by simp [Harm.due, k]

/-- The harm comes from a law. -/
inductive LawHarm where
  /-- A valid law that takes no property. `providesCompensation`: the law itself grants it. -/
  | validLaw (providesCompensation : Bool)
  | unconstitutional
  /-- Against the law of the Union: confers rights, sufficiently serious breach, direct causation. -/
  | againstUnionLaw (confersRights seriousBreach directCause : Bool)
  deriving DecidableEq, Repr

/-- Whether the State answers for the law, the general conditions being met. `lostFinalCase`: a final judgment in any instance rejected the attack on the act that did the harm; `pleaded`: the later declared
    defect had been pleaded there.
    [L:2015:40 art. 32] «cuando así se establezca en los propios actos legislativos y en los términos que en ellos se especifiquen» «procederá su indemnización cuando el particular haya obtenido, en cualquier instancia, sentencia firme desestimatoria de
    un recurso contra la actuación administrativa que ocasionó el daño, siempre que se hubiera alegado la inconstitucionalidad posteriormente declarada» «siempre que se hubiera alegado la infracción del Derecho de la
    Unión Europea posteriormente declarada» «a) La norma ha de tener por objeto conferir derechos a los particulares. b) El incumplimiento ha de estar suficientemente caracterizado. c) Ha de existir una relación de causalidad directa» -/
def LawHarm.stateAnswers (l : LawHarm) (lostFinalCase pleaded : Bool) : Bool :=
  match l with
  | .validLaw p => p
  | .unconstitutional => lostFinalCase && pleaded
  | .againstUnionLaw a b c => lostFinalCase && pleaded && a && b && c

/-- Who paid under an unconstitutional law without going to court, or without pleading the defect, gets nothing by this way. -/
theorem must_have_litigated (l : LawHarm) (a : Bool) (h : l ≠ .validLaw true) : l.stateAnswers false a = false := by
  cases l with
  | validLaw p => cases p <;> first | rfl | exact absurd rfl h
  | unconstitutional => rfl
  | againstUnionLaw => rfl

/-- Whether harm of a given day counts, when the law was declared void by a judgment published on `published`. A judgment that sets another period is not modelled.
    [L:2015:40 art. 34] «serán indemnizables los daños producidos en el plazo de los cinco años anteriores a la fecha de la publicación de la sentencia que declare la inconstitucionalidad de la norma con rango de ley o el carácter de norma contraria al Derecho
    de la Unión Europea, salvo que la sentencia disponga otra cosa» -/
def harmWithinFiveYears (harm published : Date) : Bool := decide (harm ≤ published) && decide (published ≤ harm.addYears 5)

/-! ## Time to claim -/

/-- From what the year runs. -/
inductive ClaimFrom where
  /-- The fact or act, or the day on which its harmful effect showed. -/
  | fact (day : Date)
  /-- Physical or mental harm: cure, or the day the lasting effects were determined. -/
  | bodilyHarm (curedOrDetermined : Option Date)
  /-- Annulment of an act or regulation: notification of the decision or of the final judgment. -/
  | annulment (notified : Date)
  /-- A law declared void: publication of the judgment. -/
  | voidLaw (published : Date)
  deriving DecidableEq, Repr

/-- [L:2015:39 art. 67] «El derecho a reclamar prescribirá al año de producido el hecho o el acto que motive la indemnización o se manifieste su efecto lesivo. En caso de daños de carácter físico o psíquico a las personas, el plazo empezará a computarse desde la
    curación o la determinación del alcance de las secuelas. En los casos en que proceda reconocer derecho a indemnización por anulación en vía administrativa o contencioso-administrativa de un acto o disposición de carácter
    general, el derecho a reclamar prescribirá al año de haberse notificado la resolución administrativa o la sentencia definitiva.» «el derecho a reclamar prescribirá al año de la publicación en el “Boletín Oficial del Estado” o en
    el “Diario Oficial de la Unión Europea”» `none`: the time has not begun. -/
def ClaimFrom.start : ClaimFrom → Option Date
  | .fact d | .annulment d | .voidLaw d => some d
  | .bodilyHarm c => c

/-- Last day to claim. Reading adopted: a limitation of a right, counted from date to date; whether a last day that is a holiday moves, the article does not say. -/
def ClaimFrom.lastDay (c : ClaimFrom) : Option Date := c.start.map (civilExpiry · (.years 1))

/-- As long as the injury is neither cured nor its lasting effects determined, no time runs. -/
theorem no_time_before_cure : ClaimFrom.lastDay (.bodilyHarm none) = none := rfl

/-- A fall on 5 May 2025, cured on 20 September 2025: the claim is open until 20 September 2026; for the broken glasses only until 5 May 2026. -/
theorem fall_case : ClaimFrom.lastDay (.bodilyHarm (some ⟨2025, 9, 20⟩)) = some ⟨2026, 9, 20⟩ ∧ ClaimFrom.lastDay (.fact ⟨2025, 5, 5⟩) = some ⟨2026, 5, 5⟩ := by decide

/-- Whether the administration may still open the procedure itself. [L:2015:39 art. 65] «será necesario que no haya prescrito el derecho a la reclamación del interesado al que se refiere el artículo 67» The persons harmed then have ten working days: «concediéndoles un plazo de diez
    días para que aporten cuantas alegaciones, documentos o información estimen conveniente a su derecho» -/
def mayOpenItself (c : ClaimFrom) (today : Date) : Bool :=
  match c.lastDay with
  | none => true
  | some l => decide (today ≤ l)

/-- Whether the opinion of the Council of State or the regional body is needed. `regional`: another amount in the law of the region.
    [L:2015:39 art. 81] «Cuando las indemnizaciones reclamadas sean de cuantía igual o superior a 50.000 euros o a la que se establezca en la correspondiente legislación autonómica» -/
def opinionNeeded (claimed : NatCents) (regional : Option NatCents) : Bool := decide (regional.getD (euros 50000) ≤ claimed)

theorem opinion_at_the_threshold : opinionNeeded (euros 50000) none = true ∧ opinionNeeded (euros 50000 - 1) none = false := by decide

/-- Day from which the claimant may take the silence as a refusal. [L:2015:39 art. 91] «Transcurridos seis meses desde que se inició el procedimiento sin que haya recaído y se notifique resolución expresa o, en su caso, se haya formalizado el acuerdo, podrá entenderse que
    la resolución es contraria a la indemnización del particular.» -/
def refusedBySilenceAfter (p : Place) (opened : Date) : Date := adminExpiry p opened (.months 6)

/-! ## Amount -/

/-- Compensation in kind or by instalments. [L:2015:40 art. 34] «podrá sustituirse por una compensación en especie o ser abonada mediante pagos periódicos, cuando resulte más adecuado para lograr la reparación debida y convenga al interés público, siempre que exista acuerdo con
    el interesado» -/
def otherFormLawful (betterRepair publicInterest agreedByPerson : Bool) : Bool := betterRepair && publicInterest && agreedByPerson

/-- The amount: value on the day of the harm, brought up to date by the index of competitiveness (*Índice de Garantía de la Competitividad*) to the end of the procedure, and interest for late payment. Index and interest are inputs.
    [L:2015:40 art. 34] «La cuantía de la indemnización se calculará con referencia al día en que la lesión efectivamente se produjo, sin perjuicio de su actualización a la fecha en que se ponga fin al procedimiento de responsabilidad con arreglo al Índice de Garantía de la
    Competitividad, fijado por el Instituto Nacional de Estadística, y de los intereses que procedan por demora en el pago de la indemnización fijada»
    What the insurance or social security pays besides is left alone: «sin perjuicio de las prestaciones asistenciales o económicas que las leyes puedan establecer para estos casos» -/
def amount (valueOnDayOfHarm : NatCents) (indexBps : BasisPoints) (lateInterest : NatCents) : NatCents :=
  valueOnDayOfHarm + applyBpsFloor valueOnDayOfHarm indexBps + lateInterest

theorem amount_at_least_value (v i : Nat) (b : BasisPoints) : v ≤ amount v b i :=
  Nat.le_trans (Nat.le_add_right v _) (Nat.le_add_right _ i)

/-! ## Several who answer -/

/-- How several administrations answer. -/
inductive Concurrence where
  /-- They act together by a common arrangement. -/
  | jointArrangement
  /-- Otherwise; `sharesKnown`: the part of each can be determined. -/
  | other (sharesKnown : Bool)
  deriving DecidableEq, Repr

/-- Whether the person may ask the whole from any of them.
    [L:2015:40 art. 33] «las Administraciones intervinientes responderán frente al particular, en todo caso, de forma solidaria» «la responsabilidad se fijará para cada Administración atendiendo a los criterios de competencia, interés público tutelado e intensidad de la intervención. La
    responsabilidad será solidaria cuando no sea posible dicha determinación.» -/
def Concurrence.jointAndSeveral : Concurrence → Bool
  | .jointArrangement => true
  | .other known => !known

/-- An internal sharing clause between the administrations does not bind the person harmed. [L:2015:40 art. 33] «El instrumento jurídico regulador de la actuación conjunta podrá determinar la distribución de la responsabilidad entre las diferentes Administraciones públicas.» -/
def claimableFromEach (c : Concurrence) (total internalShare : NatCents) : NatCents := if c.jointAndSeveral then total else internalShare

theorem internal_clause_is_internal (t a b : NatCents) : claimableFromEach .jointArrangement t a = claimableFromEach .jointArrangement t b := rfl

/-- Harm by a contractor to third persons: whether this procedure against the administration serves. The rest is in `Public/ProcurementPerformance.lean`.
    [L:2015:40 art. 32] «cuando sean consecuencia de una orden inmediata y directa de la Administración o de los vicios del proyecto elaborado por ella misma sin perjuicio de las especialidades que, en su caso establezca el Real Decreto Legislativo 3/2011» -/
def administrationForContractor (directOrder defectOfOwnProject : Bool) : Bool := directOrder || defectOfOwnProject

/-- Acts named in the matter of public contracts. -/
inductive ContractAct where
  | rdleg3of2011 | law9of2017
  deriving DecidableEq, Repr

/-- Whether the act is in force on a day. The repeal has effect from 9 March 2018, the entry into force of the later law.
    [L:2017:9 art. dd-unica] «Queda derogado el texto refundido de la Ley de Contratos del Sector Público aprobado por Real Decreto Legislativo 3/2011 de 14 de noviembre» -/
def ContractAct.inForce (a : ContractAct) (d : Date) : Bool :=
  match a with
  | .rdleg3of2011 => decide (d < ⟨2018, 3, 9⟩)
  | .law9of2017 => decide ((⟨2018, 3, 9⟩ : Date) ≤ d)

/-- FINDING: art. 32.9 still reserves the special rules of Real Decreto Legislativo 3/2011 for harm in the performance of contracts, an act repealed since 9 March 2018. -/
theorem reserved_act_is_dead : ContractAct.inForce .rdleg3of2011 ⟨2026, 12, 29⟩ = false ∧ ContractAct.inForce .law9of2017 ⟨2026, 12, 29⟩ = true := by decide

/-! ## The official -/

/-- Whom the person harmed can sue, criminal liability aside. [L:2015:40 art. 36] «los particulares exigirán directamente a la Administración Pública correspondiente las indemnizaciones por los daños y perjuicios causados por las autoridades y personal a su servicio» -/
inductive Defendant where
  | administration | official
  deriving DecidableEq, Repr

def Defendant.possible : Defendant → Bool
  | .administration => true
  | .official => false

/-- Whether the administration must turn against its official. `paid`: it has compensated the person; `ownHarm`: the harm is to its own property.
    [L:2015:40 art. 36] «cuando hubiere indemnizado a los lesionados, exigirá de oficio en vía administrativa de sus autoridades y demás personal a su servicio la responsabilidad en que hubieran incurrido por dolo, o culpa o negligencia graves, previa instrucción del correspondiente
    procedimiento» «por los daños y perjuicios causados en sus bienes o derechos cuando hubiera concurrido dolo, o culpa o negligencia graves» -/
def recourse (paid ownHarm : Bool) (f : Fault) : Bool := (paid || ownHarm) && f.atLeastGross

/-- Slight negligence of the official costs the official nothing, though the administration pays in full. -/
theorem slight_fault_stays_with_the_administration (p o : Bool) : recourse p o .slight = false := by cases p <;> cases o <;> rfl

/-- Whether criminal proceedings against the official stop the claim. [L:2015:40 art. 37] «no suspenderá los procedimientos de reconocimiento de responsabilidad patrimonial que se instruyan, salvo que la determinación de los hechos en el orden jurisdiccional penal sea necesaria para la fijación
    de la responsabilidad patrimonial» -/
def criminalCaseStops (factsNeeded : Bool) : Bool := factsNeeded

/-! ## Courts -/

/-- Harm by the administration of justice.
    [L:2015:40 art. 32] «La responsabilidad patrimonial del Estado por el funcionamiento de la Administración de Justicia se regirá por la Ley Orgánica 6/1985, de 1 de julio, del Poder Judicial.» -/
inductive JudicialHarm where
  /-- `declared`: a court has recognised the error. -/
  | error (declared : Bool)
  | malfunction
  /-- Pre-trial detention that ended in an acquittal or a final dismissal, with harm. -/
  | detention
  deriving DecidableEq, Repr

/-- Whether the State pays. `ownFault`: the conduct of the person harmed, intended or negligent, was the cause.
    [LO:1985:6 art. 292] «Los daños causados en cualesquiera bienes o derechos por error judicial, así como los que sean consecuencia del funcionamiento anormal de la Administración de Justicia, darán a todos los perjudicados derecho a una indemnización a cargo del estado, salvo en
    los casos de fuerza mayor» «La mera revocación o anulación de las resoluciones judiciales no presupone por sí sola derecho a indemnización.»
    [LO:1985:6 art. 293] «La reclamación de indemnización por causa de error deberá ir precedida de una decisión judicial que expresamente lo reconozca.»
    [LO:1985:6 art. 294] «Tendrán derecho a indemnización quienes, después de haber sufrido prisión preventiva, sean absueltos» «haya sido dictado auto de sobreseimiento libre, siempre que se le hayan irrogado perjuicios» The words that limited this to a fact that did not
    exist were annulled by the Constitutional Court (judgment 85/2019).
    [LO:1985:6 art. 295] «En ningún caso habrá lugar a la indemnización cuando el error judicial o el anormal funcionamiento de los servicios tuviera por causa la conducta dolosa o culposa del perjudicado.»
    For detention art. 295 names only error and malfunction: `ownFault` is not applied to it. -/
def JudicialHarm.due (j : JudicialHarm) (forceMajeure ownFault : Bool) : Bool :=
  match j with
  | .error declared => declared && !forceMajeure && !ownFault
  | .malfunction => !forceMajeure && !ownFault
  | .detention => true

theorem no_claim_for_undeclared_error (a b : Bool) : JudicialHarm.due (.error false) a b = false := by cases a <;> cases b <;> rfl

/-- Last days: to ask for the declaration of the error, and to claim the money. [LO:1985:6 art. 293] «deberá instarse inexcusablemente en el plazo de tres meses, a partir del día en que pudo ejercitarse» «El derecho a reclamar la indemnización prescribirá al año, a partir del día en que pudo ejercitarse.» -/
def errorDeclarationBy (possibleFrom : Date) : Date := possibleFrom.addMonths 3
def moneyClaimBy (possibleFrom : Date) : Date := possibleFrom.addYears 1

/-- A judge is never sued by the person harmed; the State may turn against the judge for intent or gross fault. [LO:1985:6 art. 296] «sin que, en ningún caso, puedan los perjudicados dirigirse directamente contra aquéllos» «Si los daños y perjuicios provinieren de dolo o culpa grave del Juez o Magistrado, la
    Administración General del Estado, una vez satisfecha la indemnización al perjudicado, podrá exigir, por vía administrativa» «el reembolso de lo pagado sin perjuicio de la responsabilidad disciplinaria» -/
def recourseAgainstJudge (paid : Bool) (f : Fault) : Bool := paid && f.atLeastGross

/-- The administration must turn against its official, against a judge it may; the threshold of fault is the same. -/
theorem same_threshold (p : Bool) (f : Fault) : recourseAgainstJudge p f = recourse p false f := by cases p <;> rfl

end SpanishLaw.Public.PublicLiability
