import SpanishLaw.Core.Months

/-!
# Equality plans and planned measures for LGTBI persons

Which firm must have a plan, by when, how long it lives: Organic Act 3/2007 with Real Decreto 901/2020, and Act 4/2023 with Real Decreto 1026/2024. Sanctions are in `LabourSanctions`.

COVERS LO:2007:3 45-47, 49, dt-12
COVERS RD:2020:901 1-12, dt-unica
COVERS L:2023:4 15
COVERS RD:2024:1026 1-9
LEFT OUT LO:2007:3 45-47, 49: contents, access of the staff, public support
LEFT OUT RD:2020:901 1, 2, 5, 6, 7, 10, 12: who sits on the committee, how the firm is examined, groups of firms
LEFT OUT RD:2020:901 11: registers of the autonomous communities, statistical sheet
LEFT OUT RD:2020:901 3, 4, 9: time limits set by the authority in place of a sanction, and reviews
LEFT OUT RD:2024:1026 1, 4, 6-9: who negotiates, contents
LEFT OUT RDLEG:2015:2 85: other contents of collective agreements
-/

namespace SpanishLaw.Labour.EqualityPlans

open SpanishLaw.Core

/-! ## Counting -/

structure Staff where
  /-- everybody with a contract, also part-time, seasonal and temporary, and those lent by an agency -/
  persons : Nat
  /-- days worked by each temporary contract that ended in the last six months -/
  endedContracts : List Nat

/-- [RD:2020:901 art. 3] «cualquiera que sea el número de centros de trabajo de aquella y cualquiera que sea la forma de contratación laboral, incluidas las personas con contratos fijos discontinuos, con contratos de duración determinada y personas
    con contratos de puesta a disposición» «cada persona con contrato a tiempo parcial se computará, con independencia del número de horas de trabajo, como una persona más» «habiendo estado vigentes en la empresa durante los seis meses anteriores, se
    hayan extinguido en el momento de efectuar el cómputo. En este caso, cada cien días trabajados o fracción se computará como una persona trabajadora más.» Reading adopted: the days of all ended contracts are added up. -/
def Staff.count (s : Staff) : Nat := s.persons + (s.endedContracts.sum + 99) / 100

/-- Rounding each ended contract up by itself would never count less than rounding the sum: the reading adopted is the one that favours the firm. -/
theorem rounding_each_counts_more (a b : Nat) : (a + b + 99) / 100 ≤ (a + 99) / 100 + (b + 99) / 100 := by omega

/-! ## Who must -/

/-- [LO:2007:3 art. 45] «En el caso de las empresas de cincuenta o más trabajadores, las medidas de igualdad a que se refiere el apartado anterior deberán dirigirse a la elaboración y aplicación de un plan de igualdad» «cuando así se establezca en el
    convenio colectivo que sea aplicable» «cuando la autoridad laboral hubiera acordado en un procedimiento sancionador la sustitución de las sanciones accesorias por la elaboración y aplicación de dicho plan» «La elaboración e implantación de planes de
    igualdad será voluntaria para las demás empresas» -/
def planNeeded (s : Staff) (byAgreement byAuthority : Bool) : Bool := decide (50 ≤ s.count) || byAgreement || byAuthority

/-- Planned measures for LGTBI persons, with a protocol against harassment.
    [L:2023:4 art. 15] «Las empresas de más de cincuenta personas trabajadoras deberán contar» «con un conjunto planificado de medidas y recursos para alcanzar la igualdad real y efectiva de las personas LGTBI, que incluya un protocolo de actuación para la
    atención del acoso o la violencia contra las personas LGTBI»
    [RD:2024:1026 art. 2] «La negociación de las medidas planificadas será voluntaria en las empresas de cincuenta o menos personas trabajadoras.»
    [RD:2024:1026 art. 3] «cada cien días trabajados o fracción se computará como una persona trabajadora más» -/
def lgtbiMeasuresNeeded (s : Staff) : Bool := decide (50 < s.count)

/-- A firm of exactly fifty needs an equality plan but no LGTBI measures. -/
theorem fifty_exactly (s : Staff) : (planNeeded s false false = true ∧ lgtbiMeasuresNeeded s = false) ↔ s.count = 50 := by
  simp [planNeeded, lgtbiMeasuresNeeded]; omega

/-- The duty to negotiate plans as the Workers' Statute words it.
    [RDLEG:2015:2 art. 85] «se articulará el deber de negociar planes de igualdad en las empresas de más de doscientos cincuenta trabajadores» -/
def dutyInWorkersStatute (workers : Nat) : Bool := decide (250 < workers)

/-- FINDING: the Workers' Statute was not brought into line when the threshold went down to fifty: firms from 50 to 250 have the duty to negotiate a plan by one act and not by the other, though article 85.1 of the Statute itself refers to the plans of the Organic Act. -/
theorem two_thresholds (n : Nat) : (planNeeded ⟨n, []⟩ false false = true ∧ dutyInWorkersStatute n = false) ↔ 50 ≤ n ∧ n ≤ 250 := by
  simp [planNeeded, dutyInWorkersStatute, Staff.count]

/-- When the threshold of fifty reached the smaller firms: size, and the last day to have the plan approved, counted from the publication of Real Decreto-ley 6/2019 on 7 March 2019. The times are all over. Above 250 there was no time of grace.
    [LO:2007:3 art. dt-12] «Las empresas de más de ciento cincuenta personas trabajadoras y hasta doscientas cincuenta personas trabajadoras contarán con un periodo de un año para la aprobación de los planes de igualdad.» «Las empresas de más de cien y hasta ciento cincuenta personas trabajadoras, dispondrán de un periodo de dos años»
    «Las empresas de cincuenta a cien personas trabajadoras dispondrán de un periodo de tres años» «se computarán desde la publicación del Real Decreto-ley 6/2019» -/
def graceUntil (workers : Nat) : Option Date :=
  let published : Date := ⟨2019, 3, 7⟩
  if 250 < workers then none else if 150 < workers then some (published.addYears 1)
  else if 100 < workers then some (published.addYears 2) else if 50 ≤ workers then some (published.addYears 3) else none

/-- Plans older than the decree had to be adapted at the review and at the latest twelve months after 14 January 2021.
    [RD:2020:901 art. dt-unica] «deberán adaptarse en el plazo previsto para su revisión y, en todo caso, en un plazo máximo de doce meses contados a partir de la entrada en vigor de este real decreto» -/
def oldPlansAdaptedBy : Date := (Date.mk 2021 1 14).addMonths 12

/-- Once the committee sits, the duty outlives a fall below fifty: until the plan ends, or four years.
    [RD:2020:901 art. 3] «Esta obligación se mantendrá aun cuando el número de personas trabajadoras se sitúe por debajo de cincuenta, una vez constituida la comisión negociadora y hasta que concluya el periodo de vigencia del plan acordado en el mismo, o en su
    caso, durante cuatro años.» -/
def dutyStays (countNow : Nat) (committeeFormed : Option Date) (planEnds : Option Date) (today : Date) : Bool :=
  decide (50 ≤ countNow) || match committeeFormed, planEnds with
    | none, _ => false
    | some _, some e => decide (today ≤ e)
    | some c, none => decide (today ≤ c.addYears 4)

theorem shrinking_before_the_committee_frees (n : Nat) (h : n < 50) (e : Option Date) (t : Date) : dutyStays n none e t = false := by
  simp [dutyStays]; omega

/-- The same for LGTBI measures: the count of the day the committee was formed stays until the measures end. The text names no other end: `none` if no end was agreed.
    [RD:2024:1026 art. 3] «se mantendrá inalterado hasta que concluya el período de vigencia de las medidas planificadas, aun cuando el número de personas trabajadoras se sitúe por debajo de cincuenta y uno» -/
def lgtbiDutyStays (countNow : Nat) (committeeFormed : Bool) (measuresEnd : Option Date) (today : Date) : Option Bool :=
  if 50 < countNow then some true else if !committeeFormed then some false else measuresEnd.map fun e => decide (today ≤ e)

/-! ## By when -/

/-- Days of the count, at least.
    [RD:2020:901 art. 3] «al menos, el último día de los meses de junio y diciembre de cada año» -/
def countDay (d : Date) : Bool := (d.month = 6 && d.day = 30) || (d.month = 12 && d.day = 31)

/-- [RD:2020:901 art. 4] «mediante la constitución de la comisión negociadora, dentro del plazo máximo de los tres meses siguientes al momento en que hubiesen alcanzado las personas de plantilla que lo hacen obligatorio» -/
def committeeDue (reached : Date) : Date := reached.addMonths 3

/-- A firm bound only by its collective agreement: the time the agreement gives, or else three months from its publication.
    [RD:2020:901 art. 4] «dentro del plazo establecido en el convenio colectivo, o, en su defecto, dentro de los tres meses posteriores a la publicación del mismo» -/
def committeeDueByAgreement (timeInAgreement : Option Date) (published : Date) : Date := timeInAgreement.getD (published.addMonths 3)

/-- [RD:2020:901 art. 4] «deberán tener negociado, aprobado y presentada la solicitud de registro de su plan de igualdad en el plazo máximo de un año a contar desde el día siguiente a la fecha en que finalice el plazo previsto para iniciar el procedimiento de
    negociación» Reading adopted: a year counted from date to date from the last day of the three months. -/
def planDue (reached : Date) : Date := (committeeDue reached).addYears 1

/-- A committee formed early or late does not move the end. -/
theorem starting_late_does_not_help (reached _formed : Date) : planDue reached = (reached.addMonths 3).addYears 1 := rfl

/-- Life of a plan.
    [RD:2020:901 art. 9] «no podrá ser superior a cuatro años» -/
def planEnds (start : Date) (agreed : Date) : Date := Date.min agreed (start.addYears 4)

/-- When a plan must be revised.
    [RD:2020:901 art. 9] «En los supuestos de fusión, absorción, transmisión o modificación del estatus jurídico de la empresa.» «modifique de manera sustancial la plantilla de la empresa, sus métodos de trabajo, organización o sistemas retributivos, incluidas las
    inaplicaciones de convenio y las modificaciones sustanciales de condiciones de trabajo» «Cuando una resolución judicial condene a la empresa por discriminación directa o indirecta por razón de sexo» «como resultado de la actuación de la Inspección» «se realizará al
    menos una evaluación intermedia y otra final» -/
inductive Event where
  | merger | bigChangeOfStaffOrPay | agreementSetAside | courtFoundDiscrimination | inspectorFoundItWanting | evaluationAsksIt | newManager
  deriving DecidableEq, Repr
def Event.revisionNeeded : Event → Bool
  | .newManager => false
  | _ => true

/-- Why a firm has a plan. -/
inductive Basis where
  | size | collectiveAgreement | authority | voluntary
  deriving DecidableEq, Repr

/-- A plan that is due is valid only if agreed by the firm and the majority of the workers' side; the employer cannot impose it. A voluntary plan needs only that the representatives were heard (`consulted`). A plan in place of a sanction follows the terms of that decision, after negotiation or, as the case may be, consultation: `none` without agreement. Reading adopted
    for a plan due by collective agreement: the decree applies, as the agreement did not say otherwise.
    [LO:2007:3 art. 45] «será voluntaria para las demás empresas, previa consulta a la representación legal de los trabajadores y trabajadoras»
    [RD:2020:901 art. 2] «previa consulta o negociación con la representación legal»
    [RD:2020:901 art. 5] «requerirá la conformidad de la empresa y de la mayoría de la representación de las personas trabajadoras que componen la comisión» «esta comisión sindical estará válidamente integrada por aquella organización u organizaciones que respondan a la
    convocatoria de la empresa en el plazo de diez días» -/
def planAgreed (employer : Bool) (workersSideYes workersSide : Nat) : Bool := employer && decide (workersSide < 2 * workersSideYes)
def Basis.planValid (b : Basis) (agreed consulted : Bool) : Option Bool :=
  if agreed then some true else match b with
    | .voluntary => some consulted
    | .authority => none
    | _ => some false

/-- What a plan must contain at the least; it must also be registered, whether due or voluntary, agreed or not.
    [RD:2020:901 art. 8] «Determinación de las partes que los conciertan.» «Ámbito personal, territorial y temporal.» «Informe del diagnóstico de situación de la empresa» «Resultados de la auditoría retributiva, así como su vigencia y periodicidad» «Definición de objetivos cualitativos y cuantitativos» «Descripción de medidas concretas, plazo de ejecución
    y priorización de las mismas» «Identificación de los medios y recursos» «Calendario de actuaciones» «Sistema de seguimiento, evaluación y revisión periódica.» «Composición y funcionamiento de la comisión u órgano paritario» «Procedimiento de modificación, incluido el procedimiento para solventar las posibles discrepancias»
    [RD:2020:901 art. 11] «serán objeto de inscripción obligatoria en registro público, cualquiera que sea su origen o naturaleza, obligatoria o voluntaria, y hayan sido o no adoptados por acuerdo entre las partes» -/
inductive Content where
  | parties | scope | diagnosis | payAudit | objectives | measuresWithTimesAndIndicators | means | calendar | followUpSystem | followUpCommittee | amendmentAndDisputes
  deriving DecidableEq, Repr
def Content.all : List Content :=
  [.parties, .scope, .diagnosis, .payAudit, .objectives, .measuresWithTimesAndIndicators, .means, .calendar, .followUpSystem, .followUpCommittee, .amendmentAndDisputes]
def missingContent (has : List Content) : List Content := Content.all.filter fun c => !has.contains c
def planInOrder (valid registered : Bool) (has : List Content) : Bool := valid && registered && (missingContent has).isEmpty

/-- What the diagnosis must look at; the same list in the Organic Act and in the decree.
    [LO:2007:3 art. 46] «Proceso de selección y contratación.» «Clasificación profesional.» «Formación.» «Promoción profesional.» «Condiciones de trabajo, incluida la auditoría salarial entre mujeres y hombres.» «Ejercicio corresponsable de los derechos de la vida personal, familiar y laboral.» «Infrarrepresentación femenina.» «Retribuciones.» «Prevención del acoso
    sexual y por razón de sexo.» -/
inductive Topic where
  | hiring | classification | training | promotion | workingConditions | careRights | womenUnderrepresented | pay | harassmentPrevention
  deriving DecidableEq, Repr
def missingTopics (examined : List Topic) : List Topic :=
  [Topic.hiring, .classification, .training, .promotion, .workingConditions, .careRights, .womenUnderrepresented, .pay, .harassmentPrevention].filter fun t => !examined.contains t

/-- For LGTBI measures, no union answering in ten working days and ten more, the firm may decide alone.
    [RD:2024:1026 art. 6] «en el plazo de diez días hábiles, ampliables en otros diez días hábiles si ninguna respondiera en el primer periodo. En caso de que no se obtuviera respuesta en ese nuevo plazo, la empresa podrá proceder unilateralmente a la determinación de las
    medidas planificadas» -/
inductive Instrument where
  | equalityPlan | lgtbiMeasures
  deriving DecidableEq, Repr
def Instrument.employerMayDecideAlone (noUnionAnsweredTwice : Bool) : Instrument → Bool
  | .equalityPlan => false
  | .lgtbiMeasures => noUnionAnsweredTwice

/-- FINDING: where there are no representatives and no union answers, the firm can comply with the LGTBI decree but not, by the text, with the duty to have an equality plan: a plan that is due needs the agreement of a side that does not exist. Article 11 takes plans for registration whether or not they were agreed, but no
    article says when one that is due may do without.
    [RD:2020:901 art. 11] «hayan sido o no adoptados por acuerdo entre las partes» -/
theorem silence_blocks_the_plan : Instrument.lgtbiMeasures.employerMayDecideAlone true = true ∧ Instrument.equalityPlan.employerMayDecideAlone true = false := by decide

/-- Committee for LGTBI measures: three months from reaching the size (or from 10 October 2024), six without agreement and without representatives. The six months are stated only from the entry into force; for a firm that grew later without either, `none`.
    [RD:2024:1026 art. 5] «dentro del plazo máximo de los tres meses siguientes a la entrada en vigor de este real decreto» «el plazo anterior empezará a contarse desde el momento en que alcancen el número de personas trabajadoras indicado en el artículo 2» «el plazo máximo
    para la constitución de la comisión negociadora será de seis meses contados desde la entrada en vigor de este real decreto» -/
def lgtbiCommitteeDue (reached : Date) (agreementOrRepresentatives : Bool) : Option Date :=
  let entry : Date := ⟨2024, 10, 10⟩
  if agreementOrRepresentatives then some ((Date.max reached entry).addMonths 3)
  else if reached ≤ entry then some (entry.addMonths 6) else none

/-- Without result after three months the measures of the decree itself apply.
    [RD:2024:1026 art. 5] «Transcurridos tres meses desde el inicio del procedimiento de negociación de las medidas planificadas al que se hace referencia en los dos apartados anteriores, sin que se haya alcanzado un acuerdo sobre las mismas o en el supuesto de que el convenio
    colectivo de aplicación no incluya las medidas planificadas, las empresas obligadas a negociar las medidas planificadas aplicarán el conjunto de medidas establecidas en este real decreto.» -/
def decreeMeasuresApply (negotiationBegan today : Date) (agreed : Bool) : Bool := !agreed && decide (negotiationBegan.addMonths 3 < today)

/-- A general protocol on harassment is enough if it covers LGTBI persons.
    [RD:2024:1026 art. 8] «Esta obligación podrá entenderse cumplida cuando la empresa cuente con un protocolo general frente al acoso y violencia que prevea medidas para las personas LGTBI o bien lo amplíe específicamente para incluirlas.» -/
def protocolEnough (ownProtocol generalProtocol coversLgtbi : Bool) : Bool := ownProtocol || (generalProtocol && coversLgtbi)

/-! ## Worked cases -/

/-- 48 persons, part-timers included, and two temporary contracts that ended after 90 and 30 days: 48 + 2 = 50. -/
example : planNeeded ⟨48, [90, 30]⟩ false false = true ∧ lgtbiMeasuresNeeded ⟨48, [90, 30]⟩ = false := by decide
example : Basis.size.planValid false true = some false ∧ Basis.voluntary.planValid false true = some true := by decide
example : missingContent (Content.all.filter (· ≠ .payAudit)) = [.payAudit] := by decide
example : graceUntil 50 = some ⟨2022, 3, 7⟩ ∧ oldPlansAdaptedBy = ⟨2022, 1, 14⟩ := by decide
example : committeeDue ⟨2025, 11, 30⟩ = ⟨2026, 2, 28⟩ ∧ planDue ⟨2025, 11, 30⟩ = ⟨2027, 2, 28⟩ := by decide
example : planEnds ⟨2024, 5, 1⟩ ⟨2030, 1, 1⟩ = ⟨2028, 5, 1⟩ := by decide
example : lgtbiCommitteeDue ⟨2020, 1, 1⟩ true = some ⟨2025, 1, 10⟩ ∧ lgtbiCommitteeDue ⟨2020, 1, 1⟩ false = some ⟨2025, 4, 10⟩ := by decide

end SpanishLaw.Labour.EqualityPlans
