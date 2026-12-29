import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Labour courts: claim, proof, appeal and costs

Act 36/2011. The twenty days, working days and the application for conciliation are in `Limitation`; what a judgment says of a dismissal in `Dismissal`; enforcement in `LabourEnforcement`.

COVERS L:2011:36 21, 43, 63, 66, 67, 69-71, 75, 81, 83, 96, 97, 101, 105, 114, 125, 126, 139, 179, 181, 183, 184, 191, 192, 194, 195, 208, 209, 218-220, 223, 229, 230, 235
LEFT OUT L:2011:36 21, 63, 69, 75, 81, 83, 97, 126: form of the acts, officials, time limits inside the court
LEFT OUT L:2011:36 43, 114: days that the judge declares working days, preparatory and protective acts, order of the hearing
LEFT OUT L:2011:36 70, 71, 101: inactivity of the administration, bodies that collaborate, objections of the wage guarantee fund
LEFT OUT L:2011:36 125, 139, 179, 181, 183, 184: other parties, joined claims for damages, contents of the claim
LEFT OUT L:2011:36 191, 192, 195, 209, 219, 223: orders, insolvency courts, essential faults of procedure, criteria of the Supreme Court
LEFT OUT L:2011:36 229, 230, 235: joint debtors, social security capital, settlement during the appeal
-/

namespace SpanishLaw.Labour.LabourProcedure

open SpanishLaw.Core

/-! ## Kinds of claim -/

inductive Matter where
  | dismissal
  /-- Arts. 50, 51 and 52 of the Statute: breach by the employer, collective and objective dismissal. -/
  | endUnderArts50To52
  | transfer | substantialChange | suspensionOrShortTime | careRights | medicalDischarge | holidays | elections
  | collectiveDispute | collectiveAgreementChallenged | fundamentalRights
  | sanction | unionStatutes | professionalGroup | wages | socialSecurityBenefit | other
  deriving DecidableEq, Repr

/-- Whether August and the days from 24 December to 6 January count, at first instance, on appeal and in enforcement (the `urgent` matters of the functions below). Saturdays, Sundays and holidays never do. A claim from the rights of victims of gender violence always runs through August.
    [L:2011:36 art. 43] «Los días del mes de agosto y los días que median entre el 24 de diciembre y el 6 de enero del año siguiente, ambos inclusive, serán inhábiles, salvo en las modalidades procesales de despido, extinción del contrato de trabajo de los artículos 50, 51 y 52 del texto refundido de la Ley del Estatuto de los Trabajadores, movilidad geográfica,
    modificación sustancial de las condiciones de trabajo, suspensión del contrato y reducción de jornada por causas económicas, técnicas, organizativas o de producción o derivadas de fuerza mayor, derechos de conciliación de la vida personal, familiar y laboral del artículo 139, impugnación de altas médicas, vacaciones, materia electoral, conflictos colectivos, impugnación de
    convenios colectivos y tutela de derechos fundamentales y libertades públicas, tanto en el proceso declarativo como en trámite de recurso o de ejecución.» «Serán hábiles el mes de agosto y los días que median entre el 24 de diciembre y el 6 de enero del año siguiente, ambos inclusive, para el ejercicio de las acciones laborales derivadas de los derechos
    establecidos en la Ley Orgánica 1/2004» -/
def Matter.augustCounts (genderViolenceRights : Bool) (m : Matter) : Bool := genderViolenceRights || match m with
  | .sanction | .unionStatutes | .professionalGroup | .wages | .socialSecurityBenefit | .other => false
  | _ => true

/-- A sanction is challenged within the twenty days of a dismissal, but the list of art. 43 does not name sanctions: August is left out.
    [L:2011:36 art. 114] «mediante demanda, que habrá de ser presentada dentro del plazo señalado en el artículo 103» -/
def challengeSanctionBy (p : Place) (notified : Date) : Date := courtDaysExpiry p (Matter.sanction.augustCounts false) notified 20

/-- Dismissal and sanction, both of 23 July 2027. -/
example : courtDaysExpiry .plain (Matter.dismissal.augustCounts false) ⟨2027, 7, 23⟩ 20 = ⟨2027, 8, 20⟩ ∧ challengeSanctionBy .plain ⟨2027, 7, 23⟩ = ⟨2027, 9, 21⟩ := by decide +kernel

/-! ## Before the claim -/

/-- Who failed to come to the conciliation without good reason, and what follows.
    [L:2011:36 art. 66] «no compareciese el solicitante ni alegase justa causa, se tendrá por no presentada la papeleta de conciliación o la solicitud de mediación, archivándose todo lo actuado» «se tendrá la conciliación o la mediación por intentada sin efecto, y el juez o tribunal impondrán las costas del proceso a la parte que no
    hubiere comparecido sin causa justificada, incluidos honorarios, hasta el límite de seiscientos euros, del letrado o graduado social colegiado de la parte contraria que hubieren intervenido, si la sentencia que en su día dicte coincidiera esencialmente con la pretensión contenida en la papeleta» -/
inductive Absent where
  | nobody | applicant | otherSide
  deriving DecidableEq, Repr

/-- Whether the attempt counts, so that the claim can go on and the time was stopped. -/
def attemptCounts : Absent → Bool
  | .applicant => false
  | _ => true

/-- Fees of the claimant's lawyer that the absent respondent pays. -/
def feesForAbsence (a : Absent) (judgmentEssentiallyAsAsked : Bool) (fees : NatCents) : NatCents :=
  if a = .otherSide ∧ judgmentEssentiallyAsAsked then min fees (euros 600) else 0

theorem fees_capped (a : Absent) (b : Bool) (f : NatCents) : feesForAbsence a b f ≤ euros 600 := by
  unfold feesForAbsence; split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- An agreement reached can be attacked for thirty working days, Saturdays left out: by the parties from the agreement, by third parties whom it harms from when they could know of it.
    [L:2011:36 art. 67] «La acción caducará a los treinta días hábiles, excluidos los sábados, domingos y festivos, siguientes a aquel en que se adoptó el acuerdo. Para los posibles perjudicados el plazo contará desde que lo pudieran haber conocido.» Reading adopted: August is left out, as art. 43 does not name this claim. -/
def attackAgreementBy (p : Place) (agreedOrKnowable : Date) : Date := courtDaysExpiry p false agreedOrKnowable 30

/-- On what ground: the parties only for what makes a contract void, third parties for illegality or harm.
    [L:2011:36 art. 67] «mediante el ejercicio por las partes de la acción de nulidad por las causas que invalidan los contratos o por los posibles perjudicados con fundamento en su ilegalidad o lesividad» -/
def agreementCanBeAttacked (isParty contractInvalid illegalOrHarmful : Bool) : Bool := if isParty then contractInvalid else illegalOrHarmful

/-- Claim filed without proof of the conciliation: fifteen days to bring it, or the case is closed.
    [L:2011:36 art. 81] «ha de acreditar la celebración o el intento del expresado acto en el plazo de quince días, contados a partir del día siguiente a la recepción de la notificación, con apercibimiento de archivo de las actuaciones en caso contrario» -/
def proveAttemptBy (p : Place) (urgent : Bool) (notified : Date) : Date := courtDaysExpiry p urgent notified 15

inductive Instance where
  | first | regionalAppeal | supremeCourt
  deriving DecidableEq, Repr
inductive Defender where
  | self | socialGraduate | advocate
  deriving DecidableEq, Repr

/-- Lawyer: a choice at first instance, a duty on appeal; before the Supreme Court only an advocate will do.
    [L:2011:36 art. 21] «tendrá carácter facultativo en la instancia» «los litigantes habrán de estar defendidos por abogado o representados técnicamente por graduado social colegiado» «será preceptiva la defensa de abogado» -/
def Instance.accepts : Instance → Defender → Bool
  | .first, _ => true
  | .regionalAppeal, .self => false
  | .regionalAppeal, _ => true
  | .supremeCourt, d => d = .advocate

theorem advocate_always_enough (i : Instance) : i.accepts .advocate = true := by cases i <;> rfl

/-- Claimant absent from the hearing without good reason: the claim is taken as withdrawn. The respondent's absence stops nothing.
    [L:2011:36 art. 83] «le tendrán por desistido de su demanda» «no impedirá la celebración de los actos de conciliación y juicio» -/
def hearingGoesOn (claimantCame : Bool) (_respondentCame : Bool) : Bool := claimantCame

/-! ## Against a public body and in social security -/

/-- Public employer: dismissal, transfer and the like, twenty working days from the act itself or its notice; else two months from the end of the administrative way.
    [L:2011:36 art. 69] «el interesado podrá formalizar la demanda en el plazo de dos meses» «En las acciones derivadas de despido y demás acciones sujetas a plazo de caducidad, el plazo de interposición de la demanda será de veinte días hábiles o el especial que sea aplicable, contados a partir del día siguiente a aquél en que se
    hubiera producido el acto o la notificación de la resolución impugnada» `augustCounts`: see `Matter.augustCounts`. Not modelled: a special time limit («o el especial que sea aplicable»), and a notice that does not tell of the appeals, which starts no time: «mantendrán suspendidos los plazos de caducidad e interrumpidos los de prescripción». -/
def sueAdministrationBy (p : Place) (subjectToForfeiture augustCounts : Bool) (from_ : Date) : Date :=
  if subjectToForfeiture then courtDaysExpiry p augustCounts from_ 20 else courtExpiry p augustCounts from_ (.months 2)

/-- Fundamental rights against an act of a public body: no administrative way first, but only twenty days.
    [L:2011:36 art. 70] «No será necesario agotar la vía administrativa para interponer demanda de tutela de derechos fundamentales y libertades públicas» «el plazo para la interposición de la demanda será de veinte días desde el día siguiente a la notificación del acto» -/
def fundamentalRightsAgainstAdministrationBy (p : Place) (notified : Date) : Date := courtDaysExpiry p true notified 20

/-- Benefits: first a claim to the managing body, then the court. A medical discharge has shorter times, and none of this first step if it came from the social security body when the 365 days were used up. Reading adopted: "days" are working days on both sides of the door.
    [L:2011:36 art. 71] «en el plazo de treinta días desde la notificación de la misma» «en el plazo de once días desde la notificación de la resolución» «en el plazo de cuarenta y cinco días. En caso contrario se entenderá denegada la reclamación por silencio administrativo» «el plazo para la contestación de la misma será de siete días» «La demanda
    habrá de formularse en el plazo de treinta días» «En los procesos de impugnación de altas médicas el plazo anterior será de veinte días» «Se exceptúan los procedimientos de impugnación de las resoluciones administrativas expresas en las que se acuerda el alta médica emitidas por los órganos competentes de las Entidades gestoras de la Seguridad Social
    al agotarse el plazo de duración de trescientos sesenta y cinco días de la prestación de incapacidad temporal» August does not count for the claim of benefits in court, but does for a medical discharge (`Matter.augustCounts`). Where no first claim is needed, the twenty days run «desde la adquisición de plenos efectos del alta médica o desde la notificación del alta definitiva». -/
inductive Benefit where
  | ordinary | dischargeBefore365Days | dischargeAt365Days
  deriving DecidableEq, Repr
def Benefit.priorClaimBy (p : Place) (notified : Date) : Benefit → Option Date
  | .ordinary => some (adminDaysExpiry p notified 30)
  | .dischargeBefore365Days => some (adminDaysExpiry p notified 11)
  | .dischargeAt365Days => none
def Benefit.silenceOn (p : Place) (claimed : Date) : Benefit → Option Date
  | .ordinary => some (adminDaysExpiry p claimed 45)
  | .dischargeBefore365Days => some (adminDaysExpiry p claimed 7)
  | .dischargeAt365Days => none
def Benefit.sueBy (p : Place) (refused : Date) : Benefit → Date
  | .ordinary => courtDaysExpiry p false refused 30
  | _ => courtDaysExpiry p true refused 20

/-- A first claim too late does not kill the benefit: it can be made again while the right itself is not time-barred.
    [L:2011:36 art. 71] «podrá reiterarse la reclamación previa de haber caducado la anterior, en tanto no haya prescrito el derecho y sin perjuicio de los efectos retroactivos que proceda dar a la misma» -/
def priorClaimCanBeRepeated (rightTimeBarred : Bool) : Bool := !rightTimeBarred

/-! ## Proof -/

/-- What the employer may bring against a claim for dismissal: only the reasons of his letter, and he proves them.
    [L:2011:36 art. 105] «no se le admitirán en el juicio otros motivos de oposición a la demanda que los contenidos en la comunicación escrita de dicho despido» «la carga de probar la veracidad de los hechos imputados en la carta de despido» -/
def reasonUpholdsDismissal (inTheLetter proved graveEnough : Bool) : Bool := inTheLetter && proved && graveEnough

theorem late_reason_is_useless (p g : Bool) : reasonUpholdsDismissal false p g = false := rfl

/-- Accident at work: whoever owes safety proves that he took the measures, or another cause that frees him. The worker's fault does not count for that unless reckless.
    [L:2011:36 art. 96] «corresponderá a los deudores de seguridad y a los concurrentes en la producción del resultado lesivo probar la adopción de las medidas necesarias para prevenir o evitar el riesgo, así como cualquier factor excluyente o minorador de su responsabilidad» «No podrá apreciarse como elemento exonerador de la responsabilidad la culpa no
    temeraria del trabajador ni la que responda al ejercicio habitual del trabajo o a la confianza que éste inspira.» -/
inductive Excuse where
  | tookAllMeasures | otherExcludingFactor | carelessWorker | workerTrustedByHabit | recklessWorker
  deriving DecidableEq, Repr
/-- Whether a proved excuse can be weighed at all; whether it frees is for the court. -/
def Excuse.canFree : Excuse → Bool
  | .carelessWorker | .workerTrustedByHabit => false
  | _ => true

/-- Fundamental rights: signs are enough to move the burden, and the court must fix a sum, prudently if exact proof is too hard. The claim has no time limit of its own: that of the act complained of.
    [L:2011:36 art. 181] «una vez justificada la concurrencia de indicios de que se ha producido violación del derecho fundamental o libertad pública, corresponderá al demandado la aportación de una justificación objetiva y razonable, suficientemente probada, de las medidas adoptadas y de su proporcionalidad»
    [L:2011:36 art. 183] «el juez deberá pronunciarse sobre la cuantía de la indemnización» «determinándolo prudencialmente cuando la prueba de su importe exacto resulte demasiado difícil o costosa»
    [L:2011:36 art. 179] «dentro del plazo general de prescripción o caducidad de la acción previsto para las conductas o actos sobre los que se concrete la lesión» -/
def violationFound (signs justified : Bool) : Bool := signs && !justified

inductive Track where
  | fundamentalRights | ownTrack
  deriving DecidableEq, Repr

/-- Claims that must follow their own way even if a fundamental right is invoked, so a dismissal keeps its twenty days.
    [L:2011:36 art. 184] «las demandas por despido y por las demás causas de extinción del contrato de trabajo, las de modificaciones sustanciales de condiciones de trabajo, las de suspensión del contrato y reducción de jornada por causas económicas, técnicas, organizativas o de producción o derivadas de fuerza mayor, las de disfrute de vacaciones, las de materia electoral, las de impugnación
    de estatutos de los sindicatos o de su modificación, las de movilidad geográfica, las de derechos de conciliación de la vida personal, familiar y laboral a las que se refiere el artículo 139, las de impugnación de convenios colectivos y las de sanciones impuestas por los empresarios a los trabajadores en que se invoque lesión de derechos fundamentales y libertades públicas se
    tramitarán inexcusablemente, con arreglo a la modalidad procesal correspondiente a cada una de ellas» -/
def trackFor : Matter → Track
  | .dismissal | .endUnderArts50To52 | .substantialChange | .suspensionOrShortTime | .holidays | .elections | .unionStatutes | .transfer | .careRights | .collectiveAgreementChallenged | .sanction => .ownTrack
  | _ => .fundamentalRights

/-! ## Quick ways -/

/-- Holiday dates and care: twenty days from knowing the date, or from the refusal.
    [L:2011:36 art. 125] «el trabajador dispondrá de un plazo de veinte días, a partir de aquel en que tuviera conocimiento de dicha fecha»
    [L:2011:36 art. 139] «un plazo de veinte días, a partir de que el empresario le comunique su negativa o su disconformidad con la propuesta realizada por el trabajador» -/
def quickClaimBy (p : Place) (known : Date) : Date := courtDaysExpiry p true known 20

/-- If no date was fixed, the claim comes two months before the wished one.
    [L:2011:36 art. 125] «al menos, con dos meses de antelación a la fecha de disfrute pretendida por el trabajador» -/
def holidayClaimInTime (claimed wished : Date) : Bool := decide (claimed.addMonths 2 ≤ wished)

/-- A worker who wants holidays that begin in less than two months, no date being fixed, is too late. -/
theorem late_wish_no_court : holidayClaimInTime ⟨2027, 6, 1⟩ ⟨2027, 7, 31⟩ = false ∧ holidayClaimInTime ⟨2027, 6, 1⟩ ⟨2027, 8, 1⟩ = true := by decide

/-- Order for payment against an employer.
    [L:2011:36 art. 101] «En reclamaciones frente a empresarios que no se encuentren en situación de concurso, referidas a cantidades vencidas, exigibles y de cuantía determinada, derivadas de su relación laboral» «que no excedan de quince mil euros» «en el plazo de diez días» «excluyendo las reclamaciones de carácter colectivo» -/
structure Debt where
  amount : NatCents
  dueAndDetermined : Bool
  employerInsolvencyOpen : Bool
  collectiveClaim : Bool
  againstSocialSecurity : Bool
  deriving DecidableEq, Repr
def Debt.orderForPayment (d : Debt) : Bool := d.dueAndDetermined && !d.employerInsolvencyOpen && !d.collectiveClaim && !d.againstSocialSecurity && decide (d.amount ≤ euros 15000)

inductive AfterOrder where
  | closed | enforcement | objectionDealtWith | hearing
  deriving DecidableEq, Repr

/-- After ten days: silence leads straight to enforcement; an objection to a judge's decision, with a hearing if a party asks; an employer who could not be served in person to a hearing.
    [L:2011:36 art. 101] «Si no hubiera sido posible notificar personalmente en la forma exigida el requerimiento de pago se dictará resolución convocando vista» «Si las partes no solicitan vista, pasarán los autos al juez o jueza para dictar resolución fijando la cantidad concreta por la que despachar ejecución.» -/
def afterOrder (served paid objected hearingAsked : Bool) : AfterOrder :=
  if !served then .hearing else if paid then .closed else if !objected then .enforcement else if hearingAsked then .hearing else .objectionDealtWith

/-! ## Appeal to the High Court of the region -/

/-- Kind of case. The amount is the greatest claim of one of the claimants, all his sums together, without interest; for periodic benefits, a year of them.
    [L:2011:36 art. 192] «la determinará la reclamación cuantitativa mayor sin intereses ni recargos por mora» «se sumarán todas para establecer la cuantía» «ambas en cómputo anual» -/
inductive Case where
  | dismissalOrEndOfContract
  | wages (greatestClaim : NatCents)
  | sanction (veryGraveUpheld : Bool)
  | holidayDates
  | care (damagesClaimed : NatCents)
  | substantialChange (collective : Bool)
  | transfer (collective : Bool)
  | suspensionOrShortTime (reachesCollectiveThreshold : Bool)
  | professionalGroup (differences : NatCents)
  /-- Other post or functions; `joinable`: another claim that has an appeal could be joined to it. -/
  | changeOfPost (joinable : Bool)
  | benefitGrantedOrDegree
  | benefitAmount (yearly : NatCents)
  | medicalDischarge
  | fundamentalRights
  | collectiveDispute
  | administrativeAct (value : Option NatCents)
  deriving DecidableEq, Repr

/-- [L:2011:36 art. 191] «Son recurribles en suplicación las sentencias que dicten los Juzgados de lo Social en los procesos que ante ellos se tramiten, cualquiera que sea la naturaleza del asunto, salvo cuando la presente Ley disponga lo contrario.» «Impugnación de sanción por falta que no sea muy grave, así como por falta muy grave no confirmada judicialmente.» «Procesos
    relativos a la fecha de disfrute de las vacaciones.» «salvo cuando tengan carácter colectivo» «en los de cambio de puesto o movilidad funcional, salvo cuando fuera posible acumular a estos otra acción susceptible de recurso de suplicación» «que afecten a un número de trabajadores inferior a los umbrales previstos en el apartado 1 del artículo 51 del Estatuto de los Trabajadores» «salvo cuando se haya acumulado pretensión de resarcimiento de daños y perjuicios que por su cuantía pudiera dar lugar a recurso de suplicación» «Reclamaciones cuya
    cuantía litigiosa no exceda de 3.000 euros. Tampoco procederá recurso en procesos de impugnación de alta médica» «En procesos por despido o extinción del contrato, salvo en los procesos por despido colectivo impugnados por los representantes de los trabajadores.» «cuando la cuestión debatida afecte a todos o a un gran número de trabajadores o de beneficiarios de la Seguridad Social» «En los procesos que
    versen sobre reconocimiento o denegación del derecho a obtener prestaciones de Seguridad Social, así como sobre el grado de incapacidad permanente aplicable.» «cuando no sean susceptibles de valoración económica o cuando la cuantía litigiosa exceda de dieciocho mil euros»
    Not modelled: electoral matters (no appeal, art. 136 apart), and claims joined in one case, where one with an appeal opens it for the case.
    Reading adopted: the case of many workers opens the appeal for claims of money, where the text places it («En reclamaciones, acumuladas o no»). -/
def Case.appealable (affectsManyWorkers : Bool) : Case → Bool
  | .dismissalOrEndOfContract | .benefitGrantedOrDegree | .fundamentalRights | .collectiveDispute => true
  | .wages a | .benefitAmount a => affectsManyWorkers || decide (euros 3000 < a)
  | .professionalGroup d => affectsManyWorkers || decide (euros 3000 < d)
  | .sanction v => v
  | .holidayDates | .medicalDischarge => false
  | .care d => decide (euros 3000 < d)
  | .changeOfPost j => j
  | .substantialChange c | .transfer c | .suspensionOrShortTime c => c
  | .administrativeAct v => match v with | none => true | some a => decide (euros 18000 < a)

def greatestClaim (claimants : List (List NatCents)) : NatCents := claimants.foldl (fun m c => max m c.sum) 0

/-- Two workers with 2,000 each have no appeal; one worker with two claims of 2,000 has. -/
theorem claims_add_workers_do_not : (Case.wages (greatestClaim [[euros 2000], [euros 2000]])).appealable false = false ∧ (Case.wages (greatestClaim [[euros 2000, euros 2000]])).appealable false = true := by decide

/-- A very serious sanction can be appealed only if the judge upheld it: the worker who loses has an appeal, the employer who loses has none. -/
theorem employer_cannot_appeal_quashed_sanction : (Case.sanction false).appealable true = false ∧ (Case.sanction true).appealable false = true := by decide

inductive Appeal where
  /-- to the regional court -/
  | suplicacion
  /-- to the Supreme Court, from a judgment of the regional or national court as first instance -/
  | cassation
  /-- to the Supreme Court, against judgments that contradict each other -/
  | unification
  deriving DecidableEq, Repr

/-- Two steps, each running from a notice; August counts as in the case itself (`Matter.augustCounts`).
    [L:2011:36 art. 194] «deberá anunciarse dentro de los cinco días siguientes a la notificación de la sentencia»
    [L:2011:36 art. 208] «El recurso de casación deberá prepararse en el plazo de los cinco días siguientes a la notificación de la sentencia»
    [L:2011:36 art. 220] «dentro de los diez días siguientes a la notificación de la sentencia impugnada»
    [L:2011:36 art. 218] «las sentencias dictadas en suplicación por las Salas de lo Social de los Tribunales Superiores de Justicia» -/
def Appeal.announceDays : Appeal → Nat
  | .suplicacion | .cassation => 5
  | .unification => 10
def Appeal.announceBy (p : Place) (urgent : Bool) (notified : Date) (a : Appeal) : Date := courtDaysExpiry p urgent notified a.announceDays

/-- Days for the full appeal, from the notice that the file is at hand.
    [L:2011:36 art. 195] «dentro de los diez días siguientes a que se notifique la puesta a disposición»
    [L:2011:36 art. 223] «el plazo común de quince días para interponer el recurso»
    [L:2011:36 art. 209] «el plazo de quince días para formalizar el recurso» -/
def Appeal.lodgeDays : Appeal → Nat
  | .suplicacion => 10
  | .cassation | .unification => 15

/-- Unification needs opposite judgments on the same facts, grounds and claims, and, since April 2025, an interest for the case law.
    [L:2011:36 art. 219] «en mérito a hechos, fundamentos y pretensiones sustancialmente iguales, se hubiere llegado a pronunciamientos distintos, siempre que la Sala Social del Tribunal Supremo aprecie que el recurso presenta interés casacional objetivo» -/
def unificationOpen (contradictoryOnSameFacts objectiveInterest : Bool) : Bool := contradictoryOnSameFacts && objectiveInterest

/-! ## Money to appeal -/

inductive Appellant where
  | worker | employer | union | publicBody
  /-- an employer, or another body, with legal aid -/
  | employerWithLegalAid
  deriving DecidableEq, Repr

/-- Deposit.
    [L:2011:36 art. 229] «Todo el que, sin tener la condición de trabajador, causahabiente suyo o beneficiario del régimen público de la Seguridad Social» «Trescientos euros, si se trata de recurso de suplicación.» «Seiscientos euros, si el recurso fuera el de casación incluido el de casación para la unificación de doctrina.» «estarán exentos de la obligación de constituir los
    depósitos» «Los sindicatos y quienes tuvieren reconocido el beneficio de justicia gratuita quedarán exentos» -/
def deposit (who : Appellant) (a : Appeal) : NatCents := match who, a with
  | .employer, .suplicacion => euros 300
  | .employer, _ => euros 600
  | _, _ => 0

/-- The sum of the judgment must be paid in or guaranteed when the appeal is announced. Without it there is no appeal; a short sum can be made up within five days.
    [L:2011:36 art. 230] «será indispensable que el recurrente que no gozare del derecho de asistencia jurídica gratuita acredite» «haber consignado» «la cantidad objeto de la condena, pudiendo sustituirse la consignación en metálico por el aseguramiento mediante aval solidario de duración indefinida» «un plazo de cinco días para la subsanación de los defectos advertidos» «Insuficiencia de la
    consignación o del aseguramiento efectuados» «siempre que el requisito se hubiera cumplimentado dentro del plazo de anuncio o preparación» -/
def consignment (who : Appellant) (judgment : NatCents) : NatCents := match who with
  | .employer => judgment
  | _ => 0

inductive Consignment where
  | full | tooLittle
  /-- paid in or guaranteed in time, but the receipt was not handed in -/
  | receiptMissing
  | nothing
  deriving DecidableEq, Repr
def Consignment.appealSurvives (madeGoodInFiveDays : Bool) : Consignment → Bool
  | .full => true
  | .tooLittle | .receiptMissing => madeGoodInFiveDays
  | .nothing => false

theorem worker_appeals_free (a : Appeal) (j : NatCents) : deposit .worker a = 0 ∧ consignment .worker j = 0 := by cases a <;> exact ⟨rfl, rfl⟩

/-! ## Costs and fines -/

/-- Fees of the other side's lawyer on appeal, on the loser who has no legal aid; unions and civil servants free. Workers have legal aid as such. In a collective dispute each pays his own, bad faith apart.
    [L:2011:36 art. 235] «La sentencia impondrá las costas a la parte vencida en el recurso, excepto cuando goce del beneficio de justicia gratuita o cuando se trate de sindicatos, o de funcionarios públicos» «mil doscientos euros en recurso de suplicación y de mil ochocientos euros en recurso de casación» «cada parte se hará cargo de las costas causadas a su instancia»
    [L:2011:36 art. 21] «los trabajadores y los beneficiarios del sistema de seguridad social que, por disposición legal ostentan todos el derecho a la asistencia jurídica gratuita» -/
def appealCosts (loser : Appellant) (a : Appeal) (collectiveDispute : Bool) (fees : NatCents) : NatCents :=
  if collectiveDispute then 0 else match loser with
    | .employer | .publicBody => min fees (match a with | .suplicacion => euros 1200 | _ => euros 1800)
    | _ => 0

/-- Fine for bad faith or recklessness: 600 to 6,000 euros, and never above a third of the amount at stake.
    [L:2011:36 art. 75] «una multa que podrá oscilar de seiscientos a seis mil euros, sin que en ningún caso pueda superar la cuantía de la tercera parte del litigio»
    [L:2011:36 art. 97] «podrá imponer una sanción pecuniaria, dentro de los límites que se fijan en el apartado 4 del artículo 75» «al litigante que obró de mala fe o con temeridad» «hasta el límite de seiscientos euros» -/
def fineAllowed (stake fine : NatCents) : Bool := decide (euros 600 ≤ fine) && decide (fine ≤ euros 6000) && decide (3 * fine ≤ stake)

/-- FINDING: below a stake of 1,800 euros the two limits, both taken as binding, exclude each other: no fine is allowed at all, however bad the faith. The text does not say that the lower limit gives way. -/
theorem small_cases_without_fine (s f : NatCents) (h : s < euros 1800) : fineAllowed s f = false := by
  have e : euros 1800 = 180000 := by decide
  have e' : euros 600 = 60000 := by decide
  rw [e] at h
  cases hf : fineAllowed s f with
  | false => rfl
  | true =>
    simp only [fineAllowed, Bool.and_eq_true, decide_eq_true_eq, e'] at hf
    dsimp only [NatCents] at *
    omega

/-! ## Worked cases -/

example : (Case.wages (euros 3000)).appealable false = false ∧ (Case.wages (euros 3000 + 1)).appealable false = true ∧ (Case.wages (euros 500)).appealable true = true := by decide
/-- Judgment on a dismissal notified on Friday 30 July 2027: the five days run through August. For wages they wait until September. -/
example : Appeal.announceBy .plain true ⟨2027, 7, 30⟩ .suplicacion = ⟨2027, 8, 6⟩ ∧ Appeal.announceBy .plain false ⟨2027, 7, 30⟩ .suplicacion = ⟨2027, 9, 7⟩ := by decide +kernel
example : (Debt.mk (euros 15000) true false false false).orderForPayment = true ∧ afterOrder true false false false = .enforcement := by decide
example : appealCosts .employer .suplicacion false (euros 2000) = euros 1200 ∧ appealCosts .worker .suplicacion false (euros 2000) = 0 := by decide
example : feesForAbsence .otherSide true (euros 900) = euros 600 := by decide

end SpanishLaw.Labour.LabourProcedure
