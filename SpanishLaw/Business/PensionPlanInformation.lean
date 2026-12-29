import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Business.PensionPlans

/-!
# Pension plans: the ombudsman of the members, advertising, the form of adhesion, periodic statements

Who appoints and pays the *defensor del partícipe*, against whom one can complain and what the decision does; what an advertisement must show; what may not stand in the
form of adhesion; when the manager sends which statement. Contributions, withdrawal, transfer, fees and the sale itself are in `Business/PensionPlans`; the tax on
contributions and benefits is in the income tax modules.

COVERS RDLEG:2002:1 7, 26
COVERS RD:2004:304 34, 48, 49, 100, 101
LEFT OUT RDLEG:2002:1 7: how control committees are elected and vote
LEFT OUT RDLEG:2002:1 26: electronic contracting, data that the ministry may publish
LEFT OUT RD:2004:304 34, 48: the full contents of the documents and statements, information when a benefit falls due
LEFT OUT RD:2004:304 100: publications of the ministry, control by other supervisors over products offered together
LEFT OUT RD:2004:304 101: the form for associated plans, details of work plans
-/

namespace SpanishLaw.Business.PensionPlanInformation

open SpanishLaw.Core
open SpanishLaw.Business.PensionPlans (System defenderDecidesBy)

/-! ## The ombudsman -/

/-- Whether the plan must have an ombudsman, who then also serves the beneficiaries. Only for individual plans; work and associated plans have a control committee.
[RDLEG:2002:1 art. 7] «En los planes de pensiones de este sistema deberá designarse al defensor del partícipe, que también lo será de los beneficiarios.» «El funcionamiento y ejecución de cada plan de pensiones del sistema de empleo será supervisado por una comisión de control» «En los planes de pensiones del sistema individual no se constituirá comisión de control del plan, correspondiendo al promotor las funciones y responsabilidades que a dicha comisión se asignan en esta Ley.»
(The words of paragraph 2 of article 7 that the Constitutional Court annulled are on control committees of work plans and are not used here.) -/
def ombudsmanRequired (individualPlan : Bool) : Bool := individualPlan
def controlCommitteeRequired (individualPlan : Bool) : Bool := !individualPlan

/-- Who might name him. -/
inductive Appointer where
  /-- One promoter, or several together because of the same group, area or any other mark. -/
  | promoters
  | manager | depositary | supervisor | members
  deriving DecidableEq, Repr

/-- An appointment. -/
structure Appointment where
  by_ : Appointer
  /-- Independent of the entities against which one complains. -/
  independent : Bool
  /-- An entity or expert of recognised standing. -/
  recognisedStanding : Bool
  accepted : Bool
  /-- The supervisor of insurance and pension funds knows the name, the acceptance, the rules of procedure and the time. -/
  notified : Bool
  /-- Time for the decision in the rules, in months. -/
  monthsToDecide : Nat
  deriving DecidableEq, Repr

/-- [RDLEG:2002:1 art. 7] «Las entidades promotoras de estos planes de pensiones, bien individualmente, bien agrupadas por pertenecer a un mismo grupo, ámbito territorial o cualquier otro criterio, deberán designar como defensor del partícipe a entidades o expertos independientes de reconocido prestigio» «deberán comunicar a la Dirección General de Seguros y Fondos de Pensiones la designación del defensor del partícipe y su aceptación, así como las normas de procedimiento y plazo establecido para la resolución de las reclamaciones que, en ningún caso, podrá exceder de dos meses desde la presentación de aquellas.»
The notice is made by the promoter or by the manager. -/
def Appointment.lawful (a : Appointment) : Bool :=
  a.by_ == .promoters && a.independent && a.recognisedStanding && a.accepted && a.notified && decide (a.monthsToDecide ≤ 2)

/-- Who might bear the cost of the ombudsman. -/
inductive Payer where
  | promoter | manager
  | claimant
  /-- The plan or the fund, that is, all members. -/
  | planOrFund
  deriving DecidableEq, Repr

/-- [RDLEG:2002:1 art. 7] «Los gastos de designación, funcionamiento y remuneración del defensor del partícipe en ningún caso serán asumidos por los reclamantes ni por los planes y fondos de pensiones correspondientes.» The text does not say which of the entities pays. -/
def Payer.allowed : Payer → Bool
  | .claimant | .planOrFund => false
  | _ => true

inductive Respondent where
  | manager | depositary | promoter
  /-- The bank or broker that sold the plan. -/
  | distributor
  /-- An adviser or the employer. -/
  | other
  deriving DecidableEq, Repr

/-- Against whom he takes complaints. The act names three, the regulation adds the distributor. (The words of article 7 that the Constitutional Court annulled are in paragraph 2, on control committees.)
[RDLEG:2002:1 art. 7] «las reclamaciones que formulen los partícipes y beneficiarios o sus derechohabientes contra las entidades gestoras o depositarias de los fondos de pensiones en que estén integrados los planes o contra las propias entidades promotoras de los planes individuales.»
[RD:2004:304 art. 49] «contra las propias entidades promotoras o los comercializadores de los planes de pensiones individuales.» -/
def Respondent.withinReach : Respondent → Bool
  | .other => false
  | _ => true

/-- By the act alone. -/
def Respondent.namedByAct : Respondent → Bool
  | .manager | .depositary | .promoter => true
  | _ => false

inductive Decision where
  | favourable | unfavourable
  /-- Not decided yet. -/
  | none
  deriving DecidableEq, Repr

/-- Whether the decision binds the entity. It never closes the courts, arbitration or the supervisor to either side: the text says so of the binding decision, and an unfavourable one binds nobody.
[RDLEG:2002:1 art. 7] «La decisión del defensor del partícipe favorable a la reclamación vinculará a dichas entidades. Esta vinculación no será obstáculo a la plenitud de tutela judicial, al recurso a otros mecanismos de solución de conflictos o arbitraje, ni al ejercicio de las funciones de control y supervisión administrativa.» -/
def bindsEntity : Decision → Bool
  | .favourable => true
  | _ => false
def courtsStayOpen (_ : Decision) : Bool := true

/-- How the complaint stands while no decision has come: undecided until the last day; after it the article gives silence no effect, `none`. The two months are the most that the rules of the ombudsman may allow. The rules on complaints to financial firms stay open besides: [RD:2004:304 art. 49] «sin perjuicio de la aplicación, en su caso, de lo establecido respecto de la protección de clientes de servicios financieros en el capítulo V de la Ley 44/2002» -/
def silenceCountsAs (complaint today : Date) : Option Decision :=
  if today ≤ defenderDecidesBy complaint then some .none else Option.none

/-- FINDING: the act lets the member complain to the ombudsman about manager, depositary and promoter; that he can complain about the bank that sold him the plan stands only in the regulation, together with the binding force for it. -/
theorem distributor_only_by_regulation :
    Respondent.distributor.withinReach = true ∧ Respondent.distributor.namedByAct = false := by decide

/-- FINDING: who names the ombudsman is also one of those against whom he decides, and only his independence, not a term of office nor a bar on dismissal, is asked for. An appointment by the manager alone is not lawful. -/
theorem promoter_names_his_judge (a : Appointment) (h : a.lawful = true) : a.by_ = .promoters ∧ a.independent = true ∧ Respondent.promoter.withinReach = true := by
  simp [Appointment.lawful] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, rfl⟩

/-! ## Advertising -/

/-- [RD:2004:304 art. 100] «Tendrá la consideración de publicidad toda forma de comunicación por la que se ofrezcan planes de pensiones o se divulgue información sobre éstos, cualquiera que sea el medio o soporte utilizado para ello, incluidas las circulares, llamadas y cartas personalizadas que formen parte de una campaña de difusión.» -/
def isAdvertising (offersOrSpreadsInformationOnPlans : Bool) : Bool := offersOrSpreadsInformationOnPlans

structure Advertisement where
  /-- Promoter, manager and depositary are shown, by brand names if these do not confuse. -/
  entitiesShown : Bool
  brandNamesConfuse : Bool
  companyNamesUsed : Bool
  /-- It says that there is a document with the key data and where to get it. -/
  keyDocumentMentioned : Bool
  contradictsKeyDocument : Bool
  /-- It also offers something else, such as a deposit or an insurance. -/
  otherProducts : Bool
  /-- Each offeror is named, and the other contracts are kept clearly apart from the plan. -/
  offersKeptApart : Bool
  /-- It names past yields. -/
  showsYield : Bool
  /-- Period, yearly equivalent, auditor of the fund, and the clear warning that past results do not show future ones. -/
  yieldInForm : Bool
  /-- Somebody outside the plan promises an increase. -/
  promisesIncrease : Bool
  guarantorNamed : Bool
  truthfulAndSufficient : Bool
  deriving DecidableEq, Repr

/-- [RD:2004:304 art. 100] «La identificación de la entidad promotora del plan y de la gestora y depositaria del fondo correspondiente, destacada de forma suficiente mediante nombres comerciales o marcas, salvo que éstas puedan inducir a confusión, en cuyo caso se empleará la denominación social.»
«Hacer referencia a la existencia del documento con los datos fundamentales para el partícipe regulado en el artículo 48 de este reglamento y el lugar o forma en que puede accederse a su contenido. En ningún caso, la publicidad sobre el plan de pensiones puede entrar en contradicción con lo dispuesto en dicho documento.»
«su contenido deberá identificar a los distintos oferentes, en su caso, y distinguir claramente las propuestas contractuales diferentes del propio plan de pensiones.»
«deberá hacerse constar el período de obtención, su equivalente calculado sobre una base anual, la identificación del auditor del fondo de pensiones e informar de manera clara y precisa de que resultados históricos no son indicadores de resultados futuros. La oferta de compromisos de revalorización de los derechos consolidados, no asumidos por el propio plan, deberá identificar claramente a la entidad garante.» -/
def Advertisement.lawful (a : Advertisement) : Bool :=
  a.truthfulAndSufficient && a.entitiesShown && (!a.brandNamesConfuse || a.companyNamesUsed) && a.keyDocumentMentioned && !a.contradictsKeyDocument &&
    (!a.otherProducts || a.offersKeptApart) && (!a.showsYield || a.yieldInForm) && (!a.promisesIncrease || a.guarantorNamed)

/-- No leave beforehand and no sending in, but the authority can ask for it at any time. [RD:2004:304 art. 100] «no está sujeta a autorización administrativa» «la publicidad deberá estar en todo momento disponible para la Dirección General de Seguros y Fondos de Pensiones.» -/
def priorLeaveNeeded : Bool := false

/-- A bonus for moving the plan is not forbidden by this article, but it must stand apart from the plan; an advertisement that mixes them is unlawful however true it is. -/
theorem mixed_offer (a : Advertisement) (h1 : a.otherProducts = true) (h2 : a.offersKeptApart = false) : a.lawful = false := by simp [Advertisement.lawful, h1, h2]

/-- A yield without its warning spoils the whole. -/
theorem bare_yield (a : Advertisement) (h1 : a.showsYield = true) (h2 : a.yieldInForm = false) : a.lawful = false := by simp [Advertisement.lawful, h1, h2]

/-! ## The form of adhesion -/

/-- The paper that the member of an individual plan signs with promoter, manager and depositary. -/
structure AdhesionForm where
  /-- It also makes him buy another product. -/
  bundlesOther : Bool
  /-- Costs of the contract or pay of the seller are put on him. -/
  costsOnMember : Bool
  ombudsmanNameAndAddress : Bool
  /-- It says that he got the document with the key data, which is annexed. -/
  keyDocumentAnnexed : Bool
  /-- It stresses that the rights cannot be redeemed before a contingency or an exceptional case. -/
  notRedeemableStressed : Bool
  /-- It stresses that no yield is guaranteed and that he can lose. -/
  noGuaranteeStressed : Bool
  /-- An outside guarantee was given to the plan itself. -/
  planHasOutsideGuarantee : Bool
  /-- It speaks of that guarantee. -/
  guaranteeMentioned : Bool
  /-- It says that he can ask for paper and change the way of delivery. -/
  paperRightShown : Bool
  /-- Room to name who receives in case of death. -/
  roomForBeneficiaries : Bool
  deriving DecidableEq, Repr

/-- Not listed here: names, applicable law, taxes, electronic access. [RD:2004:304 art. 101] «En ningún caso podrán emitirse boletines o documentos de adhesión a un plan de pensiones que incorporen la contratación de operaciones, productos o servicios distintos de aquel.» «No serán de cuenta del partícipe suscriptor del plan de pensiones los gastos inherentes a la contratación del plan ni las remuneraciones o comisiones establecidas por los servicios de comercialización o mediación en aquella.» «indicando la denominación y domicilio del Defensor del partícipe.» «el cual se incorporará como anexo a este boletín.» «Se reflejará claramente el carácter no reembolsable del derecho consolidado» «Se destacará expresamente que los planes de pensiones individuales no garantizan rentabilidad, advirtiéndose de la posibilidad de incurrir en pérdidas. No obstante, cuando el plan de pensiones cuente con una garantía financiera externa de las previstas en el artículo 77 otorgada al plan de pensiones directamente, el boletín de adhesión incluirá referencia a la misma» «Indicación del derecho del partícipe a solicitar el suministro en papel de la información» «El boletín deberá contener espacios para la designación de beneficiarios en caso de fallecimiento del partícipe» -/
def AdhesionForm.lawful (f : AdhesionForm) : Bool :=
  !f.bundlesOther && !f.costsOnMember && f.ombudsmanNameAndAddress && f.keyDocumentAnnexed && f.notRedeemableStressed && f.noGuaranteeStressed && (!f.planHasOutsideGuarantee || f.guaranteeMentioned) && f.paperRightShown && f.roomForBeneficiaries

/-- A form that also sells an insurance, or that charges the member for the sale, is unlawful whatever else it says. -/
theorem no_bundle_no_costs (f : AdhesionForm) (h : f.bundlesOther = true ∨ f.costsOnMember = true) : f.lawful = false := by
  rcases h with h | h <;> simp [AdhesionForm.lawful, h]

/-- Whom the member may name for the case of his death. [RD:2004:304 art. 101] «advirtiendo de que los designados deben ser en todo caso personas físicas.» So neither a foundation nor a church. -/
def beneficiaryMayBe (naturalPerson : Bool) : Bool := naturalPerson

/-- In a work plan the single form is not always needed. [RD:2004:304 art. 101] «la emisión de boletines de adhesión individuales será opcional, según lo acordado por la empresa con la representación de los trabajadores» «siempre que el potencial partícipe no haya solicitado por escrito su exclusión.» -/
def joinsWithoutForm (workPlan agreedWithWorkers askedToStayOutInWriting : Bool) : Bool := workPlan && agreedWithWorkers && !askedToStayOutInWriting

/-! ## Periodic statements -/

inductive Statement where
  /-- Contributions of the year and value of the rights on 31 December, with the part that may be drawn after ten years. -/
  | yearlyCertificate
  /-- How the rights went, costs, yields of several years, changes of rules. -/
  | halfYearly
  /-- The same with the list of investments. -/
  | quarterly
  deriving DecidableEq, Repr

/-- How it reaches the member of an individual or of a work plan. -/
inductive Delivery where
  | sentToEach
  /-- Put at his disposal, for individual plans on the website too. -/
  | madeAvailable
  deriving DecidableEq, Repr

/-- [RD:2004:304 art. 48] «Con periodicidad anual, la entidad gestora del fondo de pensiones remitirá a cada partícipe de los planes individuales una certificación sobre el total de las aportaciones realizadas en el año natural y el valor, al final del mismo, del total de sus derechos consolidados» «Con periodicidad semestral, las entidades gestoras deberán facilitar a los partícipes y beneficiarios de los planes de pensiones individuales, información» «deberán poner a disposición de los partícipes y beneficiarios de los planes de pensiones individuales y publicar en su sitio web o en el de su grupo, un informe trimestral»
[RD:2004:304 art. 34] «Con periodicidad al menos anual, la entidad gestora del fondo de pensiones en el que el plan se encuentre integrado facilitará a cada partícipe de los planes de empleo una certificación» «Con periodicidad semestral, las entidades gestoras deberán facilitar a los partícipes y beneficiarios de los planes de pensiones de empleo información» «deberán poner a disposición de los partícipes y beneficiarios de los planes de pensiones de empleo, al menos con carácter trimestral»
READING: what is to be «facilitar» is sent, as against what is put at their disposal. -/
def Statement.delivery : Statement → Delivery
  | .quarterly => .madeAvailable
  | _ => .sentToEach

/-- Last day of the half-yearly and quarterly information; for the yearly certificate no month is named: `none`. `periodEnd` is the last day of the period. `ownTermForDefinedBenefits`: in a work plan, for the rights to defined benefits the rules of the plan or its control committee set other times, so `none`: [RD:2004:304 art. 34] «en lo que se refiere a derechos consolidados correspondientes a prestaciones definidas de los partícipes en el plan, podrá facilitarse en los términos y plazos fijados en las especificaciones o acordados por la comisión de control»
[RD:2004:304 art. 48] «se realizará en el mes siguiente a la finalización del periodo de referencia.» [RD:2004:304 art. 34] «se realizará en el mes siguiente a la finalización del periodo de referencia.» -/
def Statement.dueBy (s : Statement) (ownTermForDefinedBenefits : Bool) (periodEnd : Date) : Option Date :=
  match s with
  | .yearlyCertificate => none
  | _ => if ownTermForDefinedBenefits then none else some (((periodEnd.addDays 1).addMonths 1).addDays (-1))

/-- In what form. Electronic delivery is the rule and costs nothing; paper comes when the member asks for it expressly in a way that leaves a trace.
[RD:2004:304 art. 48] «se facilitará a los partícipes y beneficiarios de forma gratuita por medios electrónicos, incluidos un soporte duradero o un sitio web. Cuando el partícipe o beneficiario lo solicite expresamente, mediante escrito debidamente firmado o por cualquier otro medio del que quede constancia, la información se le entregará en papel.» -/
def paperOwed (askedExpressly traceable : Bool) : Bool := askedExpressly && traceable

/-- What a member of a work plan gets besides, at least each year: the forecast of his pension. [RD:2004:304 art. 34] «la entidad gestora deberá suministrar un documento denominado» «Información sobre las previsiones de prestaciones de pensión basadas en la edad de jubilación» The articles on individual plans do not have it. -/
def yearlyForecastOwed (workPlan : Bool) : Bool := workPlan

/-- In individual plans, changes of the rules of the plan, the investment policy, the fees, the outside guarantees, the manager or the depositary are told a month before they take effect. Article 34 has no such time for work plans. [RD:2004:304 art. 48] «deberán comunicarse a los partícipes y beneficiarios con al menos un mes de antelación a la fecha de efectos.» -/
def changeMayTakeEffect (told effect : Date) : Bool := decide (told.addMonths 1 ≤ effect)

/-- FINDING: the member of a work plan is owed a forecast of his pension each year; the articles on information in individual plans know none. -/
theorem forecast_only_at_work : yearlyForecastOwed true = true ∧ yearlyForecastOwed false = false := by decide

/-! ## Worked cases -/

/-- Half-year to 30 June 2026: the information by 31 July. Quarter to 31 December 2026: by 31 January 2027. -/
example : Statement.halfYearly.dueBy false ⟨2026, 6, 30⟩ = some ⟨2026, 7, 31⟩ ∧ Statement.quarterly.dueBy false ⟨2026, 12, 31⟩ = some ⟨2027, 1, 31⟩ := by decide

/-- Complaint of 31 December 2026: the ombudsman has until 28 February 2027; after that the text gives his silence no meaning. -/
example : defenderDecidesBy ⟨2026, 12, 31⟩ = ⟨2027, 2, 28⟩ ∧ silenceCountsAs ⟨2026, 12, 31⟩ ⟨2027, 3, 1⟩ = none := by decide

end SpanishLaw.Business.PensionPlanInformation
