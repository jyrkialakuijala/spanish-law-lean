import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Days
import SpanishLaw.Labour.Severance

/-!
# Contracting out, supply of employees, temporary work agencies

Who answers for the wages and contributions of a contractor, when lending employees is unlawful, what an agency may supply and what the
employee supplied is owed.

COVERS RDLEG:2015:2 42, 43
COVERS L:1994:14 1, 2, 3, 6-12, 15, 16, 17, da-2
LEFT OUT RDLEG:2015:2 42: information to the representatives, register of contractors, meetings (paragraphs 3 to 5, 7 and 8)
LEFT OUT L:1994:14 1: agencies as job centres, training and advice; dock work
LEFT OUT L:1994:14 2: contents of the organization, withdrawal of the authorisation
LEFT OUT L:1994:14 7: training before the work, which is part of the contract (art. 12.3)
LEFT OUT L:1994:14 10: several assignments under one contract, intermittent permanent contracts of agencies
LEFT OUT L:1994:14 12: training against risks and its cost
LEFT OUT L:1994:14 15: how the user undertaking reports a breach
LEFT OUT L:1994:14 16: increase of benefits after an accident
LEFT OUT L:1994:14 17: access to training of the user undertaking, news of vacancies
LEFT OUT L:1994:14 da-2: building, mining and like trades, open to agencies under conditions (paragraphs 2 to 4)
LEFT OUT RD:2015:417 1-26: forms, register and reports of the agencies

Subcontracting in building works has an act of its own, not covered here.
-/

namespace SpanishLaw.Labour.LabourSupply

open SpanishLaw.Core
open SpanishLaw.Labour

/-! ## Contractors -/

/-- A works or service contract between two firms. -/
structure Outsourcing where
  /-- The work is of the principal's own kind of business. -/
  ownActivity : Finding
  /-- A person has his dwelling built or repaired. -/
  dwelling : Bool
  /-- The owner of the works orders them for a business activity. -/
  forBusiness : Bool
  /-- Last day of the contract. -/
  ended : Date
  /-- The Treasury of the social security let thirty days pass without the certificate that was asked for. -/
  certificateSilence : Bool
  deriving DecidableEq, Repr

inductive Debt where
  | wages | contributions
  deriving DecidableEq, Repr

/-- Last day on which the principal answers jointly for a debt that the contractor made during the contract, `some none` if he does not answer at
    all. [RDLEG:2015:2 art. 42] «La empresa principal, salvo el transcurso del plazo antes señalado respecto a la Seguridad Social, y durante los
    tres años siguientes a la terminación de su encargo, responderá solidariamente de las obligaciones referidas a la Seguridad Social contraídas por
    los contratistas y subcontratistas durante el periodo de vigencia de la contrata. De las obligaciones de naturaleza salarial contraídas por las
    contratistas y subcontratistas con las personas trabajadoras a su servicio responderá solidariamente durante el año siguiente a la finalización
    del encargo. No habrá responsabilidad por los actos de la contratista cuando la actividad contratada se refiera exclusivamente a la construcción
    o reparación que pueda contratar una persona respecto de su vivienda, así como cuando el propietario o propietaria de la obra o industria no
    contrate su realización por razón de una actividad empresarial.» Reading adopted: the whole paragraph is for works «correspondientes a la propia
    actividad», as paragraph 1. Compensation for dismissal is no wage and is not here. What the acts on social security add for the principal is not
    modelled: `contributions` is the liability of this article only. -/
def Outsourcing.answersUntil (o : Outsourcing) (d : Debt) : Option (Option Date) :=
  if o.dwelling || !o.forBusiness then some none
  else match o.ownActivity, d with
    | .unassessed, _ => none
    | .denied, _ => some none
    | .established, .wages => some (some (o.ended.addYears 1))
    | .established, .contributions => some (if o.certificateSilence then none else some (o.ended.addYears 3))

/-- FINDING: the silence of the Treasury frees the principal from the contributions, and no like way is given for the wages. The act frees him by the
    passing of thirty days without a certificate; whether a clean certificate given in time frees him too it does not say in this article.
    [RDLEG:2015:2 art. 42] «Transcurrido este plazo, quedará exonerada de responsabilidad la empresa solicitante.» -/
theorem silence_frees_from_contributions_only (e : Date) :
    (Outsourcing.mk .established false true e true).answersUntil .contributions = some none ∧
    (Outsourcing.mk .established false true e true).answersUntil .wages = some (some (e.addYears 1)) := ⟨rfl, rfl⟩

/-- Which collective agreement holds for the contractor's employees. -/
inductive Agreement where
  /-- Of the sector of the work contracted out. -/
  | sectorOfTheWork
  /-- Another one of a sector, by the rules on concurrence of the Statute. -/
  | otherSector
  /-- The contractor's own, within art. 84: it cannot go below the sector in pay. -/
  | ownWithinArt84
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 42] «El convenio colectivo de aplicación para las empresas contratistas y subcontratistas será el del sector de la actividad
    desarrollada en la contrata o subcontrata, con independencia de su objeto social o forma jurídica, salvo que exista otro convenio sectorial
    aplicable conforme a lo dispuesto en el título III. No obstante, cuando la empresa contratista o subcontratista cuente con un convenio propio, se
    aplicará este, en los términos que resulten del artículo 84.» Never that of the principal as such. -/
def agreementFor (otherSectorApplies ownAgreement : Bool) : Agreement :=
  if ownAgreement then .ownWithinArt84 else if otherSectorApplies then .otherSector else .sectorOfTheWork

/-! ## Unlawful supply -/

/-- Signs, each of which is enough. -/
structure Supply where
  authorisedAgency : Bool
  /-- The contract between the firms is nothing but the handing over of employees. -/
  mereHandingOver : Finding
  /-- The supplier has no activity or stable organization of its own, or not the means. -/
  noOwnOrganization : Finding
  /-- It does not act as an employer. -/
  notActingAsEmployer : Finding
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 43] «La contratación de trabajadores para cederlos temporalmente a otra empresa solo podrá efectuarse a través de empresas de
    trabajo temporal debidamente autorizadas en los términos que legalmente se establezcan.» «cuando se produzca alguna de las siguientes
    circunstancias: que el objeto de los contratos de servicios entre las empresas se limite a una mera puesta a disposición de los trabajadores de
    la empresa cedente a la empresa cesionaria, o que la empresa cedente carezca de una actividad o de una organización propia y estable, o no cuente
    con los medios necesarios para el desarrollo de su actividad, o no ejerza las funciones inherentes a su condición de empresario» For an
    authorised agency the act on agencies governs, and the article is not infringed by the supply as such; an assignment in breach of its arts. 6 and
    8 has consequences of its own (`userLiability`). -/
def Supply.unlawful (s : Supply) : Option Bool :=
  if s.authorisedAgency then some false
  else match s.mereHandingOver, s.noOwnOrganization, s.notActingAsEmployer with
    | .established, _, _ | _, .established, _ | _, _, .established => some true
    | .denied, .denied, .denied => some false
    | _, _, _ => none

/-- A supplier with means and staff of its own still supplies unlawfully if it only hands people over. -/
theorem organization_does_not_save (x y : Finding) : (Supply.mk false .established x y).unlawful = some true := rfl

inductive Firm where
  | supplier | user
  deriving DecidableEq, Repr

/-- What the employee gets: a permanent post in the firm that he chooses. -/
structure Right where
  permanentIn : Firm
  /-- Day from which seniority counts in the user firm; `none` in the supplier, where the old contract gives it. -/
  seniorityFrom : Option Date
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 43] «Los trabajadores sometidos al tráfico prohibido tendrán derecho a adquirir la condición de fijos, a su elección, en la
    empresa cedente o cesionaria. Los derechos y obligaciones del trabajador en la empresa cesionaria serán los que correspondan en condiciones
    ordinarias a un trabajador que preste servicios en el mismo o equivalente puesto de trabajo, si bien la antigüedad se computará desde el inicio
    de la cesión ilegal.» For debts both firms «responderán solidariamente de las obligaciones contraídas con los trabajadores y con la Seguridad
    Social, sin perjuicio de las demás responsabilidades, incluso penales, que procedan por dichos actos». -/
def chosenRight (f : Firm) (supplyBegan : Date) : Right := ⟨f, match f with | .user => some supplyBegan | .supplier => none⟩

/-! ## Temporary work agencies -/

/- What the Constitutional Court did to these articles, by the notes of the gazette. Judgment 69/2018 of 21 June declared art. 2.4 of Ley 14/1994,
   in the wording of Ley 18/2014, unconstitutional and void; the text now prints it as annulled, and nothing here rests on it. Judgment 199/2015 of 24
   September declared void art. 116 of Real Decreto-ley 8/2014, which had reworded arts. 2 and 3; the words quoted here come from the later Ley
   18/2014 and stand. -/

/-- Least permanent staff of its own that an agency needs. `suppliedDays`: days of all assignments in the year before. [L:1994:14 art. 2] «un número
    mínimo de doce trabajadores, o el que corresponda proporcionalmente, contratados para prestar servicios bajo su dirección con contratos de
    duración indefinida, a tiempo completo o parcial, por cada mil trabajadores contratados en el año inmediatamente anterior, computados teniendo en
    cuenta el número de días totales de puesta a disposición del conjunto de los trabajadores cedidos, dividido por trescientos sesenta y cinco; o,
    cuando el número de trabajadores cedidos, computados conforme a la regla anterior, fuera superior a cinco mil, al menos sesenta trabajadores»
    «Sin perjuicio de lo indicado en los párrafos anteriores, para poder iniciar su actividad de puesta a disposición de trabajadores, la empresa
    deberá contar al menos con tres trabajadores con contrato de duración indefinida, a tiempo completo o parcial, mínimo que deberá mantenerse
    durante todo el tiempo de actividad.» Reading adopted: a fraction of an employee is rounded up. -/
def agencyStaff (suppliedDays : Nat) : Nat :=
  max 3 (min 60 ((suppliedDays * 12 + 364999) / 365000))

/-- Never fewer than three, never more than sixty. -/
theorem agency_staff_bounds (d : Nat) : 3 ≤ agencyStaff d ∧ agencyStaff d ≤ 60 := by unfold agencyStaff; omega

theorem agency_staff_values : [0, 365 * 250, 365 * 251, 365 * 1000, 365 * 5000, 365 * 9000].map agencyStaff = [3, 3, 4, 12, 60, 60] := by decide

/-- Financial guarantee. [L:1994:14 art. 3] «un importe igual a veinticinco veces el salario mínimo interprofesional vigente en ese momento, en
    cómputo anual. En los ejercicios subsiguientes, esta garantía deberá alcanzar un importe igual al diez por ciento de la masa salarial del
    ejercicio económico inmediato anterior, sin que en ningún caso dicho importe pueda ser inferior al indicado en el párrafo anterior»
    `lastPayroll`: none in the first year. -/
def guarantee (minimumWageOfYear : NatCents) (lastPayroll : Option NatCents) : NatCents :=
  max (25 * minimumWageOfYear) (match lastPayroll with | some w => applyBpsFloor 1000 w | none => 0)

theorem guarantee_floor (m : NatCents) (w : Option NatCents) : 25 * m ≤ guarantee m w := Nat.le_max_left _ _

/-- Whether an authorisation still stands: it has no term but ends after a year without activity. [L:1994:14 art. 2] «La autorización expirará cuando
    se deje de realizar la actividad durante un año ininterrumpido.» An application is answered within a month, and «Transcurrido dicho plazo sin que
    haya recaído resolución expresa, la solicitud se entenderá estimada». -/
def authorisationStands (lastActivity today : Date) : Bool := decide (today < lastActivity.addYears 1)

/-- What the user undertaking wants the agency's employee for. -/
structure Assignment where
  /-- It could itself hire for a term, by art. 15 or art. 11 of the Statute (`FixedTerm`, `Training`). -/
  couldHireForTerm : Bool
  replacesStrikers : Bool
  /-- Ionizing radiation in controlled zones, agents that cause cancer, mutations or harm reproduction (categories 1 and 2), biological agents of
      groups 3 and 4. -/
  forbiddenDanger : Bool
  /-- Within the last twelve months the user cut the same post by an unfair dismissal, or by the ways of arts. 50, 51 and 52 c) of the Statute, force
      majeure apart. -/
  postCutWithinYear : Bool
  userIsAgency : Bool
  /-- The risks of the post have been assessed. -/
  risksAssessed : Bool
  deriving DecidableEq, Repr

/-- [L:1994:14 art. 6] «en los mismos supuestos y bajo las mismas condiciones y requisitos en que la empresa usuaria podría celebrar un contrato de
    duración determinada conforme a lo dispuesto en el artículo 15 del Estatuto de los Trabajadores» [L:1994:14 art. 8] «Las empresas no podrán
    celebrar contratos de puesta a disposición en los siguientes casos: a) Para sustituir a trabajadores en huelga en la empresa usuaria.» «Cuando en
    los doce meses inmediatamente anteriores a la contratación la empresa haya amortizado los puestos de trabajo que se pretendan cubrir por despido
    improcedente o por las causas previstas en los artículos 50, 51 y 52, apartado c), del Estatuto de los Trabajadores, excepto en los supuestos de
    fuerza mayor. d) Para ceder trabajadores a otras empresas de trabajo temporal.» [L:1994:14 art. da-2] «no podrán celebrarse contratos de puesta a
    disposición para la realización de los siguientes trabajos en actividades de especial peligrosidad» [L:1994:14 art. 12] «sólo será posible para
    la cobertura de un puesto de trabajo respecto del que se haya realizado previamente la preceptiva evaluación de riesgos laborales» -/
def Assignment.allowed (a : Assignment) : Bool :=
  a.couldHireForTerm && !a.replacesStrikers && !a.forbiddenDanger && !a.postCutWithinYear && !a.userIsAgency && a.risksAssessed

/-- How the user undertaking answers for wages, contributions and the compensation at the end. -/
inductive Liability where
  /-- Only after the agency has failed to pay. -/
  | subsidiary
  /-- Together with the agency. -/
  | joint
  deriving DecidableEq, Repr

/-- [L:1994:14 art. 16] «La empresa usuaria responderá subsidiariamente de las obligaciones salariales y de Seguridad Social contraídas con el
    trabajador durante la vigencia del contrato de puesta a disposición, así como de la indemnización económica derivada de la extinción del contrato
    de trabajo. Dicha responsabilidad será solidaria en el caso de que el referido contrato se haya realizado incumpliendo lo dispuesto en los
    artículos 6 y 8 de la presente Ley.» The missing assessment of risks (art. 12) is not among these. -/
def Assignment.userLiability (a : Assignment) (written : Bool) : Liability :=
  if a.couldHireForTerm && !a.replacesStrikers && !a.forbiddenDanger && !a.postCutWithinYear && !a.userIsAgency && written then .subsidiary
  else .joint

/-- FINDING: the user undertaking of an agency is better placed than the principal of a contractor. For an employee lent by a lawful agency it
    answers for the wages only if the agency does not pay; for the wages of a contractor in the same line of business the principal answers at once
    and jointly. On the other hand the agency's user answers for the compensation at the end, the principal by the Statute only for what is wage. -/
theorem lawful_user_answers_second (r : Bool) : (Assignment.mk true false false false false r).userLiability true = .subsidiary := rfl

/-- Whoever lets the employee go on after the assignment has a permanent employee. [L:1994:14 art. 7] «Si a la finalización del plazo de puesta a
    disposición el trabajador continuara prestando servicios en la empresa usuaria, se le considerará vinculado a la misma por un contrato
    indefinido.» -/
def permanentWithUser (assignmentEnds worksOn : Date) : Bool := decide (assignmentEnds < worksOn)

/-- Clauses without effect. [L:1994:14 art. 7] «Será nula la cláusula del contrato de puesta a disposición que prohíba la contratación del trabajador
    por la empresa usuaria a la finalización del contrato de puesta a disposición.» [L:1994:14 art. 12] «Será nula toda cláusula del contrato de
    trabajo que obligue al trabajador a pagar a la empresa de trabajo temporal cualquier cantidad a título de gasto de selección, formación o
    contratación.» -/
inductive Clause where
  | userMayNotHireAfterwards | employeePaysForSelectionOrTraining | other
  deriving DecidableEq, Repr

def Clause.void : Clause → Bool
  | .other => false
  | _ => true

/-- Pay for the days in the user undertaking: that of the post there, never less than the law's minimum by its own rule. [L:1994:14 art. 11] «tendrán
    derecho, durante los períodos de prestación de servicios en las mismas, a la aplicación de las condiciones esenciales de trabajo y empleo que les
    corresponderían de haber sido contratados directamente por la empresa usuaria para ocupar el mismo puesto» «todas las retribuciones económicas,
    fijas o variables, establecidas para el puesto de trabajo a desarrollar en el convenio colectivo aplicable a la empresa usuaria que estén
    vinculadas a dicho puesto de trabajo». `missing`: what the agency still owes. -/
def missing (payOfPostAtUser paidByAgency : NatCents) : NatCents := payOfPostAtUser - paidByAgency

/-- What the employee supplied brings before the representatives of the user undertaking. -/
inductive Complaint where
  | conditionsOfTheWorkThere | againstTheAgency
  deriving DecidableEq, Repr

/-- [L:1994:14 art. 17] «Los trabajadores puestos a disposición tendrán derecho a presentar a través de los representantes de los trabajadores de la
    empresa usuaria reclamaciones en relación con las condiciones de ejecución de su actividad laboral.» «Lo dispuesto en los párrafos anteriores no
    será de aplicación a las reclamaciones del trabajador respecto de la empresa de trabajo temporal de la cual depende.» They may also use canteen,
    transport, nursery and other common services like the user's own employees. -/
def Complaint.throughUsersRepresentatives (c : Complaint) : Bool := c = .conditionsOfTheWorkThere

/-- Compensation at the end of the assignment of an employee hired for a term. [L:1994:14 art. 11] «Cuando el contrato se haya concertado por tiempo
    determinado, y en los mismos supuestos a que hace referencia el artículo 49.1.c) del Estatuto de los Trabajadores, el trabajador tendrá derecho,
    además, a recibir una indemnización económica a la finalización del contrato de puesta a disposición equivalente a la parte proporcional de la
    cantidad que resultaría de abonar doce días de salario por cada año de servicio, o a la establecida en su caso, en la normativa específica que
    sea de aplicación. La indemnización podrá ser prorrateada durante la vigencia del contrato.» Not for a replacement or a training contract, which
    art. 49.1 c) leaves out. Reading adopted: in proportion to the days, as nothing is said of months. -/
def endOfAssignment (dailyPay : NatCents) (daysWorked : Nat) (replacementOrTraining : Bool) : NatCents :=
  if replacementOrTraining then 0 else dailyPay * 12 * daysWorked / 365

/-- Last day to give the representatives of the user the news of the assignment and the basic copy, and for the agency to report the contract to the
    employment office. [L:1994:14 art. 9] «dentro de los diez días siguientes a la celebración» [L:1994:14 art. 10] «en el plazo de los diez días
    siguientes a su celebración» Reading adopted: calendar days for the representatives; the second is a term before an office and is counted there
    in working days. -/
def reportBy (p : Place) (signed : Date) : Date × Date := (civilExpiry signed (.days 10), adminDaysExpiry p signed 10)

/-- Least yearly spending on training of the employees supplied. [L:1994:14 art. 12] «destinar anualmente el 1 por 100 de la masa salarial a la
    formación de los trabajadores contratados para ser cedidos a empresas usuarias, sin perjuicio de la obligación legal de cotizar por formación
    profesional» -/
def trainingBudget (payroll : NatCents) : NatCents := applyBpsFloor 100 payroll

/-- A cleaning contractor whose work ended on 30 June 2026: the principal can be asked for wages until 30 June 2027 and for contributions until 30
    June 2029. Six months, 181 days, through an agency at 60 € a day give 357,04 €. -/
theorem supply_example :
    (Outsourcing.mk .established false true ⟨2026, 6, 30⟩ false).answersUntil .wages = some (some ⟨2027, 6, 30⟩) ∧
    (Outsourcing.mk .established false true ⟨2026, 6, 30⟩ false).answersUntil .contributions = some (some ⟨2029, 6, 30⟩) ∧
    endOfAssignment (euros 60) 181 false = 35704 := by decide

end SpanishLaw.Labour.LabourSupply
