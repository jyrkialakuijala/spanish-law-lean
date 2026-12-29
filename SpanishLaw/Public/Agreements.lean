import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Agreements (*convenios*) of public bodies

What an agreement between public bodies, or with a private person, may contain, how long it lasts, when it has effect, how it ends and is settled.

COVERS L:2015:40 47-53
COVERS L:2015:40 da-8
LEFT OUT L:2015:40 47: agreements between regions for services of their own, which follow the regional statutes
LEFT OUT L:2015:40 48: budget rules on the money
LEFT OUT L:2015:40 50: contents of the reports, special rules of regional law, money of the State for later years
LEFT OUT L:2015:40 da-8: the register of public bodies; the adaptation of older agreements in other points than their term
LEFT OUT L:2015:40 52: the default interest itself, a rule of public finance
LEFT OUT L:2015:40 53: powers of the Court of Accounts to ask for more
-/

namespace SpanishLaw.Public.Agreements

open SpanishLaw.Core

/-! ## What it is -/

/-- Who signs. -/
inductive Party where
  /-- The general administration of the State, or a public body or entity linked to it or dependent on it. -/
  | stateAdministration
  /-- Region or municipality with its own bodies, or a public university. -/
  | otherPublic
  | privatePerson
  deriving DecidableEq, Repr

def Party.isPublic : Party → Bool
  | .privatePerson => false
  | _ => true

/-- What the document contains. -/
inductive Content where
  /-- Obligations for a common purpose. -/
  | commonPurpose
  /-- Performance that a contract would procure: works, supplies, services. -/
  | contractPerformance
  /-- Declarations of intention without concrete, enforceable commitments. -/
  | declarationOnly
  /-- *Encomienda de gestión*, or an agreement that ends an administrative procedure. -/
  | managementOrSettlement
  deriving DecidableEq, Repr

inductive Regime where
  /-- *Convenio*: articles 47 to 53. -/
  | agreement
  /-- The law of public contracts. -/
  | publicContract
  /-- *Protocolo general de actuación*: no agreement and no enforceable duty. -/
  | protocol
  /-- None of these: outside this chapter. -/
  | outside
  deriving DecidableEq, Repr

/-- Which rules govern, whatever the title of the document.
    [L:2015:40 art. 47] «Son convenios los acuerdos con efectos jurídicos adoptados por las Administraciones Públicas, los organismos públicos y entidades de derecho público vinculados o dependientes o las Universidades públicas entre sí o con sujetos de derecho privado para un fin común. No
    tienen la consideración de convenios, los Protocolos Generales de Actuación o instrumentos similares que comporten meras declaraciones de intención de contenido general» «siempre que no supongan la formalización de compromisos jurídicos
    concretos y exigibles. Los convenios no podrán tener por objeto prestaciones propias de los contratos. En tal caso, su naturaleza y régimen jurídico se ajustará a lo previsto en la legislación de contratos del sector público.»
    The act on public contracts draws the same line: [L:2017:9 art. 6] «Estarán también excluidos del ámbito de la presente Ley los convenios que celebren las entidades del sector público con personas físicas o jurídicas sujetas al derecho privado, siempre que su
    contenido no esté comprendido en el de los contratos regulados en esta Ley o en normas administrativas especiales.»
    [L:2015:40 art. 48] «Las normas del presente Capítulo no serán de aplicación a las encomiendas de gestión y los acuerdos de terminación convencional de los procedimientos administrativos.» -/
def regime (parties : List Party) (c : Content) : Regime :=
  if !parties.any Party.isPublic then .outside
  else match c with
    | .commonPurpose => .agreement
    | .contractPerformance => .publicContract
    | .declarationOnly => .protocol
    | .managementOrSettlement => .outside

/-- Calling a purchase of services an agreement does not take it out of the law of contracts, even between two public bodies. -/
theorem no_escape_from_contracts (l : List Party) (h : l.any Party.isPublic = true) : regime l .contractPerformance = .publicContract := by simp [regime, h]

/-! ## Validity -/

/-- The text and circumstances of an agreement. -/
structure Agreement where
  parties : List Party
  /-- Agreed first duration in months; `none`: indefinite or silent. -/
  months : Option Nat
  /-- A longer duration that a norm allows, in months. -/
  longerByNorm : Option Nat
  transfersCompetence : Bool
  /-- *Memoria justificativa.* -/
  hasMemorandum : Bool
  statesPartiesAndCompetence : Bool
  statesObjectAndActions : Bool
  statesMoneyByYear : Bool
  statesBreachAndFollowUp : Bool
  /-- It carries a subsidy or delegates a competence to a local body, and breaks the law on subsidies or on local government. -/
  breaksSpecialLaw : Bool
  /-- The signatories can finance what they promise while the agreement lasts. -/
  financiallySustainable : Bool
  hasMoney : Bool
  /-- Sum of what the parties promise to pay, and the cost of the performance. -/
  contributions : NatCents
  cost : NatCents
  deriving DecidableEq, Repr

/-- Longest first duration in months. [L:2015:40 art. 49] «Los convenios deberán tener una duración determinada, que no podrá ser superior a cuatro años, salvo que normativamente se prevea un plazo superior.» -/
def Agreement.maximumMonths (a : Agreement) : Nat := max 48 (a.longerByNorm.getD 0)

def Agreement.durationLawful (a : Agreement) : Bool :=
  match a.months with
  | none => false
  | some m => decide (m ≤ a.maximumMonths)

/-- Last day of an agreement that was in force on 2 October 2016 without a term, or with a tacit extension for an indefinite time; no act of the parties was needed.
    [L:2015:40 art. da-8] «esta adaptación será automática, en lo que se refiere al plazo de vigencia del convenio, por aplicación directa de las reglas previstas en el artículo 49.h).1.º para los convenios que no tuvieran determinado un plazo de vigencia o, existiendo, tuvieran
    establecida una prórroga tácita por tiempo indefinido en el momento de la entrada en vigor de esta Ley. En estos casos el plazo de vigencia del convenio será de cuatro años a contar desde la entrada en vigor de la presente Ley.» -/
def oldAgreementEnds (entryIntoForce : Date) : Date := entryIntoForce.addYears 4

theorem old_open_ended_agreements_are_over : oldAgreementEnds ⟨2016, 10, 2⟩ = ⟨2020, 10, 2⟩ := by decide

/-- What the text must contain. [L:2015:40 art. 49] «deberán incluir, al menos, las siguientes materias: a) Sujetos que suscriben el convenio y la capacidad jurídica con que actúa cada una de las partes. b) La competencia en la que se fundamenta la actuación» «c) Objeto del convenio y
    actuaciones a realizar por cada sujeto para su cumplimiento» «d) Obligaciones y compromisos económicos asumidos por cada una de las partes, si los hubiera, indicando su distribución temporal por anualidades» «e) Consecuencias aplicables
    en caso de incumplimiento» «f) Mecanismos de seguimiento, vigilancia y control» -/
def Agreement.complete (a : Agreement) : Bool :=
  a.statesPartiesAndCompetence && a.statesObjectAndActions && a.statesBreachAndFollowUp && (!a.hasMoney || a.statesMoneyByYear)

/-- Whether an agreement meets the requirements of the chapter. What a missing one does to the validity the chapter does not say.
    [L:2015:40 art. 48] «sin que ello pueda suponer cesión de la titularidad de la competencia» «Las aportaciones financieras que se comprometan a realizar los firmantes no podrán ser superiores a los gastos derivados de la ejecución del convenio.» «Los convenios que incluyan compromisos financieros deberán ser financieramente sostenibles, debiendo quienes los suscriban tener capacidad para financiar los asumidos durante la vigencia del convenio.»
    «Cuando el convenio instrumente una subvención deberá cumplir con lo previsto en la Ley 38/2003» «cuando el convenio tenga por objeto la delegación de competencias en una Entidad Local, deberá cumplir con lo dispuesto en Ley 7/1985»
    [L:2015:40 art. 50] «será necesario que el convenio se acompañe de una memoria justificativa donde se analice su necesidad y oportunidad, su impacto económico, el carácter no contractual de la actividad en cuestión» -/
def Agreement.lawful (a : Agreement) : Bool :=
  a.durationLawful && a.complete && a.hasMemorandum && !a.transfersCompetence && !a.breaksSpecialLaw && (!a.hasMoney || (a.financiallySustainable && decide (a.contributions ≤ a.cost)))

/-- An agreement of indefinite duration is never lawful. -/
theorem no_indefinite_agreement (a : Agreement) (h : a.months = none) : a.lawful = false := by simp [Agreement.lawful, Agreement.durationLawful, h]

/-- Nobody may earn on an agreement: contributions above the cost make it unlawful. -/
theorem no_profit (a : Agreement) (m : a.hasMoney = true) (h : ¬ a.contributions ≤ a.cost) : a.lawful = false := by simp [Agreement.lawful, m, h]

/-- Whether an extension is lawful. `added`: months of all extensions together. `agreedOn`, `end_`: the day of the agreement and the last day of the first period.
    [L:2015:40 art. 49] «En cualquier momento antes de la finalización del plazo previsto en el apartado anterior, los firmantes del convenio podrán acordar unánimemente su prórroga por un periodo de hasta cuatro años adicionales o su extinción.»
    Readings adopted: four years are the most that all extensions together may add; the last day still belongs to the term, so an extension agreed on it is in time. -/
def extensionLawful (unanimous : Bool) (agreedOn end_ : Date) (added : Nat) : Prop := unanimous = true ∧ agreedOn ≤ end_ ∧ added ≤ 48

instance (u : Bool) (a e : Date) (n : Nat) : Decidable (extensionLawful u a e n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Without a norm that allows more, an agreement ends after eight years at the latest. -/
theorem eight_years_at_most (a : Agreement) (m n : Nat) (u : Bool) (x y : Date) (k : a.months = some m) (h : a.durationLawful = true)
    (l : a.longerByNorm = none) (e : extensionLawful u x y n) : m + n ≤ 96 := by
  have h1 : m ≤ 48 := by simpa [Agreement.durationLawful, k, Agreement.maximumMonths, l] using h
  have := e.2.2; omega

/-- An extension agreed after the last day comes too late: the agreement has already ended. -/
theorem no_revival (u : Bool) (a e : Date) (n : Nat) (h : ¬ a ≤ e) : ¬ extensionLawful u a e n := fun k => h k.2.1

/-- Whether the contents may be changed. `clause`: what the agreement itself provides for changes. [L:2015:40 art. 49] «A falta de regulación expresa la modificación del contenido del convenio requerirá acuerdo unánime de los firmantes.» -/
def changeLawful (clause : Option Bool) (unanimous : Bool) : Bool := clause.getD unanimous

/-! ## Effect -/

/-- Day from which the agreement binds and has effect; `none`: signed by the State and not yet registered.
    [L:2015:40 art. 48] «Los convenios se perfeccionan por la prestación del consentimiento de las partes. Los convenios suscritos por la Administración General del Estado o alguno de sus organismos públicos o entidades de derecho público vinculados o dependientes resultarán eficaces
    una vez inscritos, en el plazo de 5 días hábiles desde su formalización, en el Registro Electrónico estatal de Órganos e Instrumentos de Cooperación del sector público estatal, al que se refiere la disposición adicional séptima. Asimismo, serán
    publicados en el plazo de 10 días hábiles desde su formalización en el “Boletín Oficial del Estado”, sin perjuicio de su publicación facultativa en el boletín oficial de la comunidad autónoma o de la provincia» -/
def effectiveFrom (parties : List Party) (signed : Date) (registered : Option Date) : Option Date :=
  if parties.contains .stateAdministration then registered else some signed

/-- Publication is a duty, but the effect does not wait for it: only the register counts. -/
def publicationBy (p : Place) (signed : Date) : Date := adminDaysExpiry p signed 10
def registrationBy (p : Place) (signed : Date) : Date := adminDaysExpiry p signed 5

theorem state_agreement_waits_for_register (l : List Party) (s : Date) (h : l.contains .stateAdministration = true) : effectiveFrom l s none = none := by
  simp only [effectiveFrom, h, ite_true]

/-- What the State needs before it signs, changes, extends or ends an agreement by consent. `standardText`: a model on which the legal service has already reported. `otherReports`: every other compulsory report is in the file, as that of the ministry of
    territorial policy on some agreements with regions and local bodies.
    [L:2015:40 art. 50] «a) El informe de su servicio jurídico, que deberá emitirse en un plazo máximo de siete días hábiles desde su solicitud» «No será necesario solicitar este informe cuando el convenio se ajuste a un modelo normalizado informado previamente por el servicio
    jurídico que corresponda.» «c) La autorización previa del Ministerio de Hacienda y Función Pública para su firma, modificación, prórroga y resolución por mutuo acuerdo entre las partes» «En todo caso dicha autorización deberá emitirse e
    incorporarse al expediente antes de proceder al perfeccionamiento del convenio.» «deberán emitirse e incorporarse al expediente todos los informes preceptivos antes de proceder al perfeccionamiento del convenio» -/
def stateMaySign (legalReport standardText otherReports financeAuthorisation exemptFromAuthorisation : Bool) : Bool :=
  (legalReport || standardText) && otherReports && (financeAuthorisation || exemptFromAuthorisation)

/-- FINDING: art. 50.2.c lets the procedure go on when the Ministry has not answered in seven working days and in the same paragraph forbids to conclude the agreement before the authorisation is in the file. The other steps may go on, but the last one cannot be taken: whatever the time limit says, the silence of the Ministry blocks the agreement, and the article gives no way out.
    [L:2015:40 art. 50] «que deberá emitirse en un plazo máximo de siete días hábiles desde la solicitud, transcurridos los cuales se continuará la tramitación. En todo caso dicha autorización deberá emitirse e incorporarse al expediente antes de proceder al
    perfeccionamiento del convenio» -/
theorem silence_of_the_ministry_is_no_authorisation (r s o : Bool) : stateMaySign r s o false false = false := by simp [stateMaySign]

/-- Whether it must be sent to the Court of Accounts or the regional audit body, and until when. [L:2015:40 art. 53] «Dentro de los tres meses siguientes a la suscripción de cualquier convenio cuyos compromisos económicos asumidos superen los 600.000 euros, estos deberán remitirse
    electrónicamente al Tribunal de Cuentas u órgano externo de fiscalización de la Comunidad Autónoma, según corresponda.» -/
def auditBy (p : Place) (signed : Date) (commitments : NatCents) : Option Date :=
  if euros 600000 < commitments then some (adminExpiry p signed (.months 3)) else none

theorem audit_only_above : auditBy .plain ⟨2026, 3, 2⟩ (euros 600000) = none ∧ auditBy .plain ⟨2026, 3, 2⟩ (euros 600000 + 1) = some ⟨2026, 6, 2⟩ := by decide

/-! ## End and settlement -/

/-- Causes for which it ends. [L:2015:40 art. 51] «Los convenios se extinguen por el cumplimiento de las actuaciones que constituyen su objeto o por incurrir en causa de resolución.» «a) El transcurso del plazo de vigencia del convenio sin haberse acordado la prórroga del mismo. b) El acuerdo unánime de todos los firmantes. c) El incumplimiento de las obligaciones y compromisos asumidos por parte de alguno de los
    firmantes.» «d) Por decisión judicial declaratoria de la nulidad del convenio. e) Por cualquier otra causa distinta de las anteriores prevista en el convenio o en otras leyes.» -/
inductive Cause where
  /-- What it was made for has been done. -/
  | fulfilment
  | term | unanimous | courtNullity | ownClauseOrLaw
  /-- `demanded`: a request to perform within a time was sent; `persists`: the time passed without performance; `notified`: the cause was notified to the parties. -/
  | breach (demanded persists notified : Bool)
  /-- One party no longer wants it, without any clause for that. -/
  | unilateralWish
  deriving DecidableEq, Repr

/-- [L:2015:40 art. 51] «cualquiera de las partes podrá notificar a la parte incumplidora un requerimiento para que cumpla en un determinado plazo» «Si trascurrido el plazo indicado en el requerimiento persistiera el incumplimiento, la parte que lo dirigió notificará a las partes
    firmantes la concurrencia de la causa de resolución y se entenderá resuelto el convenio.» -/
def Cause.ends : Cause → Bool
  | .breach d p n => d && p && n
  | .unilateralWish => false
  | _ => true

/-- A breach does not end the agreement without a demand first. -/
theorem breach_needs_a_demand (p n : Bool) : Cause.ends (.breach false p n) = false := rfl

/-- Compensation for the breach. [L:2015:40 art. 51] «La resolución del convenio por esta causa podrá conllevar la indemnización de los perjuicios causados si así se hubiera previsto.» -/
def compensationPossible (providedInAgreement : Bool) : Bool := providedInAgreement

/-- Settlement with one party that performs with money of the others: what it gives back, and what the others still owe.
    [L:2015:40 art. 52] «Si de la liquidación resultara que el importe de las actuaciones ejecutadas por alguna de las partes fuera inferior a los fondos que la misma hubiera recibido del resto de partes del convenio para financiar dicha ejecución, aquella deberá reintegrar a estas el
    exceso que corresponda a cada una» «con el límite máximo de las cantidades que cada una de ellas se hubiera comprometido a aportar en virtud del convenio. En ningún caso las partes del convenio tendrán derecho a exigir al resto cuantía alguna que
    supere los citados límites máximos.» -/
structure Settlement where
  executed : Nat
  received : Nat
  promised : Nat
  deriving DecidableEq, Repr

def Settlement.givesBack (s : Settlement) : Nat := s.received - s.executed
def Settlement.stillOwed (s : Settlement) : Nat := min s.executed s.promised - s.received

/-- Never both at once. -/
theorem one_direction_only (s : Settlement) : s.givesBack = 0 ∨ s.stillOwed = 0 := by
  simp only [Settlement.givesBack, Settlement.stillOwed]; omega

/-- In the end the performing party has received the cost, cut at what was promised, if it had not received more than was promised. -/
theorem settlement_conserves (s : Settlement) (h : s.received ≤ s.promised) :
    s.received - s.givesBack + s.stillOwed = min s.executed s.promised := by
  simp only [Settlement.givesBack, Settlement.stillOwed]; omega

/-- Costs above the promise stay with the party that performs. -/
theorem overrun_stays (s : Settlement) (h : s.received ≤ s.promised) (k : s.promised ≤ s.executed) : s.received + s.stillOwed = s.promised := by
  simp only [Settlement.stillOwed]; omega

/-- Last day to pay back or to pay the difference, one month after the settlement was approved. A judgment of the Constitutional Court (132/2018) declared these months contrary to the division of powers in the terms of its reasons, so where a region or a
    municipality is a party without the State the answer is `none`. [L:2015:40 art. 52] «en el plazo máximo de un mes desde que se hubiera aprobado la liquidación» «en el plazo de un mes desde la aprobación de la liquidación» -/
def settlementBy (p : Place) (parties : List Party) (approved : Date) : Option Date :=
  if parties.contains .stateAdministration then some (adminExpiry p approved (.months 1)) else none

/-- Whether work in progress may be finished after the end. [L:2015:40 art. 52] «podrán acordar la continuación y finalización de las actuaciones en curso que consideren oportunas, estableciendo un plazo improrrogable para su finalización» «No obstante lo anterior, si cuando concurra
    cualquiera de las causas de resolución del convenio existen actuaciones en curso de ejecución» -/
def mayFinish (inProgress agreed fixedDeadline : Bool) : Bool := inProgress && agreed && fixedDeadline

end SpanishLaw.Public.Agreements
