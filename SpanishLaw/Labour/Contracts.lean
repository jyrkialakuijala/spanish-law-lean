import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Days

/-!
# The contract of employment: scope, sources, form, information, nullity

To whom the Workers' Statute applies, what the parties may agree against it, who may be employed, what must be written, what the employer must
tell in writing and when, and what is left of a contract with a void part.

COVERS RDLEG:2015:2 1-10, 17, da-23
COVERS RD:2026:723 2-8, dt-unica
LEFT OUT RDLEG:2015:2 1: work abroad by Spaniards (art. 1.4) and the notion of workplace (art. 1.5)
LEFT OUT RDLEG:2015:2 4, 5: lists of rights and duties without a number; reprisals (art. 4.2 h) are in `Treatment`, competition in Trial
LEFT OUT RDLEG:2015:2 10: work given to a group and contracts with a group
LEFT OUT RDLEG:2015:2 17: preferences and incentives for hiring (art. 17.2 to 17.5), and the liability towards LGTBI persons
LEFT OUT CC 2: when acts begin and cease to hold; cited for the rule on the past alone
LEFT OUT RD:2026:723 2: seamen and fishermen (chapters III and IV); special relations and public employees follow their own acts
LEFT OUT RD:2026:723 8: it says only that the duties of art. 8 of the Statute and those of the decree add to each other

The Statute was changed on 19 November 2026 by Real Decreto-ley 39/2026 (arts. 4, 8.5 and 17.1 here). That act is not among the consolidated texts,
so nothing of it can be quoted or checked here. Read in the gazette, its transitional rules speak only of pay audits and of the information due in
relations of less than four weeks already running on that day. Which contracts the new wording of the other articles binds it does not say: see
`newWordingBinds`.
-/

namespace SpanishLaw.Labour.Contracts

open SpanishLaw.Core

/-- Whether an article of the Statute that was reworded in November 2026 binds, in the new wording in force from `inForce`, a contract concluded on
    `concluded`. For a contract of that day or later it does. For an older one no text decides, neither the Statute nor, as read in the gazette, the
    amending acts: `none`. The Civil Code only bars effects on the past: [CC art. 2] «Las leyes no tendrán efecto retroactivo, si no dispusieren lo
    contrario.» It does not say whether what is still to come of an older contract is the past. The question arises for arts. 12.4 e), 12.5 d),
    14, 21.1 and 59 (19 November, Real Decreto-ley 39/2026) and for arts. 34.8 and 37.3 and 37.6 (26 November, Real Decreto-ley 42/2026), in the
    modules `PartTime`, `Trial`, `Limitation`, `WorkingTime` and `RestAndHolidays`. In arts. 15 and 16 nothing that decides validity was changed.
    The requests of art. 21 bis depend on the day of the request, not on that of the contract. -/
def newWordingBinds (inForce concluded : Date) : Option Bool := if inForce ≤ concluded then some true else none

/-! ## Who is an employee -/

/-- The signs of employment. [RDLEG:2015:2 art. 1] «trabajadores que voluntariamente presten sus servicios retribuidos por cuenta ajena y dentro
    del ámbito de organización y dirección de otra persona, física o jurídica, denominada empleador o empresario» -/
structure Work where
  voluntary : Bool
  paid : Bool
  forAnother : Finding
  underDirection : Finding
  deriving DecidableEq, Repr

/-- What takes work out of the Statute even if it looks like employment. [RDLEG:2015:2 art. 1] -/
inductive Exclusion where
  /-- [RDLEG:2015:2 art. 1] «La relación de servicio de los funcionarios públicos», and staff under administrative rules by a law. -/
  | civilServant
  /-- [RDLEG:2015:2 art. 1] «Las prestaciones personales obligatorias.» -/
  | compulsoryService
  /-- [RDLEG:2015:2 art. 1] «La actividad que se limite, pura y simplemente, al mero desempeño del cargo de consejero o miembro de los órganos de
      administración en las empresas que revistan la forma jurídica de sociedad» -/
  | onlyDirector
  /-- [RDLEG:2015:2 art. 1] «Los trabajos realizados a título de amistad, benevolencia o buena vecindad.» -/
  | friendship
  /-- [RDLEG:2015:2 art. 1] «Los trabajos familiares, salvo que se demuestre la condición de asalariados de quienes los llevan a cabo.» -/
  | family (livesWithEmployer : Bool) (degree : Nat) (shownToBeEmployee : Finding)
  /-- [RDLEG:2015:2 art. 1] «siempre que queden personalmente obligados a responder del buen fin de la operación asumiendo el riesgo y ventura de la
      misma» -/
  | commercialAgentAtOwnRisk
  /-- [RDLEG:2015:2 art. 1] Carriers «al amparo de autorizaciones administrativas de las que sean titulares» «con vehículos comerciales de servicio
      público cuya propiedad o poder directo de disposición ostenten» -/
  | carrierWithOwnLicence
  deriving DecidableEq, Repr

/-- Whether the exclusion holds. [RDLEG:2015:2 art. 1] «Se considerarán familiares, a estos efectos, siempre que convivan con el empresario, el
    cónyuge, los descendientes, ascendientes y demás parientes por consanguinidad o afinidad, hasta el segundo grado inclusive y, en su caso, por
    adopción.» The spouse is entered with degree 0. As long as it is not shown that a relative is an employee, he is excluded. -/
def Exclusion.holds : Exclusion → Bool
  | .family lives degree shown => lives && decide (degree ≤ 2) && !shown.isEstablished
  | _ => true

/-- Whether the Statute governs the work; `none` while a sign is not assessed. -/
def governed (w : Work) (e : Option Exclusion) : Option Bool :=
  if (e.map Exclusion.holds).getD false || !w.voluntary || !w.paid then some false
  else match w.forAnother, w.underDirection with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- The contract is presumed. [RDLEG:2015:2 art. 8] «Se presumirá existente entre todo el que presta un servicio por cuenta y dentro del ámbito
    de organización y dirección de otro y el que lo recibe a cambio de una retribución a aquel.» [RDLEG:2015:2 art. da-23] «se presume incluida en
    el ámbito de esta ley la actividad de las personas que presten servicios retribuidos consistentes en el reparto o distribución de cualquier
    producto de consumo o mercancía, por parte de empleadoras que ejercen las facultades empresariales de organización, dirección y control de forma
    directa, indirecta o implícita, mediante la gestión algorítmica del servicio o de las condiciones de trabajo, a través de una plataforma
    digital. Esta presunción no afecta a lo previsto en el artículo 1.3 de la presente norma.» What the parties call the contract is no element. -/
def presumedEmployment (w : Work) (platformDelivery algorithmicControl : Bool) (e : Option Exclusion) : Bool :=
  !(e.map Exclusion.holds).getD false && w.paid &&
    ((w.forAnother.isEstablished && w.underDirection.isEstablished) || (platformDelivery && algorithmicControl))

/-- For a rider the signs need not be shown one by one; a rider with an exclusion of art. 1.3 is outside all the same. -/
theorem rider_presumed (w : Work) (h : w.paid = true) :
    presumedEmployment w true true none = true ∧ presumedEmployment w true true (some .carrierWithOwnLicence) = false := by
  simp [presumedEmployment, Exclusion.holds, h]

/-- A cousin (fourth degree), or a brother who lives elsewhere, is not a relative for this purpose. -/
theorem relatives : (Exclusion.family true 4 .unassessed).holds = false ∧ (Exclusion.family false 2 .unassessed).holds = false ∧
    (Exclusion.family true 2 .unassessed).holds = true := by decide

/-- Special relations, whose own acts come first.
    [RDLEG:2015:2 art. 2] «Se considerarán relaciones laborales de carácter especial» «la regulación de dichas relaciones laborales respetará los
    derechos básicos reconocidos por la Constitución» -/
inductive SpecialRelation where
  | seniorManager | household | prisoner | athlete | artist | salesAgentWithoutRisk | disabledInSpecialCentre | detainedMinor | medicalResident
  | lawyerInFirm | byLaw
  deriving DecidableEq, Repr

/-! ## Sources, and what cannot be given up -/

/-- A condition of work with a quantity that is the better for the employee the greater it is (pay, days of rest); where less is better, enter
    what is left to the employee. `law` and `agreement` are the floors, if there are any. -/
structure Floors where
  law : Option Nat
  agreement : Option Nat
  deriving DecidableEq, Repr

/-- The condition that holds, given what the contract says.
    [RDLEG:2015:2 art. 3] «Por la voluntad de las partes, manifestada en el contrato de trabajo, siendo su objeto lícito y sin que en ningún caso
    puedan establecerse en perjuicio del trabajador condiciones menos favorables o contrarias a las disposiciones legales y convenios colectivos
    antes expresados.» For one quantity only. Not modelled: a clash between two norms, «que deberán respetar en todo caso los mínimos de derecho
    necesario», settled by «la aplicación de lo más favorable para el trabajador apreciado en su conjunto, y en cómputo anual, respecto de los
    conceptos cuantificables»; and rules from which a collective agreement may depart downwards, for which `law` must be `none`. -/
def Floors.effective (f : Floors) (contract : Nat) : Nat := max contract (max (f.law.getD 0) (f.agreement.getD 0))

/-- The contract can only improve on law and agreement. -/
theorem contract_only_improves (f : Floors) (c d : Nat) (h : c ≤ d) :
    c ≤ f.effective c ∧ f.agreement.getD 0 ≤ f.effective c ∧ f.law.getD 0 ≤ f.effective c ∧ f.effective c ≤ f.effective d := by
  simp only [Floors.effective]; omega

/-- Local and professional custom. [RDLEG:2015:2 art. 3] «Los usos y costumbres solo se aplicarán en defecto de disposiciones legales,
    convencionales o contractuales, a no ser que cuenten con una recepción o remisión expresa.» -/
def customApplies (ruleOfLawAgreementOrContract expressReference : Bool) : Bool := !ruleOfLawAgreementOrContract || expressReference

/-- Where the right given up comes from. -/
inductive RightFrom where
  | mandatoryLaw
  /-- A collective agreement declares it not disposable. -/
  | agreementNotDisposable
  /-- Everything else: a collective agreement that says nothing, or the contract. -/
  | other
  deriving DecidableEq, Repr

/-- Whether a waiver can be valid; the time at which it is made does not matter.
    [RDLEG:2015:2 art. 3] «Los trabajadores no podrán disponer válidamente, antes o después de su adquisición, de los derechos que tengan
    reconocidos por disposiciones legales de derecho necesario. Tampoco podrán disponer válidamente de los derechos reconocidos como indisponibles
    por convenio colectivo.» -/
def waiverPossible (r : RightFrom) : Bool := r = .other

/-- Grounds on which unequal treatment is void. [RDLEG:2015:2 art. 17] «a situaciones de discriminación directa o indirecta desfavorables por razón de
    edad o discapacidad o a situaciones de discriminación directa o indirecta por razón de sexo, origen, incluido el racial o étnico, estado
    civil, condición social, religión o convicciones, ideas políticas, orientación e identidad sexual, expresión de género, características
    sexuales, adhesión o no a sindicatos y a sus acuerdos, vínculos de parentesco con personas pertenecientes a o relacionadas con la empresa y
    lengua dentro del Estado español» -/
inductive Ground where
  | age | disability
  | sex | origin | maritalStatus | socialCondition | religionOrBelief | politicalIdeas | sexualOrientation | sexualIdentity | genderExpression
  | sexCharacteristics | union | kinshipInFirm | languageOfSpain
  deriving DecidableEq, Repr

/-- What an act of the employer or an agreement leads to. -/
structure Treatment where
  ground : Option Ground
  /-- The treatment is worse for the person concerned. -/
  worse : Bool
  /-- It answers a claim made in the firm, before an authority or in court. -/
  reprisal : Bool
  /-- An order to discriminate. -/
  order : Bool
  deriving DecidableEq, Repr

/-- Whether the clause, agreement or decision is void. For age and disability only worse treatment counts, for the other grounds any
    discrimination. [RDLEG:2015:2 art. 17] «Se entenderán nulos y sin efecto los preceptos reglamentarios, las cláusulas de los convenios colectivos,
    los pactos individuales y las decisiones unilaterales del empresario» «Serán igualmente nulas las órdenes de discriminar y las decisiones
    adoptadas por la empresa que supongan un trato desfavorable para las personas trabajadoras como consecuencia de una reclamación formulada ante la
    empresa o del ejercicio de una acción administrativa o judicial dirigida a exigir el cumplimiento de sus derechos laborales.»
    Whether the difference is discrimination is presupposed. Positive action is apart: «la negociación colectiva podrá establecer medidas de acción
    positiva para favorecer el acceso de las mujeres a todas las profesiones» -/
def Treatment.void (t : Treatment) : Bool :=
  t.order || (t.reprisal && t.worse) || match t.ground with
    | some .age | some .disability => t.worse
    | some _ => true
    | none => false

/-- Better treatment for age or disability stands, for another ground it does not. -/
theorem favourable_treatment (g : Ground) :
    (Treatment.mk (some g) false false false).void = false ↔ g = .age ∨ g = .disability := by cases g <;> decide

/-! ## Minors and capacity -/

/-- Kinds of work asked of a young person. -/
inductive YoungWork where
  | ordinary | night | overtime
  /-- Restricted for minors by the rules on risk prevention. -/
  | restricted
  /-- A public show; the permit names the acts. -/
  | publicShow (writtenPermitForActs : Bool)
  deriving DecidableEq, Repr

/-- Whether a person of this age may do the work.
    [RDLEG:2015:2 art. 6] «Se prohíbe la admisión al trabajo a los menores de dieciséis años.» «Los trabajadores menores de dieciocho años no podrán
    realizar trabajos nocturnos ni aquellas actividades o puestos de trabajo respecto a los que se establezcan limitaciones a su contratación»
    «Se prohíbe realizar horas extraordinarias a los menores de dieciocho años.» «La intervención de los menores de dieciséis años en espectáculos
    públicos solo se autorizará en casos excepcionales por la autoridad laboral, siempre que no suponga peligro para su salud ni para su
    formación profesional y humana. El permiso deberá constar por escrito y para actos determinados.» -/
def mayWork (age : Nat) (w : YoungWork) : Bool :=
  match w with
  | .publicShow permit => decide (16 ≤ age) || permit
  | .ordinary => decide (16 ≤ age)
  | .night | .overtime | .restricted => decide (18 ≤ age)

theorem mayWork_mono (a b : Nat) (w : YoungWork) (h : a ≤ b) (k : mayWork a w = true) : mayWork b w = true := by
  cases w with
  | publicShow permit => cases permit <;> simp_all [mayWork] <;> omega
  | _ => simp_all [mayWork] <;> omega

/-- Who may conclude the contract. [RDLEG:2015:2 art. 7] «Quienes tengan plena capacidad de obrar conforme a lo dispuesto en el Código Civil.» «Los
    menores de dieciocho y mayores de dieciséis años, que vivan de forma independiente, con consentimiento de sus padres o tutores, o con
    autorización de la persona o institución que les tenga a su cargo.» Also a grown person of limited capacity with his representative's leave, which
    may be silent: «Si el representante legal de una persona de capacidad limitada la autoriza expresa o tácitamente para realizar un trabajo, queda
    esta también autorizada para ejercitar los derechos y cumplir los deberes que se derivan de su contrato y para su cesación.» Foreigners follow
    their own legislation, an input. Reading adopted: whoever does not live on his own needs the authorization, whoever does needs the consent to
    live so. -/
def mayContract (age : Nat) (fullCapacity livesOnOwnWithConsent authorized : Bool) (foreignerAdmitted : Option Bool) : Bool :=
  foreignerAdmitted.getD true && decide (16 ≤ age) && (fullCapacity || authorized || (decide (age < 18) && livesOnOwnWithConsent))

/-- Limited capacity bars nobody whose representative agrees, at any age from sixteen on. -/
theorem authorized_at_any_age (a : Nat) (h : 16 ≤ a) : mayContract a false false true none = true := by simp [mayContract, h]

theorem no_consent_opens_work_below_sixteen (a : Nat) (h : a < 16) (f l u : Bool) (x : Option Bool) : mayContract a f l u x = false := by
  have : ¬ 16 ≤ a := by omega
  simp [mayContract, this]

/-! ## Form -/

/-- Contracts by their form. -/
inductive Kind where
  | fullTimeIndefinite
  | training | partTime | seasonalPermanent | relief
  /-- For a fixed term of so many days. -/
  | fixedTerm (days : Nat)
  | fisherman | remote | hiredInSpainForAbroad
  /-- Another law asks for writing. -/
  | byOtherLaw
  deriving DecidableEq, Repr

/-- Whether writing is required. [RDLEG:2015:2 art. 8] «El contrato de trabajo se podrá celebrar por escrito o de palabra.» «Deberán constar por
    escrito los contratos de trabajo cuando así lo exija una disposición legal y, en todo caso, los de prácticas y para la formación y el
    aprendizaje, los contratos a tiempo parcial, fijos-discontinuos y de relevo y los contratos para la realización de una obra o servicio
    determinado; también constarán por escrito los contratos por tiempo determinado cuya duración sea superior a cuatro semanas. Deberán constar
    igualmente por escrito los contratos de trabajo de los pescadores, de los trabajadores que trabajen a distancia y de los trabajadores contratados
    en España al servicio de empresas españolas en el extranjero.» -/
def Kind.writing : Kind → Bool
  | .fullTimeIndefinite => false
  | .fixedTerm days => decide (28 < days)
  | _ => true

/-- What an oral contract is taken to be. -/
structure Presumed where
  indefinite : Bool
  fullTime : Bool
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 8] «De no observarse la exigencia de forma escrita, el contrato de trabajo se presumirá celebrado por tiempo indefinido y a
    jornada completa, salvo prueba en contrario que acredite su naturaleza temporal o el carácter a tiempo parcial de los servicios.» `none`: no
    presumption, for the form was kept. The two proofs are independent. -/
def oralEffect (k : Kind) (written provenTemporary provenPartTime : Bool) : Option Presumed :=
  if k.writing && !written then some ⟨!provenTemporary, !provenPartTime⟩ else none

/-- Whether a party can have the contract put in writing: always, whatever its kind and at any time. [RDLEG:2015:2 art. 8] «Cualquiera de las partes
    podrá exigir que el contrato se formalice por escrito, incluso durante el transcurso de la relación laboral.» -/
def mayDemandWriting (_ : Kind) : Bool := true

/-- FINDING: for a fixed term of up to four weeks art. 8 does not ask for writing, yet art. 15 lets a contract be temporary only if the cause, the
    circumstances and their link with the length are set down precisely in the contract. An oral contract for four weeks breaks no rule of form and
    cannot, in practice, meet the rule on cause. (That a spoken contract cannot specify them precisely is the reading made here.)
    [RDLEG:2015:2 art. 15] «Para que se entienda que concurre causa justificada de temporalidad será necesario que se especifiquen con precisión en
    el contrato la causa habilitante de la contratación temporal, las circunstancias concretas que la justifican y su conexión con la duración
    prevista.» The exceptions of that article are in `FixedTerm`: «Sin perjuicio de lo anterior, las personas trabajadoras» «sin
    perjuicio de su celebración cuando concurran las circunstancias de la producción» «sin perjuicio de las particularidades específicas»
    «a excepción de las empresas del sector agrario y agroalimentario» -/
theorem short_term_escapes_the_form (d : Nat) (h : d ≤ 28) :
    (Kind.fixedTerm d).writing = false ∧ oralEffect (.fixedTerm d) false false false = none := by
  have : ¬ 28 < d := by omega
  simp [Kind.writing, oralEffect, this]

/-- Last day for the employer to send the content of a contract, or of its prolongation, to the employment office, and longest time for the basic
    copy to the representatives. [RDLEG:2015:2 art. 8] «en el plazo de los diez días siguientes a su concertación» «en plazo no superior a diez días
    desde la formalización del contrato, a los representantes legales de los trabajadores» The first duty holds «deban o no formalizarse por
    escrito»; the second only for contracts that must be written, «a excepción de los contratos de relación laboral especial de alta dirección sobre
    los que se establece el deber de notificación». Reading adopted for the first: working days, as in every term set to deal with an administration
    in days; for the second calendar days. -/
def notifyOfficeBy (p : Place) (concluded : Date) : Date := adminDaysExpiry p concluded 10

def basicCopyBy (signed : Date) : Date := civilExpiry signed (.days 10)

/-- What may be left out of the basic copy. [RDLEG:2015:2 art. 8] «esta copia básica contendrá todos los datos del contrato a excepción del número
    del documento nacional de identidad o del número de identidad de extranjero, el domicilio, el estado civil, y cualquier otro que, de acuerdo
    con la Ley Orgánica 1/1982, de 5 de mayo, de protección civil del derecho al honor, a la intimidad personal y familiar y a la propia imagen,
    pudiera afectar a la intimidad personal» So the pay is in the copy. -/
inductive Datum where
  | identityNumber | homeAddress | maritalStatus | otherPrivateMatter | pay | duties | duration
  deriving DecidableEq, Repr

def Datum.inBasicCopy : Datum → Bool
  | .pay | .duties | .duration => true
  | _ => false

/-! ## Written information on the essential terms -/

/-- What the employer must tell in writing. [RD:2026:723 art. 3] -/
inductive Item where
  /-- [RD:2026:723 art. 3] «La identidad de las partes que suscriben el contrato de trabajo.» -/
  | parties
  /-- [RD:2026:723 art. 3] «La fecha de comienzo de la relación laboral y, en caso de que se trate de una relación laboral temporal, la fecha de
      finalización o la duración previsible del contrato.» -/
  | startAndEnd
  | workplace
  /-- [RD:2026:723 art. 3] With «la identificación precisa de la causa habilitante» if the contract is temporary. -/
  | workAndCauseOfTerm
  | professionalGroup
  /-- [RD:2026:723 art. 3] «La cuantía del salario base y de cada uno de los complementos salariales, indicados de forma separada, así como su
      periodicidad y método de pago.» -/
  | pay
  /-- [RD:2026:723 art. 3] «El modo de cálculo de los conceptos salariales que sean variables y los criterios que determinan su percepción.» -/
  | variablePay
  | hours | changeOfHours | overtime | holidays
  /-- [RD:2026:723 art. 3] «En caso de que se establezca una distribución irregular de la jornada a lo largo del año»; for
      seasonal contracts the periods of activity, «sin perjuicio de su concreción en el momento del llamamiento» -/
  | irregularHours
  | trialPeriod | training
  /-- [RD:2026:723 art. 3] «En el caso de personas trabajadoras cedidas por empresas de trabajo temporal, la identidad de la empresa usuaria» -/
  | userOfAgencyWorker
  /-- [RD:2026:723 art. 3] «La existencia de sistemas algorítmicos o automatizados de toma de decisiones.» -/
  | automatedDecisions
  | equalityPlan | lgtbiMeasures
  /-- [RD:2026:723 art. 3] «El procedimiento de extinción del contrato, incluidos los requisitos formales y la duración de los plazos de preaviso» -/
  | terminationProcedure
  | collectiveAgreement | socialSecurity
  | casesOfChange
  deriving DecidableEq, Repr

/-- Whether a precise reference to the law, a regulation or the collective agreement is enough.
    [RD:2026:723 art. 3] «La información sobre los extremos a que se refieren las letras f) 1.º, g) 1.º, 2.º, 3.º, 4.º, h), i), n) y p) del apartado
    anterior podrá derivarse de una referencia a las disposiciones legales o reglamentarias o a los convenios colectivos de aplicación que regulen
    dichos extremos, siempre que dicha referencia sea precisa y permita identificar claramente las disposiciones aplicables.» -/
def Item.byReference : Item → Bool
  | .pay | .hours | .changeOfHours | .overtime | .holidays | .trialPeriod | .training | .terminationProcedure | .socialSecurity => true
  | _ => false

/-- How an item was told. -/
inductive Told where
  | inWrittenContract | inDocument
  | byReference (precise : Bool)
  | orally | notAtAll
  deriving DecidableEq, Repr

/-- [RD:2026:723 art. 3] «Esta obligación se entenderá cumplida cuando dicha información figure ya en el contrato de trabajo formalizado por escrito
    que obre en poder de la persona trabajadora. No obstante, cuando el contrato de trabajo formalizado por escrito contenga solo parcialmente
    dicha información, la empresa deberá facilitar por escrito a la persona trabajadora la información restante». Paper or a file:
    [RD:2026:723 art. 6] «en papel o en formato electrónico, siempre que sea accesible para la persona trabajadora, que se pueda almacenar e imprimir
    y que la empresa conserve la prueba de la transmisión o recepción» -/
def Item.fulfilled (i : Item) : Told → Bool
  | .inWrittenContract | .inDocument => true
  | .byReference precise => precise && i.byReference
  | .orally | .notAtAll => false

/-- The variable part of the pay must be explained, even where the collective agreement regulates it. -/
theorem variable_pay_not_by_reference (precise : Bool) :
    Item.variablePay.fulfilled (.byReference precise) = false ∧ Item.pay.fulfilled (.byReference true) = true := by cases precise <;> decide

/-- What the information is about. -/
inductive Occasion where
  | start
  /-- Work abroad, with the length of the stay in days. -/
  | abroad (days : Nat)
  | change
  /-- The change is only one of the rules to which the information refers. -/
  | changeOfReferredRule
  deriving DecidableEq, Repr

inductive Timing where
  | notDue | inTime | late
  /-- Told on the very day of the beginning or of the departure: it is in time only if it came before. -/
  | dependsOnTheHour
  deriving DecidableEq, Repr

/-- A day against an event before which something must be done. -/
def beforeEvent (told event : Date) : Timing := if told < event then .inTime else if event < told then .late else .dependsOnTheHour

/-- Whether information given on day `told` is in time; `event` is the first day of work, the day of departure or the day on which the change takes
    effect.
    [RD:2026:723 art. 7] «con carácter previo al inicio de la relación laboral» «antes de su partida al extranjero» «lo antes posible y, a más tardar,
    el día en que el cambio surta efecto» [RD:2026:723 art. 4] «Lo dispuesto en los apartados anteriores no será de aplicación si la duración de cada
    periodo de trabajo en el extranjero no rebasa las cuatro semanas consecutivas.»
    [RD:2026:723 art. 5] «Dicha información por escrito no será necesaria cuando, de acuerdo con los artículos 3.3 y 4.2, la información se derive de
    una referencia a las disposiciones legales o reglamentarias o a los convenios colectivos que sean de aplicación y se produzca una modificación de
    los mismos.» The length of the contract does not matter: [RD:2026:723 art. 2] «con independencia de su duración» -/
def informedInTime (o : Occasion) (told event : Date) : Timing :=
  match o with
  | .start => beforeEvent told event
  | .abroad days => if days ≤ 28 then .notDue else beforeEvent told event
  | .change => if told ≤ event then .inTime else .late
  | .changeOfReferredRule => .notDue

/-- For relations that already ran on 5 October 2026 the information is due only if it is asked for.
    [RD:2026:723 art. dt-unica] «La empresa deberá facilitar a la persona trabajadora que lo solicite, en el plazo de treinta días hábiles a partir de
    la recepción de la solicitud y siempre que no obrara ya en su poder» -/
def olderRelationBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 30

/-- The day of the change is in time for the change; on the day of the start the hour decides, for the information must come before the work. -/
theorem same_day (d : Date) : informedInTime .change d d = .inTime ∧ informedInTime .start d d = .dependsOnTheHour := by
  have : ¬ d < d := by intro h; exact absurd h (Int.lt_irrefl d.toEpochDays)
  simp [informedInTime, beforeEvent, Date.le_refl, this]

/-! ## A void contract, or a void part of it -/

/-- What becomes of the contract. -/
inductive Outcome where
  /-- The rest stands and is filled up with the rules of art. 3.1. -/
  | restStands
  /-- The work done is paid as under a valid contract. -/
  | payForWorkDone
  | valid
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 9] «Si resultase nula solo una parte del contrato de trabajo, este permanecerá válido en lo restante, y se entenderá completado
    con los preceptos jurídicos adecuados conforme a lo dispuesto en el artículo 3.1.» «En caso de que el contrato resultase nulo, el trabajador podrá
    exigir, por el trabajo que ya hubiese prestado, la remuneración consiguiente a un contrato válido.» Advantages given in return for the void part
    are kept or struck out by the court. -/
def nullity (partVoid wholeVoid : Bool) : Outcome :=
  if wholeVoid then .payForWorkDone else if partVoid then .restStands else .valid

/-- Pay after a nullity for discrimination in pay by sex. [RDLEG:2015:2 art. 9] «En caso de nulidad por discriminación salarial por razón de sexo, el
    trabajador tendrá derecho a la retribución correspondiente al trabajo igual o de igual valor.» -/
def payAfterDiscrimination (paid equalWork : Nat) : Nat := max paid equalWork

/-- A clause below the floor of the law does not bring the contract down: the floor takes its place. -/
theorem void_clause_replaced (lawFloor clause : Nat) (h : clause < lawFloor) :
    nullity true false = .restStands ∧ (Floors.mk (some lawFloor) none).effective clause = lawFloor := by
  refine ⟨rfl, ?_⟩
  simp only [Floors.effective, Option.getD_some, Option.getD_none]; omega

/-- A contract signed on Friday 18 December 2026 goes to the employment office by 5 January; the representatives must have the basic copy on the
    28th. -/
theorem deadlines_example :
    notifyOfficeBy .plain ⟨2026, 12, 18⟩ = ⟨2027, 1, 5⟩ ∧ basicCopyBy ⟨2026, 12, 18⟩ = ⟨2026, 12, 28⟩ := by decide

end SpanishLaw.Labour.Contracts
