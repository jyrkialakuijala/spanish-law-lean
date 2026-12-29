import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Equal treatment at work, harassment, disability

What discrimination is, who has to prove what, what follows, and the quota of jobs for persons with disabilities. Equality plans are in `EqualityPlans`, pay between women and men in `EqualPay`.

COVERS LO:2007:3 3-13, 43, 48
COVERS L:2022:15 2-4, 6-9, 25-30
COVERS L:2003:62 28, 34
LEFT OUT L:2003:62 28, 34: work for oneself, membership of professional bodies
COVERS RDLEG:2013:1 4, 35-37, 40, 42
COVERS RD:2005:364 1-3
LEFT OUT LO:2007:3 3, 4, 7, 11, 43: principle, measures of public powers, criminal law
LEFT OUT L:2022:15 2, 3, 7, 8, 28: fields other than work, instructions of the authorities, interpretation
LEFT OUT L:2022:15 6: segregation in schools, penal acts
LEFT OUT RD:2020:901 2: plans; see `EqualityPlans`
LEFT OUT L:2022:15 29: which associations may sue for a victim
LEFT OUT RDLEG:2013:1 4, 35-37: how disability is officially recognized, protected employment
LEFT OUT RDLEG:2015:2 17: preferences set by law or by the Government
LEFT OUT RD:2005:364 1, 2, 3: papers for the request
-/

namespace SpanishLaw.Labour.Equality

open SpanishLaw.Core

/-! ## Discrimination -/

/-- Grounds named by the general act; the list is open.
    [L:2022:15 art. 2] «por razón de nacimiento, origen racial o étnico, sexo, religión, convicción u opinión, edad, discapacidad, orientación o identidad sexual, expresión de género, enfermedad o condición de salud, estado serológico
    y/o predisposición genética a sufrir patologías y trastornos, lengua, situación socioeconómica, o cualquier otra condición o circunstancia personal o social»
    [RDLEG:2015:2 art. 17] «adhesión o no a sindicatos y a sus acuerdos, vínculos de parentesco con personas pertenecientes a o relacionadas con la empresa» -/
inductive Reason where
  | sex | pregnancyOrMaternity | raceOrOrigin | birth | religionOrBelief | age | disability | sexualOrientation | genderIdentityOrExpression | illnessOrHealth | geneticPredisposition | language | socialSituation
  | unionMembership | kinshipInTheFirm | otherPersonalCircumstance
  /-- a reason that has nothing to do with the person, such as the quality of the work -/
  | noneOfThem
  deriving DecidableEq, Repr
def Reason.isProtected : Reason → Bool
  | .noneOfThem => false
  | _ => true

/-- Grounds with a stricter act of their own at work: for sex the act of 2007, for race, religion, disability, age and sexual orientation the act of 2003. The general act of 2022 leaves stricter protection standing.
    [L:2003:62 art. 34] «por razón del origen racial o étnico, la religión o convicciones, la discapacidad, la edad o la orientación sexual»
    [L:2022:15 art. 7] «no perjudica las disposiciones más favorables establecidas en otras normas, debiendo prevalecer el régimen jurídico que mejor garantice la no discriminación»
    [L:2022:15 art. 3] «sin perjuicio de los regímenes específicos más favorables establecidos en la normativa estatal o autonómica» -/
inductive Regime where
  | sex | act2003 | generalAct
  deriving DecidableEq, Repr
def Reason.regime : Reason → Regime
  | .sex | .pregnancyOrMaternity => .sex
  | .raceOrOrigin | .religionOrBelief | .age | .disability | .sexualOrientation => .act2003
  | _ => .generalAct

/-- How it happened.
    [L:2022:15 art. 6] «sea, haya sido o pudiera ser tratada de manera menos favorable que otras en situación análoga o comparable» «aparentemente neutros ocasiona o puede ocasionar a una o varias personas una desventaja particular» «debido
    a su relación con otra sobre la que concurra alguna de las causas» «aquella que se funda en una apreciación incorrecta acerca de las características de la persona» «Es discriminatoria toda inducción, orden o instrucción de
    discriminar» «cualquier conducta realizada por razón de alguna de las causas de discriminación previstas en la misma, con el objetivo o la consecuencia de atentar contra la dignidad de una persona»
    [L:2022:15 art. 4] «la denegación de ajustes razonables» -/
inductive Manner where
  | direct | indirect | byAssociation | byMistake | harassment | order | retaliation | accommodationRefused
  deriving DecidableEq, Repr

/-- What the employer can bring forward; each is assessed. -/
structure Defence where
  legitimateAim : Bool
  necessaryAndProportionate : Bool
  /-- the trait is an essential and decisive requirement of the very work -/
  essentialRequirement : Bool
  /-- the treatment concerns access to a job, or the training needed for it -/
  accessToWork : Bool
  deriving DecidableEq, Repr

/-- Whether the treatment can be justified. Harassment, orders and retaliation never. Direct discrimination at work by the grounds with an act of their own only by the essential requirement of the work, and by sex even that only for access; unfavourable treatment for pregnancy is direct discrimination by sex. Preferences set by law, such as for age, are not modelled.
    [L:2003:62 art. 34] «dicha característica constituya un requisito profesional esencial y determinante, siempre que el objetivo sea legítimo y el requisito proporcionado»
    [LO:2007:3 art. 5] «No constituirá discriminación en el acceso al empleo, incluida la formación necesaria, una diferencia de trato basada en una característica relacionada con el sexo»
    [LO:2007:3 art. 5] «dicha característica constituya un requisito profesional esencial y determinante, siempre y cuando el objetivo sea legítimo y el requisito proporcionado»
    [LO:2007:3 art. 6] «salvo que dicha disposición, criterio o práctica puedan justificarse objetivamente en atención a una finalidad legítima y que los medios para alcanzar dicha finalidad sean necesarios y adecuados»
    [LO:2007:3 art. 8] «Constituye discriminación directa por razón de sexo todo trato desfavorable a las mujeres relacionado con el embarazo o la maternidad.»
    [LO:2007:3 art. 7] «Se considerarán en todo caso discriminatorios el acoso sexual y el acoso por razón de sexo.»
    [L:2022:15 art. 4] «No se considera discriminación la diferencia de trato basada en alguna de las causas previstas en el apartado 1 del artículo 2 de esta ley derivada de una disposición, conducta, acto, criterio o práctica que pueda
    justificarse objetivamente por una finalidad legítima y como medio adecuado, necesario y proporcionado para alcanzarla.» -/
def justified (r : Reason) (m : Manner) (d : Defence) : Bool := match m with
  | .harassment | .order | .retaliation => false
  | .indirect => d.legitimateAim && d.necessaryAndProportionate
  | .accommodationRefused => false
  | _ => d.legitimateAim && d.necessaryAndProportionate && match r.regime with
    | .sex => d.essentialRequirement && d.accessToWork
    | .act2003 => d.essentialRequirement
    | .generalAct => true

def discriminates (r : Reason) (m : Manner) (d : Defence) : Bool := r.isProtected && !justified r m d

/-- The general act lets direct discrimination be justified by any legitimate aim pursued with proportionate means; the older acts ask for an essential requirement of the work. The same treatment is lawful by language and unlawful by sex or by age. -/
theorem older_acts_guard_more : discriminates .sex .direct ⟨true, true, false, true⟩ = true ∧ discriminates .age .direct ⟨true, true, false, true⟩ = true ∧ discriminates .language .direct ⟨true, true, false, true⟩ = false := by decide

/-- Sex can be a requirement for getting a job, never a ground to end one. -/
theorem sex_never_justifies_dismissal (d : Defence) (h : d.accessToWork = false) : discriminates .sex .direct d = true := by
  simp [discriminates, justified, Reason.isProtected, Reason.regime, h]

theorem harassment_has_no_defence (r : Reason) (d : Defence) (h : r.isProtected = true) : discriminates r .harassment d = true := by simp [discriminates, justified, h]

/-- When several grounds meet, each needs its own justification.
    [L:2022:15 art. 6] «la motivación de la diferencia de trato, en los términos del apartado segundo del artículo 4, debe darse en relación con cada uno de los motivos de discriminación» -/
def discriminatesMultiple (m : Manner) (l : List (Reason × Defence)) : Bool := l.any fun x => discriminates x.1 m x.2

/-- Illness: only what treatment, the real limits of the work or public health demand.
    [L:2022:15 art. 2] «La enfermedad no podrá amparar diferencias de trato distintas de las que deriven del propio proceso de tratamiento de la misma, de las limitaciones objetivas que imponga para el ejercicio de determinadas actividades o
    de las exigidas por razones de salud pública.» -/
def illnessJustifies (fromTreatment objectiveLimitForTheWork publicHealth : Bool) : Bool := fromTreatment || objectiveLimitForTheWork || publicHealth

/-- Questions to an applicant.
    [L:2022:15 art. 9] «El empleador no podrá preguntar sobre las condiciones de salud del aspirante al puesto.» -/
inductive Question where
  | health | qualifications | experience
  deriving DecidableEq, Repr
def Question.allowed : Question → Bool
  | .health => false
  | _ => true

/-! ## Harassment -/

/-- Sexual harassment needs a sexual nature; by reason of sex, a bearing on the sex of the person. Purpose or effect is enough: no intent is needed.
    [LO:2007:3 art. 7] «cualquier comportamiento, verbal o físico, de naturaleza sexual que tenga el propósito o produzca el efecto de atentar contra la dignidad de una persona, en particular cuando se crea un entorno intimidatorio,
    degradante u ofensivo» «cualquier comportamiento realizado en función del sexo de una persona, con el propósito o el efecto de atentar contra su dignidad y de crear un entorno intimidatorio, degradante u ofensivo» «El condicionamiento
    de un derecho o de una expectativa de derecho a la aceptación de una situación constitutiva de acoso sexual o de acoso por razón de sexo se considerará también acto de discriminación por razón de sexo.» -/
structure Conduct where
  sexualNature : Bool
  becauseOfSex : Bool
  againstDignity : Bool            -- in purpose or in effect
  hostileEnvironment : Bool
  deriving DecidableEq, Repr
def Conduct.sexualHarassment (c : Conduct) : Bool := c.sexualNature && c.againstDignity
def Conduct.harassmentBySex (c : Conduct) : Bool := c.becauseOfSex && c.againstDignity && c.hostileEnvironment

/-- One act can be sexual harassment without a hostile environment (there only "in particular"); harassment by reason of sex needs both the attack on dignity and the environment. -/
theorem environment_matters_only_for_one : (Conduct.mk true false true false).sexualHarassment = true ∧ (Conduct.mk false true true false).harassmentBySex = false := by decide

/-- Every employer, of any size, must prevent it and have a way to complain.
    [LO:2007:3 art. 48] «Las empresas deberán promover condiciones de trabajo que eviten la comisión de delitos y otras conductas contra la libertad sexual y la integridad moral en el trabajo, incidiendo especialmente en el acoso sexual y el
    acoso por razón de sexo, incluidos los cometidos en el ámbito digital.»
    [RD:2020:901 art. 2] «con independencia del número de personas trabajadoras en plantilla» «arbitrar procedimientos específicos para su prevención y para dar cauce a las denuncias o reclamaciones» -/
def harassmentProcedureNeeded (_workers : Nat) : Bool := true

/-- Only the harassed person may sue for sexual harassment or harassment by reason of sex.
    [LO:2007:3 art. 12] «La persona acosada será la única legitimada en los litigios sobre acoso sexual y acoso por razón de sexo.» -/
def maySueForHarassment (isTheVictim : Bool) : Bool := isTheVictim

/-! ## Proof -/

inductive Court where
  | labourOrCivil | administrativeReview | criminal | sanctioningProcedure
  deriving DecidableEq, Repr

/-- Who carries the burden once the claimant has shown grounded signs: the other side, but not in criminal cases and, for the general act, not in proceedings to impose a sanction.
    [L:2022:15 art. 30] «cuando la parte actora o el interesado alegue discriminación y aporte indicios fundados sobre su existencia, corresponderá a la parte demandada o a quien se impute la situación discriminatoria la aportación de una
    justificación objetiva y razonable, suficientemente probada, de las medidas adoptadas y de su proporcionalidad» «no será de aplicación a los procesos penales ni a los procedimientos administrativos sancionadores»
    [LO:2007:3 art. 13] «corresponderá a la persona demandada probar la ausencia de discriminación en las medidas adoptadas y su proporcionalidad» «no será de aplicación a los procesos penales» -/
def burdenOnDefendant (groundedSigns : Bool) : Court → Bool
  | .labourOrCivil | .administrativeReview => groundedSigns
  | _ => false

/-- The claim succeeds: discrimination proved, or signs that the employer has not explained. -/
def claimSucceeds (c : Court) (proved groundedSigns defendantProvedOtherReason : Bool) : Bool := proved || (burdenOnDefendant groundedSigns c && !defendantProvedOtherReason)

/-- The same signs that win a lawsuit against the employer are not enough to fine him. -/
theorem signs_win_but_do_not_fine : claimSucceeds .labourOrCivil false true false = true ∧ claimSucceeds .sanctioningProcedure false true false = false := by decide

/-! ## Consequences -/

/-- [L:2022:15 art. 26] «Son nulos de pleno derecho las disposiciones, actos o cláusulas de los negocios jurídicos que constituyan o causen discriminación»
    [LO:2007:3 art. 10] «se considerarán nulos y sin efecto, y darán lugar a responsabilidad a través de un sistema de reparaciones o indemnizaciones que sean reales, efectivas y proporcionadas al perjuicio sufrido»
    [L:2022:15 art. 27] «Acreditada la discriminación se presumirá la existencia de daño moral» -/
structure Outcome where
  actVoid : Bool
  moralHarmPresumed : Bool
  materialHarmNeedsProof : Bool
  deriving DecidableEq, Repr
def outcome (discriminated : Bool) : Outcome := ⟨discriminated, discriminated, true⟩

/-- The employer answers for what others do within his organization if he did nothing to detect, prevent and stop it.
    [L:2022:15 art. 27] «Serán igualmente responsables del daño causado las personas empleadoras o prestadoras de bienes y servicios cuando la discriminación, incluido el acoso, se produzca en su ámbito de organización o dirección y no hayan
    cumplido las obligaciones previstas en el apartado 1 del artículo 25.»
    [L:2022:15 art. 25] «métodos o instrumentos suficientes para su detección, la adopción de medidas preventivas, y la articulación de medidas adecuadas para el cese de las situaciones discriminatorias» -/
def employerLiable (hisOwnAct withinHisOrganization detectionPreventionAndStop : Bool) : Bool := hisOwnAct || (withinHisOrganization && !detectionPreventionAndStop)

/-- Retaliation after a claim is void, also for a claim inside the firm only.
    [RDLEG:2015:2 art. 17] «Serán igualmente nulas las órdenes de discriminar y las decisiones adoptadas por la empresa que supongan un trato desfavorable para las personas trabajadoras como consecuencia de una reclamación formulada ante la
    empresa o del ejercicio de una acción administrativa o judicial dirigida a exigir el cumplimiento de sus derechos laborales.»
    [LO:2007:3 art. 9] «cualquier trato adverso o efecto negativo que se produzca en una persona como consecuencia de la presentación por su parte de queja, reclamación, denuncia, demanda o recurso» -/
def retaliationVoid (adverse becauseOfClaim : Bool) : Bool := adverse && becauseOfClaim

/-- Preference for the less represented sex, by collective agreement and only between equally suitable candidates.
    [RDLEG:2015:2 art. 17] «de modo que, en igualdad de condiciones de idoneidad, tengan preferencia para ser contratadas las personas del sexo menos representado en el grupo profesional de que se trate» -/
def preferenceAllowed (inCollectiveAgreement equallySuitable sexLessRepresented : Bool) : Bool := inCollectiveAgreement && equallySuitable && sexLessRepresented

/-! ## Disability -/

/-- Who counts as a person with a disability of at least 33 per cent. Dependency grade I is put on a par with 33 per cent, II and III with 65, only where a rule says so.
    [RDLEG:2013:1 art. 4] «un grado de discapacidad igual o superior al 33 por ciento» «una pensión de incapacidad permanente en el grado de total, absoluta o gran invalidez» «a las que se les haya reconocido oficialmente una situación de dependencia
    en grado I, así como una discapacidad del 65 por ciento a las personas a las que se les haya reconocido oficialmente una situación de dependencia en grado II y III. Esta asimilación provocará efectos exclusivamente en los ámbitos previstos por
    ley o por otras normas que expresamente la contemplen» -/
structure Person where
  degree : Nat                      -- recognized, in per cent
  pensionTotalOrHigher : Bool       -- permanent incapacity: total, absolute or great; for civil servants of the old scheme, a pension for permanent incapacity for the service
  deriving DecidableEq, Repr
def Person.disabled (p : Person) : Bool := decide (33 ≤ p.degree) || p.pensionTotalOrHigher

/-- Adapting the post; from 23 October 2026 also for spouses, partners and relatives to the second degree who care for the person.
    [RDLEG:2013:1 art. 40] «Las empresas están obligadas a adoptar las medidas adecuadas para la adaptación del puesto de trabajo y la accesibilidad de la empresa, en función de las necesidades de cada situación concreta, con el fin de permitir a las
    personas con discapacidad, a sus cónyuges o sus parejas de hecho y a sus familiares hasta el segundo grado por consanguinidad que realicen labores de cuidado acceder al empleo» «salvo que esas medidas supongan una carga excesiva para el
    empresario» «si es paliada en grado suficiente mediante las medidas, ayudas o subvenciones públicas» -/
def adaptationDue (isDisabled isCarerPartnerOrRelative excessiveBurdenAfterAid : Bool) : Bool := (isDisabled || isCarerPartnerOrRelative) && !excessiveBurdenAfterAid

/-- Quota. Workers lent by an agency count too.
    [RDLEG:2013:1 art. 42] «Las empresas públicas y privadas que empleen a un número de 50 o más trabajadores vendrán obligadas a que de entre ellos, al menos, el 2 por 100 sean trabajadores con discapacidad.» «sobre la plantilla total de la empresa
    correspondiente, cualquiera que sea el número de centros de trabajo de aquélla y cualquiera que sea la forma de contratación laboral» «Igualmente se entenderá que estarán incluidos en dicho cómputo los trabajadores con discapacidad que se
    encuentren en cada momento prestando servicios» «De manera excepcional, las empresas públicas y privadas podrán quedar exentas de esta obligación, de forma parcial o total» -/
def quotaMet (workers disabledWorkers : Nat) : Bool := decide (workers < 50) || decide (2 * workers ≤ 100 * disabledWorkers)

/-- Least number that meets the quota. -/
def quota (workers : Nat) : Nat := if workers < 50 then 0 else (2 * workers + 99) / 100

theorem quota_is_least (w d : Nat) : quotaMet w d = true ↔ quota w ≤ d := by
  unfold quotaMet quota; split <;> simp <;> omega

/-- "At least 2 per cent" leaves no room for rounding down: a firm of 51 needs two persons, since one is only 1.96 per cent. -/
theorem fifty_one_needs_two : quota 50 = 1 ∧ quota 51 = 2 ∧ quota 100 = 2 ∧ quota 49 = 0 := by decide

/-- What a firm may do instead, in money for the year and each person not hired: `iprem` is the yearly public index of income.
    [RD:2005:364 art. 2] «al menos, tres veces el indicador público de renta de efectos múltiples (IPREM) anual por cada trabajador con discapacidad dejado de contratar por debajo de la cuota del dos por ciento» «al menos, de un importe de 1,5 veces el
    IPREM anual por cada trabajador con discapacidad dejado de contratar» -/
inductive Alternative where
  | contractWithSpecialCentreOrSelfEmployed | labourEnclave | donation
  deriving DecidableEq, Repr
def Alternative.cost (iprem : NatCents) (missing : Nat) : Alternative → NatCents
  | .donation => (3 * iprem * missing + 1) / 2
  | _ => 3 * iprem * missing

/-- The exception must be declared first, on a request made together with the one for the alternative, holds three years, and silence of two months means yes. Reading adopted: a refusal that comes after the two months no longer counts; the three years after silence run from the end of the two months.
    [RD:2005:364 art. 1] «Transcurrido dicho plazo sin que recaiga resolución administrativa expresa, se entenderá que ésta es positiva.» «tendrá una validez de tres años desde la resolución sobre ella» «con carácter previo a la adopción de las medidas
    alternativas» «la inexistencia de demandantes de empleo con discapacidad inscritos en la ocupación indicada» «cuestiones de carácter productivo, organizativo, técnico o económico que motiven la especial dificultad» -/
def exempt (decidedOn : Option (Date × Bool)) (asked today : Date) (alternativeApplied : Bool) : Bool :=
  let silence := asked.addMonths 2
  let bySilence := decide (silence < today) && decide (today ≤ silence.addYears 3)
  alternativeApplied && match decidedOn with
    | some (d, yes) => if silence < d && !yes then bySilence else yes && decide (d ≤ today) && decide (today ≤ d.addYears 3)
    | none => bySilence

/-! ## Worked cases -/

example : claimSucceeds .labourOrCivil false true true = false := by decide
example : discriminatesMultiple .direct [(.language, ⟨true, true, false, true⟩), (.sex, ⟨true, true, false, true⟩)] = true := by decide
example : quotaMet 250 5 = true ∧ quotaMet 250 4 = false := by decide
example : Alternative.cost (euros 8400) 2 .labourEnclave = euros 50400 ∧ Alternative.cost (euros 8400) 2 .donation = euros 25200 := by decide
/-- Asked on 1 December 2025, refused on 10 March 2026: too late, silence had already said yes. -/
example : exempt (some (⟨2026, 3, 10⟩, false)) ⟨2025, 12, 1⟩ ⟨2026, 4, 1⟩ true = true := by decide
example : exempt (some (⟨2024, 1, 10⟩, true)) ⟨2023, 12, 1⟩ ⟨2027, 1, 11⟩ true = false := by decide

end SpanishLaw.Labour.Equality
