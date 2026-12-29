import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Universities: teaching staff under labour contract, private universities, rights of students

Ley Orgánica 2/2023, in force since 12 April 2023. Fees, admission and degrees are in `Education`; fixed-term contracts of the common law in `Labour/FixedTerm`.
The labour contracts of this act are open to public universities only, but for one exception (associates of distance universities with public participation and public prices).

COVERS LO:2023:2 4, 33, 34, 42, 60, 61, 64, 71, 75, 77-88, 95-97, 99, da-9, dt-3, dt-5, dt-7, dt-9-bis, dt-11, dt-12
LEFT OUT LO:2023:2 4: report of the conference, universities created by the Cortes
LEFT OUT LO:2023:2 33: general promises of guidance, health, digital means and access
LEFT OUT LO:2023:2 34: forms of participation
LEFT OUT LO:2023:2 60: procedures of each university for research contracts
LEFT OUT LO:2023:2 71: juries and merits in the contests for officials
LEFT OUT LO:2023:2 85: common criteria of the agencies
LEFT OUT LO:2023:2 86: programmes of excellence of the communities
LEFT OUT LO:2023:2 87: additional pay by merit
LEFT OUT LO:2023:2 95: research programmes and rules of organisation
LEFT OUT LO:2023:2 96: rules of the communities on the founding
LEFT OUT LO:2023:2 dt-5: exemption from stays abroad, contests for officials
-/

namespace SpanishLaw.Public.Universities

open SpanishLaw.Core

/-! ## Kinds of contract -/

inductive Kind where
  /-- *Ayudante Doctor*. -/
  | assistantDoctor
  /-- *Asociado*, a professional who teaches beside the main work. -/
  | associate
  /-- *Asociado* of the health sciences, of the posts tied to hospitals (Ley 14/1986, article 105.2). -/
  | healthAssociate
  /-- *Sustituto*. -/
  | substitute
  /-- *Permanente Laboral*. -/
  | permanent
  /-- *Visitante*. -/
  | visiting
  /-- *Distinguido*. -/
  | distinguished
  /-- Contracts of Ley 14/2011 on science: *predoctoral*, access of doctors, distinguished researcher, scientific and technical activities. -/
  | scienceAct
  deriving DecidableEq, Repr

/-- Only a public university contracts under these kinds; in a private one, and in private attached centres, the Workers' Statute and the collective agreement rule alone. The title on private universities names the titles that reach them and leaves out title IX, on staff.
    [LO:2023:2 art. 77] «Las universidades públicas podrán contratar personal docente e investigador en régimen laboral, a través de las modalidades de contratación específicas del ámbito universitario que se regulan en esta ley orgánica.» «supletoriamente, en el texto refundido de la Ley del Estatuto de los Trabajadores»
    [LO:2023:2 art. 95] «les será igualmente de aplicación lo establecido en los títulos preliminar, I, II, III, IV exceptuando el artículo 13, V, VI, VII y VIII, así como las disposiciones adicionales cuarta, séptima, octava y novena»
    [LO:2023:2 art. 99] «El personal docente e investigador de las universidades privadas y de los centros privados adscritos a las universidades públicas y privadas se regirá por el texto refundido de la Ley del Estatuto de los Trabajadores y sus normas de desarrollo, así como por los convenios colectivos aplicables.» -/
inductive Regime where
  /-- This act first, then the Workers' Statute. -/
  | universityAct
  | workersStatute
  deriving DecidableEq, Repr
def regime (publicUniversity : Bool) : Regime := if publicUniversity then .universityAct else .workersStatute
/-- Do the special terms of these kinds, such as six years for an *Ayudante Doctor*, support a fixed term? -/
def kindSupportsTerm (publicUniversity : Bool) : Bool := regime publicUniversity == .universityAct

/-- May the university use the contract of *Asociado*? A public one, and a distance university promoted or partly owned by the public sector that works at public prices.
    [LO:2023:2 art. da-9] «Las universidades no presenciales, promovidas o participadas por el sector público y que operen con precios públicos, en atención a sus especiales características y necesidades, podrán acogerse a la modalidad de contratación laboral propia del profesorado asociado, en los términos en que se regula esta categoría de profesorado por el artículo 79.» -/
def mayHireAssociates (publicUniversity distance publicParticipation publicPrices : Bool) : Bool := publicUniversity || (distance && publicParticipation && publicPrices)

theorem private_campus_has_no_associates (p q : Bool) : mayHireAssociates false false p q = false := by cases p <;> cases q <;> rfl

theorem private_university_has_no_six_year_term : kindSupportsTerm false = false := rfl

/-- What the person must have. `accredited`: positive evaluation as *Permanente Laboral*, or the one as *Contratado Doctor* that was in force, or a comparable post in a university of the Union, recognised by the procedure of article 88. The silence of the agency is a refusal.
    [LO:2023:2 art. 78] «a las personas que ostenten el título de Doctora o Doctor sin necesidad de acreditación»
    [LO:2023:2 art. 79] «especialistas y profesionales de reconocida competencia que acrediten ejercer su actividad principal fuera del ámbito académico universitario cuando existan necesidades docentes específicas relacionadas con su ámbito profesional»
    [LO:2023:2 art. 82] «a las personas que ostenten el título de Doctora o Doctor y que cuenten con la acreditación correspondiente»
    [LO:2023:2 art. 83] «docentes e investigadoras o investigadores de otras universidades y centros de investigación, tanto españoles como extranjeros»
    [LO:2023:2 art. 84] «que estén desarrollando su carrera académica o investigadora en el extranjero, y cuya excelencia y contribución»
    [LO:2023:2 art. 85] «exigirá la obtención previa de una acreditación» «el sentido del silencio administrativo será desestimatorio»
    [LO:2023:2 art. dt-3] «será válida para la figura de Profesor/a Permanente Laboral a la que se refiere el artículo 82» -/
structure Candidate where
  doctor : Bool
  accredited : Bool
  mainWorkOutsideUniversity : Bool
  /-- Specialist of recognised competence, for a specific teaching need in that profession. -/
  recognisedCompetenceForSpecificNeed : Bool
  fromAnotherUniversityOrCentre : Bool
  careerAbroadOfRecognisedExcellence : Bool
  deriving DecidableEq, Repr
/-- `none` where this act does not say: the substitute follows the common rules, the science act has its own. -/
def fits (c : Candidate) : Kind → Option Bool
  | .assistantDoctor => some c.doctor
  | .associate | .healthAssociate => some (c.mainWorkOutsideUniversity && c.recognisedCompetenceForSpecificNeed)
  | .permanent => some (c.doctor && c.accredited)
  | .visiting => some c.fromAnotherUniversityOrCentre
  | .distinguished => some c.careerAbroadOfRecognisedExcellence
  | .substitute | .scienceAct => none

/-- Which kinds need a public contest. [LO:2023:2 art. 86] «La selección de personal docente e investigador laboral, excepto las modalidades de Profesoras/es Visitantes, Profesoras/es Distinguidos y Profesoras/es Eméritos, así como de las modalidades previstas en la Ley 14/2011, de 1 de junio, se hará mediante concurso público» «quedando excluida de esta disposición la selección de Profesoras/es Asociadas/os, que se realizará mediante la evaluación de los méritos de las personas candidatas por una comisión compuesta por miembros de la universidad»
    [LO:2023:2 art. 80] «La selección del profesorado sustituto se producirá mediante los procedimientos de concurso público aplicables, pudiendo las universidades establecer instrumentos específicos para su gestión y cobertura, incluidas las bolsas de empleo.» -/
def publicContest : Kind → Bool
  | .visiting | .distinguished | .scienceAct => false
  | _ => true

/-! ## Terms -/

inductive Term where
  /-- At most this many months. -/
  | atMost (months : Nat)
  | indefinite
  /-- As long as its cause. -/
  | whileCauseLasts
  /-- Fixed in another act or by the authorities of health. -/
  | elsewhere
  deriving DecidableEq, Repr

/-- [LO:2023:2 art. 78] «Ninguna persona podrá ser contratada mediante esta modalidad, en la misma o distinta universidad, por un tiempo superior a seis años.» «El contrato será de carácter temporal y conllevará una dedicación a tiempo completo.» «La duración del contrato será de seis años.» «Cuando el contrato se concierte con una persona con discapacidad, podrá alcanzar una duración máxima de ocho años»
    [LO:2023:2 art. 79] «El contrato será de carácter indefinido y conllevará una dedicación a tiempo parcial» «Las peculiaridades de duración de sus contratos se regularán por las autoridades competentes.»
    [LO:2023:2 art. 80] «La duración del contrato, incluidas sus renovaciones o prórrogas, se corresponderá con la de la causa objetiva que lo justificó.»
    [LO:2023:2 art. 82] «El contrato será de carácter fijo e indefinido»
    [LO:2023:2 art. 83] «El contrato tendrá una duración máxima de dos años, improrrogable y no renovable»
    [LO:2023:2 art. 84] «determinándose la duración y condiciones de acuerdo con lo dispuesto por la Ley 14/2011, de 1 de junio, para la modalidad de investigador distinguido» -/
def term (disabled : Bool) : Kind → Term
  | .assistantDoctor => .atMost (if disabled then 96 else 72)
  | .visiting => .atMost 24
  | .associate | .permanent => .indefinite
  | .substitute => .whileCauseLasts
  | .healthAssociate | .distinguished | .scienceAct => .elsewhere

/-- A yearly contract for a teacher who works as a lawyer, still usual in old forms, has no place in the act. -/
theorem associate_is_not_temporary (d : Bool) : term d .associate = .indefinite := rfl

/-- Months left for an *Ayudante Doctor* who had such contracts before, in whatever university. -/
def assistantMonthsLeft (disabled : Bool) (earlierMonths : Nat) : Nat := (if disabled then 96 else 72) - earlierMonths

theorem a_new_university_gives_no_new_clock (d : Bool) (a b : Nat) (h : a ≤ b) : assistantMonthsLeft d b ≤ assistantMonthsLeft d a := by
  unfold assistantMonthsLeft; omega

/-- FINDING: the act sets the length of the contract, six years, and the most a person may spend under it, six years in all universities. For anyone who has had such a contract, if only for a month, no contract has both the length and the ceiling; the exact term leaves no room for a shorter one. The ceiling is kept here and the length taken as the most. -/
theorem second_contract_cannot_last_six_years (earlier : Nat) (h : 0 < earlier) : assistantMonthsLeft false earlier < 72 := by
  simp [assistantMonthsLeft]; omega

/-- The last day of an *Ayudante Doctor*: six (eight) years, longer by the days of the listed absences (sickness, birth, care, violence) and by what a reduction of hours took away, in days of full work. Notice that these are not chosen by the university.
    [LO:2023:2 art. 78] «El cómputo del plazo límite de duración del contrato y de su evaluación se interrumpirá en las situaciones de incapacidad temporal y en los periodos de tiempo dedicados al disfrute de permisos, licencias, flexibilidades horarias y excedencias por gestación, embarazo, nacimiento» «cuando dichas situaciones dieran lugar a la reducción de la jornada, el contrato se prorrogará por el tiempo equivalente a la jornada que se hubiera reducido» -/
def assistantEnd (start : Date) (disabled : Bool) (absentDays reducedDays : Nat) : Date :=
  ((start.addYears (if disabled then 8 else 6)).addDays (-1)).addDays (absentDays + reducedDays : Nat)

theorem birth_moves_the_end : assistantEnd ⟨2024, 9, 1⟩ false 0 0 = ⟨2030, 8, 31⟩ ∧ assistantEnd ⟨2024, 9, 1⟩ false 112 0 = ⟨2030, 12, 21⟩ := by decide

/-- After three years the performance is evaluated for guidance. It is no ground to end the contract: the text gives it one aim, the accreditation.
    [LO:2023:2 art. 78] «la universidad realizará una evaluación orientativa del desempeño» «deberán realizar, en el primer año de contrato, un curso de formación docente inicial» -/
def evaluationMayEndContract : Bool := false

/-- A visiting contract: is a new one lawful after `earlierMonths` of the first? Neither prolonged nor renewed, even if the first was shorter than two years. -/
def visitingRenewalLawful (_earlierMonths : Nat) : Bool := false

/-! ## Hours -/

/-- The most teaching hours a course. `replaced`: hours of the teacher replaced. `none` where the act sets no figure for the kind: the figures of article 75, 120 to 240, are of the officials, and to the staff under labour contract the act applies its principles.
    [LO:2023:2 art. 78] «hasta un máximo de 180 horas lectivas por curso académico» [LO:2023:2 art. 79] «hasta un máximo de 120 horas lectivas por curso académico» «La dedicación establecida en el párrafo b) no será de aplicación respecto del profesorado asociado cuya plaza y nombramiento traigan causa del artículo ciento cinco.2 de la Ley 14/1986»
    [LO:2023:2 art. 80] «no podrá superar la asignada a la profesora o profesor sustituido» [LO:2023:2 art. 84] «por una extensión máxima de 180 horas lectivas por curso académico»
    [LO:2023:2 art. 75] «un máximo de 240 y un mínimo de 120 horas lectivas por curso académico dentro de su jornada laboral anual»
    [LO:2023:2 art. 77] «se ajustará, en todo caso, a los principios previstos en el artículo 75, salvo lo dispuesto en el artículo 79» -/
def mostHours (replaced : Nat) : Kind → Option Nat
  | .assistantDoctor | .distinguished => some 180
  | .associate => some 120
  | .substitute => some replaced
  | .healthAssociate | .permanent | .visiting | .scienceAct => none

def hoursLawful (k : Kind) (replaced hours : Nat) : Option Bool := (mostHours replaced k).map fun m => decide (hours ≤ m)

theorem associate_with_180_hours : hoursLawful .associate 0 180 = some false ∧ hoursLawful .assistantDoctor 0 180 = some true := by decide

/-- Tasks that some kinds cannot be given. An associate does no structural management; a substitute no research or management either, unless tied directly to the teaching. `none` where the act neither gives the task to the kind nor forbids it: research of an associate, whose contract is for teaching; management by visitors and by the distinguished; the kinds of the science act.
    [LO:2023:2 art. 79] «Dichas tareas docentes no podrán incluir el desempeño de funciones estructurales de gestión y coordinación.»
    [LO:2023:2 art. 80] «ni podrá extenderse a actividades universitarias de otra naturaleza en la universidad de contratación, como las de investigación o el desempeño de funciones estructurales de gestión y coordinación, salvo que tengan directa relación con la actividad docente»
    [LO:2023:2 art. 78] «desarrollar las capacidades docentes y de investigación» «y de desempeño de funciones de gobierno de la universidad» -/
inductive Task where
  | teaching | research | structuralManagement
  deriving DecidableEq, Repr
def taskAllowed (k : Kind) (t : Task) (directlyTiedToTeaching : Bool) : Option Bool :=
  match k, t with
  | .scienceAct, _ => none
  | _, .teaching => some true
  | .associate, .structuralManagement | .healthAssociate, .structuralManagement => some false
  | .substitute, _ => some directlyTiedToTeaching
  | .associate, .research | .healthAssociate, .research => none
  | .visiting, .structuralManagement | .distinguished, .structuralManagement => none
  | _, _ => some true

/-- Full time or part time. For the permanent teacher part time is a right to ask, not a power of the university.
    [LO:2023:2 art. 82] «conllevará una dedicación a tiempo completo, aunque podrá ser a tiempo parcial a petición del interesado o interesada» [LO:2023:2 art. 83] «una dedicación a tiempo parcial o completo, según lo acuerden las partes» -/
def partTimeLawful (k : Kind) (askedByTeacher : Bool) : Option Bool :=
  match k with
  | .assistantDoctor => some false
  | .associate | .healthAssociate | .visiting => some true
  | .permanent => some askedByTeacher
  | .substitute | .distinguished | .scienceAct => none

/-! ## End of the contract of an associate -/

/-- The associate who loses the main work outside goes on to the end of the course; another requirement lost (the recognised competence, the need for it) is an objective cause at once.
    [LO:2023:2 art. 79] «Será causa objetiva de extinción del contrato la pérdida sobrevenida de cualquiera de los requisitos establecidos en el párrafo a). En el supuesto de cese de la actividad principal, la finalización del contrato se producirá una vez concluya el curso académico» -/
inductive Lost where
  | mainWorkOutside | otherRequirement | nothing
  deriving DecidableEq, Repr
def associateEnds (l : Lost) (lostOn courseEnds : Date) : Option Date :=
  match l with
  | .mainWorkOutside => some (if lostOn ≤ courseEnds then courseEnds else lostOn)
  | .otherRequirement => some lostOn
  | .nothing => none

/-- An associate who retires from the law firm in January teaches until the summer. The mere end of a course is no cause. -/
theorem retired_in_january : associateEnds .mainWorkOutside ⟨2027, 1, 15⟩ ⟨2027, 7, 31⟩ = some ⟨2027, 7, 31⟩ ∧ associateEnds .nothing ⟨2027, 7, 31⟩ ⟨2027, 7, 31⟩ = none := by decide

/-- A substitute covers a teacher with a right to the post, or a cut in teaching hours. A vacant post is covered under Ley 20/2021 until the selection ends.
    [LO:2023:2 art. 80] «para sustituir al personal docente e investigador con derecho a reserva de puesto de trabajo que suspenda temporalmente la prestación de sus servicios» «o que impliquen una reducción de su actividad docente» «hasta que finalice el proceso de selección para su cobertura definitiva» -/
inductive Need where
  | absentWithReservedPost | reducedTeaching | vacancyDuringSelection
  /-- More students, a new degree, a lack of staff. -/
  | permanentTeachingNeed
  deriving DecidableEq, Repr
def substituteLawful : Need → Bool
  | .permanentTeachingNeed => false
  | _ => true

/-- *Emérito*: a nomination among the retired teachers of the same university, not a labour contract of the list. [LO:2023:2 art. 81] «entre el personal docente e investigador funcionario o laboral jubilado que haya prestado servicios destacados» «en la misma universidad» -/
def emeritusAble (retired servedInThisUniversity distinguishedService : Bool) : Bool := retired && servedInThisUniversity && distinguishedService

/-! ## The staff as a whole (public universities) -/

/-- Heads. `temporary`: all temporary teachers but the two kinds that do not count, health associates and assistant doctors, who are `exempt`. -/
structure Staff where
  permanentAndOfficials : Nat
  temporary : Nat
  exempt : Nat
  deriving DecidableEq, Repr

/-- At most eight per cent in heads. The text says that the exempt are not counted for this, and not whether they also leave the total; so the answer is given only when both readings agree. Substitutes and visitors count.
    [LO:2023:2 art. 64] «El profesorado con contrato laboral temporal no podrá superar el 8 por ciento en efectivos de la plantilla de personal docente e investigador. No se computará a tal efecto el profesorado asociado de Ciencias de la Salud y el profesorado ayudante doctor.» -/
def Staff.withinWide (s : Staff) : Bool := decide (100 * s.temporary ≤ 8 * (s.permanentAndOfficials + s.temporary + s.exempt))
def Staff.withinStrict (s : Staff) : Bool := decide (100 * s.temporary ≤ 8 * (s.permanentAndOfficials + s.temporary))
def Staff.withinShare (s : Staff) : Option Bool := if s.withinWide == s.withinStrict then some s.withinWide else none

theorem strict_implies_wide (s : Staff) (h : s.withinStrict = true) : s.withinWide = true := by
  simp only [Staff.withinStrict, Staff.withinWide, decide_eq_true_eq] at h ⊢; omega

theorem shares : (Staff.mk 920 80 0).withinShare = some true ∧ (Staff.mk 919 81 0).withinShare = some false ∧ (Staff.mk 900 80 100).withinShare = none := by decide

/-- Officials are the majority, in full-time equivalents (here in hundredths of one). Contract staff who do not teach for official degrees, and the own staff of research institutes and doctoral schools, are left out of `total`. The share must be reached within the term of the plan for more public spending in education.
    [LO:2023:2 art. 64] «El profesorado funcionario será mayoritario, computado en equivalencias a tiempo completo, sobre el total de personal docente e investigador de la universidad.» -/
def officialsMajority (officials total : Nat) : Bool := decide (total < 2 * officials)

/-- Of the posts for officials and permanent teachers offered in a year at least 15 % are for doctors with the I3 or R3 certificate. [LO:2023:2 art. 71] «un mínimo del 15 por ciento del total de plazas que oferten las universidades para los cuerpos docentes de Universidad y el personal permanente laboral» «que haya superado la evaluación del Programa de Incentivación de la Incorporación e Intensificación de la Actividad Investigadora (I3), o que haya obtenido el certificado como investigador/a establecido/a (R3)» -/
def reservedForResearchers (posts reserved : Nat) : Bool := decide (15 * posts ≤ 100 * reserved)

/-- Internal promotion of a *Titular* or a *Permanente Laboral* to a higher category: two years in the post and the accreditation; no more such posts than posts in the open competition of the year.
    [LO:2023:2 art. 71] «Las plazas de estos programas no podrán superar el número máximo de plazas que sean objeto de la Oferta de Empleo Público de turno libre, en ese mismo año» «Sólo podrán acceder a dichas plazas profesoras y profesores que hayan prestado, como mínimo, dos años de servicios efectivos en el puesto de origen y que estén acreditados para la categoría a la que promocionan.» -/
def mayBePromoted (yearsInPost : Nat) (accreditedForHigher : Bool) : Bool := decide (2 ≤ yearsInPost) && accreditedForHigher
def promotionPostsLawful (promotion openCompetition : Nat) : Bool := decide (promotion ≤ openCompetition)

/-! ## Work elsewhere -/

inductive OtherWork where
  | teacherAtPrivateUniversity
  /-- Contract for research, training or art under article 60. -/
  | researchContract
  /-- Tutor in a distance university that is public or partly paid by a community, at public prices. -/
  | tutorAtDistanceUniversity
  deriving DecidableEq, Repr

/-- For officials in service and full-time contract staff of a public university. A part-time associate is free.
    [LO:2023:2 art. 64] «igual que el personal docente e investigador contratado a tiempo completo, no podrá ser profesorado de las universidades privadas ni de los centros privados de enseñanza adscritos a universidades, sin menoscabo de lo establecido en el artículo 60.1»
    [LO:2023:2 art. 60] «podrán celebrar contratos con personas físicas, universidades, o entidades públicas y privadas para la realización de trabajos de carácter científico, tecnológico, humanístico o artístico, así como para actividades específicas de formación»
    [LO:2023:2 art. da-9] «No obstante lo establecido en el artículo 64.2, el profesorado de universidades públicas podrá realizar funciones de tutoría en universidades no presenciales, públicas o parcialmente financiadas por las Comunidades Autónomas, y que operen con precios públicos.» -/
def otherWorkLawful (officialOrFullTime : Bool) : OtherWork → Bool
  | .teacherAtPrivateUniversity => !officialOrFullTime
  | _ => true

theorem full_professor_cannot_teach_there : otherWorkLawful true .teacherAtPrivateUniversity = false ∧ otherWorkLawful false .teacherAtPrivateUniversity = true := by decide

/-- Leave to join a company built on the results of the university: five years at most, with the post kept and seniority counted; whoever does not ask to return before the end of the period granted, which can be shorter, passes to voluntary leave. For officials and permanent staff only.
    [LO:2023:2 art. 61] «sólo podrá concederse por un tiempo máximo de cinco años. Durante este período, el personal en situación de excedencia tendrá derecho a la reserva del puesto de trabajo y a su cómputo a efectos de antigüedad.» «Si con anterioridad a la finalización del período por el que se hubiera concedido la excedencia la persona interesada no solicitase el reingreso al servicio activo, será declarada de oficio en situación de excedencia voluntaria por interés particular» The bars of the act on incompatibilities do not stand in the way: «no serán de aplicación a los profesores/as funcionarios/as de los cuerpos docentes universitarios, al profesorado laboral permanente» «siempre que exista un acuerdo explícito del Consejo de Gobierno de la universidad y se autorice por la Administración Pública competente» -/
inductive AfterLeave where
  | returnsToPost | voluntaryLeave | notEntitled
  deriving DecidableEq, Repr
def companyLeave (permanentStaff : Bool) (start grantedUntil asksToReturn : Date) : AfterLeave :=
  if !permanentStaff || decide (start.addYears 5 < grantedUntil) then .notEntitled else if asksToReturn < grantedUntil then .returnsToPost else .voluntaryLeave

/-- Leave granted for two years: a request in the fourth year comes too late, though the most is five. -/
theorem granted_period_counts : companyLeave true ⟨2024, 9, 1⟩ ⟨2026, 9, 1⟩ ⟨2028, 3, 1⟩ = .voluntaryLeave ∧ companyLeave true ⟨2024, 9, 1⟩ ⟨2026, 9, 1⟩ ⟨2026, 6, 1⟩ = .returnsToPost ∧
    companyLeave true ⟨2024, 9, 1⟩ ⟨2030, 9, 1⟩ ⟨2026, 6, 1⟩ = .notEntitled := by decide

/-! ## Contracts from before 12 April 2023 -/

def inForce : Date := ⟨2023, 4, 12⟩

/-- Rules of a temporary contract signed at `signed`; `oldCall`: selected in a call published before 31 December 2023 that chose the former rules, as it could.
    [LO:2023:2 art. dt-5] «El personal docente e investigador con contrato de carácter temporal a la entrada en vigor de esta ley orgánica permanecerá en su misma situación hasta la extinción del contrato y continuará siéndole de aplicación las normas específicas que correspondan a cada una de las modalidades contractuales vigentes en el momento en que se concertó su contrato de trabajo.»
    [LO:2023:2 art. dt-11] «oficialmente publicadas antes del 31 de diciembre de 2023, podrán regirse por la normativa vigente antes de la entrada en vigor de esta ley orgánica» -/
def formerRulesApply (signed : Date) (oldCall : Bool) : Bool := decide (signed < inForce) || oldCall

/-- Last possible day of an old visiting contract. [LO:2023:2 art. dt-5] «Respecto del profesorado visitante, la duración del contrato no podrá superar los dos años desde la entrada en vigor de esta ley orgánica.» -/
def oldVisitingLastDay (agreedEnd : Date) : Date := Date.min agreedEnd (inForce.addYears 2)

theorem old_visitors_gone (agreed : Date) : oldVisitingLastDay agreed ≤ ⟨2025, 4, 12⟩ := by
  have h := Date.min_le_right agreed (inForce.addYears 2)
  exact h

/-- One more year for assistants under contract on that day who end without the accreditation. [LO:2023:2 art. dt-5] «y que, al finalizar su contrato, no hayan obtenido la acreditación para la figura de Profesor o Profesora Permanente Laboral, se les prorrogará su contrato un año adicional» -/
def oldAssistantEnd (signed agreedEnd : Date) (accredited : Bool) : Date :=
  if signed < inForce ∧ inForce ≤ agreedEnd ∧ accredited = false then agreedEnd.addYears 1 else agreedEnd

theorem year_of_grace : oldAssistantEnd ⟨2021, 10, 1⟩ ⟨2026, 9, 30⟩ false = ⟨2027, 9, 30⟩ ∧ oldAssistantEnd ⟨2023, 10, 1⟩ ⟨2029, 9, 30⟩ false = ⟨2029, 9, 30⟩ := by decide

/-- *Contratado Doctor*: keeps the contract, may ask to pass to *Permanente Laboral* in the same post with the same date of entry. *Colaborador* with an indefinite contract, doctorate and evaluation: passes directly.
    [LO:2023:2 art. dt-5] «mantendrán los derechos y deberes recogidos en el contrato mencionado» «en las mismas plazas que ocupen, y computándose como fecha de ingreso la que tuvieran en la modalidad de origen» «accederán directamente a la figura de Profesora o Profesor Permanente Laboral, en sus propias plazas» -/
def seniorityFrom (entryInOldKind _integration : Date) : Date := entryInOldKind

/-- Until when an associate contract that was running on 12 April 2023 (`runningThen`: one signed before and not yet ended) may be renewed on its former terms, more than 120 hours included: until the post enters a process of stabilisation, at the latest 31 December 2024, and since the act of 2024 the end of the course 2027-2028, June 2028. The new term speaks of the measures of the seventh provision, and the renewal is taken to be one of them.
    [LO:2023:2 art. dt-7] «Los contratos de Profesoras y Profesores Asociadas/os vigentes a la entrada en vigor de esta ley orgánica, podrán renovarse en las mismas condiciones y con la misma dedicación docente hasta que las plazas estén incluidas en un proceso de estabilización de los previstos en la Ley 20/2021, de 28 de diciembre, y en cualquier caso antes del 31 de diciembre de 2024»
    [LO:2023:2 art. dt-9-bis] «se establece como período máximo de implementación de las medidas contempladas en las disposiciones transitorias séptima y décima segunda el final del curso académico 2027-2028 –se entiende por ello junio de 2028–»
    [LO:2023:2 art. dt-12] «Respecto del profesorado asociado será de aplicación lo dispuesto por la disposición transitoria séptima.» -/
def oldAssociateRenewable (runningThen : Bool) (renewal : Date) (postInStabilisation : Bool) : Bool :=
  runningThen && !postInStabilisation &&
    (decide (renewal < (⟨2024, 12, 31⟩ : Date)) || (decide ((⟨2024, 6, 28⟩ : Date) ≤ renewal) && decide (renewal ≤ (⟨2028, 6, 30⟩ : Date))))

theorem new_associate_never (r : Date) (b : Bool) : oldAssociateRenewable false r b = false := by simp [oldAssociateRenewable]
theorem old_associate_in_2027 : oldAssociateRenewable true ⟨2027, 9, 1⟩ false = true ∧ oldAssociateRenewable true ⟨2028, 9, 1⟩ false = false := by decide

/-- Nationals of the Union, and others with free movement or lawfully in Spain, compete like Spaniards. [LO:2023:2 art. 88] «gozarán de idéntico tratamiento, y con los mismos efectos, que los nacionales españoles» «asimismo será aplicable a las personas extranjeras que se hallen regularmente en territorio español» -/
def nationalityBars (lawfullyInSpainOrFreeMovement : Bool) : Bool := !lawfullyInSpainOrFreeMovement

/-! ## Private universities -/

/-- Who may not found one: staff of an education authority, persons with a record for an intentional crime, or with a final sanction for a serious breach in education or profession; a legal person when such a one runs it, founded it, or holds 20 % of its capital.
    [LO:2023:2 art. 96] «No podrán crear dichas universidades o centros universitarios quienes presten servicios en una Administración educativa, tengan antecedentes penales por delitos dolosos o hayan sido sancionados administrativamente con carácter firme por infracción muy grave o grave en materia educativa o profesional.» «titulares de un 20 por ciento o más de su capital, por sí o por persona interpuesta» -/
def companyBarred (barredPersonIsAdministratorOrFounder : Bool) (barredPersonsShare : BasisPoints) : Bool :=
  barredPersonIsAdministratorOrFounder || decide (2000 ≤ barredPersonsShare)

/-- To teach it needs a recognising law and the leave to begin. [LO:2023:2 art. 4] «Por ley de la Asamblea Legislativa de la Comunidad Autónoma en cuyo territorio vaya a ubicarse» «otorgar la autorización para el inicio de sus actividades una vez comprobado el cumplimiento de las condiciones y requisitos establecidos» -/
def mayOperate (recognisedByLaw leaveToBegin leaveRevoked : Bool) : Bool := recognisedByLaw && leaveToBegin && !leaveRevoked

/-- A sale or gift of the university, or of shares that carry its ownership, direct or indirect, whole or in part, and any act that changes its legal personality or structure. Told beforehand to the community, and without its conformity of no legal effect. The buyer steps into all rights and duties, those towards staff and students too.
    [LO:2023:2 art. 96] «La realización de actos y negocios jurídicos que modifiquen la personalidad jurídica o la estructura de la universidad privada, o que impliquen la transmisión o cesión» «total o parcial, a título oneroso o gratuito, de la titularidad directa o indirecta que las personas físicas o jurídicas ostenten sobre las universidades privadas o centros universitarios privados adscritos a universidades públicas, deberá ser comunicada previamente a la Comunidad Autónoma correspondiente. Para ser jurídicamente eficaces, dichos actos y negocios deberán contar con la conformidad de dicha Comunidad Autónoma.» «el nuevo titular quedará subrogado en todos los derechos y obligaciones del titular anterior» «será causa de su revocación» -/
structure Transfer where
  toldBefore : Bool
  /-- `none` while the community has not answered; the text gives silence no meaning. -/
  conformity : Option Bool
  deriving DecidableEq, Repr
def Transfer.effective (t : Transfer) : Bool := t.conformity == some true
def Transfer.groundForRevocation (t : Transfer) : Bool := !t.toldBefore

/-- A share purchase that closes before the answer of the community has no effect on the ownership. -/
theorem no_effect_while_silent (b : Bool) : (Transfer.mk b none).effective = false := rfl

/-- A private centre belongs to one university, own or attached by agreement, unless exempted; attachment to a public one also needs the approval of the community.
    [LO:2023:2 art. 42] «requerirá la previa celebración de un convenio con la universidad» «La adscripción de centros docentes a universidades públicas requerirá la aprobación de la Comunidad Autónoma» «sólo podrán adscribirse a una única universidad» «De manera excepcional, esta condición podrá ser dispensada, legal o reglamentariamente»
    [LO:2023:2 art. 96] «Dichos centros deberán adscribirse a una única universidad. No obstante, esta condición podrá ser dispensada» -/
def attachmentLawful (agreement toPublicUniversity communityApproves : Bool) (universities : Nat) (exempted : Bool) : Bool :=
  agreement && (!toPublicUniversity || communityApproves) && (decide (universities ≤ 1) || exempted)

/-- Teachers in full-time equivalents (hundredths): as many doctors as asked of the public universities (`doctorShareBps`, set by regulation) and 60 % of the doctors with a positive evaluation.
    [LO:2023:2 art. 99] «deberá estar en posesión del título de Doctora o Doctor el mismo porcentaje que el exigido a las universidades públicas y, al menos, el 60 por ciento del total de su profesorado doctor deberá haber obtenido la evaluación positiva» «Dicho personal deberá estar en posesión de la titulación académica adecuada» -/
def privateStaffEnough (total doctors evaluated : Nat) (doctorShareBps : BasisPoints) : Bool :=
  decide (doctorShareBps * total ≤ 10000 * doctors) && decide (60 * doctors ≤ 100 * evaluated)

/-- What a private university must have. [LO:2023:2 art. 97] «deberán contar con una defensoría universitaria, y con unidades de igualdad y de diversidad» [LO:2023:2 art. 95] «Su objeto social exclusivo será la educación superior y la investigación y, en su caso, la transferencia e intercambio del conocimiento.» -/
def privateStructureComplete (ombudsman equalityUnit diversityUnit exclusiveObject : Bool) : Bool := ombudsman && equalityUnit && diversityUnit && exclusiveObject

/-! ## Rights of students, in public and private universities -/

/-- Information owed before the enrolment. Reading adopted: a change of mode after it, from the classroom to the screen, goes against this right; the act does not say so expressly and sets no sum for it.
    [LO:2023:2 art. 33] «A conocer los planes docentes de las asignaturas en las que prevea matricularse y ser informado de la lengua de impartición.» «A ser informado previamente al periodo de matriculación de las modalidades, presencial, virtual o híbrida, de la docencia y la evaluación.» -/
structure BeforeEnrolment where
  teachingPlans : Bool
  language : Bool
  modeOfTeachingAndExams : Bool
  deriving DecidableEq, Repr
def BeforeEnrolment.complete (b : BeforeEnrolment) : Bool := b.teachingPlans && b.language && b.modeOfTeachingAndExams

/-- A mark cannot be shut off from review by a clause: the rules of review and complaint are public and open.
    [LO:2023:2 art. 33] «A una evaluación objetiva y a la publicidad de las normas que regulen los procedimientos de evaluación y verificación de los conocimientos, incluido el procedimiento de revisión de calificaciones y los mecanismos de reclamación disponibles.» «A la publicidad de las normas que regulen el progreso y la permanencia del estudiantado en la universidad» -/
def clauseWithoutReviewValid : Bool := false

/-- *Paro académico*: declared by the body that represents the students, whole or in part, by the procedure of the university. A student who stays away without such a declaration has not this right. The act leaves the effects on classes and exams to the university.
    [LO:2023:2 art. 33] «Al paro académico, respetando el derecho a la educación del estudiantado. Las universidades desarrollarán las condiciones para el ejercicio de dicho derecho y el procedimiento de declaración del paro académico, que será efectuada por el órgano de representación del estudiantado. El paro académico podrá ser total o parcial.»
    [LO:2023:2 art. 34] «el ejercicio efectivo de las libertades de expresión y los derechos de reunión, manifestación y asociación» -/
def academicStoppageLawful (declaredByRepresentatives universityProcedureFollowed : Bool) : Bool := declaredByRepresentatives && universityProcedureFollowed

end SpanishLaw.Public.Universities
