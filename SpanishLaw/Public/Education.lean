import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Schools and universities: compulsory schooling, free tuition, fees, admission, private schools

Ley Orgánica 2/2006, Ley Orgánica 8/1985, Real Decreto 2377/1985 (*conciertos*), Ley Orgánica 2/2023 on universities.
The detail of admission (areas, points, dates), of discipline and the prices of public universities belong to the communities. The rules used here are basic State law, which binds in every community: [LO:2006:2 art. df-5] «La presente Ley se dicta con carácter básico» (its list of exceptions names none of the paragraphs used; the judgment 14/2018 of the Constitutional Court was on the wording before 2021), [LO:2023:2 art. df-6] «la aprobación de las normas básicas para el desarrollo del artículo 27 de la Constitución». The communities develop them: [LO:2006:2 art. df-6] «Las normas de esta Ley podrán ser desarrolladas por las Comunidades Autónomas». The contract with a private school or academy is a contract of services: see the civil and consumer modules.

COVERS LO:2006:2 3-4, 15, 18, 20, 28, 30-32, 36-38, 41, 42, 44, 84-86, 88, 108, 115-116, da-19, da-33, df-5, df-6
COVERS RD:2022:157 15, 17
COVERS RD:2022:217 16-17, 20
COVERS RD:2022:243 5, 21-22
COVERS LO:1985:8 1, 4, 18, 21, 23, 25, 51-52, 62
COVERS LO:2000:4 9
COVERS RD:1985:2377 14-15, 47
COVERS LO:2023:2 7, 31-32, 37, 57, 95, 100, dd-unica, df-6
LEFT OUT LO:2006:2 df-5: the list of paragraphs that are not basic
LEFT OUT LO:2006:2 df-6: matters kept for the government
LEFT OUT LO:2023:2 dd-unica: the other acts repealed and the final provisions of Ley Orgánica 4/2007 it saves (salvo)
LEFT OUT LO:2023:2 df-6: titles of competence on research
LEFT OUT LO:2006:2 4: organisation of the teaching
LEFT OUT LO:2006:2 18: areas of primary school
LEFT OUT LO:2006:2 37: title of *Bachiller* for technicians and for pupils of music and dance
LEFT OUT RD:2022:217 16: programmes of curricular diversification
LEFT OUT LO:2006:2 38: features and organisation of the entrance test
LEFT OUT LO:2006:2 42: contents and offer of vocational training, special cycles for persons over seventeen or with special educational needs
LEFT OUT LO:2006:2 44: equivalences between studies
LEFT OUT LO:2006:2 da-33: foreign and international diplomas
LEFT OUT RD:2022:243 21: subjects that build on one another, change of branch
LEFT OUT LO:2006:2 84: feeder schools, joint schools, tax data
LEFT OUT LO:2006:2 85: vocational training and music pupils
LEFT OUT LO:2006:2 86: commissions of guarantee
LEFT OUT LO:2006:2 115: later effect of a change begun during the year
LEFT OUT LO:1985:8 62: criteria for repeated breaches
LEFT OUT LO:2023:2 7: registers of degrees
LEFT OUT LO:2023:2 31: access by age or experience, agreements between border regions
LEFT OUT LO:2023:2 32: system of grants of the communities
LEFT OUT LO:2023:2 57: cost of staff
LEFT OUT LO:2023:2 95: research programmes
-/

namespace SpanishLaw.Public.Education

open SpanishLaw.Core

inductive Stage where
  /-- Zero to three years. -/
  | nursery
  /-- Three to six years. -/
  | infant
  | primary | secondary | basicVocational
  | baccalaureate | middleVocational | higherVocational
  deriving DecidableEq, Repr

/-- [LO:2006:2 art. 3] «La educación primaria, la educación secundaria obligatoria y los ciclos formativos de grado básico constituyen la educación básica.» -/
def Stage.basic : Stage → Bool
  | .primary | .secondary | .basicVocational => true
  | _ => false

/-- Free by the act: basic education and the infant years; not the nursery, nor what follows the compulsory years, which can be free only under a *concierto* or by rules of the community.
    [LO:2006:2 art. 4] «es obligatoria y gratuita para todas las personas» [LO:2006:2 art. 15] «El segundo ciclo de la educación infantil será gratuito.» -/
def Stage.freeByAct (s : Stage) : Bool := s.basic || s == .infant

/-- Free, and yet not compulsory: the infant school. -/
theorem free_not_compulsory : Stage.freeByAct .infant = true ∧ Stage.basic .infant = false := by decide

/-- Duty to attend, by completed years, and the right to stay until eighteen.
    [LO:2006:2 art. 4] «La enseñanza básica comprende diez años de escolaridad y se desarrolla, de forma regular, entre los seis y los dieciséis años de edad.» «tendrán derecho a permanecer en régimen ordinario cursando la enseñanza básica hasta los dieciocho años de edad, cumplidos en el año en que finalice el curso»
    [LO:1985:8 art. 4] «cursen las enseñanzas obligatorias y asistan regularmente a clase» -/
def mustAttend (age : Nat) : Bool := decide (6 ≤ age) && decide (age < 16)

/-- The right to stay: whoever turns eighteen in the year in which the course ends may still finish it. -/
def mayStay (birthYear courseEndsInYear : Nat) : Bool := decide (courseEndsInYear ≤ birthYear + 18)

/-- Foreigners, by the act on foreigners to which the text refers (minors without regard to residence: see `Foreigners`).
    [LO:2006:2 art. da-19] «será aplicable al alumnado extranjero en los términos establecidos en la Ley Orgánica 4/2000» [LO:1985:8 art. 1] «Los extranjeros residentes en España tendrán también derecho a recibir la educación»
    [LO:2000:4 art. 9] «Los extranjeros menores de dieciséis años tienen el derecho y el deber a la educación» «Los extranjeros menores de dieciocho años también tienen derecho a la enseñanza posobligatoria.» «conservarán ese derecho hasta su finalización» (the Constitutional Court annulled words of paragraph 3 of a former wording, judgment 236/2007) `minor`: under eighteen, or eighteen reached during the course. `none`: a grown person without residence («de acuerdo con lo establecido en la legislación educativa»), and a place in a nursery, to which the act gives nobody a right. -/
def schoolingOpenToForeigner (stage : Stage) (minor resident : Bool) : Option Bool :=
  if stage == .nursery then none else if minor || resident then some true else none

/-! ## Schools and money -/

/-- [LO:2006:2 art. 108] «Son centros públicos aquellos cuyo titular sea una administración pública.» «son centros privados concertados los centros privados acogidos al régimen de conciertos legalmente establecido» -/
inductive School where
  | statePublic
  /-- Private, with a *concierto* for some stages. -/
  | privateFunded
  | privateUnfunded
  deriving DecidableEq, Repr

inductive Payment where
  | tuition
  /-- "Voluntary" payment to a foundation or association that in fact is a condition. -/
  | compulsoryDonation
  | trulyVoluntaryDonation
  /-- Tied to the teaching, but not part of the lessons. -/
  | complementaryActivity (authorisedByAdministration voluntary : Bool)
  /-- After hours: clubs. `approvedBySchoolCouncil` and told to the administration. -/
  | extracurricular (approvedBySchoolCouncil voluntary : Bool)
  /-- Canteen, bus. -/
  | service (approved voluntary : Bool)
  /-- Fee for enrolment or a place reserved in a free stage. -/
  | enrolmentFee
  deriving DecidableEq, Repr

/-- Whether a funded private school may ask this of the family, for a stage under the *concierto*. None of the activities may be for gain.
    [LO:2006:2 art. 88] «en ningún caso podrán los centros públicos o privados concertados percibir cantidades de las familias por recibir las enseñanzas de carácter gratuito, imponer a las familias la obligación de hacer aportaciones a fundaciones o asociaciones ni establecer servicios obligatorios, asociados a las enseñanzas, que requieran aportación económica por parte de las familias de los alumnos» «quedan excluidas de esta categoría las actividades extraescolares y los servicios escolares, que, en todo caso, tendrán carácter voluntario»
    [LO:1985:8 art. 51] «la obligación de impartir gratuitamente las enseñanzas objeto de los mismos» «El cobro de cualquier cantidad a los alumnos en concepto de actividades escolares complementarias deberá ser autorizado por la Administración educativa correspondiente.» «deberán ser aprobadas por el Consejo Escolar del centro y comunicadas a la Administración educativa correspondiente»
    [RD:1985:2377 art. 14] «no se podrá percibir concepto alguno que, directa o indirectamente, suponga una contrapartida económica por tal actividad» [RD:1985:2377 art. 15] «serán voluntarias, no tendrán carácter discriminatorio para los alumnos, no podrán formar parte del horario lectivo y carecerán de carácter lucrativo» -/
def Payment.lawfulInFreeStage : Payment → Bool
  | .tuition | .compulsoryDonation | .enrolmentFee => false
  | .trulyVoluntaryDonation => true
  | .complementaryActivity a v | .extracurricular a v | .service a v => a && v

/-- The same for a public school in a free stage. `none`: a voluntary activity or service, whose approval and price the rules of the community settle. -/
def Payment.lawfulInPublicSchool : Payment → Option Bool
  | .tuition | .compulsoryDonation | .enrolmentFee => some false
  | .trulyVoluntaryDonation => some true
  | .complementaryActivity _ v | .extracurricular _ v | .service _ v => if v then none else some false

/-- `funded`: the stage is under the *concierto*. A private school may charge for stages outside it; one without *concierto* sets its own economy. `none`: the prices of public schools in stages that are not free, which the community sets; and a compulsory donation in an unfunded stage of a funded school, since article 88 speaks of the school and not of the stage.
    [LO:1985:8 art. 25] «los centros privados no concertados gozarán de autonomía para establecer su régimen interno» «y definir su régimen económico» [LO:2006:2 art. 116] «Los centros privados que ofrezcan enseñanzas declaradas gratuitas en esta Ley y satisfagan necesidades de escolarización» -/
def mayAsk (school : School) (stage : Stage) (funded : Bool) (p : Payment) : Option Bool :=
  match school with
  | .statePublic =>
    if stage.freeByAct then p.lawfulInPublicSchool
    else if p == .compulsoryDonation then some false else if p == .trulyVoluntaryDonation then some true else none
  | .privateFunded => if funded then some p.lawfulInFreeStage else if p == .compulsoryDonation then none else some true
  | .privateUnfunded => some true

/-- No clause on a monthly "contribution to the foundation" as a condition of the place holds in a funded stage. -/
theorem no_disguised_fee (s : Stage) : mayAsk .privateFunded s true .compulsoryDonation = some false := by cases s <;> rfl

/-- The same school may charge for its nursery and not for its infant class. -/
theorem stage_by_stage : mayAsk .privateFunded .nursery false .tuition = some true ∧ mayAsk .privateFunded .infant true .tuition = some false := by decide

/-- A pupil who does not pay for a voluntary activity suffers nothing in the free teaching. [LO:2006:2 art. 88] «deberán programarse y realizarse de forma que no supongan discriminación por motivos económicos» In a stage that is paid for, the contract and the general law of obligations decide: `none`. -/
def mayExcludeFromTeachingForDebt (freeStage : Bool) : Option Bool := if freeStage then some false else none

inductive Disturbance where
  | none | slight | manifest
  deriving DecidableEq, Repr

inductive Breach where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- What the funded school risks. Unauthorised charges for activities are a minor breach, and serious when done for gain, on purpose or again; charging for the teaching is serious, unless the file shows that there was no gain, no intent, no disturbance and no repetition. Repeated serious breaches end the *concierto*.
    [LO:1985:8 art. 62] «Percibir cantidades por actividades escolares complementarias o extraescolares o por servicios escolares que no hayan sido autorizadas» «Impartir las enseñanzas objeto del concierto contraviniendo el principio de gratuidad.» «se produjo por ánimo de lucro, con intencionalidad evidente, con perturbación manifiesta en la prestación del servicio de la enseñanza o de forma reiterada o reincidente» «la reiteración o reincidencia de incumplimientos graves»
    «No obstante lo anterior, cuando del expediente administrativo instruido al efecto resulte que el incumplimiento se produjo sin ánimo de lucro, sin intencionalidad evidente y sin perturbación en la prestación de la enseñanza» -/
def breach (listedAsSerious gainIntentOrRepeated : Bool) (d : Disturbance) (repeatedSerious : Bool) : Breach :=
  if repeatedSerious then .verySerious
  else if gainIntentOrRepeated || d == .manifest || (listedAsSerious && d != .none) then .serious
  else .minor

/-- The list of serious breaches adds little: a listed one falls to minor without gain, intent, disturbance or repetition, and an unlisted one rises to serious with any of them. The list decides only when the teaching was disturbed, but not manifestly. -/
theorem list_of_serious_adds_little (a r : Bool) (d : Disturbance) (h : d ≠ .slight) : breach true a d r = breach false a d r := by
  cases a <;> cases r <;> cases d <;> first | rfl | exact absurd rfl h

/-- The end of the *concierto* by the decree of 1985. [RD:1985:2377 art. 47] «Incumplimiento grave de las obligaciones derivadas del concierto por parte de la Administración o del titular del centro.» -/
def endsByDecree : Breach → Bool
  | .minor => false
  | _ => true

/-- And by the act, which prevails. [LO:1985:8 art. 62] «El incumplimiento muy grave del concierto dará lugar a la rescisión del concierto.» «El incumplimiento grave del concierto educativo dará lugar a la imposición de multa» -/
def endsByAct : Breach → Bool
  | .verySerious => true
  | _ => false

/-- FINDING: for a serious breach the decree still ends the *concierto* where the act now gives only a fine. -/
theorem decree_behind_act : endsByDecree .serious = true ∧ endsByAct .serious = false := by decide

/-! ## Admission -/

/-- Forbidden grounds, for every publicly funded school. [LO:2006:2 art. 84] «En ningún caso habrá discriminación por razón de nacimiento, origen racial o étnico, sexo, religión, opinión, discapacidad, edad, enfermedad, orientación sexual o identidad de género o cualquier otra condición o circunstancia personal o social.» -/
inductive Criterion where
  | siblingInSchool | nearHomeOrWork | incomePerHead
  | parentWorksThere | largeFamily | singleParent | fostered | disabilityInFamily | victimOfViolenceOrTerrorism | multipleBirth
  /-- Only for the baccalaureate. -/
  | schoolRecord
  | religion | origin | abilityToPay | interviewOfFamily
  deriving DecidableEq, Repr

/-- When places are short; pupils from a feeder school go first. `none`: marks for vocational training, which have rules of their own (article 41), and a talk with the family, which the act neither lists nor forbids by name. `abilityToPay`: preference for those who can pay; `incomePerHead` is the lawful criterion that favours low incomes. [LO:2006:2 art. 84] «los criterios prioritarios de existencia de hermanos o hermanas matriculados en el centro; proximidad del domicilio o del lugar de trabajo de alguno de sus padres, madres o tutores legales y la renta per cápita de la unidad familiar» «la condición legal de familia numerosa» [LO:2006:2 art. 85] «Para las enseñanzas de bachillerato, además de a los criterios establecidos en el artículo anterior, se atenderá al expediente académico de los alumnos.» -/
def Criterion.allowed (stage : Stage) : Criterion → Option Bool
  | .religion | .origin | .abilityToPay => some false
  | .interviewOfFamily => none
  | .schoolRecord => if stage == .middleVocational || stage == .higherVocational then none else some (stage == .baccalaureate)
  | _ => some true

/-- Weight in per cent of the highest total. [LO:2006:2 art. 84] «Ninguno de estos criterios tendrá carácter excluyente ni podrá suponer más del 30 % del total de la puntuación máxima, salvo la proximidad al domicilio que podrá superar ese límite.» -/
def Criterion.weightAllowed (c : Criterion) (percent : Nat) : Bool := c == .nearHomeOrWork || decide (percent ≤ 30)

theorem marks_not_in_primary : Criterion.allowed .primary .schoolRecord = some false := rfl

/-- Moving forced by work, disability or violence gives preference in the area. [LO:2006:2 art. 84] «venga motivada por traslado de la unidad familiar debido a la movilidad forzosa de cualquiera de los padres, madres o tutores legales» The rules bind funded private schools as well. [LO:2006:2 art. 86] «Las Administraciones educativas garantizarán la igualdad en la aplicación de las normas de admisión» -/
def admissionRulesBind : School → Bool
  | .privateUnfunded => false
  | _ => true

/-! ## Private schools -/

/-- Who may own one, and leave to open. The first article speaks of Spaniards; other rules may open it to more persons.
    [LO:1985:8 art. 21] «Toda persona física o jurídica de carácter privado y de nacionalidad española tiene libertad para la creación y dirección de centros docentes privados» «Quienes tengan antecedentes penales por delitos dolosos.» «sean titulares del 20 por 100 o más del capital social» [LO:1985:8 art. 23] «se someterán al principio de autorización administrativa» -/
def ownerBarred (worksForEducationAuthority intentionalCrime barredByJudgment : Bool) (shareOfBarredPercent : Nat) (barredPersonDirects : Bool) : Bool :=
  worksForEducationAuthority || intentionalCrime || barredByJudgment || barredPersonDirects || decide (20 ≤ shareOfBarredPercent)

/-- The ideology of the school must be told; enrolment means respect for it, but religious practice is voluntary, in funded schools as well.
    [LO:2006:2 art. 115] «La matriculación de un alumno supondrá el respeto del carácter propio del centro, que deberá respetar a su vez, los derechos de los alumnos y sus familias» [LO:1985:8 art. 52] «Toda práctica confesional tendrá carácter voluntario.» (for funded schools) [LO:1985:8 art. 18] «garantía de neutralidad ideológica y respeto de las opciones religiosas y morales» (for public ones) -/
def clauseOnWorshipBinds (school : School) : Option Bool :=
  match school with
  | .privateFunded | .statePublic => some false
  | .privateUnfunded => none

/-! ## Universities -/

inductive University where
  | publicUniversity | privateUniversity
  deriving DecidableEq, Repr

/-- Who sets the price. An official degree at a public university: only the community; degrees of its own: the university with its budget; a private university: the contract.
    [LO:2023:2 art. 57] «En el caso de estudios conducentes a la obtención de títulos universitarios de carácter oficial, los precios públicos y derechos serán fijados por la Comunidad Autónoma o Administración correspondiente» «que deberán ser aprobados junto con los presupuestos anuales en los que se deban aplicar» [LO:2023:2 art. 100] «se regirá, con carácter general, por lo establecido en la normativa aplicable en función de la respectiva naturaleza jurídica que ostenten» [LO:2023:2 art. 95] «pudiendo ser entidades con ánimo de lucro» -/
inductive PriceSetter where
  | community | universityBudget | contract
  deriving DecidableEq, Repr

def priceSetter : University → (officialDegree : Bool) → PriceSetter
  | .publicUniversity, true => .community
  | .publicUniversity, false => .universityBudget
  | .privateUniversity, _ => .contract

/-- A public university cannot add a charge of its own to an official degree; amounts in cents. Students with disability and victims of violence against women, with their status shown, owe nothing for the academic services. The university may also grant exemptions of its own.
    [LO:2023:2 art. 32] «El estudiantado con discapacidad y las víctimas de violencia de género y otras formas de violencia contra la mujer tendrán derecho a una bonificación total por los servicios académicos universitarios liquidados en la matrícula en los términos establecidos en la normativa específica y mediante acreditación formal.» -/
def dueToPublicUniversity (setByCommunity : Nat) (_addedByUniversity : Nat) (disabilityOrVictimShown : Bool) : Nat :=
  if disabilityOrVictimShown then 0 else setByCommunity

/-- Its own degrees must not look like official ones, and the student must be told. [LO:2023:2 art. 7] «deberán evitar que la denominación o el formato de sus títulos propios puedan inducir a confusión con respecto a los títulos universitarios oficiales» «deberán informar al estudiantado del carácter oficial o propio de sus títulos» -/
def degreeInformationLawful (official toldOfKind nameConfusing : Bool) : Bool := toldOfKind && (official || !nameConfusing)

/-- Five in a hundred places are kept for students with disability; no one is refused for his condition; a grant is a right of whoever meets the conditions.
    [LO:2023:2 art. 31] «al menos, un 5 por ciento de las plazas ofertadas en los títulos universitarios oficiales de Grado, Máster Universitario y Doctorado para estudiantes con discapacidad» [LO:2023:2 art. 37] «no será discriminado por razón de nacimiento» [LO:2023:2 art. 32] «se reconoce el derecho subjetivo del estudiantado universitario a acceder a becas y ayudas al estudio, siempre que cumpla con los requisitos» -/
def reservedPlaces (offered : Nat) : Nat := (offered * 5 + 99) / 100

theorem reserve_example : reservedPlaces 60 = 3 ∧ reservedPlaces 61 = 4 := by decide

/-! ## Going up, repeating, titles -/

/-- Courses repeated so far. `sameCourse`: the present course has been repeated already. `exceptionalUsed`: so has the exceptional year in the fourth course. -/
structure Repeats where
  inPrimary : Nat
  inSecondary : Nat
  sameCourse : Bool
  exceptionalUsed : Bool
  deriving DecidableEq, Repr

/-- May a pupil be kept in the same course for one more year? In primary school once in the whole stage and only at the end of a cycle of two years, if the team finds that best; in secondary not twice in one course, and twice at most in all compulsory schooling, primary included. `failed`: subjects failed; in the first three courses of secondary a pupil with at most two goes up by law (`goesUpInSecondary`) and so cannot be kept. In the fourth year of secondary once more, though the most is used up, if the team thinks it helps, and then the age limit goes up by a year. `ordinaryMeasuresExhausted`: support was given first. That the primary school decides only at the end of a cycle is read from the decree, which places the decisions there. `none`: a pupil with special educational needs, who in secondary may stay a year more than the general limits where that serves the aims of the stage, and for whom primary may be made flexible, without a figure.
    [RD:2022:157 art. 17] «pudiendo introducirse medidas de flexibilización de las distintas etapas educativas, cuando se considere necesario»
    [RD:2022:217 art. 20] «la escolarización de este alumnado en la etapa de Educación Secundaria Obligatoria en centros ordinarios podrá prolongarse un año más, siempre que ello favorezca la adquisición de las competencias establecidas»
    [LO:2006:2 art. 18] «comprende tres ciclos de dos años académicos cada uno»
    [LO:2006:2 art. 20] «tras haber aplicado las medidas ordinarias suficientes, adecuadas y personalizadas» «Esta decisión solo se podrá adoptar una vez durante la etapa y tendrá, en todo caso, carácter excepcional.»
    [LO:2006:2 art. 28] «se tomará tras haber agotado las medidas ordinarias de refuerzo y apoyo» «En todo caso, el alumno o alumna podrá permanecer en el mismo curso una sola vez y dos veces como máximo a lo largo de la enseñanza obligatoria. Independientemente de que se hayan agotado el máximo de permanencias, de forma excepcional en el cuarto curso se podrá permanecer en él un año más, siempre que el equipo docente considere que esta medida favorece la adquisición de las competencias establecidas para la etapa, en cuyo caso se podrá prolongar un año el límite de edad»
    [RD:2022:157 art. 15] «Al final de cada ciclo, el equipo docente adoptará las decisiones relativas a la promoción del alumnado de manera colegiada» «el equipo docente considera que la permanencia un año más en el mismo curso es la medida más adecuada para favorecer su desarrollo» «Esta decisión solo se podrá adoptar una vez durante la etapa» -/
def mayRepeat (stage : Stage) (course : Nat) (failed : Nat) (r : Repeats) (ordinaryMeasuresExhausted teamFindsItHelpful specialNeeds : Bool) : Option Bool :=
  if stage == .secondary && course != 4 && decide (failed ≤ 2) then some false else
  let general := match stage with
  | .primary => some (ordinaryMeasuresExhausted && teamFindsItHelpful && course % 2 == 0 && r.inPrimary == 0)
  | .secondary => some (ordinaryMeasuresExhausted &&
      ((!r.sameCourse && decide (r.inPrimary + r.inSecondary < 2)) || (course == 4 && teamFindsItHelpful && !r.exceptionalUsed)))
  | _ => none
  if specialNeeds && ordinaryMeasuresExhausted && general == some false then none else general

/-- Nobody repeats the first, third or fifth year of primary school. -/
theorem no_repeating_inside_a_cycle (n : Nat) (r : Repeats) (m h : Bool) : mayRepeat .primary 3 n r m h false = some false := by simp [mayRepeat]

/-- One year lost in primary school leaves one for secondary; with two gone only the fourth course can be repeated. -/
theorem primary_counts_for_secondary : mayRepeat .secondary 2 4 ⟨1, 0, false, false⟩ true true false = some true ∧ mayRepeat .secondary 2 4 ⟨1, 1, false, false⟩ true true false = some false ∧
    mayRepeat .secondary 4 4 ⟨1, 1, false, false⟩ true true false = some true ∧ mayRepeat .secondary 4 4 ⟨1, 1, true, true⟩ true true false = some false := by decide

/-- Repeating is never the first measure. -/
theorem support_first (s : Stage) (c f : Nat) (r : Repeats) (h n : Bool) : mayRepeat s c f r false h n ≠ some true := by
  unfold mayRepeat; split
  · simp
  · cases s <;> simp

/-- The last year in which a course may end for the pupil: eighteen, nineteen after the exceptional year in the fourth course or with special educational needs in an ordinary school. Both together are read as adding up, since the decree grants the second without prejudice to the first. [RD:2022:217 art. 20] «Sin menoscabo de lo dispuesto en los apartados 5, 6 y 7 del artículo 16» -/
def mayStayInSecondary (birthYear courseEndsInYear : Nat) (exceptionalFourthYear specialNeedsYear : Bool) : Bool := decide (courseEndsInYear ≤ birthYear + 18 + exceptionalFourthYear.toNat + specialNeedsYear.toNat)

/-- Going up in secondary school. With at most two subjects failed it is a right; with more the team as a body judges. A rule of a school that keeps everyone with one failed subject has no place.
    [LO:2006:2 art. 28] «serán adoptadas de forma colegiada por el equipo docente» «En todo caso promocionarán quienes hayan alcanzado los objetivos de las materias o ámbitos cursados o tengan evaluación negativa en una o dos materias.» «le permita seguir con éxito el curso siguiente»
    [RD:2022:217 art. 16] «Promocionarán quienes hayan superado las materias o ámbitos cursados o tengan evaluación negativa en una o dos materias.» -/
def goesUpInSecondary (failed : Nat) (teamJudgesFavourably : Finding) : Option Bool :=
  if failed ≤ 2 then some true else teamJudgesFavourably.decide true false

theorem two_failed_go_up (f : Finding) : goesUpInSecondary 2 f = some true := rfl

/-- Before the fourth course whoever goes up by law cannot be kept back, not even with the consent of all. -/
theorem not_both (c n : Nat) (hc : c ≠ 4) (hn : n ≤ 2) (r : Repeats) (m h s : Bool) (f : Finding) :
    goesUpInSecondary n f = some true ∧ mayRepeat .secondary c n r m h s = some false := by
  constructor
  · simp [goesUpInSecondary, hn]
  · simp [mayRepeat, hc, hn]

/-- The adapted curriculum is the measure for pupils with special educational needs; that alone keeps nobody from going up or from the title.
    [LO:2006:2 art. 20] «serán los incluidos en las correspondientes adaptaciones del currículo, sin que este hecho pueda impedirles promocionar de ciclo o etapa»
    [LO:2006:2 art. 28] «sin que este hecho pueda impedirles la promoción o titulación» -/
def adaptedCurriculumBarsTitle : Bool := false

/-- The title of secondary school rests on the judgment of the teachers as a body on competences and aims. A criterion that fixes how many subjects, or which, may be failed is not open to the administration.
    [LO:2006:2 art. 31] «hayan adquirido las competencias establecidas y alcanzado los objetivos de la etapa, sin perjuicio de lo establecido en el apartado 10 del artículo 28» «serán adoptadas de forma colegiada por el profesorado del alumno o alumna»
    [RD:2022:217 art. 17] «a juicio del equipo docente» «siempre que dichos criterios no impliquen la fijación del número ni la tipología de las materias no superadas» -/
def secondaryTitle (competencesAndAims : Finding) : Option Bool := competencesAndAims.decide true false
inductive TitleCriterion where
  | guidanceOnCompetences | numberOfFailedSubjects | certainSubjectsPassed
  deriving DecidableEq, Repr
def TitleCriterion.lawful : TitleCriterion → Bool
  | .guidanceOnCompetences => true
  | _ => false

/-- Without the title: a certificate of the years and competences for everyone, and special tests of the failed subjects. The act opens the tests to all who end the fourth course without the title and names no time; the decree gives those above the age limit the two courses that follow and says nothing of the others: `none`. A finished basic vocational cycle gives the title of secondary school and that of *Técnico Básico*.
    [LO:2006:2 art. 31] «En cualquier caso, todos los alumnos y alumnas recibirán, al concluir su escolarización en la educación secundaria obligatoria, una certificación oficial»
    [LO:2006:2 art. 28] «podrán alcanzarla a través de la realización de pruebas o actividades personalizadas extraordinarias de las materias que no hayan superado»
    [RD:2022:217 art. 17] «podrán hacerlo en los dos cursos siguientes a través de la realización de pruebas o actividades personalizadas extraordinarias» «sin perjuicio de lo establecido en el artículo 20.3»
    [LO:2006:2 art. 44] «Los alumnos y alumnas que superen un ciclo formativo de grado básico recibirán el título de Graduado en Educación Secundaria Obligatoria.» -/
def specialTestsOpen (coursesSinceEnd : Nat) (overAgeLimit : Bool) : Option Bool :=
  if overAgeLimit then some (decide (1 ≤ coursesSinceEnd) && decide (coursesSinceEnd ≤ 2)) else none

/-- *Bachillerato*: two courses, at most four years in the ordinary regime, one after the other or not. From first to second with two failed subjects at most.
    [LO:2006:2 art. 32] «Los alumnos y alumnas podrán permanecer cursando Bachillerato en régimen ordinario durante cuatro años.» «quienes estén en posesión del título de Graduado en Educación Secundaria Obligatoria»
    [LO:2006:2 art. 36] «cuando hayan superado las materias cursadas o tengan evaluación negativa en dos materias, como máximo»
    [RD:2022:243 art. 21] «tengan evaluación negativa en dos materias como máximo» «podrán matricularse de ellas sin necesidad de cursar de nuevo las materias superadas, o podrán optar, asimismo, por repetir el curso completo»
    [RD:2022:243 art. 5] «durante cuatro años, consecutivos o no» -/
def goesUpInBaccalaureate (failed : Nat) : Bool := decide (failed ≤ 2)
def mayGoOnInBaccalaureate (yearsDone : Nat) : Bool := decide (yearsDone < 4)

/-- With three failed subjects the two stages part: in *bachillerato* no judgment of the team helps. -/
theorem three_failed (f : Finding) : goesUpInBaccalaureate 3 = false ∧ goesUpInSecondary 3 f = f.decide true false := by constructor <;> rfl

/-- The title of *Bachiller*: all subjects, or all but one by exception, when all four conditions hold; then it is in the power of the team and no right. `average`: of all subjects of the stage, the failed one with its mark, in hundredths rounded down, so that 4.996 counts as below five (reading: the decree rounds only the mark on the title).
    [LO:2006:2 art. 37] «Para obtener el título de Bachiller será necesaria la evaluación positiva en todas las materias de los dos cursos de bachillerato.» «No obstante lo anterior, el alumnado que tenga el título de Técnico o Técnica en Formación Profesional podrá obtener el título de Bachiller por la superación de las asignaturas necesarias»
    [LO:2006:2 art. 37] «salvo una, siempre que en ella no se haya producido una inasistencia continuada y no justificada»
    [RD:2022:243 art. 22] «Excepcionalmente, el equipo docente podrá decidir la obtención del título de Bachiller por un alumno o alumna que haya superado todas las materias salvo una, siempre que se cumplan además todas las condiciones siguientes» «una inasistencia continuada y no justificada» «se haya presentado a las pruebas y realizado las actividades necesarias para su evaluación, incluidas las de la convocatoria extraordinaria» «que la media aritmética de las calificaciones obtenidas en todas las materias de la etapa sea igual o superior a cinco» -/
structure Finalist where
  failed : Nat
  aimsReached : Bool
  unexcusedAbsence : Bool
  satAllTests : Bool
  average : Nat
  deriving DecidableEq, Repr
inductive TitleAnswer where
  | right | teamMayGrant | no
  deriving DecidableEq, Repr
def baccalaureateTitle (f : Finalist) : TitleAnswer :=
  if f.failed = 0 then .right
  else if f.failed = 1 ∧ f.aimsReached = true ∧ f.unexcusedAbsence = false ∧ f.satAllTests = true ∧ 500 ≤ f.average then .teamMayGrant
  else .no

theorem one_failed_is_never_a_right (f : Finalist) (h : f.failed ≠ 0) : baccalaureateTitle f ≠ .right := by
  unfold baccalaureateTitle; simp only [h, ite_false]; split <;> simp
theorem average_below_five (f : Finalist) (h1 : f.failed = 1) (h2 : f.average < 500) : baccalaureateTitle f = .no := by
  unfold baccalaureateTitle; simp [h1]; omega

/-! ### Access to vocational cycles and the university -/

structure Applicant where
  secondaryTitle : Bool
  /-- *Técnico Básico*. -/
  basicTechnician : Bool
  /-- *Técnico* (middle grade). -/
  technician : Bool
  bachiller : Bool
  /-- *Técnico Superior*. -/
  higherTechnician : Bool
  universityDegree : Bool
  /-- Passed the preparatory course or the entrance test for this grade. -/
  courseOrTest : Bool
  /-- Age reached in the calendar year: of the test, or for the basic grade the current one. -/
  ageInYear : Nat
  /-- Third course of secondary done, or by exception the second. -/
  thirdOrExceptionallySecond : Bool
  proposedByTeam : Bool
  deriving DecidableEq, Repr

/-- *Bachillerato* is open with any title of vocational training; titles of art and design and of sports, which open it too, are entered under the same grade. A university degree is not in its list. Special basic cycles for persons over seventeen (article 42.6) are not modelled.
    [LO:2006:2 art. 32] «quienes estén en posesión de cualquiera de los títulos de formación profesional, de artes plásticas y diseño o de Enseñanzas Deportivas»
    [LO:2006:2 art. 41] «El acceso a los ciclos formativos de grado básico requerirá el cumplimiento simultáneo de las siguientes condiciones» «Tener cumplidos quince años, o cumplirlos durante el año natural en curso.» «Haber cursado el tercer curso de educación secundaria obligatoria o, excepcionalmente, haber cursado el segundo curso.» «se requerirá tener diecisiete años como mínimo, cumplidos en el año de realización de la prueba» «se requerirá tener diecinueve años como mínimo, cumplidos en el año de realización de la prueba» «Estar en posesión del título de Técnico Básico.» «Poseer el título de Técnico de Grado Medio de Formación Profesional.» «Estar en posesión de un título de Técnico Superior de Formación Profesional o grado universitario.»
    [LO:2006:2 art. 30] «El equipo docente podrá proponer a padres, madres o tutores legales y al propio alumno o alumna, a través del consejo orientador, su incorporación» -/
def mayEnter (a : Applicant) : Stage → Option Bool
  | .basicVocational => some (decide (15 ≤ a.ageInYear) && a.thirdOrExceptionallySecond && a.proposedByTeam)
  | .middleVocational => some (a.secondaryTitle || a.basicTechnician || (a.courseOrTest && decide (17 ≤ a.ageInYear)))
  | .higherVocational => some (a.bachiller || a.technician || a.higherTechnician || a.universityDegree || (a.courseOrTest && decide (19 ≤ a.ageInYear)))
  | .baccalaureate => some (a.secondaryTitle || a.basicTechnician || a.technician || a.higherTechnician)
  | _ => none

/-- Courses a pupil may stay in a vocational cycle: twice its length, and one more where proven circumstances of a pupil with need of special support advise it. The text sets this as a general rule, so exceptions of the administration stay possible.
    [LO:2006:2 art. 42] «podrán permanecer cursando un ciclo formativo, con carácter general, durante un tiempo máximo que no supere el doble de los cursos asignados al ciclo» «este alumnado podrá contar con un curso adicional» -/
def mostCoursesInCycle (coursesOfCycle : Nat) (specialSupportAdvisesMore : Bool) : Nat := 2 * coursesOfCycle + specialSupportAdvisesMore.toNat

theorem two_year_cycle : mostCoursesInCycle 2 false = 4 ∧ mostCoursesInCycle 2 true = 5 := by decide

/-- A test passed at sixteen opens nothing; the title has no age. -/
theorem test_needs_age : mayEnter ⟨false, false, false, false, false, false, true, 16, true, false⟩ .middleVocational = some false ∧
    mayEnter ⟨true, false, false, false, false, false, false, 16, true, false⟩ .middleVocational = some true := by decide

/-- FINDING: the rule on admission to the university still leans on article 42 of Ley Orgánica 6/2001, which the act of 2023 repealed whole. The basic norms of the government on admission so have their base in article 38 alone and in the act of 2023; nothing is lost but the reference.
    [LO:2006:2 art. 38] «De acuerdo con lo dispuesto en el artículo 42 de la Ley Orgánica 6/2001, de Universidades, y el apartado 1 de este artículo, el Gobierno establecerá la normativa básica» «Para acceder a los estudios universitarios será necesaria la superación de una prueba»
    [LO:2006:2 art. da-33] «Podrán acceder a la universidad sin necesidad de realizar la prueba de acceso regulada en el artículo 38 de esta Ley»
    [LO:2023:2 art. dd-unica] «Quedan expresamente derogadas: a) La Ley Orgánica 6/2001, de 21 de diciembre, de Universidades.»
    Was the act named still in force? Asked only of days since it began to apply. -/
def universitiesAct2001InForce (d : Date) : Bool := decide (d < (⟨2023, 4, 12⟩ : Date))
theorem reference_to_a_repealed_act : universitiesAct2001InForce ⟨2023, 4, 11⟩ = true ∧ universitiesAct2001InForce ⟨2023, 4, 12⟩ = false := by decide

end SpanishLaw.Public.Education
