import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Public staff: religion teachers, staff registers, mutual insurance of civil servants, complaints of soldiers

Four special regimes beside the basic statute (`CivilService`): teachers of religion in state schools; the central staff register (*Registro Central de Personal*); membership of the *Mutualidad General de Funcionarios Civiles del Estado* (MUFACE); initiatives and complaints of
members of the armed forces.

COVERS RD:2007:696 1-7, da-unica
COVERS LO:2006:2 da-3
COVERS RDLEG:2015:5 71
COVERS RD:1999:2073 5, 9-14, 16, 18
COVERS RD:1986:1405 15, 17
COVERS RDLEG:2000:4 3, 7, 8, 10, 15, 20, 21, da-10
COVERS RD:2003:375 10, 13, 15
COVERS LO:2011:9 28
COVERS RD:2014:176 2-12
LEFT OUT RD:2007:696 1, 2, 5: object, other sources, contents of the written contract
LEFT OUT RD:1999:2073 5: staff of other bodies by agreement, university teachers
LEFT OUT RD:1999:2073 10, 11, 12, 16: form of the documents, entries without a notice, own procedure for short contracts, who may ask for a correction
LEFT OUT RDLEG:2015:5 71: contents by agreement between administrations
LEFT OUT RDLEG:2000:4 3: civil servants on trial, in the way the regulation says
LEFT OUT RDLEG:2015:2 15: fixed-term contracts in general; see `Labour.FixedTerm`
LEFT OUT RDLEG:2000:4 7: that who is promoted into another corps pays into the general scheme as well
LEFT OUT RDLEG:2000:4 10: base and rate of the contribution, smaller parts for an incomplete extra payment, repayment of what was paid too much
LEFT OUT RDLEG:2000:4 20: retirement for incapacity
LEFT OUT RDLEG:2000:4 da-10: revision by the mutual society and offsetting; others who made the undue payment possible
LEFT OUT RD:2003:375 13, 15: relatives beyond those named here
LEFT OUT LO:2011:9 28: how initiatives go up the chain of command
LEFT OUT RD:2014:176 3, 4, 6, 7, 9: soldiers whose condition is suspended, working groups, persons named to receive initiatives, yearly report
LEFT OUT LO:2014:8 7: other serious faults
-/

namespace SpanishLaw.Public.PublicStaff

open SpanishLaw.Core

/-! ## Teachers of religion -/

/-- Someone who is to teach a religion in a state school without being a civil servant of the teaching corps.
    [RD:2007:696 art. 3] «será necesario reunir los mismos requisitos de titulación exigibles, o equivalentes, en el respectivo nivel educativo, a los funcionarios docentes no universitarios» «haber sido propuestos por la Autoridad de la Confesión religiosa para impartir dicha enseñanza y haber obtenido la declaración de idoneidad o certificación
    equivalente» «todo ello con carácter previo a su contratación» «Tener cumplidos 18 años de edad.» «No haber sido separado, mediante expediente disciplinario, del servicio de cualquier Administración Pública, ni hallarse inhabilitado»
    [LO:2006:2 art. da-3] «la propuesta para la docencia corresponderá a las entidades religiosas y se renovará automáticamente cada año» -/
structure ReligionTeacher where
  degreeOfTheLevel : Bool
  proposedByReligiousAuthority : Bool
  declaredSuitable : Bool
  mayWorkInSpain : Bool
  age : Nat
  fit : Bool
  dismissedOrDisqualified : Bool
  deriving DecidableEq, Repr
def ReligionTeacher.employable (t : ReligionTeacher) : Bool :=
  t.degreeOfTheLevel && t.proposedByReligiousAuthority && t.declaredSuitable && t.mayWorkInSpain && decide (18 ≤ t.age) && t.fit && !t.dismissedOrDisqualified

/-- The administration alone cannot appoint: without the religious authority there is no contract. -/
theorem no_contract_without_proposal (t : ReligionTeacher) (h : t.proposedByReligiousAuthority = false) : t.employable = false := by simp [ReligionTeacher.employable, h]

/-- Kind of contract: permanent, save for one who stands in for the holder of the post. The hours may change with the needs of the schools.
    [RD:2007:696 art. 4] «será por tiempo indefinido, salvo en los casos de sustitución del titular de la relación laboral que se realizará de conformidad con el artículo 15.1.c) del Estatuto de los Trabajadores y sin perjuicio de lo dispuesto en las causas de extinción del contrato que figuran en el presente real decreto» «sin perjuicio de las modificaciones que a
    lo largo de su duración y por razón de la planificación educativa, deban de producirse respecto de la jornada de trabajo y/o Centro»
    [RD:2007:696 art. da-unica] «pasaran automáticamente a tener una relación laboral por tiempo indefinido en los términos previstos en este real decreto, salvo que concurra alguna de las causas de extinción del contrato prevista en el artículo 7»
    The article 15.1.c named here is gone from the statute; replacement now stands in [RDLEG:2015:2 art. 15] «Podrán celebrarse contratos de duración determinada para la sustitución de una persona trabajadora con derecho a reserva de puesto de trabajo». -/
def permanentContract (standsInForHolder : Bool) : Bool := !standsInForHolder

/-- The yearly renewal of the proposal is not a yearly contract. Pay is that of an interim teacher.
    [LO:2006:2 art. da-3] «Estos profesores percibirán las retribuciones que correspondan en el respectivo nivel educativo a los profesores interinos.» -/
def payOfTeacher (payOfInterimTeacher : NatCents) : NatCents := payOfInterimTeacher

/-- What must be weighed when posts are given. [RD:2007:696 art. 6] «La experiencia docente como profesor de religión, de manera preferente en centros públicos y en el mismo nivel educativo» «Las titulaciones académicas» «Los cursos de formación y perfeccionamiento» «Se respetará, en todo caso, los principios de igualdad, merito, capacidad y publicidad.» -/
inductive Merit where
  | teachingExperience | degrees | courses
  /-- A letter of the bishop or other religious authority beyond the proposal and the declaration. -/
  | religiousRecommendation
  deriving DecidableEq, Repr
def Merit.mustBeWeighed : Merit → Bool
  | .religiousRecommendation => false
  | _ => true

/-- How the contract ends.
    [RD:2007:696 art. 7] «a) Cuando la Administración competente adopte resolución en tal sentido, previa incoación de expediente disciplinario. b) Por revocación ajustada a derecho de la acreditación o de la idoneidad para impartir clases de religión por parte de la Confesión religiosa que la otorgó. c) Por las demás causas de extinción previstas en el Estatuto de los
    Trabajadores.»
    [LO:2006:2 art. da-3] «La remoción, en su caso, se ajustará a derecho.» -/
inductive TeacherEnd where
  | disciplinary (proceedingsHeld : Bool)
  /-- The religious authority takes the declaration back; `none`: whether that was lawful has not been judged. -/
  | suitabilityRevoked (lawful : Option Bool)
  | groundOfWorkersStatute
  | residencePermitLost
  /-- The course has ended. -/
  | endOfSchoolYear
  deriving DecidableEq, Repr
def TeacherEnd.ends : TeacherEnd → Option Bool
  | .disciplinary p => some p
  | .suitabilityRevoked l => l
  | .groundOfWorkersStatute | .residencePermitLost => some true
  | .endOfSchoolYear => some false

/-- The word of the religious authority does not suffice; a court can test it. -/
theorem revocation_can_be_tested : TeacherEnd.ends (.suitabilityRevoked none) = none ∧ TeacherEnd.ends (.suitabilityRevoked (some false)) = some false := ⟨rfl, rfl⟩

/-! ## Registers of staff -/

/-- Every administration keeps one. [RDLEG:2015:5 art. 71] «Cada Administración Pública constituirá un Registro en el que se inscribirán los datos relativos al personal»
    [RD:1986:1405 art. 15] «constituirán sus correspondientes Registros de Personal, en los que deberá inscribirse todo el personal dependiente de las mismas»
    How often one that has no link by wire reports to the central register, in months: [RD:1986:1405 art. 17] «remitirán mensualmente una cinta magnética» «Las Administraciones Públicas que no dispongan de un sistema informático remitirán trimestralmente al Registro Central de Personal relaciones nominales» -/
def reportEveryMonths (computerized : Bool) : Nat := if computerized then 1 else 3

inductive Entry where
  /-- Appointment as civil servant, interim or trusted staff, or an employment contract. -/
  | appointment
  | postTakenOrLeft | administrativeSituation | seniority | compatibility | retirement | sanction | leaveThatTouchesPay | finalJudgment
  /-- Beliefs, union membership, health, origin. -/
  | speciallyProtectedData
  deriving DecidableEq, Repr
inductive Seat where
  /-- *Inscripción.* -/
  | inscription
  /-- *Anotación.* -/
  | annotation
  | never
  deriving DecidableEq, Repr
/-- [RD:1999:2073 art. 10] «Son inscripciones aquellos asientos en los que se registra el establecimiento de cualquier relación laboral o funcionarial de una persona con la Administración.»
    [RD:1999:2073 art. 12] «Serán objeto de inscripción las resoluciones de nombramiento de funcionarios de carrera, en prácticas, interinos, las de personal eventual, las integraciones en otros Cuerpos o Escalas y la formalización de contratos laborales.»
    [RD:1999:2073 art. 13] «1. Tomas de posesión en plazas, destinos y puestos de trabajo. 2. Ceses en plazas, destinos y puestos de trabajo.» «4. Cambios de situación administrativa.» «8. Jubilaciones.» «10. Reconocimientos de trienios.» «12. Autorizaciones o reconocimientos de compatibilidad.» «14. Premios, sanciones, condecoraciones y menciones. 15. Licencias y permisos que tuvieran
    repercusión en nómina o en el cómputo del tiempo de servicio activo.» «20. Sentencias firmes relacionadas con su condición de funcionario.»
    [RD:1999:2073 art. 18] «no podrán figurar ninguno de los datos a que hace referencia el artículo 7, apartados 2 y 3, de la Ley Orgánica 15/1999» -/
def Entry.seat : Entry → Seat
  | .appointment => .inscription | .speciallyProtectedData => .never | _ => .annotation

/-- The entry neither makes the act nor heals it. [RD:1999:2073 art. 10] «no presupone ni condiciona su eficacia constitutiva, ni podrá convalidar sus posibles contenidos ilícitos o irregulares» `registered` therefore does not appear in the result. -/
def appointmentValid (lawful _registered : Bool) : Bool := lawful
theorem entry_heals_nothing (r : Bool) : appointmentValid false r = false := rfl
theorem missing_entry_harms_nothing : appointmentValid true false = true := rfl

/-- Last days for the office to report an act and for the register to enter it, in working days as in administrative procedure.
    [RD:1999:2073 art. 11] «dentro del plazo máximo de tres días desde la fecha en que fueran dictados o desde que tuvieran conocimiento de los mismos» «en un plazo máximo de tres días desde la recepción de la comunicación» -/
def reportActBy (p : Place) (known : Date) : Date := adminDaysExpiry p known 3
def enterBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 3

/-- Last day of a provisional entry that no office confirms. [RD:1999:2073 art. 14] «sólo podrán mantenerse durante el plazo de noventa días naturales» «prorrogando el plazo en otros noventa días naturales» «la anotación provisional será cancelada» -/
def provisionalUntil (entered : Date) : Date := (entered.addDays 90).addDays 90
theorem provisional_example : provisionalUntil ⟨2026, 1, 1⟩ = ⟨2026, 6, 30⟩ := by decide

/-- One number for the person, one more for every appointment. [RD:1999:2073 art. 9] «Este número será el mismo durante toda la vida administrativa de los interesados» «salvo para corregir errores materiales»
    An entry is struck out when its act is annulled: [RD:1999:2073 art. 16] «cuando los actos que acrediten hayan sido anulados por la Administración o por sentencia firme» -/
def struckOut (actAnnulled finalOrByAdministration : Bool) : Bool := actAnnulled && finalOrByAdministration

/-! ## Membership of MUFACE -/

inductive Staff where
  | careerCivilOfState
  /-- *Funcionario en prácticas* for a corps of the State. -/
  | onTrialForState
  | local | autonomousBodyOwnCorps | military | justice | socialSecurity | newOfRegion | university | interimOfState | employee
  /-- Career civil servant of the State, transferred to a region, who of his own will entered a corps of the region. He may choose to stay a member: see `Situation`. -/
  | transferredIntoRegionalCorps
  deriving DecidableEq, Repr
/-- [RDLEG:2000:4 art. 3] «a) Los funcionarios de carrera de la Administración Civil del Estado. b) Los funcionarios en prácticas que aspiren a incorporarse a Cuerpos de la Administración Civil del Estado» «Quedan excluidos de este Régimen especial y se regirán por sus normas específicas: a) Los funcionarios de la Administración Local. b) Los funcionarios de organismos autónomos. c) Los
    funcionarios de Administración Militar. d) Los funcionarios de la Administración de Justicia. e) Los funcionarios de la Administración de la Seguridad Social. f) Los funcionarios de nuevo ingreso y en prácticas de las Comunidades Autónomas. g) Los funcionarios de carrera de la Administración Civil del Estado transferidos a las Comunidades Autónomas, que hayan ingresado o ingresen voluntariamente en Cuerpos o Escalas propios de la Comunidad Autónoma de destino, cualquiera que sea el sistema de acceso. h) El personal de administración y servicios propio de las universidades.»
    [RD:2003:375 art. 13] «serán afiliados a MUFACE con efectos del día de inicio del período de prácticas, salvo que ya tuvieran la condición de mutualistas» -/
def Staff.compulsory : Staff → Bool
  | .careerCivilOfState | .onTrialForState => true
  | _ => false

/-- What becomes of the member when his situation changes. -/
inductive Situation where
  | activeService
  | specialServices
  /-- Special services for the Union or another international body whose own scheme he must join. -/
  | specialServicesInternational
  | serviceInRegion | awaitingPost | compulsoryLeave | leaveToCareForRelatives | scienceLeave | suspended
  | voluntaryLeave
  /-- Voluntary leave after promotion to a corps of a region or an autonomous body, having chosen in time to stay. -/
  | voluntaryLeaveAfterPromotionHavingOpted
  | retired
  | lostCondition
  /-- Took his pension rights over to the scheme of the Union. -/
  | transferredPensionRightsToUnion
  /-- Must join the scheme of the armed forces. -/
  | armedForcesScheme
  deriving DecidableEq, Repr
inductive Status where
  /-- Member as in active service. -/
  | member
  /-- Out, but may stay at his own cost. -/
  | outUnlessPays
  /-- Out, with no way to stay. -/
  | out
  /-- Member who may choose to suspend it. -/
  | maySuspend
  deriving DecidableEq, Repr
/-- The leave for science entered the list on 21 November 2026.
    [RDLEG:2000:4 art. 7] «a) Servicios especiales, salvo lo dispuesto en el párrafo c) del apartado 1 y en el apartado 3 del artículo 8. b) Servicios en Comunidades Autónomas. c) Expectativa de destino. d) Excedencia forzosa. e) Excedencia por el cuidado de familiares. f) Excedencia temporal, de conformidad con lo dispuesto en los apartados 3 y 4 del artículo 17 de la Ley 14/2011» «g)
    Suspensión provisional o firme de funciones.» «Igualmente conservarán la condición de mutualista» «cuando sean declarados jubilados» «quedarán incluidos obligatoriamente en el Régimen General de la Seguridad Social, sin perjuicio de que puedan mantener la condición de mutualistas»
    [RDLEG:2000:4 art. 8] «Los funcionarios que pasen a la situación de excedencia voluntaria, en cualquiera de sus modalidades, salvo que ejerciten la opción de mantener la condición de mutualistas, en los supuestos establecidos en el apartado 3 del artículo 7.» «Los funcionarios que pierdan tal condición, cualquiera que sea la causa.» «Los funcionarios que ejerciten el derecho de transferencia» «Los funcionarios que sean afiliados obligatoriamente al Régimen especial de la Seguridad Social de las Fuerzas Armadas» «los funcionarios a que se refieren los párrafos a), b) y c) del apartado 1 de este artículo, siempre que abonen exclusivamente a su cargo las cuotas
    correspondientes al funcionario y al Estado» «Podrán optar por suspender el alta» «siempre que no estén incluidos en el supuesto contemplado en el párrafo c) del apartado 1 de este artículo» -/
def Situation.status : Situation → Status
  | .voluntaryLeave | .lostCondition | .transferredPensionRightsToUnion => .outUnlessPays
  | .armedForcesScheme => .out
  | .specialServicesInternational => .maySuspend
  | _ => .member

/-- The regulation of 2003 knows no exception for voluntary leave. [RD:2003:375 art. 10] «Los funcionarios que pasen a la situación de excedencia voluntaria, en cualquiera de sus modalidades.» -/
def statusByRegulation : Situation → Status
  | .voluntaryLeave | .voluntaryLeaveAfterPromotionHavingOpted | .lostCondition | .transferredPensionRightsToUnion => .outUnlessPays
  | .armedForcesScheme => .out
  | .specialServicesInternational => .maySuspend
  | _ => .member

/-- FINDING: the act has since 2017 let a civil servant promoted into a corps of a region or of an autonomous body stay a member without leaving first; the regulation was never adapted and puts him out unless he pays both shares. They differ there and nowhere else; the act prevails. -/
theorem regulation_lags_behind (s : Situation) : s.status ≠ statusByRegulation s ↔ s = .voluntaryLeaveAfterPromotionHavingOpted := by cases s <;> decide

/-- Last days to choose, each time once only: after a promotion; and to stay at one's own cost on voluntary leave. Who lets the second pass can never come back as a volunteer.
    [RDLEG:2000:4 art. 7] «deberán ejercitar esta opción, por una sola vez, en el plazo de quince días desde la toma de posesión en el nuevo Cuerpo o Escala»
    [RD:2003:375 art. 10] «No obstante lo dispuesto en el apartado precedente, podrán mantener la situación de alta como mutualistas voluntarios» «en el plazo de un mes, a partir de la fecha de recepción de la notificación, o de la fecha de efectos si ésta fuera posterior» «no podrá instarse ni recuperarse la condición de mutualista con carácter voluntario» «No corresponderá el derecho de opción a aquellos funcionarios que pasen a excedencia voluntaria como consecuencia del pase a otro cuerpo o escala de la
    Administración Civil del Estado incluido en el ámbito de aplicación de este reglamento.» -/
def chooseAfterPromotionBy (p : Place) (possession : Date) : Date := adminDaysExpiry p possession 15
def stayAtOwnCostBy (p : Place) (notified effective : Date) : Date := adminExpiry p (Date.max notified effective) (.months 1)

/-- Monthly contribution of a volunteer: both shares. -/
def monthlyCost (volunteer : Bool) (ownShare stateShare : NatCents) : NatCents := if volunteer then ownShare + stateShare else ownShare

/-- The yearly contribution is paid in fourteen parts, twice in June and in December; no one who is retired or on leave to care for children or relatives pays.
    [RDLEG:2000:4 art. 10] «con excepción de los mutualistas jubilados y de quienes se encuentren en la situación de excedencia voluntaria para atender al cuidado de hijos o familiares» «dividiendo por catorce la cantidad resultante» «se abonará doblemente en los meses de junio y diciembre» «prescribirá a los cuatro años» -/
def contributionOfMonth (yearly : NatCents) (month : Nat) (exempt : Bool) : NatCents :=
  if exempt then 0 else if month = 6 ∨ month = 12 then 2 * (yearly / 14) else yearly / 14

/-- A relative can be covered through the member if he lives with him and at his cost, has little of his own, and is covered by no other scheme. `minimumWageYear`: the minimum wage of a year.
    [RD:2003:375 art. 15] «Vivir con el titular del derecho y a sus expensas. No se apreciará falta de convivencia en los casos de separación transitoria y ocasional» «superiores al doble del salario mínimo interprofesional» «No estar protegidos, por título distinto»
    [RDLEG:2000:4 art. 15] «será incompatible con la condición de asegurado o beneficiario a efectos de la asistencia sanitaria a través del Sistema Nacional de Salud» A newborn child is cared for in any case: «salvo en el caso del recién nacido cuando la madre sea mutualista o beneficiaria y en los supuestos de adopción o acogimiento, durante los primeros quince días» -/
def relativeCovered (livesWithAndSupported coveredElsewhere : Bool) (income minimumWageYear : NatCents) : Bool :=
  livesWithAndSupported && !coveredElsewhere && decide (income ≤ 2 * minimumWageYear)

/-- Pay of the third month of sick leave. -/
structure SickPay where
  /-- Salary, seniority and grade. -/
  basic : NatCents
  /-- One extra payment. -/
  extraPayment : NatCents
  complementary : NatCents
  deriving DecidableEq, Repr
/-- Allowance from the fourth month on, besides the basic pay; both together never above the pay of the third month.
    [RDLEG:2000:4 art. 21] «Desde el cuarto mes percibirá las retribuciones básicas, la prestación por hijo a cargo, en su caso, y un subsidio por incapacidad temporal» «la mayor de las dos cantidades siguientes: 1.ª El 80 por ciento de las retribuciones básicas (sueldo, trienios y grado, en su caso), incrementadas en la sexta parte de una paga extraordinaria, correspondientes al tercer mes
    de licencia. 2.ª El 75 por ciento de las retribuciones complementarias devengadas en el tercer mes de licencia.» «En ningún caso la suma resultante de las cantidades a cargo del órgano para el que presta sus funciones el mutualista y la del subsidio podrá exceder del importe de las percepciones que el funcionario tuviera en el tercer mes de licencia.»
    «tendrá una cuantía igual al 100 por ciento de las retribuciones complementarias devengadas desde el tercer mes de licencia» (gift of organs) -/
def SickPay.allowance (s : SickPay) (organGift : Bool) : NatCents :=
  if organGift then s.complementary
  else min s.complementary (max (applyBpsFloor (s.basic + s.extraPayment / 6) 8000) (applyBpsFloor s.complementary 7500))

/-- With small complements nothing is lost by the change in the fourth month; with large ones up to a quarter of them. -/
theorem fourth_month :
    (SickPay.mk (euros 1200) (euros 1100) (euros 800)).allowance false = euros 800 ∧ (SickPay.mk (euros 1200) (euros 1100) (euros 2000)).allowance false = euros 1500 ∧ (SickPay.mk (euros 1200) (euros 1100) (euros 1300)).allowance false = 110666 := by decide

theorem allowance_at_least_three_quarters (s : SickPay) (o : Bool) : applyBpsFloor s.complementary 7500 ≤ s.allowance o := by
  have h : applyBpsFloor s.complementary 7500 ≤ s.complementary := applyBpsFloor_le_self _ (by decide)
  unfold SickPay.allowance; split
  · exact h
  · exact Nat.le_min.mpr ⟨h, Nat.le_max_right _ _⟩

/-- A new illness, for the count of the months. [RDLEG:2000:4 art. 20] «cuando las enfermedades que padezca el funcionario sean diferentes o no tengan relación directa con las del proceso anterior y, en todo caso, cuando se hayan interrumpido las licencias durante un periodo mínimo de 6 meses» -/
def newIllness (related : Bool) (lastLeaveEnded newLeave : Date) : Bool := !related || decide (lastLeaveEnded.addMonths 6 ≤ newLeave)

/-- Last day to ask back a benefit unduly paid. [RDLEG:2000:4 art. da-10] «prescribirá a los cuatro años, contados a partir de la fecha de su cobro, o desde que fue posible ejercitar la acción para exigir su devolución» -/
def refundUntil (paidOrClaimable : Date) : Date := civilExpiry paidOrClaimable (.years 4)

/-! ## Initiatives and complaints of soldiers -/

/-- What a soldier writes to his command. -/
structure Request where
  /-- On staff rules or living conditions. -/
  onPersonnelOrLivingConditions : Bool
  /-- On defence policy, operations, the use of force, or how a procedure is handled. -/
  onOperationsOrProceedings : Bool
  /-- It would need a change of the rules in force. -/
  asksToChangeRules : Bool
  /-- He objects to how things are, rather than propose something to be done. -/
  objects : Bool
  /-- Persons who signed it, or for whom it is made. -/
  signatories : Nat
  sameAlreadyStudied : Bool
  deriving DecidableEq, Repr
inductive Class where
  | initiative | complaint | inadmissible
  deriving DecidableEq, Repr
/-- [LO:2011:9 art. 28] «El militar podrá plantear iniciativas y quejas relativas al régimen de personal y a las condiciones de vida» «sin perjuicio del mantenimiento del conducto regular»
    [RD:2014:176 art. 3] «no podrán referirse a materias relacionadas con las decisiones de política de seguridad y defensa, con el planeamiento y conducción de las operaciones militares y con el empleo de la fuerza, así como con la tramitación y resolución de los procedimientos administrativos o jurisdiccionales» «que serán consideradas como iniciativas»
    [RD:2014:176 art. 7] «Que haya sido tramitada y estudiada con anterioridad otra sustancialmente igual.» «Que venga suscrita por más de una persona o que pretenda presentarse en representación de personas distintas del proponente.»
    [RD:2014:176 art. 10] «particularmente, en lo que se refiere a las causas de inadmisión y subsanación»
    [RD:2014:176 art. 2] «Es el derecho que tiene el militar de plantear a título individual cualquier tipo de actuación, incluida la modificación de normativa» «La reclamación que el militar hace a título individual ante el mando u órgano directivo competente para manifestar su disconformidad» -/
def Request.class (r : Request) : Class :=
  if !r.onPersonnelOrLivingConditions || r.onOperationsOrProceedings || r.signatories != 1 || r.sameAlreadyStudied then .inadmissible
  else if r.asksToChangeRules || !r.objects then .initiative else .complaint

/-- A change of the rules is never obtained by complaint: it is treated as an initiative, however strongly he objects. -/
theorem rule_change_is_initiative (s : Bool) : (Request.mk true false true s 1 false).class = .initiative := by cases s <;> rfl

/-- Two comrades cannot complain together; each must do it for himself. To do it as a group is even a serious fault: [LO:2014:8 art. 7] «Hacer peticiones, reclamaciones, quejas o manifestaciones contrarias a la disciplina o basadas en aseveraciones falsas, así como formularlas con carácter colectivo o a través de los medios de comunicación social.» -/
theorem no_joint_complaint (a b c d e : Bool) : (Request.mk a b c e 2 d).class = .inadmissible := by simp [Request.class]

/-- The first complaint goes up the chain of command, by word or in writing. When it may go directly and in writing to the personnel command: after an answer that does not satisfy, or after a month of silence from the receipt.
    [LO:2011:9 art. 28] «Si no se considerasen suficientemente atendidas podrán presentarse directamente y por escrito, remitiendo copia al jefe de su unidad»
    [RD:2014:176 art. 11] «siguiendo el conducto regular en la estructura jerárquica de las Fuerzas Armadas y haciéndolo de buen modo, verbalmente o por escrito» «salvo que la autoridad competente la atendiera en el momento»
    [RD:2014:176 art. 12] «considerase que no ha sido suficientemente atendida o, transcurrido un mes, no hubiese sido contestada» «desde la fecha del acuse de recibo» -/
def secondComplaintAllowed (receipt today : Date) (answeredUnsatisfactorily : Bool) : Bool := answeredUnsatisfactorily || decide (receipt.addMonths 1 < today)

/-- Last day for the decision on an initiative or a second complaint.
    [RD:2014:176 art. 8] «El plazo en el que deberá adoptarse el acuerdo será de seis meses.»
    [RD:2014:176 art. 12] «El plazo en el que deberá adoptarse el acuerdo será de seis meses.» -/
def decideBy (p : Place) (received : Date) : Date := adminExpiry p received (.months 6)

/-- A complaint does not move the deadline of any true remedy.
    [RD:2014:176 art. 5] «Lo previsto en este real decreto será sin perjuicio del ejercicio de los derechos y acciones que legalmente correspondan» «no tendrán el carácter de reclamación en vía administrativa, su presentación no interrumpirá los plazos de prescripción o caducidad de los procedimientos administrativos o jurisdiccionales, y los acuerdos que resuelvan dichas iniciativas o quejas tampoco serán
    susceptibles de recurso alguno» -/
def remedyDeadlineAfterComplaint (deadline _complaint : Date) : Date := deadline

/-- FINDING: the complaint is no legal remedy: no one can appeal against the answer, silence has no stated effect, and the terms of the true remedies run on. Who complains on the second day and waits for the month of silence has lost an administrative appeal that closes in one month. -/
theorem waiting_loses_the_appeal :
    remedyDeadlineAfterComplaint (adminExpiry .plain ⟨2026, 3, 2⟩ (.months 1)) ⟨2026, 3, 4⟩ < ⟨2026, 4, 5⟩ ∧ secondComplaintAllowed ⟨2026, 3, 4⟩ ⟨2026, 4, 4⟩ false = false ∧ secondComplaintAllowed ⟨2026, 3, 4⟩ ⟨2026, 4, 5⟩ false = true := by decide

end SpanishLaw.Public.PublicStaff
