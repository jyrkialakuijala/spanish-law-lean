import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Conflicts of interest of high officials of the State and incompatibilities of all public staff

Decree-law 21/2026 had changed articles 15, 25 and 26 of Act 3/2015; Congress did not validate it and the earlier text is in force again since 18 September 2026. The ban of article 15.3 bis on work for listed interest groups thus stood only from 26 August to 17 September 2026 and is not modelled.
Articles 4, 16 and 19 of Act 53/1984 have the wording of Decree-law 40/2026 (in force 21 November 2026).
COVERS L:2015:3 1-2, 6-7, 11-18, 25-26
COVERS L:1984:53 1-20, da-9
COVERS LO:2007:4 da-24
COVERS RDLEG:2015:5 df-4
LEFT OUT L:2015:3 3-5, 8-10, 19-24, 27-28: training, pay, means and expenses of the office, registers, Office of Conflicts of Interest and its proceedings
LEFT OUT L:2015:3 1, 2: list of offices; appointment of career officials to certain posts, appointment statement
LEFT OUT L:2015:3 6: former Presidents of the Government
LEFT OUT L:2015:3 13: chair of certain State companies, travel expenses, members of Parliament
LEFT OUT L:2015:3 18: penalties of the investment firm
LEFT OUT L:2015:3 26: other liabilities, report to the prosecutor
LEFT OUT RDLEG:2015:5 df-4: when the chapters on career, pay and provision of posts take effect
LEFT OUT L:1984:53 2, 9, 15, 17-18: list of employers bound, competent organs, use of the public condition, registers
LEFT OUT L:1984:53 4, 6, 16: details for university, health, research, music and vocational teaching staff
LEFT OUT L:1984:53 20: inspection, faults of attendance
-/

namespace SpanishLaw.Public.ConflictsOfInterest

open SpanishLaw.Core

/-! ## High officials: honour and personal interests -/

/-- Facts that take away *honorabilidad*, a condition for appointment and for staying in office.
    [L:2015:3 art. 2] «Condenados por sentencia firme a pena privativa de libertad, hasta que se haya cumplido la condena.» «hasta que los antecedentes penales hayan sido cancelados» «mientras no haya concluido el período de inhabilitación fijado en la sentencia de calificación del concurso»
    «Los inhabilitados o suspendidos para empleo o cargo público, durante el tiempo que dure la sanción» «Los sancionados por la comisión de una infracción muy grave de acuerdo con lo previsto en la Ley 19/2013»
    [L:2015:3 art. 1] «La presente ley tiene por objeto establecer el régimen jurídico aplicable a quienes ejercen un alto cargo en la Administración General del Estado y en las entidades del sector público estatal.»
    `listedCrime`: forgery, crimes against freedom, property, the Constitution, the administration, public order and the others of letter b. -/
structure Record where
  prisonSentenceFinal : Bool
  sentenceServed : Bool
  listedCrimeFinal : Bool
  recordCancelled : Bool
  bankruptcyBarRunning : Bool
  publicOfficeBarRunning : Bool
  goodGovernmentBarRunning : Bool
  deriving DecidableEq, Repr

def Record.honourable (r : Record) : Bool :=
  !(r.prisonSentenceFinal && !r.sentenceServed) && !(r.listedCrimeFinal && !r.recordCancelled)
    && !r.bankruptcyBarRunning && !r.publicOfficeBarRunning && !r.goodGovernmentBarRunning

/-- Serving the sentence is enough after most crimes, not after a listed one: there the criminal record must be cancelled too. -/
theorem listed_crime_outlasts_sentence (r : Record) (h : r.listedCrimeFinal = true) (k : r.recordCancelled = false) : r.honourable = false := by
  simp [Record.honourable, h, k]

/-- Who, besides the official, has the interest that the decision may touch.
    [L:2015:3 art. 11] «Los intereses familiares, incluyendo los de su cónyuge o persona con quien conviva en análoga relación de afectividad y parientes dentro del cuarto grado de consanguinidad o segundo grado de afinidad.» «Los de las personas con quien tenga una cuestión litigiosa pendiente.» «Los de las personas con quien tengan amistad íntima o enemistad manifiesta.» -/
inductive Interested where
  | self | spouseOrPartner
  | bloodRelative (degree : Nat)
  | inLaw (degree : Nat)
  | opponentInPendingSuit
  | closeFriendOrEnemy
  | formerEmployer (longAgo : Bool)                                          -- `true`: the tie ended more than two years before appointment
  | relativesEntity (relative : Bool) (directsAdvisesOrManages : Bool)     -- `relative`: of letter b
  deriving DecidableEq, Repr

/-- [L:2015:3 art. 11] «Los de personas jurídicas o entidades privadas a las que el alto cargo haya estado vinculado por una relación laboral o profesional de cualquier tipo en los dos años anteriores al nombramiento.» «siempre que la misma implique el ejercicio de funciones de dirección, asesoramiento o administración» -/
def Interested.personal : Interested → Bool
  | .self | .spouseOrPartner | .opponentInPendingSuit | .closeFriendOrEnemy => true
  | .bloodRelative d => decide (d ≤ 4)
  | .inLaw d => decide (d ≤ 2)
  | .formerEmployer old => !old
  | .relativesEntity r f => r && f

/-- The official must stand aside. `affects`: the decision may benefit or harm the interest, economic or professional.
    [L:2015:3 art. 12] «si considera que lo está, debe abstenerse de tomar la decisión afectada por ellos» [L:2015:3 art. 11] «de naturaleza económica o profesional, por suponer un beneficio o un perjuicio a los mismos» -/
def mustAbstain (i : Interested) (affects : Finding) : Option Bool := if i.personal then affects.decide true false else some false

/-- [L:2015:3 art. 12] «La abstención del alto cargo se producirá por escrito y se notificará a su superior inmediato o al órgano que lo designó. En todo caso, esta abstención será comunicada por el alto cargo en el plazo de un mes al Registro de Actividades de altos cargos para su constancia.» In a collegiate body the minutes stand for the first notice and the secretary makes the second. -/
def abstentionReportDue (p : Place) (abstained : Date) : Date := adminExpiry p abstained (.months 1)

/-- A cousin (fourth degree by blood) counts, the cousin of the spouse (fourth by affinity) does not. -/
example : (Interested.bloodRelative 4).personal = true ∧ (Interested.inLaw 4).personal = false := by decide

/-! ## High officials: exclusive dedication and shares -/

inductive OtherActivity where
  | institutionalPost            -- held by virtue of the office or on commission of the Government
  | temporaryMissionAbroad
  | boardOfPublicEntity (boardsInAll : Nat) (councilOfMinistersAllows : Bool)
  | ordinaryResearch (paid : Bool)
  | ownPatrimony
  | creationOrOccasionalTalk (outOfEmploymentOrServices : Bool)
  | nonProfit (paid : Bool)
  | other
  deriving DecidableEq, Repr

/-- `impartialitySafe`: needed for the private activities only.
    [L:2015:3 art. 13] «Los altos cargos ejercerán sus funciones con dedicación exclusiva» «El desempeño de los cargos que les correspondan con carácter institucional» «El desarrollo de misiones temporales de representación ante otros Estados» «No se podrá pertenecer a más de dos consejos de administración de dichos organismos, empresas, sociedades o entidades, salvo que lo autorice el Consejo de Ministros.» «sin percibir en tales casos remuneración por ello»
    For creation and talks `impartialitySafe` also covers the last words of the rule: «o supongan un menoscabo del estricto cumplimiento de sus deberes». Seats on public boards bring no pay: «los altos cargos no podrán percibir remuneración, con excepción de las indemnizaciones por gastos de viaje, estancias y traslados».
    «siempre que con su ejercicio no se comprometa la imparcialidad o independencia del alto cargo en el ejercicio de su función» «Las de mera administración del patrimonio personal o familiar» «siempre que no sean consecuencia de una relación de empleo o de prestación de servicios» «siempre que no perciban ningún tipo de retribución» -/
def compatible (a : OtherActivity) (impartialitySafe : Finding) : Option Bool :=
  match a with
  | .institutionalPost | .temporaryMissionAbroad => some true
  | .boardOfPublicEntity n ok => some (decide (n ≤ 2) || ok)
  | .ordinaryResearch paid => some (!paid)
  | .ownPatrimony => impartialitySafe.decide true false
  | .creationOrOccasionalTalk job => if job then some false else impartialitySafe.decide true false
  | .nonProfit paid => if paid then some false else impartialitySafe.decide true false
  | .other => some false

/-- A holding of a high official, in person or through somebody else. `share`: direct and indirect.
    `publicMoney`: the firm has contracts with any public sector or receives public subsidies; `subcontractsWithOwnAdministration`: it is subcontractor, for the object of the contract, of a contractor of the administration in which the official serves. -/
structure Holding where
  share : BasisPoints
  publicMoney : Bool
  subcontractsWithOwnAdministration : Bool
  stockCorporation : Bool          -- *sociedad anónima*
  subscribedCapital : NatCents
  decisiveInfluence : Finding
  deriving DecidableEq, Repr

/-- [L:2015:3 art. 14] «participaciones directas o indirectas superiores a un diez por ciento en empresas en tanto tengan conciertos o contratos de cualquier naturaleza con el sector público estatal, autonómico o local, o que reciban subvenciones provenientes de cualquier Administración Pública»
    «siempre que la subcontratación se haya producido con el adjudicatario del contrato con la Administración en la que el alto cargo preste servicios y en relación con el objeto de ese contrato»
    «En el supuesto de las sociedades anónimas cuyo capital social suscrito supere los 600.000 euros, dicha prohibición afectará a las participaciones patrimoniales que, sin llegar al diez por ciento, supongan una posición en el capital social de la empresa que pueda condicionar de forma relevante su actuación.»
    Just ten per cent is neither *superior a* nor *sin llegar a* ten: with decisive influence the answer is `none`. If a subcontract comes up later the official must tell the Office, which says what to do: «deberá notificarlo a la Oficina de Conflictos de Intereses». -/
def Holding.forbidden (h : Holding) : Option Bool :=
  if !(h.publicMoney || h.subcontractsWithOwnAdministration) then some false
  else if 1000 < h.share then some true
  else if h.stockCorporation && decide (euros 600000 < h.subscribedCapital) then
    (if h.share = 1000 then (if h.decisiveInfluence = .denied then some false else none) else h.decisiveInfluence.decide true false)
  else some false

/-- FINDING: exactly ten per cent of a large stock corporation falls between the two rules: 9.99 % with decisive influence is forbidden, 10.01 % is forbidden in any case, and for 10 % both texts are silent. -/
theorem exact_tenth_falls_between : (Holding.mk 999 true false true (euros 600001) .established).forbidden = some true
    ∧ (Holding.mk 1000 true false true (euros 600001) .established).forbidden = none ∧ (Holding.mk 1001 true false true (euros 600001) .denied).forbidden = some true := by decide

/-- FINDING: the rule on smaller but decisive holdings looks only at the *sociedad anónima*. In a *sociedad limitada* that lives on public contracts an official may keep 10 % whatever influence the articles give to it and however large the capital is. -/
theorem limited_company_escapes (c : NatCents) (f : Finding) : (Holding.mk 1000 true true false c f).forbidden = some false := by
  simp [Holding.forbidden]

/-- Last day to sell or make over. A civil term, since no act before an administration is at stake. `start`: the day of appointment, or of an inheritance or gift during the office.
    [L:2015:3 art. 14] «en el plazo de tres meses, contados desde el día siguiente a su nombramiento» «en el plazo de tres meses desde su adquisición» Before that the Office must have given «el informe favorable previo de la Oficina de Conflictos de Intereses». -/
def saleDue (start : Date) : Date := civilExpiry start (.months 3)

/-- Whether listed shares and the like must be run by an authorised investment firm without instructions.
    [L:2015:3 art. 18] «Lo dispuesto en el apartado anterior no será de aplicación cuando los valores o activos financieros de que sea titular el alto cargo sean» «Esta obligación no será exigible cuando la cuantía de dichos valores e instrumentos financieros no supere la cantidad de 100.000 euros» «participaciones en instituciones de inversión colectiva en los que no se tenga una posición mayoritaria» «el alto cargo no realice ningún acto de disposición por iniciativa propia y tan sólo se limite a percibir los dividendos» -/
def blindManagementOwed (value : NatCents) (onlyFundsWithoutMajority noDisposalOnOwnInitiative : Bool) : Bool :=
  decide (euros 100000 < value) && !onlyFundsWithoutMajority && !noDisposalOnOwnInitiative

/-- Declarations of activities and of assets, on taking office and on leaving it.
    [L:2015:3 art. 16] «en el plazo improrrogable de tres meses desde su toma de posesión o cese, según corresponda» [L:2015:3 art. 17] «en el plazo improrrogable de tres meses desde su toma de posesión y cese, respectivamente» -/
def declarationDue (p : Place) (tookOrLeftOffice : Date) : Date := adminExpiry p tookOrLeftOffice (.months 3)

/-! ## High officials: the two years after leaving -/

/-- A post in a private entity after leaving. `tookPart`: the official signed a mandatory report, a decision or an equivalent act under private law on the entity, or voted or proposed in a collegiate body that decided on it; `sameGroup`: the entity belongs to the group of one so affected.
    [L:2015:3 art. 15] «suscriba un informe preceptivo, una resolución administrativa o un acto equivalente sometido al Derecho Privado» «mediante su voto o la presentación de la propuesta correspondiente, en sesiones de órganos colegiados» -/
structure NewPost where
  tookPart : Bool
  sameGroup : Bool
  regulatorOfEntity : Bool          -- the official belonged to a regulator or supervisor of the entity
  workedThereBefore : Bool          -- before the office, and goes back
  unrelatedToFormerOffice : Bool    -- the post has no direct relation to the office and takes no decision that affects it
  deriving DecidableEq, Repr

/-- [L:2015:3 art. 15] «durante los dos años siguientes a la fecha de su cese, no podrán prestar servicios en entidades privadas que hayan resultado afectadas por decisiones en las que hayan participado» «tanto a las entidades privadas afectadas como a las que pertenezcan al mismo grupo societario» «no podrán prestar servicios en entidades privadas que hayan estado sujetas a su supervisión o regulación»
    Reading adopted: the way back to a former firm lifts the bars of paragraphs 1 and 2, although the text points at the paragraph before it, which only defines taking part. -/
def mayServe (leftOffice start : Date) (n : NewPost) : Bool :=
  !decide (start ≤ civilExpiry leftOffice (.years 2)) || !(n.tookPart || n.sameGroup || n.regulatorOfEntity) || (n.workedThereBefore && n.unrelatedToFormerOffice)

/-- The way back to the former firm is open only for a post without relation to the office. -/
theorem return_to_related_post_barred (l s : Date) (n : NewPost) (h : s ≤ civilExpiry l (.years 2)) (t : n.tookPart = true) (u : n.unrelatedToFormerOffice = false) :
    mayServe l s n = false := by simp [mayServe, h, t, u]

/-- Contracts of assistance or services with the administration in which the official served. `ownShare`: the share in the contracting entity, or `none` when the official contracts in person.
    [L:2015:3 art. 15] «los altos cargos no podrán celebrar por sí mismos o a través de entidades participadas por ellos directa o indirectamente en más del diez por ciento, contratos de asistencia técnica, de servicios o similares con la Administración Pública en la que hubieran prestado servicios» «siempre que guarden relación directa con las funciones que el alto cargo ejercía» -/
def mayContractWithFormerAdministration (leftOffice day : Date) (ownShare : Option BasisPoints) (relatedToFunctions : Bool) : Bool :=
  !decide (day ≤ civilExpiry leftOffice (.years 2)) || !relatedToFunctions || (match ownShare with | none => false | some s => decide (s ≤ 1000))

/-- Every private activity within the two years is declared before it begins and the Office answers within a month; the act does not say what its silence means.
    [L:2015:3 art. 15] «declaración sobre las actividades que vayan a realizar, con carácter previo a su inicio» «En el plazo de un mes desde la presentación a la que se refiere el apartado 6, la Oficina de Conflictos de Intereses se pronunciará sobre la compatibilidad de la actividad a realizar» -/
def officeAnswerDue (p : Place) (declared : Date) : Date := adminExpiry p declared (.months 1)

/-- A minister leaves on 10 May 2026: on 10 May 2028 the firm on whose licence he had decided is still closed to him, the day after no more. -/
example : mayServe ⟨2026, 5, 10⟩ ⟨2028, 5, 10⟩ ⟨true, false, false, false, true⟩ = false ∧ mayServe ⟨2026, 5, 10⟩ ⟨2028, 5, 11⟩ ⟨true, false, false, false, true⟩ = true := by decide

/-- Compensation after leaving: at most two years, for those whose rules grant it, and never together with other public pay, private pay (save the exempt activities of article 13.2.c) or a retirement pension. Whoever chose the compensation may not take up a paid activity either, `privatePay` or `publicPay` then being true: [L:2015:3 art. 7] «no se podrá ejercer una actividad económico pública o privada retribuida aunque se renuncie a su retribución».
    [L:2015:3 art. 6] «percibirán una compensación económica mensual, durante un período máximo de dos años» [L:2015:3 art. 7] «así como con cualquier retribución que provenga de una actividad privada, con excepción de las previstas en el artículo 13.2.c)» «incompatibles con la percepción de la pensión de jubilación o retiro» -/
def compensationPayable (granted : Bool) (leftOffice day : Date) (publicPay privatePay exemptPrivateActivity pension : Bool) : Bool :=
  granted && decide (day ≤ civilExpiry leftOffice (.years 2)) && !publicPay && !(privatePay && !exemptPrivateActivity) && !pension

/-- [L:2015:3 art. 7] «tendrán un plazo de quince días hábiles, a contar desde que concurra la incompatibilidad» -/
def optionDue (p : Place) (incompatibleSince : Date) : Date := adminDaysExpiry p incompatibleSince 15

/-! ## High officials: infringements -/

inductive Infringement where
  | incompatibilityRules | falseDeclaration | sharesNotManaged | suitabilityFalsified
  | noDeclarationAfterWarning | deliberateOmission | repeatedFailureToAbstain
  | lateDeclaration (samePenaltyInThreeYears : Bool)
  deriving DecidableEq, Repr

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- [L:2015:3 art. 25] «El incumplimiento de las normas de incompatibilidades a que se refiere la presente ley.» «El incumplimiento reiterado del deber de abstención de acuerdo con lo previsto en esta ley.» «cuando el autor ya hubiera sido sancionado por idéntica infracción en los tres años anteriores» «Se considera infracción leve la declaración extemporánea de actividades o de bienes y derechos patrimoniales en los correspondientes Registros, tras el requerimiento que se formule al efecto.»
    «sin perjuicio del régimen sancionador previsto en la Ley 19/2013, de 9 de diciembre» (see `Transparency`). -/
def Infringement.gravity : Infringement → Gravity
  | .incompatibilityRules | .falseDeclaration | .sharesNotManaged | .suitabilityFalsified => .verySerious
  | .noDeclarationAfterWarning | .deliberateOmission | .repeatedFailureToAbstain => .serious
  | .lateDeclaration again => if again then .serious else .minor

/-- Effects: publication, dismissal (unless already out of office), loss of the compensation (and return of what was unduly received), years without a new high office.
    [L:2015:3 art. 26] «Las infracciones muy graves y graves serán sancionadas con la declaración del incumplimiento de la ley y su publicación» «La destitución en los cargos públicos que ocupen, salvo que ya hubieran cesado en los mismos.» «La pérdida del derecho a percibir la compensación tras el cese» «no podrán ser nombradas para ocupar un alto cargo durante un periodo de entre 5 y 10 años» «se sancionará con amonestación» -/
structure Effects where
  published : Bool
  dismissed : Bool
  compensationLost : Bool
  barYears : Option (Nat × Nat)
  deriving DecidableEq, Repr

def Gravity.effects (g : Gravity) (stillInOffice : Bool) : Effects :=
  match g with
  | .minor => ⟨false, false, false, none⟩
  | .serious => ⟨true, false, false, some (5, 10)⟩
  | .verySerious => ⟨true, stillInOffice, true, some (5, 10)⟩

/-- FINDING: a serious infringement leaves the official in office but bars a new appointment for at least five years. The person who hid assets may finish the term and only then cannot come back. -/
theorem serious_keeps_the_post_but_bars_the_next :
    (Gravity.serious.effects true).dismissed = false ∧ (Gravity.serious.effects true).barYears = some (5, 10) := by decide

/-- One single failure to abstain is not an infringement under this act: only the repeated one is listed. Act 19/2013 punishes the single one as serious. [L:2013:19 art. 29] «La intervención en un procedimiento administrativo cuando se dé alguna de las causas de abstención legalmente señaladas.» -/
theorem repeated_failure_is_serious : Infringement.repeatedFailureToAbstain.gravity = .serious := rfl

/-! ## All public staff: a second public post -/

/-- [L:1984:53 art. 7] «Un 30 por 100, para los funcionarios del grupo A o personal de nivel equivalente.» «Un 50 por 100, para los funcionarios del grupo E o personal equivalente.» -/
inductive Group where
  | a | b | c | d | e
  deriving DecidableEq, Repr

def Group.increase : Group → BasisPoints
  | .a => 3000 | .b => 3500 | .c => 4000 | .d => 4500 | .e => 5000

/-- [L:1984:53 art. 7] «no supere la remuneración prevista en los Presupuestos Generales del Estado para el cargo de Director General, ni supere la correspondiente al principal, estimada en régimen de dedicación ordinaria, incrementada en:» «La superación de estos límites, en cómputo anual, requiere en cada caso acuerdo expreso» All amounts per year. -/
def payWithinLimits (g : Group) (principal second directorGeneral : NatCents) (expressAgreement : Bool) : Bool :=
  expressAgreement || (decide (principal + second ≤ directorGeneral) && decide (10000 * (principal + second) ≤ (10000 + g.increase) * principal))

/-- Which second public post it is. `electedLocal fullTime`: paid as full-time member of a town council; `electedRegional periodicPay`: periodic pay, or an incompatibility in the region's own rules.
    [L:1984:53 art. 3] «en los supuestos previstos en la misma para las funciones docente y sanitaria, en los casos a que se refieren los artículo 5.º y 6.º y en los que, por razón de interés público, se determine por el Consejo de Ministros, mediante Real decreto, u órgano de gobierno de la Comunidad Autónoma»
    [L:1984:53 art. 4] «Profesor universitario asociado o profesor universitario sustituto en régimen de dedicación no superior a la de tiempo parcial» [L:1984:53 art. 6] «actividades de investigación de carácter no permanente, o de asesoramiento científico o técnico en supuestos concretos»
    `declaredOfPublicInterest`: by decree, and only [L:1984:53 art. 3] «en régimen laboral, a tiempo parcial y con duración determinada». -/
inductive SecondPost where
  | partTimeUniversityTeacher
  | otherTeachingOrHealthCase        -- the further cases of article 4, all their conditions met
  | exceptionalResearch
  | declaredOfPublicInterest
  | electedRegional (periodicPayOrIncompatible : Bool)
  | electedLocal (fullTime : Bool)
  | other
  deriving DecidableEq, Repr

inductive SecondPostAnswer where
  | allowedByStatute      -- no authorisation needed
  | needsAuthorisation
  | forbidden
  deriving DecidableEq, Repr

/-- The general rule is the ban. [L:1984:53 art. 1] «no podrá compatibilizar sus actividades con el desempeño, por sí o mediante sustitución, de un segundo puesto de trabajo, cargo o actividad en el sector público, salvo en los supuestos previstos en la misma»
    «no se podrá percibir, salvo en los supuestos previstos en esta Ley, más de una remuneración con cargo a los presupuestos de las Administraciones Públicas» [L:1984:53 art. 3] «será indispensable la previa y expresa autorización de compatibilidad»
    [L:1984:53 art. 5] «Por excepción, el personal incluido en el ámbito de aplicación de esta Ley podrá compatibilizar sus actividades con el desempeño de los cargos electivos siguientes: a) Miembros de las Asambleas Legislativas de las Comunidades Autónomas, salvo que perciban retribuciones periódicas por el desempeño de la función o que por las mismas se establezca la incompatibilidad. b) Miembros de las Corporaciones locales, salvo que desempeñen en las mismas cargos retribuidos en régimen de dedicación exclusiva.»
    `barredPost`: the main post falls under article 16.1; its paragraph 3 and article 4 spare the teaching, health and research cases, but not for the full-time teacher of a university (`fullTimeUniversityTeacher`): [L:1984:53 art. 16] «salvo para el personal docente universitario a tiempo completo».
    Reading adopted: these last words limit the whole exception of paragraph 3, not research and advice alone.
    Reading adopted: elected office needs no authorisation, since article 5 itself permits it. -/
def SecondPost.answer (barredPost fullTimeUniversityTeacher : Bool) : SecondPost → SecondPostAnswer
  | .partTimeUniversityTeacher | .otherTeachingOrHealthCase | .exceptionalResearch => if barredPost && fullTimeUniversityTeacher then .forbidden else .needsAuthorisation
  | .declaredOfPublicInterest => if barredPost then .forbidden else .needsAuthorisation
  | .electedRegional paid => if paid then .forbidden else .allowedByStatute
  | .electedLocal full => if full then .forbidden else .allowedByStatute
  | .other => .forbidden

/-- Two salaries for one who sits in a town council: only for part-time dedication, outside the working hours and within the limits; otherwise one of the two.
    [L:1984:53 art. 5] «sólo podrá percibirse la retribución correspondiente a una de las dos actividades, sin perjuicio de las dietas, indemnizaciones o asistencias que correspondan por la otra» «No obstante, en los supuestos de miembros de las Corporaciones locales en la situación de dedicación parcial» «siempre que la desempeñen fuera de su jornada de trabajo en la Administración» -/
def bothSalaries (localPartTime outsideWorkingHours withinLimits : Bool) : Bool := localPartTime && outsideWorkingHours && withinLimits

/-- A public post suspends the public retirement pension; the one exception is partial retirement with part-time work under labour law.
    Emeritus professors are outside the rule: [L:1984:53 art. da-9] «no será de aplicación a los Profesores universitarios eméritos».
    [L:1984:53 art. 3] «La percepción de las pensiones indicadas quedará en suspenso por el tiempo que dure el desempeño de dicho puesto» «Por excepción, en el ámbito laboral, será compatible la pensión de jubilación parcial con un puesto de trabajo a tiempo parcial.» -/
def pensionPaid (publicPost emeritusProfessor labourLaw partialRetirement partTimePost : Bool) : Bool := !publicPost || emeritusProfessor || (labourLaw && partialRetirement && partTimePost)

inductive NewPostEffect where
  | keepsOld | newPostAndVoluntaryLeave
  deriving DecidableEq, Repr

/-- Taking a new, incompatible public post. `none` means no choice was made in the term for taking office.
    [L:1984:53 art. 10] «habrán de optar por uno de ellos dentro del plazo de toma de posesión» «A falta de opción en el plazo señalado se entenderá que optan por el nuevo puesto, pasando a la situación de excedencia voluntaria en los que vinieran desempeñando.» «deberán instarla en los diez primeros días del aludido plazo de toma de posesión, entendiéndose éste prorrogado en tanto recae resolución» -/
def afterNewPost (choosesOld : Option Bool) : NewPostEffect := if choosesOld = some true then .keepsOld else .newPostAndVoluntaryLeave

/-- Silence is a choice for the new post. -/
theorem silence_takes_the_new_post : afterNewPost none = .newPostAndVoluntaryLeave := by decide

/-- Boards joined for the public sector: attendance fees only, and at most two boards.
    [L:1984:53 art. 8] «No se podrá pertenecer a más de dos Consejos de Administración u órganos de gobierno a que se refiere el apartado anterior, salvo que excepcionalmente se autorice para supuestos concretos» -/
def boardsAllowed (n : Nat) (exceptionallyAuthorised : Bool) : Bool := decide (n ≤ 2) || exceptionallyAuthorised

/-- Group A, 40,000 euros: a second post may bring 12,000 euros and not a cent more. -/
example : payWithinLimits .a (euros 40000) (euros 12000) (euros 70000) false = true ∧ payWithinLimits .a (euros 40000) (euros 12000 + 1) (euros 70000) false = false := by decide

/-- The lower the group, the larger the share of the main pay that the second post may add. -/
theorem lower_group_higher_share : Group.a.increase < Group.b.increase ∧ Group.b.increase < Group.c.increase ∧ Group.c.increase < Group.d.increase ∧ Group.d.increase < Group.e.increase := by decide

/-! ## All public staff: private activities -/

/-- Activities outside the whole regime: no recognition is needed. `hours`: in a year.
    [L:1984:53 art. 19] «Quedan exceptuadas del régimen de incompatibilidades de la presente Ley las actividades siguientes: a) Las derivadas de la Administración del patrimonio personal o familiar, sin perjuicio de lo dispuesto en el artículo 12 de la presente Ley.» «cuando no tenga carácter permanente o habitual ni supongan más de setenta y cinco horas al año» «con el límite de 150 horas y sin necesidad de que se dedique a formación del personal funcionario o profesorado»
    «siempre que no se originen como consecuencia de una relación de empleo o de prestación de servicios» «La participación ocasional en coloquios y programas en cualquier medio de comunicación social» «La colaboración y la asistencia ocasional a Congresos, seminarios, conferencias o cursos de carácter profesional.»
    `asRegulated`: preparing candidates for the public service, or teaching staff in examinations that are not their usual ones, as far as the regulations allow: «en los casos y forma que reglamentariamente se determine» «en la forma reglamentariamente establecida» -/
inductive ExemptCandidate where
  | ownPatrimony
  | officialTrainingCourses (habitual : Bool) (hours : Nat)
  | coursesOfResearchBodyStaff (hours : Nat)
  | creation (outOfEmploymentOrServices : Bool)
  | selectionBoard
  | preparationOrExaminations (asRegulated : Bool)
  | staffMutualBoard (paid : Bool)
  | occasionalMediaOrCongress
  deriving DecidableEq, Repr

def ExemptCandidate.exempt : ExemptCandidate → Bool
  | .ownPatrimony | .selectionBoard | .occasionalMediaOrCongress => true
  | .officialTrainingCourses habitual h => !habitual && decide (h ≤ 75)
  | .coursesOfResearchBodyStaff h => decide (h ≤ 150)
  | .creation job => !job
  | .preparationOrExaminations ok => ok
  | .staffMutualBoard paid => !paid

/-- A private activity for which recognition is asked. `specificSupplement`, `basicPay`: yearly, basic pay without seniority. -/
structure PrivateActivity where
  relatedToDepartment : Bool               -- directly related to what the department does
  ownRights : Bool                         -- exercise of a right for oneself
  matterHandledInTwoYears : Bool           -- handles it, did so in the last two years or will
  clientsServedInOffice : Bool
  boardOfRelatedFirm : Bool
  postInPublicContractor : Bool
  shareInPublicContractor : BasisPoints
  universitySpinOff : Bool                 -- university teacher with official status in a technology firm of the university, by express decision of its council
  impairsDutiesOrImpartiality : Finding
  halfWeekOrMore : Bool                    -- presence for half of the public working week or more
  publicPostPartTime : Bool
  twoPublicPostsFullHours : Bool
  paidByTariff : Bool
  managerial : Bool
  incompatibilityFactor : Bool             -- among the pay supplements of the post
  specificSupplement : NatCents
  basicPay : NatCents
  deriving DecidableEq, Repr

/-- The bars that no pay supplement and no authorisation lifts. Two of them, on boards and on shares, do not reach the technology firms promoted by a university: [LO:2007:4 art. da-24] «no serán de aplicación a los profesores y profesoras funcionarios de los cuerpos docentes universitarios cuando participen en empresas de base tecnológica, promovidas por su universidad» «siempre que exista un acuerdo explícito del Consejo de Gobierno de la Universidad»
    [L:1984:53 art. 11] «que se relacionen directamente con las que desarrolle el Departamento, Organismo o Entidad donde estuviera destinado» «Se exceptúan de dicha prohibición las actividades particulares que, en ejercicio de un derecho legalmente reconocido, realicen para sí los directamente interesados.»
    [L:1984:53 art. 12] «en los asuntos en que esté interviniendo, haya intervenido en los dos últimos años o tenga que intervenir por razón del puesto público» «a personas a quienes se esté obligado a atender en el desempeño del puesto público» «La pertenencia a Consejos de Administración u órganos rectores de Empresas o Entidades privadas, siempre que la actividad de las mismas esté directamente relacionada»
    «concesionarias, contratistas de obras, servicios o suministros, arrendatarias o administradoras de monopolios, o con participación o aval del sector público» «La participación superior al 10 por 100 en el capital de las Empresas o Sociedades a que se refiere el párrafo anterior.»
    «sólo podrán autorizarse cuando la actividad pública sea una de las enunciadas en esta Ley como de prestación a tiempo parcial» [L:1984:53 art. 13] «siempre que la suma de jornadas de ambos sea igual o superior a la máxima en las Administraciones Públicas» -/
def PrivateActivity.absoluteBar (a : PrivateActivity) : Bool :=
  (a.relatedToDepartment && !a.ownRights) || a.matterHandledInTwoYears || a.clientsServedInOffice || (a.boardOfRelatedFirm && !a.universitySpinOff) || a.postInPublicContractor
    || (decide (1000 < a.shareInPublicContractor) && !a.universitySpinOff) || (a.halfWeekOrMore && !a.publicPostPartTime) || a.twoPublicPostsFullHours

/-- Whether compatibility is to be recognised.
    [L:1984:53 art. 16] «No podrá autorizarse o reconocerse compatibilidad al personal funcionario, al personal eventual y al personal laboral cuando las retribuciones complementarias que tengan derecho a percibir del apartado b) del artículo 24 del presente Estatuto incluyan el factor de incompatibilidad»
    «Se exceptúan de la prohibición enunciada en el apartado 1, las autorizaciones de compatibilidad para ejercer como Profesor universitario asociado» «sin perjuicio de las limitaciones establecidas en los artículos 1º.3, 11, 12 y 13 de la presente Ley, podrá reconocerse compatibilidad para el ejercicio de actividades privadas al personal que desempeñe puestos de trabajo que comporten la percepción de complementos específicos, o concepto equiparable, cuya cuantía no supere el 30 por 100 de su retribución básica, excluidos los conceptos que tengan su origen en la antigüedad»
    [L:1984:53 art. 1] «que pueda impedir o menoscabar el estricto cumplimiento de sus deberes o comprometer su imparcialidad o independencia»
    Paragraph 1 in this wording takes effect only with the civil service statute of each administration: [RDLEG:2015:5 art. df-4] «Hasta que se hagan efectivos esos supuestos la autorización o denegación de compatibilidades continuará rigiéndose por la actual normativa.»
    Before that every post with a specific supplement is barred: [L:1984:53@2007-01-01 art. 16] «No podrá autorizarse o reconocerse compatibilidad alguna al personal que desempeñe puestos que comporten la percepción de complementos específicos o concepto equiparable, y al retribuido por arancel.» Staff paid by tariff have no specific supplement, so the exception of 30 % does not help them. `newWording` says whether that statute is in force. -/
def PrivateActivity.recognised (a : PrivateActivity) (newWording : Bool) : Option Bool :=
  if a.absoluteBar then some false
  else if a.paidByTariff then some false
  else if (if newWording then a.incompatibilityFactor || a.managerial else decide (0 < a.specificSupplement))
      && !(decide (0 < a.specificSupplement) && decide (100 * a.specificSupplement ≤ 30 * a.basicPay)) then some false
  else a.impairsDutiesOrImpartiality.decide false true

/-- [L:1984:53 art. 14] «requerirá el previo reconocimiento de compatibilidad» «que se dictará en el plazo de dos meses» «quedarán automáticamente sin efecto en caso de cambio de puesto en el sector público» -/
def recognitionStands (recognised changedPost : Bool) : Bool := recognised && !changedPost

/-- A small supplement never lifts the absolute bars. -/
theorem small_supplement_no_cure (a : PrivateActivity) (w : Bool) (h : a.absoluteBar = true) : a.recognised w = some false := by
  simp [PrivateActivity.recognised, h]

/-- One who is paid by tariff never gets recognition, under either wording. -/
theorem tariff_never (a : PrivateActivity) (w : Bool) (h : a.paidByTariff = true) : a.recognised w = some false := by
  unfold PrivateActivity.recognised; rw [h]; split <;> rfl

/-- A holder of more than a tenth of a public contractor is barred even if the department has nothing to do with the contract. -/
theorem contractor_share_bars (a : PrivateActivity) (h : 1000 < a.shareInPublicContractor) (u : a.universitySpinOff = false) (w : Bool) : a.recognised w = some false := by
  apply small_supplement_no_cure; simp [PrivateActivity.absoluteBar, h, u]

/-- Exempt activities escape recognition, but the administration of one's own patrimony stays under article 12: more than 10 % of a public contractor is forbidden also as a mere investment. -/
def exemptAndAllowed (c : ExemptCandidate) (shareInPublicContractor : BasisPoints) : Bool :=
  c.exempt && !(c == .ownPatrimony && decide (1000 < shareInPublicContractor))

/-- A breach is a disciplinary fault and the incompatibility takes effect at once. [L:1984:53 art. 20] «será sancionado conforme al régimen disciplinario de aplicación, sin perjuicio de la ejecutividad de la incompatibilidad en que se haya incurrido» «quedando automáticamente revocada la autorización o reconocimiento de compatibilidad si en la resolución correspondiente se califica de falta grave o muy grave» -/
def recognitionRevoked (attendanceFaultSeriousOrWorse : Bool) : Bool := attendanceFaultSeriousOrWorse

private def tutor (supplement basic : NatCents) : PrivateActivity := ⟨false, false, false, false, false, false, 0, false, .denied, false, false, false, false, false, false, supplement, basic⟩

/-- An official with basic pay of 15,000 euros: with a supplement of 4,500 euros a private practice can be recognised, with one cent more it cannot while the old rule stands, and can under the new one if the post does not pay the factor of incompatibility. -/
example : (tutor (euros 4500) (euros 15000)).recognised false = some true ∧ (tutor (euros 4500 + 1) (euros 15000)).recognised false = some false
    ∧ (tutor (euros 4500 + 1) (euros 15000)).recognised true = some true := by decide

end SpanishLaw.Public.ConflictsOfInterest
