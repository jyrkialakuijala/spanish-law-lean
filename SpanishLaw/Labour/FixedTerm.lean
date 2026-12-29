import SpanishLaw.Core.OpenTexture
import SpanishLaw.Labour.Severance
import SpanishLaw.Labour.Trial

/-!
# Fixed-term contracts and seasonal permanent employment

When a contract may have an end, how long it may last, when the employee becomes permanent all the same, what is due at the end, and the permanent
contract with periods without work (*fijo-discontinuo*).

COVERS RDLEG:2015:2 15, 16, da-3, da-15, dt-8
COVERS RDLEG:2015:2 49
LEFT OUT RDLEG:2015:2 15: equal rights of fixed-term employees (art. 15.6), plans and quotas set by collective agreements (art. 15.8)
LEFT OUT RDLEG:2015:2 16: sectoral pools, minimum periods and end payments set by agreements (art. 16.5), priority in training (art. 16.7)
LEFT OUT RDLEG:2015:2 3: sources of the relation, in `Contracts`
LEFT OUT RDLEG:2015:2 49: every way in which a contract ends but the lapse of the agreed time; see `Dismissal`

Training contracts are in `Training`, workers of agencies in `LabourSupply`. The contract for a given work or service exists no longer, except the
one that the agreement of the building industry governs.

By the notes of the consolidated text the change of 19 November 2026 (Real Decreto-ley 39/2026) touched in art. 15 only paragraph 7, news to the
representatives, and in art. 16 only a paragraph struck out: the rules here are the same for contracts concluded before and after that day.
-/

namespace SpanishLaw.Labour.FixedTerm

open SpanishLaw.Core
open SpanishLaw.Labour

/-! ## Causes -/

/-- Reasons for which a contract may have an end. [RDLEG:2015:2 art. 15] «El contrato de trabajo se presume concertado por tiempo indefinido. El
    contrato de trabajo de duración determinada solo podrá celebrarse por circunstancias de la producción o por sustitución de persona
    trabajadora.» -/
inductive Cause where
  /-- [RDLEG:2015:2 art. 15] «el incremento ocasional e imprevisible de la actividad y las oscilaciones, que, aun tratándose de la actividad normal
      de la empresa, generan un desajuste temporal entre el empleo estable disponible y el que se requiere, siempre que no respondan a los
      supuestos incluidos en el artículo 16.1» with the annual holidays of others. -/
  | production
  /-- [RDLEG:2015:2 art. 15] «situaciones ocasionales, previsibles y que tengan una duración reducida y delimitada» -/
  | occasionalForeseeable
  /-- [RDLEG:2015:2 art. 15] «la sustitución de una persona trabajadora con derecho a reserva de puesto de trabajo, siempre que se especifique en
      el contrato el nombre de la persona sustituida y la causa de la sustitución» -/
  | substitution (nameAndCauseWritten : Bool)
  /-- [RDLEG:2015:2 art. 15] «para completar la jornada reducida por otra persona trabajadora, cuando dicha reducción se ampare en causas legalmente
      establecidas o reguladas en el convenio colectivo y se especifique en el contrato el nombre de la persona sustituida y la causa de la
      sustitución» -/
  | reducedHours (nameAndCauseWritten : Bool)
  /-- [RDLEG:2015:2 art. 15] «la cobertura temporal de un puesto de trabajo durante el proceso de selección o promoción para su cobertura definitiva
      mediante contrato fijo» -/
  | selection
  /-- Anything else, a given work or service included. -/
  | other
  deriving DecidableEq, Repr

/-- What the contract says and what is true. -/
structure FixedContract where
  cause : Cause
  /-- The cause, the concrete circumstances and their link with the length are set down precisely. -/
  reasonsWritten : Bool
  /-- The facts are those of the cause. -/
  causeReal : Finding
  /-- The only reason is work under contracts for clients that are the usual activity of the firm. -/
  onlyClientContracts : Bool
  deriving DecidableEq, Repr

/-- Whether the temporary form rests on a cause. [RDLEG:2015:2 art. 15] «Para que se entienda que concurre causa justificada de temporalidad será
    necesario que se especifiquen con precisión en el contrato la causa habilitante de la contratación temporal, las circunstancias concretas que
    la justifican y su conexión con la duración prevista.» «No podrá identificarse como causa de este contrato la realización de los trabajos en
    el marco de contratas, subcontratas o concesiones administrativas que constituyan la actividad habitual u ordinaria de la empresa, sin
    perjuicio de su celebración cuando concurran las circunstancias de la producción en los términos anteriores.» -/
def FixedContract.justified (c : FixedContract) : Option Bool :=
  if !c.reasonsWritten then some false
  else match c.cause with
    | .other => some false
    | .substitution w | .reducedHours w => if w then c.causeReal.decide true false else some false
    | .production | .occasionalForeseeable => if c.onlyClientContracts then some false else c.causeReal.decide true false
    | .selection => c.causeReal.decide true false

/-- A true cause that the contract does not state makes no temporary contract. -/
theorem unwritten_cause (c : FixedContract) (h : c.reasonsWritten = false) : c.justified = some false := by
  simp [FixedContract.justified, h]

/-! ## Longest duration -/

/-- What a collective agreement of the sector says on the length of contracts for production circumstances, and any agreement on selection. -/
structure AgreementTerms where
  productionMonths : Option Nat
  selectionTerm : Option Span
  deriving DecidableEq, Repr

/-- Last day that the contract can reach; `none`: no maximum in the law (substitution, and occasional work, limited by days of the year).
    [RDLEG:2015:2 art. 15] «Cuando el contrato de duración determinada obedezca a estas circunstancias de la producción, su duración no podrá ser
    superior a seis meses. Por convenio colectivo de ámbito sectorial se podrá ampliar la duración máxima del contrato hasta un año.» «sin que su
    duración pueda ser en este caso superior a tres meses, o el plazo inferior recogido en convenio colectivo, ni pueda celebrarse un nuevo
    contrato con el mismo objeto una vez superada dicha duración máxima» Reading adopted: a production term that the agreement sets below six months
    binds too, as the contract cannot be worse for the employee than the agreement (art. 3.1 c); the article speaks only of longer ones. -/
def longestUntil (c : Cause) (a : AgreementTerms) (first : Date) : Option Date :=
  match c with
  | .production => some (Trial.lastDay first (.months (min 12 (a.productionMonths.getD 6))))
  | .selection =>
      let law := Trial.lastDay first (.months 3)
      some ((a.selectionTerm.map (fun s => (Trial.lastDay first s).min law)).getD law)
  | _ => none

/-- Whether a contract for production circumstances can be prolonged to `newLast`. [RDLEG:2015:2 art. 15] «En caso de que el contrato se hubiera
    concertado por una duración inferior a la máxima legal o convencionalmente establecida, podrá prorrogarse, mediante acuerdo de las partes, por
    una única vez, sin que la duración total del contrato pueda exceder de dicha duración máxima.» -/
def extensionAllowed (a : AgreementTerms) (first newLast : Date) (extensionsBefore : Nat) (agreed : Bool) : Bool :=
  agreed && extensionsBefore == 0 && match longestUntil .production a first with
    | some d => decide (newLast ≤ d)
    | none => false

/-- An agreement of the sector never brings production contracts beyond a year. -/
theorem production_at_most_a_year (a : AgreementTerms) (first : Date) :
    ∃ m, m ≤ 12 ∧ longestUntil .production a first = some (Trial.lastDay first (.months m)) :=
  ⟨min 12 (a.productionMonths.getD 6), Nat.min_le_left _ _, rfl⟩

/-- A second extension is never possible, even if both together stay within six months. -/
theorem one_extension_only (a : AgreementTerms) (f l : Date) (n : Nat) (h : 0 < n) : extensionAllowed a f l n true = false := by
  have : (n == 0) = false := by simp; omega
  simp [extensionAllowed, this]

/-- Days on which the firm may use the contract for occasional foreseeable situations, whoever and however many work on them.
    [RDLEG:2015:2 art. 15] «Las empresas solo podrán utilizar este contrato un máximo de noventa días en el año natural, a excepción de las empresas
    del sector agrario y agroalimentario que podrán utilizar un total de 120 días en el año natural, independientemente de las personas
    trabajadoras que sean necesarias para atender en cada uno de dichos días las concretas situaciones, que deberán estar debidamente identificadas
    en el contrato. Estos noventa días, o ciento veinte días en los supuestos de las explotaciones y empresas del sector agroalimentario, no
    podrán ser utilizados de manera continuada.» -/
def occasionalDays (farmOrFood : Bool) : Nat := if farmOrFood then 120 else 90

/-- `daysUsed`: the days of one calendar year, each counted once. Reading adopted: what is forbidden is to use all of them in one run. -/
def occasionalUseAllowed (farmOrFood : Bool) (daysUsed longestRun : Nat) : Bool :=
  decide (daysUsed ≤ occasionalDays farmOrFood) && decide (longestRun < occasionalDays farmOrFood)

/-- Campaigns of farming, livestock, forestry and the industry tied to them are a cause of their own, with their own measure: days really worked.
    [RDLEG:2015:2 art. 15] «Constituye causa para la celebración de este contrato en el sector agrícola, ganadero y forestal y la industria asociada a
    estos sectores, la cobertura de una o varias campañas de corta duración, con el límite anual de 120 jornadas reales.» Whether the limit is one of
    the firm or of each employee is not said: `daysWorked` is counted on the reading chosen. -/
def campaignAllowed (farmingOrForestry : Bool) (daysWorked : Nat) : Bool := farmingOrForestry && decide (daysWorked ≤ 120)

/-- First day on which the substitute can start next to the person replaced, who is absent from `absence` on.
    [RDLEG:2015:2 art. 15] «la prestación de servicios podrá iniciarse antes de que se produzca la ausencia de la persona sustituida, coincidiendo en
    el desarrollo de las funciones el tiempo imprescindible para garantizar el desempeño adecuado del puesto y, como máximo, durante quince días» -/
def overlapFrom (absence : Date) : Date := absence.addDays (-15)

/-! ## Becoming permanent -/

/-- One contract for production circumstances, direct or through an agency. -/
structure Period where
  first : Date
  last : Date
  deriving DecidableEq, Repr

/-- Days of the period that fall between two days, both counted. -/
def Period.daysIn (p : Period) (a b : Date) : Nat := ((p.last.min b).toEpochDays - (p.first.max a).toEpochDays + 1).toNat

/-- First day of the twenty-four months that end on `day`. -/
def windowFrom (day : Date) : Date :=
  let next := day.addDays 1
  ⟨next.year - 2, next.month, min next.day (daysInMonth (next.year - 2) next.month)⟩

/-- Whether the contracts pass eighteen months in the twenty-four that end on `day`. Eighteen months are taken as the days between the first day of
    that window and the same day eighteen months later: the article does not say how months of different contracts are added. -/
def overEighteenOf24 (ps : List Period) (day : Date) : Bool :=
  decide (((windowFrom day).daysBetween ((windowFrom day).addMonths 18)).toNat < (ps.map (·.daysIn (windowFrom day) day)).sum)

/-- Whether the employee is permanent by adding contracts. [RDLEG:2015:2 art. 15] «Sin perjuicio de lo anterior, las personas trabajadoras que en un
    periodo de veinticuatro meses hubieran estado contratadas durante un plazo superior a dieciocho meses, con o sin solución de continuidad, para
    el mismo o diferente puesto de trabajo con la misma empresa o grupo de empresas, mediante dos o más contratos por circunstancias de la
    producción, sea directamente o a través de su puesta a disposición por empresas de trabajo temporal, adquirirán la condición de personas
    trabajadoras fijas. Esta previsión también será de aplicación cuando se produzcan supuestos de sucesión o subrogación empresarial» The list must
    hold only such contracts, both kinds of production circumstances, and with the firm, its group or its predecessor; substitution does not count.
    [RDLEG:2015:2 art. da-15] «solo se tendrán en cuenta los contratos celebrados en el ámbito de cada una de las Administraciones Públicas sin que
    formen parte de ellas, a estos efectos, los organismos públicos, agencias y demás entidades de derecho público con personalidad jurídica propia
    vinculadas o dependientes de las mismas. En todo caso, lo dispuesto en dicho artículo 15.5 no será de aplicación respecto de las modalidades
    particulares de contrato de trabajo contempladas en la Ley Orgánica 6/2001, de 21 de diciembre, de Universidades o en cualesquiera otras normas
    con rango de ley.» A contract that ended before the twenty-four months is not one of the two. -/
def permanentByChain (ps : List Period) (day : Date) : Bool :=
  decide (2 ≤ (ps.filter (fun p => decide (0 < p.daysIn (windowFrom day) day))).length) && overEighteenOf24 ps day

/-- Whether whoever holds the post on `day` is permanent, by adding the contracts of all who held it. [RDLEG:2015:2 art. 15] «Asimismo, adquirirá la
    condición de fija la persona que ocupe un puesto de trabajo que haya estado ocupado con o sin solución de continuidad, durante más de
    dieciocho meses en un periodo de veinticuatro meses mediante contratos por circunstancias de la producción, incluidos los contratos de puesta a
    disposición realizados con empresas de trabajo temporal.» Contracts for one post, so no day is counted twice. -/
def permanentByPost (ps : List Period) (day : Date) : Bool := overEighteenOf24 ps day

/-- Whether the employee is permanent. `trialLimit`: last day of the trial that the law would have allowed; the employee is permanent if he is not
    registered with the social security after it. [RDLEG:2015:2 art. 15] «Las personas contratadas incumpliendo lo establecido en este artículo
    adquirirán la condición de fijas. También adquirirán la condición de fijas las personas trabajadoras temporales que no hubieran sido dadas de
    alta en la Seguridad Social una vez transcurrido un plazo igual al que legalmente se hubiera podido fijar para el periodo de prueba.» -/
def permanent (justified : Option Bool) (withinLimits registered : Bool) (trialLimit day : Date) (chain post : Bool) : Option Bool :=
  if !withinLimits || (!registered && decide (trialLimit < day)) || chain || post then some true else justified.map (!·)

/-- Without a cause the employee is permanent from the first day, whatever the length. -/
theorem no_cause_permanent (w r c p : Bool) (t d : Date) : permanent (some false) w r t d c p = some true := by
  unfold permanent; split <;> rfl

/-- One production contract, however prolonged, never passes eighteen months; so the first rule on chains asks for two and the second need not. -/
theorem two_contracts_needed (p : Period) (d : Date) : permanentByChain [p] d = false := by
  unfold permanentByChain
  have : ¬ 2 ≤ ([p].filter (fun p => decide (0 < p.daysIn (windowFrom d) d))).length := by
    have := List.length_filter_le (fun p : Period => decide (0 < p.daysIn (windowFrom d) d)) [p]
    simp only [List.length_singleton] at this
    omega
  simp [this]

/-- The employer gives a document on the new status. [RDLEG:2015:2 art. 15] «en los diez días siguientes al cumplimiento de los plazos indicados»
    Reading adopted: calendar days, as in every civil term between private persons. -/
def documentBy (reached : Date) : Date := civilExpiry reached (.days 10)

/-- Three contracts of six months and a half, with a week between them: by the last day, 26 July 2027, the employee is permanent; on
    1 July, with 533 days in the window, he was not yet. -/
theorem chain_example :
    let ps := [Period.mk ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩, ⟨⟨2026, 7, 8⟩, ⟨2027, 1, 7⟩⟩, ⟨⟨2027, 1, 15⟩, ⟨2027, 7, 26⟩⟩]
    permanentByChain ps ⟨2027, 7, 26⟩ = true ∧ permanentByChain ps ⟨2027, 7, 1⟩ = false := by decide

/-! ## The end of the agreed time -/

/-- Days of pay for each year of service, by the day on which the contract was concluded; `none`: nothing is due.
    [RDLEG:2015:2 art. dt-8] «Ocho días de salario por cada año de servicio para los contratos temporales celebrados hasta el 31 de diciembre de 2011.
    Nueve días de salario por cada año de servicio para los contratos temporales celebrados a partir del 1 de enero de 2012. Diez días de salario
    por cada año de servicio para los contratos temporales celebrados a partir del 1 de enero de 2013. Once días de salario por cada año de servicio
    para los contratos temporales celebrados a partir del 1 de enero de 2014. Doce días de salario por cada año de servicio para los contratos
    temporales celebrados a partir del 1 de enero de 2015.» «no será de aplicación a las extinciones de contratos celebrados con anterioridad al 4
    de marzo de 2001, cualquiera que sea la fecha de su extinción» -/
def daysPerYear (concluded : Date) : Option Nat :=
  if concluded < ⟨2001, 3, 4⟩ then none
  else some (if concluded < ⟨2012, 1, 1⟩ then 8 else if concluded < ⟨2013, 1, 1⟩ then 9 else if concluded < ⟨2014, 1, 1⟩ then 10
    else if concluded < ⟨2015, 1, 1⟩ then 11 else 12)

/-- Causes as they matter at the end. -/
inductive EndKind where
  | production | substitution | training
  deriving DecidableEq, Repr

/-- Sum due when the agreed time lapses. [RDLEG:2015:2 art. 49] «A la finalización del contrato, excepto en los contratos formativos y el contrato de
    duración determinada por causa de sustitución, la persona trabajadora tendrá derecho a recibir una indemnización de cuantía equivalente a la
    parte proporcional de la cantidad que resultaría de abonar doce días de salario por cada año de servicio, o la establecida, en su caso, en la
    normativa específica que sea de aplicación.» `specialRule`: the sum of such a rule, if there is one. A contract without a true cause does not
    lapse: its end is a dismissal. The temporary cover of a post during a selection is a contract of substitution by art. 15.3, so nothing is due.
    Reading adopted: in proportion to the days, both the first and the last counted, for this letter does not speak of months as arts. 53 and 56
    do; a year and the pay of a day are 365 days and a 365th. -/
def endCompensation (k : EndKind) (concluded : Date) (annualPay : NatCents) (daysOfService : Nat) (specialRule : Option NatCents) : NatCents :=
  match k with
  | .substitution | .training => 0
  | .production => specialRule.getD (((daysPerYear concluded).map (fun d => annualPay * d * daysOfService / (365 * 365))).getD 0)

/-- What going on after the last day means. -/
inductive AfterEnd where
  | ended
  | prolongedUntil (d : Date)
  /-- Presumed to be for an indefinite time, unless the temporary nature of the work is proved. -/
  | indefiniteUnlessProved
  deriving DecidableEq, Repr

/-- [RDLEG:2015:2 art. 49] «Los contratos de duración determinada que tengan establecido plazo máximo de duración, incluidos los contratos formativos,
    concertados por una duración inferior a la máxima legalmente establecida, se entenderán prorrogados automáticamente hasta dicho plazo cuando no
    medie denuncia o prórroga expresa y el trabajador continúe prestando servicios. Expirada dicha duración máxima, si no hubiera denuncia y se
    continuara en la prestación laboral, el contrato se considerará prorrogado tácitamente por tiempo indefinido, salvo prueba en contrario que
    acredite la naturaleza temporal de la prestación.» `maximum`: last day of the longest duration, if there is one. Reading adopted: where the law
    sets no maximum, work after the end makes the contract indefinite in the same way. -/
def afterEnd (last : Date) (maximum : Option Date) (denounced goesOnWorking : Bool) : AfterEnd :=
  if denounced || !goesOnWorking then .ended
  else match maximum with
    | some m => if last < m then .prolongedUntil m else .indefiniteUnlessProved
    | none => .indefiniteUnlessProved

/-- Last day for the notice of the end of a contract from `first` to `last`; `none`: no notice is required.
    [RDLEG:2015:2 art. 49] «Si el contrato de trabajo de duración determinada es superior a un año, la parte del contrato que formule la denuncia está
    obligada a notificar a la otra la terminación del mismo con una antelación mínima de quince días.» What the breach costs this article does not
    say; for training contracts the regulation does (`Training`). -/
def noticeBy (first last : Date) : Option Date := if first.addYears 1 ≤ last then some (last.addDays (-15)) else none

/-- FINDING: the duty of notice of art. 49.1 c) cannot arise for contracts for production circumstances: it needs more than a year, and such a
    contract lasts at most a year even under an agreement. So the employees whose end is paid are never owed the notice, and those replaced, who may
    have it, are paid nothing. Shown for contracts from 1 January 2027, with the longest term. -/
theorem notice_never_for_production :
    noticeBy ⟨2027, 1, 1⟩ (Trial.lastDay ⟨2027, 1, 1⟩ (.months 12)) = none ∧ noticeBy ⟨2027, 1, 1⟩ ⟨2028, 1, 1⟩ = some ⟨2027, 12, 17⟩ ∧
    endCompensation .substitution ⟨2027, 1, 1⟩ (euros 24000) 730 none = 0 := by decide

/-- Contracts concluded later are never paid less, and none more than twelve days. -/
theorem rate_steps : ([⟨2001, 3, 3⟩, ⟨2011, 12, 31⟩, ⟨2012, 1, 1⟩, ⟨2013, 6, 1⟩, ⟨2014, 6, 1⟩, ⟨2015, 1, 1⟩, ⟨2026, 12, 1⟩] : List Date).map
    daysPerYear = [none, some 8, some 9, some 10, some 11, some 12, some 12] := by decide

/-- From 1 July to 31 December, 184 days, for 24 000 € a year: 397,76 €. A whole year: 789,04 €, twelve days of pay. -/
theorem end_example : endCompensation .production ⟨2026, 7, 1⟩ (euros 24000) 184 none = 39776 ∧
    endCompensation .production ⟨2026, 7, 1⟩ (euros 24000) 365 none = 78904 := by decide

/-- FINDING: a rule that protects the contract of the building industry has lost its object. It says that a letter a) of art. 15.1 does not touch that
    contract; art. 15.1 has had no letters since the contract for a given work or service was struck out, and today knows two causes only. What stays
    is the reference to art. 15.5 and 49.1 c). [RDLEG:2015:2 art. da-3] «Lo dispuesto en el artículo 15.1.a) y 5 y en el artículo 49.1.c) se entiende
    sin perjuicio de lo que se establece o pueda establecerse sobre la regulación del contrato fijo de obra, incluida su indemnización por cese, en la
    negociación colectiva» The model shows the rest: work or service is no cause. -/
theorem work_or_service_is_no_cause (c : FixedContract) (h : c.cause = .other) : c.justified = some false := by
  unfold FixedContract.justified; rw [h]; split <;> rfl

/-! ## Seasonal permanent employment -/

/-- Work for which the seasonal permanent contract is made. -/
inductive SeasonalWork where
  /-- [RDLEG:2015:2 art. 16] «trabajos de naturaleza estacional o vinculados a actividades productivas de temporada» -/
  | season
  /-- [RDLEG:2015:2 art. 16] «siendo de prestación intermitente, tengan periodos de ejecución ciertos, determinados o indeterminados» -/
  | intermittent (certainPeriods : Bool)
  /-- [RDLEG:2015:2 art. 16] «contratas mercantiles o administrativas que, siendo previsibles, formen parte de la actividad ordinaria de la empresa»
      -/
  | foreseeableClientContracts
  /-- Employees of an agency, hired to be placed. -/
  | agency
  deriving DecidableEq, Repr

def SeasonalWork.admitted : SeasonalWork → Bool
  | .intermittent certain => certain
  | _ => true

/-- Whether the form is kept. [RDLEG:2015:2 art. 16] «se deberá formalizar necesariamente por escrito y deberá reflejar los elementos esenciales de la
    actividad laboral, entre otros, la duración del periodo de actividad, la jornada y su distribución horaria, si bien estos últimos podrán
    figurar con carácter estimado, sin perjuicio de su concreción en el momento del llamamiento» In part time only by leave of an agreement of the
    sector: «Estos mismos convenios podrán acordar, cuando las peculiaridades de la actividad del sector así lo justifiquen, la celebración a tiempo
    parcial de los contratos fijos-discontinuos». Without the writing the presumptions of art. 8.2 hold (`Contracts.oralEffect`). -/
def seasonalFormKept (written essentialsStated partTime sectorAgreementAllowsPartTime : Bool) : Bool :=
  written && essentialsStated && (!partTime || sectorAgreementAllowsPartTime)

/-- A clause of part time in a seasonal contract does not stand on the will of the two parties alone. -/
theorem seasonal_part_time_needs_agreement : seasonalFormKept true true true false = false := rfl

/-- The contract of a firm working for clients: a fixed-term contract is closed to it and the seasonal permanent one open. -/
theorem client_contracts_need_permanent_staff (c : FixedContract) (h : c.cause = .production) (k : c.onlyClientContracts = true) :
    c.justified = some false ∧ SeasonalWork.foreseeableClientContracts.admitted = true := by
  refine ⟨?_, rfl⟩
  unfold FixedContract.justified; rw [h, k]; split <;> rfl

/-- Whether a call to work is in order. [RDLEG:2015:2 art. 16] «el llamamiento deberá realizarse por escrito o por otro medio que permita dejar
    constancia de la debida notificación a la persona interesada con las indicaciones precisas de las condiciones de su incorporación y con una
    antelación adecuada» How long is adequate the article leaves to the criteria of the agreement. -/
def callInOrder (recordable conditionsStated : Bool) (adequateNotice : Finding) : Option Bool :=
  if recordable && conditionsStated then adequateNotice.decide true false else some false

/-- Day from which the time to sue for a missing call runs. [RDLEG:2015:2 art. 16] «iniciándose el plazo para ello desde el momento de la falta de
    este o desde el momento en que la conociesen» Reading adopted: the later of the two. -/
def timeToSueFrom (missingCall knownOn : Date) : Date := missingCall.max knownOn

/-- Last day of the longest wait between two client contracts; after it the firm must take measures, a reduction or a dismissal for example.
    [RDLEG:2015:2 art. 16] «los convenios colectivos sectoriales podrán determinar un plazo máximo de inactividad entre subcontratas, que, en defecto
    de previsión convencional, será de tres meses» The agreement may set more or less. -/
def longestWait (lastWorked : Date) (agreement : Option Span) : Date := civilExpiry lastWorked (agreement.getD (.months 3))

/-- What the time without work counts for. [RDLEG:2015:2 art. 16] «Las personas trabajadoras fijas-discontinuas tienen derecho a que su antigüedad se
    calcule teniendo en cuenta toda la duración de la relación laboral y no el tiempo de servicios efectivamente prestados, con la excepción de
    aquellas condiciones que exijan otro tratamiento en atención a su naturaleza y siempre que responda a criterios de objetividad,
    proporcionalidad y transparencia.» -/
def seniorityMonths (whole worked : Nat) (conditionNeedsWork : Finding) : Option Nat := conditionNeedsWork.decide worked whole

/-- Four months of each of five years: seniority of sixty months. -/
theorem seasonal_seniority_example : seniorityMonths 60 20 .denied = some 60 ∧ seniorityMonths 60 20 .unassessed = none := by decide

end SpanishLaw.Labour.FixedTerm
