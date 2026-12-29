import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Days
import SpanishLaw.Labour.Severance
import SpanishLaw.Labour.Limitation

/-!
# Senior managers

The special employment relation of senior management: who is in it, what law holds, trial, clauses, promotion from within, notice and compensation.

COVERS RD:1985:1382 1-13, 15, 16
COVERS L:2012:3 da-8
LEFT OUT L:2012:3 da-8: structure of the pay (paragraph 3), legal control before signature, contracts of civil and commercial law, older contracts
LEFT OUT RD:1985:1382 1: managers of the public sector, but for the end of their contracts (`publicWithdrawal`)
LEFT OUT RD:1985:1382 2: mutual trust and good faith, a standard without a rule of its own
LEFT OUT RD:1985:1382 14: jurisdiction of the labour courts

Members of the board who do only that work are outside (art. 1.3 c) of the Statute).
-/

namespace SpanishLaw.Labour.SeniorManagers

open SpanishLaw.Core
open SpanishLaw.Labour

/-- Features of the work, for the court. [RD:1985:1382 art. 1] «Se considera personal de alta dirección a aquellos trabajadores que ejercitan poderes
    inherentes a la titularidad jurídica de la Empresa, y relativos a los objetivos generales de la misma, con autonomía y plena responsabilidad sólo
    limitadas por los criterios e instrucciones directas emanadas de la persona o de los órganos superiores de gobierno y administración de la
    Entidad» -/
structure Work where
  powersOfTheOwner : Finding
  aboutGeneralAims : Finding
  autonomous : Finding
  /-- Only the duties of a board member. -/
  onlyBoardMember : Bool
  deriving DecidableEq, Repr

/-- What the contract is called does not count; the writing is a form, not a condition. [RD:1985:1382 art. 4] «En ausencia de pacto escrito, se
    entenderá que el empleado es personal de alta dirección cuando se den los supuestos del artículo 8.1, del Estatuto de los Trabajadores y la
    prestación profesional se corresponda con la que define el artículo 1.2 del presente Real Decreto.» -/
def Work.senior (w : Work) : Option Bool :=
  if w.onlyBoardMember then some false
  else match w.powersOfTheOwner, w.aboutGeneralAims, w.autonomous with
    | .denied, _, _ | _, .denied, _ | _, _, .denied => some false
    | .established, .established, .established => some true
    | _, _, _ => none

/-- Where a rule for the manager comes from, in this order. -/
inductive Source where
  | decree | contract | statute | civilAndCommercialLaw
  deriving DecidableEq, Repr

/-- Where the decree itself gives way to a pact (as in arts. 8 and 11) `inDecree` is false for what was agreed. [RD:1985:1382 art. 3] «Las demás
    normas de la legislación laboral común, incluido el Estatuto de los Trabajadores, sólo serán aplicables en los casos en que se produzca remisión
    expresa en este Real Decreto, o así se haga constar específicamente en el contrato.» «En lo no regulado por este Real Decreto o por pacto entre
    las partes, se estará a lo dispuesto en la legislación civil o mercantil y a sus principios generales.» -/
def sourceOf (inDecree inContract referredToStatute : Bool) : Source :=
  if inDecree then .decree else if inContract then .contract else if referredToStatute then .statute else .civilAndCommercialLaw

/-- FINDING: a manager without a word on it in the contract has neither the maximum hours nor the minimum holidays of the Statute: the decree leaves
    both to the contract and sets no floor but a manifest excess over what is usual. [RD:1985:1382 art. 7] «será el fijado en las cláusulas del
    contrato, en cuanto no configuren prestaciones a cargo del empleado que excedan notoriamente de las que sean usuales en el ámbito profesional
    correspondiente» -/
theorem statute_only_by_reference : sourceOf false false false = .civilAndCommercialLaw := rfl

/-- What the Statute itself gives him all the same. [RDLEG:2015:2 art. da-5] «Las retribuciones del personal de alta dirección gozarán de las
    garantías del salario establecidas en los artículos 27.2, 29, 32 y 33.» -/
def wageGuarantees : List (Nat × Nat) := [(27, 2), (29, 0), (32, 0), (33, 0)]

/-- Longest trial, for a contract without term; for a fixed term the decree says nothing. [RD:1985:1382 art. 5] «podrá concertarse un período de
    prueba que en ningún caso podrá exceder de nueve meses, si su duración es indefinida» -/
def longestTrial (indefinite : Bool) : Option Nat := if indefinite then some 9 else none

/-- Without a writing the contract is without term. [RD:1985:1382 art. 6] «El contrato especial de trabajo tendrá la duración que las partes
    acuerden. A falta de pacto escrito se presume celebrado por tiempo indefinido.» No reason is needed for a term. -/
def indefinite (writtenTerm : Option Date) : Bool := writtenTerm.isNone

/-- Whether he may work for another firm. [RD:1985:1382 art. 8] «El trabajador de alta dirección no podrá celebrar otros contratos de trabajo con
    otras Empresas, salvo autorización del empresario o pacto escrito en contrario. La autorización del empresario se presume cuando la vinculación a
    otra Entidad fuese pública y no se hubiese hecho exclusión de ella en el contrato» -/
def mayWorkElsewhere (authorised writtenPact publicTie excludedInContract : Bool) : Bool :=
  authorised || writtenPact || (publicTie && !excludedInContract)

/-- Whether he is bound not to compete afterwards. [RD:1985:1382 art. 8] «que no podrá tener una duración superior a dos años, sólo será válido si
    concurren los requisitos siguientes: a) Que el empresario tenga un efectivo interés industrial o comercial en ello. b) Que se satisfaga al alto
    directivo una compensación económica adecuada.» -/
def nonCompetition (months : Nat) (interest adequatePay : Finding) : Option Bool :=
  if 24 < months then some false
  else match interest, adequatePay with
    | .denied, _ | _, .denied => some false
    | .established, .established => some true
    | _, _ => none

/-- Damages if he leaves before the end of a pact to stay after training paid by the firm. [RD:1985:1382 art. 8] «podrá pactarse que el empresario
    tenga derecho a una indemnización por daños y perjuicios si aquél abandona el trabajo antes del término fijado» Neither a longest time, nor a
    writing, nor the sum is given. -/
def leavingEarlyOwesDamages (trainedAtFirmsCost pactMade : Bool) (left agreedUntil : Date) : Bool :=
  trainedAtFirmsCost && pactMade && decide (left < agreedUntil)

/-! ## Promotion from the ranks -/

inductive OldContract where
  | suspended | replaced
  deriving DecidableEq, Repr

/-- What becomes of the ordinary contract on `today`. [RD:1985:1382 art. 9] «Caso de no existir en el contrato especificación expresa al respecto se
    entenderá que la relación laboral común queda suspendida. Si se optase por la sustitución de la relación laboral común por la especial, tal
    novación sólo producirá efectos una vez transcurridos dos años desde el correspondiente acuerdo novatorio.» -/
def oldContract (agreedReplacement : Option Date) (today : Date) : OldContract :=
  match agreedReplacement with
  | some d => if d.addYears 2 ≤ today then .replaced else .suspended
  | none => .suspended

/-- Whether he can go back to the old post when the management ends. [RD:1985:1382 art. 9] «el trabajador tendrá la opción de reanudar la relación
    laboral de origen, sin perjuicio de las indemnizaciones a que pueda tener derecho a resultas de dicha extinción. Se exceptúa de esta regla el
    supuesto de la extinción del contrato especial de alta dirección por despido disciplinario declarado procedente.» -/
def mayGoBack (o : OldContract) (fairDisciplinaryDismissal : Bool) : Bool := o = .suspended && !fairDisciplinaryDismissal

/-- Without a word in the contract the old post is never lost by promotion alone. -/
theorem silence_keeps_the_post (t : Date) : mayGoBack (oldContract none t) false = true := rfl

/-! ## End -/

/-- Months of notice, the same on both sides. `yearsOfTerm`: none for a contract without term. [RD:1985:1382 art. 10] «debiendo mediar un preaviso
    mínimo de tres meses. No obstante dicho período podrá ser de hasta seis meses, si así se establece por escrito en los contratos celebrados por
    tiempo indefinido o de duración superior a cinco años.» [RD:1985:1382 art. 11] «debiendo mediar un preaviso en los términos fijados en el
    artículo 10.1» -/
def noticeMonths (writtenPact : Option Nat) (yearsOfTerm : Option Nat) : Nat :=
  let longAllowed := match yearsOfTerm with | none => true | some y => decide (5 < y)
  match writtenPact with
  | some m => if longAllowed then max 3 (min 6 m) else 3
  | none => 3

theorem notice_bounds (p t : Option Nat) : 3 ≤ noticeMonths p t ∧ noticeMonths p t ≤ 6 := by
  have k : ∀ m : Nat, 3 ≤ max 3 (min 6 m) ∧ max 3 (min 6 m) ≤ 6 :=
    fun m => ⟨Nat.le_max_left _ _, Nat.max_le.2 ⟨by decide, Nat.min_le_left _ _⟩⟩
  unfold noticeMonths
  cases p with
  | none => exact ⟨Nat.le_refl 3, (by decide : 3 ≤ 6)⟩
  | some m =>
    dsimp only
    repeat' split
    all_goals first
      | exact k m
      | exact ⟨Nat.le_refl 3, by decide⟩

/-- Wages for the months of notice not kept, owed by whoever did not keep them. A grave breach by the employer frees the manager.
    [RD:1985:1382 art. 10] «El empresario tendrá derecho, en caso de incumplimiento total o parcial del deber de preaviso, a una indemnización
    equivalente a los salarios correspondientes a la duración del período incumplido.» «No será preciso respetar el preaviso en el supuesto de
    incumplimiento contractual grave del empresario.» -/
def noticeDebt (annualPay : NatCents) (monthsMissing : Nat) (managerLeavesForGraveBreach : Bool) : NatCents :=
  if managerLeavesForGraveBreach then 0 else Severance.monthlyPayments annualPay monthsMissing

/-- How the contract ends. For the rest the ways of the Statute are open too: [RD:1985:1382 art. 12] «Dejando a salvo las especialidades consignadas
    en los artículos anteriores, esta relación laboral especial podrá extinguirse por las causas y mediante los procedimientos previstos en el
    Estatuto de los Trabajadores.» -/
inductive End where
  /-- The employer withdraws without a reason (*desistimiento*), [RD:1985:1382 art. 11] «comunicado por escrito». -/
  | withdrawal
  /-- Disciplinary dismissal found unfair or void, and no return agreed. -/
  | unfairOrVoidDismissal
  | fairDismissal
  /-- The manager leaves for a cause of art. 10.3. -/
  | managerWithCause
  | managerWithoutCause
  deriving DecidableEq, Repr

/-- Compensation. `cashPay`: yearly wage in money, without payment in kind; `agreed`: sum of the contract. [RD:1985:1382 art. 11] «El alto directivo
    tendrá derecho en estos casos a las indemnizaciones pactadas en el contrato; a falta de pacto la indemnización será equivalente a siete días del
    salario en metálico por año de servicio con el límite de seis mensualidades.» «se estará a las cuantías que se hubiesen pactado en el contrato,
    siendo en su defecto de veinte días de salario en metálico por año de servicio y hasta un máximo de doce mensualidades» [RD:1985:1382 art. 10]
    «con derecho a las indemnizaciones pactadas, y en su defecto fijadas en esta norma para el caso de extinción por desistimiento del empresario»
    Readings adopted: parts of a year count by months, and the monthly payments of the ceiling are in cash too. -/
def End.compensation (e : End) (agreed : Option NatCents) (cashPay : NatCents) (months : Nat) : NatCents :=
  match e with
  | .withdrawal | .managerWithCause => agreed.getD (Severance.capped cashPay 7 months 6)
  | .unfairOrVoidDismissal => agreed.getD (Severance.capped cashPay 20 months 12)
  | .fairDismissal | .managerWithoutCause => 0

/-- By law alone a withdrawal never costs more than an unfair dismissal. -/
theorem withdrawal_is_cheaper (c : NatCents) (n : Nat) :
    End.withdrawal.compensation none c n ≤ End.unfairOrVoidDismissal.compensation none c n :=
  Severance.capped_mono (Nat.le_refl _) (by decide) (Nat.le_refl _) (by decide)

/-- Highest compensation when a body of the public sector (of the State, a region or a municipality) withdraws from the contract, whatever was agreed.
    `fixedCashPay`: yearly pay in money at the end, without variable parts. `postKept`: a career civil servant, or an employee of a public body whose
    post is reserved for him; he gets nothing. [L:2012:3 art. da-8] «únicamente dará lugar a una indemnización no superior a siete días por año de
    servicio de la retribución anual en metálico, con un máximo de seis mensualidades» «No se tendrá derecho a indemnización alguna cuando la
    persona, cuyo contrato mercantil o de alta dirección se extinga, por desistimiento del empresario, ostente la condición de funcionario de
    carrera» «Serán nulas de pleno derecho las cláusulas de los contratos mercantiles o de alta dirección a que se refiere la presente disposición
    que se opongan a lo establecido en la misma.» «será de aplicación a los entes, consorcios, sociedades, organismos y fundaciones que conforman el
    sector público autonómico y local». Reading adopted: a lower sum that was agreed holds, as the text sets a ceiling. -/
def publicWithdrawal (agreed : Option NatCents) (postKept : Bool) (fixedCashPay : NatCents) (months : Nat) : NatCents :=
  let ceiling := Severance.capped fixedCashPay 7 months 6
  if postKept then 0 else min (agreed.getD ceiling) ceiling

/-- A golden handshake agreed with a public body is worth no more than the ceiling. -/
theorem public_ceiling (a : Option NatCents) (k : Bool) (c : NatCents) (n : Nat) :
    publicWithdrawal a k c n ≤ End.withdrawal.compensation none c n := by
  unfold publicWithdrawal
  cases k with
  | true => exact Nat.zero_le _
  | false => exact Nat.min_le_right _ _

/-- Days of notice that can be asked of a public body, fifteen calendar days at most, instead of the three months. [L:2012:3 art. da-8] «El
    desistimiento deberá ser comunicado por escrito, con un plazo máximo de antelación de quince días naturales.» -/
def publicNoticeDays (agreedDays : Nat) : Nat := min 15 agreedDays

/-- Causes for which the manager can leave with compensation. -/
inductive Cause where
  /-- [RD:1985:1382 art. 10] «Las modificaciones sustanciales en las condiciones de trabajo que redunden notoriamente en perjuicio de su formación
      profesional, en menoscabo de su dignidad, o sean decididas con grave transgresión de la buena fe, por parte del empresario.» -/
  | harmfulChange
  /-- [RD:1985:1382 art. 10] «La falta de pago o retraso continuado en el abono de salario pactado.» -/
  | unpaidWages
  /-- [RD:1985:1382 art. 10] «Cualquier otro incumplimiento grave de sus obligaciones contractuales, por parte del empresario, salvo los presupuestos
      de fuerza mayor» -/
  | graveBreach (forceMajeure : Bool)
  /-- [RD:1985:1382 art. 10] «La sucesión de Empresa o cambio importante en la titularidad de la misma, que tenga por efecto una renovación de sus
      órganos rectores o en el contenido y planteamiento de su actividad principal, siempre que la extinción se produzca dentro de los tres meses
      siguientes a la producción de tales cambios.» -/
  | changeOfOwner (changed ends : Date)
  deriving DecidableEq, Repr

def Cause.valid : Cause → Bool
  | .graveBreach fm => !fm
  | .changeOfOwner changed ends => decide (changed ≤ ends) && decide (ends ≤ changed.addMonths 3)
  | _ => true

/-- Whether the manager comes back after an unfair or a void dismissal: only if both agree. [RD:1985:1382 art. 11] «el empresario y el alto directivo
    acordarán si se produce la readmisión o el abono de las indemnizaciones económicas previstas en el párrafo dos de este artículo, entendiéndose,
    en caso de desacuerdo, que se opta por el abono de las percepciones económicas» -/
def comesBack (employerWants managerWants : Bool) : Bool := employerWants && managerWants

/-- FINDING: by the words of the decree a manager dismissed for a prohibited reason has no right to his post. For the ordinary employee a void
    dismissal means immediate return (art. 55.6 of the Statute); here void and unfair are treated alike, and the refusal of the employer turns the
    return into money. The article is not of one piece: for the form and effects of the dismissal it also refers to art. 55 of the Statute, and then
    sets this rule of its own, which is followed here as the special one. [RD:1985:1382 art. 11] «Cuando el despido sea declarado improcedente o
    nulo» -/
theorem void_dismissal_without_return (managerWants : Bool) : comesBack false managerWants = false := rfl

/-- Last day to punish a fault, whatever its gravity. [RD:1985:1382 art. 13] «prescribirán a los doce meses desde su comisión, o desde que el
    empresario tuviese conocimiento de ellas» Two starting days joined by “or”, and no order between them: `fromKnowledge` tells which is taken. -/
def punishBy (committed known : Date) (fromKnowledge : Bool) : Date := civilExpiry (if fromKnowledge then known else committed) (.months 12)

/-- FINDING: the two starting days of the prescription give two last days and the decree does not choose. A fraud of 1 March 2025 found out on 1
    February 2026 can be punished until 1 March 2026 or until 1 February 2027. -/
theorem two_starting_days :
    punishBy ⟨2025, 3, 1⟩ ⟨2026, 2, 1⟩ false = ⟨2026, 3, 1⟩ ∧ punishBy ⟨2025, 3, 1⟩ ⟨2026, 2, 1⟩ true = ⟨2027, 2, 1⟩ := by decide

/-- The twenty days to challenge a dismissal are those of everybody. [RD:1985:1382 art. 15] «así como en cuanto a la caducidad de la acción por
    despido, se aplicará, en cuanto proceda, el artículo 59 del Estatuto de los Trabajadores» -/
def challengeBy (p : Place) (dismissed : Date) : Date := Limitation.twentyDays p dismissed

/-- Whether he votes or stands for the works council. [RD:1985:1382 art. 16] «Sin perjuicio de otras formas de representación, el personal de alta
    dirección no participará como elector ni como elegible en los órganos de representación regulados en el Título II del Estatuto de los
    Trabajadores.» -/
def votesForWorksCouncil (senior : Bool) : Bool := !senior

/-- 120 000 € a year in cash and five years of service without a clause: 11 506,84 € for a withdrawal, 32 876,71 € for an unfair dismissal, and 30
    000 € more if the three months' notice of the withdrawal was not given. -/
theorem manager_example :
    End.withdrawal.compensation none (euros 120000) 60 = 1150684 ∧ End.unfairOrVoidDismissal.compensation none (euros 120000) 60 = 3287671 ∧
    noticeDebt (euros 120000) 3 false = euros 30000 := by decide

/-- The same manager in a public body with 100 000 € agreed for the withdrawal gets 11 506,84 €. -/
theorem public_manager_example : publicWithdrawal (some (euros 100000)) false (euros 120000) 60 = 1150684 := by decide

end SpanishLaw.Labour.SeniorManagers
