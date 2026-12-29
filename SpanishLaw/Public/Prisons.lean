import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Prisons: discipline, isolation, visits and letters, leave, classification

Ley Orgánica 1/1979 and the regulation of Real Decreto 190/1996; the list of infringements is still that of the repealed regulation of 1981.
Military prisons have a regulation of their own.

COVERS LO:1979:1 42-44, 47-48, 51, 53, 65, 72, 76
COVERS RD:1996:190 42-51, 95, 97-98, 100-101, 103, 105, 107, 154-155, 158-159, 161, 188, 232-233, 235-237, 242, 244, 246, 248, 251-256, 258-261, dd-unica
COVERS RD:1981:1201 108-111, 124
LEFT OUT LO:1979:1 51: visits of social workers and ministers of religion
LEFT OUT LO:1979:1 65: criteria for moving up or down, right to be assessed by the central observation office
LEFT OUT LO:1979:1 72: how civil liability is judged satisfied, release on parole
LEFT OUT LO:1979:1 76: parole, benefits, visits of the judge to the prisons
LEFT OUT RD:1996:190 43-44: languages, suspension on the spot by the head of service
LEFT OUT RD:1996:190 45: search of visitors and what follows if a crime comes to light
LEFT OUT RD:1996:190 46: envelopes, translation, weight
LEFT OUT RD:1996:190 48-49: papers the lawyer shows, consuls, notaries and doctors
LEFT OUT RD:1996:190 50-51: how parcels are searched, what becomes of things not allowed in
LEFT OUT RD:1996:190 95, 97: transfer after a riot or an escape
LEFT OUT RD:1996:190 100: mixed regimes under article 100.2
LEFT OUT RD:1996:190 155: leave for hospital treatment
LEFT OUT RD:1996:190 188: separation and coercive means in psychiatric institutions
LEFT OUT RD:1996:190 232: facts that are also a crime
LEFT OUT RD:1996:190 251: course of the short proceeding
LEFT OUT RD:1996:190 242, 244, 246: papers and course of the proceeding, extra evidence
LEFT OUT RD:1996:190 dd-unica: other repealed acts
-/

namespace SpanishLaw.Public.Prisons

open SpanishLaw.Core

/-! ## Infringements -/

/-- Everything here on discipline leaves out the patients of psychiatric institutions of the prison service. [RD:1996:190 art. 188] «Las disposiciones de régimen disciplinario contenidas en este Reglamento no serán de aplicación a los pacientes internados en estas instituciones.» -/
def disciplineApplies (patientOfPsychiatricInstitution : Bool) : Bool := !patientOfPsychiatricInstitution

inductive Grade where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- The letters of article 108 of the regulation of 1981, in their order, then examples of articles 109 and 110. -/
inductive Offence where
  | riot | assaultOnStaff | assaultOnInmate | graveActiveResistance | escape | damageOfHighValue
  | theft | falseNewsAgainstSecurity | gravePublicIndecency
  | graveInsultToStaff | disobedience | incitementWithoutFollowers | insultOrMaltreatmentOfInmate | damageOfLowValue
  | forbiddenObject | forbiddenGambling | falseNewsAgainstGoodOrder | drugsOrDrunkenness
  | slightDisrespect | harmlessDisobedience | claimOutsideChannels | abusiveUseOfAllowedObject | negligentDamage | otherBreachDisturbingOrder
  deriving DecidableEq, Repr

/-- The list of 1981 stays in force although its regulation was repealed: [RD:1996:190 art. dd-unica] «se mantiene la vigencia de los artículos 108, 109, 110 y 111 y del primer párrafo del artículo 124 del Reglamento Penitenciario aprobado por Real Decreto 1201/1981, de 8 de mayo, en la redacción dada por el Real Decreto 787/1984, de 26 de marzo»
    [RD:1981:1201 art. 108] «Participar en motines, plantes o desórdenes colectivos, o instigar a los mismos si éstos se hubieran producido.» «Agredir o hacer objeto de coacción grave a otros internos.» «La resistencia activa y grave al cumplimiento de las órdenes recibidas de autoridad o funcionario en ejercicio legítimo de sus atribuciones.» «Intentar, facilitar o consumar la evasión.» «causando daños de elevada cuantía» «La sustracción de materiales o efectos del establecimiento o de las pertenencias de otras personas.»
    [RD:1981:1201 art. 109] «Desobedecer las órdenes recibidas de autoridades o funcionarios en el ejercicio legítimo de sus atribuciones o resistirse pasivamente a cumplirlas.» «Insultar a otros reclusos o maltratarles de obra.» «Introducir, hacer salir o poseer en el establecimiento objetos que se hallaren prohibidos por las normas de régimen interior.» «así como el uso de drogas tóxicas, sustancias psicotrópicas o estupefacientes, salvo prescripción facultativa»
    [RD:1981:1201 art. 110] «que no causen alteración de la vida regimental y de la ordenada convivencia» «Formular reclamaciones sin hacer uso de los cauces establecidos reglamentariamente.» «Cualquier otra acción u omisión que implique incumplimiento de los deberes y obligaciones del interno, produzca alteración en la vida regimental y en la ordenada convivencia y no esté comprendida en los supuestos de los artículos 108 y 109» -/
def Offence.grade : Offence → Grade
  | .riot | .assaultOnStaff | .assaultOnInmate | .graveActiveResistance | .escape | .damageOfHighValue
  | .theft | .falseNewsAgainstSecurity | .gravePublicIndecency => .verySerious
  | .graveInsultToStaff | .disobedience | .incitementWithoutFollowers | .insultOrMaltreatmentOfInmate | .damageOfLowValue
  -- drunkenness: only with grave disturbance, or on drink got or made in secret
  | .forbiddenObject | .forbiddenGambling | .falseNewsAgainstGoodOrder | .drugsOrDrunkenness => .serious
  | _ => .minor

/-! ## Sanctions and their limits -/

inductive SanctioningBody where
  /-- The collegiate body, now the *comisión disciplinaria*. -/
  | disciplinaryBoard
  | director
  deriving DecidableEq, Repr

/-- [LO:1979:1 art. 44] «Las sanciones disciplinarias serán impuestas por el correspondiente órgano colegiado» -/
def bodyByAct : Grade → SanctioningBody := fun _ => .disciplinaryBoard

/-- [RD:1996:190 art. 232] «La potestad disciplinaria se ejercerá por la Comisión Disciplinaria, sin perjuicio de las atribuciones del Director para la imposición de sanciones por faltas leves» [RD:1996:190 art. 251] «el Director dictará resolución, con el contenido expresado en el artículo 247, imponiendo, en su caso, la sanción que proceda» -/
def bodyByRegulation : Grade → SanctioningBody
  | .minor => .director
  | _ => .disciplinaryBoard

/-- FINDING: the organic act gives every disciplinary sanction to a collegiate body and leaves only its organisation to the regulation; the regulation lets the director alone punish minor infringements. -/
theorem director_against_the_act (g : Grade) : bodyByAct g ≠ bodyByRegulation g ↔ g = .minor := by cases g <;> decide

/-- Nothing else may be imposed. Units: days in the cell, weekends, half months without leave, half months with visits cut to the minimum, days without walks and common leisure (a month is taken as 30 days).
    [LO:1979:1 art. 42] «No podrán imponerse otras sanciones que» «Aislamiento en celda, que no podrá exceder de catorce días.» «Aislamiento de hasta siete fines de semana.» «Privación de permisos de salida por un tiempo que no podrá ser superior a dos meses.» «Limitación de las comunicaciones orales al mínimo de tiempo previsto reglamentariamente, durante un mes como máximo.» «Privación de paseos y actos recreativos comunes, en cuanto sea compatible con la salud física y mental, hasta un mes como máximo.» «Amonestación.» [RD:1981:1201 art. 111] «desde las dieciséis horas de sábado hasta las ocho del lunes siguiente» -/
inductive Sanction where
  | cell (days : Nat)
  | weekends (n : Nat)
  | noLeave (halfMonths : Nat)
  | fewerVisits (halfMonths : Nat)
  | noWalks (days : Nat)
  | warning
  deriving DecidableEq, Repr

/-- Longest measure of each kind under the act. -/
def Sanction.withinAct : Sanction → Bool
  | .cell d => decide (d ≤ 14)
  | .weekends n => decide (n ≤ 7)
  | .noLeave h => decide (h ≤ 4)
  | .fewerVisits h => decide (h ≤ 2)
  | .noWalks d => decide (d ≤ 30)
  | .warning => true

/-- A limit, raised by half of it on repetition (whole units, rounded down). [LO:1979:1 art. 42] «En los casos de repetición de la infracción, las sanciones podrán incrementarse en la mitad de su máximo.» [RD:1996:190 art. 235] «las sanciones podrán incrementarse en la mitad de su máximo» -/
def raised (repetition : Bool) (limit : Nat) : Nat := if repetition then limit + limit / 2 else limit

/-- `violent`: evident aggressiveness, or repeated and grave disturbance; without it there is no cell at all. A serious infringement never leads to weekends of isolation, a minor one to nothing but three days without walks or a warning. Reading adopted: the milder sanctions for "the other" serious infringements are open also where there was violence, since the cell is only possible then, not prescribed.
    [LO:1979:1 art. 42] «La sanción de aislamiento en celda solo será de aplicación en los casos en que se manifieste una evidente agresividad o violencia por parte del interno, o cuando éste reiterada y gravemente altere la normal convivencia en el centro.»
    [RD:1996:190 art. 233] «Sanción de aislamiento en celda de seis a catorce días de duración, siempre que se haya manifestado una evidente agresividad o violencia por parte del interno o cuando éste reiterada y gravemente altere la normal convivencia del Centro.» «Sanción de aislamiento de hasta siete fines de semana.» «Sanción de aislamiento en celda de lunes a viernes por tiempo igual o inferior a cinco días, siempre que concurran los requisitos de la letra a) del apartado anterior.» «Las restantes faltas graves se sancionarán con privación de permisos de salida por tiempo igual o inferior a dos meses, limitación de las comunicaciones orales al mínimo tiempo previsto reglamentariamente durante un mes como máximo o privación de paseos y actos recreativos comunes desde tres días hasta un mes como máximo.» «sólo podrán corregirse con privación de paseos y actos recreativos comunes de hasta tres días de duración y con amonestación» -/
def permitted (g : Grade) (violent repetition : Bool) : Sanction → Bool
  | .cell d => match g with
      | .verySerious => violent && decide (6 ≤ d) && decide (d ≤ raised repetition 14)
      | .serious => violent && decide (1 ≤ d) && decide (d ≤ raised repetition 5)
      | .minor => false
  | .weekends n => match g with
      | .verySerious => decide (1 ≤ n) && decide (n ≤ raised repetition 7)
      | _ => false
  | .noLeave h => match g with
      | .serious => decide (1 ≤ h) && decide (h ≤ raised repetition 4)
      | _ => false
  | .fewerVisits h => match g with
      | .serious => decide (1 ≤ h) && decide (h ≤ raised repetition 2)
      | _ => false
  | .noWalks d => match g with
      | .serious => decide (3 ≤ d) && decide (d ≤ raised repetition 30)
      | .minor => decide (1 ≤ d) && decide (d ≤ raised repetition 3)
      | .verySerious => false
  | .warning => decide (g = .minor)

/-- The regulation stays within the act. -/
theorem regulation_within_act (g : Grade) (v : Bool) (s : Sanction) (h : permitted g v false s = true) : s.withinAct = true := by
  cases s <;> cases g <;> simp [permitted, raised] at h <;> simp [Sanction.withinAct] <;> omega

/-- No cell without violence or grave and repeated disturbance, whatever the infringement. -/
theorem no_cell_without_violence (g : Grade) (r : Bool) (d : Nat) : permitted g false r (.cell d) = false := by
  cases g <;> simp [permitted]

/-- FINDING: for a very serious infringement without violence only weekends of isolation are left (the regulation lists nothing milder), while a serious one can cost two months without leave or a month without walks: the grades do not contain each other. -/
theorem very_serious_has_no_mild_sanction (r : Bool) (n : Nat) :
    permitted .verySerious false r (.noLeave n) = false ∧ permitted .verySerious false r (.noWalks n) = false ∧
    permitted .verySerious false r (.fewerVisits n) = false ∧ permitted .verySerious false r .warning = false := by
  simp [permitted]

/-- Repetition: an earlier final sanction for a serious or very serious infringement whose entry is not cancelled. Minor ones never count.
    [RD:1996:190 art. 235] «cuando al interno responsable de la falta disciplinaria se le hubiese impuesto con anterioridad otra u otras sanciones firmes por infracciones graves o muy graves y las correspondientes anotaciones en su expediente no hubiesen sido canceladas» -/
def repetition (earlier : List (Grade × Bool × Bool)) : Bool :=
  -- (grade, final, entry cancelled)
  earlier.any (fun e => decide (e.1 ≠ .minor) && e.2.1 && !e.2.2)

/-- Whom isolation can never reach. Illness only postpones it. Isolation is preceded by a report of the doctor.
    [LO:1979:1 art. 43] «No se aplicará esta sanción a las mujeres gestantes y las mujeres hasta seis meses después de la terminación del embarazo, a las madres lactantes y a las que tuvieran hijos consigo.» [RD:1996:190 art. 254] «No se aplicará esta sanción a las mujeres gestantes y a las mujeres hasta seis meses después de la terminación del embarazo» «Las sanciones de aislamiento se cumplirán con informe previo y reconocimiento del Médico del Establecimiento, quien vigilará diariamente al interno mientras permanezca en esa situación» «En los casos de enfermedad del sancionado se aplazará la efectividad de la sanción de aislamiento hasta que el interno sea dado de alta.» «disfrutará de dos horas diarias de paseo en solitario» «no podrá recibir paquetes del exterior ni adquirir productos del Economato, salvo los autorizados expresamente por el Director» -/
def isolationMayStart (pregnantOrSixMonthsAfter nursing childWithHer ill doctorsReport : Bool) : Bool :=
  !pregnantOrSixMonthsAfter && !nursing && !childWithHer && !ill && doctorsReport

/-! ### Several sanctions -/

/-- The gravest of the durations. -/
def longest (l : List Nat) : Nat := l.foldr max 0

/-- Days served when sanctions of the cell judged together follow each other: never more than three times the longest, nor than 42 in a row.
    [LO:1979:1 art. 42] «Al culpable de dos o más faltas se le impondrán las sanciones correspondientes a todas ellas para su cumplimiento simultáneo si fuera posible, y, no siéndolo, se cumplirán por orden de su respectiva gravedad, pero el máximo de su cumplimiento no podrá exceder nunca del triplo del tiempo correspondiente a la más grave, ni de cuarenta y dos días consecutivos en caso de aislamiento en celda.» [RD:1996:190 art. 236] «el máximo de cumplimiento no podrá exceder nunca del triplo del tiempo correspondiente a la sanción más grave, ni de cuarenta y dos días consecutivos en caso de aislamiento en celda» -/
def cellServed (l : List Nat) : Nat := min l.sum (min (3 * longest l) 42)

theorem cellServed_le (l : List Nat) : cellServed l ≤ 42 := by unfold cellServed; omega

private theorem longest_le (n : Nat) : ∀ l : List Nat, (∀ d ∈ l, d ≤ n) → longest l ≤ n
  | [], _ => Nat.zero_le _
  | a :: t, h => by
    have h1 := h a (by simp)
    have h2 := longest_le n t (fun d hd => h d (by simp [hd]))
    show max a (longest t) ≤ n
    omega

/-- The 42 days are three times fourteen: without repetition the triple alone decides, the second limit matters only for sanctions raised above fourteen days. -/
theorem triple_decides (l : List Nat) (h : ∀ d ∈ l, d ≤ 14) : cellServed l = min l.sum (3 * longest l) := by
  have := longest_le 14 l h
  unfold cellServed
  omega

/-- Four sanctions of five days: fifteen served, not twenty. Three raised to 21: 42, not 63. -/
theorem several_examples : cellServed [5, 5, 5, 5] = 15 ∧ cellServed [21, 21, 21] = 42 ∧ cellServed [14, 6] = 20 := by decide

/-- Approval of the supervising judge: above fourteen days of cell, by repetition or because several follow each other; then all of them.
    [LO:1979:1 art. 76] «Aprobar las sanciones de aislamiento en celda de duración superior a catorce días.» [RD:1996:190 art. 236] «Cuando en los supuestos de cumplimiento sucesivo de sanciones de aislamiento en celda, éstas superen, en su conjunto, los catorce días de aislamiento, deberán ser aprobadas todas ellas por el Juez de Vigilancia Penitenciaria» -/
def judgeMustApprove (l : List Nat) : Bool := decide (14 < l.sum)

/-- A single sanction needs the judge only when it was raised for repetition. -/
theorem single_needs_judge (g : Grade) (v r : Bool) (d : Nat) (h : permitted g v r (.cell d) = true) (j : judgeMustApprove [d] = true) :
    r = true ∧ g = .verySerious := by
  have j' : 14 < d := by simpa [judgeMustApprove] using of_decide_eq_true j
  cases g <;> cases r <;> simp [permitted, raised] at h ⊢ <;> omega

/-- One act that is two infringements, or one the means of the other: the gravest at its maximum, unless the separate sanctions together weigh less. A continued infringement: the gravest at its maximum, without that exception. In days of the same kind of sanction.
    [RD:1996:190 art. 236] «se aplicará, en su límite máximo, la sanción correspondiente a la falta más grave, salvo que la suma de las sanciones que procedan castigando independientemente las infracciones cometidas resulte de menor gravedad, en cuyo caso se aplicarán éstas» [RD:1996:190 art. 237] «se impondrá la sanción correspondiente a la infracción más grave en su límite máximo» -/
def sameAct (maximumOfGravest separateSum : Nat) (continued : Bool) : Nat :=
  if continued then maximumOfGravest else min maximumOfGravest separateSum

theorem sameAct_favours (m s : Nat) : sameAct m s false ≤ sameAct m s true := by simp [sameAct]; omega

/-! ## Enforcement and appeal -/

/-- Grave indiscipline: the first six letters of article 108. [RD:1981:1201 art. 124] «se consideran actos de indisciplina grave los comprendidos en cualquiera de los seis primeros supuestos del artículo 108 de este Reglamento» -/
def Offence.graveIndiscipline : Offence → Bool
  | .riot | .assaultOnStaff | .assaultOnInmate | .graveActiveResistance | .escape | .damageOfHighValue => true
  | _ => false

/-- Can the sanction be carried out before the judge has decided? Only for grave indiscipline that brooks no delay, and never a cell above fourteen days without approval; of several, up to fourteen days at once.
    [LO:1979:1 art. 44] «La interposición de recurso contra resoluciones sancionadoras suspenderá la efectividad de la sanción, salvo cuando por tratarse de un acto de indisciplina grave la corrección no pueda demorarse.»
    [RD:1996:190 art. 252] «Los acuerdos sancionadores no serán ejecutivos en tanto no haya sido resuelto el recurso interpuesto por el interno ante el Juez de Vigilancia o, en caso de que no se haya interpuesto, hasta que haya transcurrido el plazo para su impugnación.» «No obstante, conforme a lo establecido en el artículo 44.3 de la Ley Orgánica General Penitenciaria, cuando se trate de actos de indisciplina grave y la Comisión Disciplinaria estime que el cumplimiento de la sanción no puede demorarse, las sanciones impuestas serán inmediatamente ejecutadas, siempre que correspondan a los actos de indisciplina grave tipificados en las letras a), b), c), d), e) y f) del artículo 108»
    [RD:1996:190 art. 253] «Las sanciones de aislamiento en celda de duración superior a catorce días no serán en ningún caso ejecutivas hasta su aprobación por el Juez de Vigilancia.» «No obstante, en los supuestos previstos en el artículo 236.3, la Comisión Disciplinaria podrá acordar la ejecución inmediata de las sanciones de aislamiento en celda, cuya duración acumulada no supere los catorce días» «sin perjuicio de que todas las sanciones impuestas deban ser aprobadas por el Juez de Vigilancia» -/
def immediatelyEnforceable (o : Offence) (cannotWait : Bool) (cellDaysNow : Nat) : Bool :=
  o.graveIndiscipline && cannotWait && decide (cellDaysNow ≤ 14)

theorem immediate_only_very_serious (o : Offence) (c : Bool) (n : Nat) (h : immediatelyEnforceable o c n = true) : o.grade = .verySerious := by
  cases o <;> simp_all [immediatelyEnforceable, Offence.graveIndiscipline, Offence.grade]

/-- Theft in the cell block is very serious, yet its sanction waits for the judge. -/
theorem theft_waits (c : Bool) (n : Nat) : Offence.theft.grade = .verySerious ∧ immediatelyEnforceable .theft c n = false := by
  simp [Offence.grade, immediatelyEnforceable, Offence.graveIndiscipline]

/-- Who punishes. [RD:1996:190 art. 251] «Transcurrido dicho plazo, el Director dictará resolución» «Cuando el Director considere que existen elementos de juicio suficientes para calificar la infracción como falta leve, se tramitará el procedimiento abreviado, que deberá resolverse en el plazo máximo de un mes desde que se inició» [RD:1996:190 art. 232] «La potestad disciplinaria se ejercerá por la Comisión Disciplinaria, sin perjuicio de las atribuciones del Director para la imposición de sanciones por faltas leves» The instructor neither debates nor votes: [RD:1996:190 art. 246] «El Instructor del expediente no podrá participar en las deliberaciones de la Comisión Disciplinaria ni podrá tomar parte en las votaciones sobre los expedientes que haya instruido.» -/
inductive Body where
  | director | disciplinaryCommission
  deriving DecidableEq, Repr

def competent : Grade → Body
  | .minor => .director
  | _ => .disciplinaryCommission

/-- Nobody is punished unheard. [LO:1979:1 art. 44] «Ningún interno será sancionado sin ser previamente informado de la infracción que se le atribuya y sin que se le haya permitido presentar su defensa, verbal o escrita.» -/
def heard (toldOfCharge allowedDefence : Bool) : Bool := toldOfCharge && allowedDefence

/-- Three working days for the answer to the charges. [RD:1996:190 art. 242] «Indicación de que el interno dispone de tres días hábiles desde el momento de su recepción para presentar pliego de descargos por escrito o para comparecer ante el Instructor y alegar verbalmente» -/
def answerUntil (p : Place) (chargesReceived : Date) : Date := adminDaysExpiry p chargesReceived 3

/-- Appeal to the supervising judge: orally at once, or in writing within five working days. [RD:1996:190 art. 248] «verbalmente en el mismo acto de la notificación o por escrito dentro de los cinco días hábiles siguientes a la misma» -/
def appealUntil (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 5

/-- Last day of the decision: three months from the start, one month in the short proceeding for minor infringements. [RD:1996:190 art. 246] «El acuerdo deberá dictarse en el plazo máximo de tres meses desde la iniciación del procedimiento disciplinario.» -/
def decisionUntil (p : Place) (started : Date) (shortProceeding : Bool) : Date :=
  adminExpiry p started (.months (if shortProceeding then 1 else 3))

/-- The proceeding lapses only thirty days after that day, and not if the delay is the inmate's; it lapses at once on release. Reading adopted: the thirty days are working days, since the text does not call them calendar days.
    [RD:1996:190 art. 246] «Se entenderá caducado el procedimiento disciplinario y se procederá al archivo de las actuaciones, de oficio o a solicitud del interesado, cuando, una vez vencido el plazo señalado en este apartado para dictar resolución o, en el supuesto del procedimiento abreviado, el señalado en el artículo 251.1, ésta no se adoptase en el plazo de los treinta días siguientes, siempre que la demora no fuera imputable al interesado, así como cuando durante la tramitación se produzca la excarcelación por la libertad definitiva o provisional del presunto infractor.» -/
def lapsed (p : Place) (started : Date) (shortProceeding : Bool) (today : Date) (delayByInmate releasedMeanwhile : Bool) : Bool :=
  releasedMeanwhile || (!delayByInmate && decide (adminDaysExpiry p (decisionUntil p started shortProceeding) 30 < today))

theorem term_examples :
    answerUntil .plain ⟨2026, 11, 5⟩ = ⟨2026, 11, 10⟩ ∧ appealUntil .plain ⟨2026, 11, 5⟩ = ⟨2026, 11, 12⟩ ∧
    decisionUntil .plain ⟨2026, 8, 3⟩ false = ⟨2026, 11, 3⟩ ∧ decisionUntil .plain ⟨2026, 8, 3⟩ true = ⟨2026, 9, 3⟩ := by decide

/-- Sanctions can be made milder by the commission itself, but not where the judge had a hand in them. [RD:1996:190 art. 256] «La revocación o reducción de sanciones no podrá efectuarse sin autorización del Juez de Vigilancia cuando éste haya intervenido en su imposición, directamente o en vía de recurso.» [RD:1996:190 art. 255] «requerirá la autorización de éste» -/
def commissionMayReduce (judgeIntervened judgeAuthorises : Bool) : Bool := !judgeIntervened || judgeAuthorises

/-! ## Limitation and cancellation -/

/-- [RD:1996:190 art. 258] «Las faltas disciplinarias muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis meses, desde la fecha en que se hubiese cometido la infracción.» -/
def Grade.limitation : Grade → Span
  | .verySerious => .years 3 | .serious => .years 2 | .minor => .months 6

/-- Of the sanction, from the day after it is final. [RD:1996:190 art. 258] «Las sanciones impuestas por faltas muy graves y graves prescribirán en los mismos plazos señalados en el apartado 1 y las impuestas por faltas leves en el plazo de un año» -/
def Grade.sanctionLimitation : Grade → Span
  | .minor => .years 1 | g => g.limitation

/-- A sanction not served before release dies with it when the inmate comes back. [RD:1996:190 art. 259] «Cuando un interno reingrese en un Centro Penitenciario se declararán extinguidas automáticamente la sanción o sanciones que hubiesen sido impuestas en un ingreso anterior y que hubiesen quedado incumplidas total o parcialmente por la libertad provisional o definitiva del interno» -/
def unservedSanctionStands (releasedSinceImposed : Bool) : Bool := !releasedSinceImposed

/-- Months after the sanction was served at which its entry is cancelled. [RD:1996:190 art. 260] «Transcurso de seis meses para las faltas muy graves, tres meses para las graves y un mes para las leves, a contar desde el cumplimiento de la sanción.» -/
def Grade.cancellationMonths : Grade → Nat
  | .verySerious => 6 | .serious => 3 | .minor => 1

/-- A new serious or very serious infringement in that time bars the cancellation, a minor one does not. A reward can halve the time at most (not modelled).
    [RD:1996:190 art. 260] «Que durante dichos plazos no haya incurrido el interno en nueva falta disciplinaria muy grave o grave.» [RD:1996:190 art. 261] «Los plazos de cancelación podrán ser acortados hasta la mitad de su duración» -/
def cancelled (g : Grade) (served today : Date) (newInfringement : Option Grade) : Bool :=
  decide (served.addMonths g.cancellationMonths ≤ today) && match newInfringement with
    | some .serious | some .verySerious => false
    | _ => true

/-- A fight punished with ten days served on 1 May no longer raises a sanction after 1 November. -/
theorem cancellation_ends_repetition :
    cancelled .verySerious ⟨2026, 5, 1⟩ ⟨2026, 11, 1⟩ none = true ∧ repetition [(.verySerious, true, true)] = false ∧
    repetition [(.verySerious, true, false)] = true ∧ repetition [(.minor, true, false)] = false := by decide

/-! ## Visits, letters, telephone, parcels -/

/-- Least that house rules must allow. The numbers can be more generous, never less; in the third grade as many visits as work allows. Intimate and family visits are given on request; calls to those whose relatives live far off or cannot travel, or who have something important to tell: the director checks that.
    [RD:1996:190 art. 42] «de manera que tengan, como mínimo, dos comunicaciones a la semana, y cuantas permita el horario de trabajo los penados clasificados en tercer grado» «una comunicación de veinte minutos de duración como mínimo, no pudiendo comunicar más de cuatro personas simultáneamente con el mismo interno»
    [RD:1996:190 art. 45] «se concederá una comunicación íntima al mes como mínimo, cuya duración no será superior a tres horas ni inferior a una, salvo que razones de orden o de seguridad del establecimiento lo impidan» «se concederá, una vez al mes como mínimo, una comunicación con sus familiares y allegados, que se celebrará en locales adecuados y cuya duración no será superior a tres horas ni inferior a una»
    [RD:1996:190 art. 47] «Cuando los familiares residan en localidades alejadas o no puedan desplazarse para visitar al interno.» «Cuando el interno haya de comunicar algún asunto importante a sus familiares, al Abogado defensor o a otras personas.» «garantizando una frecuencia mínima de cinco llamadas por semana; su duración vendrá determinada en las normas de régimen interior del centro penitenciario, no siendo inferior a cinco minutos» «El importe de la llamada será satisfecho por el interno, salvo cuando se trate de la comunicación prevista en el artículo 41.3 de este reglamento.» «Salvo casos excepcionales, libremente apreciados por el Director del establecimiento, no se permitirán llamadas desde el exterior a los internos.»
    [RD:1996:190 art. 50] «El número de paquetes que pueden recibir los internos es de dos al mes, salvo en los Establecimientos o departamentos de régimen cerrado, que será de uno al mes. El peso de cada paquete no excederá de cinco kilogramos» -/
structure HouseRules where
  visitsPerWeek : Nat
  minutesPerVisit : Nat
  personsAtOnce : Nat
  intimatePerMonth : Nat
  intimateHours : Nat
  familyPerMonth : Nat
  familyHours : Nat
  callsPerWeek : Nat
  minutesPerCall : Nat
  parcelsPerMonth : Nat
  closedRegime : Bool
  deriving DecidableEq, Repr

def HouseRules.lawful (h : HouseRules) : Bool :=
  decide (2 ≤ h.visitsPerWeek) && decide (20 ≤ h.minutesPerVisit) && decide (h.personsAtOnce ≤ 4)
    && decide (1 ≤ h.intimatePerMonth) && decide (1 ≤ h.intimateHours) && decide (h.intimateHours ≤ 3)
    && decide (1 ≤ h.familyPerMonth) && decide (1 ≤ h.familyHours) && decide (h.familyHours ≤ 3)
    && decide (5 ≤ h.callsPerWeek) && decide (5 ≤ h.minutesPerCall)
    && decide (h.parcelsPerMonth = if h.closedRegime then 1 else 2)

theorem house_rules_examples :
    HouseRules.lawful ⟨2, 20, 4, 1, 1, 1, 1, 5, 5, 2, false⟩ = true ∧
    HouseRules.lawful ⟨2, 20, 4, 1, 1, 1, 1, 4, 5, 2, false⟩ = false ∧
    HouseRules.lawful ⟨2, 20, 4, 1, 1, 1, 1, 5, 5, 2, true⟩ = false := by decide

/-- Visits of living together: only partner and children up to ten, six hours at most. [RD:1996:190 art. 45] «visitas de convivencia a los internos con su cónyuge o persona ligada por semejante relación de afectividad e hijos que no superen los diez años de edad» «su duración máxima será de seis horas» Rooms for them are for inmates without leave: «de aquellos internos que no disfruten de permisos ordinarios de salida» [LO:1979:1 art. 53] «aquellos internos que no puedan obtener permisos de salida» -/
def cohabitationVisitLawful (partnerOrChild : Bool) (childAge : Option Nat) (hours : Nat) : Bool :=
  partnerOrChild && decide (hours ≤ 6) && (match childAge with | some a => decide (a ≤ 10) | none => true)

inductive Correspondent where
  | familyOrFriend
  /-- Inmate of another prison. -/
  | otherInmate
  /-- Lawyer called by the inmate for something other than the criminal case, without leave of the court or supervising judge; with it he has the conditions of the defence lawyer. -/
  | otherLawyer
  /-- Also the lawyer expressly called on a criminal matter before he is in the case. -/
  | defenceLawyerOrProcurator
  | ombudsmanJudgeOrProsecutor
  deriving DecidableEq, Repr

structure Interception where
  reasonedOrderOfDirector : Bool
  /-- Reported to the supervising judge, or for a remand prisoner to the court he depends on. -/
  reportedToJudge : Bool
  courtOrder : Bool
  terrorismCase : Bool
  deriving DecidableEq, Repr

/-- May talks or letters be intercepted or suspended? `none`: with a court order outside terrorism the act and the regulation differ (see the finding below); for the ombudsman, judges and prosecutors only the administration is shut out, and on an order of a court the regulation is silent; so it is, but for judicial isolation, on a court order for the letters of others.
    [LO:1979:1 art. 51] «no podrán ser suspendidas o intervenidas salvo por orden de la autoridad judicial y en los supuestos de terrorismo» «Las comunicaciones orales y escritas previstas en este artículo podrán ser suspendidas o intervenidas motivadamente por el Director del establecimiento, dando cuenta a la autoridad judicial competente.» «salvo en los casos de incomunicación judicial»
    [RD:1996:190 art. 43] «lo acordará así en resolución motivada, que se notificará al interno, dando cuenta al Juez de Vigilancia en el caso de penados o a la autoridad judicial de la que dependa si se trata de detenidos o presos»
    [RD:1996:190 art. 46] «Las comunicaciones escritas entre los internos y su Abogado defensor o Procurador sólo podrán ser intervenidas por orden de la autoridad judicial.» «dicha correspondencia se podrá intervenir, salvo cuando haya constancia expresa en el expediente del interno de que dicha persona es su Abogado o Procurador» «La correspondencia entre los internos de distintos centros penitenciarios podrá ser intervenida mediante resolución motivada del Director»
    [RD:1996:190 art. 48] «no podrán ser suspendidas o intervenidas, en ningún caso, por decisión administrativa» «se ajustarán a las normas generales del artículo 41» «la comunicación se concederá en las condiciones prescritas en los anteriores apartados de este artículo»
    [RD:1996:190 art. 49] «no podrán ser suspendidas, ni ser objeto de intervención o restricción administrativa de ningún tipo» -/
def interceptionLawful (c : Correspondent) (i : Interception) : Option Bool :=
  match c with
  | .familyOrFriend | .otherInmate | .otherLawyer =>
      if i.reasonedOrderOfDirector && i.reportedToJudge then some true else if i.courtOrder then none else some false
  | .defenceLawyerOrProcurator => if !i.courtOrder then some false else if i.terrorismCase then some true else none
  | .ombudsmanJudgeOrProsecutor => if i.courtOrder then none else some false

/-- No order of the prison ever opens the talks with the defence lawyer. -/
theorem director_never_reaches_defence (d r t : Bool) : interceptionLawful .defenceLawyerOrProcurator ⟨d, r, false, t⟩ = some false := rfl

/-- Nor the letters to the ombudsman, the courts and the prosecutors. -/
theorem director_never_reaches_ombudsman (d r t : Bool) : interceptionLawful .ombudsmanJudgeOrProsecutor ⟨d, r, false, t⟩ = some false := rfl

/-- FINDING: the act joins court order and terrorism by "and", the regulation is content with a court order; and paragraph 5 of the same article of the act lets the director intercept all communications the article provides for, those with the lawyer included by its words. The regulation excludes the director; for a court order in an ordinary case the texts do not agree. The words: [LO:1979:1 art. 51] «salvo por orden de la autoridad judicial y en los supuestos de terrorismo» [RD:1996:190 art. 48] «La suspensión o la intervención de estas comunicaciones sólo podrá realizarse previa orden expresa de la autoridad judicial.» -/
theorem court_order_outside_terrorism : interceptionLawful .defenceLawyerOrProcurator ⟨false, true, true, false⟩ = none := rfl

/-! ## Leave -/

inductive Status where
  | firstDegree | secondDegree | thirdDegree | remand
  deriving DecidableEq, Repr

/-- Days of ordinary leave a year; none in the first degree. [LO:1979:1 art. 47] «Igualmente se podrán conceder permisos de salida hasta de siete días como preparación para la vida en libertad, previo informe del equipo técnico, hasta un total de treinta y seis o cuarenta y ocho días por año a los condenados de segundo y tercer grado, respectivamente, siempre que hayan extinguido la cuarta parte de la condena y no observen mala conducta.» For remand prisoners the text names no number: `none`. -/
def Status.yearlyDays : Status → Option Nat
  | .firstDegree => some 0 | .secondDegree => some 36 | .thirdDegree => some 48 | .remand => none

structure LeaveRequest where
  status : Status
  days : Nat
  /-- Ordinary leave already granted this year; weekends of the open regime, planned outings and extraordinary leave do not count. -/
  usedThisYear : Nat
  sentenceDays : Nat
  servedDays : Nat
  badConduct : Bool
  /-- The report of the team was given; it is mandatory, the text does not ask that it be favourable. -/
  technicalReport : Bool
  deriving DecidableEq, Repr

/-- Whether ordinary leave can be granted at all; it is no right, the board still decides. Remand prisoners have leave only with the court's approval; the quarter of a sentence has no sense for them: `none`.
    [RD:1996:190 art. 154] «Se podrán conceder, previo informe preceptivo del Equipo Técnico, permisos de salida ordinarios de hasta siete días de duración como preparación para la vida en libertad, hasta un total de treinta y seis o cuarenta y ocho días por año a los condenados clasificados en segundo o tercer grado respectivamente, siempre que hayan extinguido la cuarta parte de la condena o condenas y no observen mala conducta.» «Dentro de los indicados límites no se computarán las salidas de fin de semana propias del régimen abierto ni las salidas programadas» [LO:1979:1 art. 48] «con la aprobación, en cada caso, de la autoridad judicial correspondiente» -/
def LeaveRequest.possible (r : LeaveRequest) : Option Bool :=
  r.status.yearlyDays.map fun y =>
    decide (1 ≤ r.days) && decide (r.days ≤ 7) && decide (r.usedThisYear + r.days ≤ y)
      && decide (r.sentenceDays ≤ 4 * r.servedDays) && !r.badConduct && r.technicalReport

/-- As a general rule half of the days in each calendar half-year. [RD:1996:190 art. 154] «se distribuirán, como regla general, en los dos semestres naturales de cada año, concediendo en cada uno de ellos hasta dieciocho y veinticuatro días, respectivamente» -/
def Status.halfYearDays (s : Status) : Option Nat := s.yearlyDays.map (· / 2)

theorem first_degree_no_ordinary_leave (r : LeaveRequest) (h : r.status = .firstDegree) : r.possible = some false := by
  simp only [LeaveRequest.possible, h, Status.yearlyDays, Option.map_some, Option.some.injEq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Extraordinary leave: death or grave illness of someone close, birth, like weighty reasons; for every degree, up to the same seven days, and not where an ordinary leave would do.
    [LO:1979:1 art. 47] «con las medidas de seguridad adecuadas, se concederán permisos de salida, salvo que concurran circunstancias excepcionales»
    [RD:1996:190 art. 155] «así como por importantes y comprobados motivos de análoga naturaleza, se concederán, con las medidas de seguridad adecuadas en su caso, permisos de salida extraordinarios, salvo que concurran circunstancias excepcionales que lo impidan» «no podrá exceder del límite fijado en el artículo anterior para los permisos ordinarios» [RD:1996:190 art. 158] «En ningún caso se concederá un permiso extraordinario cuando el supuesto de hecho o las circunstancias concurrentes permitan su tramitación como permiso ordinario.» -/
def extraordinaryLeaveDue (listedReason exceptionalObstacle ordinaryPossible : Bool) (days : Nat) : Bool :=
  listedReason && !exceptionalObstacle && !ordinaryPossible && decide (days ≤ 7)

inductive Authority where
  | supervisingJudge | centralOffice | courtOfTheCase
  deriving DecidableEq, Repr

/-- Who authorises the leave that the board proposes; `none` where there is no such leave. In urgent cases the director can authorise an extraordinary leave.
    [LO:1979:1 art. 76] «Autorizar los permisos de salida cuya duración sea superior a dos días, excepto de los clasificados en tercer grado.»
    [RD:1996:190 art. 161] «al Juez de Vigilancia o al Centro Directivo, según se trate de internos clasificados en segundo o tercer grado de tratamiento, respectivamente, para la autorización correspondiente» «Los permisos ordinarios a penados de hasta dos días de duración serán autorizados por el Centro Directivo.» «Cuando se trate de internos preventivos será necesaria, en todo caso, la autorización expresa de la Autoridad judicial a cuya disposición se encuentre el interno.» «En los supuestos de urgencia, el permiso extraordinario podrá ser autorizado por el Director del Establecimiento, previa consulta al Centro Directivo si hubiere lugar a ello, y sin perjuicio de comunicar a la Junta de Tratamiento la autorización concedida»
    [RD:1996:190 art. 155] «Cuando se trate de internos clasificados en primer grado será necesaria la autorización expresa del Juez de Vigilancia.» [RD:1996:190 art. 159] «previa aprobación, en cada caso, de la Autoridad judicial correspondiente» -/
def leaveAuthority (s : Status) (ordinary : Bool) (days : Nat) : Option Authority :=
  match s, ordinary with
  | .remand, _ => some .courtOfTheCase
  | .firstDegree, true => none
  | .firstDegree, false => some .supervisingJudge
  | .secondDegree, true => some (if days ≤ 2 then .centralOffice else .supervisingJudge)
  | .secondDegree, false => some .supervisingJudge
  | .thirdDegree, _ => some .centralOffice

/-- The regulation keeps the rule of the act: above two days a judge, save in the third degree. -/
theorem above_two_days_a_judge (s : Status) (o : Bool) (d : Nat) (h : 2 < d) (h3 : s ≠ .thirdDegree) :
    leaveAuthority s o d ≠ some .centralOffice := by
  have : ¬ d ≤ 2 := by omega
  cases s <;> cases o <;> simp_all [leaveAuthority]

theorem leave_examples :
    LeaveRequest.possible ⟨.secondDegree, 6, 30, 1460, 365, false, true⟩ = some true ∧
    LeaveRequest.possible ⟨.secondDegree, 7, 30, 1460, 365, false, true⟩ = some false ∧
    LeaveRequest.possible ⟨.secondDegree, 6, 0, 1460, 364, false, true⟩ = some false ∧
    LeaveRequest.possible ⟨.thirdDegree, 8, 0, 1460, 900, false, true⟩ = some false := by decide

/-! ## Classification -/

/-- [RD:1996:190 art. 101] «La clasificación en segundo grado implica la aplicación de las normas correspondientes al régimen ordinario de los Establecimientos.» «El tercer grado determina la aplicación del régimen abierto en cualquiera de sus modalidades.» «El primer grado determina la aplicación de las normas del régimen cerrado.» -/
inductive Regime where
  | closed | ordinary | openRegime
  deriving DecidableEq, Repr

def Status.regime : Status → Option Regime
  | .firstDegree => some .closed | .secondDegree => some .ordinary | .thirdDegree => some .openRegime | .remand => none

/-- Proposal within two months of the arrival of the judgment; decision within two months of the proposal, which the central office can lengthen by two.
    [RD:1996:190 art. 103] «en el plazo máximo de dos meses desde la recepción en el Establecimiento del testimonio de la sentencia» «en el plazo máximo de dos meses desde su recepción» «podrá ampliar el plazo para dictar la resolución de clasificación inicial hasta un máximo de dos meses más» -/
def proposalUntil (p : Place) (judgmentReceived : Date) : Date := adminExpiry p judgmentReceived (.months 2)
def classificationUntil (p : Place) (proposalReceived : Date) (extended : Bool) : Date :=
  adminExpiry p proposalReceived (.months (if extended then 4 else 2))

/-- Sentences up to a year: a unanimous board decides itself, except for the first degree. [RD:1996:190 art. 103] «Cuando se trate de penados con condenas de hasta un año, la propuesta de clasificación inicial formulada por la Junta de Tratamiento, adoptada por acuerdo unánime de sus miembros, tendrá la consideración de resolución de clasificación inicial a todos los efectos, salvo cuando se haya propuesto la clasificación en primer grado de tratamiento, en cuyo caso la resolución corresponderá al Centro Directivo.» -/
def boardDecides (sentenceMonths : Nat) (unanimous : Bool) (proposed : Status) : Bool :=
  decide (sentenceMonths ≤ 12) && unanimous && (proposed == .secondDegree || proposed == .thirdDegree)

/-- A new study every six months at the latest; closed regime of remand prisoners reviewed within three.
    [LO:1979:1 art. 65] «Cada seis meses como máximo, los internos deberán ser estudiados individualmente para reconsiderar su anterior clasificación» [RD:1996:190 art. 105] «Cada seis meses como máximo» [RD:1996:190 art. 98] «no podrá demorarse más de tres meses, previa emisión de los preceptivos informes» -/
def reviewUntil (last : Date) (s : Status) : Option Date :=
  match s with
  | .remand => none
  | _ => some (last.addMonths 6)
def closedRemandReviewUntil (decided : Date) : Date := decided.addMonths 3

/-- The third degree needs, besides the terms of the Penal Code, that civil liability from the crime is met or that real effort to meet it is found; a higher degree is not withheld from who has earned it, and no degree has to be passed first.
    [LO:1979:1 art. 72] «La clasificación o progresión al tercer grado de tratamiento requerirá, además de los requisitos previstos por el Código Penal, que el penado haya satisfecho la responsabilidad civil derivada del delito, considerando a tales efectos la conducta efectivamente observada en orden a restituir lo sustraído, reparar el daño e indemnizar los perjuicios materiales y morales» «podrá ser situado inicialmente en grado superior, salvo el de libertad condicional, sin tener que pasar necesariamente por los que le preceden» «En ningún caso se mantendrá a un interno en un grado inferior cuando por la evolución de su tratamiento se haga merecedor a su progresión.»
    Whoever was condemned for terrorism, or for a crime committed within a criminal organisation, must besides have left its aims and means and have worked with the authorities: «requerirá, además de los requisitos previstos por el Código Penal y la satisfacción de la responsabilidad civil con sus rentas y patrimonio presentes y futuros en los términos del apartado anterior, que muestren signos inequívocos de haber abandonado los fines y los medios terroristas, y además hayan colaborado activamente con las autoridades»
    `leftAndCooperated`: `none` for every other crime. -/
def thirdDegreePossible (penalCodeTermsMet civilLiabilityMet : Finding) (leftAndCooperated : Option Finding) : Finding :=
  match penalCodeTermsMet, civilLiabilityMet, leftAndCooperated.getD .established with
  | .denied, _, _ | _, .denied, _ | _, _, .denied => .denied
  | .established, .established, .established => .established
  | _, _, _ => .unassessed

/-- One condemned within a criminal organisation who paid everything but did not cooperate stays out of the third degree. -/
theorem paying_is_not_enough (p c : Finding) : thirdDegreePossible p c (some .denied) = .denied := by cases p <;> cases c <;> rfl

/-- Hours within which the supervising judge is told that someone is moved to closed regime, convict or remand prisoner. The remand prisoner is told within 24 hours, the convict within the same 72.
    [RD:1996:190 art. 95] «De este acuerdo se dará conocimiento al Juez de Vigilancia Penitenciaria dentro de las setenta y dos horas siguientes a su adopción.» «En el mismo plazo, se notificará al penado dicha resolución» [RD:1996:190 art. 97] «dentro de las veinticuatro horas siguientes a su adopción» «dentro de las setenta y dos horas siguientes a su adopción, se dará conocimiento al Juez de Vigilancia» «sin perjuicio de su ejecución inmediata» -/
def closedRegimeHours (remand : Bool) : Nat × Nat := (72, if remand then 24 else 72)

/-- The prosecutor hears of every third degree within three working days. [RD:1996:190 art. 107] «dentro de los tres días hábiles siguientes a la fecha de su adopción» -/
def prosecutorToldUntil (p : Place) (decided : Date) : Date := adminDaysExpiry p decided 3

theorem classification_example :
    proposalUntil .plain ⟨2026, 3, 10⟩ = ⟨2026, 5, 11⟩ ∧ classificationUntil .plain ⟨2026, 5, 11⟩ true = ⟨2026, 9, 11⟩ ∧
    boardDecides 12 true .thirdDegree = true ∧ boardDecides 12 true .firstDegree = false := by decide

end SpanishLaw.Public.Prisons
