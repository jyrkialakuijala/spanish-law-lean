import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Dissolution, liability of directors for debts, liquidation

Causes of dissolution of capital companies, what the directors must do and when they answer for the debts, reactivation, and the distribution of what is left.

COVERS RDLEG:2010:1 360-400
LEFT OUT RDLEG:2010:1 362, 369, 371, 372, 373, 382: finding of the cause, publication, company in liquidation, insolvency, acts of the Government
LEFT OUT RDLEG:2010:1 374, 375, 377, 378, 379, 381, 384, 386, 387: office, vacancies, powers, controllers and bookkeeping of the liquidators
LEFT OUT RDLEG:2010:1 380: removal of liquidators named in the statutes or by an authority
LEFT OUT RDLEG:2010:1 389: procedure; its last paragraph speaks of the removal of the auditor where the liquidators are meant
LEFT OUT RDLEG:2010:1 395, 396, 400: deed of extinction, register, acts after it
-/

namespace SpanishLaw.Business.Dissolution

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Causes -/

/-- State of a company as the balance sheet shows it. -/
structure State where
  kind : Kind
  capital : NatCents
  netAssets : Int
  /-- Losses that a special law leaves out of the count, zero if none (`pandemicLossesLeftOut`). -/
  lossesLeftOut : NatCents
  /-- *Empresa emergente* in the first three years since its formation. -/
  youngStartUp : Bool
  /-- No activity in the purpose of the company for more than a year. -/
  idleOverAYear : Bool
  purposeAchieved : Bool
  purposeImpossible : Finding
  organsParalysed : Finding
  /-- Filing for insolvency is called for. -/
  insolvencyDue : Bool
  /-- Capital fell below the minimum otherwise than by obeying a law. -/
  belowMinimum : Bool
  /-- Shares without vote have been above one half of the paid-up capital for two years. -/
  nonVotingExcess : Bool
  /-- Partnership by shares: all unlimited partners died, left, became incapable or went into insolvency liquidation, and six months passed without a new one or a transformation. -/
  noUnlimitedPartner : Bool
  statutoryCause : Bool

/-- Losses that dissolve. [RDLEG:2010:1 art. 363] «Por pérdidas que dejen reducido el patrimonio neto a una cantidad inferior a la mitad del capital social, a no ser que éste se aumente o se reduzca en la medida suficiente, y siempre que no sea procedente solicitar la declaración de concurso.»
    [RDL:2026:7 art. 30] «no se tomarán en consideración las pérdidas de los ejercicios 2020 y 2021 hasta el cierre del ejercicio que se inicie en el año 2026»
    [RDL:2025:1 art. 2] «Aquellas sociedades mercantiles que se hayan visto afectadas por pérdidas derivadas de los efectos causados por la DANA» «no incluirán el importe de las mismas a efectos del cálculo de la causa de disolución por pérdidas» «hasta el cierre del ejercicio que se inicie en el año 2026»
    [L:2022:28 art. 13] «Las empresas emergentes no incurrirán en causa de disolución por pérdidas que dejen reducido el patrimonio neto a una cantidad inferior a la mitad del capital social, siempre que no sea procedente solicitar la declaración de concurso, hasta que no hayan transcurrido tres años desde su constitución.» -/
def State.lossCause (s : State) : Bool := decide (2 * (s.netAssets + s.lossesLeftOut) < s.capital) && !s.insolvencyDue && !s.youngStartUp

/-- Whether the losses of 2020 and 2021 are still left out in a balance of the day given. Reading adopted: also in the balance at the close itself, since the result of 2026 is judged without them.
    [RDL:2026:7 art. 30] «Si, excluidas las pérdidas de los años 2020 y 2021 en los términos señalados en el párrafo anterior, en el resultado del ejercicio 2022, 2023, 2024, 2025 o 2026 se apreciaran pérdidas» -/
def pandemicLossesLeftOut (balance closeOfYearBegunIn2026 : Date) : Bool := decide (balance ≤ closeOfYearBegunIn2026)

/-- [RDLEG:2010:1 art. 363] «un período de inactividad superior a un año» -/
def idleOverAYear (lastActivity today : Date) : Bool := decide (civilExpiry lastActivity (.years 1) < today)

/-- [RDLEG:2010:1 art. 363] «Por el cese en el ejercicio de la actividad o actividades que constituyan el objeto social. En particular, se entenderá que se ha producido el cese tras un período de inactividad superior a un año. b) Por la conclusión de la empresa que constituya su objeto. c) Por la imposibilidad manifiesta de conseguir el fin social. d) Por la paralización de los órganos sociales
    de modo que resulte imposible su funcionamiento.» «f) Por reducción del capital social por debajo del mínimo legal, que no sea consecuencia del cumplimiento de una ley.» «h) Por cualquier otra causa establecida en los estatutos.»
    «La sociedad comanditaria por acciones deberá disolverse también por fallecimiento, cese, incapacidad o apertura de la fase de liquidación en el concurso de acreedores de todos los socios colectivos, salvo que en el plazo de seis meses y mediante modificación de los estatutos se incorpore algún socio colectivo o se acuerde la transformación de la sociedad en otro tipo social.»
    A shorter stop of the activity can be a cause too, if it is shown to be final; here only the presumption. -/
def State.certainCause (s : State) : Bool :=
  s.lossCause || s.idleOverAYear || (decide (s.kind = .partnershipByShares) && s.noUnlimitedPartner) || s.purposeAchieved || s.belowMinimum || s.nonVotingExcess || s.statutoryCause ||
    decide (s.purposeImpossible = .established) || decide (s.organsParalysed = .established)

/-- Increase of capital, reduction or fresh equity that ends the cause of losses: net assets reach one half of the new capital. -/
def lossCured (newCapital : NatCents) (netAssets : Int) : Bool := decide ((newCapital : Int) ≤ 2 * netAssets)

/-- Smallest contribution without increase of capital that cures. -/
def freshEquityNeeded (capital : NatCents) (netAssets : Int) : Nat := (((capital : Int) + 1) / 2 - netAssets).toNat

theorem fresh_equity_cures (c : NatCents) (n : Int) : lossCured c (n + freshEquityNeeded c n) = true := by
  unfold lossCured freshEquityNeeded NatCents at *; simp only [decide_eq_true_eq]; omega

/-- Reducing the capital alone cures as long as the net assets are positive; with negative net assets no reduction of an S.L. to the minimum does. -/
theorem reduction_cures (n : Int) (h : 0 < n) : lossCured (2 * n.toNat) n = true := by
  unfold lossCured NatCents; simp only [decide_eq_true_eq]; omega

theorem negative_assets_need_money (c : NatCents) (n : Int) (h : n < 0) : lossCured c n = false := by
  unfold lossCured NatCents at *; simp only [decide_eq_false_iff_not]; omega

/-- An S.L. with a capital of 3 000 euros is in the cause of losses below 1 500 euros, one with a single euro only below half a euro: little capital postpones the duty. -/
theorem small_capital_postpones :
    let s : State := ⟨.limited, euros 3000, euros 1499, 0, false, false, false, .denied, .denied, false, false, false, false, false⟩
    s.lossCause = true ∧ { s with netAssets := euros 1500 }.lossCause = false ∧ { s with capital := euros 1 }.lossCause = false ∧
    { s with insolvencyDue := true }.lossCause = false ∧ { s with lossesLeftOut := euros 1 }.lossCause = false ∧ { s with youngStartUp := true }.lossCause = false := by decide

/-- Dissolution without any resolution. [RDLEG:2010:1 art. 360] «Por el transcurso del término de duración fijado en los estatutos, a no ser que con anterioridad hubiera sido expresamente prorrogada e inscrita la prórroga en el Registro Mercantil.» «Por el transcurso de un año desde la adopción del acuerdo de reducción del capital social por debajo del mínimo legal como consecuencia del
    cumplimiento de una ley»
    [RDLEG:2010:1 art. 361] «La declaración de concurso de la sociedad de capital no constituirá, por sí sola, causa de disolución.» «La apertura de la fase de liquidación en el concurso de acreedores producirá la disolución de pleno derecho de la sociedad.» -/
inductive Automatic where
  | termOver (ends : Date) (extensionRegistered : Option Date)
  | belowMinimumByLaw (resolved : Date) (curedOrRegistered : Bool)
  | insolvencyDeclared
  | insolvencyLiquidation
  deriving DecidableEq, Repr

def Automatic.dissolved (a : Automatic) (today : Date) : Bool :=
  match a with
  | .termOver ends ext => decide (ends < today) && (match ext with | none => true | some r => decide (ends < r))
  | .belowMinimumByLaw d cured => decide (civilExpiry d (.years 1) < today) && !cured
  | .insolvencyDeclared => false
  | .insolvencyLiquidation => true

/-- An extension resolved in time but registered a day late does not save the company, and it cannot be reactivated either (art. 370). -/
theorem extension_registered_late :
    (Automatic.termOver ⟨2026, 12, 31⟩ (some ⟨2027, 1, 1⟩)).dissolved ⟨2027, 1, 2⟩ = true ∧ (Automatic.termOver ⟨2026, 12, 31⟩ (some ⟨2026, 12, 31⟩)).dissolved ⟨2027, 1, 2⟩ = false := by decide

/-- Majority for the resolution to dissolve. [RDLEG:2010:1 art. 364] «requerirá acuerdo de la junta general adoptado con la mayoría ordinaria establecida para las sociedades de responsabilidad limitada en el artículo 198, y con el quórum de constitución y las mayorías establecidas para las sociedades anónimas en los artículos 193 y 201»
    [RDLEG:2010:1 art. 368] «La sociedad de capital podrá disolverse por mero acuerdo de la junta general adoptado con los requisitos establecidos para la modificación de los estatutos.» -/
inductive Majority where
  | ordinary
  | ofAmendment
  deriving DecidableEq, Repr

def dissolutionMajority (causeExists : Bool) : Majority := if causeExists then .ordinary else .ofAmendment

/-! ## What directors must do, and their liability -/

inductive MeetingOutcome where
  /-- The company is dissolved or the cause removed. -/
  | solved
  /-- The meeting was not held or had no quorum. -/
  | notConstituted
  /-- It voted against the dissolution. -/
  | against
  /-- It was held and nothing was adopted, for instance because the votes were equal. -/
  | nothingAdopted
  deriving DecidableEq, Repr

/-- Facts around a cause of dissolution, seen by one director. -/
structure Timeline where
  cause : Date
  /-- Day on which the director accepted the office. -/
  accepted : Date
  /-- Appointed at the meeting that was to decide on the dissolution, or after it. -/
  appointedAtOrAfterMeeting : Bool
  /-- Day on which the meeting was called for the dissolution or the cure. -/
  called : Option Date
  /-- Day for which it was called, and what came of it. -/
  meeting : Option (Date × MeetingOutcome)
  /-- Request to the court to dissolve the company. -/
  courtRequest : Option Date
  insolvencyFiled : Option Date
  /-- Notice to the court of negotiations with the creditors for a restructuring plan, and the day on which it ceased to have effects without a plan that removes the cause. -/
  negotiations : Option (Date × Option Date)

/-- Last day for the call. [RDLEG:2010:1 art. 365] «Cuando concurra causa legal o estatutaria, los administradores deberán convocar la junta general en el plazo de dos meses para que adopte el acuerdo de disolución. Cualquier socio podrá solicitar de los administradores la convocatoria si, a su juicio, concurriera causa de disolución.»
    [RDLEG:2010:1 art. 367] «a contar desde el acaecimiento de una causa legal o estatutaria de disolución o, en caso de nombramiento posterior, a contar desde la fecha de la aceptación del cargo» -/
def Timeline.callBy (t : Timeline) : Date := civilExpiry (Date.max t.cause t.accepted) (.months 2)

def doneBy (d : Option Date) (limit : Date) : Bool := match d with | none => false | some x => decide (x ≤ limit)

/-- Whether the outcome obliges the directors to go to court. [RDLEG:2010:1 art. 366] «Los administradores están obligados a solicitar la disolución judicial de la sociedad cuando el acuerdo social fuese contrario a la disolución o no pudiera ser logrado. La solicitud habrá de formularse en el plazo de dos meses a contar desde la fecha prevista para la celebración de la junta, cuando ésta no se haya
    constituido, o desde el día de la junta, cuando el acuerdo hubiera sido contrario a la disolución o no se hubiera adoptado.» -/
def MeetingOutcome.dutyToGoToCourt : MeetingOutcome → Bool
  | .solved => false
  | _ => true

/-- Whether anybody with an interest may ask the court to dissolve the company. [RDLEG:2010:1 art. 366] «Si la junta no fuera convocada, no se celebrara, o no adoptara alguno de los acuerdos previstos en el artículo anterior, cualquier interesado podrá instar la disolución de la sociedad ante el juez de lo mercantil del domicilio social.» -/
def interestedMayGoToCourt (causeExists called held dissolvedOrCured : Bool) : Bool := causeExists && !(called && held && dissolvedOrCured)

/-- Whether the omission to go to court is among the breaches for which art. 367 makes directors liable. [RDLEG:2010:1 art. 367] «así como los que no soliciten la disolución judicial en el plazo de dos meses a contar desde la fecha prevista para la celebración de la junta, cuando esta no se haya constituido, o desde el día de la junta, cuando el acuerdo hubiera sido contrario a la disolución» -/
def MeetingOutcome.liabilityNamed : MeetingOutcome → Bool
  | .notConstituted | .against => true
  | .solved | .nothingAdopted => false

/-- FINDING: when the meeting is held and no resolution is reached, for example with two members of equal votes, art. 366 obliges the directors to go to court but art. 367 does not name the case among those that make them liable for the debts, unlike a vote against and a meeting without quorum. -/
theorem deadlock_not_named (o : MeetingOutcome) : (o.dutyToGoToCourt = true ∧ o.liabilityNamed = false) ↔ o = .nothingAdopted := by cases o <;> decide

/-- Last day for the call once the negotiations and the insolvency are taken into account; `none`: no call is due (for now). [RDLEG:2010:1 art. 365] «Los administradores no estarán obligados a convocar junta general para que adopte el acuerdo de disolución cuando hubieran solicitado en debida forma la declaración de concurso de la sociedad o comunicado al juzgado competente la existencia de negociaciones con los acreedores»
    [RDLEG:2010:1 art. 367] «No obstante el previo acaecimiento de causa legal o estatutaria de disolución, los administradores de la sociedad no serán responsables de las deudas posteriores al acaecimiento de la causa de disolución» «si en el plazo de dos meses a contar desde el acaecimiento de la causa de disolución o de la aceptación el nombramiento, hubieran comunicado al juzgado la
    existencia de negociaciones con los acreedores para alcanzar un plan de reestructuración o hubieran solicitado la declaración de concurso de la sociedad»
    When the notice ceases to have effects: [RDLEG:2010:1 art. 365] «La convocatoria de la junta deberá realizarse en el plazo de dos meses desde que dejen de estar vigentes los efectos de esa comunicación.»
    [RDLEG:2010:1 art. 367] «Si el plan de reestructuración no se alcanzase, el plazo de los dos meses se reanudará desde que la comunicación del inicio de negociaciones deje de producir efectos.» Reading adopted: a whole new term of two months, as art. 365 says; a filing for insolvency within it counts like one within the first. -/
def Timeline.callLimit (t : Timeline) : Option Date :=
  let first := t.callBy
  if doneBy t.insolvencyFiled first then none
  else match t.negotiations with
    | none => some first
    | some (notice, ended) =>
        if notice ≤ first then
          match ended with
          | none => none
          | some e => let l := civilExpiry e (.months 2); if doneBy t.insolvencyFiled l then none else some l
        else some first

/-- FINDING: the two articles do not say the same of the time after failed negotiations. Art. 365 gives two months from the end of the effects, art. 367 lets the two months "resume": taken to the letter, only the days not yet used. Losses on 31 March, notice on 20 May, effects ended on 20 August: until 20 October by art. 365, until 31 August if only the eleven days left are added. -/
theorem restart_or_resume :
    let t : Timeline := ⟨⟨2026, 3, 31⟩, ⟨2020, 1, 1⟩, false, none, none, none, none, some (⟨2026, 5, 20⟩, some ⟨2026, 8, 20⟩)⟩
    t.callLimit = some ⟨2026, 10, 20⟩ ∧ (⟨2026, 5, 20⟩ : Date).addDays 11 = t.callBy ∧ (⟨2026, 8, 20⟩ : Date).addDays 11 = ⟨2026, 8, 31⟩ := by decide

/-- Whether the director has failed in a duty that art. 367 sanctions, on day `today`. -/
def Timeline.inBreach (t : Timeline) (today : Date) : Bool :=
  match t.callLimit with
  | none => false
  | some limit => (decide (limit < today) && !doneBy t.called limit) ||
    match t.meeting with
    | none => false
    | some (day, o) => o.liabilityNamed && decide (civilExpiry day (.months 2) < today) && !doneBy t.courtRequest (civilExpiry day (.months 2))

/-- Day after which debts are covered. [RDLEG:2010:1 art. 367] «responderán solidariamente de las obligaciones sociales posteriores al acaecimiento de la causa de disolución o, en caso de nombramiento en esa junta o después de ella, de las obligaciones sociales posteriores a la aceptación del nombramiento» -/
def Timeline.debtsAfter (t : Timeline) : Date := if t.appointedAtOrAfterMeeting then t.accepted else t.cause

/-- Whether he answers for a debt. `debt`: its day if proved. [RDLEG:2010:1 art. 367] «Salvo prueba en contrario, las obligaciones sociales cuyo cumplimiento sea reclamado judicialmente por acreedores legítimos se presumirán de fecha posterior al acaecimiento de la causa de disolución o a la aceptación del nombramiento por el administrador.» -/
def Timeline.liableFor (t : Timeline) (debt : Option Date) (today : Date) : Bool :=
  t.inBreach today && match debt with | none => true | some d => decide (t.debtsAfter < d)

/-- Losses on 31 March 2026, nothing done: the debts of April bind the directors from 1 June on. A call on the last day or a filing for insolvency in time prevents it; older debts never count, those without a proved date do. -/
theorem debts_example :
    let t : Timeline := ⟨⟨2026, 3, 31⟩, ⟨2020, 1, 1⟩, false, none, none, none, none, none⟩
    t.callBy = ⟨2026, 5, 31⟩ ∧ t.liableFor (some ⟨2026, 4, 10⟩) ⟨2026, 5, 31⟩ = false ∧ t.liableFor (some ⟨2026, 4, 10⟩) ⟨2026, 6, 1⟩ = true ∧
    t.liableFor (some ⟨2026, 3, 1⟩) ⟨2026, 6, 1⟩ = false ∧ t.liableFor none ⟨2026, 6, 1⟩ = true ∧
    { t with called := some ⟨2026, 5, 31⟩ }.liableFor (some ⟨2026, 4, 10⟩) ⟨2026, 6, 1⟩ = false ∧
    { t with insolvencyFiled := some ⟨2026, 5, 20⟩ }.liableFor (some ⟨2026, 4, 10⟩) ⟨2026, 9, 1⟩ = false ∧
    { t with negotiations := some (⟨2026, 5, 20⟩, some ⟨2026, 8, 20⟩) }.liableFor (some ⟨2026, 4, 10⟩) ⟨2026, 10, 20⟩ = false ∧
    { t with negotiations := some (⟨2026, 5, 20⟩, some ⟨2026, 8, 20⟩) }.liableFor (some ⟨2026, 4, 10⟩) ⟨2026, 10, 21⟩ = true := by decide

/-- A call in time is not enough: after a vote against the dissolution the directors have two months for the court. -/
theorem second_step :
    let t : Timeline := ⟨⟨2026, 3, 31⟩, ⟨2020, 1, 1⟩, false, some ⟨2026, 5, 4⟩, some (⟨2026, 5, 20⟩, .against), none, none, none⟩
    t.inBreach ⟨2026, 7, 20⟩ = false ∧ t.inBreach ⟨2026, 7, 21⟩ = true ∧ { t with courtRequest := some ⟨2026, 7, 20⟩ }.inBreach ⟨2026, 12, 1⟩ = false := by decide

/-- FINDING: a director who enters after the cause but before the meeting has his own two months, yet once he misses them he answers for the debts since the cause, also those older than his appointment; one appointed at the meeting or later answers only from his acceptance. 
    The limit to later debts is given to the second only: [RDLEG:2010:1 art. 367] «en caso de nombramiento en esa junta o después de ella» -/
theorem early_successor_answers_for_the_past :
    let t : Timeline := ⟨⟨2026, 1, 31⟩, ⟨2026, 5, 1⟩, false, none, none, none, none, none⟩
    t.callBy = ⟨2026, 7, 1⟩ ∧ t.liableFor (some ⟨2026, 3, 1⟩) ⟨2026, 7, 2⟩ = true ∧ { t with appointedAtOrAfterMeeting := true }.liableFor (some ⟨2026, 3, 1⟩) ⟨2026, 7, 2⟩ = false := by decide

/-- Personal liability of directors after a reduction below the minimum in obedience to a law. [RDLEG:2010:1 art. 360] «Transcurrido un año sin que se hubiere inscrito la transformación o la disolución de la sociedad o el aumento de su capital, los administradores responderán personal y solidariamente entre sí y con la sociedad de las deudas sociales.» -/
def liableAfterReductionByLaw (resolved : Date) (curedOrRegistered : Bool) (today : Date) : Bool := (Automatic.belowMinimumByLaw resolved curedOrRegistered).dissolved today

/-! ## Reactivation -/

/-- [RDLEG:2010:1 art. 370] «siempre que haya desaparecido la causa de disolución, el patrimonio contable no sea inferior al capital social y no haya comenzado el pago de la cuota de liquidación a los socios. No podrá acordarse la reactivación en los casos de disolución de pleno derecho.» «El socio que no vote a favor de la reactivación tiene derecho a separarse de la sociedad.» The
    resolution needs the requirements of an amendment; creditors may object as in a reduction of capital. -/
def reactivationAllowed (causeGone automaticDissolution paymentToMembersBegun : Bool) (netAssets : Int) (capital : NatCents) : Bool :=
  causeGone && !automaticDissolution && !paymentToMembersBegun && decide ((capital : Int) ≤ netAssets)

/-- FINDING: it takes more to come back than to stay. Net assets between one half and the whole of the capital are no cause of dissolution, but a company dissolved for losses that recovers to that level cannot be reactivated. -/
theorem harder_to_return :
    let s : State := ⟨.limited, euros 10000, euros 9000, 0, false, false, false, .denied, .denied, false, false, false, false, false⟩
    s.certainCause = false ∧ reactivationAllowed true false false s.netAssets s.capital = false := by decide

/-! ## Liquidation -/

/-- Who liquidates. [RDLEG:2010:1 art. 376] «Salvo disposición contraria de los estatutos o, en su defecto, en caso de nombramiento de los liquidadores por la junta general de socios que acuerde la disolución de la sociedad, quienes fueren administradores al tiempo de la disolución de la sociedad quedarán convertidos en liquidadores.» In insolvency none is appointed. -/
inductive Liquidators where
  | namedByStatutes
  | namedByMeeting
  | formerDirectors
  | insolvencyAdministration
  deriving DecidableEq, Repr

def liquidators (insolvencyLiquidation statutesName meetingNames : Bool) : Liquidators :=
  if insolvencyLiquidation then .insolvencyAdministration else if statutesName then .namedByStatutes else if meetingNames then .namedByMeeting else .formerDirectors

/-- [RDLEG:2010:1 art. 383] «En el plazo de tres meses a contar desde la apertura de la liquidación, los liquidadores formularán un inventario y un balance de la sociedad»
    [RDLEG:2010:1 art. 388] «dentro de los seis primeros meses de cada ejercicio, las cuentas anuales de la sociedad»
    [RDLEG:2010:1 art. 389] «Transcurridos tres años desde la apertura de la liquidación sin que se haya sometido a la aprobación de la junta general el balance final de liquidación, cualquier socio o persona con interés legítimo podrá solicitar del Secretario judicial o Registrador mercantil del domicilio social la separación de los liquidadores.» -/
def inventoryBy (opened : Date) : Date := civilExpiry opened (.months 3)
/-- Whether removal may be asked for. [RDLEG:2010:1 art. 389] «acordará la separación si no existiere causa que justifique la dilación» -/
def mayAskRemovalForDelay (opened today : Date) (finalBalanceSubmitted : Bool) : Bool := decide (civilExpiry opened (.years 3) < today) && !finalBalanceSubmitted

/-- Whether a member may challenge the approval of the final balance. [RDLEG:2010:1 art. 390] «El acuerdo aprobatorio podrá ser impugnado por los socios que no hubieran votado a favor del mismo, en el plazo de dos meses a contar desde la fecha de su adopción.» Shorter than the year for other resolutions (art. 205). -/
def finalBalanceChallenge (votedInFavour : Bool) (adopted filed : Date) : Bool := !votedInFavour && decide (filed ≤ civilExpiry adopted (.months 2))

/-- Whether members may be paid on day `today`. [RDLEG:2010:1 art. 391] «Los liquidadores no podrán satisfacer la cuota de liquidación a los socios sin la previa satisfacción a los acreedores del importe de sus créditos o sin consignarlo en una entidad de crédito»
    [RDLEG:2010:1 art. 394] «Transcurrido el término para impugnar el balance final de liquidación sin que contra él se hayan formulado reclamaciones o firme la sentencia que las hubiese resuelto, se procederá al pago de la cuota de liquidación a los socios. Cuando existan créditos no vencidos se asegurará previamente el pago.» -/
def membersMayBePaid (creditorsPaidOrDeposited undueClaimsSecured : Bool) (balanceAdopted : Date) (challenged challengeFinallyDecided : Bool) (today : Date) : Bool :=
  creditorsPaidOrDeposited && undueClaimsSecured && if challenged then challengeFinallyDecided else decide (civilExpiry balanceAdopted (.months 2) < today)

/-- [RDLEG:2010:1 art. 394] «Las cuotas de liquidación no reclamadas en el término de los noventa días siguientes al acuerdo de pago se consignarán en la caja General de Depósitos» -/
def unclaimedDepositedAfter (paymentResolved : Date) : Date := civilExpiry paymentResolved (.days 90)

/-- Share in what is left. [RDLEG:2010:1 art. 392] «Salvo disposición contraria de los estatutos sociales, la cuota de liquidación correspondiente a cada socio será proporcional a su participación en el capital social.» -/
def liquidationShare (surplus held capital : Nat) : Nat := surplus * held / capital

/-- A shareholder of an S.A.: nominal value held and what is paid on it. -/
structure Holding where
  nominal : NatCents
  paid : NatCents
  deriving DecidableEq, Repr

/-- S.A. and partnership by shares: what each gets where the shares are not paid alike; `minBp`: smallest part paid on any share, in basis points of its nominal value. [RDLEG:2010:1 art. 392] «si todas las acciones no se hubiesen liberado en la misma proporción, se restituirá en primer término a los accionistas que hubiesen desembolsado mayores cantidades el exceso sobre la aportación del que hubiese desembolsado menos y el resto se
    distribuirá entre los accionistas en proporción al importe nominal de sus acciones» `none` if the surplus does not cover the excess: no rule. -/
def Holding.excess (h : Holding) (minBp : BasisPoints) : NatCents := h.paid - h.nominal * minBp / 10000

def unequalShares (surplus : NatCents) (hs : List Holding) (minBp : BasisPoints) : Option (List NatCents) :=
  let first := (hs.map (fun h => h.excess minBp)).sum
  let nominal := (hs.map Holding.nominal).sum
  if surplus < first then none else some (hs.map (fun h => h.excess minBp + (surplus - first) * h.nominal / nominal))

/-- Two holders with 50 000 euros each, one fully paid, one to a quarter; 80 000 euros are left. The first gets 37 500 back and both share the other 42 500. -/
theorem unequal_example :
    unequalShares (euros 80000) [⟨euros 50000, euros 50000⟩, ⟨euros 50000, euros 12500⟩] 2500 = some [euros 58750, euros 21250] := by decide

/-- [RDLEG:2010:1 art. 393] «Salvo acuerdo unánime de los socios, éstos tendrán derecho a percibir en dinero la cuota resultante de la liquidación.» «Los estatutos podrán establecer en favor de alguno o varios socios el derecho a que la cuota resultante de la liquidación les sea satisfecha mediante la restitución de las aportaciones no dinerarias realizadas o mediante la entrega de otros bienes
    sociales» -/
def paymentInKindAllowed (unanimous rightInStatutes : Bool) : Bool := unanimous || rightInStatutes

/-- What unpaid parts of shares not yet called liquidators may still call; in an S.L. there are none. [RDLEG:2010:1 art. 385] «También podrán exigir otros desembolsos pendientes hasta completar el importe nominal de las acciones en la cuantía necesaria para satisfacer a los acreedores.» -/
def callable (k : Kind) (unpaid debts assets : NatCents) : NatCents := if k.stockRules then min unpaid (debts - assets) else 0

/-- After the company is struck off. [RDLEG:2010:1 art. 399] «Los antiguos socios responderán solidariamente de las deudas sociales no satisfechas hasta el límite de lo que hubieran recibido como cuota de liquidación.» «La responsabilidad de los socios se entiende sin perjuicio de la responsabilidad de los liquidadores.»
    [RDLEG:2010:1 art. 397] «responsables ante los socios y los acreedores de cualquier perjuicio que les hubiesen causado con dolo o culpa»
    [RDLEG:2010:1 art. 398] «los liquidadores deberán adjudicar a los antiguos socios la cuota adicional que les corresponda» «Transcurridos seis meses desde que los liquidadores fueren requeridos» a judge names somebody else. -/
def formerMemberOwes (received debt : NatCents) : NatCents := min received debt

/-- Together former members never lose more than they were given, and the creditor is paid in full once they were given enough. -/
theorem former_members_cover (rs : List Nat) (d : Nat) : (∀ r ∈ rs, formerMemberOwes r d ≤ r) ∧ ∀ r, d ≤ r → formerMemberOwes r d = d := by
  constructor
  · intro r _; exact Nat.min_le_left _ _
  · intro r h; exact Nat.min_eq_right h

end SpanishLaw.Business.Dissolution
