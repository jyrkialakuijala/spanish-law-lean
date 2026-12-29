import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Interim measures

What a court can order before it has decided the claim: the conditions, the security, the hearing of the other side, how long the order lasts and who pays for a wrong one.

COVERS L:2000:1 721-747
LEFT OUT L:2000:1 722: arbitration and proceedings abroad: who can ask
LEFT OUT L:2000:1 724, 725: courts for arbitration and foreign proceedings; courts without territorial competence
LEFT OUT L:2000:1 729: claims of third parties on what is attached
LEFT OUT L:2000:1 732, 742: contents of the request; how the damage is assessed
LEFT OUT L:2000:1 734: evidence and protest at the hearing
LEFT OUT L:2000:1 738: how each measure is carried out
LEFT OUT LO:2025:1 7: when a negotiation ends and what it stops, in PreliminaryNegotiation
LEFT OUT L:2000:1 744: who decides after a judgment that is not final
-/

namespace SpanishLaw.Public.InterimMeasures

open SpanishLaw.Core

/-! ## Conditions -/

/-- What the measure is and what it is asked for.
    [L:2000:1 art. 726] «Ser exclusivamente conducente a hacer posible la efectividad de la tutela judicial que pudiere otorgarse en una eventual sentencia estimatoria» «No ser susceptible de sustitución por otra medida igualmente eficaz, a los efectos del apartado precedente, pero menos gravosa o perjudicial para el demandado.»
    [L:2000:1 art. 728] «situaciones que impidieren o dificultaren la efectividad de la tutela que pudiere otorgarse en una eventual sentencia estimatoria» «No se acordarán medidas cautelares cuando con ellas se pretenda alterar situaciones de hecho consentidas por el solicitante durante largo tiempo, salvo que éste
    justifique cumplidamente las razones por las cuales dichas medidas no se han solicitado hasta entonces.» «un juicio provisional e indiciario favorable al fundamento de su pretensión» -/
structure Request where
  /-- The measure serves the judgment, and no milder one would do as well. -/
  suitableAndMildest : Finding
  /-- Danger that the judgment comes too late (*periculum in mora*). -/
  danger : Finding
  /-- The claim looks good at first sight (*fumus boni iuris*). -/
  appearance : Finding
  longToleratedState : Bool
  delayExplained : Bool
  deriving DecidableEq, Repr

/-- All conditions together, before security. `none` while one of them is still to be assessed and none has failed. -/
def Request.granted (r : Request) : Option Bool :=
  if r.longToleratedState && !r.delayExplained then some false
  else if r.suitableAndMildest = .denied ∨ r.danger = .denied ∨ r.appearance = .denied then some false
  else if r.suitableAndMildest = .established ∧ r.danger = .established ∧ r.appearance = .established then some true
  else none

/-- A strong claim does not make up for a missing danger. -/
theorem good_claim_is_not_enough (r : Request) (h : r.danger = .denied) : r.granted = some false := by
  simp only [Request.granted, h, true_or, or_true, ite_true]
  split <;> rfl

/-- Who sets it going. [L:2000:1 art. 721] «Las medidas cautelares previstas en este Título no podrán ser acordadas de oficio por el tribunal, sin perjuicio de lo que se disponga para los procesos especiales o para lo previsto en el apartado 3. Tampoco podrá éste acordar medidas más gravosas que las solicitadas.» «la suspensión del
    proceso en que se ejercita la acción individual de un consumidor dirigida a obtener que se declare el carácter abusivo de una cláusula contractual, podrá acordar de oficio, sin necesidad de prestar caución» -/
def courtMayActAlone (consumerClauseCaseStayed specialProceedingsAllow : Bool) : Bool := consumerClauseCaseStayed || specialProceedingsAllow

/-- Whether security is needed. The article changes on 25 January 2027: from that day the court may also free, wholly or in part, the borrower who asks to suspend payments under a linked credit contract. [L:2000:1 art. 728] «Salvo que expresamente se disponga otra cosa, el solicitante de la medida cautelar deberá prestar caución suficiente para responder, de manera rápida y efectiva, de los daños y perjuicios que la adopción de la medida cautelar pudiera causar al patrimonio del demandado.» «En los
    procedimientos en los que se ejercite una acción de cesación en defensa de los intereses colectivos y de los intereses difusos de los consumidores y usuarios, el Tribunal podrá dispensar al solicitante» -/
inductive SecurityCase where
  | ordinary
  | exemptByExpressRule
  | consumerClauseCaseStayed
  | collectiveInjunction (courtDispenses : Bool)
  deriving DecidableEq, Repr

def SecurityCase.needed : SecurityCase → Bool
  | .ordinary => true
  | .exemptByExpressRule | .consumerClauseCaseStayed => false
  | .collectiveInjunction d => !d

/-- Whether the measure may be carried out now. [L:2000:1 art. 737] «La prestación de caución será siempre previa a cualquier acto de cumplimiento de la medida cautelar acordada.» [L:2000:1 art. 738] «Acordada la medida cautelar y prestada la caución se procederá, de oficio, a su inmediato cumplimiento» -/
def carriedOut (granted : Bool) (c : SecurityCase) (securityGiven : Bool) : Bool := granted && (!c.needed || securityGiven)

theorem no_security_no_measure : carriedOut true .ordinary false = false := by decide

/-! ## Kinds -/

/-- The measures named in the act; the list is open. [L:2000:1 art. 727] «podrán acordarse, entre otras, las siguientes medidas cautelares» «El embargo preventivo de bienes» «La intervención o la administración judiciales de bienes productivos» «El depósito de cosa mueble» «La formación de inventarios de bienes» «La
    anotación preventiva de demanda, o de inicio de un medio de solución de controversias» «La orden judicial de cesar provisionalmente en una actividad» «Aquellas otras medidas que, para la protección de ciertos derechos, prevean expresamente las leyes» -/
inductive Measure where
  | attachment
  | administration
  | depositOfThing
  | inventory
  | noteInRegister
  | provisionalOrder
  | suspensionOfCompanyResolution (sharesOfClaimants : BasisPoints) (listed : Bool)
  | other
  deriving DecidableEq, Repr

/-- Only the suspension of a resolution needs a stake: 5 % of the capital, 1 % in a listed company.
    [L:2000:1 art. 727] «La suspensión de acuerdos sociales impugnados, cuando el demandante o demandantes representen, al menos, el 1 o el 5 por 100 del capital social, según que la sociedad demandada hubiere o no emitido valores que, en el momento de la impugnación, estuvieren admitidos a negociación en mercado secundario
    oficial.» -/
def Measure.stakeOk : Measure → Bool
  | .suspensionOfCompanyResolution s listed => decide ((if listed then 100 else 500) ≤ s)
  | _ => true

theorem small_shareholder : (Measure.suspensionOfCompanyResolution 300 false).stakeOk = false ∧ (Measure.suspensionOfCompanyResolution 300 true).stakeOk = true := by decide

/-- A provisional order may already give what the claim asks for. [L:2000:1 art. 726] «órdenes y prohibiciones de contenido similar a lo que se pretenda en el proceso, sin prejuzgar la sentencia que en definitiva se dicte» -/
def mayAnticipateJudgment : Measure → Bool
  | .provisionalOrder => true
  | _ => false

/-! ## When it is asked -/

/-- [L:2000:1 art. 730] «Las medidas cautelares se solicitarán, de ordinario, junto con la demanda principal.» «si quien en ese momento las pide alega y acredita razones de urgencia o necesidad» «sólo podrá solicitarse la adopción de medidas cautelares cuando la petición se base en hechos y circunstancias que justifiquen la solicitud en
    esos momentos» -/
inductive Moment where
  | beforeClaim (urgencyShown : Bool)
  | withClaim
  | later (newFacts : Bool)
  deriving DecidableEq, Repr

def Moment.admissible : Moment → Bool
  | .beforeClaim u => u
  | .withClaim => true
  | .later n => n

/-- [L:2000:1 art. 723] «el que esté conociendo del asunto en primera instancia o, si el proceso no se hubiese iniciado, el que sea competente para conocer de la demanda principal» «que se formulen durante la sustanciación de la segunda instancia o de un recurso de casación, será competente el tribunal que conozca de la segunda instancia o de
    dicho recurso» -/
inductive Stage where
  | notBegun
  | firstInstance
  | appeal
  | cassation
  deriving DecidableEq, Repr

inductive Court where
  | competentForClaim
  | hearingTheCase
  | hearingTheAppeal
  deriving DecidableEq, Repr

def Stage.court : Stage → Court
  | .notBegun => .competentForClaim
  | .firstInstance => .hearingTheCase
  | .appeal | .cassation => .hearingTheAppeal

/-- Last day to file the claim after a measure granted before it: twenty court days from its adoption, not from its notice.
    [L:2000:1 art. 730] «las medidas que se hubieran acordado quedarán sin efecto si la demanda no se presentare ante el mismo tribunal que conoció de la solicitud de aquéllas en los veinte días siguientes a su adopción» «condenará al solicitante en las costas y declarará que es responsable de los daños y perjuicios» «El requisito temporal a que se
    refiere el apartado anterior no regirá en los casos de formalización judicial del arbitraje o de arbitraje institucional» -/
def claimUntil (p : Place) (adopted : Date) : Date := courtDaysExpiry p false adopted 20

/-- How an earlier measure stands on a given day when no arbitration is involved. -/
def lapsed (p : Place) (adopted : Date) (claimFiled : Option Date) (today : Date) : Bool := match claimFiled with
  | some f => decide (claimUntil p adopted < f)
  | none => decide (claimUntil p adopted < today)

theorem claim_example : claimUntil .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 30⟩ ∧ lapsed .plain ⟨2026, 3, 2⟩ none ⟨2026, 3, 30⟩ = false ∧ lapsed .plain ⟨2026, 3, 2⟩ none ⟨2026, 3, 31⟩ = true := by decide

/-- Before an arbitration that a court must set up or that an institution runs, the twenty days do not count: it is enough that the claimant does all that is needed to start it. For an ad hoc arbitration nothing else is said, so the twenty days remain.
    [L:2000:1 art. 730] «El requisito temporal a que se refiere el apartado anterior no regirá en los casos de formalización judicial del arbitraje o de arbitraje institucional. En ellos, para que la medida cautelar se mantenga, será suficiente con que la parte beneficiada por ésta lleve a cabo todas las actuaciones tendentes a poner en marcha el procedimiento arbitral.» -/
def lapsedBeforeArbitration (p : Place) (adopted : Date) (institutionalOrSetUpByCourt allStepsTaken : Bool) (begun : Option Date) (today : Date) : Bool :=
  if institutionalOrSetUpByCourt then !allStepsTaken else lapsed p adopted begun today

theorem institution_takes_its_time : lapsedBeforeArbitration .plain ⟨2026, 3, 2⟩ true true none ⟨2026, 6, 1⟩ = false ∧ lapsedBeforeArbitration .plain ⟨2026, 3, 2⟩ false true none ⟨2026, 6, 1⟩ = true := by decide

/-- How a negotiation outside court changes that day. The rule is not in the procedure act but in the act of 2025.
    [LO:2025:1 art. 7] «en los veinte días siguientes desde la terminación del proceso negociador sin acuerdo o desde la fecha en que deba entenderse finalizado el proceso de negociación sin acuerdo conforme a esta ley» «Si las medidas cautelares se hubieran acordado antes del inicio del proceso negociador, el plazo de veinte días para presentar la demanda se
    suspenderá y reanudará, respectivamente, en los términos previstos en el apartado 1.»
    [L:2000:1 art. 730] «Las partes podrán solicitar el alzamiento de las medidas cautelares ante el tribunal competente en el plazo de veinte días desde la terminación del proceso negociador sin acuerdo» «En este acuerdo las partes deberán pronunciarse sobre el alzamiento, mantenimiento o modificación de las medidas cautelares adoptadas.» -/
inductive Negotiation where
  | none
  /-- Measure granted while it went on. -/
  | goingOn (ended : Date)
  /-- Begun after the measure, when this number of the twenty court days had been used. -/
  | begunLater (daysUsed : Nat) (ended : Date)
  deriving DecidableEq, Repr

def claimUntilWith (p : Place) (adopted : Date) : Negotiation → Date
  | .none => claimUntil p adopted
  | .goingOn ended => courtDaysExpiry p false ended 20
  | .begunLater used ended => courtDaysExpiry p false ended (20 - used)

/-- A negotiation of thirty days outlasts the twenty days counted from the measure, yet the measure stands: the time stood still. -/
theorem negotiation_saves_the_measure :
    claimUntil .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 30⟩ ∧ claimUntilWith .plain ⟨2026, 3, 2⟩ (.begunLater 5 ⟨2026, 4, 10⟩) = ⟨2026, 5, 4⟩ := by decide

/-! ## Hearing -/

/-- [L:2000:1 art. 733] «Como regla general, el tribunal proveerá a la petición de medidas cautelares previa audiencia del demandado.» «No obstante lo dispuesto en el apartado anterior, cuando el solicitante así lo pida y acredite que concurren razones de urgencia o que la audiencia previa puede comprometer el buen fin de la medida cautelar, el tribunal podrá acordarla sin más trámites mediante auto, en el
    plazo de cinco días» -/
def withoutHearing (asked : Bool) (urgentOrHearingWouldDefeatIt : Finding) : Option Bool :=
  if asked then urgentOrHearingWouldDefeatIt.decide true false else some false

/-- What the parties can do against each order.
    [L:2000:1 art. 733] «Contra el auto que acuerde medidas cautelares sin previa audiencia del demandado no cabrá recurso alguno y se estará a lo dispuesto en el capítulo III de este título.» [L:2000:1 art. 735] «Contra el auto que acuerde medidas cautelares cabrá recurso de apelación, sin efectos suspensivos.»
    [L:2000:1 art. 736] «Contra el auto en que el tribunal deniegue la medida cautelar sólo cabrá recurso de apelación, al que se dará una tramitación preferente.» [L:2000:1 art. 741] «El auto en que se decida sobre la oposición será apelable sin efecto suspensivo.» [L:2000:1 art. 747] «Contra el auto que resuelva aceptar o rechazar caución sustitutoria no cabrá
    recurso alguno.» -/
inductive Order where
  | grantedWithoutHearing
  | grantedAfterHearing
  | refused
  | onOpposition
  | onSubstituteSecurity
  deriving DecidableEq, Repr

inductive Remedy where
  | opposition
  | appealWithoutSuspension
  | preferentialAppeal
  | nothing
  deriving DecidableEq, Repr

def Order.remedy : Order → Remedy
  | .grantedWithoutHearing => .opposition
  | .grantedAfterHearing | .onOpposition => .appealWithoutSuspension
  | .refused => .preferentialAppeal
  | .onSubstituteSecurity => .nothing

/-- Last day to oppose: twenty court days from the notice. Only for whoever was not heard. [L:2000:1 art. 739] «podrá éste formular oposición en el plazo de veinte días, contados desde la notificación del auto que acuerda las medidas cautelares» [L:2000:1 art. 740] «cuantos hechos y razones se opongan a la procedencia, requisitos, alcance, tipo y demás
    circunstancias» -/
def oppositionUntil (p : Place) (o : Order) (notified : Date) : Option Date :=
  if o = .grantedWithoutHearing then some (courtDaysExpiry p false notified 20) else none

theorem heard_party_appeals (p : Place) (d : Date) : oppositionUntil p .grantedAfterHearing d = none ∧ Order.grantedAfterHearing.remedy = .appealWithoutSuspension := by
  constructor <;> rfl

/-- Days for the court: to call the hearing, to hold it, to decide. [L:2000:1 art. 734] «en el plazo de cinco días, contados desde la notificación de aquélla al demandado convocará a las partes a una vista, que se celebrará dentro de los diez días siguientes» [L:2000:1 art. 735] «Terminada la vista, el tribunal, en el plazo de cinco días, decidirá mediante auto» -/
def courtTimes : List Nat := [5, 10, 5]

/-- Costs and damage after an opposition: whoever loses bears the costs; a claimant who loses also pays the damage, without proof of fault.
    [L:2000:1 art. 741] «Si mantuviere las medidas cautelares acordadas condenará al opositor a las costas de la oposición. Si alzare las medidas cautelares, condenará al actor a las costas y al pago de los daños y perjuicios que éstas hayan producido.» -/
structure Charge where
  costsOnClaimant : Bool
  damageOnClaimant : Bool
  deriving DecidableEq, Repr

def afterOpposition (upheld : Bool) : Charge := ⟨!upheld, !upheld⟩

/-- A refusal is not the end. [L:2000:1 art. 736] «Aun denegada la petición de medidas cautelares, el actor podrá reproducir su solicitud si cambian las circunstancias existentes en el momento de la petición.» [L:2000:1 art. 743] «alegando y probando hechos y circunstancias que no pudieron tenerse en cuenta al tiempo de su concesión o dentro del plazo para oponerse a
    ellas» -/
def mayAskAgain (circumstancesChanged : Bool) : Bool := circumstancesChanged

/-! ## End -/

/-- How the main case stands.
    [L:2000:1 art. 731] «No se mantendrá una medida cautelar cuando el proceso principal haya terminado, por cualquier causa salvo que se trate de sentencia condenatoria o auto equivalente, en cuyo caso deberán mantenerse las medidas acordadas hasta que transcurra el plazo a que se refiere el artículo 548 de la presente Ley. Transcurrido dicho plazo, si no se
    solicitare la ejecución, se alzarán» «si el proceso quedare en suspenso durante más de seis meses por causa imputable al solicitante de la medida» «Cuando se despache la ejecución provisional de una sentencia, se alzarán las medidas cautelares que se hubiesen acordado y que guarden relación con dicha ejecución.»
    [L:2000:1 art. 744] «si el recurrente no solicitase su mantenimiento o la adopción de alguna medida cautelar distinta en el momento de interponer recurso contra la sentencia» «Si la estimación de la demanda fuere parcial, el tribunal, con audiencia de la parte contraria, decidirá» [L:2000:1 art. 745] «Firme una sentencia absolutoria, sea en el fondo o en la
    instancia, se alzarán de oficio» «Lo mismo se ordenará en los casos de renuncia a la acción o desistimiento de la instancia.» -/
inductive Main where
  | pending
  | stayedByClaimant (since : Date)
  | dismissedNotFinal (claimantAsksToKeep : Bool)
  | partlyAllowedNotFinal
  | dismissedFinalOrWithdrawn
  | condemnedFinal (final : Date) (enforcementAsked : Bool)
  | provisionallyEnforced
  deriving DecidableEq, Repr

/-- Whether the measure still stands; `none` where the court decides. The twenty days of art. 548 are court days.
    [L:2000:1 art. 548] «dentro de los veinte días posteriores a aquel en que la resolución de condena sea firme» -/
def stands (p : Place) (today : Date) : Main → Option Bool
  | .pending => some true
  | .stayedByClaimant since => some (decide (today ≤ since.addMonths 6))
  | .dismissedNotFinal keep => if keep then none else some false
  | .partlyAllowedNotFinal => none
  | .dismissedFinalOrWithdrawn | .provisionallyEnforced => some false
  | .condemnedFinal f asked => some (asked || decide (today ≤ courtDaysExpiry p false f 20))

/-- Winning is not enough: the claimant must ask for enforcement when the twenty days are over. -/
theorem winner_who_sleeps : stands .plain ⟨2026, 3, 30⟩ (.condemnedFinal ⟨2026, 3, 2⟩ false) = some true ∧
    stands .plain ⟨2026, 3, 31⟩ (.condemnedFinal ⟨2026, 3, 2⟩ false) = some false := by decide

/-- The day on which enforcement can first be ordered is the day on which a measure without a request falls. That leaves no gap: art. 548 forbids the order within the twenty days, not the request, so the winner asks before they are over and the measure stands on.
    [L:2000:1 art. 548] «No se despachará ejecución» -/
theorem ask_within_the_twenty_days (p : Place) (f today : Date) (h : courtDaysExpiry p false f 20 < today) :
    stands p today (.condemnedFinal f false) = some false ∧ stands p today (.condemnedFinal f true) = some true := by
  refine ⟨?_, rfl⟩
  simp only [stands, Bool.false_or, Option.some.injEq, decide_eq_false_iff_not]
  exact fun k => Int.not_le.mpr h k

/-- Security in place of the measure: the court weighs whether it is enough and whether the measure would strike the defendant out of proportion. It can be asked at the hearing, in the opposition, or later by a reasoned writing.
    [L:2000:1 art. 746] «la prestación por su parte de una caución suficiente, a juicio del tribunal, para asegurar el efectivo cumplimiento de la sentencia estimatoria que se dictare» [L:2000:1 art. 747] «en el trámite de oposición o mediante escrito motivado» -/
def replacedBySecurity (offered : Bool) (sufficientAndDeserved : Finding) : Option Bool :=
  if offered then sufficientAndDeserved.decide true false else some false

end SpanishLaw.Public.InterimMeasures
