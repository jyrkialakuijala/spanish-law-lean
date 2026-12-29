import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Obligations: conditions, terms, alternatives, several debtors

From when a debt can be claimed, which conditions undo it, who loses the benefit of a term, who chooses among several performances, and how a debt with
several debtors or creditors is divided.

COVERS CC 1088-1093, 1113-1123, 1125-1151
LEFT OUT CC 1088, 1092, 1093: what an obligation is about, and references to the Penal Code and to the title on liability without contract
LEFT OUT CC 1120: fruits and interest of the time before the condition was fulfilled; only the day to which the effects go back is modelled
LEFT OUT CC 1121: actions to preserve the right while the condition is pending
LEFT OUT CC 1123, 1140, 1149: further references between the rules of this chapter
LEFT OUT CC 1151: what can be performed in part depends on the performance; an input here
-/

namespace SpanishLaw.Civil.Obligations

open SpanishLaw.Core

/-! ## Sources -/

inductive Source where
  | law | contract | quasiContract | crime | faultWithoutCrime
  deriving DecidableEq, Repr

/-- What governs a debt of each source.
    [CC art. 1089] «Las obligaciones nacen de la ley, de los contratos y cuasi contratos, y de los actos y omisiones ilícitos o en que intervenga cualquier género de culpa o
    negligencia.»
    [CC art. 1090] «Las obligaciones derivadas de la ley no se presumen. Sólo son exigibles las expresamente determinadas en este Código o en leyes especiales»
    [CC art. 1091] «Las obligaciones que nacen de los contratos tienen fuerza de ley entre las partes contratantes, y deben cumplirse a tenor de los mismos.» -/
def mustBeExpressInLaw : Source → Bool
  | .law => true
  | _ => false

/-! ## Conditions -/

/-- On whose will the fulfilment depends. -/
inductive DependsOn where
  | debtorAlone | creditor | thirdPersonOrChance
  /-- Partly on the debtor, partly on something else. -/
  | mixed
  deriving DecidableEq, Repr

inductive Content where
  | possibleAndLawful
  | impossible | againstGoodCustoms | forbiddenByLaw
  /-- Not to do something impossible. -/
  | notDoingTheImpossible
  deriving DecidableEq, Repr

inductive ConditionEffect where
  | obligationVoid | conditionDisregarded | operates
  deriving DecidableEq, Repr

/-- [CC art. 1115] «Cuando el cumplimiento de la condición dependa de la exclusiva voluntad del deudor, la obligación condicional será nula. Si dependiere de la suerte o de la voluntad de
    un tercero, la obligación surtirá todos sus efectos»
    [CC art. 1116] «Las condiciones imposibles, las contrarias a las buenas costumbres y las prohibidas por la ley anularán la obligación que de ellas dependa. La condición de no hacer
    una cosa imposible se tiene por no puesta.» A condition that depends on the creditor is not named; it operates. -/
def conditionEffect (w : DependsOn) (c : Content) : ConditionEffect :=
  match c with
  | .notDoingTheImpossible => .conditionDisregarded
  | .impossible | .againstGoodCustoms | .forbiddenByLaw => .obligationVoid
  | .possibleAndLawful => if w = .debtorAlone then .obligationVoid else .operates

/-- "I shall pay if I wish" is no debt; "I shall pay if you wish" is one. -/
theorem if_i_wish : conditionEffect .debtorAlone .possibleAndLawful = .obligationVoid ∧ conditionEffect .creditor .possibleAndLawful = .operates := by decide

/-- A condition awaits an event or its absence, within a time or without. -/
structure Condition where
  /-- `true`: that something happens; `false`: that it does not. -/
  eventMustHappen : Bool
  deadline : Option Date
  deriving DecidableEq, Repr

/-- What is known on the day of the question. -/
structure Facts where
  /-- The event took place, on this day. -/
  happened : Option Date
  /-- It has become beyond doubt that it will not. -/
  cannotHappenAnyMore : Bool
  /-- The debtor prevented the fulfilment on purpose. -/
  preventedByDebtor : Bool
  deriving DecidableEq, Repr

inductive State where
  | pending | fulfilled | failed
  deriving DecidableEq, Repr

/-- [CC art. 1117] «La condición de que ocurra algún suceso en un tiempo determinado extinguirá la obligación desde que pasare el tiempo o fuere ya indudable que el acontecimiento no tendrá lugar.»
    [CC art. 1118] «La condición de que no acontezca algún suceso en tiempo determinado hace eficaz la obligación desde que pasó el tiempo señalado o sea ya evidente que el acontecimiento no
    puede ocurrir. Si no hubiere tiempo fijado, la condición deberá reputarse cumplida en el que verosímilmente se hubiese querido señalar» (the probable time is for the court: `deadline`).
    [CC art. 1119] «Se tendrá por cumplida la condición cuando el obligado impidiese voluntariamente su cumplimiento.» -/
def stateOf (c : Condition) (f : Facts) (on : Date) : State :=
  if f.preventedByDebtor then .fulfilled
  else
    let expired := match c.deadline with
      | some d => decide (d < on)
      | none => false
    let inTime := match f.happened, c.deadline with
      | some h, some d => decide (h ≤ d)
      | some _, none => true
      | none, _ => false
    if inTime then (if c.eventMustHappen then .fulfilled else .failed)
    else if expired || f.cannotHappenAnyMore then (if c.eventMustHappen then .failed else .fulfilled)
    else .pending

/-- Whoever sabotages the condition owes as if it had come true. -/
theorem sabotage_fulfils (c : Condition) (h : Option Date) (n : Bool) (on : Date) : stateOf c ⟨h, n, true⟩ on = .fulfilled := by simp [stateOf]

/-- The same silence of the facts ends one obligation and perfects the other when the time is over. -/
theorem opposite_conditions (d on : Date) (h : d < on) (n : Bool) :
    stateOf ⟨true, some d⟩ ⟨none, n, false⟩ on = .failed ∧ stateOf ⟨false, some d⟩ ⟨none, n, false⟩ on = .fulfilled := by
  simp [stateOf, h]

/-- "If the licence is granted by 30 June": granted on 1 July it comes too late. -/
theorem licence_example :
    stateOf ⟨true, some ⟨2026, 6, 30⟩⟩ ⟨some ⟨2026, 6, 30⟩, false, false⟩ ⟨2026, 7, 2⟩ = .fulfilled ∧
    stateOf ⟨true, some ⟨2026, 6, 30⟩⟩ ⟨some ⟨2026, 7, 1⟩, false, false⟩ ⟨2026, 7, 2⟩ = .failed ∧
    stateOf ⟨true, some ⟨2026, 6, 30⟩⟩ ⟨none, false, false⟩ ⟨2026, 6, 30⟩ = .pending := by decide

/-! ## When a debt can be claimed -/

inductive Modality where
  | pure
  | suspensive (s : State)
  | resolutory (s : State)
  /-- A certain day, even if nobody knows when it will come. -/
  | term (day : Date)
  deriving DecidableEq, Repr

/-- [CC art. 1113] «Será exigible desde luego toda obligación cuyo cumplimiento no dependa de un suceso futuro o incierto, o de un suceso pasado, que los interesados ignoren. También será exigible toda obligación que
    contenga condición resolutoria, sin perjuicio de los efectos de la resolución»
    [CC art. 1114] «la adquisición de los derechos, así como la resolución o pérdida de los ya adquiridos, dependerán del acontecimiento que constituya la condición»
    [CC art. 1125] «Las obligaciones para cuyo cumplimiento se haya señalado un día cierto sólo serán exigibles cuando el día llegue. Entiéndese por día cierto aquel que necesariamente ha de venir, aunque se
    ignore cuándo.» For a commercial debt without a term see `Breach`. -/
def claimable (m : Modality) (on : Date) : Bool :=
  match m with
  | .pure => true
  | .suspensive s => s == .fulfilled
  | .resolutory s => s != .fulfilled
  | .term d => decide (d ≤ on)

/-- Until the event comes, the two kinds of condition do the opposite. -/
theorem pending_condition (on : Date) : claimable (.suspensive .pending) on = false ∧ claimable (.resolutory .pending) on = true := ⟨rfl, rfl⟩

/-- "When my father dies" is a term and "when I marry" a condition. [CC art. 1125] «Si la incertidumbre consiste en si ha de llegar o no el día, la obligación es condicional» -/
def isCondition (certainThatItComes _knownWhen : Bool) : Bool := !certainThatItComes

/-- The day from which a fulfilled condition works. [CC art. 1120] «Los efectos de la obligación condicional de dar, una vez cumplida la condición, se retrotraen al día de la constitución de aquélla.» For what is to be
    done or not done the court decides: `none`. -/
def effectsFrom (toGive : Bool) (constituted : Date) : Option Date := if toGive then some constituted else none

/-- What was paid before the time. A term binds only to wait: what was paid early stays paid; under a pending condition it comes back.
    [CC art. 1126] «Lo que anticipadamente se hubiese pagado en las obligaciones a plazo, no se podrá repetir. Si el que pagó ignoraba, cuando lo hizo, la existencia del plazo, tendrá derecho a reclamar del acreedor
    los intereses o los frutos que éste hubiese percibido de la cosa.»
    [CC art. 1121] «El deudor puede repetir lo que en el mismo tiempo hubiese pagado.» -/
def earlyPaymentComesBack : Modality → Bool
  | .suspensive .fulfilled => false
  | .suspensive _ => true
  | _ => false

def interestOfEarlyPayment (knewOfTerm : Bool) : Bool := !knewOfTerm

/-! ## The thing while the condition is pending -/

inductive Change where
  | lost | deteriorated | improvedByNatureOrTime | improvedAtDebtorsCost
  deriving DecidableEq, Repr

inductive PendingOutcome where
  | extinguished
  | damages
  | creditorBears
  /-- Resolution or performance, with damages in both cases. -/
  | creditorChooses
  | creditorGains
  /-- The debtor has only the rights of a usufructuary. -/
  | usufructuaryRights
  deriving DecidableEq, Repr

/-- [CC art. 1122] «1.ª Si la cosa se perdió sin culpa del deudor, quedará extinguida la obligación. 2.ª Si la cosa se perdió por culpa del deudor, éste queda obligado al resarcimiento de daños y perjuicios.» «3.ª Cuando la
    cosa se deteriora sin culpa del deudor, el menoscabo es de cuenta del acreedor. 4.ª Deteriorándose por culpa del deudor, el acreedor podrá optar entre la resolución de la obligación y su cumplimiento, con la
    indemnización de perjuicios en ambos casos. 5.ª Si la cosa se mejora por su naturaleza, o por el tiempo, las mejoras ceden en favor del acreedor. 6.ª Si se mejora a expensas del deudor, no tendrá éste otro derecho
    que el concedido al usufructuario.» -/
def whilePending (c : Change) (debtorAtFault : Bool) : PendingOutcome :=
  match c with
  | .lost => if debtorAtFault then .damages else .extinguished
  | .deteriorated => if debtorAtFault then .creditorChooses else .creditorBears
  | .improvedByNatureOrTime => .creditorGains
  | .improvedAtDebtorsCost => .usufructuaryRights

/-! ## Terms -/

inductive Favour where
  | both | debtor | creditor
  deriving DecidableEq, Repr

/-- In whose favour a term is. [CC art. 1127] «Siempre que en las obligaciones se designa un término, se presume establecido en beneficio de acreedor y deudor, a no ser que del tenor de aquellas o de otras circunstancias
    resultara haberse puesto en favor del uno o del otro.» -/
def termFavours (shown : Option Favour) : Favour := shown.getD .both

/-- Whether the debtor can make the creditor take the money before the day. Laws on loans to consumers and on real estate credit give a right of early repayment that goes before: `specialLawAllows`. -/
def mayPayEarly (f : Favour) (specialLawAllows : Bool) : Bool := specialLawAllows || f == .debtor

/-- A loan contract silent about early repayment binds the borrower to the calendar under the Code. -/
theorem no_early_payment_by_default : mayPayEarly (termFavours none) false = false := by decide

/-- Who sets a missing term. [CC art. 1128] «Si la obligación no señalare plazo, pero de su naturaleza y circunstancias se dedujere que ha querido concederse al deudor, los Tribunales fijarán la duración de aquél. También
    fijarán los Tribunales la duración del plazo cuando éste haya quedado a voluntad del deudor.» -/
def courtSetsTerm (termStated intendedByNature leftToDebtor : Bool) : Bool := leftToDebtor || (!termStated && intendedByNature)

/-- Why a debtor loses the term. -/
structure TermRisk where
  insolventSince : Bool
  /-- Security for the debt given after the insolvency. -/
  guaranteesDebt : Bool
  promisedSecurityNotGiven : Bool
  securityReducedByOwnActs : Bool
  securityLostByAccident : Bool
  replacedAtOnceByEqualSecurity : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1129] «Perderá el deudor todo derecho a utilizar el plazo: 1.º Cuando, después de contraída la obligación, resulte insolvente, salvo que garantice la deuda. 2.º Cuando no otorgue al acreedor las garantías a
    que estuviese comprometido. 3.º Cuando por actos propios hubiese disminuido aquellas garantías después de establecidas, y cuando por caso fortuito desaparecieran, a menos que sean inmediatamente sustituidas por otras
    nuevas e igualmente seguras.» Non-payment of an instalment is not among the reasons. Reading adopted: the replacement cures both cases of 3.º.
    Not modelled: real estate loans and insolvency proceedings, which have rules of their own on acceleration. -/
def TermRisk.termLost (r : TermRisk) : Bool :=
  (r.insolventSince && !r.guaranteesDebt) || r.promisedSecurityNotGiven ||
    ((r.securityReducedByOwnActs || r.securityLostByAccident) && !r.replacedAtOnceByEqualSecurity)

/-- Without insolvency and with its securities intact a debt that is overdue in part keeps its later terms, unless the contract says otherwise. -/
theorem missed_instalment_is_not_enough (g x : Bool) : TermRisk.termLost ⟨false, g, false, false, false, x⟩ = false := by cases g <;> cases x <;> decide

/-- Last day of a term in days. [CC art. 1130] «Si el plazo de la obligación está señalado por días a contar desde uno determinado, quedará éste excluido del cómputo, que deberá empezar en el día siguiente.» -/
def termInDays (from_ : Date) (n : Nat) : Date := civilExpiry from_ (.days n)

/-- Thirty days from 1 March are over on 31 March. -/
theorem thirty_days_example : termInDays ⟨2026, 3, 1⟩ 30 = ⟨2026, 3, 31⟩ := by decide

/-! ## Alternative performances -/

inductive Chooser where
  | debtor | creditor
  deriving DecidableEq, Repr

/-- [CC art. 1132] «La elección corresponde al deudor, a menos que expresamente se hubiese concedido al acreedor. El deudor no tendrá derecho a elegir las prestaciones imposibles, ilícitas o que no hubieran podido ser objeto de
    la obligación.»
    [CC art. 1134] «El deudor perderá el derecho de elección cuando de las prestaciones a que alternativamente estuviese obligado, sólo una fuere realizable.»
    [CC art. 1131] «debe cumplir por completo una de éstas. El acreedor no puede ser compelido a recibir parte de una y parte de otra.» `none`: nothing is left to choose. -/
def chooser (expresslyCreditor : Bool) (feasible : Nat) : Option Chooser :=
  if expresslyCreditor then some .creditor
  else if feasible ≤ 1 then none else some .debtor

/-- The choice works from its notice. [CC art. 1133] «La elección no producirá efecto sino desde que fuere notificada.» -/
def choiceEffective (notified : Option Date) (on : Date) : Bool :=
  match notified with
  | some d => decide (d ≤ on)
  | none => false

/-- What became of the things owed in the alternative. -/
structure AlternativeLoss where
  someRemain : Bool
  byFaultOfDebtor : Bool
  deriving DecidableEq, Repr

inductive AlternativeClaim where
  /-- One of the things that remain. -/
  | remaining
  /-- One that remains, or the price of the one lost through fault. -/
  | remainingOrPriceOfLost
  /-- The price of any of them, at the creditor's choice. -/
  | priceOfAny
  /-- Damages on the value of the last thing that was lost. -/
  | damagesOnLast
  | nothing
  deriving DecidableEq, Repr

/-- [CC art. 1135] «El acreedor tendrá derecho a la indemnización de daños y perjuicios cuando por culpa del deudor hubieran desaparecido todas las cosas que alternativamente fueron objeto de la obligación» «La indemnización se
    fijará tomando por base el valor de la última cosa que hubiese desaparecido»
    [CC art. 1136] «1.ª Si alguna de las cosas se hubiese perdido por caso fortuito, cumplirá entregando la que el acreedor elija entre las restantes, o la que haya quedado, si una sola subsistiera. 2.ª Si la pérdida de alguna de
    las cosas hubiese sobrevenido por culpa del deudor, el acreedor podrá reclamar cualquiera de las que subsistan, o el precio de la que, por culpa de aquél, hubiera desaparecido. 3.ª Si todas las cosas se hubiesen perdido por
    culpa del deudor, la elección del acreedor recaerá sobre su precio.» All lost by accident: nothing is owed, by arts. 1182 and 1184 (`Performance`). -/
def alternativeClaim (who : Chooser) (l : AlternativeLoss) : AlternativeClaim :=
  match who, l.someRemain, l.byFaultOfDebtor with
  | .creditor, true, true => .remainingOrPriceOfLost
  | _, true, _ => .remaining
  | .creditor, false, true => .priceOfAny
  | .debtor, false, true => .damagesOnLast
  | _, false, false => .nothing

/-- With the choice on his side the debtor may destroy all but one of the things without owing more; with the choice on the creditor's side not. -/
theorem choice_decides_who_bears_fault :
    alternativeClaim .debtor ⟨true, true⟩ = .remaining ∧ alternativeClaim .creditor ⟨true, true⟩ = .remainingOrPriceOfLost := by decide

/-! ## Several debtors or creditors -/

inductive Plurality where
  | separate   -- mancomunada
  | jointAndSeveral  -- solidaria
  deriving DecidableEq, Repr

/-- `expressly`: the obligation says that each owes, or can claim, the whole; `byLaw`: a law makes them jointly and severally liable.
    [CC art. 1137] «La concurrencia de dos o más acreedores o de dos o más deudores en una sola obligación no implica que cada uno de aquéllos tenga derecho a pedir, ni cada uno de éstos deba prestar íntegramente las cosas objeto de la
    misma. Sólo habrá lugar a esto cuando la obligación expresamente lo determine, constituyéndose con el carácter de solidaria.» -/
def plurality (expressly byLaw : Bool) : Plurality := if expressly || byLaw then .jointAndSeveral else .separate

/-- Part of the `i`-th of `n` debtors in cents. [CC art. 1138] «Si del texto de las obligaciones a que se refiere el artículo anterior no resulta otra cosa, el crédito o la deuda se presumirán divididos en tantas partes iguales como
    acreedores o deudores haya, reputándose créditos o deudas distintos unos de otros.» The odd cents go to the first ones, a choice of the model. -/
def equalPart (debt : NatCents) (n i : Nat) : NatCents := debt / n + (if i < debt % n then 1 else 0)

/-- What the creditor can ask of one debtor. -/
def claimAgainstOne (p : Plurality) (debt : NatCents) (n i : Nat) : NatCents :=
  match p with
  | .separate => equalPart debt n i
  | .jointAndSeveral => debt

private theorem sum_parts (q r : Nat) : ∀ n, ((List.range n).map (fun i => q + (if i < r then 1 else 0))).sum = n * q + min n r := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.succ_mul]
      split <;> omega

/-- The equal parts add up to the debt, to the cent. -/
theorem parts_add_up (debt n : Nat) (h : 0 < n) : ((List.range n).map (equalPart debt n)).sum = debt := by
  have e : (equalPart debt n) = fun i => debt / n + (if i < debt % n then 1 else 0) := rfl
  rw [e, sum_parts]
  have a := Nat.div_add_mod debt n
  have b := Nat.mod_lt debt h
  have c : min n (debt % n) = debt % n := Nat.min_eq_right (Nat.le_of_lt b)
  rw [c]
  exact a

/-- Two tenants who sign the same lease without a word on it owe half the rent each. -/
theorem two_debtors_example :
    claimAgainstOne (plurality false false) (euros 900) 2 0 = euros 450 ∧ claimAgainstOne (plurality true false) (euros 900) 2 0 = euros 900 := by decide

/-- To whom the debtor pays when several creditors can each claim the whole. [CC art. 1142] «El deudor puede pagar la deuda a cualquiera de los acreedores solidarios; pero, si hubiere sido judicialmente demandado por alguno, a éste deberá
    hacer el pago.» -/
def mayPayTo (suedBy : Option Nat) (creditor : Nat) : Bool :=
  match suedBy with
  | none => true
  | some c => c == creditor

/-- Whether the creditor can still turn to another debtor. [CC art. 1144] «El acreedor puede dirigirse contra cualquiera de los deudores solidarios o contra todos ellos simultáneamente. Las reclamaciones entabladas contra uno no serán obstáculo
    para las que posteriormente se dirijan contra los demás, mientras no resulte cobrada la deuda por completo.»
    [CC art. 1141] «Las acciones ejercitadas contra cualquiera de los deudores solidarios perjudicarán a todos éstos.» -/
def mayTurnToAnother (debt collected : NatCents) : Bool := decide (collected < debt)

/-- What `part` weighs in the end among the solvent debtors, whose parts add up to `solvent`; `part` ≤ `solvent`. Fractions of a cent are dropped.
    [CC art. 1145] «El pago hecho por uno de los deudores solidarios extingue la obligación. El que hizo el pago sólo puede reclamar de sus codeudores la parte que a cada uno corresponda, con los intereses del anticipo. La falta de
    cumplimiento de la obligación por insolvencia del deudor solidario será suplida por sus codeudores, a prorrata de la deuda de cada uno.» -/
def burden (debt solvent part : NatCents) : NatCents := debt * part / solvent

/-- Who paid the whole never recovers more than he paid. -/
theorem recourse_never_exceeds (debt solvent : Nat) (h : 0 < solvent) (parts : List Nat) (hs : parts.sum = solvent) :
    (parts.map (burden debt solvent)).sum ≤ debt := by
  have key : ∀ l : List Nat, (l.map (burden debt solvent)).sum * solvent ≤ debt * l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
        have := Nat.div_mul_le_self (debt * p) solvent
        exact Nat.add_le_add this ih
  have := key parts
  rw [hs] at this
  exact Nat.le_of_mul_le_mul_right this h

/-- An insolvent codebtor makes the part of every other heavier, never lighter. -/
theorem insolvency_weighs_on_all (debt part s t : Nat) (h : s ≤ t) (hs : 0 < s) : burden debt t part ≤ burden debt s part :=
  Nat.div_le_div_left h hs

/-- A debt of 9 000 euros among three in equal parts, one of them insolvent: the other two bear 4 500 each. -/
theorem insolvent_codebtor_example :
    burden (euros 9000) (euros 9000) (euros 3000) = euros 3000 ∧ burden (euros 9000) (euros 6000) (euros 3000) = euros 4500 := by decide

/-- A debt that cannot be divided, without joint liability. [CC art. 1139] «Si la división fuere imposible, sólo perjudicarán al derecho de los acreedores los actos colectivos de éstos y sólo podrá hacerse efectiva la deuda procediendo contra todos
    los deudores. Si alguno de éstos resultare insolvente, no estarán los demás obligados a suplir su falta.»
    [CC art. 1150] «La obligación indivisible mancomunada se resuelve en indemnizar daños y perjuicios desde que cualquiera de los deudores falta a su compromiso.» «Los deudores que hubiesen estado dispuestos a cumplir los suyos, no contribuirán a la
    indemnización con más cantidad que la porción correspondiente del precio de la cosa o del servicio en que consistiere la obligación.» -/
def insolvencyBorneByOthers : Plurality → Bool
  | .separate => false
  | .jointAndSeveral => true

def mustSueAll (p : Plurality) (divisible : Bool) : Bool := p == .separate && !divisible

/-- What a creditor with joint and several rights did with the debt, and what a debtor can still owe to his fellows.
    [CC art. 1143] «La novación, compensación, confusión o remisión de la deuda, hechas por cualquiera de los acreedores solidarios o con cualquiera de los deudores de la misma clase, extinguen la obligación, sin perjuicio de lo dispuesto en el
    artículo 1.146. El acreedor que haya ejecutado cualquiera de estos actos, así como el que cobre la deuda, responderá a los demás de la parte que les corresponde en la obligación.»
    [CC art. 1146] «La quita o remisión hecha por el acreedor de la parte que afecte a uno de los deudores solidarios, no libra a éste de su responsabilidad para con los codeudores, en el caso de que la deuda haya sido totalmente pagada por
    cualquiera de ellos.» -/
def stillOwesCodebtors (partRemittedByCreditor wholeDebtPaidByAnother : Bool) (part : NatCents) : NatCents :=
  if partRemittedByCreditor && !wholeDebtPaidByAnother then 0 else part

/-- What one of several creditors, each entitled to the whole, does with the claim. -/
inductive CreditorAct where
  | usefulToAll
  /-- Forgives, renews, sets off or merges the debt. -/
  | disposesOfDebt
  deriving DecidableEq, Repr

/-- [CC art. 1141] «Cada uno de los acreedores solidarios puede hacer lo que sea útil a los demás, pero no lo que les sea perjudicial.» -/
def creditorMayAct : CreditorAct → Bool
  | .usefulToAll => true
  | .disposesOfDebt => false

/-- By art. 1143, quoted above, the debt ends all the same, and he owes the others their parts. -/
def debtEndsBy : CreditorAct → Bool
  | .usefulToAll => false
  | .disposesOfDebt => true

/-- FINDING: art. 1141 denies one of several creditors every act that harms the others, and two articles later his remission extinguishes the whole debt. The two agree only if the first speaks among the creditors and the second towards the debtor: the others lose the debtor and keep
    a claim against their fellow, who may have nothing. It rests on counting a remission as harmful to them. -/
theorem forbidden_and_effective : creditorMayAct .disposesOfDebt = false ∧ debtEndsBy .disposesOfDebt = true := ⟨rfl, rfl⟩

/-- Relief from the creditor is worth nothing against a codebtor who had to pay everything. -/
theorem release_does_not_bind_codebtors (r : Bool) (p : NatCents) : stillOwesCodebtors r true p = p := by cases r <;> rfl

/-- Whose defence a debtor with joint and several liability raises. -/
inductive Defence where
  | fromTheObligation | ownPersonal | personalOfAnother
  deriving DecidableEq, Repr

/-- How much of the claim a well-founded defence defeats. [CC art. 1148] «El deudor solidario podrá utilizar, contra las reclamaciones del acreedor, todas las excepciones que se deriven de la naturaleza de la obligación y las que le sean personales. De
    las que personalmente correspondan a los demás sólo podrá servirse en la parte de deuda de que éstos fueren responsables.» -/
def defeated (d : Defence) (debt partOfOther : NatCents) : NatCents :=
  match d with
  | .fromTheObligation | .ownPersonal => debt
  | .personalOfAnother => min debt partOfOther

/-- The minority of a codebtor lowers the claim against the others by his part and no more. -/
theorem defence_of_another_is_partial (debt part : Nat) (h : part < debt) : defeated .personalOfAnother debt part < defeated .ownPersonal debt part := by
  exact Nat.lt_of_le_of_lt (Nat.min_le_right debt part) h

/-- The thing perishes among several debtors: `faultOfAny`. [CC art. 1147] «Si la cosa hubiese perecido o la prestación se hubiese hecho imposible sin culpa de los deudores solidarios, la obligación quedará extinguida. Si hubiese mediado culpa de parte de
    cualquiera de ellos, todos serán responsables, para con el acreedor, del precio y de la indemnización de daños y abono de intereses, sin perjuicio de su acción contra el culpable o negligente.» -/
def innocentStillLiable (faultOfAny : Bool) : Bool := faultOfAny

end SpanishLaw.Civil.Obligations
