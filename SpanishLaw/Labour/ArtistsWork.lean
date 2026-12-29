import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Artists and the technical staff of shows

Special employment relation of Real Decreto 1435/1985, as changed in 2022 (Real Decreto-ley 5/2022). Where it is silent the Workers' Statute applies.

COVERS RD:1985:1435 1-10, 12
LEFT OUT RD:1985:1435 11: courts
LEFT OUT RD:1985:1435 1, 2, 3: list of trades, foreign workers, information in writing
LEFT OUT RD:1985:1435 7, 12: what counts as pay, and the old regulations that still apply by trade
-/

namespace SpanishLaw.Labour.ArtistsWork

open SpanishLaw.Core

/-- Who is within it: artists, and technical or auxiliary staff tied directly to the show, but not for permanent tasks of the firm. Private performances are out.
    [RD:1985:1435 art. 1] «por cuenta y dentro del ámbito de organización y dirección de aquel a cambio de una retribución» «siempre que no se trate de actividades que se desarrollen de forma estructural o permanente por la empresa, aunque sean de modo cíclico» «Las actuaciones artísticas en
    un ámbito privado estarán excluidas de la presente regulación, sin perjuicio del carácter laboral que pueda corresponder a la contratación» -/
inductive Worker where
  | artist | technician (tiedToTheShow permanentTaskOfFirm : Bool)
  deriving DecidableEq, Repr
def Worker.covered (privatePerformance : Bool) : Worker → Bool
  | .artist => !privatePerformance
  | .technician t p => !privatePerformance && t && !p

/-- Under sixteen: only with a written permission of the labour authority for that show, asked by the legal representatives, with the child's own consent if he has judgement enough.
    [RD:1985:1435 art. 2] «podrá autorizar excepcionalmente la participación de menores de dieciséis años en espectáculos públicos, siempre que dicha participación no suponga peligro para su salud física ni para su formación profesional y humana» «requiriéndose también el previo consentimiento del
    menor, si tuviere suficiente juicio» «deberá constar por escrito, especificando el espectáculo o la actuación para la que se concede» -/
def mayPerform (age : Nat) (permissionForThisShow childConsents childHasJudgement : Bool) : Bool := decide (16 ≤ age) || (permissionForThisShow && (childConsents || !childHasJudgement))

/-! ## Contract -/

/-- Longest trial in days, if agreed in writing, by the length of the contract; none up to ten days. `none` for the length: indefinite. Whether a contract is "of more than" so many months is told from its dates.
    [RD:1985:1435 art. 4] «Podrá concertarse por escrito un período de prueba en los contratos de duración superior a diez días. La duración del período de prueba no podrá exceder de cinco días en los contratos de duración no superior a dos meses; de diez días en los de duración no superior a seis meses, y de
    quince días en los restantes.» -/
def longestTrial (start : Date) (last : Option Date) : Nat := match last with
  | none => 15
  | some l =>
    if l < start.addDays 10 then 0
    else if l < start.addMonths 2 then 5
    else if l < start.addMonths 6 then 10
    else 15

/-- A limited contract needs a temporary need of the firm, written down with its circumstances and its bearing on the length. Otherwise the worker is permanent; so also without registration in the social security.
    [RD:1985:1435 art. 5] «solo se celebrará para cubrir necesidades temporales de la empresa» «será necesario que se especifiquen con precisión en el contrato la causa habilitante de la contratación temporal, las circunstancias concretas que la justifican y su conexión con la duración prevista» «Las personas
    contratadas incumpliendo lo establecido en este artículo adquirirán la condición de fijas. Igualmente adquirirán la condición de fijas las personas trabajadoras que no hubiesen sido dadas de alta en la Seguridad Social o en los supuestos de encadenamiento de contratos de duración determinada» «salvo que se
    trate de actividades estructurales o permanentes del empleador»
    [RD:1985:1435 art. 3] «deberán constar por escrito, cualquiera que sea su modalidad y duración» -/
structure Limited where
  temporaryNeed : Bool
  causeWritten : Bool
  registered : Bool
  chainedBeyondLimit : Bool
  deriving DecidableEq, Repr
def Limited.isPermanent (c : Limited) : Bool := !c.temporaryNeed || !c.causeWritten || !c.registered || c.chainedBeyondLimit

def extensionValid (needGoesOn : Bool) : Bool := needGoesOn

/-- Exclusive engagement: only if written in the contract; the artist cannot end it alone, and pays damages if he breaks it, which the court can reduce.
    [RD:1985:1435 art. 6] «El pacto de plena dedicación, del que debe quedar expresa constancia en el contrato, no podrá ser rescindido unilateralmente por el artista durante su vigencia.» «salvo expresa previsión en el contrato, será fijada por el órgano judicial competente» «no pudiendo, salvo en caso de
    sanción, ser excluidos de los ensayos» «ello, no obstante, el órgano judicial podrá moderar la cuantía» -/
def exclusivityBinds (writtenInContract : Bool) : Bool := writtenInContract

/-- Rehearsals are working time and always paid.
    [RD:1985:1435 art. 8] «el tiempo en que está bajo las órdenes de la Empresa, a efectos de ensayo o de grabación de actuaciones. Quedará excluida, en todo caso, la obligatoriedad de realización de ensayos gratuitos.» -/
def payForRehearsal (hours : Nat) (hourly : NatCents) : NatCents := hours * hourly

/-- Weekly rest: a day and a half; it can be split, but 24 hours in a row stay, unless an individual or collective agreement gathers the rests over up to four weeks. `weeks`: over how many weeks the rest is gathered, 1 without such an agreement; `restHours`: rest in all of them.
    [RD:1985:1435 art. 9] «un descanso mínimo semanal de día y medio» «podrá fraccionarse, respetando, en todo caso, un descanso mínimo ininterrumpido de veinticuatro horas, salvo que, mediante pacto individual o colectivo, se estableciera la acumulación por períodos de hasta cuatro semanas» «cuya duración mínima
    será de treinta días naturales» -/
def restValid (weeks restHours longestStretch : Nat) (gatheredByAgreement : Bool) : Bool :=
  decide (36 * weeks ≤ restHours) && if gatheredByAgreement then decide (weeks ≤ 4) else decide (weeks = 1) && decide (24 ≤ longestStretch)

/-! ## End of a limited contract -/

/-- Contract of more than a number of months, by its first and last day. -/
def lastsMoreThan (months : Nat) (start last : Date) : Bool := decide (start.addMonths months ≤ last)

/-- Days of pay for a year of service: twelve, or twenty for the whole time if the contract with its extensions lasts more than eighteen months.
    [RD:1985:1435 art. 10] «la parte proporcional de la cantidad que resultaría de abonar doce días de salario por cada año de servicio, o la superior fijada en convenio colectivo o contrato individual» «sea superior a dieciocho meses, la indemnización a abonar será, como mínimo, de una cuantía equivalente a la parte
    proporcional de la cantidad que resultaría de abonar veinte días de salario por cada año de servicio» -/
def daysPerYear (start last : Date) : Nat := if lastsMoreThan 18 start last then 20 else 12

/-- Days of service, first and last day included. -/
def serviceDays (start last : Date) : Nat := (last.toEpochDays - start.toEpochDays + 1).toNat

/-- The least sum; a collective agreement or the contract can give more. Reading adopted: a year is 365 days. -/
def compensation (dailyWage : NatCents) (start last : Date) : NatCents := daysPerYear start last * dailyWage * serviceDays start last / 365

/-- One day over eighteen months raises the rate for the whole time by two thirds. At 100 euros a day: 1,795.06 euros for eighteen months to the day, 2,997.26 for a day more. -/
theorem cliff_at_eighteen_months : compensation (euros 100) ⟨2025, 1, 1⟩ ⟨2026, 6, 30⟩ = 179506 ∧ compensation (euros 100) ⟨2025, 1, 1⟩ ⟨2026, 7, 1⟩ = 299726 := by decide

/-- Notice that the firm owes, without an agreement on it: `none` for no duty, else days or a month.
    [RD:1985:1435 art. 10] «la empresa deberá preavisar la extinción del contrato a la persona afectada con diez días de antelación, si su duración ha sido superior a tres meses; con quince días si ha sido superior a seis meses, y con un mes si ha sido superior a un año. El incumplimiento de esta obligación por parte
    del empresario dará lugar al abono a la persona trabajadora de una indemnización equivalente al salario de los días en que dicho plazo se hubiera incumplido.» -/
inductive Notice where
  | days (n : Nat) | oneMonth
  deriving DecidableEq, Repr
def noticeDue (start last : Date) : Option Notice :=
  if lastsMoreThan 12 start last then some .oneMonth
  else if lastsMoreThan 6 start last then some (.days 15)
  else if lastsMoreThan 3 start last then some (.days 10)
  else none

def noticeMissing (dailyWage : NatCents) (due daysGiven : Nat) : NatCents := (due - daysGiven) * dailyWage

/-- Only the firm owes notice; without an agreement there is none for contracts up to three months. -/
theorem short_contracts_without_notice : noticeDue ⟨2026, 1, 1⟩ ⟨2026, 3, 31⟩ = none ∧ noticeDue ⟨2026, 1, 1⟩ ⟨2026, 4, 1⟩ = some (.days 10) := by decide

/-- A contract never begun is judged by the Civil Code; one begun and broken by labour law.
    [RD:1985:1435 art. 10] «Por inejecución total se entenderán aquellos supuestos en los que ni siquiera hubiera empezado a realizarse el trabajo que constituye la prestación pactada.» -/
inductive Law where
  | civilCode | labourLaw
  deriving DecidableEq, Repr
def lawOfBreach (workBegun : Bool) : Law := if workBegun then .labourLaw else .civilCode

/-! ## Worked cases -/

example : longestTrial ⟨2026, 3, 1⟩ (some ⟨2026, 3, 10⟩) = 0 ∧ longestTrial ⟨2026, 3, 1⟩ (some ⟨2026, 3, 11⟩) = 5 ∧ longestTrial ⟨2026, 3, 1⟩ (some ⟨2026, 5, 1⟩) = 10 ∧ longestTrial ⟨2026, 3, 1⟩ none = 15 := by decide
example : noticeDue ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ = some (.days 15) ∧ noticeDue ⟨2025, 1, 1⟩ ⟨2026, 1, 1⟩ = some .oneMonth := by decide
/-- Four weeks of rest taken together: 144 hours. -/
example : restValid 4 144 144 true = true ∧ restValid 4 100 100 true = false ∧ restValid 1 36 20 false = false := by decide
example : (Limited.mk true false true false).isPermanent = true := by decide

end SpanishLaw.Labour.ArtistsWork
