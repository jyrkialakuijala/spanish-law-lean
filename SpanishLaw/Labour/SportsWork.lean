import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Professional sportspeople

Special employment relation of Real Decreto 1006/1985. Where it is silent the Workers' Statute applies.

COVERS RD:1985:1006 1-18, 6-bis, 7-bis, 10-bis, 12-bis, 18-bis, 21
LEFT OUT RD:1985:1006 7-bis, 10-bis, 12-bis, 18-bis: leave for care and equality plans as in the common law; see `ParentsAndLeave`, `EqualityPlans`
LEFT OUT RD:1985:1006 8, 12, 21: pay, suspension and gaps follow the Workers' Statute
LEFT OUT RD:1985:1006 19, 20: courts and authorities
LEFT OUT RD:1985:1006 1, 2, 3, 4: rules of the game, foreign players, training contracts, military service
LEFT OUT RD:1985:1006 7, 9, 17, 18: what a collective agreement can add on image, travel, sanctions and representation
LEFT OUT RD:1985:1006 13: social security beside the compensation
-/

namespace SpanishLaw.Labour.SportsWork

open SpanishLaw.Core

/-! ## Who -/

/-- [RD:1985:1006 art. 1] «en virtud de una relación establecida con carácter regular, se dediquen voluntariamente a la práctica del deporte por cuenta y dentro del ámbito de organización y dirección de un club o entidad deportiva a cambio de una retribución» «percibiendo de
    éste solamente la compensación de los gastos derivados de su práctica deportiva» «Las actuaciones aisladas para un empresario u organizador de espectáculos públicos» «no serán de aplicación a las relaciones entre los deportistas profesionales y las Federaciones Nacionales
    cuando aquéllos se integren en equipos, representaciones o selecciones organizadas por las mismas» -/
structure Player where
  regular : Bool
  underTheClubsDirection : Bool
  paid : Bool
  onlyExpenses : Bool
  forNationalTeam : Bool
  deriving DecidableEq, Repr
def Player.isProfessional (p : Player) : Bool := p.regular && p.underTheClubsDirection && p.paid && !p.onlyExpenses && !p.forNationalTeam

theorem amateur_with_expenses_out (p : Player) (h : p.onlyExpenses = true) : p.isProfessional = false := by simp [Player.isProfessional, h]

/-! ## Contract -/

/-- In writing, always for a limited time, renewed only by a new agreement when it ends, unless a collective agreement lets the contract say otherwise.
    [RD:1985:1006 art. 3] «El contrato se formalizará por escrito»
    [RD:1985:1006 art. 6] «será siempre de duración determinada» «mediante sucesivos acuerdos al vencimiento del término originalmente pactado» «Solamente si un convenio colectivo así lo estableciere podrá acordarse en los contratos individuales un sistema de prórrogas diferente» -/
inductive Renewal where
  | newAgreementAtTheEnd | automaticClause | optionOfOneParty
  deriving DecidableEq, Repr
def Renewal.valid (collectiveAgreementAllowsIt : Bool) : Renewal → Bool
  | .newAgreementAtTheEnd => true
  | _ => collectiveAgreementAllowsIt

theorem club_option_needs_agreement : Renewal.optionOfOneParty.valid false = false := rfl

/-- The one renewal by force of law, since 2024: a year more if the player is pregnant or adopting during the last year of the contract, whenever that state began. For an adoption `began` is the day when decision and certificate of fitness were there. The player may refuse the renewal, the club may not. The text does not say whether a partner's
    pregnancy counts; only the player's own is meant here.
    [RD:1985:1006 art. 6-bis] «En caso de embarazo, o de estar en proceso de adopción, en este último caso habiendo superado la resolución y el certificado de idoneidad» «tendrán derecho a ampliar el contrato un año, prorrogándolo automáticamente, cuando se trate del último año de contrato» «podrán desistir de la renovación
    contractual» -/
def endWithPregnancy (contractEnd began ended : Date) (playerRefuses : Bool) : Date :=
  if decide (began ≤ contractEnd) && decide (contractEnd < ended.addYears 1) && !playerRefuses then contractEnd.addYears 1 else contractEnd

/-- A pregnancy that begins thirteen months before the end reaches into the last year and counts; one that is over before the last year does not. -/
theorem only_in_the_last_year : endWithPregnancy ⟨2027, 6, 30⟩ ⟨2026, 5, 30⟩ ⟨2027, 2, 20⟩ false = ⟨2028, 6, 30⟩ ∧ endWithPregnancy ⟨2027, 6, 30⟩ ⟨2025, 9, 1⟩ ⟨2026, 6, 1⟩ false = ⟨2027, 6, 30⟩ := by decide

/-- During pregnancy and after the birth the club must let the player stay in the life of the team as far as she wishes, but for a risk in pregnancy or nursing.
    [RD:1985:1006 art. 12-bis] «las empresas deportivas permitirán la permanencia de la persona trabajadora en aquellos aspectos de la dinámica de equipo en que desee participar, tanto durante el embarazo como después del nacimiento, siempre que se trate de una decisión voluntaria y salvo que ello pudiera constituir un riesgo durante el embarazo o la lactancia»
    [RD:1985:1006 art. 7-bis] «compatibilizar el entrenamiento con la atención al menor, incluidos los desplazamientos» -/
def mustLetTakePart (playerWishes riskInPregnancyOrNursing : Bool) : Bool := playerWishes && !riskInPregnancyOrNursing

/-- [RD:1985:1006 art. 5] «Podrá concertarse por escrito un período de prueba, cuya duración no podrá exceder de tres meses» -/
def trialValid (written : Bool) (months : Nat) : Bool := written && decide (months ≤ 3)

/-- A player may be left out of matches, never out of training, but for a sanction or an injury.
    [RD:1985:1006 art. 7] «tienen derecho a la ocupación efectiva, no pudiendo, salvo en caso de sanción o lesión, ser excluidos de los entrenamientos y demás actividades instrumentales o preparatorias» -/
def mayExcludeFromTraining (sanction injury : Bool) : Bool := sanction || injury

/-- Rest and holidays.
    [RD:1985:1006 art. 10] «un descanso mínimo semanal de día y medio, que será fijado de mutuo acuerdo, y que no coincidirá con los días en que haya de realizarse ante el público la prestación profesional» «podrá computarse como equivalente a treinta y seis horas» «unas vacaciones
    anuales retribuidas de treinta días naturales»
    [RD:1985:1006 art. 9] «No se computarán a efectos de duración máxima de la jornada los tiempos de concentración previos a la celebración de competiciones o actuaciones deportivas, ni los empleados en los desplazamientos» -/
def weeklyRestHours : Nat := 36
def holidayDays : Nat := 30

inductive Time where
  | match_ | training | campBeforeMatch | travel
  deriving DecidableEq, Repr
def Time.countsAsWork : Time → Bool
  | .match_ | .training => true
  | _ => false

/-- What the club may punish, and how.
    [RD:1985:1006 art. 17] «En ningún caso podrán imponerse sanciones por actuaciones o conductas extradeportivas, salvo que repercutan grave y negativamente en el rendimiento profesional del deportista o menoscaben de forma notoria la imagen del club o entidad deportiva. No podrán
    tampoco imponerse sanciones que consistan en la reducción de la duración de las vacaciones o en cualquier otra minoración del derecho al descanso del deportista.» «podrá comprender sanciones pecuniarias» -/
def punishable (breachInTheSport gravelyHurtsPerformance notoriouslyHurtsImage : Bool) : Bool := breachInTheSport || gravelyHurtsPerformance || notoriouslyHurtsImage

inductive Sanction where
  | fineProvidedByAgreement | suspension | lessHoliday | lessRest
  deriving DecidableEq, Repr
def Sanction.allowed : Sanction → Bool
  | .lessHoliday | .lessRest => false
  | _ => true

/-- Here a club can fine its employee, if the collective agreement provides it; the common law forbids fines out of the wage.
    [RDLEG:2015:2 art. 58] «No se podrán imponer sanciones que consistan en la reducción de la duración de las vacaciones u otra minoración de los derechos al descanso del trabajador o multa de haber.» -/
def Sanction.allowedInCommonLaw : Sanction → Bool
  | .suspension => true
  | _ => false
theorem fines_only_in_sport (s : Sanction) : s.allowed ≠ s.allowedInCommonLaw ↔ s = .fineProvidedByAgreement := by cases s <;> decide

/-! ## Loan to another club -/

/-- Needs the player's express consent, and may not last longer than his contract. If he was not used in official competition for a whole season the club must agree to a loan.
    [RD:1985:1006 art. 11] «con el consentimiento expreso de éste» «deberá consentir la cesión temporal del deportista a otro club o entidad deportiva cuando a lo largo de toda una temporada no hayan sido utilizados sus servicios para participar en competición oficial ante el público» «no podrá
    exceder del tiempo que reste de vigencia del contrato» «respondiendo ambos solidariamente del cumplimiento de las obligaciones laborales y de Seguridad Social» -/
def loanValid (playerConsents : Bool) (loanEnd contractEnd : Date) : Bool := playerConsents && decide (loanEnd ≤ contractEnd)
def clubMustConsent (unusedAWholeSeason : Bool) : Bool := unusedAWholeSeason

/-- The player's share.
    [RD:1985:1006 art. 11] «no podrá ser inferior al 15 por 100 bruto de la cantidad estipulada» «una cantidad equivalente a una mensualidad de sus retribuciones periódicas, más una doceava parte de los complementos de calidad y cantidad de trabajo percibidos durante el último año» -/
inductive Loan where
  | forMoney (price : NatCents) (agreedShare : Option NatCents)
  | exchange (monthlyPay supplementsLastYear : NatCents) (agreed : Option NatCents)
  | free
  deriving DecidableEq, Repr
/-- Rounded up, as it is a least sum. -/
def fifteenPercent (price : NatCents) : NatCents := (1500 * price + 9999) / 10000
def Loan.playerGets : Loan → NatCents
  | .forMoney p a => max (fifteenPercent p) (a.getD 0)
  | .exchange m s a => max (m + s / 12) (a.getD 0)
  | .free => 0

theorem share_floor (p : NatCents) (a : Option NatCents) : fifteenPercent p ≤ (Loan.forMoney p a).playerGets := Nat.le_max_left _ _

/-- Definitive transfer: what the parties agree, and only without agreement at least 15 per cent.
    [RD:1985:1006 art. 13] «se estará a lo que las partes pacten sobre condiciones económicas de conclusión del contrato; en ausencia de pacto la indemnización para el deportista no podrá ser inferior al 15 por 100 bruto de la cantidad estipulada» -/
def transferShare (price : NatCents) (agreed : Option NatCents) : NatCents := agreed.getD (fifteenPercent price)

/-- The fifteen per cent cannot be bargained away in a loan, but can in a transfer, which needs the player's agreement to end his contract. -/
theorem floor_only_for_loans : (Loan.forMoney (euros 1000000) (some 0)).playerGets = euros 150000 ∧ transferShare (euros 1000000) (some 0) = 0 := by decide

/-! ## End -/

/-- Least compensation for an unfair dismissal without going back: the court fixes it, weighing above all the pay lost until the end of the contract. Months of service under a year count in proportion; reading adopted: every month begun counts.
    [RD:1985:1006 art. 15] «de al menos dos mensualidades de sus retribuciones periódicas, más la parte proporcional correspondiente de los complementos de calidad y cantidad de trabajo percibidos durante el último año, prorrateándose por meses los períodos de tiempo inferiores a un año, por año de
    servicio» «especialmente la relativa a la remuneración dejada de percibir por el deportista a causa de la extinción anticipada de su contrato» «no dará derecho a indemnización alguna a favor del mismo» -/
def leastForUnfairDismissal (monthlyPayWithSupplements : NatCents) (monthsOfService : Nat) : NatCents := 2 * monthlyPayWithSupplements * monthsOfService / 12

/-- The agreed sum cannot be below the least one. Reading adopted: the floor also binds what the parties or the agreement fix; the text puts "at least" after the case without agreement. -/
def unfairDismissal (least : NatCents) (agreed courtFixes : Option NatCents) : NatCents := max least ((agreed.orElse fun _ => courtFixes).getD 0)

theorem unfair_floor (l : NatCents) (a c : Option NatCents) : l ≤ unfairDismissal l a c := Nat.le_max_left _ _

/-- The player leaves without fault of the club: he owes what was agreed or what the court fixes; the club that hires him within a year answers after him.
    [RD:1985:1006 art. 16] «dará a éste derecho, en su caso, a una indemnización que en ausencia de pacto al respecto fijará la Jurisdicción Laboral» «en el plazo de un año desde la fecha de extinción, contratase sus servicios con otro club o entidad deportiva, éstos serán responsables subsidiarios del pago de
    las obligaciones pecuniarias señaladas» «producirá los mismos efectos que el despido improcedente sin readmisión» -/
inductive Leaving where
  | withoutCause (agreedSum : Option NatCents)
  /-- for one of the breaches of art. 50 of the Workers' Statute, declared by a court -/
  | breachByClub
  deriving DecidableEq, Repr

inductive Debtor where
  | player | club
  deriving DecidableEq, Repr
def Leaving.debtor : Leaving → Debtor
  | .withoutCause _ => .player
  | .breachByClub => .club

def newClubAnswers (left hired : Date) : Bool := decide (left ≤ hired) && decide (hired ≤ left.addYears 1)

/-- A new club that waits a year and a day owes nothing, though the player still does. -/
theorem waiting_frees_the_new_club : newClubAnswers ⟨2026, 7, 1⟩ ⟨2027, 7, 1⟩ = true ∧ newClubAnswers ⟨2026, 7, 1⟩ ⟨2027, 7, 2⟩ = false := by decide

/-- A ground for ending written in the contract is valid unless it is a manifest abuse by the club.
    [RD:1985:1006 art. 13] «Por las causas válidamente consignadas en el contrato, salvo que las mismas constituyan manifiesto abuso de derecho por parte del club o entidad deportiva.» -/
def agreedGroundValid (manifestAbuseByClub : Bool) : Bool := !manifestAbuseByClub

/-- Death, or an injury that leaves the player permanently incapable for his trade or for all work, caused by the sport: at least six months' pay, beside social security.
    [RD:1985:1006 art. 13] «Por muerte o lesión que produzca en el deportista incapacidad permanente total o absoluta o gran invalidez.» «una indemnización, cuando menos, de seis mensualidades si la muerte o lesión tuvieran su causa en el ejercicio del deporte» -/
def injuryCompensation (monthlyPay : NatCents) (deathOrPermanentIncapacity causedBySport : Bool) : NatCents := if deathOrPermanentIncapacity && causedBySport then 6 * monthlyPay else 0

/-- Compensation for training between clubs when the contract has run out: only by collective agreement.
    [RD:1985:1006 art. 14] «mediante convenio colectivo se podrá pactar la existencia de una compensación por preparación o formación, correspondiendo al nuevo club su abono al de procedencia» -/
def trainingCompensationDue (collectiveAgreementProvides contractRanOut : Bool) : Bool := collectiveAgreementProvides && contractRanOut

/-! ## Worked cases -/

example : (Loan.forMoney (euros 200000) (some (euros 20000))).playerGets = euros 30000 := by decide
example : (Loan.exchange (euros 10000) (euros 24000) none).playerGets = euros 12000 := by decide
example : leastForUnfairDismissal (euros 5000) 30 = euros 25000 := by decide
example : loanValid true ⟨2027, 6, 30⟩ ⟨2027, 6, 30⟩ = true ∧ loanValid true ⟨2027, 7, 1⟩ ⟨2027, 6, 30⟩ = false := by decide

end SpanishLaw.Labour.SportsWork
