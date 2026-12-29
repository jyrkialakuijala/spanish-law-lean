import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Gambling: licence, who may play, credit, contract and account, prizes, bets between private persons

Ley 13/2011 for games of the whole State (in practice those on line), Real Decreto 1614/2011, 958/2020 and 176/2023, and Código Civil, articles 1798-1801.
Casinos, bingo halls and machines, and games of one community only, are under the laws of the communities.

COVERS L:2011:13 2-9, 13, 15, 39-43
COVERS RD:2011:1614 31, 33-39, 58, 60
COVERS RD:2020:958 13
COVERS RD:2023:176 3, 11, 14, 21, 23, 25, 27, 30
COVERS CC 1798-1801
LEFT OUT L:2011:13 2: advertising raffles under the tax title
LEFT OUT L:2011:13 3: kinds of games
LEFT OUT L:2011:13 4: terms of the lotteries and duties of their operators
LEFT OUT L:2011:13 7: conditions of the permit to advertise
LEFT OUT L:2011:13 7-bis: contents of advertisements
LEFT OUT L:2011:13 9: end of the licence, permits of the communities for premises
LEFT OUT L:2011:13 13: other grounds of exclusion of an operator
LEFT OUT L:2011:13 15: sanctions by the authority besides
LEFT OUT RD:2011:1614 31: sanctions by the authority besides
LEFT OUT RD:2011:1614 36: raising the limits
LEFT OUT RD:2011:1614 37, 38: rules of the means of payment
LEFT OUT RD:2011:1614 60: entries made by a third person, a court or a community
LEFT OUT RD:2023:176 25: internal protocols of the operator
-/

namespace SpanishLaw.Public.Gambling

open SpanishLaw.Core

/-! ## What is a game, and who may offer it -/

/-- The three marks: a stake, an uncertain event that depends on chance in some measure, a transfer between those who take part.
    [L:2011:13 art. 3] «toda actividad en la que se arriesguen cantidades de dinero u objetos económicamente evaluables en cualquier forma sobre resultados futuros e inciertos, dependientes en alguna medida del azar, y que permitan su transferencia entre los participantes, con independencia de que predomine en ellos el grado de destreza de los jugadores»
    [L:2011:13 art. 2] «Las rifas y concursos, en los que la participación se realiza mediante una contraprestación económica.» «Las combinaciones aleatorias con fines publicitarios o promocionales» (excluded) «Los juegos o competiciones de puro ocio, pasatiempo o recreo que constituyan usos sociales» (excluded) -/
structure Activity where
  stake : Bool
  someChance : Bool
  transfer : Bool
  /-- Draw to promote goods, without a price for taking part. -/
  promotionalDraw : Bool
  socialPastimeWithoutProfit : Bool
  /-- Offered in the whole State, or from abroad to residents in Spain. -/
  wholeState : Bool
  deriving DecidableEq, Repr

def Activity.isGame (a : Activity) : Bool := a.stake && a.someChance && a.transfer
def Activity.underAct (a : Activity) : Bool := a.isGame && a.wholeState && !a.promotionalDraw && !a.socialPastimeWithoutProfit

/-- Whether it may be offered under this act; `none` for a game of one community only, which its own law governs. `spanishLicence`: licence or permit, for lotteries of the whole State the designation by law ([L:2011:13 art. 4] «Las loterías de ámbito estatal quedarán reservadas a los operadores designados por la Ley.»). What is excluded from the act is free as far as this act goes. A licence of another State is not enough, and the licence cannot be handed to others; a kind of game without rules is forbidden.
    [L:2011:13 art. 9] «queda sometido a la previa obtención del correspondiente título habilitante» «tendrá la consideración legal de prohibida» «Los títulos habilitantes otorgados por otros Estados no serán válidos en España.» «no podrán ser objeto de cesión o de explotación por terceras personas» [L:2011:13 art. 5] «Cualquier modalidad de juego no regulada se considerará prohibida.»
    [L:2011:13 art. 13] «las personas jurídicas con forma de sociedad anónima que tengan como único objeto social la organización, comercialización y explotación de juegos» -/
def Activity.lawful (a : Activity) (spanishLicence kindRegulated : Bool) : Option Bool :=
  if a.underAct then some (spanishLicence && kindRegulated)
  else if a.isGame && !a.wholeState then none
  else some true

theorem foreign_licence_not_enough (a : Activity) (h : a.underAct = true) (r : Bool) : a.lawful false r = some false := by simp [Activity.lawful, h]

/-- A raffle with paid tickets within one community: this act does not decide. -/
theorem local_raffle_not_decided (s r : Bool) : Activity.lawful ⟨true, true, true, false, false, false⟩ s r = none := by simp [Activity.lawful, Activity.underAct, Activity.isGame]

/-! ## Who may play -/

inductive Player where
  | anyAdult
  | minor
  | incapacitated
  /-- On the register, at his own wish or by judgment. -/
  | selfProhibited
  /-- In the games of that operator only: large shareholders, managers, employees who work on the games. -/
  | operatorStaffOrOwner
  /-- Spouse, partner, parent or child, for the same games. -/
  | relativeOfThose
  /-- Athlete, coach, referee or club manager, for a bet on that event. -/
  | takesPartInEvent
  /-- Head and inspectors of the authority, and the spouse, partner, parents and children of its president, members and directors. -/
  | regulator
  deriving DecidableEq, Repr

/-- [L:2011:13 art. 6] «Los menores de edad y los incapacitados legalmente o por resolución judicial, de acuerdo con lo que establezca la normativa civil.» «Las personas que voluntariamente hubieren solicitado que les sea prohibido el acceso al juego o que lo tengan prohibido por resolución judicial firme.» «así como sus cónyuges o personas con las que convivan, ascendientes y descendientes en primer grado, en los juegos que gestionen o exploten aquéllos» «Los deportistas, entrenadores u otros participantes directos en el acontecimiento» -/
def Player.mayPlay : Player → Bool
  | .anyAdult => true
  | _ => false

/-- Whether the operator may pay the prize: not to a minor, a person on the register, or anybody else who was forbidden to play; for lottery tickets to bearer there are other rules.
    [RD:2011:1614 art. 38] «no están incursos en ninguna causa de prohibición subjetiva de las referidas en las letras a), b) y c) del número segundo del artículo 6» «El operador únicamente podrá abonar los premios obtenidos por los participantes que no estuvieran incursos en prohibición subjetiva.»
    [L:2011:13 art. 15] «A cobrar los premios que les pudieran corresponder en el tiempo y forma establecidos» -/
def Player.mayBePaid : Player → Bool
  | .anyAdult => true
  | _ => false

/-- The operator alone is punished when a minor or a self-prohibited person plays; the others who may not play are punished themselves.
    [L:2011:13 art. 41] «La participación en actividades de juego, contraviniendo las prohibiciones establecidas en el artículo 6.2, letras c), d), e), f), g) y h), de esta Ley.» [L:2011:13 art. 40] «Permitir el acceso a la actividad de juego a las personas que lo tienen prohibido, de conformidad con el artículo 6 de esta Ley, siempre que la entidad explotadora de juegos conozca o deba conocer la concurrencia de tales prohibiciones.» -/
def Player.punished : Player → Bool
  | .anyAdult | .minor | .incapacitated | .selfProhibited => false
  | _ => true

/-- A minor or a self-prohibited person who was let in is not punished, but the prize may not be paid to him. On giving back the stake the act and the decrees here say nothing; article 1798 of the civil code lets a minor claim back what he has paid (`paidBack`). -/
theorem excluded_player_cannot_win : Player.mayBePaid .minor = false ∧ Player.punished .minor = false ∧ Player.mayBePaid .selfProhibited = false ∧ Player.punished .selfProhibited = false := by decide

/-- Entry at one's own wish: made within three days, without end, and it can be taken off after six months. [RD:2011:1614 art. 58] «como máximo, en los tres días siguientes a la recepción de la solicitud» [RD:2011:1614 art. 60] «lo serán por tiempo indefinido. No obstante, a petición del interesado podrá solicitarse la cancelación de la inscripción una vez transcurridos seis meses desde la práctica de la misma.» -/
def mayAskRemoval (entered today : Date) : Bool := decide (civilExpiry entered (.months 6) < today)

theorem removal_example : mayAskRemoval ⟨2026, 3, 10⟩ ⟨2026, 9, 10⟩ = false ∧ mayAskRemoval ⟨2026, 3, 10⟩ ⟨2026, 9, 11⟩ = true := by decide

/-! ## Contract, credit, account -/

/-- A game contract needs express acceptance, also of every later change; the operator proves it.
    [RD:2011:1614 art. 31] «tiene la naturaleza de los contratos de adhesión y se formalizará por la aceptación expresa del participante» «la prueba de ésta y su conservación corresponderá en todo caso al operador de juego» «El participante deberá aceptar expresamente cualquier modificación posterior del contrato de juego.» [RD:2011:1614 art. 33] «Solicitar el consentimiento expreso del participante para la prórroga de la relación contractual en los supuestos de modificación unilateral del contrato» -/
def changeBinds (acceptedExpressly : Bool) : Bool := acceptedExpressly

/-- No credit from the operator, open or hidden. [L:2011:13 art. 8] «Los operadores no podrán conceder préstamos ni cualquier otra modalidad de crédito o asistencia financiera a los participantes.» [RD:2011:1614 art. 37] «no podrán encubrir la concesión de préstamos de ninguna clase ni de cualquier otra modalidad de crédito»
    Transfers between players and use of the account by others are forbidden. [RD:2011:1614 art. 34] «No ceder el registro de usuario a terceros, ni facilitar el uso no autorizado del mismo.» «No realizar transferencias a cuentas de juego de otros jugadores.» -/
inductive Dealing where
  | loanByOperator | playNowPayLater | cardOfPlayer | transferToOtherPlayer | accountLentToOther
  deriving DecidableEq, Repr

def Dealing.allowed : Dealing → Bool
  | .cardOfPlayer => true
  | _ => false

/-- The balance is the player's: transfer ordered within 24 hours at no cost. The money of the players stands on separate accounts. Records are kept six years.
    [RD:2011:1614 art. 35] «sin coste adicional alguno, el saldo de su cuenta de juego y el de los premios obtenidos» «en un plazo máximo de veinticuatro horas» [RD:2011:1614 art. 39] «Las cuentas serán exclusivas y diferenciadas del resto de cuentas» [RD:2011:1614 art. 33] «durante un periodo de seis años» -/
def payoutLate (hours : Nat) (exceptionalCauseNotified : Bool) : Bool := decide (24 < hours) && !exceptionalCauseNotified

def payoutFee : NatCents := 0

/-- Deposits: limits set by annex (input); the player may set lower ones at once. To go above those of the annex, or to be free of them, he needs tests, no risk behaviour in the last three months, and three months since the last raise; the operator may still refuse.
    [RD:2011:1614 art. 36] «Las peticiones deberán ser satisfechas de forma inmediata» «si no han transcurrido tres meses desde el último aumento de dichos límites» -/
def mayRaiseLimit (lastRaise : Option Date) (today : Date) (passedTests riskBehaviour : Bool) : Bool :=
  passedTests && !riskBehaviour && (match lastRaise with
    | none => true
    | some d => decide (civilExpiry d (.months 3) < today))

/-! ## Safer play -/

/-- Player as the operator has to class him. Net losses per week (Monday to Sunday) in euros over three weeks in a row; `young`: up to and including 25 years. The class ends after six weeks without such a loss.
    [RD:2023:176 art. 3] «pérdidas netas semanales iguales o superiores a 600 euros, durante tres semanas seguidas» «iguales o superiores a 200 euros semanales, durante tres semanas seguidas» -/
def intensive (young : Bool) (w1 w2 w3 : Nat) : Bool :=
  let floor := if young then 200 else 600
  decide (floor ≤ w1) && decide (floor ≤ w2) && decide (floor ≤ w3)

theorem one_quiet_week (y : Bool) (a c : Nat) : intensive y a 0 c = false := by cases y <;> simp [intensive]

/-- What is closed to intensive and to risk players, and to the young. The Supreme Court annulled paragraphs 1 and 3 of article 13 of the decree on advertising in 2024; they are not used.
    [RD:2023:176 art. 21] «no podrán depositar fondos utilizando tarjetas de crédito» [RD:2023:176 art. 30] «no podrán depositar fondos utilizando tarjetas de crédito» «solo podrán utilizar medios de pago nominativos y de su titularidad» [RD:2023:176 art. 27] «no podrán recibir ninguna clase de actividad promocional»
    [RD:2023:176 art. 11] «Queda prohibido que los participantes jóvenes reciban los servicios de atención especializada dirigida a la clientela privilegiada de un operador.» [RD:2023:176 art. 23] «no podrán recibir ningún tipo de actividad promocional cuyo objeto sea ajeno a la actividad de juego» [RD:2020:958 art. 13] «Queda prohibida cualquier clase de actividad promocional de un operador dirigida específicamente» -/
structure Standing where
  intensive : Bool
  risk : Bool
  young : Bool
  deriving DecidableEq, Repr

def Standing.creditCard (s : Standing) : Bool := !s.intensive && !s.risk
/-- For the young only those about the game itself. -/
def Standing.promotions (s : Standing) : Bool := !s.risk
def Standing.vipService (s : Standing) : Bool := !s.risk && !s.young

/-- Live betting: no fresh money during the event. Cents; a player who joins after the start has nothing to bet live. [RD:2023:176 art. 14] «no podrá exceder del importe del saldo que esa persona tenga en su cuenta de juego en el momento en que se inicie el evento» «se entenderá que el importe del saldo de libre disposición de la cuenta de juego es cero» -/
def liveBudget (joinedBeforeStart : Bool) (balanceAtStart wonOnThisEvent : Nat) : Nat := if joinedBeforeStart then balanceAtStart + wonOnThisEvent else wonOnThisEvent

/-! ## Fines -/

/-- [L:2011:13 art. 39] «careciendo del título habilitante correspondiente» «El impago injustificado y reiterado de los premios» [L:2011:13 art. 40] «La concesión de préstamos o cualquier otra modalidad de crédito a los participantes por parte de los operadores.» «El impago de los premios que correspondieren a los participantes en los juegos.» -/
inductive Offence where
  | noLicence | repeatedNonPayment | nonPayment | credit | admittingExcluded | playingThoughForbidden
  deriving DecidableEq, Repr

/-- Highest fine in euros and years of limitation. [L:2011:13 art. 42] «Multa de hasta cien mil euros.» «Multa de cien mil a un millón de euros.» «multa de un millón a cincuenta millones de euros» [L:2011:13 art. 43] «Las infracciones muy graves prescribirán a los cuatro años, las graves a los dos años y las leves al año.» -/
def Offence.fineAndYears : Offence → Nat × Nat
  | .noLicence | .repeatedNonPayment => (50000000, 4)
  | .nonPayment | .credit | .admittingExcluded => (1000000, 2)
  | .playingThoughForbidden => (100000, 1)

/-! ## Bets and games between private persons -/

/-- Outside licensed play. Games of chance give no action; games of skill for the body do. The code names no games of the mind, such as chess; they are not here.
    [CC art. 1798] «La ley no concede acción para reclamar lo que se gana en un juego de suerte, envite o azar; pero el que pierde no puede repetir lo que haya pagado voluntariamente, a no ser que hubiese mediado dolo, o que fuera menor, o estuviera inhabilitado para administrar sus bienes.»
    [CC art. 1799] «Lo dispuesto en el artículo anterior respecto del juego es aplicable a las apuestas.» [CC art. 1800] «No se consideran prohibidos los juegos que contribuyen al ejercicio del cuerpo» [CC art. 1801] «El que pierde en un juego o apuesta de los no prohibidos queda obligado civilmente.» -/
inductive PrivateGame where
  | chance
  /-- Races, ball games, shooting, and bets like them. -/
  | bodilySkill
  deriving DecidableEq, Repr

/-- What the winner can claim in court; for games not forbidden the judge may refuse or reduce an excessive sum (`allowedByJudge`: what he leaves, where he does so). [CC art. 1801] «La autoridad judicial puede, sin embargo, no estimar la demanda cuando la cantidad que se cruzó en el juego o en la apuesta sea excesiva, o reducir la obligación en lo que excediere de los usos de un buen padre de familia.» -/
def PrivateGame.claim (g : PrivateGame) (won : Nat) (allowedByJudge : Option Nat) : Nat :=
  match g with
  | .chance => 0
  | .bodilySkill => min won (allowedByJudge.getD won)

/-- What the loser who has paid can claim back. -/
def paidBack (paid : Nat) (voluntarily fraud minorOrIncapable : Bool) : Nat := if !voluntarily || fraud || minorOrIncapable then paid else 0

/-- A loss at cards: who has not paid need not, who has paid does not get it back. -/
theorem neither_claim_nor_return (n : Nat) (j : Option Nat) : PrivateGame.claim .chance n j = 0 ∧ paidBack n true false false = 0 := by simp [PrivateGame.claim, paidBack]

/-- With a licensed operator the prize is a claim before the civil courts, and the rule of the civil code does not stand in the way. [L:2011:13 art. 15] «las disputas o controversias que pudieran surgir entre ellos estarán sujetas a los Juzgados y Tribunales del orden jurisdiccional civil» Without a licence the general rule on games of chance is all there is. -/
def prizeClaim (licensed : Bool) (p : Player) (prize : Nat) : Nat := if licensed && p.mayBePaid then prize else 0

/-- Advertising needs a permit in the licence. Games against dignity, or built on offences, are forbidden. [L:2011:13 art. 7] «queda prohibida la publicidad, patrocinio o promoción, bajo cualquier forma, de los juegos de suerte, envite o azar y la publicidad o promoción de los operadores de juego, cuando se carezca de la correspondiente autorización» [L:2011:13 art. 6] «Atenten contra la dignidad de las personas» -/
def advertisingContractLawful (operatorLicensedForAdvertising : Bool) : Bool := operatorLicensedForAdvertising

end SpanishLaw.Public.Gambling
