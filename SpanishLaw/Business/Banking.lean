import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Supervision of banks and protection of their clients

Reserved activity, buyers of holdings in a bank, fitness of directors, their other posts and their credits, bonuses, capital buffer and dividends, limitation and fines; papers, advice and tied sales for clients of banking services.
Accounts, fees and changes of contract are in `BankAccounts`, consumer credit in `ConsumerCredit`, investment services in the modules on them.

COVERS L:2014:10 3, 16-17, 20-21, 24-26, 29, 31, 34, 36, 43-44, 48, 95, 97-102
COVERS RD:2015:84 23, 25, 30, 32, 33, 35, 73
COVERS BOE-A-2011-17015 2, 6, 7, 9-12, 18
LEFT OUT L:2014:10 3: foreign names
LEFT OUT L:2014:10 5: principles that orders carry out (here: the order of 2011)
LEFT OUT L:2014:10 16, 17, 20: relation to takeover rules, intervention in the bank
LEFT OUT L:2014:10 18: criteria of the evaluation, in the decree
LEFT OUT L:2014:10 24, 25, 26: collective knowledge of the board, posts in non-profit bodies, leave for one more post
LEFT OUT L:2014:10 29: functions of the board, papers on loans to directors
LEFT OUT L:2014:10 32, 33, 34, 35: who is risk-taking staff, subsidiaries, pensions, banks with public aid
LEFT OUT L:2014:10 43, 48: other buffers in amount, leverage ratio, plan of conservation
LEFT OUT L:2014:10 95: interruption
LEFT OUT L:2014:10 97-102: measures beside the fine
LEFT OUT L:2014:10 92-94: list of infringements
LEFT OUT RD:2015:84 23: votes counted for managers of portfolios and groups
LEFT OUT RD:2015:84 25: criteria in detail; the decision itself is taken by the European Central Bank
LEFT OUT RD:2015:84 30, 32, 33, 35: evidence, criteria of the Bank of Spain for leave
LEFT OUT BOE-A-2011-17015 2: insurers and mortgage lenders, each with its own chapter
LEFT OUT BOE-A-2011-17015 13: diligence in orders and errors, a standard without a term
LEFT OUT BOE-A-2011-17015 7, 18: notarial copies, contents of contracts, details of the solvency check
-/

namespace SpanishLaw.Business.Banking

open SpanishLaw.Core

/-- Taking repayable money from the public. [L:2014:10 art. 3] «la captación de fondos reembolsables del público, cualquiera que sea su destino, en forma de depósito, préstamo, cesión temporal de activos financieros u otras análogas» -/
def takingDepositsLawful (authorisedAndRegisteredBank repayableFromPublic : Bool) : Bool := !repayableFromPublic || authorisedAndRegisteredBank

/-- An entry in the commercial or another public register against the reservation is void, but not against third parties in good faith who relied on the register. [L:2014:10 art. 3] «Las inscripciones realizadas contraviniendo lo anterior serán nulas de pleno derecho» [L:2014:10 art. 3] «Dicha nulidad no perjudicará los derechos de terceros de buena fe» -/
def entryVoidAgainst (breachesReservation thirdPartyInGoodFaith : Bool) : Bool := breachesReservation && !thirdPartyInGoodFaith

/-! ## Holdings in a bank -/

/-- Shares from underwriting or a firm placing are left out of the reckoning. [L:2014:10 art. 17] «siempre que dichos derechos no se ejerzan para intervenir en la administración del emisor y se cedan en el plazo de un año desde su adquisición» -/
def underwriterLeftOut (acquired ceded : Date) (votesUsedToMeddle : Bool) : Bool := !votesUsedToMeddle && decide (ceded ≤ civilExpiry acquired (.years 1))

/-- [L:2014:10 art. 16] «al menos, un 10 por ciento del capital o de los derechos de voto» [L:2014:10 art. 16] «permita ejercer una influencia notable» [RD:2015:84 art. 23] «la posibilidad de nombrar o destituir algún miembro del consejo de administración» -/
def significant (bps : BasisPoints) (canNameOrRemoveDirector otherNotableInfluence : Bool) : Bool := decide (1000 ≤ bps) || canNameOrRemoveDirector || otherNotableInfluence

/-- Prior notice of a purchase. [L:2014:10 art. 17] «resulte igual o superior al 20, 30 o 50 por ciento, o que, en virtud de la adquisición se pudiera llegar a controlar la entidad» Read as crossing a threshold: from 21 to 22 per cent none is crossed. -/
def priorNoticeOfPurchase (before after : BasisPoints) (influenceNew controlNew : Bool) : Bool :=
  influenceNew || controlNew || [1000, 2000, 3000, 5000].any (fun t => decide (before < t) && decide (t ≤ after))

/-- Prior notice of a reduction. [L:2014:10 art. 21] «haya decidido dejar de tener, directa o indirectamente, una participación significativa» [L:2014:10 art. 21] «inferior al 20, 30 o 50 por ciento» -/
def priorNoticeOfSale (before after : BasisPoints) (influenceLost controlLost : Bool) : Bool :=
  influenceLost || controlLost || [1000, 2000, 3000, 5000].any (fun t => decide (t ≤ before) && decide (after < t))

/-- After the purchase, at once and in writing, to the Bank of Spain and to the bank. [L:2014:10 art. 17] «igual o superior al 5 por ciento, lo comunicará inmediatamente y por escrito» -/
def noticeAtOnce (before after : BasisPoints) : Bool := decide (before < 500) && decide (500 ≤ after)

/-- [RD:2015:84 art. 25] «dos días hábiles a contar desde la fecha de la recepción» [RD:2015:84 art. 25] «sesenta días hábiles» [RD:2015:84 art. 25] «se entenderá que no existe oposición» -/
def acknowledgeBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 2
def decideBy (p : Place) (acknowledged : Date) : Date := adminDaysExpiry p acknowledged 60

/-- Whether the votes of the bought part may be used. [L:2014:10 art. 20] «No se podrán ejercer los derechos políticos correspondientes a las participaciones adquiridas irregularmente.» `periodOver`: the period went by without a decision. -/
def votesUsable (noticeNeeded notified periodOver notOpposed opposed : Bool) : Bool := !noticeNeeded || (notified && !opposed && (periodOver || notOpposed))

/-- Votes cast in spite of that are void; the resolution can be challenged only if they decided it, by the Bank of Spain too. [L:2014:10 art. 20] «los votos emitidos en contravención con lo anterior serán nulos y los acuerdos adoptados serán impugnables en vía judicial siempre que los votos correspondientes a las participaciones irregularmente adquiridas hubieran sido determinantes para su adopción» -/
def resolutionChallengeable (irregularVotesCast decisive : Bool) : Bool := irregularVotesCast && decisive

/-! ## Directors -/

/-- [L:2014:10 art. 24] «reconocida honorabilidad comercial y profesional, tener conocimientos y experiencia adecuados para ejercer sus funciones y estar en disposición de ejercer un buen gobierno» What the evidence amounts to is assessed. -/
def fit (honourable knowledge goodGovernance : Finding) : Bool := honourable.isEstablished && knowledge.isEstablished && goodGovernance.isEstablished

/-- A mere investigation does not by itself take away the honour of a sitting director. [RD:2015:84 art. 30] «No se considerará que hay falta de honorabilidad sobrevenida por la mera circunstancia» -/
def investigationAloneRemoves (sitting : Bool) : Option Bool := if sitting then some false else none

/-- Relevant news on a person: from the bank to the Bank of Spain. [RD:2015:84 art. 30] «en el plazo máximo de quince días hábiles desde su conocimiento» From the person to the bank: [RD:2015:84 art. 30] «deberán informar inmediatamente» -/
def newsBy (p : Place) (known : Date) : Date := adminDaysExpiry p known 15

/-- Posts at the same time, in greater, more complex or singular banks (in others the Bank of Spain sets the number); all posts of one group count as one. [L:2014:10 art. 26] «Un cargo ejecutivo junto con dos cargos no ejecutivos.» [L:2014:10 art. 26] «Cuatro cargos no ejecutivos.» [L:2014:10 art. 26] «ocupar un cargo no ejecutivo adicional» -/
def postsLawful (executive nonExecutive : Nat) (leaveForOneMore : Bool) : Bool :=
  let n := if leaveForOneMore then nonExecutive - 1 else nonExecutive
  (decide (executive ≤ 1) && decide (n ≤ 2)) || (executive == 0 && decide (n ≤ 4))

/-- The chair is not chief executive. [L:2014:10 art. 29] «salvo que la entidad lo justifique y el Banco de España lo autorice» -/
def chairAndChiefExecutive (justified authorised : Bool) : Bool := justified && authorised

/-- Committee of nominations or pay. [L:2014:10 art. 31] «Al menos un tercio de estos miembros y, en todo caso el presidente, deberán ser consejeros independientes.» [L:2014:10 art. 36] «miembros del consejo de administración que no desempeñen funciones ejecutivas» -/
def committeeProper (members independent executives : Nat) (chairIndependent : Bool) : Bool := decide (0 < members) && executives == 0 && decide (members ≤ 3 * independent) && chairIndependent

/-- A credit, guarantee or surety for a director or general manager. -/
structure InsiderCredit where
  underCollectiveAgreement : Bool
  /-- Standard terms, used in mass and as a habit with many clients. -/
  standardMassContract : Bool
  /-- Sum granted to him, relatives up to the second degree and companies with 15 per cent or a seat of theirs. -/
  totalWithRelated : NatCents
  deriving DecidableEq, Repr

/-- [RD:2015:84 art. 35] «deberán solicitar al Banco de España autorización» [RD:2015:84 art. 35] «no exceda de 200.000 euros» [L:2014:10 art. 26] «salvo autorización expresa del Banco de España» -/
def leaveNeeded (c : InsiderCredit) : Bool := !(c.underCollectiveAgreement || (c.standardMassContract && decide (c.totalWithRelated ≤ euros 200000)))

/-- Also a free one is told at once. [RD:2015:84 art. 35] «será comunicada al Banco de España inmediatamente después de su concesión» -/
def insiderCreditLawful (c : InsiderCredit) (leave toldAtOnce : Bool) : Bool := if leaveNeeded c then leave else toldAtOnce

/-! ## Bonuses of risk-taking staff -/

structure Bonus where
  fixed : NatCents
  bonusPay : NatCents
  /-- Share paid in instruments and share deferred, in basis points of the bonus. -/
  inInstruments : BasisPoints
  deferred : BasisPoints
  deferralYears : Nat
  /-- The meeting approved the higher level in due form. -/
  approvedByMeeting : Bool
  /-- Director or senior manager of an important bank. -/
  seniorOfImportantBank : Bool
  /-- Of an especially high amount. -/
  especiallyHigh : Bool
  /-- The bank is no "large entity" and has at most 5 000 million euros of assets on average. -/
  smallBank : Bool
  deriving DecidableEq, Repr

/-- [L:2014:10 art. 34] «no será superior al cien por cien del componente fijo» [L:2014:10 art. 34] «no sea superior al doscientos por ciento del componente fijo» -/
def Bonus.ratioKept (b : Bonus) : Bool := decide (b.bonusPay ≤ if b.approvedByMeeting then 2 * b.fixed else b.fixed)

/-- Free of instruments and deferral. [L:2014:10 art. 34] «igual o inferior a 5.000 millones de euros» [L:2014:10 art. 34] «no exceda de 50.000 euros y no represente más de un tercio de su remuneración anual total» -/
def Bonus.exempt (b : Bonus) : Bool := b.smallBank || (decide (b.bonusPay ≤ euros 50000) && decide (3 * b.bonusPay ≤ b.fixed + b.bonusPay))

/-- [L:2014:10 art. 34] «al menos el 50 por ciento de cualquier elemento de remuneración variable» [L:2014:10 art. 34] «al menos el 40 por ciento del elemento de remuneración variable» [L:2014:10 art. 34] «se diferirá como mínimo el 60 por ciento» [L:2014:10 art. 34] «el período de diferimiento no será inferior a cinco años» -/
def Bonus.lawful (b : Bonus) : Bool :=
  b.ratioKept && (b.exempt || (decide (5000 ≤ b.inInstruments) && decide ((if b.especiallyHigh then 6000 else 4000) ≤ b.deferred) && decide ((if b.seniorOfImportantBank then 5 else 4) ≤ b.deferralYears)))

/-- A guaranteed bonus. [L:2014:10 art. 34] «sólo se efectuará cuando se contrate personal nuevo y la entidad posea una base de capital sana y sólida y se limitará al primer año de empleo» -/
def guaranteedBonusLawful (newHire soundCapital firstYear : Bool) : Bool := newHire && soundCapital && firstYear

/-- The vote of the meeting, in shares: present, all, in favour; votes of staff concerned are not counted. [L:2014:10 art. 34] «al menos dos tercios, siempre que estén presentes o representados en la votación al menos la mitad» [L:2014:10 art. 34] «al menos, tres cuartos del capital social presente o representado» -/
def higherRatioVoted (all present inFavour : Nat) : Bool := if all ≤ 2 * present then decide (2 * present ≤ 3 * inFavour) else decide (3 * present ≤ 4 * inFavour)

/-! ## Capital buffer and dividends -/

/-- Conservation buffer: [L:2014:10 art. 44] «igual al 2,5 por ciento del importe total de su exposición al riesgo» -/
def conservationBuffer (exposure : NatCents) : NatCents := applyBpsFloor exposure 250

/-- Whether the free core capital lies in quarter `n` of the combined buffer. [RD:2015:84 art. 73] «Límite inferior del cuartil = Requisito combinado de colchones de capital / 4 × (Qn –1)» [RD:2015:84 art. 73] «Límite superior del cuartil = Requisito combinado de colchones de capital / 4 × Qn» -/
def inQuarter (free combined : NatCents) (n : Nat) : Bool := decide (combined * (n - 1) ≤ 4 * free) && decide (4 * free ≤ combined * n)

/-- Factor in tenths by quarter; free core capital is what the own funds requirements do not use up. [RD:2015:84 art. 73] «el factor será 0;» [RD:2015:84 art. 73] «el factor será 0,2» [RD:2015:84 art. 73] «el factor será 0,4» [RD:2015:84 art. 73] «el factor será 0,6» `none`: above the whole buffer no quarter holds it, and on an inner boundary two do. -/
def factorTenths (free combined : NatCents) : Option Nat :=
  if 4 * free < combined then some 0
  else if combined < 4 * free ∧ 4 * free < 2 * combined then some 2
  else if 2 * combined < 4 * free ∧ 4 * free < 3 * combined then some 4
  else if 3 * combined < 4 * free ∧ free ≤ combined then some 6
  else none

/-- Greatest sum for dividends, bonuses and coupons: the profits kept, less tax, by the factor. [L:2014:10 art. 48] «deberán calcular el importe máximo distribuible» -/
def maximumDistributable (profitsLessTax free combined : NatCents) : Option NatCents := (factorTenths free combined).map (fun f => profitsLessTax * f / 10)

/-- Whether a distribution that lowers core capital may be made. A bank above its buffer may pay as long as it stays at it: [L:2014:10 art. 48] «no conlleve una disminución de este hasta un nivel en el que ya no se respete el requisito combinado» One at or under it is held to the maximum: [L:2014:10 art. 48] «no cumpla o no sobrepase su requisito combinado de colchón» [L:2014:10 art. 48] «no podrá distribuir más del IMD» and pays nothing [L:2014:10 art. 48] «antes de haber calculado el IMD y haber informado inmediatamente al Banco de España» `measures`: the Bank of Spain has limited or forbidden dividends or asked for more own funds; then its measure must be read. -/
def distributionLawful (sum profitsLessTax free combined : NatCents) (calculatedAndTold measures : Bool) : Option Bool :=
  if measures then none
  else if combined < free then some (decide (combined + sum ≤ free))
  else if !calculatedAndTold then some false
  else (maximumDistributable profitsLessTax free combined).map (fun m => decide (sum ≤ m))

/-! ## Limitation and fines -/

inductive Gravity where
  | veryGrave
  | grave
  | light
  deriving DecidableEq, Repr

/-- [L:2014:10 art. 95] «Las infracciones muy graves prescribirán a los cinco años, las graves a los cuatro años y las leves a los dos años.» -/
def limitationYears : Gravity → Nat
  | .veryGrave => 5
  | .grave => 4
  | .light => 2

/-- Greatest fine of a bank by turnover; the authority may choose instead a multiple of the profits, where they can be counted (`fineByProfit`). [L:2014:10 art. 97] «De hasta el 10% del volumen de negocios neto anual total» [L:2014:10 art. 97] «de hasta 10.000.000 de euros, si aquel porcentaje fuera inferior» [L:2014:10 art. 98] «de hasta 5.000.000 de euros, si aquel porcentaje fuera inferior» [L:2014:10 art. 99] «multa de hasta 1.000.000 de euros, si aquel porcentaje fuera inferior» -/
def greatestFineByTurnover (g : Gravity) (turnover : NatCents) : NatCents :=
  match g with
  | .veryGrave => max (applyBpsFloor turnover 1000) (euros 10000000)
  | .grave => max (applyBpsFloor turnover 500) (euros 5000000)
  | .light => max (applyBpsFloor turnover 100) (euros 1000000)

/-- The same for a supervised body that is no bank, and for who uses a reserved name without leave: by own funds (in a subsidiary those of the parent). Who takes deposits without leave is fined as a bank. [L:2014:10 art. 97] «De hasta el 10% de los recursos propios de la entidad en el ejercicio anterior; o multa de hasta 1.000.000 de euros» [L:2014:10 art. 98] «multa de hasta 500.000 de euros» [L:2014:10 art. 99] «multa de hasta 100.000 euros» -/
def greatestFineOfOthers (g : Gravity) (ownFunds : NatCents) : NatCents :=
  match g with
  | .veryGrave => max (applyBpsFloor ownFunds 1000) (euros 1000000)
  | .grave => max (applyBpsFloor ownFunds 500) (euros 500000)
  | .light => max (applyBpsFloor ownFunds 100) (euros 100000)

/-- Least and greatest fine by the profits of the infringement. [L:2014:10 art. 97] «De entre el triple y el quíntuplo» [L:2014:10 art. 98] «De entre el doble y el triple» [L:2014:10 art. 99] «Del tanto al doble» -/
def fineByProfit (g : Gravity) (profit : NatCents) : NatCents × NatCents :=
  match g with
  | .veryGrave => (3 * profit, 5 * profit)
  | .grave => (2 * profit, 3 * profit)
  | .light => (profit, 2 * profit)

/-- Each responsible director or manager. [L:2014:10 art. 100] «por importe de hasta 5.000.000 de euros» [L:2014:10 art. 101] «por importe de hasta 2.500.000 euros» [L:2014:10 art. 102] «multa por importe de hasta 500.000 euros a cada una de las personas» -/
def greatestFineOfDirector : Gravity → NatCents
  | .veryGrave => euros 5000000
  | .grave => euros 2500000
  | .light => euros 500000

/-! ## Clients of banking services (the order of 2011: natural persons) -/

/-- A client of a bank under the order of 2011. -/
structure Client where
  naturalPerson : Bool
  /-- Acts within his trade or profession. -/
  inBusiness : Bool
  /-- The parties agreed that the order does not apply. -/
  optedOut : Bool
  deriving DecidableEq, Repr

/-- Whether the order (but for the chapter on mortgages) governs a banking service. Securities, funds, insurance and pension plans are outside. [BOE-A-2011-17015 art. 2] «Se entenderá, a estos efectos, por clientes y clientes potenciales a las personas físicas.» «Cuando el cliente actúe en el ámbito de su actividad profesional o empresarial, las partes podrán acordar que no se aplique total o parcialmente lo previsto en esta orden, con la excepción de lo establecido en el capítulo II del título III.» -/
def Client.orderApplies (c : Client) : Bool := c.naturalPerson && !(c.inBusiness && c.optedOut)

/-- A private client cannot give the order up by contract. -/
theorem private_client_cannot_opt_out (c : Client) (hn : c.naturalPerson = true) (hb : c.inBusiness = false) : c.orderApplies = true := by simp [Client.orderApplies, hn, hb]

/-- [BOE-A-2011-17015 art. 6] «de forma gratuita» [BOE-A-2011-17015 art. 6] «antes de que el cliente quede vinculado por dicho contrato u oferta» [BOE-A-2011-17015 art. 9] «teniendo en cuenta sus necesidades y su situación financiera» [BOE-A-2011-17015 art. 7] «deberán entregar al cliente el correspondiente ejemplar del documento contractual» [BOE-A-2011-17015 art. 11] «en papel, formato electrónico o en otro soporte duradero» -/
def contractingProper (freeOfCharge beforeBound explained copyGiven durable : Bool) : Bool := freeOfCharge && beforeBound && explained && copyGiven && durable

/-- Advice on banking services: any personal recommendation. [BOE-A-2011-17015 art. 10] «salvo que el servicio sea gratuito y así se le haga saber al cliente, habrán de recibir una remuneración independiente» [BOE-A-2011-17015 art. 10] «un análisis objetivo y suficientemente amplio de los servicios bancarios disponibles en el mercado» -/
def adviceLawful (clientTold : Bool) (freeAndSaidSo separateFee wideAnalysis bestInterest : Bool) : Bool := clientTold && (freeAndSaidSo || separateFee) && wideAnalysis && bestInterest

/-- Tied services. [BOE-A-2011-17015 art. 12] «sobre la posibilidad o no de contratar cada servicio de manera independiente y en qué condiciones» [BOE-A-2011-17015 art. 12] «de la parte del coste total que corresponde a cada uno de los servicios» -/
def tiedSaleInformed (separatePossible toldWhetherSeparate toldCostOfEachAndEffects : Bool) : Bool := toldWhetherSeparate && (separatePossible || toldCostOfEachAndEffects)

/-- Before any loan. [BOE-A-2011-17015 art. 18] «deberán evaluar la capacidad del cliente para cumplir con las obligaciones» [BOE-A-2011-17015 art. 18] «no exclusivamente en el valor esperado de la garantía» [BOE-A-2011-17015 art. 18] «no podrá sustituir, en ningún caso, la necesaria y completa evaluación de la solvencia» -/
def loanDecisionProper (solvencyAssessedBefore onlyOnCollateral insuranceInPlaceOfAssessment : Bool) : Bool := solvencyAssessedBefore && !onlyOnCollateral && !insuranceInPlaceOfAssessment

/-- Refusal after looking into a credit register: the client is told what it showed. [BOE-A-2011-17015 art. 18] «la entidad informará al cliente del resultado de dicha consulta» A bad assessment does not touch the contract: [BOE-A-2011-17015 art. 18] «en ningún caso afectará a su plena validez y eficacia» -/
def refusalProper (basedOnRegister resultTold : Bool) : Bool := !basedOnRegister || resultTold
def loanValidDespiteBadAssessment : Bool := true

/-! ## Theorems -/

/-- A bank in the lowest quarter of its buffer distributes nothing, whatever its profits and however well it told the supervisor. -/
theorem lowest_quarter_pays_nothing (s p f c : NatCents) (told : Bool) (h : 4 * f < c) (hs : 0 < s) : distributionLawful s p f c told false = some false := by
  have h1 : ¬ c < f := by unfold NatCents at *; omega
  have h2 : ¬ s = 0 := Nat.ne_of_gt hs
  cases told <;> simp [distributionLawful, maximumDistributable, factorTenths, h1, h, h2]

/-- FINDING: the quarters of the buffer share their boundaries: core capital of exactly a quarter of the buffer lies in the first (factor 0) and in the second (factor 0,2), and the decree does not say which counts. -/
theorem boundary_in_two_quarters (f : NatCents) : inQuarter f (4 * f) 1 = true ∧ inQuarter f (4 * f) 2 = true := by
  unfold inQuarter NatCents at *
  constructor <;> simp <;> omega

/-- Without the meeting a bonus above the fixed pay is unlawful, also in a small bank: the exemption is only for instruments and deferral. -/
theorem small_bank_keeps_ratio (b : Bonus) (h : b.approvedByMeeting = false) (hv : b.fixed < b.bonusPay) : b.lawful = false := by
  have h1 : ¬ b.bonusPay ≤ b.fixed := Nat.not_le.mpr hv
  simp [Bonus.lawful, Bonus.ratioKept, h, h1]

/-- One seat that lets name a director is a significant holding, however small. -/
theorem director_right_suffices (bps : BasisPoints) (o : Bool) : significant bps true o = true := by simp [significant]

/-- A credit on standard terms loses its freedom by the credits of relatives. -/
theorem relatives_count (c : InsiderCredit) (h : c.underCollectiveAgreement = false) (hs : euros 200000 < c.totalWithRelated) : leaveNeeded c = true := by
  have h1 : ¬ c.totalWithRelated ≤ euros 200000 := Nat.not_le.mpr hs
  simp [leaveNeeded, h, h1]

/-- FINDING: the law forbids directors credit above a limit to be set by decree; the decree sets no limit but asks leave for every credit, the sum of 200 000 euros counting only for standard contracts: a tailor-made credit of one euro needs leave. -/
theorem one_euro_needs_leave : leaveNeeded ⟨false, false, euros 1⟩ = true := by decide

/-- The greatest fines follow the gravity. -/
theorem fines_ordered (t : NatCents) : greatestFineByTurnover .light t ≤ greatestFineByTurnover .grave t ∧ greatestFineByTurnover .grave t ≤ greatestFineByTurnover .veryGrave t := by
  constructor
  · exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left t (by decide))) (Nat.le_max_left _ _), Nat.le_trans (by decide) (Nat.le_max_right _ _)⟩
  · exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left t (by decide))) (Nat.le_max_left _ _), Nat.le_trans (by decide) (Nat.le_max_right _ _)⟩

/-! ## Worked cases -/

/-- From 9 to 21 per cent: notice before; from 11 to 19: none; from 11 to 9: notice before. -/
example : priorNoticeOfPurchase 900 2100 false false = true ∧ priorNoticeOfPurchase 1100 1900 false false = false ∧ priorNoticeOfSale 1100 900 false false = true := by decide

/-- Profits of 100 million; free core capital 60 million of a buffer of 100: third quarter, 40 million may go. -/
example : maximumDistributable (euros 100000000) (euros 60000000) (euros 100000000) = some (euros 40000000) := by decide

/-- One executive and three other posts are too many; with leave for one more they are lawful. -/
example : postsLawful 1 3 false = false ∧ postsLawful 1 3 true = true := by decide

/-- A bonus of 90 000 on fixed pay of 100 000 in a great bank, all in cash at once: unlawful. Half in instruments, 40 per cent deferred four years: lawful. -/
example : Bonus.lawful ⟨euros 100000, euros 90000, 0, 0, 0, false, false, false, false⟩ = false ∧ Bonus.lawful ⟨euros 100000, euros 90000, 5000, 4000, 4, false, false, false, false⟩ = true := by decide

end SpanishLaw.Business.Banking
