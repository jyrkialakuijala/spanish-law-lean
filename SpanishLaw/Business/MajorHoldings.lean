import SpanishLaw.Core.Money
import SpanishLaw.Core.Days

/-!
# Notice of major holdings in listed companies

Thresholds of votes that a shareholder, a custodian with free votes, a holder of derivatives or a resident of a tax haven must notify, exceptions, and the four trading days.
Own shares (articles 40 to 43) are in `OwnShares`. The text is that in force since 28 October 2026, when the separate rules for directors (article 31) went.

COVERS L:2023:6 105, 297
COVERS RD:2007:1362 23, 24, 28, 28-bis, 29-30, 32-33, 35-36, 38
LEFT OUT L:2023:6 105: rules left to the decree
LEFT OUT RD:2007:1362 23: which issuers have Spain as home state
LEFT OUT RD:2007:1362 24, 30: who signs the notice in pacts, inheritance, liquidation and mergers
LEFT OUT RD:2007:1362 28: contents of the notice on instruments, reckoning by delta
LEFT OUT RD:2007:1362 28-bis: details of the aggregated notice
LEFT OUT RD:2007:1362 33: conditions and proofs of market makers, stabilisation, shares given to central banks
LEFT OUT L:2023:6 297: the other breaches, in `MarketAbuse`
LEFT OUT RD:2007:1362 38: publication by the commission
LEFT OUT RD:2007:1362 35: contents and form of the notice
-/

namespace SpanishLaw.Business.MajorHoldings

open SpanishLaw.Core

/-- The thresholds in per cent. [RD:2007:1362 art. 23] «los umbrales del 3 %, 5 %, 10 %, 15 %, 20 %, 25 % 30 %, 35 %, 40 %, 45 %, 50 %, 60 %, 70 %, 75 %, 80 % y 90 %» -/
def thresholds : List Nat := [3, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 60, 70, 75, 80, 90]

/-- For residents of tax havens. [RD:2007:1362 art. 32] «serán sustituidos por el porcentaje del 1 % y sus sucesivos múltiplos» -/
def havenThresholds : List Nat := (List.range 100).map (· + 1)

/-- Whether a change from one share of the votes to another (in basis points) crosses a threshold. [RD:2007:1362 art. 23] «alcance, supere o se reduzca por debajo de los umbrales» -/
def crosses (before after : BasisPoints) (t : Nat) : Bool :=
  (decide (before < 100 * t) && decide (100 * t ≤ after)) || (decide (100 * t ≤ before) && decide (after < 100 * t))

/-- [RD:2007:1362 art. 36] «realizadas en un mismo día» All trades of one day are added up; the two shares are those at its start and at its end. -/
def noticeDue (haven : Bool) (startOfDay endOfDay : BasisPoints) : Bool :=
  (if haven then havenThresholds else thresholds).any (crosses startOfDay endOfDay)

/-- What counts in the share, all added up. [RD:2007:1362 art. 28-bis] «la proporción de derechos de voto agregada, alcance, supere o se reduzca por debajo» [RD:2007:1362 art. 28] «con independencia de si dan o no derecho a su liquidación mediante entrega física» -/
structure Position where
  ownShares : BasisPoints
  /-- Shares held through a controlled entity or an interposed person. -/
  indirect : BasisPoints
  /-- Votes under pact, usufruct, pledge with declared intention to vote, or free discretion. -/
  votesOnly : BasisPoints
  /-- Options, contracts for differences, swaps; long positions only. -/
  instruments : BasisPoints
  /-- Shares of the spouse, not the spouse's alone, and of minor children under his care. -/
  familyShares : BasisPoints
  deriving DecidableEq, Repr

def Position.total (p : Position) : BasisPoints := p.ownShares + p.indirect + p.votesOnly + p.instruments + p.familyShares

def Position.shares (p : Position) : BasisPoints := p.ownShares + p.indirect + p.votesOnly + p.familyShares

/-- Three duties beside each other: for the votes of shares, for the instruments, and for both added up. [RD:2007:1362 art. 28-bis] «La obligación de notificación se aplicará también» [RD:2007:1362 art. 28-bis] «se notificarán de nuevo cuando la persona física o jurídica haya adquirido las acciones subyacentes» -/
def positionNoticeDue (haven : Bool) (startOfDay endOfDay : Position) : Bool :=
  noticeDue haven startOfDay.shares endOfDay.shares || noticeDue haven startOfDay.instruments endOfDay.instruments || noticeDue haven startOfDay.total endOfDay.total

/-- Which companies: home state Spain, shares on a regulated market of the Union; not a holding in a fund or a variable capital company. [L:2023:6 art. 105] «Lo dispuesto en este artículo no será de aplicación a los partícipes y accionistas en fondos y sociedades de inversión colectiva de capital variable» -/
def issuerInScope (spainHomeState onRegulatedMarket openEndedFund : Bool) : Bool := spainHomeState && onRegulatedMarket && !openEndedFund

/-- Special holders. -/
inductive Role where
  | investor
  /-- Custodian; it may or may not vote at its own will when it has no instructions. -/
  | custodian (votesAtWill : Bool)
  /-- Market maker acting as such, who told the commission and takes no part in the management. -/
  | marketMaker (notifiedAndPassive : Bool)
  /-- Trading book of a bank or investment firm; its votes are not used to meddle in the management. -/
  | tradingBook (votesUnused : Bool)
  /-- Holds only for clearing, for so many trading days. -/
  | clearing (tradingDays : Nat)
  deriving DecidableEq, Repr

/-- [RD:2007:1362 art. 33] «A las acciones adquiridas exclusivamente a efectos de compensación y liquidación» [RD:2007:1362 art. 33] «siempre que sólo puedan ejercer los derechos de voto inherentes a dichas acciones con instrucciones formuladas, por escrito o por medios electrónicos»
    [RD:2007:1362 art. 33] «que alcance o rebase el porcentaje del 3 % o del 5 % por parte de un creador de mercado» The market maker is free at 3 and 5 per cent only.
    [RD:2007:1362 art. 33] «Los derechos de voto mantenidos en la cartera de negociación no superen el 5 por ciento» The trading book is reckoned here as if it were the whole holding. -/
def noticeDueFor (r : Role) (haven : Bool) (startOfDay endOfDay : BasisPoints) : Bool :=
  match r with
  | .investor => noticeDue haven startOfDay endOfDay
  | .custodian atWill => atWill && noticeDue haven startOfDay endOfDay
  | .marketMaker ok =>
    if ok then ((if haven then havenThresholds else thresholds).filter (fun t => t != 3 && t != 5)).any (crosses startOfDay endOfDay) else noticeDue haven startOfDay endOfDay
  | .tradingBook unused => !(unused && decide (startOfDay ≤ 500) && decide (endOfDay ≤ 500)) && noticeDue haven startOfDay endOfDay
  | .clearing d => decide (3 < d) && noticeDue haven startOfDay endOfDay

/-- Latest trading day for the notice, counted from the trade: known at the latest within two trading days, and four more from then.
    [RD:2007:1362 art. 35] «en el plazo máximo de cuatro días hábiles bursátiles» [RD:2007:1362 art. 35] «dentro de los dos días hábiles bursátiles siguientes a la transacción» `knownAfter`: trading days from the trade to the actual knowledge. -/
def latestTradingDay (knownAfter : Option Nat) : Nat := 4 + min 2 (knownAfter.getD 2)

/-- What set the duty off, when it is not a trade on the market. -/
inductive OtherCause where
  /-- The number of votes of the company changed; the day is that of publication by the commission. -/
  | totalVotesChanged
  /-- Shares from an increase of capital or a conversion; the day is that of the commercial register. -/
  | capitalIncreaseOrConversion
  /-- A purchase, gift or other title outside the market; the day is that on which it takes effect. -/
  | outsideMarket
  /-- First listing. [RD:2007:1362 art. 29] «cuando se produzca la admisión a negociación por primera vez» -/
  | firstListing
  deriving DecidableEq, Repr

/-- Latest trading day after the day named at each cause: here no two days of presumed ignorance come on top. Reading adopted: the trading day after the event is the first of the four. [RD:2007:1362 art. 35] «desde la fecha en que la información haya sido publicada en la página web de la Comisión Nacional del Mercado de Valores» [RD:2007:1362 art. 35] «comenzará a contar desde el día hábil bursátil siguiente a la fecha de inscripción en el Registro Mercantil» [RD:2007:1362 art. 35] «desde el día hábil bursátil siguiente a la fecha en que surta efecto el título» [RD:2007:1362 art. 35] «el día hábil bursátil siguiente al de la admisión a negociación» -/
def latestTradingDayOther (_ : OtherCause) : Nat := 4

/-- The issuer reports a change of its votes by the last trading day of the month. [RD:2007:1362 art. 38] «como máximo el último día hábil bursátil del mes en que se haya producido» -/
def issuerReportsInTime (changed reported lastTradingDayOfMonth : Date) : Bool := decide (changed ≤ reported) && decide (reported ≤ lastTradingDayOfMonth)

/-- During a takeover bid every further change must be notified by who has 3 per cent. [RD:2007:1362 art. 30] «notificarán cualquier operación que implique una variación posterior en dicho porcentaje» From the announcement to settlement or withdrawal: [RD:2007:1362 art. 30] «hasta la liquidación o retirada de la misma» -/
def noticeDueInBid (startOfDay endOfDay : BasisPoints) : Bool := (decide (300 ≤ endOfDay) || decide (300 ≤ startOfDay)) && startOfDay != endOfDay

/-- A notice not given: always at least grave, very grave with an interest in hiding it or gross negligence (`weighty`: judged by the weight of the notice and the delay). [L:2023:6 art. 297] «cuando exista un interés de ocultación o negligencia grave, atendiendo a la relevancia de la comunicación no realizada y a la demora en que se hubiese incurrido» -/
def omissionVeryGrave (interestInHiding grossNegligence weighty : Bool) : Bool := (interestInHiding || grossNegligence) && weighty

/-! ## Theorems -/

/-- Whoever must notify as an ordinary investor must do so also as a resident of a haven. -/
theorem haven_stricter (a b : BasisPoints) (h : noticeDue false a b = true) : noticeDue true a b = true := by
  have hm : ∀ x ∈ thresholds, x ∈ havenThresholds := by decide
  simp only [noticeDue, List.any_eq_true] at *
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, hm t (by simpa using ht), hc⟩

/-- Trades within one day that end where they began need no notice. -/
theorem same_day_round_trip (h : Bool) (a : BasisPoints) : noticeDue h a a = false := by
  simp only [noticeDue, List.any_eq_false]
  intro t _
  simp only [crosses, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rintro (⟨h1, h2⟩ | ⟨h2, h1⟩) <;> exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

/-- Selling back on a later day needs a notice exactly when the purchase did. -/
theorem symmetric (h : Bool) (a b : BasisPoints) : noticeDue h a b = noticeDue h b a := by
  have hc : crosses a b = crosses b a := by
    funext t
    simp only [crosses, Bool.or_comm, Bool.and_comm]
  simp only [noticeDue, hc]

/-- Contracts for differences are added to the shares: neither part alone need reach the threshold. -/
theorem parts_add_up : ∃ p : Position, noticeDue false 0 p.ownShares = false ∧ noticeDue false 0 p.instruments = false ∧ noticeDue false 0 p.total = true :=
  ⟨⟨200, 0, 0, 150, 0⟩, by decide⟩

/-- Turning derivatives into shares needs a notice even when the total stays the same. -/
theorem conversion_told_again : ∃ a b : Position, a.total = b.total ∧ positionNoticeDue false a b = true :=
  ⟨⟨200, 0, 0, 400, 0⟩, ⟨400, 0, 0, 200, 0⟩, by decide⟩

/-- Knowledge can only bring the last day forward; after the sixth trading day from the trade a notice is always late. -/
theorem never_beyond_six (k : Option Nat) : latestTradingDay k ≤ 6 := by unfold latestTradingDay; omega

/-! ## Worked cases -/

/-- From 2.99 to 3.00 per cent: yes. From 3.10 to 4.90: no, but a resident of a haven yes. From 5.20 to 4.80: yes. -/
example : noticeDue false 299 300 = true ∧ noticeDue false 310 490 = false ∧ noticeDue true 310 490 = true ∧ noticeDue false 520 480 = true := by decide

/-- A custodian who votes only on instructions, and a passive market maker from 2 to 6 per cent, are free; to 10 per cent the market maker is not. -/
example : noticeDueFor (.custodian false) false 200 600 = false ∧ noticeDueFor (.marketMaker true) false 200 600 = false ∧ noticeDueFor (.marketMaker true) false 200 1000 = true := by decide

/-- Known at once: by the fourth trading day after the trade; otherwise by the sixth. -/
example : latestTradingDay (some 0) = 4 ∧ latestTradingDay none = 6 := by decide

end SpanishLaw.Business.MajorHoldings
