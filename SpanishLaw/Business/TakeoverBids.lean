import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Takeover bids

Control at 30 per cent of the votes or with most of the board, exemptions, equitable price, cash alternative, the days from the announcement to the result, passivity
of the board, squeeze-out and sell-out at 90 per cent, bids before a delisting, and what a breach costs.

COVERS L:2023:6 65, 108-114, 116-117, 301
COVERS RD:2007:1066 1, 3-11, 13-17, 21-24, 27-28, 30-32, 34, 38-39, 42, 44, 47-48, da-1
LEFT OUT L:2023:6 65: companies on multilateral systems, dispensations by the commission, report of the directors
LEFT OUT L:2023:6 110: when the commission may change the price
LEFT OUT L:2023:6 111: the details for the decree
LEFT OUT L:2023:6 109: foreign companies listed in Spain, Spanish ones listed abroad: only parts of the rules
LEFT OUT L:2023:6 113: matters for the decree, resolution of banks
LEFT OUT L:2023:6 114: reciprocity and the rules for dual boards
LEFT OUT L:2023:6 115: neutralisation measures
LEFT OUT L:2023:6 116: securities under seizure
LEFT OUT L:2023:6 117: contents of the expert report
LEFT OUT RD:2007:1066 1: foreign companies listed in Spain
LEFT OUT RD:2007:1066 3, 4: conditions of the dispensation, other securities to which the bid must go
LEFT OUT RD:2007:1066 5, 6: proof against the presumptions, interposed persons in detail
LEFT OUT RD:2007:1066 7: each supervening case one by one, all with three months
LEFT OUT RD:2007:1066 8: details of acquisitions from guarantee funds, procedure before the commission
LEFT OUT RD:2007:1066 9: reckoning of options and exchanges, changes of price by the commission
LEFT OUT RD:2007:1066 10, 11: methods of valuation and further exceptions in a delisting bid
LEFT OUT RD:2007:1066 13, 14, 15, 16, 17, 21, 22, 24: contents of papers and special cases
LEFT OUT RD:2007:1066 23, 44: extensions of the period
LEFT OUT RD:2007:1066 27, 28: recovery of the votes, reciprocity
LEFT OUT RD:2007:1066 30, 31, 32: experts, joining others, purchases beside a bid in securities
LEFT OUT RD:2007:1066 33, 38, 39, 42: withdrawal by authorities, competing bids and distribution in detail
LEFT OUT RD:2007:1066 47, 48: carrying out of the forced sales
LEFT OUT RD:2007:1066 da-1: transfers within the group of an old holder
-/

namespace SpanishLaw.Business.TakeoverBids

open SpanishLaw.Core

/-! ## Scope -/

/-- Whether the whole set of rules governs bids for a company. On a multilateral system only on the terms of a decree, and the decree of 2007 speaks only of the regulated market: `none`. [RD:2007:1066 art. 1] «admitidas a negociación en un mercado secundario oficial español y tengan su domicilio social en España» [L:2023:6 art. 109] «en un mercado regulado español o en un SMN, en los términos que se determinen reglamentariamente» [RD:2007:1066 art. 1] «no se aplicará a las ofertas públicas de adquisición de acciones de sociedades de inversión de capital variable» -/
def fullyGoverned (spanishSeat onSpanishRegulatedMarket onMultilateralSystem variableCapital : Bool) : Option Bool :=
  if variableCapital then some false
  else if spanishSeat && onSpanishRegulatedMarket then some true
  else if spanishSeat && onMultilateralSystem then none
  else some false

/-! ## Control -/

/-- The position of a person together with those who act in concert. -/
structure Stake where
  /-- Votes of the group, of concerted persons, of powers that may be used freely and of interposed persons, in basis points. -/
  votes : BasisPoints
  /-- Directors that he named within 24 months of the purchase, with those named before. -/
  directorsNamed : Nat
  boardSize : Nat
  within24Months : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 111] «un porcentaje de derechos de voto igual o superior al 30 por ciento» [L:2023:6 art. 111] «representen más de la mitad» [RD:2007:1066 art. 4] «en los 24 meses siguientes a la fecha de la adquisición» -/
def Stake.control (s : Stake) : Bool :=
  decide (3000 ≤ s.votes) || (decide (0 < s.votes) && s.within24Months && decide (s.boardSize < 2 * s.directorsNamed))

/-- Which directors count as his. [RD:2007:1066 art. 6] «salvo prueba en contrario» [RD:2007:1066 art. 6] «consejeros independientes» -/
def directorCounts (presumed disproved independent : Bool) : Bool := presumed && !disproved && !independent

/-- How control came about. -/
inductive Origin where
  | purchaseOrPact
  /-- Merger or control of another company that holds the shares, reduction of capital, conversion, own shares, underwriting, loyalty votes ([L:2023:6 art. 111] «dentro de los 3 meses siguientes a la fecha en que se hubiese sobrepasado el umbral»). -/
  | indirectOrSupervening
  /-- After a voluntary bid for all securities; acceptance reckoned without the shares of the bidder and of those who had an accord with him. -/
  | voluntaryBidForAll (equitablePrice : Bool) (acceptedBps : BasisPoints)
  | inheritance
  /-- Gift between the living; clean: no purchases in 12 months and no accord with the giver. -/
  | gift (clean : Bool)
  /-- Bought in the exercise of public powers: expropriation, deposit guarantee funds and the like. -/
  | publicPowers
  /-- All holders agree to sell, swap or waive the bid, and at once to leave the market. -/
  | allHoldersAgree (leaveMarketToo : Bool)
  /-- Debts turned into shares of a company in grave and imminent danger, to save it; the commission has agreed, or a court approved the refinancing with a favourable expert. -/
  | rescue (agreedOrApproved : Bool)
  /-- A shareholder lifted over the mark by a merger, who did not vote for it; the aim is industrial and the commission has agreed. -/
  | mergerOfOthers (votedFor industrialAimAgreed : Bool)
  deriving DecidableEq, Repr

/-- Ways out within the period. -/
structure Escape where
  /-- The commission dispensed because another holds as much or more. -/
  dispensed : Bool
  /-- Sold the excess, or ended the pact, within three months. -/
  excessSoldInThreeMonths : Bool
  votedExcessMeanwhile : Bool
  deriving DecidableEq, Repr

/-- [RD:2007:1066 art. 8] «Las adquisiciones gratuitas mortis causa, así como las adquisiciones gratuitas inter vivos» [RD:2007:1066 art. 8] «en los 12 meses anteriores» [RD:2007:1066 art. 8] «al menos el 50 por ciento de los derechos de voto a los que se hubiera dirigido»
    [RD:2007:1066 art. 8] «Será preciso, sin embargo, que dichos titulares acuerden simultáneamente la exclusión de negociación» [RD:2007:1066 art. 8] «cuya viabilidad financiera esté en peligro grave e inminente» [RD:2007:1066 art. 8] «siempre que no hubiesen votado a favor de la fusión» -/
def Origin.exempt : Origin → Bool
  | .voluntaryBidForAll p a => p || decide (5000 ≤ a)
  | .inheritance => true
  | .gift clean => clean
  | .publicPowers => true
  | .allHoldersAgree leave => leave
  | .rescue ok => ok
  | .mergerOfOthers votedFor ok => !votedFor && ok
  | _ => false

/-- [L:2023:6 art. 108] «por la totalidad de las acciones» [RD:2007:1066 art. 4] «en el plazo de 3 meses enajena el número de valores necesario para reducir el exceso» [RD:2007:1066 art. 4] «entre tanto, no se ejerzan los derechos de voto» Selling an excess is a way out only for who stands at 30 per cent or more: control by the board has no excess (reading adopted). -/
def bidDue (s : Stake) (o : Origin) (e : Escape) : Bool :=
  s.control && !o.exempt && !e.dispensed && !(decide (3000 ≤ s.votes) && e.excessSoldInThreeMonths && !e.votedExcessMeanwhile)

/-- Last day to file the bid. [RD:2007:1066 art. 3] «como máximo en el plazo de 1 mes» [RD:2007:1066 art. 7] «dentro de los 3 meses siguientes a la fecha de fusión o toma de control» -/
def fileBy (o : Origin) (control : Date) : Date :=
  match o with
  | .indirectOrSupervening | .mergerOfOthers .. => civilExpiry control (.months 3)
  | _ => civilExpiry control (.months 1)

/-- Holders of 30 to 50 per cent since before the law of 2007: 5 points more in twelve months, half of the votes, or any further purchase and then, within 24 months, most of the board. [RD:2007:1066 art. da-1] «en un período de doce meses» [RD:2007:1066 art. da-1] «igual o superior al 50 por 100» [RD:2007:1066 art. da-1] «Que adquiera una participación adicional y designe» -/
def oldHolderBidDue (increaseTwelveMonths votes : BasisPoints) (boughtMore mostOfBoardIn24Months : Bool) : Bool :=
  decide (500 ≤ increaseTwelveMonths) || decide (5000 ≤ votes) || (boughtMore && mostOfBoardIn24Months)

/-- Votes left to who failed to bid, bid late or with essential faults: none, not only the excess is lost. [L:2023:6 art. 112] «no podrá ejercer los derechos políticos derivados de ninguno de los valores de la sociedad cotizada cuyo ejercicio le corresponda por cualquier título, sin perjuicio de las sanciones previstas en el Título IX» [RD:2007:1066 art. 27] «consentimiento unánime» -/
def usableVotes (votes : BasisPoints) (failedToBid recovered : Bool) : BasisPoints := if failedToBid && !recovered then 0 else votes

/-- A resolution of the meeting or the board that needed suspended votes, for the quorum or the majority, is void. [L:2023:6 art. 112] «Serán nulos los acuerdos adoptados por los órganos de una sociedad cuando para la constitución de estos o la adopción de aquellos hubiera sido necesario computar los valores cuyos derechos políticos estén suspendidos» -/
def resolutionVoid (suspendedNeededForQuorum suspendedNeededForMajority : Bool) : Bool := suspendedNeededForQuorum || suspendedNeededForMajority

/-- Last day on which the commission may challenge it. [L:2023:6 art. 112] «en el plazo de un año a contar desde que tenga conocimiento del acuerdo, sin perjuicio de la legitimación que pueda corresponder a otras personas» -/
def commissionChallengeBy (known : Date) : Date := civilExpiry known (.years 1)

/-- Votes of a bidder under a duty while the bid is not yet authorised. [RD:2007:1066 art. 32] «no podrán ejercer los derechos políticos correspondientes al exceso» -/
def usableVotesBeforeAuthorisation (votes : BasisPoints) : BasisPoints := min votes 3000

/-! ## Price and consideration -/

/-- [RD:2007:1066 art. 9] «durante los 12 meses previos al anuncio de la oferta» The highest price paid or agreed; with no purchases the valuation rules of article 10. [L:2023:6 art. 110] «sea igual al precio más elevado que haya pagado o acordado» -/
def equitablePrice (paidInTwelveMonths : List NatCents) (valuation : NatCents) : NatCents :=
  if paidInTwelveMonths.isEmpty then valuation else paidInTwelveMonths.foldl max 0

/-- [RD:2007:1066 art. 13] «Las ofertas voluntarias no habrán de formularse al precio equitativo.» But where in the two years before there were signs of manipulation with charges notified, exceptional events or expropriation (`exceptional`), the price has two floors, for a voluntary and a mandatory bid alike: [L:2023:6 art. 117] «El precio ofrecido no podrá ser inferior al mayor entre el precio equitativo al que se refiere el artículo 110 y el que resulte de tomar en cuenta» [L:2023:6 art. 113] «las ofertas públicas de adquisición obligatorias estarán sujetas al régimen del artículo 117 cuando concurra alguna de las circunstancias» -/
def priceLawful (mandatory exceptional : Bool) (offered : NatCents) (paid : List NatCents) (valuation : NatCents) : Bool :=
  if exceptional then decide (max (equitablePrice paid valuation) valuation ≤ offered)
  else !mandatory || decide (equitablePrice paid valuation ≤ offered)

/-- A cash bid rises by itself to the highest price that the bidder pays beside it. [RD:2007:1066 art. 32] «determinará automáticamente la elevación del precio ofrecido hasta el más alto de los satisfechos» -/
def raisedPrice (offered : NatCents) (paidBeside : List NatCents) : NatCents := paidBeside.foldl max offered

/-- Buying beside a bid that hangs on a least number of acceptances wipes out its conditions. [RD:2007:1066 art. 32] «determinará la eliminación de la condición señalada y de cualquier otra que se hubiera establecido» -/
def conditionsStand (leastAcceptanceAsked boughtBeside : Bool) : Bool := !(leastAcceptanceAsked && boughtBeside)

/-- A delisting bid: cash only, at the greater of two prices. [RD:2007:1066 art. 10] «sólo podrá formularse como compraventa, debiendo consistir en dinero la totalidad del precio» [RD:2007:1066 art. 10] «no podrá ser inferior al mayor que resulte» -/
def delistingPrice (paid : List NatCents) (valuation : NatCents) : NatCents := max (equitablePrice paid valuation) valuation

/-- When a cash alternative must be given (also in the exceptional circumstances of article 117 of the law: [L:2023:6 art. 117] «se deberá incluir, al menos como alternativa, una contraprestación o precio en efectivo»). [RD:2007:1066 art. 14] «el 5 por ciento o más de los derechos de voto» [RD:2007:1066 art. 14] «Cuando se trate de una oferta obligatoria» [RD:2007:1066 art. 14] «salvo que se ofrezcan en canje valores admitidos a negociación» -/
def cashAlternativeDue (mandatory exceptional : Bool) (boughtForCashTwelveMonths : BasisPoints) (exchangeForUnlisted : Bool) : Bool :=
  mandatory || exceptional || decide (500 ≤ boughtForCashTwelveMonths) || exchangeForUnlisted

/-- [RD:2007:1066 art. 30] «no podrán estar sometidas a condición alguna, salvo lo dispuesto en el articulo 26» (authorisation by competition and other authorities). -/
def conditionLawful (mandatory onlyAuthorisationOfAuthorities verifiableAtEnd : Bool) : Bool :=
  if mandatory then onlyAuthorisationOfAuthorities else onlyAuthorisationOfAuthorities || verifiableAtEnd

/-- The whole cash is guaranteed. [RD:2007:1066 art. 16] «se puede hacer frente íntegramente a cualquier contraprestación en efectivo» [RD:2007:1066 art. 15] «aval de entidad de crédito» -/
def fundsGuaranteed (cash guaranteed : NatCents) : Bool := decide (cash ≤ guaranteed)

/-! ## Days -/

/-- [RD:2007:1066 art. 17] «durante el mes siguiente a la fecha en que se haya hecho pública la decisión de formular la oferta» -/
def applicationBy (announced : Date) : Date := civilExpiry announced (.months 1)

/-- [RD:2007:1066 art. 17] «siete días hábiles» [RD:2007:1066 art. 17] «se entenderá admitida a trámite» -/
def admissionBy (p : Place) (complete : Date) : Date := adminDaysExpiry p complete 7

/-- [RD:2007:1066 art. 21] «veinte días hábiles» -/
def authorisationBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 20

/-- [RD:2007:1066 art. 22] «cinco días hábiles» -/
def publicationBy (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 5

/-- [RD:2007:1066 art. 23] «no siendo inferior a quince días naturales ni superior a setenta» [RD:2007:1066 art. 44] «treinta días naturales» (competing bids). -/
def acceptancePeriodLawful (naturalDays : Nat) (competing : Bool) : Bool :=
  if competing then naturalDays == 30 else decide (15 ≤ naturalDays) && decide (naturalDays ≤ 70)

/-- [RD:2007:1066 art. 24] «en el plazo máximo de diez días naturales a partir de la fecha de inicio del plazo de aceptación» -/
def boardReportBy (acceptanceStart : Date) : Date := civilExpiry acceptanceStart (.days 10)

/-- [RD:2007:1066 art. 34] «podrán ser revocadas en cualquier momento antes del último día del plazo de aceptación» -/
def acceptanceRevocable (today lastDay : Date) : Bool := decide (today < lastDay)

/-- [RD:2007:1066 art. 34] «carecerán de validez si se someten a condición» -/
def acceptanceValid (conditional : Bool) : Bool := !conditional

/-- Better terms: [RD:2007:1066 art. 31] «en cualquier momento anterior a los últimos 5 días naturales previstos para su aceptación, siempre que tal revisión implique un trato más favorable» -/
def changeLawful (today lastDay : Date) (moreFavourable : Bool) : Bool := moreFavourable && decide (today.addDays 5 ≤ lastDay)

/-- [RD:2007:1066 art. 42] «hasta el quinto día natural anterior a la finalización de su plazo de aceptación» For no fewer securities, and better: [RD:2007:1066 art. 42] «Mejorar la última oferta precedente» -/
def competingBidLawful (filed lastDay : Date) (noFewerSecurities better : Bool) : Bool :=
  decide (filed.addDays 5 ≤ lastDay) && noFewerSecurities && better

/-- Fee that the target may promise the first bidder for his costs should another bid win. [RD:2007:1066 art. 42] «no podrá ser superior al 1 por ciento del importe total efectivo de la oferta, deberá ser aprobada por el consejo de administración, con el informe favorable de los asesores financieros de la sociedad» -/
def breakFeeLawful (fee bid : NatCents) (firstBidder boardApproved advisersFavourable inProspectus : Bool) : Bool :=
  firstBidder && boardApproved && advisersFavourable && inProspectus && decide (100 * fee ≤ bid)

/-- First day of a new bid after a failed voluntary one. [RD:2007:1066 art. 39] «hasta transcurridos seis meses» -/
def newBidFrom (resultPublished : Date) : Date := (civilExpiry resultPublished (.months 6)).addDays 1

/-! ## The board of the target -/

/-- Acts between the announcement and the result. -/
inductive Defence where
  | seekingOtherBids
  | issueOfSecurities
  | saleOfAssetsThatFrustrates
  | extraordinaryDividend
  /-- An act that cannot hinder the bid. -/
  | harmlessBusiness
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 114] «deberán obtener la autorización previa de la junta general de accionistas» [L:2023:6 art. 114] «con excepción de la búsqueda de otras ofertas» [RD:2007:1066 art. 28] «salvo que los correspondientes acuerdos societarios hubieran sido aprobados con carácter previo» (dividends). -/
def defenceLawful (d : Defence) (authorisedByMeeting dividendDecidedAndPublicBefore : Bool) : Bool :=
  match d with
  | .seekingOtherBids | .harmlessBusiness => true
  | .extraordinaryDividend => authorisedByMeeting || dividendDecidedAndPublicBefore
  | _ => authorisedByMeeting

/-! ## Forced sales, delisting, pro rata -/

/-- Both conditions, for the bidder and for the remaining holders alike. [RD:2007:1066 art. 47] «dirigida a la totalidad de los valores» [RD:2007:1066 art. 47] «sea titular de valores que representen al menos el 90 por 100 del capital con derecho de voto»
    [RD:2007:1066 art. 47] «aceptada por titulares de valores que representen al menos el 90 por 100 de los derechos de voto a los que se hubiera dirigido» -/
def forcedSaleOpen (bidForAll : Bool) (heldAfter accepted : BasisPoints) : Bool := bidForAll && decide (9000 ≤ heldAfter) && decide (9000 ≤ accepted)

/-- [RD:2007:1066 art. 48] «tres meses a contar desde la fecha de finalización del plazo de aceptación» The price is that of the bid. -/
def forcedSaleBy (acceptanceEnd : Date) : Date := civilExpiry acceptanceEnd (.months 3)

/-- A company that leaves the regulated market. [L:2023:6 art. 65] «deberá promover una oferta pública de adquisición dirigida a todos los valores afectados por la exclusión» [L:2023:6 art. 65] «al menos el setenta y cinco por ciento del capital con derecho a voto» `otherException`: one of the others of article 11 of the decree, such as [RD:2007:1066 art. 11] «acuerden por unanimidad la exclusión de negociación con renuncia a la venta de sus valores» -/
def delistingBidDue (priorBidForAll priceSufficient : Bool) (heldAfter : BasisPoints) (otherException : Bool) : Bool :=
  !((priorBidForAll && priceSufficient && decide (7500 ≤ heldAfter)) || otherException)

/-- Own shares allowed after a delisting bid by the company itself, by the law and by the decree. [L:2023:6 art. 65] «será el 20 por ciento del capital social» [RD:2007:1066 art. 10] «será del 10 por ciento del capital social» -/
def ownShareLimit (byDecree : Bool) : BasisPoints := if byDecree then 1000 else 2000

/-- A partial bid with too many acceptances: first a quarter of the bid is shared evenly. [RD:2007:1066 art. 38] «dividir el 25 por 100 del total de la oferta entre el número de aceptaciones» -/
def linearShare (bidSize acceptances offered : Nat) : Nat := min offered (bidSize / 4 / acceptances)

/-- Failing to bid, breach of passivity and refusal of the forced purchase: [L:2023:6 art. 301] «serán siempre muy graves» Faults in publication and papers only if relevant or significant. -/
def veryGrave (dutyToBidPassivityOrForcedSale relevantOrSignificant : Bool) : Bool := dutyToBidPassivityOrForcedSale || relevantOrSignificant

/-- What the law asks of a voluntary bid that frees from the mandatory one. [L:2023:6 art. 117] «La oferta obligatoria contemplada en el artículo 108 no será exigible cuando el control se haya adquirido tras una oferta voluntaria por la totalidad de los valores» -/
def lawFrees : Origin → Bool
  | .voluntaryBidForAll _ _ => true
  | _ => false

/-! ## Theorems -/

/-- FINDING: the law frees from the mandatory bid after any voluntary bid for all securities that kept the rules of the chapter, which name no price for a voluntary bid; the decree frees only at an equitable price or with acceptance by half of the votes addressed. Reading adopted: "all the requirements" of the law do not bring in the equitable price of article 108.
    [L:2023:6 art. 117] «que haya cumplido todos los requisitos recogidos en este capítulo» [RD:2007:1066 art. 8] «que la oferta haya sido formulada a un precio equitativo» -/
theorem decree_narrower : ∃ o : Origin, lawFrees o = true ∧ o.exempt = false := ⟨.voluntaryBidForAll false 4000, by decide⟩

/-- FINDING: the decree still has the old limit of own shares in a delisting bid, half of that of the law, which stands above it. -/
theorem own_share_limits_differ : 2 * ownShareLimit true = ownShareLimit false := rfl

/-- 30 per cent is enough whatever the board. -/
theorem thirty_per_cent (v n : Nat) (w : Bool) : (Stake.mk 3000 v n w).control = true := by simp [Stake.control]

/-- Below 30 per cent with at most half of the board there is no control. -/
theorem below_without_board (s : Stake) (h : s.votes < 3000) (hb : 2 * s.directorsNamed ≤ s.boardSize) : s.control = false := by
  have h1 : ¬ 3000 ≤ s.votes := Nat.not_le.mpr h
  have h2 : ¬ s.boardSize < 2 * s.directorsNamed := Nat.not_lt.mpr hb
  simp [Stake.control, h1, h2]

/-- More votes never end the control. -/
theorem control_monotone (s : Stake) (v : BasisPoints) (h : s.votes ≤ v) (hc : s.control = true) : ({ s with votes := v } : Stake).control = true := by
  simp only [Stake.control, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases hc with hc | ⟨⟨h0, h1⟩, h2⟩
  · exact Or.inl (Nat.le_trans hc h)
  · exact Or.inr ⟨⟨Nat.lt_of_lt_of_le h0 h, h1⟩, h2⟩

/-- Selling the excess does not help who voted with it meanwhile. -/
theorem voting_spoils_escape (s : Stake) (o : Origin) (hc : s.control = true) (ho : o.exempt = false) : bidDue s o ⟨false, true, true⟩ = true := by
  simp [bidDue, hc, ho]

/-- 90 per cent of the votes after the bid does not open the forced sale when fewer than 90 per cent of those addressed accepted. -/
theorem second_condition_needed (h a : BasisPoints) (ha : a < 9000) : forcedSaleOpen true h a = false := by
  have : ¬ (9000 ≤ a) := Nat.not_le.mpr ha
  simp [forcedSaleOpen, this]

/-- A delisting bid is never cheaper than a mandatory one. -/
theorem delisting_at_least_equitable (paid : List NatCents) (v : NatCents) : equitablePrice paid v ≤ delistingPrice paid v := Nat.le_max_left _ _

/-! ## Worked cases -/

/-- Control by purchase on 31 January 2027: by 28 February; by merger: by 30 April. -/
example : fileBy .purchaseOrPact ⟨2027, 1, 31⟩ = ⟨2027, 2, 28⟩ ∧ fileBy .indirectOrSupervening ⟨2027, 1, 31⟩ = ⟨2027, 4, 30⟩ := by decide

/-- 25 per cent with 6 of 11 directors within the 24 months: a bid; with 5 of 10: none. -/
example : bidDue ⟨2500, 6, 11, true⟩ .purchaseOrPact ⟨false, false, false⟩ = true ∧ bidDue ⟨2500, 5, 10, true⟩ .purchaseOrPact ⟨false, false, false⟩ = false := by decide

/-- Paid 8, 10 and 9 euros a share within the year: the bid is at least at 10. -/
example : priceLawful true false (euros 9) [euros 8, euros 10, euros 9] (euros 7) = false ∧ priceLawful true false (euros 10) [euros 8, euros 10, euros 9] (euros 7) = true := by decide

end SpanishLaw.Business.TakeoverBids
