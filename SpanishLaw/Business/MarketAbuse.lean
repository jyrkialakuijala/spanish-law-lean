import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Market abuse: insider dealing, manipulation, disclosure, insider lists, suspicious orders

The Spanish side of the rules: disclosure through the securities commission, trades of managers from 20 000 euros, the gravity and the fines of each breach, and the
crimes of articles 284 to 285 quater.

COVERS L:2023:6 225-231, 297, 318
COVERS LO:1995:10 284, 285, 285-bis, 285-ter, 285-quater, 288
LEFT OUT L:2023:6 225, 228: rules that the commission may make, technical means of publication
LEFT OUT L:2023:6 230, 231: publication of managers' trades by the trading systems
LEFT OUT L:2023:6 297: the shape of a "relevant" amount or benefit, which the law leaves open
LEFT OUT LO:1995:10 284, 285: aggravation of habit and notorious importance, concurrence with other crimes
LEFT OUT LO:1995:10 288: penalties of legal persons for other crimes
What inside information and manipulation are, the closed period of thirty days, the three working days for managers' trades, the contents of insider lists and the "without delay" of suspicious orders stand only in the EU
regulation 596/2014 (arts. 7, 8, 12, 16, 18, 19): inputs here.
-/

namespace SpanishLaw.Business.MarketAbuse

open SpanishLaw.Core

/-! ## Disclosure -/

/-- An issuer with inside information that concerns it directly. -/
structure Issuer where
  /-- Traded or admission asked on a Spanish regulated market. -/
  onSpanishRegulatedMarket : Bool
  toldCommissionAsSoonAsPossible : Bool
  /-- Delay under article 17.4 of the regulation, whose conditions are met. -/
  delayAllowed : Finding
  /-- The commission was told of the delay. -/
  delayNotified : Bool
  /-- The commission asked for the reasons. -/
  reasonsAsked : Bool
  reasonsGiven : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 226] «deberán comunicar tan pronto como sea posible a la CNMV la información privilegiada que les concierna directamente» [L:2023:6 art. 229] «no estará obligado a remitir la justificación de la concurrencia de las condiciones que permiten tal retraso cuando realice la preceptiva comunicación del mismo a la CNMV, salvo que esta lo solicite expresamente»
`none`: a delay not yet assessed, or an issuer only on a multilateral or organised system, whose duty stands in article 17 of the EU regulation and not in article 226. -/
def Issuer.lawful (i : Issuer) : Option Bool :=
  if !i.onSpanishRegulatedMarket then none
  else if i.toldCommissionAsSoonAsPossible then some true
  else if !i.delayNotified || (i.reasonsAsked && !i.reasonsGiven) then some false
  else i.delayAllowed.decide true false

/-- Inside information and other relevant information are kept apart. [L:2023:6 art. 228] «cuando se haga pública información privilegiada, se hará constar expresamente tal condición» [L:2023:6 art. 227] «comunicarán también a la CNMV las restantes informaciones de carácter financiero o corporativo» that the law makes public or that they find worth it. -/
def publicationLawful (isInside markedAsInside : Bool) : Bool := isInside == markedAsInside

/-! ## Trades of managers -/

/-- Trades of one person with management duties, or closely linked to one, in the calendar year, in order: which must be notified. The sum is without netting. [L:2023:6 art. 230] «nacerá cuando, dentro de un año natural, la suma sin compensaciones de todas las operaciones alcance la cifra de 20 000 euros. A partir de esa primera comunicación, los sujetos obligados deberán comunicar todas y cada una de
    las operaciones subsiguientes» -/
def mustNotify (earlierThisYear : List NatCents) (thisTrade : NatCents) : Bool := decide (euros 20000 ≤ earlierThisYear.sum + thisTrade)

/-! ## Infringements -/

/-- The letters of [L:2023:6 art. 297] «Son infracciones los incumplimientos de las obligaciones establecidas en los siguientes artículos del Reglamento (UE) n.º 596/2014» -/
inductive Breach where
  /-- Letter a), duties of information of articles 103, 105, 106 of the law. -/
  | holdingsOrOwnShares
  /-- Letter b), trades of managers (art. 19). -/
  | managersTrades
  /-- Letter c), manipulation (art. 15). -/
  | manipulation
  /-- Letter d), insider dealing or unlawful disclosure (art. 14). -/
  | insiderDealing
  /-- Letter e), disclosure by issuers (art. 17). -/
  | issuerDisclosure
  /-- Letter f), no systems to detect suspicious orders (art. 16). -/
  | noDetectionSystems
  /-- Letter g), insider lists (art. 18). -/
  | insiderLists
  /-- Letter h), notices of trading venues on instruments (art. 4). -/
  | venueNotices
  /-- Letter i), a suspicious order was not reported (art. 16). -/
  | suspiciousOrderNotReported
  deriving DecidableEq, Repr

inductive Gravity where
  | grave
  | veryGrave
  deriving DecidableEq, Repr

/-- What weighs in one case. -/
structure Weight where
  /-- Interest in hiding or gross negligence. -/
  concealment : Bool
  significantPriceChange : Bool
  relevantFunds : Bool
  relevantBenefit : Bool
  /-- Knew the information as a member of the bodies of the issuer, by profession, work or function, or is or should have been in an insider list. -/
  insiderByOffice : Bool
  /-- Transparency and integrity of the market in grave danger. -/
  marketEndangered : Bool
  /-- No list, or one with essential defects on the identity of the insiders or the date and time of access. -/
  noUsableList : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 297] «cuando exista un interés de ocultación o negligencia grave» «1.º la conducta produzca una alteración significativa de la cotización, 2.º el importe de los fondos utilizados o el volumen o el valor de los instrumentos financieros utilizados en la comisión de la infracción sea relevante» «3.º el infractor haya tenido conocimiento de la información por su condición de miembro de los órganos de
    administración» «cuando se haya puesto en grave riesgo la transparencia e integridad del mercado. e) Las infracciones tipificadas en las letras f) y h) del apartado anterior serán muy graves en todos los supuestos. f) La infracción tipificada en la letra g) del apartado anterior, en caso de ausencia de lista de iniciados, o cuando su llevanza se realiza con vicios o defectos esenciales» «La infracción tipificada en
    la letra i) del apartado anterior será grave en todos los supuestos.» -/
def gravity (b : Breach) (w : Weight) : Gravity :=
  let very := match b with
    | .holdingsOrOwnShares | .managersTrades => w.concealment
    | .manipulation => w.significantPriceChange || w.relevantFunds || w.relevantBenefit
    | .insiderDealing => w.relevantFunds || w.relevantBenefit || w.insiderByOffice
    | .issuerDisclosure => w.marketEndangered
    | .noDetectionSystems | .venueNotices => true
    | .insiderLists => w.noUsableList
    | .suspiciousOrderNotReported => false
  if very then .veryGrave else .grave

/-! ## Fines -/

/-- The group of articles of the regulation by which the fine is set; `none` when article 318 names no amount. -/
inductive Tier where
  /-- Articles 14 or 15. -/
  | abuse
  /-- Articles 16 or 17. -/
  | detectionAndDisclosure
  /-- Articles 18, 19 or 20. -/
  | listsAndManagers
  deriving DecidableEq, Repr

def Breach.tier : Breach → Option Tier
  | .insiderDealing | .manipulation => some .abuse
  | .noDetectionSystems | .suspiciousOrderNotReported | .issuerDisclosure => some .detectionAndDisclosure
  | .insiderLists | .managersTrades => some .listsAndManagers
  | .holdingsOrOwnShares | .venueNotices => none

/-- Highest fine of a legal person with a yearly turnover. [L:2023:6 art. 318] «hasta la mayor de las siguientes cantidades: 1.º por las infracciones de los artículos 14 o 15 del Reglamento, 30 000 000 de euros o el treinta por ciento del volumen de negocios anual total» «5 000 000 de euros o el cuatro por ciento de su volumen de negocios anual total» «2 000 000 de euros» and for grave ones «15 000 000 de euros o el
    quince por ciento del volumen de negocios anual total» «2 500 000 de euros o el dos por ciento de su volumen de negocios anual total» «1 000 000 de euros» -/
def firmFineCap (t : Tier) (g : Gravity) (turnover : NatCents) : NatCents :=
  match t, g with
  | .abuse, .veryGrave => max (euros 30000000) (applyBpsFloor turnover 3000)
  | .abuse, .grave => max (euros 15000000) (applyBpsFloor turnover 1500)
  | .detectionAndDisclosure, .veryGrave => max (euros 5000000) (applyBpsFloor turnover 400)
  | .detectionAndDisclosure, .grave => max (euros 2500000) (applyBpsFloor turnover 200)
  | .listsAndManagers, .veryGrave => euros 2000000
  | .listsAndManagers, .grave => euros 1000000

/-- Highest fine of a natural person. [L:2023:6 art. 318] «1.º por las infracciones de los artículos 14 o 15, 10 000 000 de euros, 2.º por las infracciones de los artículos 16 o 17, 2 000 000 de euros, 3.º por las infracciones de los artículos 18, 19 o 20, 1 000 000 de euros.» «5 000 000 de euros, 2.º por las infracciones de los artículos 16 o 17 del Reglamento, 1 000 000 de euros, 3.º por las infracciones de los
    artículos 18, 19 o 20, 500 000 euros» -/
def personFineCap (t : Tier) (g : Gravity) : NatCents :=
  match t, g with
  | .abuse, .veryGrave => euros 10000000
  | .abuse, .grave => euros 5000000
  | .detectionAndDisclosure, .veryGrave => euros 2000000
  | .detectionAndDisclosure, .grave => euros 1000000
  | .listsAndManagers, .veryGrave => euros 1000000
  | .listsAndManagers, .grave => euros 500000

/-! ## Crimes -/

/-- Amounts and effects of one abuse. -/
structure Harm where
  benefit : NatCents
  damage : NatCents
  /-- Funds or value of the instruments used. -/
  used : NatCents
  graveImpactOnMarket : Bool
  deriving DecidableEq, Repr

/-- The three alternative marks shared by false news (number 2.º) and by manipulating trades, signals and orders (number 3.º). [LO:1995:10 art. 284] «un beneficio superior a doscientos cincuenta mil euros o causara un perjuicio de idéntica cantidad; b) que el importe de los fondos empleados fuera superior a dos millones de euros; c) que se causara un grave impacto en la integridad del mercado»
Reading adopted, here and in article 285: the benefit must exceed the sum, a damage of just that sum is enough («de idéntica cantidad»). -/
def Harm.manipulationCriminal (h : Harm) : Bool := decide (euros 250000 < h.benefit) || decide (euros 250000 ≤ h.damage) || decide (euros 2000000 < h.used) || h.graveImpactOnMarket

/-- False news or rumours: beside one of the marks, knowingly false data, the aim to move or hold the price, and some benefit are needed. [LO:1995:10 art. 284] «ofreciendo a sabiendas datos económicos total o parcialmente falsos con el fin de alterar o preservar el precio de cotización de un instrumento financiero» «cuando obtuvieran, para sí o para tercero, un beneficio, siempre que concurra alguna de las siguientes circunstancias» -/
def Harm.falseNewsCriminal (h : Harm) (knowinglyFalse aimsAtPrice : Bool) : Bool := knowinglyFalse && aimsAtPrice && decide (0 < h.benefit) && h.manipulationCriminal

/-- Altering prices by violence, threat, deceit or other artifice is a crime without any amount. [LO:1995:10 art. 284] «Empleando violencia, amenaza, engaño o cualquier otro artificio, alterasen los precios que hubieren de resultar de la libre concurrencia» -/
def deceitfulPriceAlterationCriminal (artifice pricesAltered : Bool) : Bool := artifice && pricesAltered

/-- Dealing on inside information, or recommending to deal. [LO:1995:10 art. 285] «un beneficio superior a quinientos mil euros o causara un perjuicio de idéntica cantidad; b) que el valor de los instrumentos financieros empleados fuera superior a dos millones de euros; c) que se causara un grave impacto en la integridad del mercado» -/
def Harm.insiderCriminal (h : Harm) : Bool := decide (euros 500000 < h.benefit) || decide (euros 500000 ≤ h.damage) || decide (euros 2000000 < h.used) || h.graveImpactOnMarket

/-- How the person came to the information. -/
inductive Access where
  | organOfIssuer
  | shareholder
  | profession
  | crime
  /-- By any other way: then he must know that it is inside information. -/
  | other (knewItWasInside : Bool)
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 285] «quien sea miembro de los órganos de administración, gestión o supervisión del emisor» «quien participe en el capital del emisor» «quien la conozca con ocasión del ejercicio de su actividad profesional o empresarial, o en el desempeño de sus funciones, y quien la obtenga a través de una actividad delictiva» «la obtenga de cualquier modo distinto de los previstos en el apartado anterior y la utilice
    conociendo que se trata de información privilegiada» -/
def Access.punishable : Access → Bool
  | .other knew => knew
  | _ => true

/-- Disclosure outside the normal exercise of the work. [LO:1995:10 art. 285-bis] «quien poseyera información privilegiada y la revelare fuera del normal ejercicio de su trabajo, profesión o funciones, poniendo en peligro la integridad del mercado o la confianza de los inversores» «se incluirá la revelación de información privilegiada en una prospección de mercado cuando se haya realizado sin observar los requisitos» -/
def disclosureCriminal (outsideNormalWork endangersMarketOrTrust : Bool) (soundingWithoutRules : Bool) : Bool := (outsideNormalWork || soundingWithoutRules) && endangersMarketOrTrust

/-- Prison in months for abuse under articles 284 and 285: least and most, and the upper half for employees of investment firms and banks. [LO:1995:10 art. 284] «prisión de seis meses a seis años» «Si el responsable del hecho fuera trabajador o empleado de una empresa de servicios de inversión, entidad de crédito, autoridad supervisora o reguladora, o entidad rectora de mercados regulados o centros de negociación, las penas
    se impondrán en su mitad superior.» [LO:1995:10 art. 285] «Las penas previstas en este artículo se impondrán, en sus respectivos casos, en su mitad superior si el responsable del hecho fuera trabajador o empleado» -/
def prisonRange (employeeOfFinancialFirm : Bool) : Nat × Nat := if employeeOfFinancialFirm then (39, 72) else (6, 72)

/-- Prison in months for unlawful disclosure. Article 285 bis has no upper half for employees of financial firms. [LO:1995:10 art. 285-bis] «prisión de seis meses a cuatro años, multa de doce a veinticuatro meses e inhabilitación especial para el ejercicio de la profesión o actividad de uno a tres años» -/
def disclosurePrisonRange : Nat × Nat := (6, 48)

/-- Incitement, conspiracy and proposal are punished too, one or two degrees lower. [LO:1995:10 art. 285-quater] «La provocación, la conspiración y la proposición para cometer los delitos previstos en los artículos 284 a 285 bis se castigará, respectivamente, con la pena inferior en uno o dos grados.» Which one the court chooses. [LO:1995:10 art. 285-ter] «se extenderán a los instrumentos financieros, contratos, conductas, operaciones y
    órdenes previstos en la normativa europea y española» -/
def preparationPunishable : Bool := true

/-- A legal person (a bank, say) that is liable under article 31 bis is fined too: [LO:1995:10 art. 288] «Multa de dos a cinco años, o del triple al quíntuple del beneficio obtenido o que se hubiere podido obtener si la cantidad resultante fuese más elevada» when the crime carries more than two years. Highest proportional fine. -/
def bankProportionalFineCap (benefit : NatCents) : NatCents := 5 * benefit

/-! ## Theorems -/

/-- FINDING: letter h) (notices of venues, article 4 of the regulation) is always a very grave infringement, but article 318 sets amounts only for articles 14 to 20, so the special scale has none for it; only the general one is left. Letter a) lists duties of the law itself as if they were duties of the regulation; their amounts stand in article 314. -/
theorem no_amount_for_letter_h (w : Weight) : gravity .venueNotices w = .veryGrave ∧ Breach.venueNotices.tier = none := by constructor <;> rfl

/-- FINDING: a firm that has no system at all commits a very grave infringement, while one that saw a suspicious order and kept silent on purpose commits only a grave one, in all cases. -/
theorem silence_less_grave (w : Weight) : gravity .noDetectionSystems w = .veryGrave ∧ gravity .suspiciousOrderNotReported w = .grave := by constructor <;> rfl

/-- A bank employee who deals on what he learned at work: always very grave, whatever the sum. -/
theorem insider_by_office (w : Weight) (h : w.insiderByOffice = true) : gravity .insiderDealing w = .veryGrave := by simp [gravity, h]

/-- What is criminal insider dealing by its amounts would be criminal as manipulation too; not the other way round. -/
theorem lower_mark_for_manipulation (h : Harm) (hc : h.insiderCriminal = true) : h.manipulationCriminal = true := by
  simp only [Harm.insiderCriminal, Harm.manipulationCriminal, Bool.or_eq_true, decide_eq_true_eq] at *
  unfold euros NatCents at *
  rcases hc with ((hc | hc) | hc) | hc
  · left; left; left; omega
  · left; left; right; omega
  · left; right; exact hc
  · right; exact hc

/-- Once the 20 000 euros are reached every later trade must be notified, however small. -/
theorem every_later_trade (l : List NatCents) (a b : NatCents) (h : mustNotify l a = true) : mustNotify (l ++ [a]) b = true := by
  simp only [mustNotify, decide_eq_true_eq, List.sum_append, List.sum_cons, List.sum_nil] at *
  unfold euros NatCents at *
  omega

/-- The grave fine is never above the very grave one. -/
theorem person_caps_ordered (t : Tier) : personFineCap t .grave ≤ personFineCap t .veryGrave := by cases t <;> decide

/-- False news without any benefit is no crime of number 2.º, whatever damage it does; manipulating orders with the same damage are. -/
theorem false_news_needs_benefit (h : Harm) (k a : Bool) (h0 : h.benefit = 0) : h.falseNewsCriminal k a = false := by simp [Harm.falseNewsCriminal, h0]

/-- An unassessed delay is never answered. -/
theorem delay_unassessed (i : Issuer) (hm : i.onSpanishRegulatedMarket = true) (ht : i.toldCommissionAsSoonAsPossible = false) (hn : i.delayNotified = true)
    (hr : i.reasonsAsked = false) (hd : i.delayAllowed = .unassessed) : i.lawful = none := by simp [Issuer.lawful, hm, ht, hn, hr, hd, Finding.decide]

/-! ## Worked cases -/

/-- A manager buys for 12 000 euros and sells for 8 000: the sum is 20 000, without netting. -/
example : mustNotify [euros 12000] (euros 8000) = true ∧ mustNotify [euros 12000] (euros 7999) = false := by decide

/-- Benefit of 400 000 euros with instruments of 1 500 000: insider dealing stays administrative, manipulation is a crime. -/
example : (Harm.mk (euros 400000) 0 (euros 1500000) false).insiderCriminal = false ∧ (Harm.mk (euros 400000) 0 (euros 1500000) false).manipulationCriminal = true := by decide

/-- A bank with a turnover of 200 million, very grave insider dealing: 60 million. -/
example : firmFineCap .abuse .veryGrave (euros 200000000) = euros 60000000 := by decide

end SpanishLaw.Business.MarketAbuse
