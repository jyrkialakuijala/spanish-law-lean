import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Amendment of the statutes, increase and reduction of capital

For S.L. and S.A. that are not listed; arts. 503 to 508 and 510 change the pre-emption and the increase for listed companies. Majorities are in
`Business/Resolutions`; withdrawal and exclusion of members in `Business/Withdrawal`.

COVERS RDLEG:2010:1 285-345
LEFT OUT RDLEG:2010:1 286, 287, 288, 290: documents, contents of the notice, reference to the majorities, deed and register
LEFT OUT RDLEG:2010:1 295, 302, 312, 313, 314: kinds of increase, conversion of bonds, duty to pay and wording of the deed
LEFT OUT RDLEG:2010:1 299: insurance companies
LEFT OUT RDLEG:2010:1 309: form of the subscription
LEFT OUT RDLEG:2010:1 319, 323, 324, 341: publication, balance sheet, wording of the resolution, *bonos de disfrute*
LEFT OUT RDLEG:2010:1 325: use of the surplus that a reduction for losses leaves
-/

namespace SpanishLaw.Business.CapitalChanges

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Amendment -/

/-- An amendment by its effect. -/
inductive Amendment where
  | ordinary
  /-- Move of the seat within Spain. -/
  | seatWithinSpain
  /-- New duties for members. -/
  | newDuties
  /-- S.L.: touches the individual rights of members. -/
  | individualRights
  /-- S.A.: touches the rights of a class of shares, or of some shares of one class with discriminating effect. -/
  | classRights
  /-- Partnership by shares: appointment of directors, regime of administration, change of the purpose, continuation beyond the term. -/
  | unlimitedPartnersMatter
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 285] «Por excepción a lo establecido en el apartado anterior el órgano de administración será competente para cambiar el domicilio social dentro del territorio nacional, salvo disposición contraria de los estatutos. Se considerará que hay disposición contraria de los
    estatutos solo cuando los mismos establezcan expresamente que el órgano de administración no ostenta esta competencia.» So a clause that merely says that the meeting amends the statutes, or that names the seat, takes nothing from the directors. The decree-law that brought this wording (RDL 15/2017) has a transitional rule for older statutes, not modelled. -/
def directorsMayMoveSeat (withinSpain statutesExpresslyDenyIt : Bool) : Bool := withinSpain && !statutesExpresslyDenyIt

/-- Consents beside the resolution of the general meeting. -/
structure Consents where
  /-- Each member touched agrees. -/
  allAffected : Bool
  /-- Separate resolution of the class touched, with quorum and majority of an amendment. Where only some shares of a class are touched, both the resolution of these and that of the others.
      [RDLEG:2010:1 art. 293] «Cuando la modificación solo afecte a una parte de las acciones pertenecientes a la misma y, en su caso, única clase y suponga un trato discriminatorio entre ellas, se considerará a efectos de lo dispuesto en este artículo que constituyen clases independientes las acciones afectadas y las no afectadas por la modificación; siendo preciso, por tanto, el acuerdo separado de cada una de ellas.» -/
  affectedClass : Bool
  allUnlimitedPartners : Bool

/-- [RDLEG:2010:1 art. 291] «Cuando la modificación de los estatutos implique nuevas obligaciones para los socios deberá adoptarse con el consentimiento de los afectados.»
    [RDLEG:2010:1 art. 292] «Cuando la modificación afecte a los derechos individuales de cualquier socio de una sociedad de responsabilidad limitada deberá adoptarse con el consentimiento de los afectados.»
    [RDLEG:2010:1 art. 293] «Para que sea válida una modificación estatutaria que afecte directa o indirectamente a los derechos de una clase de acciones, será preciso que haya sido acordada por la junta general, con los requisitos establecidos en esta ley, y también por la mayoría de las acciones
    pertenecientes a la clase afectada.» «Se reputará que entraña trato discriminatorio cualquier modificación que, en el plano sustancial, tenga un impacto, económico o político, claramente asimétrico en unas y otras acciones o en sus titulares.»
    [RDLEG:2010:1 art. 285] «Cualquier modificación de los estatutos será competencia de la junta general.»
    [RDLEG:2010:1 art. 294] «Cuando la modificación de los estatutos de la sociedad comanditaria por acciones tenga por objeto el nombramiento de administradores, la modificación del régimen de administración, el cambio de objeto social o la continuación de la sociedad más allá del término previsto en los estatutos el acuerdo será preciso que haya sido acordada
    por la junta general, con los requisitos establecidos en esta ley, y también con el consentimiento de todos los socios colectivos.» -/
def amendmentValid (k : Kind) (a : Amendment) (byMeeting byDirectors statutesExpresslyDenyDirectors : Bool) (c : Consents) : Bool :=
  match a with
  | .seatWithinSpain => byMeeting || (byDirectors && directorsMayMoveSeat true statutesExpresslyDenyDirectors)
  | .ordinary => byMeeting
  | .newDuties => byMeeting && c.allAffected
  | .individualRights => byMeeting && (k.stockRules || c.allAffected)
  | .classRights => byMeeting && (!k.stockRules || c.affectedClass)
  | .unlimitedPartnersMatter => byMeeting && (decide (k ≠ .partnershipByShares) || c.allUnlimitedPartners)

/-- One member of an S.L. can block the loss of a right of his own; one shareholder of an S.A. cannot, if his class agrees. -/
theorem single_member_veto :
    amendmentValid .limited .individualRights true false false ⟨false, true, false⟩ = false ∧ amendmentValid .stock .classRights true false false ⟨false, true, false⟩ = true ∧
    amendmentValid .partnershipByShares .unlimitedPartnersMatter true false false ⟨false, true, false⟩ = false := by decide

/-! ## Increase -/

/-- Where the value of the increase comes from. -/
inductive Source where
  | cash
  | inKind
  | claims
  /-- Wholly from profits or reserves that stand in the last approved balance sheet. -/
  | reserves
  deriving DecidableEq, Repr

inductive Method where
  | newShares
  | higherNominal
  deriving DecidableEq, Repr

/-- Whether every member must agree. [RDLEG:2010:1 art. 296] «Cuando el aumento haya de realizarse elevando el valor nominal de las participaciones o de las acciones será preciso el consentimiento de todos los socios, salvo en el caso de que se haga íntegramente con cargo a beneficios o reservas que ya
    figurasen en el último balance aprobado.» -/
def increaseNeedsAll (m : Method) (s : Source) : Bool := decide (m = .higherNominal) && decide (s ≠ .reserves)

/-- What the directors of an S.A. may be allowed to do themselves. [RDLEG:2010:1 art. 297] «El plazo para el ejercicio de esta facultad delegada no podrá exceder de un año, excepto en el caso de conversión de obligaciones en acciones.» «Estos aumentos no podrán ser superiores en ningún caso a la mitad del capital
    de la sociedad en el momento de la autorización y deberán realizarse mediante aportaciones dinerarias dentro del plazo máximo de cinco años a contar del acuerdo de la junta.» -/
inductive Delegation where
  /-- To set the day of an increase already resolved. -/
  | date (forConversionOfBonds : Bool)
  /-- To resolve increases themselves (*capital autorizado*): sum of all of them, and capital at the authorisation. -/
  | authorisedCapital (sum capitalThen : NatCents) (inCash : Bool)
  deriving DecidableEq, Repr

def Delegation.usable (d : Delegation) (k : Kind) (resolved today : Date) : Bool :=
  k.stockRules && match d with
  | .date bonds => bonds || decide (today ≤ civilExpiry resolved (.years 1))
  | .authorisedCapital sum cap cash => cash && decide (2 * sum ≤ cap) && decide (today ≤ civilExpiry resolved (.years 5))

theorem authorised_capital_example :
    (Delegation.authorisedCapital (euros 30000) (euros 60000) true).usable .stock ⟨2026, 6, 30⟩ ⟨2031, 6, 30⟩ = true ∧
    (Delegation.authorisedCapital (euros 30001) (euros 60000) true).usable .stock ⟨2026, 6, 30⟩ ⟨2026, 7, 1⟩ = false ∧
    (Delegation.authorisedCapital (euros 30000) (euros 60000) true).usable .limited ⟨2026, 6, 30⟩ ⟨2026, 7, 1⟩ = false ∧
    (Delegation.authorisedCapital (euros 30000) (euros 60000) false).usable .stock ⟨2026, 6, 30⟩ ⟨2026, 7, 1⟩ = false := by decide

/-- Whether an S.A. may raise capital for cash while old shares are not fully paid. [RDLEG:2010:1 art. 299] «será requisito previo, salvo para las entidades aseguradoras, el total desembolso de las acciones anteriormente emitidas» «No obstante lo establecido en el apartado anterior, podrá realizarse el aumento si existe
    una cantidad pendiente de desembolso que no exceda del tres por ciento del capital social.» -/
def cashIncreaseAllowed (k : Kind) (unpaid capital : NatCents) : Bool := !k.stockRules || decide (100 * unpaid ≤ 3 * capital)

/-- [RDLEG:2010:1 art. 298] «La prima deberá satisfacerse íntegramente en el momento de la asunción de las nuevas participaciones sociales o de la suscripción de las nuevas acciones.»
    [RDLEG:2010:1 art. 296] «el valor de cada una de las acciones de la sociedad, una vez aumentado el capital, habrá de estar desembolsado en una cuarta parte como mínimo» What must be paid at once for a share or participation. -/
def dueAtSubscription (k : Kind) (nominal premium : NatCents) : NatCents := premium + if k.stockRules then (nominal + 3) / 4 else nominal

theorem premium_always_in_full (k : Kind) (n p : NatCents) : p ≤ dueAtSubscription k n p := Nat.le_add_right _ _

/-- A claim against the company that is to become capital. -/
structure Claim where
  amount : NatCents
  /-- Liquid, due and enforceable. -/
  ripe : Bool
  due : Date
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 301] «éstos habrán de ser totalmente líquidos y exigibles» «al menos, un veinticinco por ciento de los créditos a compensar deberán ser líquidos, estar vencidos y ser exigibles, y el vencimiento de los restantes no podrá ser superior a cinco años» Counted by amount; the five years from the day of the
    resolution, a reading adopted here. -/
def claimsUsable (k : Kind) (cs : List Claim) (resolution : Date) : Bool :=
  if k.stockRules then
    decide ((cs.map Claim.amount).sum ≤ 4 * ((cs.filter Claim.ripe).map Claim.amount).sum) &&
      (cs.filter (fun c => !c.ripe)).all (fun c => decide (c.due ≤ civilExpiry resolution (.years 5)))
  else cs.all Claim.ripe

theorem claims_example :
    let cs := [Claim.mk (euros 25000) true ⟨2026, 1, 1⟩, Claim.mk (euros 75000) false ⟨2031, 3, 1⟩]
    claimsUsable .stock cs ⟨2026, 3, 1⟩ = true ∧ claimsUsable .limited cs ⟨2026, 3, 1⟩ = false ∧ claimsUsable .stock cs ⟨2026, 2, 28⟩ = false := by decide

/-- Reserves that can be turned into capital: the legal reserve wholly in an S.L., in an S.A. only what is above a tenth of the new capital. [RDLEG:2010:1 art. 303] «podrán utilizarse para tal fin las reservas disponibles, las reservas por prima de asunción de participaciones sociales o de emisión de acciones y la reserva legal en
    su totalidad, si la sociedad fuera de responsabilidad limitada, o en la parte que exceda del diez por ciento del capital ya aumentado, si la sociedad fuera anónima» -/
def legalReserveUsable (k : Kind) (legalReserve newCapital : NatCents) : NatCents := if k.stockRules then legalReserve - (newCapital + 9) / 10 else legalReserve

/-- [RDLEG:2010:1 art. 303] «un balance aprobado por la junta general referido a una fecha comprendida dentro de los seis meses inmediatamente anteriores al acuerdo de aumento del capital»
    [RDLEG:2010:1 art. 323] «deberá referirse a una fecha comprendida dentro de los seis meses inmediatamente anteriores al acuerdo, previa verificación por el auditor de cuentas de la sociedad» -/
def balanceFresh (balance resolution : Date) : Bool := decide (balance ≤ resolution) && decide (resolution ≤ civilExpiry balance (.months 6))

/-- [RDLEG:2010:1 art. 300] «será preciso que al tiempo de la convocatoria de la junta se ponga a disposición de los socios un informe de los administradores en el que se describirán con detalle las aportaciones proyectadas»
    Report of the directors for an increase from this source (that for claims under art. 301 is a like one). -/
def directorsReportNeeded (s : Source) : Bool := decide (s = .inKind) || decide (s = .claims)

/-! ## Pre-emption -/

/-- Why new shares are created. -/
inductive Occasion where
  | newMoney
  | contributionInKind
  | setOffOfClaims
  | mergerOrSplit
  | conversionOfBonds
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 304] «con cargo a aportaciones dinerarias, cada socio tendrá derecho a asumir un número de participaciones sociales o de suscribir un número de acciones proporcional al valor nominal de las que posea» «No habrá lugar al derecho de preferencia cuando el aumento del capital se deba a la absorción de otra sociedad o
    de todo o parte del patrimonio escindido de otra sociedad o a la conversión de obligaciones en acciones.» -/
def Occasion.preemption (o : Occasion) : Bool := decide (o = .newMoney)

def preemptiveShare (newShares held total : Nat) : Nat := newShares * held / total

/-- Who takes his whole pre-emptive part keeps at least his share of the capital, up to the fraction lost in rounding down. -/
theorem share_is_kept (new held total : Nat) (h : 0 < total) :
    held * (total + new) < (held + preemptiveShare new held total + 1) * total := by
  unfold preemptiveShare
  have := Nat.lt_div_mul_add (a := new * held) h
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm held new]
  omega

/-- Last day that may be set for its exercise. [RDLEG:2010:1 art. 305] «El plazo para el ejercicio del derecho no podrá ser inferior a un mes desde la publicación del anuncio de la oferta de asunción de las nuevas participaciones o de suscripción de nuevas acciones en el Boletín Oficial del Registro Mercantil.» «computándose el plazo
    de asunción de las nuevas participaciones o de las nuevas acciones desde el envío de la comunicación» The letter may replace the publication in an S.L. and where all shares are registered ones. In a listed company the term is shorter (art. 503). -/
def preemptionTermAllowed (announcedOrSent ends : Date) : Bool := decide (civilExpiry announcedOrSent (.months 1) ≤ ends)
def letterMayReplacePublication (k : Kind) (allSharesRegistered : Bool) : Bool := decide (k = .limited) || allSharesRegistered

/-- [RDLEG:2010:1 art. 306] «podrá efectuarse a favor de las personas que, conforme a esta ley o a los estatutos de la sociedad puedan adquirir libremente las participaciones sociales» «los derechos de suscripción preferente serán transmisibles en las mismas condiciones que las acciones de las que deriven» -/
def preemptionTransferable (k : Kind) (acquirerCouldFreelyTakeTheShare statutesAllowOthers : Bool) : Bool :=
  acquirerCouldFreelyTakeTheShare || (decide (k = .limited) && statutesAllowOthers)

/-- Second round in an S.L. [RDLEG:2010:1 art. 307] «salvo que los estatutos dispongan otra cosa, las participaciones no asumidas en el ejercicio del derecho de preferencia serán ofrecidas por el órgano de administración a los socios que lo hubieren ejercitado, para su asunción y desembolso durante un plazo no superior a quince días desde
    la conclusión del establecido para la asunción preferente» «Durante los quince días siguientes a la finalización del plazo anterior, el órgano de administración podrá adjudicar las participaciones no asumidas a personas extrañas a la sociedad.» -/
def secondRoundEnds (firstEnds : Date) : Date := civilExpiry firstEnds (.days 15)
def outsidersUntil (secondEnds : Date) : Date := civilExpiry secondEnds (.days 15)

/-- A resolution that takes the pre-emption away. [RDLEG:2010:1 art. 308] «En los casos en que el interés de la sociedad así lo exija, la junta general, al decidir el aumento del capital, podrá acordar la supresión total o parcial del derecho de suscripción preferente.» «Que los administradores elaboren un informe» «en las sociedades
    anónimas, que un experto independiente, distinto del auditor de las cuentas de la sociedad, nombrado a estos efectos por el Registro Mercantil, elabore otro informe» «Que en la convocatoria de la junta se hayan hecho constar la propuesta de supresión del derecho de preferencia» «Que el valor nominal de las nuevas participaciones o de
    las nuevas acciones, más, en su caso, el importe de la prima, se corresponda con el valor real atribuido a las participaciones en el informe de los administradores en el caso de las sociedades de responsabilidad limitada o con el valor que resulte del informe del experto independiente en el caso de las sociedades anónimas.» -/
structure Suppression where
  companyInterest : Finding
  directorsReport : Bool
  expertReport : Bool
  inNotice : Bool
  /-- Nominal value and premium of a new share, and the value of a share in the report that counts. -/
  issuePrice : NatCents
  reportedValue : NatCents

/-- Reading adopted: "corresponds" is met by a price not below the value. The majority is two thirds of all votes in the S.L. (art. 199). -/
def Suppression.valid (s : Suppression) (k : Kind) : Option Bool :=
  if s.directorsReport && (!k.stockRules || s.expertReport) && s.inNotice && decide (s.reportedValue ≤ s.issuePrice) then s.companyInterest.decide true false else some false

/-- New participations at nominal value while the old ones are worth more cannot be kept from the members, whatever the interest of the company. -/
theorem dilution_below_value_void (s : Suppression) (k : Kind) (h : s.issuePrice < s.reportedValue) : s.valid k = some false := by
  have : ¬ s.reportedValue ≤ s.issuePrice := Nat.not_le.mpr h
  simp [Suppression.valid, this]

/-! ## Incomplete increase and failure to register -/

/-- Sum by which the capital grows when not all is taken or paid. [RDLEG:2010:1 art. 310] «el capital quedará aumentado en la cuantía desembolsada, salvo que en el acuerdo se hubiera previsto que el aumento quedaría sin efecto en caso de desembolso incompleto»
    [RDLEG:2010:1 art. 311] «el capital sólo se aumentará en la cuantía de las suscripciones efectuadas si las condiciones de la emisión hubieran previsto expresamente esta posibilidad» `clause`: what the resolution says about a partial increase, if anything. -/
def increaseReached (k : Kind) (planned taken : NatCents) (clauseAllowsPartial : Option Bool) : NatCents :=
  if planned ≤ taken then planned else if clauseAllowsPartial.getD (decide (k = .limited)) then taken else 0

/-- Silence means opposite things in the two types. -/
theorem silence_is_opposite (p t : NatCents) (h : t < p) :
    increaseReached .limited p t none = t ∧ increaseReached .stock p t none = 0 := by
  have : ¬ p ≤ t := Nat.not_le.mpr h
  simp [increaseReached, this]

/-- Money back when the increase fails. [RDLEG:2010:1 art. 310] «dentro del mes siguiente al vencimiento del plazo fijado para el desembolso, deberá restituir las aportaciones realizadas» The same for the S.A. [RDLEG:2010:1 art. 311] «dentro del mes siguiente al vencimiento del plazo de suscripción» -/
def repayBy (termEnds : Date) : Date := civilExpiry termEnds (.months 1)

/-- Whether a subscriber can step back. [RDLEG:2010:1 art. 316] «Cuando hubieran transcurrido seis meses desde la apertura del plazo para el ejercicio de derecho de preferencia sin que se hubieran presentado para su inscripción en el Registro los documentos acreditativos de la ejecución del aumento del capital» «podrán exigir también el
    interés legal» if the company is to blame.
    [RDLEG:2010:1 art. 315] «El acuerdo de aumento del capital social y la ejecución del mismo deberán inscribirse simultáneamente en el Registro Mercantil.» -/
def subscriberMayWithdraw (termOpened today : Date) (documentsFiled : Bool) : Bool := decide (civilExpiry termOpened (.months 6) < today) && !documentsFiled

/-! ## Reduction -/

inductive Purpose where
  /-- To balance capital and net assets after losses. -/
  | losses
  | legalReserve
  | voluntaryReserves
  | repayment
  /-- Release from unpaid contributions, S.A. only. -/
  | releaseFromUnpaid
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 317] «el restablecimiento del equilibrio entre el capital y el patrimonio neto de la sociedad disminuido por consecuencia de pérdidas, la constitución o el incremento de la reserva legal o de las reservas voluntarias o la devolución del valor de las aportaciones. En las sociedades anónimas, la reducción del
    capital puede tener también por finalidad la condonación de la obligación de realizar las aportaciones pendientes.» -/
def Purpose.allowed (p : Purpose) (k : Kind) : Bool := decide (p ≠ .releaseFromUnpaid) || k.stockRules

/-- [RDLEG:2010:1 art. 318] «El acuerdo de la junta expresará, como mínimo, la cifra de reducción del capital, la finalidad de la reducción, el procedimiento mediante el cual la sociedad ha de llevarlo a cabo, el plazo de ejecución y la suma que haya de abonarse, en su caso, a los socios.» -/
def resolutionComplete (sum purpose procedure term sumToMembers : Bool) : Bool := sum && purpose && procedure && term && sumToMembers

structure Books where
  capital : NatCents
  netAssets : Int
  legalReserve : NatCents
  /-- All other reserves. -/
  otherReserves : NatCents

/-- Whether capital can be reduced for losses. [RDLEG:2010:1 art. 322] «En las sociedades de responsabilidad limitada no se podrá reducir el capital por pérdidas en tanto la sociedad cuente con cualquier clase de reservas.» «En las sociedades anónimas no se podrá reducir el capital por pérdidas en tanto la sociedad cuente con cualquier
    clase de reservas voluntarias o cuando la reserva legal, una vez efectuada la reducción, exceda del diez por ciento del capital.»
    [RDLEG:2010:1 art. 328] «será de aplicación lo establecido en los artículos 322 a 326» to a reduction in favour of the legal reserve too. -/
def lossReductionAllowed (k : Kind) (b : Books) (newCapital : NatCents) : Bool :=
  decide (b.otherReserves = 0) && decide (newCapital ≤ b.capital) && if k.stockRules then decide (10 * b.legalReserve ≤ newCapital) else decide (b.legalReserve = 0)

/-- FINDING: the S.L. must first use up the legal reserve to the last cent, the S.A. may keep it up to a tenth of the reduced capital. By art. 328 the same condition governs a reduction made to build up the legal reserve: an S.L. can create a reserve in that way only if it has none, and can never increase one, although art. 317 names the
    increase as a purpose for both types. -/
theorem limited_cannot_increase_its_reserve (b : Books) (h : 0 < b.legalReserve) (n : NatCents) : lossReductionAllowed .limited b n = false := by
  have : b.legalReserve ≠ 0 := Nat.pos_iff_ne_zero.mp h
  simp [lossReductionAllowed, Kind.stockRules, this]

/-- [RDLEG:2010:1 art. 320] «deberá afectar por igual a todas las participaciones sociales o a todas las acciones en proporción a su valor nominal, pero respetando los privilegios que a estos efectos hubieran podido otorgarse en la ley o en los estatutos»
    [RDLEG:2010:1 art. 321] «La reducción del capital por pérdidas en ningún caso podrá dar lugar a reembolsos a los socios o, en las sociedades anónimas, a la condonación de la obligación de realizar las aportaciones pendientes.» -/
def lossReductionPays (repaid released : NatCents) : Bool := decide (repaid = 0) && decide (released = 0)

/-- [RDLEG:2010:1 art. 326] «Para que la sociedad pueda repartir dividendos una vez reducido el capital será preciso que la reserva legal alcance el diez por ciento del nuevo capital.» -/
def dividendAfterReduction (legalReserve newCapital : NatCents) : Bool := decide (newCapital ≤ 10 * legalReserve)

/-- Whether an S.A. must reduce its capital. [RDLEG:2010:1 art. 327] «En la sociedad anónima, la reducción del capital tendrá carácter obligatorio cuando las pérdidas hayan disminuido su patrimonio neto por debajo de las dos terceras partes de la cifra del capital y hubiere transcurrido un ejercicio social sin haberse recuperado el patrimonio
    neto.» `later`: net assets a financial year later. Below one half the company must be dissolved, in both types (`Business/Dissolution`). -/
def mustReduce (k : Kind) (capital : NatCents) (netAssets later : Int) : Bool := k.stockRules && decide (3 * netAssets < 2 * capital) && decide (3 * later < 2 * capital)

theorem two_thirds_example :
    mustReduce .stock (euros 90000) (euros 59999) (euros 59999) = true ∧ mustReduce .stock (euros 90000) (euros 60000) (euros 50000) = false ∧
    mustReduce .limited (euros 90000) (euros 50000) (euros 50000) = false := by decide

/-- Who must agree to a repayment that does not touch all alike. [RDLEG:2010:1 art. 329] «será preciso, en las sociedades de responsabilidad limitada, el consentimiento individual de los titulares de esas participaciones y, en las sociedades anónimas, el acuerdo separado de la mayoría de los accionistas interesados»
    [RDLEG:2010:1 art. 330] «a prorrata del valor desembolsado de las respectivas participaciones sociales o acciones, salvo que, por unanimidad, se acuerde otro sistema» -/
inductive UnequalConsent where
  | eachHolder
  | majorityOfInterested
  deriving DecidableEq, Repr

def unequalRepaymentNeeds (k : Kind) : UnequalConsent := if k.stockRules then .majorityOfInterested else .eachHolder

def repaymentShare (sum paidOnShare paidInAll : Nat) : Nat := sum * paidOnShare / paidInAll

/-! ## Creditors -/

/-- What a member of an S.L. who got money back owes to earlier creditors. [RDLEG:2010:1 art. 331] «responderán solidariamente entre sí y con la sociedad del pago de las deudas sociales contraídas con anterioridad a la fecha en que la reducción fuera oponible a terceros» «tendrá como límite el importe de lo percibido» «prescribirá a los cinco años a
    contar desde la fecha en que la reducción fuese oponible a terceros»
    [RDLEG:2010:1 art. 332] «se dotase una reserva con cargo a beneficios o reservas libres por un importe igual al percibido por los socios en concepto de restitución de la aportación social, no habrá lugar a la responsabilidad solidaria de los socios» -/
def memberOwes (received debt : NatCents) (debtSince effective today : Date) (reserve : NatCents) (receivedByAll : NatCents) : NatCents :=
  if receivedByAll ≤ reserve ∨ effective ≤ debtSince ∨ civilExpiry effective (.years 5) < today then 0 else min received debt

theorem never_more_than_received (r d : NatCents) (a b c : Date) (x y : NatCents) : memberOwes r d a b c x y ≤ r := by
  unfold memberOwes; split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- Day until which the reserve is locked. [RDLEG:2010:1 art. 332] «La reserva será indisponible hasta que transcurran cinco años a contar desde la publicación de la reducción en el Boletín Oficial del Registro Mercantil, salvo que antes del vencimiento de dicho plazo hubieren sido satisfechas todas las deudas sociales contraídas con
    anterioridad a la fecha en que la reducción fuera oponible a terceros.» -/
def reserveLocked (published today : Date) (earlierDebtsPaid : Bool) : Bool := !earlierDebtsPaid && decide (today ≤ civilExpiry published (.years 5))

/-- A creditor who wants to stop a reduction of an S.A. -/
structure Creditor where
  claimSince : Date
  due : Date
  secured : Bool

/-- Whether creditors can object to a reduction with this purpose. [RDLEG:2010:1 art. 335] «Cuando la reducción del capital tenga por única finalidad restablecer el equilibrio entre el capital y el patrimonio neto de la sociedad disminuido por consecuencia de pérdidas.» «Cuando la reducción tenga por finalidad la constitución o el incremento de la reserva
    legal.» «Cuando la reducción se realice con cargo a beneficios o a reservas libres o por vía de amortización de acciones adquiridas por la sociedad a título gratuito.» -/
def objectionExcluded (p : Purpose) (fromFreeReservesOrGiftShares : Bool) : Bool := decide (p = .losses) || decide (p = .legalReserve) || fromFreeReservesOrGiftShares

/-- [RDLEG:2010:1 art. 334] «Los acreedores de la sociedad anónima cuyos créditos hayan nacido antes de la fecha del último anuncio del acuerdo de reducción del capital, no hayan vencido en ese momento y hasta que se les garanticen tales créditos tendrán el derecho de oponerse a la reducción.» «Los acreedores cuyos créditos se encuentren ya suficientemente
    garantizados no gozarán de este derecho.»
    [RDLEG:2010:1 art. 336] «El derecho de oposición habrá de ejercitarse en el plazo de un mes a contar desde la fecha del último anuncio del acuerdo.»
    [RDLEG:2010:1 art. 333] «En las sociedades de responsabilidad limitada, los estatutos podrán establecer que ningún acuerdo de reducción del capital que implique restitución de sus aportaciones a los socios pueda llevarse a efecto sin que transcurra un plazo de tres meses a contar desde la fecha en que se haya notificado a los
    acreedores.» «Será nula toda restitución que se realice antes de transcurrir el plazo de tres meses o a pesar de la oposición entablada, en tiempo y forma, por cualquier acreedor.» «salvo que, por unanimidad, se acuerde otro sistema» for the distribution among members.
    For the S.L. `lastNotice` is the day of the notice to the creditor. Reading adopted: there, too, a claim that is secured gives no right. -/
def mayObject (k : Kind) (limitedStatutesProvide : Bool) (p : Purpose) (fromFreeReserves : Bool) (c : Creditor) (lastNotice objects : Date) : Bool :=
  !c.secured &&
  if k.stockRules then
    !objectionExcluded p fromFreeReserves && decide (c.claimSince < lastNotice) && decide (lastNotice < c.due) && decide (objects ≤ civilExpiry lastNotice (.months 1))
  else limitedStatutesProvide && decide (p = .repayment) && decide (objects ≤ civilExpiry lastNotice (.months 3))

/-- FINDING: creditors of an S.A. whose claims are already due cannot object, those with claims not yet due can: the text protects the second only. In an S.L. whose statutes are silent nobody can object, and the creditors have the members (art. 331) instead. -/
theorem who_may_object :
    mayObject .stock false .repayment false ⟨⟨2026, 1, 1⟩, ⟨2027, 1, 1⟩, false⟩ ⟨2026, 5, 1⟩ ⟨2026, 6, 1⟩ = true ∧
    mayObject .stock false .repayment false ⟨⟨2026, 1, 1⟩, ⟨2026, 4, 1⟩, false⟩ ⟨2026, 5, 1⟩ ⟨2026, 6, 1⟩ = false ∧
    mayObject .limited false .repayment false ⟨⟨2026, 1, 1⟩, ⟨2027, 1, 1⟩, false⟩ ⟨2026, 5, 1⟩ ⟨2026, 6, 1⟩ = false ∧
    mayObject .stock false .losses false ⟨⟨2026, 1, 1⟩, ⟨2027, 1, 1⟩, false⟩ ⟨2026, 5, 1⟩ ⟨2026, 6, 1⟩ = false := by decide

/-- [RDLEG:2010:1 art. 337] «la reducción del capital social no podrá llevarse a efecto hasta que la sociedad preste garantía a satisfacción del acreedor o, en otro caso, hasta que notifique a dicho acreedor la prestación de fianza solidaria en favor de la sociedad por una entidad de crédito debidamente habilitada para prestarla por la
    cuantía del crédito» -/
def reductionMayProceed (objection securityAccepted bankGuaranteeNotified : Bool) : Bool := !objection || securityAccepted || bankGuaranteeNotified

/-! ## Reduction by buying shares; reduction to nothing -/

/-- Reduction by buying shares of one class only. [RDLEG:2010:1 art. 338] «Si el acuerdo de reducción hubiera de afectar solamente a una clase de acciones, deberá adoptarse con el acuerdo separado de la mayoría de las acciones pertenecientes a la clase afectada» -/
def buyingOneClassValid (byMeeting separateMajorityOfClass : Bool) : Bool := byMeeting && separateMajorityOfClass

/-- Whether the offer is open long enough. [RDLEG:2010:1 art. 339] «En las sociedades de responsabilidad limitada, la oferta se remitirá a cada uno de los socios por correo certificado con acuse de recibo.» «habrá de mantenerse, al menos, durante un mes» The month is asked of the S.A.; for the S.L. no term is given: `none`. -/
def offerOpenLongEnough (k : Kind) (published ends : Date) : Option Bool := if k.stockRules then some (decide (civilExpiry published (.months 1) ≤ ends)) else none

/-- [RDLEG:2010:1 art. 338] «deberá ofrecerse la adquisición a todos los socios»
    [RDLEG:2010:1 art. 340] «Si las aceptaciones excedieran del número de participaciones o de acciones previamente fijado por la sociedad, se reducirán las ofrecidas por cada socio en proporción al número cuya titularidad ostente cada uno de ellos.» «A no ser que en el acuerdo de la junta o en la propuesta de adquisición se hubiera establecido
    otra cosa, cuando las aceptaciones no alcancen el número de participaciones o de acciones previamente fijado, se entenderá que el capital queda reducido en la cantidad correspondiente a las aceptaciones recibidas.» -/
def sharesBought (sought accepted : Nat) (otherwiseAgreedIfShort : Option Nat) : Nat := if sought ≤ accepted then sought else otherwiseAgreedIfShort.getD accepted

/-- [RDLEG:2010:1 art. 342] «Las participaciones sociales adquiridas por la sociedad deberán ser amortizadas en el plazo de tres años a contar de la fecha del ofrecimiento de la adquisición. Las acciones adquiridas por la sociedad deberán ser amortizadas dentro del mes siguiente a la terminación del plazo de la oferta de adquisición.» -/
def cancelBy (k : Kind) (offer offerEnds : Date) : Date := if k.stockRules then civilExpiry offerEnds (.months 1) else civilExpiry offer (.years 3)

/-- Reduction below the legal minimum (*operación acordeón*). [RDLEG:2010:1 art. 343] «El acuerdo de reducción del capital social a cero o por debajo de la cifra mínima legal solo podrá adoptarse cuando simultáneamente se acuerde la transformación de la sociedad o el aumento de su capital hasta una cantidad igual o superior a la mencionada cifra mínima.»
    «En todo caso habrá de respetarse el derecho de asunción o de suscripción preferente de los socios.»
    [RDLEG:2010:1 art. 344] «la eficacia del acuerdo de reducción quedará condicionada, en su caso, a la ejecución del acuerdo de aumento del capital»
    [RDLEG:2010:1 art. 345] «no podrá practicarse a no ser que simultáneamente se presente a inscripción el acuerdo de transformación o de aumento de capital, así como, en este último caso, su ejecución» -/
def reductionBelowMinimumAllowed (k : Kind) (reducedTo : NatCents) (transformation : Bool) (increasedTo : Option NatCents) (preemptionRespected : Bool) : Bool :=
  decide (k.minimumCapital ≤ reducedTo) || transformation ||
    ((match increasedTo with | none => false | some n => decide (k.minimumCapital ≤ n)) && preemptionRespected)

/-- The capital of an S.L. can fall to a single euro without anything else; that of an S.A. of 60 000 not by a cent. -/
theorem reduction_floor :
    reductionBelowMinimumAllowed .limited (euros 1) false none false = true ∧ reductionBelowMinimumAllowed .stock (euros 60000 - 1) false none false = false ∧
    reductionBelowMinimumAllowed .stock 0 false (some (euros 60000)) true = true ∧ reductionBelowMinimumAllowed .stock 0 false (some (euros 60000)) false = false := by decide

end SpanishLaw.Business.CapitalChanges
