import SpanishLaw.Business.Companies

/-!
# Own shares, financial assistance, reciprocal holdings

When an S.L. or an S.A. may acquire its own shares or those of its dominant company, what it must do with them, the ban on helping others to buy them,
and the limit of a tenth on mutual holdings.

COVERS RDLEG:2010:1 134-158
LEFT OUT RDLEG:2010:1 137, 138, 153, 158: nominees at the subscription, exemption without fault, reserve for mutual holdings, foreign companies
LEFT OUT RDLEG:2010:1 157: competence and procedure of the sanctions; the reference to Ley 30/1992 on how the three years are counted is to a repealed act
LEFT OUT RDLEG:2010:1 139, 141: requests to the court clerk or the registrar when the general meeting does not act
LEFT OUT RDLEG:2010:1 148: contents of the management report
-/

namespace SpanishLaw.Business.OwnShares

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Subscription -/

inductive Consequence where
  | allowed
  /-- *Nula de pleno derecho*. -/
  | void
  /-- The company owns the shares, others must pay for them, and they must be sold. -/
  | ownedButMustBeSold
  deriving DecidableEq, Repr

/-- Own shares, or those of the dominant company, taken at their creation. [RDLEG:2010:1 art. 134] «En ningún caso las sociedades de capital podrán asumir o suscribir sus propias
    participaciones o acciones ni las creadas o emitidas por su sociedad dominante.»
    [RDLEG:2010:1 art. 135] «será nula de pleno derecho»
    [RDLEG:2010:1 art. 136] «Las acciones suscritas infringiendo la prohibición del artículo 134 serán propiedad de la sociedad anónima suscriptora.» «la obligación de desembolsar recaerá
    solidariamente sobre los socios fundadores o los promotores y, en caso de aumento de capital social, sobre los administradores» -/
def subscription (k : Kind) : Consequence := if k.stockRules then .ownedButMustBeSold else .void

theorem subscription_never_allowed (k : Kind) : subscription k ≠ .allowed := by cases k <;> decide

/-! ## Later acquisition by an S.L. -/

/-- How an S.L. comes to own participations of its own, or participations or shares of its dominant company. -/
inductive LimitedAcquisition where
  /-- Part of an estate acquired as a whole, a gift, or an award by a court for a claim against their holder. -/
  | wholeEstateGiftOrAward
  /-- Carrying out a reduction of capital resolved by the general meeting. -/
  | capitalReduction
  /-- Stepping in at a forced sale under art. 109.3. -/
  | forcedSale
  /-- Participations of a member who withdrew or was excluded, bought under a restrictive clause, or transferred by death. -/
  | leavingMemberClauseOrDeath (authorisedByMeeting fromFreeReserves : Bool)
  | anyOther
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 140] «sólo podrá adquirir sus propias participaciones, o participaciones o acciones de su sociedad dominante, en los siguientes casos: a) Cuando formen parte de un
    patrimonio adquirido a título universal, o sean adquiridas a título gratuito, o como consecuencia de una adjudicación judicial para satisfacer un crédito de la sociedad contra el
    titular de las mismas. b) Cuando las participaciones propias se adquieran en ejecución de un acuerdo de reducción del capital adoptado por la junta general. c) Cuando las participaciones
    propias se adquieran en el caso previsto en el artículo 109.3. d) Cuando la adquisición haya sido autorizada por la junta general, se efectúe con cargo a beneficios o reservas de libre
    disposición y tenga por objeto participaciones de un socio separado o excluido de la sociedad, participaciones que se adquieran como consecuencia de la aplicación de una cláusula
    restrictiva de la transmisión de las mismas, o participaciones transmitidas mortis causa.» «Las adquisiciones realizadas fuera de estos casos serán nulas de pleno derecho.»
    Of shares of the dominant company only the first case speaks. -/
def LimitedAcquisition.result (a : LimitedAcquisition) (ofDominant : Bool) : Consequence :=
  match a with
  | .wholeEstateGiftOrAward => .allowed
  | .capitalReduction | .forcedSale => if ofDominant then .void else .allowed
  | .leavingMemberClauseOrDeath authorised free => if authorised && free && !ofDominant then .allowed else .void
  | .anyOther => .void

/-- Last day for getting rid of them. [RDLEG:2010:1 art. 141] «deberán ser amortizadas o enajenadas, respetando en este caso el régimen legal y estatutario de transmisión, en el plazo de tres
    años» «Las participaciones o acciones de la sociedad dominante deberán ser enajenadas en el plazo máximo de un año a contar desde su adquisición.» -/
def limitedMustDisposeBy (acquired : Date) (ofDominant : Bool) : Date := civilExpiry acquired (.years (if ofDominant then 1 else 3))

/-- [RDLEG:2010:1 art. 141] «La enajenación no podrá efectuarse a un precio inferior al valor razonable de las participaciones» -/
def resalePriceAllowed (price fairValue : NatCents) : Bool := decide (fairValue ≤ price)

/-- Reserve after a cancellation without repayment to members, on day `d`. [RDLEG:2010:1 art. 141] «la sociedad deberá dotar una reserva por el importe del valor nominal de las participaciones
    amortizadas, la cual será indisponible hasta que transcurran cinco años a contar desde la publicación de la reducción en el Boletín Oficial del Registro Mercantil, salvo que antes del
    vencimiento de dicho plazo hubieran sido satisfechas todas las deudas sociales contraídas con anterioridad a la fecha en que la reducción fuera oponible a terceros» -/
def lockedReserve (nominal : NatCents) (published d : Date) (earlierDebtsPaid : Bool) : NatCents :=
  if earlierDebtsPaid || decide (civilExpiry published (.years 5) < d) then 0 else nominal

/-! ## Later acquisition by an S.A. -/

/-- Balance figures for the net asset test. [RDLEG:2010:1 art. 146] «se considerará patrimonio neto el importe que se califique como tal conforme a los criterios para confeccionar las cuentas
    anuales, minorado en el importe de los beneficios imputados directamente al mismo, e incrementado en el importe del capital social suscrito no exigido, así como en el importe del nominal y
    de las primas de emisión del capital social suscrito que esté registrado contablemente como pasivo» -/
structure Balance where
  netAssets : Int
  profitsBookedToEquity : NatCents
  uncalledCapital : NatCents
  capitalBookedAsDebt : NatCents
  shareCapital : NatCents
  /-- Reserves that law or statutes lock up. -/
  lockedReserves : NatCents

def Balance.adjusted (b : Balance) : Int := b.netAssets - b.profitsBookedToEquity + b.uncalledCapital + b.capitalBookedAsDebt

/-- An acquisition for money under an authorisation of the general meeting. -/
structure Buyback where
  /-- Day of the resolution, and the months for which it was given. -/
  authorised : Option Date
  authorisedMonths : Nat
  /-- The resolution names the ways, the greatest number and, if the shares are paid for, the smallest and greatest price; for shares meant for workers or directors also this
      purpose. -/
  resolutionComplete : Bool
  /-- For shares of the dominant company: its meeting authorised it too. -/
  dominantMeetingAgrees : Bool
  ofDominant : Bool
  /-- The acquiring company is a listed one. -/
  listed : Bool
  day : Date
  cost : NatCents
  fullyPaidShares : Bool
  gratuitous : Bool
  withAncillaryDuties : Bool
  /-- Nominal value bought now and that already held by the company, its subsidiaries, and the dominant company with its subsidiaries. -/
  nominalBought : NatCents
  nominalHeld : NatCents

/-- [RDLEG:2010:1 art. 146] «la duración de la autorización, que no podrá exceder de cinco años» «Cuando la adquisición tenga por objeto participaciones o acciones de la sociedad dominante, la
    autorización deberá proceder también de la junta general de esta sociedad.» -/
def Buyback.authorisationGood (x : Buyback) : Bool :=
  x.resolutionComplete && decide (x.authorisedMonths ≤ 60) && (!x.ofDominant || x.dominantMeetingAgrees) &&
    match x.authorised with
    | none => false
    | some d => decide (d ≤ x.day) && decide (x.day ≤ civilExpiry d (.months x.authorisedMonths))

/-- [RDLEG:2010:1 art. 146] «no produzca el efecto de que el patrimonio neto resulte inferior al importe del capital social más las reservas legal o estatutariamente indisponibles» «El valor
    nominal de las acciones adquiridas directa o indirectamente, sumándose al de las que ya posean la sociedad adquirente y sus filiales, y, en su caso, la sociedad dominante y sus filiales, no
    podrá ser superior al veinte por ciento.» Of which capital, if the shares are those of the dominant company, the text does not say; here that of `Balance.shareCapital`.
    [RDLEG:2010:1 art. 509] «Salvo en los supuestos de libre adquisición de las propias acciones, en las sociedades cotizadas el valor nominal de las acciones propias adquiridas directa o
    indirectamente por la sociedad, sumándose al de las que ya posean la sociedad adquirente y sus filiales y, en su caso, la sociedad dominante y sus filiales, no podrá ser superior al diez por
    ciento del capital suscrito.» -/
def Buyback.withinMeans (x : Buyback) (b : Balance) : Bool :=
  decide ((b.shareCapital : Int) + b.lockedReserves ≤ b.adjusted - x.cost) &&
  decide ((if x.listed && !x.ofDominant then 10 else 5) * (x.nominalBought + x.nominalHeld) ≤ b.shareCapital)

/-- [RDLEG:2010:1 art. 146] «Será nula la adquisición por la sociedad de acciones propias parcialmente desembolsadas, salvo que la adquisición sea a título gratuito, y de las que lleven aparejada la
    obligación de realizar prestaciones accesorias.»
    [RDLEG:2010:1 art. 147] «Será de aplicación lo establecido en el artículo 139 a las adquisiciones derivativas realizadas por la sociedad anónima en contravención a lo dispuesto en el
    artículo anterior.» The nullity is for own shares only, not for those of the dominant company. -/
def Buyback.result (x : Buyback) (b : Balance) : Consequence :=
  if !x.ofDominant && ((!x.fullyPaidShares && !x.gratuitous) || x.withAncillaryDuties) then .void
  else if x.authorisationGood && x.withinMeans b then .allowed
  else .ownedButMustBeSold

/-- Cases in which an S.A. needs none of these conditions. [RDLEG:2010:1 art. 144] «a) Cuando las acciones propias se adquieran en ejecución de un acuerdo de reducción del capital adoptado por la
    junta general de la sociedad. b) Cuando las participaciones o acciones formen parte de un patrimonio adquirido a título universal. c) Cuando las participaciones o las acciones que estén
    íntegramente liberadas sean adquiridas a título gratuito. d) Cuando las participaciones o las acciones íntegramente liberadas se adquieran como consecuencia de una adjudicación judicial para
    satisfacer un crédito de la sociedad frente a su titular.» -/
inductive FreeAcquisition where
  | capitalReduction
  | wholeEstate
  | gift (fullyPaid : Bool)
  | courtAward (fullyPaid : Bool)
  deriving DecidableEq, Repr

def FreeAcquisition.free : FreeAcquisition → Bool
  | .capitalReduction | .wholeEstate => true
  | .gift p | .courtAward p => p

/-- Last day for selling shares acquired freely, `none` where there is no duty. [RDLEG:2010:1 art. 145] «Las participaciones o acciones adquiridas conforme a lo dispuesto en las letras b) y c) del
    artículo anterior deberán ser enajenadas en un plazo máximo de tres años a contar desde la fecha de adquisición, salvo que previamente hubieran sido amortizadas mediante reducción del
    capital social o que, sumadas a las que ya posean la sociedad adquirente y sus filiales y, en su caso, la sociedad dominante y sus filiales, no excedan del veinte por ciento del capital
    social.» -/
def FreeAcquisition.mustSellBy (a : FreeAcquisition) (acquired : Date) (heldInAll capital : NatCents) (cancelled : Bool) : Option Date :=
  match a with
  | .wholeEstate | .gift _ => if cancelled || decide (5 * heldInAll ≤ capital) then none else some (civilExpiry acquired (.years 3))
  | .capitalReduction | .courtAward _ => none

/-- FINDING: the duty to sell names the letters b) and c) only. Own shares awarded by a court for a debt (letter d) may exceed a fifth of the capital and be kept for ever, while the same shares
    received as a gift must be sold within three years. -/
theorem awarded_shares_without_limit (d : Date) (h c : NatCents) :
    (FreeAcquisition.courtAward true).mustSellBy d h c false = none ∧
    (FreeAcquisition.gift true).mustSellBy ⟨2026, 5, 4⟩ (euros 30000) (euros 100000) false = some ⟨2029, 5, 4⟩ := by
  exact ⟨rfl, by decide⟩

/-- After a forbidden acquisition by an S.A. [RDLEG:2010:1 art. 139] «deberán ser enajenadas en el plazo máximo de un año a contar desde la fecha de la primera adquisición» «los administradores procederán de
    inmediato a convocar junta general para que acuerde la amortización de las acciones propias con la consiguiente reducción del capital social» «dentro de los dos meses siguientes a la fecha de
    finalización del plazo para la enajenación» -/
def forbiddenMustSellBy (firstAcquired : Date) : Date := civilExpiry firstAcquired (.years 1)
def forbiddenMustReduceBy (firstAcquired : Date) : Date := civilExpiry (forbiddenMustSellBy firstAcquired) (.months 2)

/-- Worked buy-back: capital 100 000, net assets 180 000, locked reserves 20 000. Up to 60 000 may be spent, on at most a fifth of the shares, and only while the authorisation lasts. -/
theorem buyback_example :
    let b : Balance := ⟨euros 180000, 0, 0, 0, euros 100000, euros 20000⟩
    let x : Buyback := ⟨some ⟨2024, 6, 30⟩, 60, true, false, false, false, ⟨2029, 6, 30⟩, euros 60000, true, false, false, euros 15000, euros 5000⟩
    x.result b = .allowed ∧ { x with cost := euros 60000 + 1 }.result b = .ownedButMustBeSold ∧
    { x with nominalHeld := euros 5001 }.result b = .ownedButMustBeSold ∧ { x with day := ⟨2029, 7, 1⟩ }.result b = .ownedButMustBeSold ∧
    { x with authorisedMonths := 61 }.result b = .ownedButMustBeSold ∧ { x with fullyPaidShares := false }.result b = .void ∧ { x with listed := true }.result b = .ownedButMustBeSold ∧
    { x with fullyPaidShares := false, ofDominant := true, dominantMeetingAgrees := true }.result b = .allowed := by decide

/-- The net asset test protects creditors: after an allowed purchase the net assets still cover capital and locked reserves. -/
theorem allowed_keeps_capital (x : Buyback) (b : Balance) (h : x.result b = .allowed) :
    (b.shareCapital : Int) + b.lockedReserves ≤ b.adjusted - x.cost := by
  unfold Buyback.result at h
  split at h
  · cases h
  · split at h
    · next g => simp only [Buyback.withinMeans, Bool.and_eq_true, decide_eq_true_eq] at g; exact g.2.1
    · cases h

/-! ## While they are held -/

inductive Entitlement where
  | politicalRights
  | dividends
  | freeAllotmentOfNewShares
  deriving DecidableEq, Repr

/-- Whether own shares keep a right (their economic rights then fall to the other shares). [RDLEG:2010:1 art. 142] «quedarán en suspenso todos los derechos correspondientes a las participaciones propias y a las
    participaciones o acciones de la sociedad dominante»
    [RDLEG:2010:1 art. 148] «Quedará en suspenso el ejercicio del derecho de voto y de los demás derechos políticos incorporados a las acciones propias y a las participaciones o acciones de la
    sociedad dominante. Los derechos económicos inherentes a las acciones propias, excepción hecha del derecho a la asignación gratuita de nuevas acciones, serán atribuidos
    proporcionalmente al resto de las acciones.» -/
def ownShareKeeps (k : Kind) (e : Entitlement) : Bool := k.stockRules && decide (e = .freeAllotmentOfNewShares)

/-- Capital on which quorum and majorities are counted in an S.A. [RDLEG:2010:1 art. 148] «Las acciones propias se computarán en el capital a efectos de calcular las cuotas necesarias para la
    constitución y adopción de acuerdos en la junta.» -/
def quorumBase (capital _ownShares : NatCents) : NatCents := capital

/-- Own shares make a quorum harder to reach: with 20 % of them a quarter of the capital is almost a third of the shares that can still come. -/
theorem own_shares_raise_the_bar (capital own present : Nat) (h : quorumBase capital own ≤ 4 * present) : capital - own ≤ 4 * present := by
  unfold quorumBase NatCents at *; omega

/-! ## Guarantees and financial assistance -/

inductive Help where
  /-- Taking its own shares, or those of the group or the dominant company, as security. -/
  | acceptAsSecurity
  /-- Advance, loan, guarantee or any other help for somebody else's purchase. -/
  | financePurchase
  deriving DecidableEq, Repr

/-- What the help is about and in which case it is given. -/
structure HelpCase where
  /-- Shares issued by the helping company itself. -/
  ownShares : Bool
  ofDominant : Bool
  /-- By another company of the group that is not dominant. -/
  ofOtherGroupCompany : Bool
  forStaff : Bool
  /-- A bank, in its ordinary business, from free assets. -/
  ordinaryBankBusiness : Bool
  /-- For securities: the limits and conditions for an acquisition of the same shares are met. -/
  acquisitionAllowed : Bool

/-- Whether an S.L. may help. [RDLEG:2010:1 art. 143] «no podrá aceptar en prenda o en otra forma de garantía sus propias participaciones ni las participaciones creadas ni las acciones emitidas por sociedad del
    grupo a que pertenezca» «no podrá anticipar fondos, conceder créditos o préstamos, prestar garantía, ni facilitar asistencia financiera para la adquisición de sus propias participaciones o de las
    participaciones creadas o las acciones emitidas por sociedad del grupo a que la sociedad pertenezca» There is no exception. -/
def limitedMayHelp (_ : Help) (c : HelpCase) : Bool := !(c.ownShares || c.ofDominant || c.ofOtherGroupCompany)

/-- Whether an S.A. may help. [RDLEG:2010:1 art. 149] «sólo podrá aceptar en prenda o en otra forma de garantía sus propias acciones, o las participaciones creadas o las acciones emitidas por la sociedad dominante,
    dentro de los límites y con los mismos requisitos aplicables a la adquisición de las mismas» «Lo dispuesto en el apartado anterior no se aplicará a las operaciones hechas en el ámbito de las
    actividades ordinarias de los bancos y demás entidades de crédito.»
    [RDLEG:2010:1 art. 150] «no podrá anticipar fondos, conceder préstamos, prestar garantías ni facilitar ningún tipo de asistencia financiera para la adquisición de sus acciones o de participaciones o acciones
    de su sociedad dominante por un tercero» «La prohibición establecida en el apartado anterior no se aplicará a los negocios dirigidos a facilitar al personal de la empresa la adquisición de las acciones
    de la propia sociedad» «no se aplicará a las operaciones efectuadas por bancos y demás entidades de crédito en el ámbito de las operaciones ordinarias propias de su objeto social que se
    sufraguen con cargo a bienes libres de la sociedad» -/
def stockMayHelp (h : Help) (c : HelpCase) : Bool :=
  !(c.ownShares || c.ofDominant) || c.ordinaryBankBusiness ||
    match h with | .acceptAsSecurity => c.acquisitionAllowed | .financePurchase => c.forStaff

def mayHelp (k : Kind) (h : Help) (c : HelpCase) : Bool := if k.stockRules then stockMayHelp h c else limitedMayHelp h c

/-- The S.L. is never freer than the S.A.; the ban on it covers sister companies and knows no loan to staff. -/
theorem limited_is_stricter (h : Help) (c : HelpCase) (l : mayHelp .limited h c = true) : mayHelp .stock h c = true := by
  obtain ⟨a, b, d, _, _, _⟩ := c
  cases a <;> cases b <;> cases d <;> simp_all [mayHelp, Kind.stockRules, limitedMayHelp, stockMayHelp]

theorem loan_to_employee_for_shares :
    let c : HelpCase := ⟨true, false, false, true, false, false⟩
    mayHelp .stock .financePurchase c = true ∧ mayHelp .limited .financePurchase c = false ∧
    mayHelp .stock .financePurchase { c with forStaff := false } = false := by decide

/-- Contracts through a nominee. [RDLEG:2010:1 art. 156] «Se reputará nulo cualquier acuerdo entre la sociedad y otra persona en virtud del cual ésta se obligue o se legitime para celebrar en nombre propio pero por
    cuenta de aquella alguna de las operaciones que en este capítulo se prohíbe realizar a la sociedad.» -/
def nomineeAgreementValid (operationForbiddenToCompany : Bool) : Bool := !operationForbiddenToCompany

/-- Greatest fine and limitation. [RDLEG:2010:1 art. 157] «multa por importe de hasta el valor nominal de las participaciones asumidas o acciones suscritas, adquiridas o aceptadas en garantía por la sociedad o adquiridas
    por un tercero con asistencia financiera» «prescribirán a los tres años» -/
def greatestFine (nominal : NatCents) : NatCents := nominal

/-! ## Mutual holdings -/

/-- Whether two companies may hold these parts of each other. [RDLEG:2010:1 art. 151] «No podrán establecerse participaciones recíprocas que excedan del diez por ciento de la cifra de capital de las sociedades
    participadas.»
    [RDLEG:2010:1 art. 154] «La disciplina contenida en los tres artículos anteriores no será de aplicación a las participaciones recíprocas establecidas entre una sociedad filial y su sociedad
    dominante.» Reading adopted: the ban needs more than a tenth on both sides. -/
def mutualHoldingAllowed (aInB capitalB bInA capitalA : NatCents) (subsidiaryAndDominant : Bool) : Bool :=
  subsidiaryAndDominant || decide (10 * aInB ≤ capitalB) || decide (10 * bInA ≤ capitalA)

/-- Who must go down to a tenth, and by when. [RDLEG:2010:1 art. 152] «la obligación a cargo de la sociedad que reciba antes la notificación a que se refiere el artículo 155 de reducir al diez por ciento su participación en el
    capital de la otra sociedad» «Si ambas sociedades recibieran simultáneamente dicha notificación, la obligación de reducir correrá a cargo de las dos, a no ser que lleguen a un acuerdo para que la
    reducción sea efectuada solamente por una de ellas.» «en el plazo máximo de un año a contar desde la fecha de la notificación, quedando mientras tanto en suspenso el derecho de voto correspondiente
    a las participaciones excedentes. El plazo para la reducción será de tres años para las participaciones adquiridas en cualquiera de las circunstancias previstas por el artículo 144.» -/
inductive MustReduce where
  | first
  | second
  | bothUnlessAgreed
  deriving DecidableEq, Repr

def whoReduces (firstNotified secondNotified : Date) : MustReduce :=
  if firstNotified < secondNotified then .first else if secondNotified < firstNotified then .second else .bothUnlessAgreed

def reduceBy (notified : Date) (acquiredUnder144 : Bool) : Date := civilExpiry notified (.years (if acquiredUnder144 then 3 else 1))

/-- Whether a holding must be notified. [RDLEG:2010:1 art. 155] «llegue a poseer más del diez por ciento del capital de otra sociedad deberá notificárselo de inmediato, quedando mientras tanto suspendidos los derechos
    correspondientes a sus participaciones. Dicha notificación habrá de repetirse para cada una de las sucesivas adquisiciones que superen el 5 por ciento del capital.» -/
def mustNotify (heldBefore acquired capital : NatCents) : Bool :=
  (decide (10 * heldBefore ≤ capital) && decide (capital < 10 * (heldBefore + acquired))) ||
  (decide (capital < 10 * heldBefore) && decide (capital < 20 * acquired))

/-- Exactly a tenth is not notified; a cent more is. Once above, steps of up to a twentieth are silent, whatever they add up to: the text looks at each acquisition.
    [RDLEG:2010:1 art. 155] «cada una de las sucesivas adquisiciones» -/
theorem notice_thresholds :
    mustNotify 0 (euros 10000) (euros 100000) = false ∧ mustNotify 0 (euros 10000 + 1) (euros 100000) = true ∧
    mustNotify (euros 11000) (euros 5000) (euros 100000) = false ∧ mustNotify (euros 16000) (euros 5000) (euros 100000) = false ∧
    mustNotify (euros 11000) (euros 10000) (euros 100000) = true := by decide

end SpanishLaw.Business.OwnShares
