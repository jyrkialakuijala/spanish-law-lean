import SpanishLaw.Core.Days
import SpanishLaw.Core.Money

/-!
# Judicial sale by auction

Electronic auctions in enforcement for money: deposits, closing day, the bids that win for movable goods, land and the home of the debtor, what the debtor can still do, the place of the
creditor, second bidders, the order in which the price pays the debt, occupants. The rules are those of Ley Orgánica 1/2025, for proceedings begun after 3 April 2025; enforcements that were
pending keep the older ones, which are not modelled.

COVERS LO:2025:1 dt-9
COVERS L:2000:1 634-637, 640, 643-675, da-6
LEFT OUT L:2000:1 634-637, 640: handing over of money, sale of securities, appraisal, agreed sale
LEFT OUT L:2000:1 643-646, 648, 655, 667, 668: preparation, notice and conduct of the auction
LEFT OUT L:2000:1 647: assignment of the award, proof of representation
LEFT OUT L:2000:1 652, 653: return of the deposits, use of the lost ones
LEFT OUT L:2000:1 656, 658, 662, 663-665: certificate of the registry, titles, later holders, administration
LEFT OUT L:2000:1 657, 659, 660: inquiries at and notices to other creditors
LEFT OUT L:2000:1 649, 650, 670: stay for insolvency; choice of the officer when a bid is too low, and appeal
LEFT OUT L:2000:1 666, 669: change of the deposit by the officer
LEFT OUT L:2000:1 672-674: later creditors, entry in the registry, cancellation of charges
LEFT OUT LO:2025:1 dt-9: the other procedures
LEFT OUT L:2000:1 675: procedure against occupants
-/

namespace SpanishLaw.Public.JudicialSale

open SpanishLaw.Core

/-- `omega` on sums of money. -/
local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents] at *); omega))

/-- Whether `sum` is at least `percent` of `value`. -/
def atLeast (percent : Nat) (sum value : NatCents) : Bool := decide (value * percent ≤ sum * 100)

theorem atLeast_anti (s v : NatCents) {a b : Nat} (h : a ≤ b) (k : atLeast b s v = true) : atLeast a s v = true := by
  simp only [atLeast, decide_eq_true_eq] at *
  exact Nat.le_trans (Nat.mul_le_mul_left v h) k

/-! ## Value, deposit, days -/

/-- Auction value of land: the appraisal less the earlier charges, which the buyer takes over; `none`: the sale is stayed.
    [L:2000:1 art. 666] «por el valor que resulte de deducir de su avalúo» «el importe de todas las cargas y derechos anteriores al gravamen por el que se hubiera despachado ejecución» «Si el valor de las cargas o gravámenes iguala o
    excede del determinado para el bien, el Letrado de la Administración de Justicia dejará en suspenso la ejecución sobre ese bien.»
    [L:2000:1 art. 670] «habrá de aceptar la subsistencia de las cargas o gravámenes anteriores, si los hubiere y subrogarse en la responsabilidad derivada de ellos» -/
def auctionValue (appraisal earlierCharges : NatCents) : Option NatCents := if appraisal ≤ earlierCharges then none else some (appraisal - earlierCharges)

/-- Deposit of a bidder; the creditor gives none.
    [L:2000:1 art. 647] «haber consignado el 10 por ciento, del valor de los bienes o un mínimo de mil euros si el importe que resultara de la aplicación de ese porcentaje fuera inferior» «El ejecutante podrá tomar parte en la
    subasta, aunque no existan otros licitadores, sin necesidad de consignar cantidad alguna.»
    [L:2000:1 art. 669] «una cantidad equivalente al 20 por ciento del valor que se haya dado a los bienes con arreglo a lo establecido en el artículo 666, o un mínimo de 1.000 euros» -/
def deposit (land creditor : Bool) (value : NatCents) : NatCents :=
  if creditor then 0 else max (euros 1000) (applyBpsFloor value (if land then 2000 else 1000))

theorem deposit_examples :
    deposit true false (euros 180000) = euros 36000 ∧ deposit false false (euros 4000) = euros 1000 ∧ deposit true true (euros 180000) = 0 := by decide

/-- Last day for bids: twenty calendar days from the opening. Reading: an end on a day that is not allowed moves on to the next one that is; holidays of the region or the town do not matter,
    since the article names national holidays only.
    [L:2000:1 art. 649] «durante el plazo improrrogable de veinte días naturales desde su apertura. La subasta no podrá finalizar en sábados, domingos ni en los días de fiesta nacional. Tampoco podrá finalizar en los días que median
    entre el 24 de diciembre y el 6 de enero, ambos inclusive, ni en el mes de agosto.» -/
def closingDay (opened : Date) : Date := rollForward (Place.plain.courtDay false) searchDays (opened.addDays 20)

theorem closing_examples :
    closingDay ⟨2026, 7, 20⟩ = ⟨2026, 9, 1⟩ ∧ closingDay ⟨2026, 9, 1⟩ = ⟨2026, 9, 21⟩ ∧ closingDay ⟨2026, 12, 4⟩ = ⟨2027, 1, 7⟩ := by decide

/-! ## Which bid wins -/

/-- What follows from the best bid. -/
inductive Outcome where
  /-- Awarded the day after the close. -/
  | awarded
  /-- The debtor has ten days, from the close and without notice, to bring a better buyer. -/
  | debtorMayImprove
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 650] «Cuando la mejor postura sea igual o superior al 50 por ciento del valor de subasta» «Cuando la mejor postura ofrecida en la subasta sea inferior al 50 por ciento del valor de subasta, podrá el ejecutado, en el
    plazo de diez días a contar desde la fecha de cierre de la subasta»
    [L:2000:1 art. 670] «Si la mejor postura fuera igual o superior al 70 por ciento del valor por el que el bien hubiere salido a subasta» «Cuando la mejor postura ofrecida en la subasta sea inferior al 70 por ciento del valor por el que
    el bien hubiere salido a subasta, podrá el ejecutado, en el plazo de diez días a contar desde la fecha de cierre de la subasta» -/
def atClose (land : Bool) (bid value : NatCents) : Outcome := if atLeast (if land then 70 else 50) bid value then .awarded else .debtorMayImprove

/-- Whether the buyer brought by the debtor is good enough; he must have paid the deposit in. For the home of the debtor the act does not say whether the
    limits of `finalHome` bind this buyer too.
    [L:2000:1 art. 670] «ofreciendo una cantidad igual o superior al 60 por ciento del valor de subasta o que, aun siendo inferior a ese porcentaje, resulte suficiente para lograr la completa satisfacción del derecho del ejecutante»
    [L:2000:1 art. 650] «ofreciendo una cantidad igual o superior al 50 por ciento del valor de subasta o que, aun siendo inferior a ese porcentaje, resulte suficiente para lograr la completa satisfacción del derecho del ejecutante» -/
def improverAccepted (land : Bool) (offer value owed : NatCents) (depositPaidIn : Bool) : Bool :=
  depositPaidIn && (atLeast (if land then 60 else 50) offer value || decide (owed ≤ offer))

/-- What becomes of the best bid if the debtor brings nobody. -/
inductive Final where
  | awardedAt (price : NatCents)
  /-- The court officer decides after hearing the parties; if he refuses, the attachment is lifted at the debtor's request. -/
  | officerDecides
  | refused
  deriving DecidableEq, Repr

/-- Movable goods. [L:2000:1 art. 650] «siempre que la cantidad que haya ofrecido sea igual o superior al 30 por ciento del valor de subasta. No obstante, también se aprobará el remate si la cantidad ofrecida fuera suficiente para lograr la
    completa satisfacción del derecho del ejecutante, aun cuando sea inferior a ese porcentaje.» -/
def finalMovable (bid value owed : NatCents) : Final :=
  if atLeast 30 bid value || decide (owed ≤ bid) then .awardedAt bid else .officerDecides

/-- Land that is not the home of the debtor. [L:2000:1 art. 670] «siempre que la cantidad que se ofrezca por él sea igual o superior al 50 por ciento de su valor de subasta» «por la cantidad suficiente para lograr la completa satisfacción del derecho del
    ejecutante, sin que pueda ser inferior al 40 por ciento del valor de subasta» «Si la mejor postura no cumpliera estos requisitos» -/
def finalLand (bid value owed : NatCents) : Final :=
  if atLeast 50 bid value || (atLeast 40 bid value && decide (owed ≤ bid)) then .awardedAt bid else .officerDecides

/-- Price at which a creditor who made the best bid takes the home: seventy per cent, or his whole claim if it is less, but never under sixty. -/
def creditorPrice (value owed : NatCents) : NatCents := min (value * 70 / 100) (max owed (value * 60 / 100))

/-- The home of the debtor. [L:2000:1 art. 670] «Tratándose de la vivienda habitual del deudor, no se aprobará el remate por cantidad inferior al 70 por 100 de su valor de subasta, salvo que se haga por la cantidad que se le deba al ejecutante por todos los
    conceptos. En este caso, no se podrá aprobar el remate de la vivienda por menos del 60 por 100 de ese valor.» «procederá a aprobar el remate de la vivienda por el 70 por 100 del valor de subasta o por la cantidad que se le deba por todos
    los conceptos si fuera inferior a ese porcentaje, con un mínimo del 60 por 100 de su valor de subasta» -/
def finalHome (bid value owed : NatCents) (bidderIsCreditor : Bool) : Final :=
  if atLeast 70 bid value || (atLeast 60 bid value && decide (owed ≤ bid)) then .awardedAt bid
  else if bidderIsCreditor then .awardedAt (creditorPrice value owed)
  else .refused

/-- For the home there is no discretion: too low a bid of a stranger is refused. -/
theorem home_never_below_sixty (b v o p : NatCents) (h : finalHome b v o false = .awardedAt p) : atLeast 60 p v = true := by
  unfold finalHome at h
  split at h
  · rename_i k
    simp only [Final.awardedAt.injEq] at h
    subst h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at k
    rcases k with k | k
    · exact atLeast_anti _ _ (by decide) k
    · exact k.1
  · simp at h

/-- FINDING: what the creditor bids for the home does not matter as long as it is best and too low: with one euro he gets the home at the same price as with half of its value. His bid serves only to make him the best bidder; a stranger with the same bid
    gets nothing. The bids are secret, so nobody can know that a euro is best. -/
theorem creditor_bids_one_euro (v o : NatCents) :
    finalHome (euros 1) (euros 200000) (euros 300000) true = finalHome (euros 100000) (euros 200000) (euros 300000) true ∧
    finalHome (euros 1) (euros 200000) (euros 300000) true = .awardedAt (euros 140000) ∧
    finalHome (euros 100000) (euros 200000) (euros 300000) false = .refused ∧
    creditorPrice v o ≤ v * 70 / 100 := ⟨by decide, by decide, by decide, Nat.min_le_left _ _⟩

/-- Land worth 200 000 with a debt of 90 000: a bid of 90 000 wins though it is under half, one of 85 000 is left to the officer. For the home neither wins. -/
theorem half_and_forty :
    finalLand (euros 90000) (euros 200000) (euros 90000) = .awardedAt (euros 90000) ∧
    finalLand (euros 85000) (euros 200000) (euros 90000) = .officerDecides ∧
    finalHome (euros 90000) (euros 200000) (euros 90000) false = .refused := by decide

/-- Auction without a bidder. The creditor who did not bid gets nothing.
    [L:2000:1 art. 651] «procederá al alzamiento del embargo, a instancia del ejecutado»
    [L:2000:1 art. 671] «Si en la subasta no hubiere ningún postor, el letrado o letrada de la Administración de Justicia, a instancia del ejecutado, procederá al alzamiento del embargo. No obstante, desde la finalización de la subasta desierta, el ejecutado, por sí o
    a propuesta del ejecutante, puede designar una persona que esté dispuesta a adjudicarse el bien por un importe que sea igual o superior al 50 por ciento de su valor de subasta.» «sin que pueda ser inferior al 40 por ciento del valor de subasta»
    [L:2000:1 art. 647] «Necesariamente habrá de hacerlo, en las condiciones previstas en los artículos 650 y 670, cuando pretenda adjudicarse los bienes. Finalizada la subasta, no podrá mejorar el precio final ofrecido por el mejor postor. Si no hubiera habido
    pujas, tampoco podrá solicitar la adjudicación de los bienes.» -/
def creditorMayTakeWithoutBid (_value _owed : NatCents) : Bool := false

/-- After an auction without a bidder the debtor may name a buyer, also on the proposal of the creditor; the limits are those of `finalLand`, below them the officer decides. So the creditor who did
    not bid can still bring somebody, but only through the debtor. For movable goods art. 651 has no such way. -/
def namedBuyer (offer value owed : NatCents) : Final := finalLand offer value owed

/-- The older provision on the same case. [L:2000:1 art. da-6] «En el caso de las adjudicaciones solicitadas por el acreedor ejecutante en los términos previstos en la sección VI del capítulo IV del título IV
    del libro III» «siempre que las subastas en las que no hubiere ningún postor se realicen sobre bienes inmuebles diferentes de la vivienda habitual del deudor, el acreedor podrá pedir la adjudicación de los bienes por
    cantidad igual o superior al cincuenta por ciento de su valor de tasación o por la cantidad que se le deba por todos los conceptos» -/
def creditorMayTakeUnderOldProvision (offer value owed : NatCents) (home : Bool) : Bool := !home && (atLeast 50 offer value || decide (owed ≤ offer))

/-- Second case of the older provision: somebody bid under seventy per cent; `sum` is seventy per cent or the whole claim, as the creditor chooses, if that is more than the best bid.
    [L:2000:1 art. da-6] «podrá el acreedor pedir la adjudicación del inmueble por el 70 por ciento o por la cantidad que se le deba por todos los conceptos, siempre que esta cantidad sea superior a la
    mejor postura» -/
def creditorMayOutbidUnderOldProvision (best sum value : NatCents) (home debtorBroughtBuyer : Bool) : Bool :=
  !home && !debtorBroughtBuyer && !atLeast 70 best value && decide (best < sum)

/-- After the auction. [L:2000:1 art. 670] «Habiendo pujas y no siendo el mejor postor, el ejecutante no podrá mejorar el precio ni pedir la adjudicación del bien o lote con posterioridad a la subasta» -/
def creditorMayOutbid (_best _sum _value : NatCents) : Bool := false

/-- FINDING: two provisions in force contradict each other, in both cases. The sixth additional provision (2011) lets the creditor ask for land when nobody bid, or when the best bid was low; arts. 647 and
    670, as reformed in 2025, forbid it in every case. This takes the older provision as a permission of its own. It can also be read as tied to the terms of the section on auctions,
    which grants no such request any more; then it does not contradict, but has no case left. On either reading the model, which follows the later rule, is the same. -/
theorem old_and_new_rule_collide :
    creditorMayOutbidUnderOldProvision (euros 90000) (euros 140000) (euros 200000) false false = true ∧
    creditorMayOutbid (euros 90000) (euros 140000) (euros 200000) = false ∧
    creditorMayTakeUnderOldProvision (euros 100000) (euros 200000) (euros 150000) false = true ∧
    creditorMayTakeWithoutBid (euros 200000) (euros 150000) = false := by decide

/-! ## Payment -/

/-- Days to pay the rest. [L:2000:1 art. 670] «En el plazo de veinte días siguientes al cierre de la subasta» [L:2000:1 art. 650] «en el plazo de diez días a contar desde el cierre de la subasta» -/
def paymentDays (land : Bool) : Nat := if land then 20 else 10

/-- Last day to pay. A bid that wins at once is paid from the close on, without notice; if the debtor had ten days to bring a better buyer, the time runs from the demand to the best bidder.
    [L:2000:1 art. 670] «Si no hubiera habido mejora, o ésta finalmente no se hubiera llevado a efecto, aprobado el remate, se requerirá al mejor postor para que en el plazo de veinte días efectúe el pago del
    resto del precio que ofreció, descontado el depósito.» -/
def paymentLastDay (p : Place) (land : Bool) (close demanded : Date) : Outcome → Date
  | .awarded => courtDaysExpiry p false close (paymentDays land)
  | .debtorMayImprove => courtDaysExpiry p false demanded (paymentDays land)

theorem payment_example :
    paymentLastDay .plain true ⟨2026, 9, 21⟩ ⟨2026, 11, 2⟩ (atClose true (euros 140000) (euros 200000)) = ⟨2026, 10, 20⟩ ∧
    paymentLastDay .plain true ⟨2026, 9, 21⟩ ⟨2026, 11, 2⟩ (atClose true (euros 139999) (euros 200000)) = ⟨2026, 11, 30⟩ := by decide

/-- A winner who does not pay loses the deposit. The next bidder takes his place if he left his deposit and his bid with the lost one reach the first price.
    [L:2000:1 art. 653] «perderá el depósito que hubiera efectuado y se procederá a nueva subasta, salvo que con los depósitos constituidos por aquellos rematantes se pueda satisfacer el capital e intereses del crédito del ejecutante y las costas»
    [L:2000:1 art. 652] «siempre que se hubiese producido la reserva y que la cantidad ofrecida por éste, sumada al depósito del primer postor, alcance el importe del remate principal fallido» «En ningún caso se aprobará el remate en favor del segundo postor cuando,
    con el depósito constituido por el primer rematante, se puedan satisfacer el capital e intereses del crédito del ejecutante y las costas.» -/
def secondBidderWins (first second lostDeposit owed : NatCents) (reserved : Bool) : Bool :=
  reserved && decide (first ≤ second + lostDeposit) && !decide (owed ≤ lostDeposit)

theorem second_bidder_example :
    secondBidderWins (euros 150000) (euros 120000) (euros 36000) (euros 100000) true = true ∧
    secondBidderWins (euros 150000) (euros 110000) (euros 36000) (euros 100000) true = false := by decide

/-- Until the award the debtor saves his goods by paying everything. [L:2000:1 art. 670] «En cualquier momento anterior a la aprobación del remate o de la adjudicación al ejecutante, podrá el ejecutado liberar sus bienes pagando íntegramente lo que se deba al ejecutante por
    principal, intereses y costas.» -/
def redeemed (awarded : Bool) (paid owed : NatCents) : Bool := !awarded && decide (owed ≤ paid)

/-- Less debt for a possessor who lets the land be seen, at most two per cent of the price. [L:2000:1 art. 669] «el deudor podrá solicitar al Tribunal una reducción de la deuda de hasta un 2 por cien del valor por el que el bien hubiera sido adjudicado» -/
def visitReductionCap (price : NatCents) : NatCents := applyBpsFloor price 200

/-- A debt by its parts. -/
structure Owed where
  ordinaryInterest : NatCents
  principal : NatCents
  defaultInterest : NatCents
  costs : NatCents
  deriving DecidableEq, Repr

def Owed.total (o : Owed) : NatCents := o.ordinaryInterest + o.principal + o.defaultInterest + o.costs

/-- What is left of each part when the price does not cover all.
    [L:2000:1 art. 654] «dicha cantidad se imputará por el siguiente orden: intereses remuneratorios, principal, intereses moratorios y costas» -/
def impute (price : NatCents) (o : Owed) : Owed :=
  let a := price - o.ordinaryInterest
  let b := a - o.principal
  let c := b - o.defaultInterest
  ⟨o.ordinaryInterest - price, o.principal - a, o.defaultInterest - b, o.costs - c⟩

/-- Nothing is lost on the way: what is left is the debt less the price. -/
theorem impute_total (p : NatCents) (o : Owed) : (impute p o).total = o.total - p := by
  obtain ⟨a, b, c, d⟩ := o
  simp only [impute, Owed.total, NatCents] at *
  omega

/-- The principal is paid before default interest, so that this stops growing. Price 100 000: 95 000 of principal are paid, and default interest and costs stay open. -/
theorem principal_before_default_interest :
    impute (euros 100000) ⟨euros 5000, euros 120000, euros 8000, euros 6000⟩ = ⟨0, euros 25000, euros 8000, euros 6000⟩ := by decide

/-! ## Occupants -/

/-- Whether the buyer can have an occupant removed within the enforcement. `declaredBefore`: the court had declared before the auction, at the creditor's request, that the occupant has no right
    to stay; then the year does not matter. Whether a title is sufficient is for the court.
    [L:2000:1 art. 661] «cuando el ocupante u ocupantes puedan considerarse de mero hecho o sin título suficiente» «dejando a salvo las acciones que pudieran corresponder al futuro adquirente»
    [L:2000:1 art. 675] «acordará de inmediato el lanzamiento cuando el Tribunal haya resuelto» «Cuando, estando el inmueble ocupado, no se hubiera procedido previamente con arreglo a lo dispuesto en el
    apartado 2 del artículo 661» «La petición deberá efectuarse en el plazo de un año desde la adquisición del inmueble por el rematante o adjudicatario, transcurrido el cual la pretensión de desalojo sólo podrá hacerse valer en el juicio que corresponda.» -/
def removedInEnforcement (hasSufficientTitle declaredBefore : Bool) (acquired asked : Date) : Bool :=
  !hasSufficientTitle && (declaredBefore || decide (asked ≤ civilExpiry acquired (.years 1)))

theorem tenant_with_title_stays (d : Bool) (a t : Date) : removedInEnforcement true d a t = false := rfl

/-- Two years after the sale only the earlier declaration helps. -/
theorem declaration_has_no_year :
    removedInEnforcement false true ⟨2026, 3, 2⟩ ⟨2028, 3, 2⟩ = true ∧ removedInEnforcement false false ⟨2026, 3, 2⟩ ⟨2028, 3, 2⟩ = false := by decide

end SpanishLaw.Public.JudicialSale
