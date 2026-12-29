import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Limits to cash and declaration of carried money

The ceiling for payments in cash when a business takes part, its fine, and the declaration owed by whoever carries large sums across the border or
inside the country.

COVERS L:2012:7 7
COVERS L:2010:10 34, 35, 57, 59, 60
LEFT OUT L:2012:7 7: competence, file of evidence, collection of the fine
LEFT OUT L:2010:10 34: model and place of the declaration
LEFT OUT L:2010:10 35: deposit and return of the money, foreign currency
LEFT OUT L:2010:10 57: fines of banks and other obliged persons
LEFT OUT L:2010:10 59: grading for obliged persons
LEFT OUT L:2010:10 60: very grave and light infringements, continued activities, duties of due diligence, interruption
-/

namespace SpanishLaw.Tax.CashPayments

open SpanishLaw.Core

/-! ## Payments in cash -/

inductive Party where
  | business
  /-- Not acting in a trade or profession. -/
  | private_
  deriving DecidableEq, Repr

/-- Operation paid wholly or partly in cash. `total`: the whole price, instalments and split deliveries added. -/
structure Operation where
  payer : Party
  payee : Party
  /-- The payer is a natural person who proves to have his tax domicile outside Spain. -/
  payerForeignDomicile : Bool
  total : NatCents
  cash : NatCents
  /-- Paid at a bank, or through supervised money changers and payment institutions. -/
  throughSupervisedEntity : Bool
  deriving DecidableEq, Repr

/-- Sum of the operation from which cash is forbidden; `none`: no limit, because no business takes part.
    [L:2012:7 art. 7] «No podrán pagarse en efectivo las operaciones, en las que alguna de las partes intervinientes actúe en calidad de empresario o profesional, con un importe
    igual o superior a 1.000 euros o su contravalor en moneda extranjera. No obstante, el citado importe será de 10.000 euros o su contravalor en moneda extranjera cuando el
    pagador sea una persona física que justifique que no tiene su domicilio fiscal en España y no actúe en calidad de empresario o profesional.» «Esta limitación no resultará
    aplicable a los pagos e ingresos realizados en entidades de crédito» -/
def Operation.limit (o : Operation) : Option NatCents :=
  if o.payer = .private_ ∧ o.payee = .private_ then none
  else if o.throughSupervisedEntity then none
  else if o.payer = .private_ ∧ o.payerForeignDomicile = true then some (euros 10000)
  else some (euros 1000)

/-- The size of the whole operation decides, not of the part paid in cash.
    [L:2012:7 art. 7] «se sumarán los importes de todas las operaciones o pagos en que se haya podido fraccionar la entrega de bienes o la prestación de servicios» -/
def Operation.forbidden (o : Operation) : Bool :=
  match o.limit with
  | none => false
  | some l => decide (l ≤ o.total ∧ 0 < o.cash)

/-- [L:2012:7 art. 7] «La base de la sanción será la cuantía pagada en efectivo» «La sanción consistirá en multa pecuniaria proporcional del 25 por ciento de la base de la sanción prevista en el
    número anterior salvo que concurra un supuesto de reducción de la sanción al que se refiere el número 5 del apartado Tres de este artículo.» -/
def Operation.fine (o : Operation) : NatCents := if o.forbidden then applyBpsFloor o.cash 2500 else 0

/-- Payment of the fine before the decision is notified, after the proposal: half. An appeal to the court loses the reduction.
    [L:2012:7 art. 7] «La reducción del 50 por ciento del importe de la sanción, sin que resulten aplicables las reducciones previstas en el artículo 85 de la Ley 39/2015» «La
    interposición de recurso contencioso-administrativo supondrá la pérdida de la reducción aplicada» -/
def finePaidEarly (fine : NatCents) (appealed : Bool) : NatCents := if appealed then fine else fine / 2

private def sale (total cash : Nat) : Operation := ⟨.private_, .business, false, euros total, euros cash, false⟩

/-- Exactly 1000 euros are already too much; 999.99 are not. -/
theorem limit_is_forbidden :
    (sale 1000 1000).forbidden = true ∧ ({ sale 1000 1000 with total := euros 1000 - 1, cash := euros 1000 - 1 } : Operation).forbidden = false := by decide

/-- FINDING: the sum that counts is that of the operation, and [L:2012:7 art. 7] «las que reciban total o parcialmente cantidades en efectivo» are offenders too: a part payment in cash of 100 euros for a kitchen of 5000 is forbidden, the payment of 999 euros in cash for a table of 999 is not. The fine follows
    the cash: 25 euros. -/
theorem small_part_of_large_price :
    (sale 5000 100).forbidden = true ∧ (sale 5000 100).fine = euros 25 ∧ (sale 999 999).forbidden = false := by decide

/-- Two private persons may pay any sum in cash, such as for a used car. -/
theorem private_sale_free (t c : NatCents) (f s : Bool) : (Operation.mk .private_ .private_ f t c s).forbidden = false := by
  simp [Operation.forbidden, Operation.limit]

/-- A visitor from abroad as payer has a tenfold limit; a visitor as seller to a Spanish shop has not. -/
theorem visitor :
    (Operation.mk .private_ .business true (euros 9999) (euros 9999) false).forbidden = false ∧
    (Operation.mk .private_ .business true (euros 10000) (euros 10000) false).forbidden = true ∧
    (Operation.mk .business .private_ true (euros 1000) (euros 1000) false).forbidden = true := by decide

/-- The fine never exceeds a quarter of the cash. -/
theorem fine_bounded (o : Operation) : o.fine ≤ o.cash := by
  unfold Operation.fine; split
  · exact applyBpsFloor_le_self _ (by decide)
  · exact Nat.zero_le _

/-! ### Who answers -/

inductive Who where
  | payer | payee
  deriving DecidableEq, Repr

/-- Denunciation to the tax agency by the two parties: the days, if any. `earlierSameDay`: both on one day, and this one is shown to have been earlier; `none`: not shown, or together. -/
structure Denunciations where
  byPayer : Option Date
  byPayee : Option Date
  earlierSameDay : Option Who
  deriving DecidableEq, Repr

/-- Whether a party answers for the fine. Both are liable jointly for the whole. The first to denounce within three months of the payment is free; if both do so at the same
    time neither is.
    [L:2012:7 art. 7] «Tanto el pagador como el receptor responderán de forma solidaria de la infracción que se cometa y de la sanción que se imponga.» «no dará lugar a
    responsabilidad por infracción respecto de la parte que intervenga en la operación cuando denuncie ante la Agencia Estatal de Administración Tributaria, dentro de los tres
    meses siguientes a la fecha del pago efectuado en incumplimiento de la limitación, la operación realizada, su importe y la identidad de la otra parte interviniente. La
    denuncia que pudiera presentar con posterioridad la otra parte interviniente se entenderá por no formulada. La presentación simultánea de denuncia por ambos intervinientes
    no exonerará de responsabilidad a ninguno de ellos.» The text does not say what is simultaneous. Reading adopted: two of the same day are, unless one is shown to be earlier.
    It has to name the operation, its sum and the other party; one that does not is entered as `none`. The last day is not moved from a holiday. -/
def liable (paid : Date) (d : Denunciations) (w : Who) : Bool :=
  let last := civilExpiry paid (.months 3)
  let (mine, other) := match w with | .payer => (d.byPayer, d.byPayee) | .payee => (d.byPayee, d.byPayer)
  match mine, other with
  | none, _ => true
  | some m, none => decide (last < m)
  | some m, some o => decide (last < m ∨ o < m ∨ (¬ m < o ∧ d.earlierSameDay ≠ some w))

/-- Whatever they do, one of the two remains liable. -/
theorem one_always_answers (paid : Date) (d : Denunciations) : liable paid d .payer = true ∨ liable paid d .payee = true := by
  rcases d with ⟨a, b, e⟩
  cases a with
  | none => exact Or.inl rfl
  | some x => cases b with
    | none => exact Or.inr rfl
    | some y =>
      by_cases h : y < x
      · exact Or.inl (by simp [liable, h])
      · by_cases h2 : x < y
        · exact Or.inr (by simp [liable, h2])
        · cases e with
          | none => exact Or.inl (by simp [liable, h2])
          | some w => cases w with
            | payer => exact Or.inr (by simp [liable, h])
            | payee => exact Or.inl (by simp [liable, h2])

theorem race_to_denounce :
    liable ⟨2026, 3, 2⟩ ⟨some ⟨2026, 4, 1⟩, some ⟨2026, 4, 2⟩, none⟩ .payer = false ∧ liable ⟨2026, 3, 2⟩ ⟨some ⟨2026, 4, 1⟩, some ⟨2026, 4, 2⟩, none⟩ .payee = true ∧
    liable ⟨2026, 3, 2⟩ ⟨some ⟨2026, 6, 3⟩, none, none⟩ .payer = true := by decide

/-- Two of the same day: neither is free, unless one can show the earlier hour. -/
theorem same_day :
    (∀ w, liable ⟨2026, 3, 2⟩ ⟨some ⟨2026, 4, 1⟩, some ⟨2026, 4, 1⟩, none⟩ w = true) ∧
    liable ⟨2026, 3, 2⟩ ⟨some ⟨2026, 4, 1⟩, some ⟨2026, 4, 1⟩, some .payer⟩ .payer = false ∧
    liable ⟨2026, 3, 2⟩ ⟨some ⟨2026, 4, 1⟩, some ⟨2026, 4, 1⟩, some .payer⟩ .payee = true := by
  refine ⟨fun w => by cases w <;> decide, by decide, by decide⟩

/-- The offence and the fine lapse after five years each, the first from the day of the payment, the second from the day after the fine became final.
    [L:2012:7 art. 7] «prescribirá a los cinco años, que comenzarán a contarse desde el día en que la infracción se hubiera cometido» «que comenzarán a contarse desde el día siguiente a aquel en
    que adquiera firmeza la resolución por la que se impone la sanción». Proof of payment is to be kept as long: «durante el plazo de cinco años desde la fecha
    del mismo». The decision must be notified «de seis meses contado desde la fecha del acuerdo de iniciación». -/
def offenceLapses (paid : Date) : Date := civilExpiry paid (.years 5)
def decisionDue (p : Place) (opened : Date) : Date := adminExpiry p opened (.months 6)

/-! ## Carrying means of payment -/

inductive Movement where
  /-- Into or out of Spain, also to or from another country of the Union. -/
  | acrossBorder
  /-- Inside the country, outside the home of the carrier. -/
  | insideCountry
  deriving DecidableEq, Repr

/-- `professionalCarrier`: natural person acting for an authorised cash transport business. `leavesUnion`: the movement enters or leaves the European Union.
    A sum carried by a minor counts as carried by the accompanying adult.
    [L:2010:10 art. 34] «a) Salida o entrada en territorio nacional de medios de pago por importe igual o superior a 10.000 euros o su contravalor en moneda extranjera. b) Movimientos por
    territorio nacional de medios de pago por importe igual o superior a 100.000 euros o su contravalor en moneda extranjera.» «Se exceptúan de la obligación de
    declaración establecida en el presente artículo las personas físicas que actúen por cuenta de empresas que, debidamente autorizadas e inscritas por el Ministerio del
    Interior, ejerzan actividades de transporte profesional de fondos o medios de pago, excepto cuando se trate de movimientos de entrada y salida de la Unión Europea.»
    Means of payment are, besides money: «Los efectos negociables o medios de pago al portador.» «Las tarjetas prepago» without a name or bank account, and «Las
    materias primas utilizadas como depósitos de valor de gran liquidez, como el oro.» -/
def mustDeclare (m : Movement) (amount : NatCents) (professionalCarrier leavesUnion : Bool) : Bool :=
  if professionalCarrier && !leavesUnion then false
  else match m with
    | .acrossBorder => decide (euros 10000 ≤ amount)
    | .insideCountry => decide (euros 100000 ≤ amount)

theorem trip_to_portugal :
    mustDeclare .acrossBorder (euros 10000) false false = true ∧ mustDeclare .acrossBorder (euros 9999) false false = false ∧
    mustDeclare .insideCountry (euros 60000) false false = false := by decide

/-- Money sent without a carrier across the border: declaration in the thirty days before, by the sender when it leaves, by the receiver when it enters from
    outside the Union. [L:2010:10 art. 34] «deberá presentarse declaración dentro del plazo de 30 días anteriores al movimiento no acompañado» -/
def sentDeclarationInTime (declared moved : Date) : Bool := decide (moved.addDays (-30) ≤ declared ∧ declared < moved)

/-- Difference between declared and real sum that in any case makes the declaration wrong.
    [L:2010:10 art. 35] «la variación por exceso o defecto del importe declarado respecto del real en más de un 10 por ciento o de 3.000 euros»
    Reading adopted: either is enough; ten per cent of the real sum. False data on the carrier, owner, sender, receiver, origin or use make it wrong whatever the sum. Smaller differences can still be wrong: «sin perjuicio de su aplicación en otros supuestos». -/
def certainlyWrong (declared real : NatCents) : Bool :=
  let gap := max declared real - min declared real
  decide (real < 10 * gap ∨ euros 3000 < gap)

/-- FINDING: only declaring too little or too much by the smaller of both measures is safe; with large sums 3000 euros are soon passed: 200 000 carried and 196 000
    declared are two per cent apart. -/
theorem two_per_cent_wrong : certainlyWrong (euros 196000) (euros 200000) = true ∧ certainlyWrong (euros 11000) (euros 12000) = false := by decide

/-- What the customs or police do then: they hold the whole, not the excess, but for a minimum to live on.
    [L:2010:10 art. 35] «Procederá la intervención provisional de la totalidad de los medios de pago objeto del movimiento por parte de los funcionarios aduaneros o policiales
    actuantes, salvo el mínimo de supervivencia» It lasts «treinta días que podrá ser ampliada, en su caso, hasta un máximo de noventa días por razones motivadas». The
    holder can complain within «15 días hábiles». Below the threshold too, if there are signs of a crime: «existan, al menos, indicios de que los medios de pago están
    vinculados a una actividad delictiva». -/
def held (amount minimumToLiveOn : NatCents) (undeclaredOrWrong signsOfCrime : Bool) : NatCents :=
  if undeclaredOrWrong || signsOfCrime then amount - minimumToLiveOn else 0
def complaintUntil (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 15

/-- Range of the fine. [L:2010:10 art. 57] «Multa, cuyo importe mínimo será de 600 euros y cuyo importe máximo podrá ascender hasta el 50 por ciento del valor de los medios de pago
    empleados.» A public or private reprimand goes with it. -/
def undeclaredFine (amount : NatCents) : NatCents × NatCents := (euros 600, amount / 2)

/-- The range is never empty for sums that had to be declared. -/
theorem range_not_empty (m : Movement) (a : NatCents) (p u : Bool) (h : mustDeclare m a p u = true) :
    (undeclaredFine a).1 ≤ (undeclaredFine a).2 := by
  unfold mustDeclare at h
  split at h
  · exact absurd h (by decide)
  · cases m <;> simp only [decide_eq_true_eq] at h <;> dsimp only [undeclaredFine, euros, NatCents] at * <;> omega

/-- Aggravating in any case from twice the threshold.
    [L:2010:10 art. 59] «La notoria cuantía del movimiento, considerándose en todo caso como tal aquélla que duplique el umbral de declaración.» -/
def notoriousAmount (m : Movement) (amount : NatCents) : Bool :=
  match m with
  | .acrossBorder => decide (euros 20000 ≤ amount)
  | .insideCountry => decide (euros 200000 ≤ amount)

/-- [L:2010:10 art. 60] «Las infracciones muy graves y graves prescribirán a los cinco años» -/
def undeclaredLapses (moved : Date) : Date := civilExpiry moved (.years 5)

/-- A fine imposed for a grave infringement can be collected for two years. [L:2010:10 art. 60] «prescribirán a los tres años en caso de infracciones muy graves, a los dos años en caso de infracciones
    graves, y al año en caso de infracciones leves, contados desde la fecha de notificación de la resolución sancionadora» -/
def undeclaredFineLapses (decisionNotified : Date) : Date := civilExpiry decisionNotified (.years 2)

/-- The two duties do not exclude each other: who carries 12 000 euros over the border and pays a dealer with them answers for both.
    [L:2012:7 art. 7] «será compatible con las sanciones que, en su caso, resultaran procedentes por la comisión de infracciones tributarias o por incumplimiento de la obligación de declaración de
    medios de pago» -/
theorem both_fines :
    mustDeclare .acrossBorder (euros 12000) false false = true ∧ (sale 12000 12000).fine = euros 3000 ∧
    (undeclaredFine (euros 12000)).2 = euros 6000 := by decide

end SpanishLaw.Tax.CashPayments
