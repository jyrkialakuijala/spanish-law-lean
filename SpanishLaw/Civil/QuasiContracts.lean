import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Civil.Mandate

/-!
# Quasi-contracts: business of another, undue payment

Taking care of another's business without his order, support and funeral paid for another, and the return of what was paid by mistake.

COVERS CC 1887-1901
LEFT OUT CC 1889: reduction of the compensation by the court
LEFT OUT CC 1898: improvements and expenses, which follow the rules on possession
-/

namespace SpanishLaw.Civil.QuasiContracts

open SpanishLaw.Core

/-! ## Business of another -/

/-- Someone who took up another's business of his own will. [CC art. 1887] «Son cuasi contratos los hechos lícitos y puramente voluntarios, de los que resulta obligado su autor para con un tercero y a veces una obligación recíproca entre los interesados.» -/
structure Management where
  /-- The owner ratified it. -/
  ratified : Bool
  /-- The owner makes use of its advantages. -/
  ownerBenefits : Bool
  /-- Its aim was to avert an imminent and manifest harm. -/
  avertedImminentHarm : Bool
  deriving DecidableEq, Repr

/-- Whether the owner owes the manager his expenses and harm.
    [CC art. 1893] «Aunque no hubiese ratificado expresamente la gestión ajena, el dueño de bienes o negocios que aproveche las ventajas de la misma será responsable de las obligaciones contraídas en su interés, e indemnizará al gestor los gastos necesarios y útiles que hubiese hecho y los perjuicios
    que hubiese sufrido en el desempeño de su cargo. La misma obligación le incumbirá cuando la gestión hubiera tenido por objeto evitar algún perjuicio inminente y manifiesto, aunque de ella no resultase provecho alguno.»
    [CC art. 1892] «La ratificación de la gestión por parte del dueño del negocio produce los efectos del mandato expreso.» -/
def Management.ownerOwes (m : Management) : Bool := m.ratified || m.ownerBenefits || m.avertedImminentHarm

/-- Whoever breaks a neighbour's door to stop a fire is repaid although the house burns down; whoever paints the house unasked is repaid only if the owner takes the advantage. -/
theorem fire_and_paint : (⟨false, false, true⟩ : Management).ownerOwes = true ∧ (⟨false, false, false⟩ : Management).ownerOwes = false := by decide

/-- What he gets back by art. 1893: necessary and useful expenses and harm, no fee and nothing for luxury. After a ratification the rules of the mandate hold instead
    (`Mandate.principalOwes`, `Mandate.paid`), which can give more. -/
def repayment (m : Management) (necessary useful _luxury harm : NatCents) : NatCents := if m.ownerOwes then necessary + useful + harm else 0

theorem luxury_is_lost (m : Management) (n u h l k : NatCents) : repayment m n u l h = repayment m n u k h := rfl

/-- Once begun, he must go on. [CC art. 1888] «está obligado a continuar su gestión hasta el término del asunto y sus incidencias, o a requerir al interesado para que le sustituya en la gestión, si se hallase en estado de poder hacerlo por sí» -/
def mayStop (finished ownerAsked ownerAble : Bool) : Bool := finished || (ownerAsked && ownerAble)

theorem no_halfway : mayStop false true false = false := rfl

/-- What the manager answers for. [CC art. 1889] «El gestor oficioso debe desempeñar su encargo con toda la diligencia de un buen padre de familia, e indemnizar los perjuicios que por su culpa o negligencia se irroguen al dueño de los bienes o negocios que gestione.»
    [CC art. 1891] «El gestor de negocios responderá del caso fortuito cuando acometa operaciones arriesgadas que el dueño no tuviese costumbre de hacer, o cuando hubiese pospuesto el interés de éste al suyo propio.»
    [CC art. 1890] «Si el gestor delegare en otra persona todos o algunos de los deberes de su cargo, responderá de los actos del delegado, sin perjuicio de la obligación directa de éste para con el propietario del negocio. La responsabilidad de los gestores, cuando fueren dos o más, será solidaria.» -/
def managerPays (faultOfHimOrDelegate chance riskyAndUnusual ownInterestFirst : Bool) : Bool :=
  faultOfHimOrDelegate || (chance && (riskyAndUnusual || ownInterestFirst))

/-- Several managers answer each for the whole. -/
def managersJoint (howMany : Nat) : Bool := decide (2 ≤ howMany)

/-- FINDING: two managers without an order answer jointly by law, two agents with an order do not unless it was said (art. 1723). -/
theorem order_divides_the_debt (common : Bool) : managersJoint 2 = true ∧ Mandate.jointAndSeveral .agents false common = false := ⟨rfl, rfl⟩

/-- Bad luck is the owner's, until the manager gambles. -/
theorem chance_and_gamble : managerPays false true false false = false ∧ managerPays false true true false = true := ⟨rfl, rfl⟩

/-- Support given by a stranger: whether this article gives it back. If the debtor knew, it is silent, and only the other rules are left. [CC art. 1894] «Cuando, sin conocimiento del obligado a prestar alimentos, los diese un extraño, éste tendrá derecho a reclamarlos de aquél, a no constar que los dio por oficio de piedad y sin ánimo de reclamarlos. Los gastos funerarios proporcionados a la calidad
    de la persona y a los usos de la localidad deberán ser satisfechos, aunque el difunto no hubiese dejado bienes, por aquellos que en vida habrían tenido la obligación de alimentarle.» -/
def supportRecoverable (debtorKnew provedCharity : Bool) : Bool := !debtorKnew && !provedCharity

/-- Whether those who would have owed support owe the funeral. -/
def funeralOwed (proportionate owedSupportInLife _estateIsEmpty : Bool) : Bool := proportionate && owedSupportInLife

/-- An empty estate frees no child from the funeral. -/
theorem poor_estate_no_excuse (p o : Bool) : funeralOwed p o true = funeralOwed p o false := rfl

/-! ## Undue payment -/

/-- A payment that somebody wants back. -/
structure Payment where
  delivered : Bool
  /-- The receiver had a right to it. -/
  owed : Bool
  /-- The payer proved his mistake. -/
  errorProved : Bool
  /-- The thing was never owed or already paid. -/
  neverOwedOrPaidBefore : Bool
  /-- The receiver denied to have got anything, and the delivery was proved. -/
  receiptFalselyDenied : Bool
  /-- The receiver proved a gift or another just cause. -/
  giftOrCauseProved : Bool
  deriving DecidableEq, Repr

/-- Whether it must be returned, unless `freedByLossOfTitle`. [CC art. 1895] «Cuando se recibe alguna cosa que no había derecho a cobrar, y que por error ha sido indebidamente entregada, surge la obligación de restituirla.»
    [CC art. 1900] «La prueba del pago incumbe al que pretende haberlo hecho. También corre a su cargo la del error con que lo realizó, a menos que el demandado negare haber recibido la cosa que se le reclame. En este caso, justificada por el demandante la entrega, queda relevado de toda otra prueba. Esto
    no limita el derecho del demandado para acreditar que le era debido lo que se supone que recibió.»
    [CC art. 1901] «Se presume que hubo error en el pago cuando se entregó cosa que nunca se debió o que ya estaba pagada; pero aquel a quien se pida la devolución puede probar que la entrega se hizo a título de liberalidad o por otra causa justa.» -/
def Payment.mustReturn (p : Payment) : Bool :=
  p.delivered && !p.owed && !p.giftOrCauseProved && (p.errorProved || p.neverOwedOrPaidBefore || p.receiptFalselyDenied)

/-- A bill paid twice: the mistake is presumed. -/
theorem paid_twice : (⟨true, false, false, true, false, false⟩ : Payment).mustReturn = true := by decide

/-- A debt that existed is never paid back, however mistaken the payer was. -/
theorem owed_is_owed (p : Payment) (h : p.owed = true) : p.mustReturn = false := by simp [Payment.mustReturn, h]

/-- The receiver who burnt the paper of his claim in good faith is free. [CC art. 1899] «Queda exento de la obligación de restituir el que, creyendo de buena fe que se hacía el pago por cuenta de un crédito legítimo y subsistente, hubiese inutilizado el título, o dejado prescribir la acción, o
    abandonado las prendas, o cancelado las garantías de su derecho. El que pagó indebidamente sólo podrá dirigirse contra el verdadero deudor o los fiadores respecto de los cuales la acción estuviese viva.» -/
def freedByLossOfTitle (goodFaith titleOrSecurityLost : Bool) : Bool := goodFaith && titleOrSecurityLost

/-- What the receiver of money returns. [CC art. 1896] «El que acepta un pago indebido, si hubiera procedido de mala fe, deberá abonar el interés legal cuando se trate de capitales, o los frutos percibidos o debidos percibir cuando la cosa recibida los produjere.»
    In good faith the sum alone, on these articles; interest for delay after a demand is another matter. -/
def moneyBack (sum legalInterest : NatCents) (badFaith : Bool) : NatCents := if badFaith then sum + legalInterest else sum

/-- What the receiver of a certain thing pays for its loss, or gives for its sale. `sameChanceAtThePayers`: it was lost by chance that could have hit it in the payer's hands too.
    [CC art. 1897] «El que de buena fe hubiera aceptado un pago indebido de cosa cierta y determinada, sólo responderá de las desmejoras o pérdidas de ésta y de sus accesiones, en cuanto por ellas se hubiese enriquecido. Si la hubiese enajenado, restituirá el precio o cederá la acción para hacerlo
    efectivo.»
    [CC art. 1896] «Además responderá de los menoscabos que la cosa haya sufrido por cualquier causa, y de los perjuicios que se irrogaren al que la entregó, hasta que la recobre. No se prestará el caso fortuito cuando hubiese podido afectar del mismo modo a las cosas hallándose en poder del que las
    entregó.» -/
def owesForLoss (badFaith : Bool) (loss enrichment : NatCents) (sameChanceAtThePayers : Bool) : NatCents :=
  if badFaith then (if sameChanceAtThePayers then 0 else loss) else enrichment

/-- Honest and dishonest receiver of a car that was then wrecked without profit to him. -/
theorem honesty_pays (l : NatCents) : owesForLoss false l 0 false = 0 ∧ owesForLoss true l 0 false = l ∧ owesForLoss true l 0 true = 0 := ⟨rfl, rfl, rfl⟩

/-- Bad faith is never cheaper for a sum of money. -/
theorem bad_faith_costs (s i : NatCents) : moneyBack s i false ≤ moneyBack s i true := by
  unfold moneyBack; unfold NatCents at *; simp

end SpanishLaw.Civil.QuasiContracts
