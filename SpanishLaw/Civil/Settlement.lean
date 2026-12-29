import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Settlement, gambling, life annuity

What parties can settle, who can do it for another, what the settlement does and when it falls; which gambling debts can be claimed; annuity for life in return for a capital.

COVERS CC 1798-1819
COVERS LO:2025:1 4, 12, 13
LEFT OUT CC 166: the rules for alienating goods of a child, to which settlement is subject, beyond the authorisation of the court
LEFT OUT CC 1812: how each corporation alienates its goods
LEFT OUT CC 1799: which bets are like forbidden games is an assessment
LEFT OUT L:2000:1 517: other enforceable titles
LEFT OUT L:2011:13 15: other rights and duties of players
LEFT OUT LO:2025:1 4, 12, 13: subjects excluded by the act on the judiciary; form of the agreement, expenses, enforcement abroad; opposition in the enforcement
-/

namespace SpanishLaw.Civil.Settlement

open SpanishLaw.Core

/-! ## Settlement (*transacción*) -/

/-- What makes a settlement: a lawsuit avoided or ended, and something from each side.
    [CC art. 1809] «La transacción es un contrato por el cual las partes, dando, prometiendo o reteniendo cada una alguna cosa, evitan la
    provocación de un pleito o ponen término al que había comenzado.» -/
def isSettlement (eachGivesPromisesOrKeeps avoidsOrEndsLawsuit : Bool) : Bool := eachGivesPromisesOrKeeps && avoidsOrEndsLawsuit

inductive Subject where
  | patrimonialRight
  | civilClaimFromCrime
  | punishment
  | civilStatus
  | matrimonialQuestion
  | futureMaintenance
  | pastMaintenance
  deriving DecidableEq, Repr

/-- [CC art. 1813] «Se puede transigir sobre la acción civil proveniente de un delito; pero no por eso se extinguirá la acción pública para la
    imposición de la pena legal.»
    [CC art. 1814] «No se puede transigir sobre el estado civil de las personas, ni sobre las cuestiones matrimoniales, ni sobre alimentos
    futuros.» The effects of a separation or divorce have rules of their own: [LO:2025:1 art. 4] «pero sí será posible su aplicación en relación
    con los efectos y medidas previstos en los artículos 102 y 103 del Código Civil, sin perjuicio de la homologación judicial del acuerdo
    alcanzado.» -/
def Subject.canBeSettled : Subject → Bool
  | .patrimonialRight | .civilClaimFromCrime | .pastMaintenance => true
  | .punishment | .civilStatus | .matrimonialQuestion | .futureMaintenance => false

/-- Arrears of maintenance can be settled, the right to it for the future cannot. -/
theorem maintenance_split_in_time : Subject.pastMaintenance.canBeSettled = true ∧ Subject.futureMaintenance.canBeSettled = false := ⟨rfl, rfl⟩

/-- Who settles. -/
inductive Settler where
  | forHimself
  /-- Parent for a child. `goodsNeedCourt`: the alienation of the goods in question needs the court: land, business, valuables, securities. -/
  | parent (goodsNeedCourt : Bool) (childOver16ConsentsInPublicDeed : Bool)
  | guardianOrRepresentingCurator (smallEconomicWeight : Bool)
  deriving DecidableEq, Repr

/-- Whether the authorisation of the court is needed.
    [CC art. 1810] «Para transigir sobre los bienes y derechos de los hijos bajo la patria potestad se aplicarán las mismas reglas que para
    enajenarlos.»
    [CC art. 166] «No será necesaria autorización judicial si el menor hubiese cumplido dieciséis años y consintiere en documento público»
    [CC art. 1811] «El tutor y el curador con facultades de representación necesitarán autorización judicial para transigir sobre cuestiones
    relativas a los intereses de la persona cuya representación ostentan, salvo que se trate de asuntos de escasa relevancia económica.» -/
def Settler.needsCourt : Settler → Bool
  | .forHimself => false
  | .parent g c => g && !c
  | .guardianOrRepresentingCurator small => !small

/-- What the settlement covers. `namedOrImplied`: named in it, or meant by necessary inference from its words.
    [CC art. 1815] «La transacción no comprende sino los objetos expresados determinadamente en ella, o que, por una inducción necesaria de sus
    palabras, deban reputarse comprendidos en la misma. La renuncia general de derechos se entiende sólo de los que tienen relación con la
    disputa sobre que ha recaído la transacción.» -/
def covers (namedOrImplied generalWaiver relatedToDispute : Bool) : Bool := namedOrImplied || (generalWaiver && relatedToDispute)

/-- A waiver of all rights does not reach a right that has nothing to do with the dispute. -/
theorem general_waiver_is_narrow : covers false true false = false := rfl

inductive Form where
  | private_ | publicDeed | approvedByCourt
  deriving DecidableEq, Repr

/-- Between the parties the matter is closed in every form.
    [CC art. 1816] «La transacción tiene para las partes la autoridad de la cosa juzgada; pero no procederá la vía de apremio sino tratándose del
    cumplimiento de la transacción judicial.»
    [LO:2025:1 art. 13] «El acuerdo alcanzado será vinculante para las partes, que no podrán presentar demanda con igual objeto.» -/
def newLawsuitBarred (sameObject valid : Bool) (_ : Form) : Bool := sameObject && valid

/-- Whether it can be enforced at once. The procedural act and the act of 2025 go further than the code: for an agreement reached by negotiation
    under the act of 2025 (not in labour, criminal and insolvency matters, nor with the public sector, art. 3) a public deed is enough. A deed
    outside that act is a title only within the general rule on public deeds, which is not modelled here.
    [L:2000:1 art. 517] «los acuerdos alcanzados por las partes en cualquier otro de los medios adecuados de solución de controversias que
    igualmente hubieren sido elevados a escritura pública. 3.º Las resoluciones judiciales que aprueben u homologuen transacciones judiciales y
    acuerdos logrados en el proceso»
    [LO:2025:1 art. 13] «Para que tenga valor de título ejecutivo el acuerdo habrá de ser elevado a escritura pública, o ser homologado
    judicialmente cuando proceda» -/
def Form.enforceable : Form → Bool
  | .private_ => false
  | .publicDeed | .approvedByCourt => true

/-- FINDING: art. 1816 still says that only a judicial settlement can be enforced directly, and a deed of an agreement reached by the means of
    solution of the act of 2025 is an enforceable title though no court saw it. The later and special rule is followed here; the wording of the code no longer tells the law. [CC art. 1816] «no procederá la vía de apremio sino tratándose del cumplimiento de la transacción judicial» -/
theorem code_is_overtaken : Form.publicDeed.enforceable = true ∧ Form.publicDeed ≠ .approvedByCourt := by decide

/-- Each party can demand the deed. [LO:2025:1 art. 12] «Las partes podrán compelerse recíprocamente a elevar el acuerdo alcanzado a escritura
    pública. De no atender la parte requerida la solicitud de elevación del acuerdo alcanzado a escritura pública, podrá otorgarse
    unilateralmente por la parte solicitante» -/
def deedWithoutTheOther (reachedInNegotiationUnderTheAct otherWasAskedByNotary : Bool) : Bool := reachedInNegotiationUnderTheAct && otherWasAskedByNotary

inductive Defect where
  | errorOfFact | otherError | fraud | violence | falseDocuments
  /-- New documents were found. -/
  | newDocuments (badFaith : Bool)
  /-- The case had been decided by a judgment that one party did not know. -/
  | unknownJudgment (final : Bool)
  | badBargain
  deriving DecidableEq, Repr

/-- Whether a party can attack the settlement on this ground. `endedLawsuit`: the other party gave up a lawsuit that had begun. Error, fraud and
    violence must also meet the conditions of the general rules on consent, `Civil/Contracts.lean`; only the party that did not know of the
    judgment can rely on it.
    [CC art. 1817] «La transacción en que intervenga error, dolo, violencia o falsedad de documentos, está sujeta a lo dispuesto en el artículo
    1.265 de este Código. Sin embargo, no podrá una de las partes oponer el error de hecho a la otra siempre que ésta se haya apartado por la
    transacción de un pleito comenzado.»
    [CC art. 1818] «El descubrimiento de nuevos documentos no es causa para anular o rescindir la transacción, si no ha habido mala fe.»
    [CC art. 1819] «Si estando decidido un pleito por sentencia firme, se celebrase transacción sobre él por ignorar la existencia de la
    sentencia firme alguna de las partes interesadas, podrá ésta pedir que se rescinda la transacción. La ignorancia de una sentencia que pueda
    revocarse, no es causa para atacar la transacción.» -/
def Defect.undoes (endedLawsuit : Bool) : Defect → Bool
  | .errorOfFact => !endedLawsuit
  | .otherError | .fraud | .violence | .falseDocuments => true
  | .newDocuments b => b
  | .unknownJudgment f => f
  | .badBargain => false

/-- An error of fact counts in a settlement before the lawsuit and not in one that ended it; fraud counts in both. -/
theorem error_after_lawsuit : Defect.errorOfFact.undoes false = true ∧ Defect.errorOfFact.undoes true = false ∧ Defect.fraud.undoes true = true := by decide

/-! ## Gambling -/

inductive Game where
  /-- Luck, stake or chance (*suerte, envite o azar*), or a bet like it, outside the licensed games. -/
  | chance
  /-- Games that train the body, such as races and ball games, and bets not like the forbidden ones. -/
  | notForbidden
  /-- With an operator licensed under the act on gambling. -/
  | licensed
  deriving DecidableEq, Repr

/-- What the winner can claim. `reasonable`: the part within the usage of a careful head of family; `excessive`: whether the court finds the sum
    excessive. The court *puede* cut then; the pair for an excessive sum supposes that it uses this power.
    [CC art. 1798] «La ley no concede acción para reclamar lo que se gana en un juego de suerte, envite o azar»
    [CC art. 1800] «No se consideran prohibidos los juegos que contribuyen al ejercicio del cuerpo»
    [CC art. 1801] «El que pierde en un juego o apuesta de los no prohibidos queda obligado civilmente. La autoridad judicial puede, sin embargo,
    no estimar la demanda cuando la cantidad que se cruzó en el juego o en la apuesta sea excesiva, o reducir la obligación en lo que excediere
    de los usos de un buen padre de familia.» Winnings with a licensed operator can be claimed: [L:2011:13 art. 15] «A cobrar los premios que les
    pudieran corresponder en el tiempo y forma establecidos, de conformidad con la normativa específica de cada juego.» The pair: the least and
    the most that the court can award. -/
def claimRange (g : Game) (won reasonable : NatCents) (excessive : Finding) : Option (NatCents × NatCents) :=
  match g with
  | .chance => some (0, 0)
  | .licensed => some (won, won)
  | .notForbidden => match excessive with
    | .established => some (0, min won reasonable)
    | .denied => some (won, won)
    | .unassessed => none

/-- What brings back the money that was paid.
    [CC art. 1798] «pero el que pierde no puede repetir lo que haya pagado voluntariamente, a no ser que hubiese mediado dolo, o que fuera menor,
    o estuviera inhabilitado para administrar sus bienes.» -/
def paidCanBeReclaimed (voluntary fraud minor barredFromAdministration : Bool) : Bool := !voluntary || fraud || minor || barredFromAdministration

/-- The loser at cards who does not pay cannot be sued, the one who paid gets nothing back. -/
theorem law_leaves_them_where_they_are (won r : NatCents) (f : Finding) :
    claimRange .chance won r f = some (0, 0) ∧ paidCanBeReclaimed true false false false = false := ⟨rfl, rfl⟩

/-! ## Life annuity (*renta vitalicia*) -/

/-- What makes one: a capital handed over for good, against a yearly payment for a life.
    [CC art. 1802] «El contrato aleatorio de renta vitalicia obliga al deudor a pagar una pensión o rédito anual durante la vida de una o más
    personas determinadas por un capital en bienes muebles o inmuebles, cuyo dominio se le transfiere desde luego con la carga de la pensión.» -/
def isLifeAnnuity (capitalTransferredAtOnce forALife : Bool) : Bool := capitalTransferredAtOnce && forALife

/-- Whether the annuity is void because of the life on which it stands. `died`: day of death of that person, if any; `illnessThenPresent`: the
    illness that caused the death was there on the day of the contract.
    [CC art. 1804] «Es nula la renta constituida sobre la vida de una persona muerta a la fecha del otorgamiento, o que en el mismo tiempo se
    halle padeciendo una enfermedad que llegue a causar su muerte dentro de los veinte días siguientes a aquella fecha.» With several lives ([CC art. 1803] «o sobre la de varias personas») the article does not say what the death of one does. -/
def annuityVoid (contract : Date) (died : Option Date) (illnessThenPresent : Bool) : Bool :=
  match died with
  | none => false
  | some d => decide (d ≤ contract) || (illnessThenPresent && decide (d ≤ civilExpiry contract (.days 20)))

/-- Ill on 1 March and dead on the 21st: void. A day later, or by an accident: valid, and the capital is gone. -/
theorem annuity_example :
    annuityVoid ⟨2026, 3, 1⟩ (some ⟨2026, 3, 21⟩) true = true ∧ annuityVoid ⟨2026, 3, 1⟩ (some ⟨2026, 3, 22⟩) true = false ∧
    annuityVoid ⟨2026, 3, 1⟩ (some ⟨2026, 3, 2⟩) false = false := by decide

inductive Remedy where
  | arrears | securityForFuture | capitalBack | landBack
  deriving DecidableEq, Repr

/-- What the creditor of the annuity has when it is not paid. An agreement on another remedy is not ruled on by the article.
    [CC art. 1805] «La falta de pago de las pensiones vencidas no autoriza al perceptor de la renta vitalicia a exigir el reembolso del capital
    ni a volver a entrar en la posesión del predio enajenado; sólo tendrá derecho a reclamar judicialmente el pago de las rentas atrasadas y el
    aseguramiento de las futuras.» -/
def Remedy.given : Remedy → Bool
  | .arrears | .securityForFuture => true
  | .capitalBack | .landBack => false

/-- Payment for the time in which the person died, down to whole cents. In arrears by days lived of the year; in advance the whole instalment
    that had begun.
    [CC art. 1806] «La renta correspondiente al año en que muere el que la disfruta se pagará en proporción a los días que hubiese vivido; si
    debía satisfacerse por plazos anticipados, se pagará el importe total del plazo que durante su vida hubiese empezado a correr.» -/
def lastPayment (inAdvance : Bool) (yearly : NatCents) (daysLived daysOfYear : Nat) (instalment : NatCents) : NatCents :=
  if inAdvance then instalment else yearly * daysLived / daysOfYear

/-- 12,000 a year, dead on the 73rd day: 2,400 in arrears; with monthly payment in advance the whole month. -/
theorem last_payment_example :
    lastPayment false (euros 12000) 73 365 (euros 1000) = euros 2400 ∧ lastPayment true (euros 12000) 73 365 (euros 1000) = euros 1000 := by decide

/-- Whether creditors of the one who receives it can seize it. Only a gift can be shielded.
    [CC art. 1807] «El que constituye a título gratuito una renta sobre sus bienes, puede disponer, al tiempo del otorgamiento, que no estará
    sujeta dicha renta a embargo por obligaciones del pensionista.» -/
def seizable (gratuitous shieldedInTheDeed : Bool) : Bool := !(gratuitous && shieldedInTheDeed)

/-- Nobody can shield an annuity that he bought. -/
theorem bought_annuity_is_seizable (s : Bool) : seizable false s = true := rfl

/-- [CC art. 1808] «No puede reclamarse la renta sin justificar la existencia de la persona sobre cuya vida esté constituida.» -/
def canClaimAnnuity (provesLife : Bool) : Bool := provesLife

end SpanishLaw.Civil.Settlement
