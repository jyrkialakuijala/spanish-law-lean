import SpanishLaw.Core.Money
import SpanishLaw.Core.Months

/-!
# Mandate and representation

Acting for another by his order: extent of the power, acts beyond it, own name, substitutes, pay and expenses, end. Commission in commerce and commercial agents are a matter of the modules on business; preventive powers for incapacity of the family modules. Acting without an order is in
`QuasiContracts.lean`.

COVERS CC 1259, 1709-1739
COVERS RDL:2000:4 3
LEFT OUT CC 1716: liability of the minor who acts for another
LEFT OUT CC 1732: preventive powers
-/

namespace SpanishLaw.Civil.Mandate

open SpanishLaw.Core

/-! ## Extent of the power -/

/-- What the agent does. [CC art. 1709] «Por el contrato de mandato se obliga una persona a prestar algún servicio o hacer alguna cosa, por cuenta o encargo de otra.» -/
inductive Act where
  | administration
  /-- Sale, mortgage or other act of strict ownership. -/
  | disposal
  | settlement
  /-- Submission to arbitrators. -/
  | arbitration
  deriving DecidableEq, Repr

inductive Power where
  /-- Given in general terms. -/
  | general
  /-- Express for these acts. -/
  | express (acts : List Act)
  deriving DecidableEq, Repr

/-- Whether the act is within the power. [CC art. 1713] «El mandato, concebido en términos generales, no comprende más que los actos de administración. Para transigir, enajenar, hipotecar o ejecutar cualquier otro acto de riguroso dominio, se necesita mandato expreso. La facultad
    de transigir no autoriza para comprometer en árbitros o amigables componedores.»
    [CC art. 1712] «El mandato es general o especial. El primero comprende todos los negocios del mandante. El segundo, uno o más negocios determinados.» -/
def Power.covers (p : Power) (a : Act) : Bool :=
  match p with
  | .general => a == .administration
  | .express l => l.contains a

/-- "All powers over all my affairs" does not sell the house. -/
theorem general_power_does_not_sell : Power.general.covers .disposal = false ∧ Power.general.covers .administration = true := by decide

theorem settling_is_not_arbitrating : (Power.express [.settlement]).covers .arbitration = false := by decide

/-- How a mandate can be given: [CC art. 1710] «El mandato puede ser expreso o tácito. El expreso puede darse por instrumento público o privado y aun de palabra. La aceptación puede ser también expresa o tácita, deducida esta última de los actos del mandatario.»
    Powers of attorney for acts in a public deed need one themselves (art. 1280, in `ContractForm.lean`).
    Doing better than ordered is not exceeding: [CC art. 1714] «El mandatario no puede traspasar los límites del mandato.» [CC art. 1715] «No se consideran traspasados los límites del mandato si fuese cumplido de una manera más ventajosa para el mandante que la señalada por éste.» -/
def withinLimits (p : Power) (a : Act) (asInstructed better : Bool) : Bool := p.covers a && (asInstructed || better)

/-- Told to sell at 200 000 and sold at 210 000: within the limits. Told to let and sold instead, however well: outside. -/
theorem better_price_is_no_excess :
    withinLimits (.express [.disposal]) .disposal false true = true ∧ withinLimits (.express [.administration]) .disposal false true = false := by decide

/-! ## Who is bound -/

/-- A contract made for another. -/
structure Dealing where
  /-- He said that he acted for the principal. -/
  inPrincipalsName : Bool
  within : Bool
  /-- By legal representation. -/
  legalRepresentative : Bool
  /-- The principal ratified it, expressly or by conduct. -/
  ratified : Bool
  /-- The other party had revoked before the ratification. -/
  revokedBefore : Bool
  /-- The thing dealt with belongs to the principal. -/
  principalsOwnThing : Bool
  deriving DecidableEq, Repr

/-- Whether the principal and the third person are bound to each other.
    [CC art. 1259] «Ninguno puede contratar a nombre de otro sin estar por éste autorizado o sin que tenga por la ley su representación legal. El contrato celebrado a nombre de otro por quien no tenga su autorización o representación legal será nulo, a no ser que lo ratifique la persona a
    cuyo nombre se otorgue antes de ser revocado por la otra parte contratante.»
    [CC art. 1727] «El mandante debe cumplir todas las obligaciones que el mandatario haya contraído dentro de los límites del mandato. En lo que el mandatario se haya excedido, no queda obligado el mandante sino cuando lo ratifica expresa o tácitamente.»
    [CC art. 1717] «Cuando el mandatario obra en su propio nombre el mandante no tiene acción contra las personas con quienes el mandatario ha contratado, ni éstas tampoco contra el mandante. En este caso el mandatario es el obligado directamente en favor de la persona con quien ha contratado,
    como si el asunto fuera personal suyo. Exceptúase el caso en que se trate de cosas propias del mandante. Lo dispuesto en este artículo se entiende sin perjuicio de las acciones entre mandante y mandatario.» -/
def Dealing.bindsPrincipal (d : Dealing) : Bool :=
  if d.inPrincipalsName then d.within || d.legalRepresentative || (d.ratified && !d.revokedBefore)
  else d.principalsOwnThing && (d.within || d.legalRepresentative || (d.ratified && !d.revokedBefore))

/-- Ratification heals the contract unless the other side has gone away first. -/
theorem race_of_ratification :
    (⟨true, false, false, true, false, false⟩ : Dealing).bindsPrincipal = true ∧ (⟨true, false, false, true, true, false⟩ : Dealing).bindsPrincipal = false := by decide

/-- An agent who hides his principal binds himself alone, except when he deals with things of the principal: the seller in his own name of another's painting, within his orders, binds the owner, the buyer in
    his own name for another does not. Whether the agent stays bound beside the owner the article does not say. -/
theorem hidden_principal :
    (⟨false, true, false, false, false, true⟩ : Dealing).bindsPrincipal = true ∧ (⟨false, true, false, false, false, false⟩ : Dealing).bindsPrincipal = false := by decide

/-- Whether the agent himself answers to the third person when he acted as an agent. [CC art. 1725] «El mandatario que obre en concepto de tal no es responsable personalmente a la parte con quien contrata, sino cuando se obliga a ello expresamente o traspasa los límites del mandato sin darle
    conocimiento suficiente de sus poderes.» -/
def agentAnswersToThird (boundHimself exceeded showedHisPowers : Bool) : Bool := boundHimself || (exceeded && !showedHisPowers)

/-- Who saw the power and signed all the same has nobody to sue on this ground. -/
theorem third_who_saw_the_power : agentAnswersToThird false true true = false := rfl

/-! ## Between principal and agent -/

/-- Whether the agent is paid when nothing was agreed. [CC art. 1711] «A falta de pacto en contrario, el mandato se supone gratuito. Esto no obstante, si el mandatario tiene por ocupación el desempeño de servicios de la especie a que se refiere el mandato, se presume la obligación de
    retribuirlo.» -/
def paid (agreement : Option Bool) (itIsHisOccupation : Bool) : Bool := agreement.getD itIsHisOccupation

theorem lawyer_and_friend : paid none true = true ∧ paid none false = false := ⟨rfl, rfl⟩

/-- What the principal owes for the work done: advances with interest from the day of each, and harm without fault of the agent; that the deal failed does not matter.
    [CC art. 1728] «Si el mandatario las hubiera anticipado, debe reembolsarlas el mandante, aunque el negocio no haya salido bien, con tal que esté exento de culpa el mandatario. El reembolso comprenderá los intereses de la cantidad anticipada, a contar desde el día en que se hizo la
    anticipación.»
    [CC art. 1729] «Debe también el mandante indemnizar al mandatario de todos los daños y perjuicios que le haya causado el cumplimiento del mandato, sin culpa ni imprudencia del mismo mandatario.»
    `none` if the agent was at fault: the articles then give no claim, and do not say what is left of it. -/
def principalOwes (advanced interest harm : NatCents) (agentAtFault : Bool) : Option NatCents := if agentAtFault then none else some (advanced + interest + harm)

/-- The agent may keep the things of the mandate as a pledge for these sums, not for his fee: [CC art. 1730] «El mandatario podrá retener en prenda las cosas que son objeto del mandato hasta que el mandante realice la indemnización y reembolso de que tratan los dos artículos anteriores.» -/
def mayRetain (reimbursementOwed _feeOwed : NatCents) : Bool := decide (0 < reimbursementOwed)

/-- FINDING: the right to hold back covers expenses and harm, because the article names "the two articles before", and the fee is not in them. This rests on
    the letter; the right of a maker to retain a movable until he is paid (art. 1600) and that of a depositary (art. 1780) cover the pay. -/
theorem fee_gives_no_retention (fee : NatCents) : mayRetain 0 fee = false := rfl

/-- What the agent hands over: everything received, even what the principal was not owed. [CC art. 1720] «Todo mandatario está obligado a dar cuenta de sus operaciones y a abonar al mandante cuanto haya recibido en virtud del mandato, aun cuando lo recibido no se debiera al segundo.» -/
def agentHandsOver (dueToPrincipal notDue : NatCents) : NatCents := dueToPrincipal + notDue

/-- First day of interest that the agent owes. [CC art. 1724] «El mandatario debe intereses de las cantidades que aplicó a usos propios desde el día en que lo hizo, y de las que quede debiendo después de fenecido el mandato, desde que se haya constituido en mora.» -/
def agentInterestFrom (usedForHimself : Option Date) (inDefault : Option Date) : Option Date := usedForHimself <|> inDefault

/-- Liability of the agent. [CC art. 1718] «El mandatario queda obligado por la aceptación a cumplir el mandato, y responde de los daños y perjuicios que, de no ejecutarlo, se ocasionen al mandante. Debe también acabar el negocio que ya estuviese comenzado al morir el mandante, si hubiere
    peligro en la tardanza.»
    [CC art. 1726] «El mandatario es responsable, no solamente del dolo, sino también de la culpa, que deberá estimarse con más o menos rigor por los Tribunales según que el mandato haya sido o no retribuido.»
    [CC art. 1719] «En la ejecución del mandato ha de arreglarse el mandatario a las instrucciones del mandante. A falta de ellas, hará todo lo que, según la naturaleza del negocio, haría un buen padre de familia.» How strict to be is for the court; that a free agent answers too is not. -/
def agentLiable (intentOrFault : Bool) (_paid : Bool) : Bool := intentOrFault

/-- Several agents and several principals. [CC art. 1723] «La responsabilidad de dos o más mandatarios, aunque hayan sido instituidos simultáneamente, no es solidaria si no se ha expresado así.»
    [CC art. 1731] «Si dos o más personas han nombrado un mandatario para un negocio común, le quedan obligadas solidariamente para todos los efectos del mandato.» -/
inductive Side where
  | agents | principals
  deriving DecidableEq, Repr

def jointAndSeveral (s : Side) (expressly commonBusiness : Bool) : Bool :=
  match s with
  | .agents => expressly
  | .principals => expressly || commonBusiness

/-- Silence helps the agents and burdens the principals. -/
theorem silence_is_not_neutral : jointAndSeveral .agents false true = false ∧ jointAndSeveral .principals false true = true := ⟨rfl, rfl⟩

/-! ## Substitutes -/

inductive SubstitutionLeave where
  | forbidden
  /-- Nothing was said. -/
  | silent
  /-- Allowed, without naming whom. -/
  | allowedUnnamed
  | allowedNamed
  deriving DecidableEq, Repr

/-- Whether what the substitute did stands. [CC art. 1721] «El mandatario puede nombrar sustituto si el mandante no se lo ha prohibido; pero responde de la gestión del sustituto: 1.º Cuando no se le dio facultad para nombrarlo. 2.º Cuando se le dio esta facultad, pero sin designar la persona,
    y el nombrado era notoriamente incapaz o insolvente. Lo hecho por el sustituto nombrado contra la prohibición del mandante será nulo.» -/
def SubstitutionLeave.actsValid (l : SubstitutionLeave) : Bool := l != .forbidden

/-- Whether the agent answers for the substitute; then the principal can sue the substitute too:
    [CC art. 1722] «En los casos comprendidos en los dos números del artículo anterior puede además el mandante dirigir su acción contra el sustituto.» -/
def SubstitutionLeave.agentAnswers (l : SubstitutionLeave) (notoriouslyUnfit : Bool) : Bool :=
  match l with
  | .forbidden => true
  | .silent => true
  | .allowedUnnamed => notoriouslyUnfit
  | .allowedNamed => false

/-- A bad choice counts only if the choice was his. -/
theorem named_substitute (u : Bool) : SubstitutionLeave.allowedNamed.agentAnswers u = false ∧ SubstitutionLeave.allowedUnnamed.agentAnswers u = u := ⟨rfl, rfl⟩

/-! ## End -/

inductive EndCause where
  | revocation | resignation
  | deathOrInsolvencyOfPrincipal | deathOrInsolvencyOfAgent
  /-- Support measures for the agent that touch this act. -/
  | supportForAgent
  /-- A guardian with powers of representation (*curatela representativa*) for the principal. -/
  | representativeGuardian
  /-- A new agent for the same business, once the old one knows. -/
  | newAgentMadeKnown
  deriving DecidableEq, Repr

/-- [CC art. 1732] «El mandato se acaba: 1.º Por su revocación. 2.º Por renuncia del mandatario. 3.º Por muerte o por concurso del mandante o del mandatario. 4.º Por el establecimiento en relación al mandatario de medidas de apoyo que incidan en el acto en que deba intervenir en esa condición.
    5.º Por la constitución en favor del mandante de la curatela representativa como medida de apoyo para el ejercicio de su capacidad jurídica, a salvo lo dispuesto en este Código respecto de los mandatos preventivos.»
    [CC art. 1735] «El nombramiento de nuevo mandatario para el mismo negocio produce la revocación del mandato anterior desde el día en que se hizo saber al que lo había recibido, salvo lo dispuesto en el artículo que precede.»
    `none`: a preventive mandate and a guardian, for which the Code has rules of its own. -/
def endsMandate (preventive : Bool) (c : EndCause) : Option Bool := if preventive && c == .representativeGuardian then none else some true

/-- The mandate is personal on both sides: it dies with either, and with the insolvency of either. -/
theorem ends_with_either (p : Bool) :
    endsMandate p .deathOrInsolvencyOfPrincipal = some true ∧ endsMandate p .deathOrInsolvencyOfAgent = some true := by cases p <;> decide

/-- An act of the agent after the mandate ended. -/
structure LateAct where
  agentKnew : Bool
  /-- The third person dealt with him in good faith. -/
  thirdInGoodFaith : Bool
  /-- The mandate was given to deal with certain persons, and this is one of them. -/
  forCertainPersons : Bool
  /-- The end was a revocation. -/
  endedByRevocation : Bool
  /-- He was told of the revocation. -/
  thirdTold : Bool
  deriving DecidableEq, Repr

/-- Whether it still binds the principal (or his heirs) towards the third person.
    [CC art. 1738] «Lo hecho por el mandatario, ignorando la muerte del mandante u otra cualquiera de las causas que hacen cesar el mandato, es válido y surtirá todos sus efectos respecto a los terceros que hayan contratado con él de buena fe.»
    [CC art. 1734] «Cuando el mandato se haya dado para contratar con determinadas personas, su revocación no puede perjudicar a éstas si no se les ha hecho saber.» -/
def LateAct.stands (a : LateAct) : Bool :=
  (!a.agentKnew && a.thirdInGoodFaith) || (a.endedByRevocation && a.forCertainPersons && !a.thirdTold)

/-- FINDING: a revoked agent who knows of it and hides it does not bind the principal towards an innocent third person by art. 1738, which asks that the *agent* be ignorant; the third person is saved only if the power named him and nobody told him. Who revokes does well to take back the paper:
    [CC art. 1733] «El mandante puede revocar el mandato a su voluntad, y compeler al mandatario a la devolución del documento en que conste el mandato.» Protection from other rules, on appearance or on registers, is not in these articles, on whose letter this
    rests. -/
theorem dishonest_agent :
    (⟨true, true, false, true, false⟩ : LateAct).stands = false ∧ (⟨true, true, true, true, false⟩ : LateAct).stands = true ∧ (⟨false, true, false, true, false⟩ : LateAct).stands = true := by decide

/-- Whether the agent who resigns pays the harm. [CC art. 1736] «El mandatario puede renunciar al mandato poniéndolo en conocimiento del mandante. Si éste sufriere perjuicios por la renuncia, deberá indemnizarle de ellos el mandatario, a menos que funde su renuncia en la imposibilidad de
    continuar desempeñando el mandato sin grave detrimento suyo.» He must go on for a while in any case: [CC art. 1737] «El mandatario, aunque renuncie al mandato con justa causa, debe continuar su gestión hasta que el mandante haya podido tomar las disposiciones necesarias para ocurrir a esta
    falta.» His heirs give notice and do what is urgent: [CC art. 1739] «En el caso de morir el mandatario, deberán sus herederos ponerlo en conocimiento del mandante y proveer entre tanto a lo que las circunstancias exijan en interés de éste.» -/
def resignationCosts (harm : NatCents) (graveDetriment : Bool) : NatCents := if graveDetriment then 0 else harm

/-- FINDING: freedom to end is uneven: the agent who leaves pays the harm, while for the principal who revokes "at his will" the title names no compensation, not even when the mandate was paid. -/
theorem leaving_costs_the_agent (h : NatCents) : resignationCosts h false = h ∧ resignationCosts h true = 0 := ⟨rfl, rfl⟩

/-! ## Brokers of real estate -/

/-- Whether someone needs a title or a college to broker the sale and lease of real estate under the law of the State.
    [RDL:2000:4 art. 3] «podrán ser ejercidas libremente sin necesidad de estar en posesión de título alguno ni de pertenencia a ningún Colegio oficial» Some regions keep registers; they are not in this project. -/
def brokerNeedsTitle : Bool := false

/-- An offer made by a broker does not of itself bind the seller: without a power he is one who contracts for another without authority. -/
theorem broker_without_power : (⟨true, false, false, false, false, true⟩ : Dealing).bindsPrincipal = false := by decide

end SpanishLaw.Civil.Mandate
