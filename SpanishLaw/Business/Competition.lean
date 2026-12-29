import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Competition law

Ley 15/2007: forbidden agreements and cartels, abuse of a dominant position, control of concentrations, fines, leniency, limitation, and claims for damages by those who paid too much. European competition law applies besides and is not here.

COVERS L:2007:15 1-9, 36, 38, 61-68, 72-79, 81
COVERS L:2007:15 da-4
COVERS RD:2008:261 1-3
LEFT OUT L:2007:15 3, 4, 6: unfair acts that distort competition; restrictions that come from other public powers; declarations that the prohibition does not apply
LEFT OUT L:2007:15 7: temporary holdings of banks and insurers, acquisition under a public mandate; the notion of control
LEFT OUT L:2007:15 8, 9: concentrations of European dimension sent back to Spain; public offers for listed shares; leave to go ahead before the decision
LEFT OUT L:2007:15 36, 38: periods of the Government and of appeals and interim measures
LEFT OUT L:2007:15 37, 59: suspension and extension of the periods; commitments, which lengthen them
LEFT OUT L:2007:15 10, 57: criteria for assessing a concentration, first phase
LEFT OUT L:2007:15 71: that infringers of the European articles answer too
LEFT OUT L:2007:15 63: turnover of associations
LEFT OUT L:2007:15 75: new facts against a foreign decision; questions to the European court
LEFT OUT L:2007:15 61: members who must pay the fine of an association
LEFT OUT L:2007:15 62: obstruction in detail
LEFT OUT L:2007:15 64: weighing of circumstances
LEFT OUT L:2007:15 67: other cases of periodic penalty payments
LEFT OUT L:2007:15 77, 81: settlements out of court between several infringers
LEFT OUT RD:2008:261 2, 3: that a supplier may keep selected dealers from selling outside the authorized premises; notices of the authority
LEFT OUT L:2007:15 45: rules on collecting fines
LEFT OUT L:2015:39 24: the general rule of silence in other procedures
LEFT OUT L:2007:15 80: claims at several levels of the chain
-/

namespace SpanishLaw.Business.Competition

open SpanishLaw.Core

/-! ## Agreements and abuse -/

/-- How the parties to a conduct stand to each other. -/
inductive Parties where
  | competitors
  /-- Competitors who for the agreement work at different levels of the chain. -/
  | competitorsAtDifferentLevels
  | notCompetitors
  /-- It cannot be told which. -/
  | unclear
  deriving DecidableEq, Repr

/-- Restraints that are never of minor importance, however small the firms. -/
inductive Restraint where
  /-- Prices to third persons, output or sales, markets or customers (rigged bids included), imports or exports. -/
  | priceToOthers | outputOrSales | marketSharing
  /-- Fixed or lowest resale price; a highest or recommended one is `other`. -/
  | resalePrice
  /-- Sales to end users, or supplies between the dealers, in selective distribution; spare parts sold by the maker of components. -/
  | selectiveDistribution | spareParts
  /-- Clause against competing goods, or to buy over 80 % from the supplier; `none`: indefinite. -/
  | nonCompete (months : Option Nat)
  /-- Territory or customers of the buyer; `permitted`: one of the four exceptions, such as active sales into an area reserved to another. -/
  | territoryOrCustomers (permitted : Bool)
  | other
  deriving DecidableEq, Repr

/-- [RD:2008:261 art. 2] «La fijación de los precios de venta de los productos a terceros;» «el reparto de mercados o clientes, incluidas las pujas fraudulentas, o la restricción de las importaciones o las exportaciones.» «la limitación de la producción o las ventas;» -/
def Restraint.barsCompetitors : Restraint → Bool
  | .priceToOthers | .outputOrSales | .marketSharing => true
  | _ => false

/-- [RD:2008:261 art. 2] «El establecimiento de un precio de reventa fijo o mínimo al que haya de ajustarse el comprador;» «el establecimiento de cualquier cláusula de no competencia cuya duración sea indefinida o exceda de cinco años;» «la restricción del territorio en el que el comprador pueda vender los bienes o servicios contractuales, o de los clientes a los que pueda vendérselos, excepto» «más del 80 por ciento del total de sus compras» -/
def Restraint.barsNonCompetitors : Restraint → Bool
  | .resalePrice | .selectiveDistribution | .spareParts => true
  | .nonCompete none => true
  | .nonCompete (some m) => decide (60 < m)
  | .territoryOrCustomers permitted => !permitted
  | _ => false

/-- Whether a restraint takes the conduct out of the notion of minor importance; `none` if it is not known whether they compete and only one of the lists has it. [RD:2008:261 art. 2] «cuando dichos acuerdos contengan cualquiera de las restricciones contempladas en los apartados 1 y 2 de este artículo» -/
def Restraint.excludes (r : Restraint) : Parties → Option Bool
  | .competitors => some r.barsCompetitors
  | .notCompetitors => some r.barsNonCompetitors
  | .competitorsAtDifferentLevels => some (r.barsCompetitors || r.barsNonCompetitors)
  | .unclear => if r.barsCompetitors || r.barsNonCompetitors then none else some false

/-- Shares of the market, in basis points, highest over the markets affected. -/
structure MarketPosition where
  jointShare : BasisPoints
  highestSingleShare : BasisPoints
  /-- Parallel agreements of different suppliers restrict the market together. -/
  cumulativeEffect : Bool
  /-- Part of the market covered by such parallel networks. -/
  coveredByNetworks : BasisPoints
  /-- One of the firms has exclusive rights. -/
  exclusiveRights : Bool
  deriving DecidableEq, Repr

/-- Whether the conduct is of minor importance; no declaration is needed. Above the thresholds it is unassessed, not denied, because the authority can still declare it minor.
    [RD:2008:261 art. 1] «Las conductas entre empresas competidoras, reales o potenciales, cuando su cuota de mercado conjunta no exceda del 10 por ciento en ninguno de los mercados relevantes afectados.» «cuando la cuota de mercado de cada una no exceda del 15 por ciento en ninguno de los mercados relevantes afectados» «se aplicará el porcentaje del 10 por ciento de cada uno» «los porcentajes de cuota de mercado fijados en los apartados anteriores quedarán reducidos al 5 por ciento. No se apreciará la existencia de un efecto acumulativo si menos del 30 por ciento del mercado de referencia está cubierto por redes paralelas de acuerdos.»
    [RD:2008:261 art. 2] «Las conductas desarrolladas por empresas titulares o beneficiarias de derechos exclusivos;» «más del 50 por ciento esté cubierto por redes paralelas de acuerdos verticales cuyas consecuencias sean similares» [RD:2008:261 art. 3] «no sean aptas para afectar de manera significativa a la competencia» -/
def minorImportance (p : Parties) (rs : List Restraint) (m : MarketPosition) : Finding :=
  let limit (l : Nat) : Nat := if m.cumulativeEffect && decide (3000 ≤ m.coveredByNetworks) then 500 else l
  let small := match p with
    | .competitors | .competitorsAtDifferentLevels => decide (m.jointShare ≤ limit 1000)
    | .notCompetitors => decide (m.highestSingleShare ≤ limit 1500)
    | .unclear => decide (m.highestSingleShare ≤ limit 1000)
  if m.exclusiveRights || decide (5000 < m.coveredByNetworks) || rs.any (fun r => decide (r.excludes p = some true)) then .denied
  else if rs.any (fun r => decide (r.excludes p = none)) then .unassessed
  else if small then .established else .unassessed

/-- A small producer who fixes the resale price of his small dealer gains nothing from his size; nor does a clause against competing goods for more than five years. Without them the same contract is of minor importance. -/
theorem resale_price_never_minor :
    let m : MarketPosition := ⟨200, 100, false, 0, false⟩
    minorImportance .notCompetitors [.resalePrice] m = .denied ∧ minorImportance .notCompetitors [.nonCompete (some 72)] m = .denied ∧ minorImportance .notCompetitors [.nonCompete (some 60), .other] m = .established ∧ minorImportance .competitors [.priceToOthers] m = .denied := by decide

/-- An agreement, decision, collective recommendation or concerted or consciously parallel practice. -/
structure Collusion where
  /-- By object, or by actual or possible effect, it prevents, restricts or distorts competition in all or part of the national market. -/
  restricts : Finding
  /-- Follows from a law. -/
  requiredByLaw : Bool
  /-- Of so little weight that it cannot affect competition appreciably, see `minorImportance`. -/
  minor : Finding
  /-- Covered by a European block exemption or one of the Government. -/
  blockExempted : Bool
  /-- Improves production or distribution, or progress. -/
  improves : Finding
  fairShareToConsumers : Finding
  onlyIndispensableRestrictions : Finding
  noEliminationOfCompetition : Finding
  deriving DecidableEq, Repr

private def allMet (fs : List Finding) : Option Bool :=
  if fs.any (· = .denied) then some false else if fs.all (·.isEstablished) then some true else none

/-- The individual exemption: all four conditions. [L:2007:15 art. 1] «La prohibición del apartado 1 no se aplicará a los acuerdos, decisiones, recomendaciones y prácticas que contribuyan a mejorar la producción o la comercialización y distribución de bienes y servicios o a promover el progreso técnico o económico, sin que sea necesaria decisión previa alguna a tal efecto, siempre que» «Permitan a los consumidores o usuarios participar de forma equitativa de sus ventajas.» «No impongan a las empresas interesadas restricciones que no sean indispensables»
    By category: «La prohibición del apartado 1 no se aplicará a los acuerdos, decisiones, o recomendaciones colectivas, o prácticas concertadas o conscientemente paralelas que cumplan las disposiciones establecidas en los Reglamentos Comunitarios»
    «No consientan a las empresas partícipes la posibilidad de eliminar la competencia respecto de una parte sustancial de los productos o servicios contemplados.» -/
def Collusion.exempted (c : Collusion) : Option Bool :=
  if c.blockExempted then some true else allMet [c.improves, c.fairShareToConsumers, c.onlyIndispensableRestrictions, c.noEliminationOfCompetition]

/-- Whether it is forbidden, and then void.
    [L:2007:15 art. 1] «Se prohíbe todo acuerdo, decisión o recomendación colectiva, o práctica concertada o conscientemente paralela, que tenga por objeto, produzca o pueda producir el efecto de impedir, restringir o falsear la competencia en todo o parte del mercado nacional» «Son nulos de pleno derecho los acuerdos, decisiones y recomendaciones que, estando prohibidos en virtud de lo dispuesto en el apartado 1, no estén amparados por las exenciones previstas en la presente Ley.»
    [L:2007:15 art. 4] «Sin perjuicio de la eventual aplicación de las disposiciones comunitarias en materia de defensa de la competencia, las prohibiciones del presente capítulo no se aplicarán a las conductas que resulten de la aplicación de una ley.» [L:2007:15 art. 5] «que, por su escasa importancia, no sean capaces de afectar de manera significativa a la competencia» -/
def Collusion.forbidden (c : Collusion) : Option Bool :=
  if c.requiredByLaw || c.minor.isEstablished || c.exempted = some true || c.restricts = .denied then some false
  else if c.restricts = .established ∧ c.minor = .denied ∧ c.exempted = some false then some true else none

/-- One missing condition is enough to lose the exemption. -/
theorem one_condition_missing (a b d : Finding) : Collusion.forbidden ⟨.established, false, .denied, false, a, .denied, b, d⟩ = some true := by
  cases a <;> cases b <;> cases d <;> decide

/-- What a cartel is: [L:2007:15 art. da-4] «todo acuerdo o práctica concertada entre dos o más competidores cuyo objetivo consista en coordinar su comportamiento competitivo en el mercado o influir en los parámetros de la competencia» A supplier and his dealer, who do not compete, form none. -/
def isCartel (betweenCompetitors aimsAtCoordination : Bool) : Bool := betweenCompetitors && aimsAtCoordination

/-- Abuse needs dominance. The exemption for useful agreements (art. 1.3) does not exist for it, but conduct that follows from a law and conduct of minor importance are free here too, since those rules speak of the whole chapter: [L:2007:15 art. 4] «las prohibiciones del presente capítulo no se aplicarán» [L:2007:15 art. 5] «Las prohibiciones recogidas en los artículos 1 a 3 de la presente Ley no se aplicarán a aquellas conductas que, por su escasa importancia» [L:2007:15 art. 2] «Queda prohibida la explotación abusiva por una o varias empresas de su posición de dominio en todo o en parte del mercado nacional.» «La negativa injustificada a satisfacer las demandas de compra de productos o de prestación de servicios.» -/
def abuseForbidden (dominant abusive minor : Finding) (requiredByLaw : Bool) : Option Bool :=
  if requiredByLaw || minor.isEstablished then some false
  else match allMet [dominant, abusive] with
    | some true => if minor = .denied then some true else none
    | r => r

theorem abuse_examples (a m : Finding) : abuseForbidden .denied a m false = some false ∧ abuseForbidden .established .established .denied false = some true ∧ abuseForbidden .established .established .denied true = some false := by
  cases a <;> cases m <;> decide

/-! ## Concentrations -/

/-- [L:2007:15 art. 7] «cuando tenga lugar un cambio estable del control de la totalidad o parte de una o varias empresas» «La mera redistribución de valores o activos entre empresas de un mismo grupo.» is none. -/
def isConcentration (lastingChangeOfControl withinGroup : Bool) : Bool := lastingChangeOfControl && !withinGroup

structure Merger where
  /-- Share of a relevant market in Spain, or in a geographic market within it, that is acquired or increased, in basis points. -/
  shareReached : BasisPoints
  /-- Highest share of the parties, alone or together, in any market affected. -/
  highestShare : BasisPoints
  /-- Turnover in Spain in the last financial year: of the target, of all parties, and of each party. -/
  targetTurnover : NatCents
  jointTurnover : NatCents
  turnovers : List NatCents
  /-- Of European dimension and not referred to Spain. -/
  europeanDimension : Bool
  deriving DecidableEq, Repr

/-- The test of the market share, with its exemption for small targets. [L:2007:15 art. 8] «una cuota igual o superior al 30 por ciento del mercado relevante» «Quedan exentas del procedimiento de control todas aquéllas concentraciones económicas en las que, aun cumpliendo lo establecido en ésta letra a), el volumen de negocios global en España de la sociedad adquirida o de los activos adquiridos en el último ejercicio contable no supere la cantidad de 10 millones de euros, siempre y
    cuando las partícipes no tengan una cuota individual o conjunta igual o superior al 50 por ciento en cualquiera de los mercados afectados» -/
def Merger.byShare (m : Merger) : Bool := decide (3000 ≤ m.shareReached) && !(decide (m.targetTurnover ≤ euros 10000000) && decide (m.highestShare < 5000))

/-- The test of turnover. [L:2007:15 art. 8] «supere en el último ejercicio contable la cantidad de 240 millones de euros, siempre que al menos dos de los partícipes realicen individualmente en España un volumen de negocios superior a 60 millones de euros» -/
def Merger.byTurnover (m : Merger) : Bool := decide (euros 240000000 < m.jointTurnover) && decide (2 ≤ (m.turnovers.filter fun t => decide (euros 60000000 < t)).length)

/-- Whether it must be notified first and may not be carried out before the authorization.
    [L:2007:15 art. 8] «cuando concurra al menos una de las dos circunstancias siguientes» «no afectan a aquellas concentraciones de dimensión comunitaria» «salvo que la concentración haya sido objeto de una decisión de remisión por la Comisión Europea a España» [L:2007:15 art. 9] «deberán notificarse a la Comisión Nacional de la Competencia previamente a su ejecución» «La concentración económica no podrá ejecutarse hasta que haya recaído y sea ejecutiva la autorización expresa o tácita de la
    Administración en los términos previstos en el artículo 38, salvo en caso de levantamiento de la suspensión.» -/
def Merger.notifiable (m : Merger) : Bool := !m.europeanDimension && (m.byShare || m.byTurnover)

/-- A small target with 35 % is exempt up to 10 million, but not if the parties reach half of the market. -/
theorem small_target :
    Merger.notifiable ⟨3500, 3500, euros 10000000, euros 90000000, [euros 80000000, euros 10000000], false⟩ = false ∧
    Merger.notifiable ⟨3500, 3500, euros 10000001, euros 90000000, [euros 80000000, euros 10000000], false⟩ = true ∧
    Merger.notifiable ⟨5000, 5000, euros 1000000, euros 90000000, [euros 80000000, euros 10000000], false⟩ = true := by decide

/-- A giant that buys firms of 60 million or less each needs no notification for turnover alone. -/
theorem giant_and_small_firm : Merger.byTurnover ⟨0, 0, euros 60000000, euros 5060000000, [euros 5000000000, euros 60000000], false⟩ = false := by decide

/-- The periods in which a notified concentration is decided. -/
inductive Phase where
  | first
  /-- From the day on which it is opened. -/
  | second
  /-- Simple case on the short form, with a confidential draft sent before. -/
  | shortForm
  deriving DecidableEq, Repr

/-- Last day of a period, by administrative terms. [L:2007:15 art. 36] «De un mes en la primera fase» «De tres meses en la segunda fase» «De quince días en el caso de operaciones que cumplan las condiciones para utilizar el formulario abreviado, siempre y cuando se haya dirigido a la Dirección de Competencia, con carácter previo a la notificación, un borrador confidencial» Requests for information stop the clock and commitments lengthen it; that is not counted here. -/
def Phase.ends (h : Phase) (p : Place) (start : Date) : Date :=
  match h with
  | .first => adminExpiry p start (.months 1)
  | .second => adminExpiry p start (.months 3)
  | .shortForm => adminDaysExpiry p start 15

/-- Whether silence authorizes the concentration once the period is over. [L:2007:15 art. 38] «determinará la estimación de la correspondiente solicitud por silencio administrativo, salvo en los casos previstos en los artículos 9.5, 55.5 y 57.2.d)» «determinará la autorización de la concentración por silencio administrativo» The exceptions: [L:2007:15 art. 9] «No se beneficiarán del silencio positivo previsto en el artículo 38 aquellas concentraciones notificadas a requerimiento» [L:2007:15 art. 55] «En caso de que el notificante no cumplimente el requerimiento o lo haga fuera del plazo establecido al efecto, no se beneficiará del silencio positivo previsto en el artículo 38.» and a case sent to the European Commission.
    Art. 38 does not name the fifteen days of the short form. Reading adopted: the general act fills the gap ([L:2007:15 art. 45] «supletoriamente»), and there silence grants a request too: [L:2015:39 art. 24] «legitima al interesado o interesados para entenderla estimada por silencio administrativo»; the exceptions hold as in the first phase. -/
def silenceAuthorizes (notifiedOnlyWhenRequired informationLateOrMissing sentToCommission : Bool) : Bool := !notifiedOnlyWhenRequired && !informationLateOrMissing && !sentToCommission

theorem phase_examples : Phase.first.ends .plain ⟨2026, 3, 3⟩ = ⟨2026, 4, 6⟩ ∧ Phase.second.ends .plain ⟨2026, 3, 2⟩ = ⟨2026, 6, 2⟩ := by decide

/-- Last day of a procedure for a fine; after it the procedure lapses. [L:2007:15 art. 36] «será de veinticuatro meses a contar desde la fecha del acuerdo de incoación del mismo» [L:2007:15 art. 38] «determinará la caducidad del procedimiento» -/
def fineProcedureEnds (p : Place) (opened : Date) : Date := adminExpiry p opened (.months 24)

/-! ## Fines -/

inductive Gravity where
  | light | serious | verySerious
  deriving DecidableEq, Repr

inductive Infringement where
  | collusion | abuse | breachOfDecision
  /-- Merger carried out without notification or before authorization. -/
  | gunJumping
  | obstruction | unfairActsDistortingCompetition
  /-- Notified too late, or not even when required. -/
  | lateNotification
  deriving DecidableEq, Repr

/-- [L:2007:15 art. 62] «Haber presentado a la Comisión Nacional de los Mercados y la Competencia la notificación de la concentración económica fuera de los plazos previstos» «La ejecución de una concentración sujeta a control de acuerdo con lo previsto en esta ley antes de haber sido notificada» «El desarrollo de conductas tipificadas en el artículo 1 de esta ley» «El abuso de posición de dominio tipificado en el artículo 2 de esta ley»
    «Incumplir o contravenir lo establecido en una resolución, acuerdo o compromiso adoptado en aplicación de la presente ley» -/
def Infringement.gravity : Infringement → Gravity
  | .collusion | .abuse | .breachOfDecision => .verySerious
  | .gunJumping | .obstruction | .unfairActsDistortingCompetition => .serious
  | .lateNotification => .light

def Gravity.percent : Gravity → Nat
  | .light => 1 | .serious => 5 | .verySerious => 10

/-- Highest fine by the worldwide turnover of the year before the fine; `none`: no ceiling in the text.
    [L:2007:15 art. 63] «con multa de hasta el 1 por ciento del volumen de negocios total mundial de la empresa infractora en el ejercicio inmediatamente anterior al de la imposición de la multa» «con multa de hasta el 5 por ciento» «con multa de hasta el 10 por ciento» «En caso de que no sea posible delimitar el volumen de negocios a que se refiere el apartado 1» «multa de 100.000 a 500.000 euros» «multa de 500.001 hasta 10 millones de euros» «multa de más de 10 millones de euros» Only
    «deliberadamente o por negligencia» -/
def ceiling (g : Gravity) (turnover : Option NatCents) : Option NatCents :=
  match turnover with
  | some t => some (t * g.percent / 100)
  | none => match g with | .light => some (euros 500000) | .serious => some (euros 10000000) | .verySerious => none

/-- FINDING: whoever has no turnover that can be determined is worse off: the fine for a cartel then begins above 10 million euros and has no upper limit, while with a turnover of 50 million it ends at 5 million. -/
theorem unknown_turnover_has_no_ceiling : ceiling .verySerious none = none ∧ ceiling .verySerious (some (euros 50000000)) = some (euros 5000000) := by decide

/-- Managers and representatives who took part: up to 60,000 euros each. [L:2007:15 art. 63] «se podrá imponer una multa de hasta 60.000 euros a cada uno de sus representantes legales o a las personas que integran los órganos directivos que hayan intervenido en la conducta» «no hubieran asistido a las reuniones o hubieran votado en contra o salvado su voto» Only «cuando el infractor sea una persona jurídica». -/
def managerCeiling (infringerIsLegalPerson tookPart absentOrVotedAgainst : Bool) : NatCents := if infringerIsLegalPerson && tookPart && !absentOrVotedAgainst then euros 60000 else 0

/-- The parent company answers too. [L:2007:15 art. 61] «la actuación de una empresa es también imputable a las empresas o personas que la controlan, excepto cuando su comportamiento económico no venga determinado por alguna de ellas» -/
def parentAnswers (controls determinesConduct : Bool) : Bool := controls && determinesConduct

/-! ## Leniency -/

structure Applicant where
  /-- First to give evidence that allows an inspection, or that proves the cartel, which the authority could not do yet. -/
  firstWithDecisiveEvidence : Bool
  /-- Nobody has been exempted before for the same cartel by giving the evidence for the inspection. -/
  exemptionStillFree : Bool
  cooperates : Bool
  endedParticipation : Bool
  noDestructionOrDisclosure : Bool
  coercedOthers : Bool
  /-- Gives evidence of significant added value. -/
  addedValue : Bool
  /-- Place in the order of those who gave added value: 1 first. -/
  rank : Nat
  deriving DecidableEq, Repr

/-- Full exemption, only for cartels. [L:2007:15 art. 65] «Sin perjuicio de lo establecido en los artículos anteriores, la Comisión Nacional de los Mercados y la Competencia eximirá a una empresa o a una persona física del pago de la multa que hubiera podido imponerle cuando» «Sea la primera en aportar elementos de prueba» «no se haya concedido una exención a una empresa o persona física en virtud de lo establecido en la letra a)» «Poner fin a su participación en la presunta infracción en el momento en que facilite los elementos de prueba a que hace referencia este artículo, excepto en
    aquellos supuestos en los que la Comisión Nacional de los Mercados y la Competencia estime necesario que dicha participación continúe» «No haber adoptado medidas para obligar a otras empresas a participar en la infracción.» `endedParticipation` also holds if the authority wanted it to go on. -/
def Applicant.exempt (a : Applicant) : Bool := a.firstWithDecisiveEvidence && a.exemptionStillFree && a.cooperates && a.endedParticipation && a.noDestructionOrDisclosure && !a.coercedOthers

/-- Lowest and highest reduction in per cent, which the authority may grant. It is for those who come [L:2007:15 art. 66] «sin reunir los requisitos establecidos en el apartado 1 del artículo anterior», that is, who are not the first with the decisive evidence. [L:2007:15 art. 66] «una reducción de entre el 30 y el 50 por ciento» «una reducción de entre el 20 y el 30 por ciento» «una reducción de hasta el 20 por ciento del importe de la multa» «cumplan los requisitos establecidos en las letras a), b) y c) del apartado 2 del artículo anterior» -/
def Applicant.reduction (a : Applicant) : Nat × Nat :=
  if a.exempt then (100, 100)
  else if a.firstWithDecisiveEvidence && a.exemptionStillFree then (0, 0)
  else if a.addedValue && a.cooperates && a.endedParticipation && a.noDestructionOrDisclosure then (if a.rank = 1 then (30, 50) else if a.rank = 2 then (20, 30) else (0, 20))
  else (0, 0)

/-- FINDING: the ringleader should not come first. Who forced others into the cartel cannot be exempted; by the letter the reduction is for those who do not meet paragraph 1 (first with decisive evidence), so the one who does meet it but fails on the coercion gets neither. The same person who brings less and comes later can have half of the fine taken off. The purpose may lead an authority to grant the reduction all the same; the text does not say so. -/
theorem ringleader : Applicant.exempt ⟨true, true, true, true, true, true, true, 1⟩ = false ∧ Applicant.reduction ⟨true, true, true, true, true, true, true, 1⟩ = (0, 0) ∧ Applicant.reduction ⟨false, true, true, true, true, true, true, 1⟩ = (30, 50) := by decide

/-! ## Limitation -/

/-- Last day for the infringement, and for the enforcement of the fine, without interruption. [L:2007:15 art. 68] «Las infracciones muy graves prescribirán a los cuatro años, las graves a los dos años y las leves al año.» «en el caso de infracciones continuadas, desde el que hayan cesado» «Las sanciones impuestas por la comisión de infracciones muy graves prescribirán a los cuatro años» -/
def limitationYears : Gravity → Nat
  | .verySerious => 4 | .serious => 2 | .light => 1
def fineUntil (i : Infringement) (ceased : Date) : Date := civilExpiry ceased (.years (limitationYears i.gravity))

theorem limitation_example : fineUntil .collusion ⟨2022, 5, 1⟩ = ⟨2026, 5, 1⟩ ∧ fineUntil .gunJumping ⟨2022, 5, 1⟩ = ⟨2024, 5, 1⟩ := by decide

/-- Periodic penalty for each day of delay: up to 5 % of the average daily worldwide turnover. `daysOfYear`: length of that financial year. [L:2007:15 art. 67] «multas coercitivas de hasta un 5 por ciento del volumen de negocios total mundial medio diario durante el ejercicio social anterior por cada día de retraso» Reading adopted: the daily average is over all days of the year. A person called to an interview who no longer works for the firm pays «hasta 5.000 euros al día». -/
def dailyPenaltyCeiling (yearlyTurnover : NatCents) (daysOfYear : Nat) : NatCents := yearlyTurnover * 5 / (100 * daysOfYear)

/-! ## Damages -/

/-! These rules on damages were introduced by a decree-law of 2017 and do not reach back, see `claimUntil`. -/

/-- What the claimant gets: actual loss that he has not passed on, loss of profit, and interest; no more. [L:2007:15 art. 72] «dicho resarcimiento comprenderá el derecho a la indemnización por el daño emergente y el lucro cesante, más el pago de los intereses» «El pleno resarcimiento no conllevará una sobrecompensación por medio de indemnizaciones punitivas, múltiples o de otro tipo.» [L:2007:15 art. 78] «se referirá únicamente al sobrecoste efectivamente soportado por el perjudicado, que no haya sido repercutido y le haya
    generado un daño» «La carga de la prueba de que el sobrecoste se repercutió recaerá en el demandado» -/
def damages (paid priceWithoutInfringement passedOnProved lostProfit interest : NatCents) : NatCents := (paid - priceWithoutInfringement - passedOnProved) + lostProfit + interest

/-- A lorry for 100,000 euros that would have cost 90,000: 10,000, and 4,000 if the seller proves that 6,000 went on to the customers. -/
theorem overcharge_example : damages (euros 100000) (euros 90000) 0 0 0 = euros 10000 ∧ damages (euros 100000) (euros 90000) (euros 6000) 0 0 = euros 4000 := by decide

/-- Whether harm is presumed. [L:2007:15 art. 76] «Se presumirá que las infracciones calificadas como cártel causan daños y perjuicios, salvo prueba en contrario.» «La carga de la prueba de los daños y perjuicios sufridos por la infracción del Derecho de la competencia corresponderá a la parte demandante.» If the amount cannot be computed the court may estimate it: «los tribunales estarán facultados para estimar el importe de la reclamación de los daños» -/
def harmPresumed (cartel : Bool) : Bool := cartel

/-- What a final decision proves in court. [L:2007:15 art. 75] «se considerará irrefutable a los efectos de una acción por daños ejercitada ante un órgano jurisdiccional español» «se presumirá, salvo prueba en contrario, la existencia de una infracción del Derecho de la competencia cuando haya sido declarada en una resolución firme de una autoridad de la competencia u órgano jurisdiccional de cualquier otro Estado miembro» -/
inductive ProofValue where
  | irrefutable | presumption | none
  deriving DecidableEq, Repr

def valueOfDecision (final spanish otherMemberState : Bool) : ProofValue := if final && spanish then .irrefutable else if final && otherMemberState then .presumption else .none

/-- The buyer at the end of the chain. [L:2007:15 art. 79] «Se presumirá que el comprador indirecto ha acreditado que se le repercutió el sobrecoste cuando pruebe que» «El demandado ha cometido una infracción del Derecho de la competencia» «La presunción quedará sin efecto si la parte demandada probase que los sobrecostes no se repercutieron, en todo o en parte, en el comprador indirecto.» -/
def passOnToIndirectBuyerPresumed (infringement overchargeForDirectBuyer boughtTheGoods contraryProved : Bool) : Bool := infringement && overchargeForDirectBuyer && boughtTheGoods && !contraryProved

/-- One who infringed with others. -/
structure Infringer where
  exemptedByLeniency : Bool
  /-- Small or medium enterprise with a market share always below 5 %, which joint liability would ruin for good. -/
  smallAndWouldBeRuined : Bool
  ledOrCoerced : Bool
  foundGuiltyBefore : Bool
  deriving DecidableEq, Repr

/-- What the claimant is to him. -/
inductive Claimant where
  /-- Direct or indirect buyer, or supplier, of his. -/
  | ownBuyer | ownSupplier | other
  deriving DecidableEq, Repr

/-- Whether he answers for the whole loss of this claimant. `othersCannotPay`: full compensation cannot be had from the others.
    [L:2007:15 art. 73] «serán solidariamente responsables del pleno resarcimiento de los daños y perjuicios ocasionados por la infracción» «No obstante lo dispuesto en el apartado anterior, y sin perjuicio del derecho al pleno resarcimiento, cuando el infractor fuera una pequeña o mediana empresa» «sólo será responsable ante sus propios compradores directos e indirectos» «La excepción prevista en el apartado 2 no se aplicará cuando» «Ante sus compradores o proveedores directos o indirectos» «ante otras partes perjudicadas solo cuando no se pueda obtener el pleno resarcimiento de
    las demás empresas que estuvieron implicadas en la misma infracción del Derecho de la competencia»
    `none`: a small firm and a claimant who is not its buyer and cannot be paid by the others: the text limits the firm to its own buyers, but «sin perjuicio del derecho al pleno resarcimiento», and does not say which prevails. -/
def Infringer.answersTo (i : Infringer) (c : Claimant) (othersCannotPay : Bool) : Option Bool :=
  if i.exemptedByLeniency then some (decide (c ≠ .other) || othersCannotPay)
  else if i.smallAndWouldBeRuined && !i.ledOrCoerced && !i.foundGuiltyBefore then
    (if c = .ownBuyer then some true else if othersCannotPay then none else some false)
  else some true

/-- The first to confess escapes the fine, not the claims of his own customers. -/
theorem leniency_does_not_stop_claims (i : Infringer) (c : Bool) : i.answersTo .ownBuyer c = some true := by
  unfold Infringer.answersTo; split
  · rfl
  · split <;> rfl

/-- A supplier hurt by a cartel of buyers can turn to the one who confessed, not to the small firm. -/
theorem supplier_of_small_firm : Infringer.answersTo ⟨true, false, false, false⟩ .ownSupplier false = some true ∧ Infringer.answersTo ⟨false, true, false, false⟩ .ownSupplier false = some false := by decide

private def later (a b : Date) : Date := if a ≤ b then b else a

/-- Last day to sue. `known`: day on which he knew, or could reasonably know, the conduct, the harm and the infringer. `investigation`: day on which an authority opened one, and day on which its decision became final or the procedure ended.
    [L:2007:15 art. 74] «prescribirá a los cinco años» «El cómputo del plazo comenzará en el momento en el que hubiera cesado la infracción del Derecho de la competencia y el demandante tenga conocimiento o haya podido razonablemente tener conocimiento de las siguientes circunstancias» «El plazo se interrumpirá si una autoridad de la competencia inicia una investigación o un procedimiento sancionador» «La interrupción terminará un año después de que la resolución adoptada por la autoridad de competencia sea firme o se dé por concluido el procedimiento de cualquier otra forma.» An investigation opened when the claim had already lapsed does not revive it. Talks before a mediator or arbitrator interrupt too, only between those who took part.
    Reading adopted: after an interruption (*se interrumpirá*) the five years run anew. Reading adopted: for an infringement that had ceased by 27 May 2017 the answer is `none`, since the rules [RDL:2017:9 art. dt-1] «no se aplicarán con efecto retroactivo» and the older law is not modelled; the text does not say how conduct on both sides of that day is treated. -/
def claimUntil (ceased known : Date) (investigation : Option (Date × Date)) : Option Date :=
  let start := later ceased known
  let plain := civilExpiry start (.years 5)
  if ceased ≤ ⟨2017, 5, 27⟩ then none
  else some (match investigation with
    | some (opened, ended) => if opened ≤ plain then later plain (civilExpiry (later start (civilExpiry ended (.years 1))) (.years 5)) else plain
    | none => plain)

/-- With a decision that became final on 1 March 2024 the claim lives until 1 March 2030, six years later; an investigation opened in 2027 comes too late. -/
theorem claim_examples :
    claimUntil ⟨2020, 1, 1⟩ ⟨2021, 6, 1⟩ none = some ⟨2026, 6, 1⟩ ∧ claimUntil ⟨2020, 1, 1⟩ ⟨2021, 6, 1⟩ (some (⟨2020, 2, 1⟩, ⟨2024, 3, 1⟩)) = some ⟨2030, 3, 1⟩ ∧
    claimUntil ⟨2020, 1, 1⟩ ⟨2021, 6, 1⟩ (some (⟨2027, 1, 1⟩, ⟨2028, 3, 1⟩)) = some ⟨2026, 6, 1⟩ := by decide

end SpanishLaw.Business.Competition
