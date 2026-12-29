import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Environmental liability, impact assessment, noise

Ley 26/2007, Ley 21/2013 and Ley 37/2003. The lists of activities and projects are in annexes and are an input. The limits of noise are in regulations and ordinances. Waste and contaminated land are in `Waste`.

All three are basic State law, a floor for the whole country; the communities may add stricter rules: [L:2007:26 art. df-1] «Esta ley tiene el carácter de legislación básica de protección del medio ambiente, sin perjuicio de las facultades de las comunidades autónomas de establecer normas adicionales de protección» [L:2013:21 art. df-8] «sin perjuicio de las facultades de las comunidades autónomas de establecer normas adicionales de protección». Certain terms are not basic and bind only the administration of the State: they are marked below. (The Constitutional Court, judgment 53/2017, annulled the basic character of certain paragraphs of the act on assessment; the wording of the final provision is later.)

COVERS L:2007:26 3-5, 9, 13-14, 17, 19, 24, 28, 37-38, 45, da-7, dt-unica, df-1
COVERS L:2013:21 7, 9, 41, 43, 47, 55-56, df-8
COVERS L:2003:37 2, 20, 28-29, da-5
COVERS CC 1553
LEFT OUT L:2007:26 df-1: insurance, treasury and procedural law
LEFT OUT L:2013:21 df-8: the list of paragraphs that are not basic, other titles of competence
LEFT OUT L:2007:26 3: nuclear damage, treaties, public works
LEFT OUT L:2007:26 9: authorities as contracting parties
LEFT OUT L:2007:26 13: how far heirs of the business answer
LEFT OUT L:2007:26 14: orders given after an incident, flaws in projects of the administration
LEFT OUT L:2007:26 17: criteria for the measures
LEFT OUT L:2007:26 45: contents of the decision
LEFT OUT L:2013:21 7: criteria for changes of a project
LEFT OUT L:2013:21 9: public notices
LEFT OUT L:2013:21 41, 47: contents, publication, extension
LEFT OUT L:2013:21 43: extension of the declaration, court proceedings
LEFT OUT L:2013:21 55, 56: rules of the communities, concurrence, reparation
LEFT OUT L:2003:37 2: military activities and noise at the workplace
LEFT OUT L:2003:37 20: licences by reason of public interest
LEFT OUT L:2003:37 28, 29: ordinances, closures
-/

namespace SpanishLaw.Public.Environment

open SpanishLaw.Core

/-! ## Damage to the environment -/

/-- Whether the activity is on the list of annex III, and what the operator did. -/
structure Damage where
  listedActivity : Bool
  fault : Bool
  /-- He failed in his duty to prevent or to avoid further damage. -/
  neglectedPrevention : Bool
  deriving DecidableEq, Repr

/-- Prevention and avoidance bind every operator, without a demand by the authority.
    [L:2007:26 art. 17] «Ante una amenaza inminente de daños medioambientales originada por cualquier actividad económica o profesional, el operador de dicha actividad tiene el deber de adoptar sin demora y sin necesidad de advertencia, de requerimiento o de acto administrativo previo las medidas preventivas apropiadas.» -/
def mustPrevent (_ : Damage) : Bool := true

/-- Repair: without fault for listed activities, with fault for others.
    [L:2007:26 art. 3] «aunque no exista dolo, culpa o negligencia» «Cuando medie dolo, culpa o negligencia, serán exigibles las medidas de prevención, de evitación y de reparación.» «Cuando no medie dolo, culpa o negligencia, serán exigibles las medidas de prevención y de evitación.»
    [L:2007:26 art. 19] «En todo caso, quedan obligados a la adopción de medidas de reparación los operadores que hubieran incumplido los deberes relativos a las medidas de prevención y de evitación de daños.» -/
def mustRepair (d : Damage) : Bool := d.listedActivity || d.fault || d.neglectedPrevention

/-- Cause of a listed activity is presumed when it is apt to do the damage. [L:2007:26 art. 3] «Se presumirá, salvo prueba en contrario, que una actividad económica o profesional de las enumeradas en el anexo III ha causado el daño» «sea apropiada para causarlo» -/
def causePresumed (listed apt disproved : Bool) : Bool := listed && apt && !disproved

/-- Who bears the cost when the operator had to act: also where he is free of the cost he must take the measures first and claim the cost back. The first two help only as the sole cause of the damage; the approval of a project is no order, nor is one given to deal with an incident of his own. A permit does not free a listed operator by itself.
    [L:2007:26 art. 14] «se produjeron exclusivamente por cualquiera de las siguientes causas» «el operador estará obligado, en todo caso, a adoptar y a ejecutar las medidas de prevención, de evitación y de reparación de daños medioambientales»
    [L:2007:26 art. 9] «a sufragar sus costes, cualquiera que sea su cuantía» «no exonerará a los operadores incluidos en el anexo III de responsabilidad medioambiental»
    [L:2007:26 art. 14] «La actuación de un tercero ajeno al ámbito de la organización de la actividad de que se trate e independiente de ella, a pesar de existir medidas de seguridad adecuadas.» «El cumplimiento de una orden o instrucción obligatoria dictada por una autoridad pública competente» «cuando demuestre que no ha incurrido en culpa, dolo o negligencia y que concurre alguna de las siguientes circunstancias» «constituya el objeto expreso y específico de
    una autorización administrativa» «no eran considerados como potencialmente perjudiciales para el medio ambiente con arreglo al estado de los conocimientos científicos y técnicos existentes en aquel momento» -/
structure Excuse where
  thirdPartyDespiteSafety : Bool
  bindingOrder : Bool
  noFaultProved : Bool
  exactlyAuthorisedAndObeyed : Bool
  unknownToScience : Bool
  deriving DecidableEq, Repr

/-- True: the operator pays for the repair. -/
def paysRepair (e : Excuse) : Bool := !(e.thirdPartyDespiteSafety || e.bindingOrder || (e.noFaultProved && (e.exactlyAuthorisedAndObeyed || e.unknownToScience)))

/-- True: he pays for prevention and avoidance; the permit and the state of science do not help there. -/
def paysPrevention (e : Excuse) : Bool := !(e.thirdPartyDespiteSafety || e.bindingOrder)

/-- Whoever is free of the cost of prevention is free of that of repair. -/
theorem prevention_is_stricter (e : Excuse) (h : paysPrevention e = false) : paysRepair e = false := by
  cases e; simp_all [paysPrevention, paysRepair]

/-- After thirty years from the end of the emission the act no longer applies. [L:2007:26 art. 4] «Esta ley no será de aplicación a los daños medioambientales si han transcurrido más de treinta años desde que tuvo lugar la emisión, el suceso o el incidente que los causó» -/
def withinThirtyYears (emissionEnded today : Date) : Bool := decide (today ≤ civilExpiry emissionEnded (.years 30))

/-- And it does not reach back: [L:2007:26 art. dt-unica] «Esta ley no se aplicará a los siguientes daños» «Los causados por una emisión, un suceso o un incidente producido antes del 30 de abril de 2007.» «cuando éstos se deriven de una actividad específica realizada y concluida antes de dicha fecha» `activityEnded`: end of the activity that did the damage, if it has ended. -/
def actReaches (emission : Date) (activityEnded : Option Date) (today : Date) : Bool :=
  let start : Date := ⟨2007, 4, 30⟩
  decide (start ≤ emission) && (match activityEnded with | none => true | some d => decide (start ≤ d)) && withinThirtyYears emission today

/-- Managers and successors in the business answer after the company, the latter within the limits of the tax act; so do liquidators who did not do what was needed. [L:2007:26 art. 13] «Los gestores y administradores de hecho y de derecho de las personas jurídicas cuya conducta haya sido determinante de la responsabilidad de éstas.» «Los que sucedan por cualquier concepto al responsable en la titularidad o en el ejercicio de la actividad causante del daño» -/
inductive Secondary where
  | managerWhoseConductDecided | successorInBusiness | passiveShareholder
  deriving DecidableEq, Repr

def Secondary.answers : Secondary → Bool
  | .passiveShareholder => false
  | _ => true

/-- Financial security, for listed activities; amounts in euros of the possible repair. `otherExemption`: the State and the municipalities, farm and forest use of plant protection products, activities exempted by regulation. From which day each activity needs it is fixed by ministerial orders, not here. [L:2007:26 art. da-7] «Tampoco será de aplicación a las entidades locales»
    [L:2007:26 art. 24] «Los operadores de las actividades incluidas en el anexo III, sin perjuicio de las exenciones previstas en el artículo 28, deberán disponer de una garantía financiera»
    [L:2007:26 art. 28] «por una cantidad inferior a 300.000 euros» «por una cantidad comprendida entre 300.000 y 2.000.000 de euros que acrediten mediante la presentación de certificados» -/
def securityNeeded (listed : Bool) (repair : Nat) (certifiedManagement otherExemption : Bool) : Bool :=
  listed && !otherExemption && !decide (repair < 300000) && !(certifiedManagement && decide (repair ≤ 2000000))

theorem certificate_helps_to_two_million : securityNeeded true 2000000 true false = false ∧ securityNeeded true 2000001 true false = true ∧ securityNeeded true 299999 false false = false := by decide

/-- The act is run by the authority, which decides within six months, or nine. This term binds only the administration of the State; a community may have its own. After it a request counts as refused, and proceedings begun by the authority itself lapse. Private persons get no compensation from this act.
    [L:2007:26 art. df-1] «No son básicos: El plazo fijado en el artículo 45.3» [L:2007:26 art. 5] «Esta Ley no ampara el ejercicio de acciones por lesiones causadas a las personas, a los daños causados a la propiedad privada»
    [L:2007:26 art. 45] «La autoridad competente deberá resolver y notificar en el plazo máximo de seis meses.» «la autoridad podrá ampliar este plazo hasta tres meses adicionales» «se entenderá desestimada la solicitud o se producirá la caducidad del procedimiento iniciado de oficio» -/
def decisionMonths (complex : Bool) : Nat := if complex then 9 else 6

/-- Highest fine in euros. [L:2007:26 art. 38] «Multa de 50.001 hasta 2.000.000 de euros.» «Multa de 10.001 hasta 50.000 euros.» Not to act when it leads to the damage is very serious. [L:2007:26 art. 37] «No adoptar las medidas preventivas o de evitación exigidas por la autoridad competente al operador en aplicación del artículo 17, cuando ello tenga como resultado el daño que se pretendía evitar.» -/
def highestLiabilityFine (verySerious : Bool) : Nat := if verySerious then 2000000 else 50000

/-! ## Impact assessment -/

inductive Assessment where
  | ordinary | simplified | none
  deriving DecidableEq, Repr

/-- [L:2013:21 art. 7] «así como los proyectos que, presentándose fraccionados, alcancen los umbrales del anexo I mediante la acumulación de las magnitudes» «Los proyectos comprendidos en el anexo II.» «Los proyectos no incluidos ni en el anexo I ni el anexo II que puedan afectar de forma apreciable, directa o indirectamente, a Espacios Protegidos Red Natura 2000.» «cuando así lo solicite el promotor»
    «Los proyectos del anexo I que sirven exclusiva o principalmente para desarrollar o ensayar nuevos métodos o productos, siempre que la duración del proyecto no sea superior a dos años.» «que pueda tener efectos adversos significativos sobre el medio ambiente»
    `annexOne`, `annexTwo`: with all the parts of the project added together. `testUpToTwoYears`: a project of annex I to try new methods. `harmfulChange`: change of a project of either annex with considerable adverse effects. Projects of defence and emergency, and those exempted one by one by the government, are not here. -/
def assessment (annexOne annexTwo touchesNatura testUpToTwoYears harmfulChange promoterAsksForOrdinary authorityWantsOrdinary : Bool) : Assessment :=
  if annexOne && !testUpToTwoYears then .ordinary
  else if annexOne || annexTwo || touchesNatura || harmfulChange then (if promoterAsksForOrdinary || authorityWantsOrdinary then .ordinary else .simplified)
  else .none

/-- A permit without the assessment that was due is void.
    [L:2013:21 art. 9] «Carecerán de validez los actos de adopción, aprobación o autorización de los planes, programas y proyectos que, estando incluidos en el ámbito de aplicación de esta ley no se hayan sometido a evaluación ambiental» «La declaración responsable o la comunicación previa relativa a un proyecto carecerá de validez y eficacia a todos los efectos si debiendo haber sido sometido a una evaluación ambiental no lo hubiese sido» -/
def permitValid (a : Assessment) (done : Bool) : Bool := a == .none || done

/-- Whether the assessment can still be made. [L:2013:21 art. 9] «No se realizará la evaluación de impacto ambiental regulada en el título II de los proyectos incluidos en el artículo 7 de esta ley que se encuentren parcial o totalmente ejecutados sin haberse sometido previamente al procedimiento de evaluación de impacto ambiental.» -/
def assessmentStillPossible (worksBegun : Bool) : Bool := !worksBegun

/-- Who builds first cannot heal the fault: the permit without assessment is void, and once the works have begun the assessment is refused. If they did damage, the decision that fines him orders the former state restored or compensation: [L:2013:21 art. 56] «La exigencia al infractor de la reposición a su estado originario de la situación alterada por la infracción.» -/
theorem building_first_cannot_be_healed (a : Assessment) (h : a ≠ .none) : permitValid a false = false ∧ assessmentStillPossible true = false := by cases a <;> simp_all [permitValid, assessmentStillPossible]

/-- The declaration lapses if the works do not begin within four years from publication; two more by extension. The simplified report lapses if there is no permit within four years, with the same extension. The request suspends the term; a lawsuit on the project suspends the term of the declaration until the final judgment. `none`: assessed by a community, since these terms are not basic law and the community may set its own (the Constitutional Court had annulled the basic character of parts of this list in judgment 53/2017; the wording quoted is of 2018).
    [L:2013:21 art. df-8] «No tienen carácter básico y por tanto sólo serán de aplicación a la Administración General del Estado y a sus organismos públicos»
    [L:2013:21 art. 43] «no se hubiera comenzado la ejecución del proyecto o actividad en el plazo de cuatro años» «ampliando su vigencia por dos años adicionales»
    [L:2013:21 art. 47] «no se hubiera procedido a la autorización del proyecto en el plazo máximo de cuatro años desde su publicación»
    [L:2013:21 art. 41] «tendrá la naturaleza de informe preceptivo y determinante» -/
def declarationUntil (assessedByState : Bool) (published : Date) (extended : Bool) : Option Date :=
  if assessedByState then some (published.addYears (if extended then 6 else 4)) else none

theorem four_years : declarationUntil true ⟨2023, 5, 10⟩ false = some ⟨2027, 5, 10⟩ ∧ declarationUntil true ⟨2023, 5, 10⟩ true = some ⟨2029, 5, 10⟩ := by decide

/-- Highest fine in euros for beginning private works without the assessment.
    [L:2013:21 art. 55] «Es infracción muy grave el inicio de la ejecución de un proyecto, incluidos los sujetos a declaración responsable o comunicación previa, sometido a evaluación de impacto ambiental ordinaria sin haber obtenido previamente la correspondiente declaración de impacto ambiental.» «sometido a evaluación de impacto ambiental simplificada sin haber obtenido previamente el informe de impacto ambiental»
    [L:2013:21 art. 56] «multa desde 240.401 hasta 2.404.000 euros» «multa desde 24.001 hasta 240.400 euros» -/
def fineForEarlyWorks : Assessment → Nat
  | .ordinary => 2404000
  | .simplified => 240400
  | .none => 0

/-! ## Noise -/

/-- What the act reaches. [L:2003:37 art. 2] «Las actividades domésticas o los comportamientos de los vecinos, cuando la contaminación acústica producida por aquéllos se mantenga dentro de límites tolerables de conformidad con las ordenanzas municipales y los usos locales.» -/
def neighbourNoiseCovered (withinTolerableLimits : Bool) : Bool := !withinTolerableLimits

/-- A home that does not reach the quality objectives indoors has a hidden defect: the buyer has the actions of the civil code, with their short term.
    [L:2003:37 art. da-5] «se considerará concurrente un supuesto de vicios o defectos ocultos en los inmuebles vendidos determinante de la obligación de saneamiento del vendedor en el caso de que no se cumplan en aquéllos los objetivos de calidad en el espacio interior» -/
def noiseIsHiddenDefect (sold indoorObjectivesMet : Bool) : Bool := sold && !indoorObjectivesMet

/-- The text speaks of property that is sold. For a lease the civil code sends to the same rules of sale on warranty, but whether the presumption on noise goes with them is not said: `none`. [CC art. 1553] «Son aplicables al contrato de arrendamiento las disposiciones sobre saneamiento contenidas en el título de la compraventa.» -/
def noiseIsDefectOfLease (indoorObjectivesMet : Bool) : Option Bool := if indoorObjectivesMet then some false else none

/-- New homes, hospitals and schools in noisy places. [L:2003:37 art. 20] «No podrán concederse nuevas licencias de construcción de edificaciones destinadas a viviendas, usos hospitalarios, educativos o culturales si los índices de inmisión medidos o calculados incumplen los objetivos de calidad acústica» «en las que únicamente se exigirá el cumplimiento de los objetivos de calidad acústica en el espacio interior» -/
def buildingLicence (outdoorMet indoorMet specialZone exceptionalPublicInterest : Bool) : Bool := (outdoorMet && indoorMet) || (indoorMet && (specialZone || exceptionalPublicInterest))

/-- Highest fine in euros under the act; communities and municipalities may have infringements of their own. Not over the limits: another breach of the act. In zones of special protection or special situation every excess is very serious: [L:2003:37 art. 28] «La producción de contaminación acústica por encima de los valores límite establecidos en zonas de protección acústica especial y en zonas de situación acústica especial.» «La superación de los valores límite que sean aplicables, cuando se haya producido un daño o deterioro grave para el medio ambiente o se haya puesto en peligro grave la seguridad o la salud de las personas.»
    [L:2003:37 art. 29] «Multas desde 12.001 euros hasta 300.000 euros.» «Multas desde 601 euros hasta 12.000 euros.» -/
def highestNoiseFine (overLimits specialZone : Bool) (graveDamageOrDanger : Finding) : Option Nat :=
  if !overLimits then some 600 else if specialZone then some 300000 else graveDamageOrDanger.decide 300000 12000

end SpanishLaw.Public.Environment
