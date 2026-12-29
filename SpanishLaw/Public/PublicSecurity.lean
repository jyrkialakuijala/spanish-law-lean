import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Public security: infringements, fines, early payment, prescription

Ley Orgánica 4/2015. The common procedure is in `SanctioningProcedure`; crimes come first and are in the criminal modules.

COVERS LO:2015:4 16, 23, 25, 30, 33, 35-40, 42, 54, da-5
LEFT OUT LO:2015:4 16: taking to the police station, its time and register
LEFT OUT LO:2015:4 23: vehicles that block the road
LEFT OUT LO:2015:4 35, 36, 37: infringements not named here
LEFT OUT LO:2015:4 39: confiscation, closure and suspension of licences
-/

namespace SpanishLaw.Public.PublicSecurity

open SpanishLaw.Core

inductive Class where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Acts that turn up most often. All of them only when they are no crime. -/
inductive Act where
  /-- Drugs taken or held in a public place, even for own use. -/
  | drugsInPublic
  /-- Owner of a bar who tolerates drugs or does nothing. -/
  | toleratedDrugsInPremises
  | disobedienceOrRefusalToIdentify
  | disrespectToOfficer
  /-- Meeting in the street without notice, against its organisers. -/
  | meetingWithoutNotice
  /-- The same at the sites of basic services, with risk to life. -/
  | meetingAtBasicServicesWithRisk
  | occupationAgainstOwner
  | unlicensedStreetTrading
  | graffitiOnPublicOrStreetProperty
  | drinkingThatGravelyDisturbs
  | carryingForbiddenWeapon
  /-- Use of images or data of officers that can endanger them, with regard to the right to information. -/
  | imagesThatEndangerOfficers
  | missingCompulsoryRegister
  | dangerousAnimalLoose
  | thirdLossOfIdentityCardInYear
  | sexualServicesNearMinors
  deriving DecidableEq, Repr

/-- The Constitutional Court (judgments 172/2020 and 13/2021) annulled in paragraph 36.23 the words that made any use of images without leave an infringement, and upheld 36.22, the rest of 36.23, 37.3 and 37.7 only as it reads them; the grounds are not in the text here, so whether an act falls under these paragraphs has to be checked against the judgments (`readByCourt`). `gravity` only says in which list an act stands.
    [LO:2015:4 art. 36] «El consumo o la tenencia ilícitos de drogas tóxicas, estupefacientes o sustancias psicotrópicas, aunque no estuvieran destinadas al tráfico, en lugares, vías, establecimientos públicos o transportes colectivos» «La tolerancia del consumo ilegal o el tráfico de drogas tóxicas» «así como la negativa a identificarse a requerimiento de la autoridad o de sus agentes» «Portar, exhibir o usar armas prohibidas» «imágenes o datos personales o profesionales de autoridades o miembros de las Fuerzas y Cuerpos de Seguridad que pueda poner en peligro la seguridad personal o familiar de los agentes» «La carencia de los registros previstos en esta Ley» «La solicitud o aceptación por el demandante de servicios sexuales retribuidos en zonas de tránsito público en las proximidades de lugares destinados a su uso por menores»
    [LO:2015:4 art. 37] «La celebración de reuniones en lugares de tránsito público o de manifestaciones, incumpliendo lo preceptuado» «Las faltas de respeto y consideración cuyo destinatario sea un miembro de las Fuerzas y Cuerpos de Seguridad en el ejercicio de sus funciones» «La ocupación de cualquier inmueble, vivienda o edificio ajenos, o la permanencia en ellos, en ambos casos contra la voluntad de su propietario, arrendatario o titular de otro derecho sobre el mismo, cuando no sean constitutivas de infracción penal.» «la ocupación de la vía pública para la venta ambulante no autorizada» «Los daños o el deslucimiento de bienes muebles o inmuebles de uso o servicio público» «Dejar sueltos o en condiciones de causar daños animales feroces o dañinos» «la tercera y posteriores pérdidas o extravíos en el plazo de un año» «cuando perturbe gravemente la tranquilidad ciudadana»
    [LO:2015:4 art. 35] «se haya generado un riesgo para la vida o la integridad física de las personas» -/
def Act.gravity : Act → Class
  | .meetingAtBasicServicesWithRisk => .verySerious
  | .drugsInPublic | .toleratedDrugsInPremises | .disobedienceOrRefusalToIdentify | .carryingForbiddenWeapon
  | .imagesThatEndangerOfficers | .missingCompulsoryRegister | .sexualServicesNearMinors => .serious
  | _ => .minor

/-- Paragraphs that stand only as the Constitutional Court reads them: 36.23, and 37.7 on the occupation of property and of the public way. -/
def Act.readByCourt : Act → Bool
  | .imagesThatEndangerOfficers | .occupationAgainstOwner | .unlicensedStreetTrading => true
  | _ => false

/-- The class of the infringement, when the text alone settles it. -/
def Act.infringement (a : Act) : Option Class := if a.readByCourt then none else some a.gravity

theorem filming_police_not_settled : Act.infringement .imagesThatEndangerOfficers = none ∧ Act.infringement .drugsInPublic = some .serious := by decide

/-! ## The fine -/

inductive Degree where
  | low | middle | high
  deriving DecidableEq, Repr

/-- The least and the most, in cents. [LO:2015:4 art. 39] «Las infracciones muy graves se sancionarán con multa de 30.001 a 600.000 euros; las graves, con multa de 601 a 30.000 euros, y las leves, con multa de 100 a 600 euros.» «el grado mínimo comprenderá la multa de 30.001 a 220.000 euros; el grado medio, de 220.001 a 410.000 euros, y el grado máximo, de 410.001 a 600.000 euros» «el grado mínimo comprenderá la multa de 601 a 10.400; el grado medio, de 10.401 a 20.200 euros, y el grado máximo, de 20.201 a 30.000 euros» -/
def range : Class → Degree → Nat × Nat
  | .minor, _ => (10000, 60000)
  | .serious, .low => (60100, 1040000)
  | .serious, .middle => (1040100, 2020000)
  | .serious, .high => (2020100, 3000000)
  | .verySerious, .low => (3000100, 22000000)
  | .verySerious, .middle => (22000100, 41000000)
  | .verySerious, .high => (41000100, 60000000)

/-- Which degree, for serious and very serious ones; minor fines have none. The rule is the lowest; the highest needs special gravity and reasons. `violence`: also threats; `minorsUsed`: also disabled or vulnerable persons.
    [LO:2015:4 art. 33] «La comisión de una infracción determinará la imposición de la multa correspondiente en grado mínimo.» «La reincidencia, por la comisión en el término de dos años de más de una infracción de la misma naturaleza, cuando así haya sido declarado por resolución firme en vía administrativa.» «La realización de los hechos interviniendo violencia, amenaza o intimidación.» «usando cualquier tipo de prenda u objeto que cubra el rostro» «Que en la comisión de la infracción se utilice a menores de edad» «sólo se sancionarán con multa en grado máximo cuando los hechos revistan especial gravedad» -/
def degree (repeated violence faceCovered minorsUsed specialGravityReasoned : Bool) : Degree :=
  if specialGravityReasoned then .high
  else if repeated || violence || faceCovered || minorsUsed then .middle
  else .low

/-- Is this fine within the law? A sum above the lowest degree without a circumstance is not. -/
def fineLawful (c : Class) (g : Degree) (cents : Nat) : Bool := decide ((range c g).1 ≤ cents) && decide (cents ≤ (range c g).2)

theorem first_offence_ceiling (n : Nat) (h : 1040000 < n) : fineLawful .serious (degree false false false false false) n = false := by
  simp [fineLawful, degree, range]; omega

/-- Under fourteen no fine; the parents answer for the damage of a minor under eighteen. For the fine the act names only the author: [LO:2015:4 art. 30] «recaerá directamente en el autor del hecho en que consista la infracción»
    [LO:2015:4 art. 30] «Estarán exentos de responsabilidad por las infracciones cometidas los menores de catorce años.» [LO:2015:4 art. 42] «un menor de dieciocho años no emancipado» «responderán, solidariamente con él, de los daños y perjuicios ocasionados sus padres, tutores, curadores, acogedores o guardadores legales o de hecho» «La responsabilidad civil derivada de una infracción será siempre solidaria entre todos los causantes del daño.» -/
def fineable (age : Nat) : Bool := decide (14 ≤ age)
def parentsAnswerForDamage (age : Nat) (emancipated : Bool) : Bool := decide (age < 18) && !emancipated

theorem thirteen : fineable 13 = false ∧ parentsAnswerForDamage 13 false = true := by decide

/-- The fine for drugs of a minor can be stayed for treatment. The act gives adults no such way. Whoever leaves the treatment pays.
    [LO:2015:4 art. da-5] «Las multas que se impongan a los menores de edad por la comisión de infracciones en materia de consumo o tenencia ilícitos de drogas tóxicas, estupefacientes o sustancias psicotrópicas podrán suspenderse siempre que» «accedan a someterse a tratamiento o rehabilitación, si lo precisan, o a actividades de reeducación» -/
def mayStay (act : Act) (age : Nat) (acceptsTreatment : Bool) : Bool := act == .drugsInPublic && decide (age < 18) && acceptsTreatment

/-! ## Early payment, prescription -/

/-- Half, when paid within fifteen days of the notice that opens the procedure; the payer gives up his defence and can only go to court. Not for very serious ones.
    [LO:2015:4 art. 54] «el interesado dispondrá de un plazo de quince días para realizar el pago voluntario con reducción de la sanción de multa» «no será de aplicación a las infracciones muy graves» «La reducción del 50 por ciento del importe de la sanción de multa.» «La renuncia a formular alegaciones.» «siendo recurrible la sanción únicamente ante el orden jurisdiccional contencioso-administrativo» -/
def payable (p : Place) (c : Class) (fine : Nat) (notified paid : Date) : Nat :=
  if c != .verySerious && decide (paid ≤ adminDaysExpiry p notified 15) then fine / 2 else fine

/-- A fine of 601 euros notified on Monday 1 June 2026: 300.50 until 22 June. -/
theorem early_payment :
    payable .plain .serious 60100 ⟨2026, 6, 1⟩ ⟨2026, 6, 22⟩ = 30050 ∧ payable .plain .serious 60100 ⟨2026, 6, 1⟩ ⟨2026, 6, 23⟩ = 60100 := by decide

theorem never_more (p : Place) (c : Class) (f : Nat) (n d : Date) : payable p c f n d ≤ f := by
  unfold payable; split <;> omega

/-- The infringement. [LO:2015:4 art. 38] «prescribirán a los seis meses, al año o a los dos años de haberse cometido, según sean leves, graves o muy graves, respectivamente» «se computarán desde el día en que se haya cometido la infracción» «por cualquier actuación administrativa de la que tenga conocimiento formal el interesado» «No obstante, en los casos de infracciones continuadas y de infracciones de efectos permanentes, los plazos se computarán, respectivamente, desde el día en que se realizó la última infracción y desde que se eliminó la situación ilícita.» That day is `start`; after an interruption it is the day on which the time runs again: «si el procedimiento estuviera paralizado más de un mes por causa no imputable al presunto responsable» -/
def infringementLapsed (c : Class) (start today : Date) : Bool :=
  decide ((match c with | .minor => start.addMonths 6 | .serious => start.addYears 1 | .verySerious => start.addYears 2) ≤ today)

/-- The fine itself. [LO:2015:4 art. 40] «Las sanciones impuestas por infracciones muy graves prescribirán a los tres años, las impuestas por infracciones graves, a los dos años, y las impuestas por infracciones leves al año, computados desde el día siguiente a aquel en que adquiera firmeza» -/
def fineLapsed (c : Class) (final today : Date) : Bool :=
  decide ((match c with | .minor => final.addYears 1 | .serious => final.addYears 2 | .verySerious => final.addYears 3) < today)

theorem lapse_example : infringementLapsed .minor ⟨2026, 1, 10⟩ ⟨2026, 7, 9⟩ = false ∧ infringementLapsed .minor ⟨2026, 1, 10⟩ ⟨2026, 7, 10⟩ = true := by decide

/-! ## Identification, meetings, registers -/

/-- When an officer may ask for the name. [LO:2015:4 art. 16] «Cuando existan indicios de que han podido participar en la comisión de una infracción.» «se considere razonablemente necesario que acrediten su identidad para prevenir la comisión de un delito» -/
def mayAskIdentity (signsOfInfringement neededToPreventCrime : Bool) : Bool := signsOfInfringement || neededToPreventCrime

/-- Dispersal is the last resort and needs a warning, unless there are weapons or dangerous objects. [LO:2015:4 art. 23] «La disolución de reuniones y manifestaciones constituirá el último recurso.» «deberán avisar de tales medidas a las personas afectadas» «En caso de que se produzca una alteración de la seguridad ciudadana con armas, artefactos explosivos u objetos contundentes o de cualquier otro modo peligrosos» «sin necesidad de previo aviso» -/
def dispersalLawful (groundInAct milderMeansLeft warned dangerousObjects : Bool) : Bool := groundInAct && !milderMeansLeft && (warned || dangerousObjects)

/-- Trades that must keep a register of customers, in the terms of their own rules.
    [LO:2015:4 art. 25] «como las de hospedaje, transporte de personas, acceso comercial a servicios telefónicos o telemáticos de uso público mediante establecimientos abiertos al público, comercio o reparación de objetos usados, alquiler o desguace de vehículos de motor, compraventa de joyas y metales» «quedarán sujetas a las obligaciones de registro documental e información en los términos que establezcan las disposiciones aplicables» -/
inductive Trade where
  | lodging | passengerTransport | publicPhoneOrInternetShop | usedGoods | carRentalOrScrapping | jewelleryMetalsOrArt
  | scrapWholesale | securityLocksmith | dangerousChemicals
  /-- None of those named; the list of the act is open. -/
  | otherTrade
  deriving DecidableEq, Repr

def Trade.mustRegister : Trade → Option Bool
  | .otherTrade => none
  | _ => some true

inductive RegisterFault where
  | noRegister | mistakesOfWeight | communicationOmitted
  deriving DecidableEq, Repr

/-- No register at all is serious; mistakes that matter for public security are minor. The classes whose words cover the fault. (The readings of the Constitutional Court in 172/2020 and 13/2021 are about other paragraphs of these two articles.)
    [LO:2015:4 art. 36] «La carencia de los registros previstos en esta Ley para las actividades con trascendencia para la seguridad ciudadana o la omisión de comunicaciones obligatorias.»
    [LO:2015:4 art. 37] «Las irregularidades en la cumplimentación de los registros previstos en esta Ley con trascendencia para la seguridad ciudadana, incluyendo la alegación de datos o circunstancias falsos o la omisión de comunicaciones obligatorias dentro de los plazos establecidos» -/
def RegisterFault.classes : RegisterFault → List Class
  | .noRegister => [.serious]
  | .mistakesOfWeight => [.minor]
  | .communicationOmitted => [.minor, .serious]

/-- FINDING: a hotel that does not send a compulsory communication in time falls under both lists: up to 600 euros by article 37, from 601 to 30,000 by article 36, and the act does not say where late ends and omitted begins. -/
theorem omitted_communication_twice :
    RegisterFault.classes .communicationOmitted = [.minor, .serious] ∧ (range .minor .low).2 < (range .serious .low).1 := by decide

end SpanishLaw.Public.PublicSecurity
