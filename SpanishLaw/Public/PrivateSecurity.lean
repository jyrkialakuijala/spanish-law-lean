import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Private security: guards, alarms, cameras, detectives

Ley 5/2014 and Real Decreto 2364/1994. Cameras at work and personal data: `DataProtection`. The contract is one of services between the parties; here is what it may contain and who may perform it.

COVERS L:2014:5 5-10, 18, 25, 26-28, 32, 37-42, 47-50, 56, 59, 61, 63
COVERS RD:1994:2364 20, 43, 46, 50
LEFT OUT L:2014:5 5, 27: police forces, office that issues the licence
LEFT OUT L:2014:5 6: other activities outside the act
LEFT OUT L:2014:5 7: gathering of public information
LEFT OUT L:2014:5 25: registers and duties to the police
LEFT OUT L:2014:5 28: officials, persons qualified in other member states
LEFT OUT L:2014:5 32: arrest, guards of explosives
LEFT OUT L:2014:5 38, 39: rural guards, uniforms
LEFT OUT L:2014:5 40: services with firearms
LEFT OUT L:2014:5 41: perimeter of prisons and public buildings, guards beside the police
LEFT OUT L:2014:5 42: rules on data
LEFT OUT L:2014:5 47: monitoring of information systems
LEFT OUT L:2014:5 49: blocking of data
LEFT OUT L:2014:5 59, 61: other infringements and sanctions
LEFT OUT RD:1994:2364 20: contracts with administrations not yet signed, forms
LEFT OUT RD:1994:2364 50: systems without a central
-/

namespace SpanishLaw.Public.PrivateSecurity

open SpanishLaw.Core

/-! ## Who may do what -/

inductive Service where
  | guarding | bodyguard | valuablesTransport | alarmCentral
  /-- Alarm or camera system joined to a central or a control room. -/
  | installConnected
  /-- The same not joined to anything. -/
  | installUnconnected
  /-- Fire, technical or assistance alarm joined to a central. -/
  | connectFireOrTechnicalAlarm
  /-- Porter, reception, check of tickets, opening of doors. `accessory`: only beside services of private security, not the main object. -/
  | porter (accessory : Bool)
  | investigation
  /-- Gate cameras to see the state of the building or of a car park. -/
  | technicalCameras
  deriving DecidableEq, Repr

inductive Provider where
  | securityFirm | detectiveOffice | ordinaryFirm
  deriving DecidableEq, Repr

/-- [L:2014:5 art. 5] «únicamente podrán prestarse por empresas de seguridad privada» «Los despachos de detectives podrán prestar, con carácter exclusivo y excluyente, servicios sobre la actividad a la que se refiere el párrafo h) del apartado anterior.»
    [L:2014:5 art. 10] «Las empresas de seguridad no podrán realizar los servicios de investigación privada propios de los despachos de detectives privados, y éstos no podrán prestar servicios propios de las empresas de seguridad privada.» «La prestación o publicidad de servicios de seguridad privada por parte de personas, físicas o jurídicas, carentes de la correspondiente autorización o sin haber presentado declaración responsable.»
    [L:2014:5 art. 6] «siempre que no estén conectados a centrales de alarma o centros de control o de videovigilancia» «por porteros, conserjes y demás personal auxiliar análogo» [L:2014:5 art. 42] «Estas funciones podrán realizarse por personal distinto del de seguridad privada.»
    A security firm may supply porters only along with its own services: [L:2014:5 art. 6] «siempre con carácter complementario o accesorio de las funciones de seguridad privada que se realicen y sin que en ningún caso constituyan el objeto principal del servicio que se preste» «La conexión a centrales receptoras de alarmas de sistemas de prevención o protección contra incendios o de alarmas de tipo técnico o asistencial»
    `alarmCentral` is the service to others; an entity may with leave run a central for its own buildings: [L:2014:5 art. 5] «podrán constituir, previa autorización del Ministerio del Interior o del órgano autonómico competente, centrales receptoras de alarmas de uso propio» -/
def Service.allowed : Service → Provider → Bool
  | .investigation, .detectiveOffice => true
  | .investigation, _ => false
  | .porter accessory, .securityFirm => accessory
  | .installUnconnected, p | .connectFireOrTechnicalAlarm, p | .porter _, p | .technicalCameras, p => p != .detectiveOffice
  | _, .securityFirm => true
  | _, _ => false

/-- No firm can offer both guards and investigations. -/
theorem guard_and_detective_apart (p : Provider) : (Service.allowed .guarding p && Service.allowed .investigation p) = false := by cases p <;> rfl

/-- Authorisation, or for a firm that only installs connected systems a declaration. [L:2014:5 art. 18] «deberán obtener autorización administrativa» «se suplirá por una declaración responsable cuando pretendan dedicarse exclusivamente a la actividad de seguridad privada contemplada en el artículo 5.1.f)» -/
def firmMayStart (onlyInstallation authorised declared : Bool) : Bool := authorised || (onlyInstallation && declared)

/-- A porter may ask for a ticket and open the door; he may not search, hold, carry means of defence or look like a guard.
    [L:2014:5 art. 6] «en ningún caso podrá ejercer función alguna de las reservadas al personal de seguridad privada, ni portar ni usar armas ni medios de defensa, ni utilizar distintivos, uniformes o medios que puedan confundirse con los previstos para dicho personal» [L:2014:5 art. 32] «Efectuar controles de identidad, de objetos personales, paquetería, mercancías o vehículos» «sin que, en ningún caso, puedan retener la documentación personal, pero sí impedir el acceso a dichos inmuebles o propiedades» -/
inductive Task where
  | checkTickets | openDoors | giveInformation
  | searchBags | patrolAgainstTheft | respondToAlarm
  | keepIdentityCard | interrogate
  deriving DecidableEq, Repr

/-- The act forbids the guard to keep the card or to interrogate the person he has held; for a porter it says nothing on these two in so many words (`none`). [L:2014:5 art. 32] «No podrán proceder al interrogatorio de aquéllos» -/
def Task.allowed (licensedGuard : Bool) : Task → Option Bool
  | .checkTickets | .openDoors | .giveInformation => some true
  | .searchBags | .patrolAgainstTheft | .respondToAlarm => some licensedGuard
  | .keepIdentityCard | .interrogate => if licensedGuard then some false else none

/-- Even a licensed guard may not keep a visitor's identity card; he may only refuse entry. -/
theorem card_never_kept : Task.allowed true .keepIdentityCard = some false := rfl

inductive Watcher where
  | ownerHimself | ordinaryEmployee | guardSentByFirm
  /-- Licensed *guarda rural* hired directly for a farm, a hunting estate or a protected fishing zone. -/
  | ruralGuardHiredDirectly
  /-- Licensed *vigilante* on the payroll of the owner. -/
  | guardHiredDirectly
  deriving DecidableEq, Repr

/-- The owner's own watch over what is his is free, also over his shop; a business may not use its employees for guard duty, and even a licensed guard works only within a security firm.
    [L:2014:5 art. 7] «No están sujetas a esta ley las actuaciones de autoprotección» «en ningún caso utilizarán a sus empleados para el desarrollo de las funciones previstas en la presente ley, reservadas a las empresas y el personal de seguridad privada»
    [L:2014:5 art. 38] «desempeñarán sus funciones profesionales integrados en las empresas de seguridad que les tengan contratados» «Los guardas rurales podrán desarrollar sus funciones sin necesidad de constituir o estar integrados en empresas de seguridad» -/
def Watcher.mayWatch : Watcher → Bool
  | .ownerHimself | .guardSentByFirm | .ruralGuardHiredDirectly => true
  | .ordinaryEmployee | .guardHiredDirectly => false

/-! ## Personal licence -/

structure Candidate where
  /-- Of the Union or the European Economic Area, or of a state with a treaty of reciprocity. -/
  nationalityAccepted : Bool
  adult : Bool
  fitAndTrained : Bool
  recordOfIntentionalCrime : Bool
  dismissedFromForcesWithinTwoYears : Bool
  condemnedForPrivacyWithinFiveYears : Bool
  seriousSanctionWithinTwoYears : Bool
  verySeriousSanctionWithinFourYears : Bool
  deriving DecidableEq, Repr

/-- [L:2014:5 art. 26] «Únicamente puede ejercer funciones de seguridad privada el personal de seguridad privada» [L:2014:5 art. 27] «habrá de obtener previamente la correspondiente habilitación del Ministerio del Interior»
    [L:2014:5 art. 28] «Tener la nacionalidad de alguno de los Estados miembros de la Unión Europea o de un Estado parte en el Acuerdo sobre el Espacio Económico Europeo, o ser nacional de un tercer Estado que tenga suscrito con España un convenio internacional en el que cada parte reconozca el acceso al ejercicio de estas actividades a los nacionales de la otra.» «Carecer de antecedentes penales por delitos dolosos.» «No haber sido sancionado en los dos o cuatro años anteriores por infracción grave o muy grave, respectivamente» «en los cinco años anteriores a la solicitud» «La pérdida de alguno de los requisitos establecidos en este artículo producirá la extinción de la habilitación» -/
def Candidate.licensable (c : Candidate) : Bool :=
  c.nationalityAccepted && c.adult && c.fitAndTrained && !c.recordOfIntentionalCrime && !c.dismissedFromForcesWithinTwoYears
    && !c.condemnedForPrivacyWithinFiveYears && !c.seriousSanctionWithinTwoYears && !c.verySeriousSanctionWithinFourYears

/-- A permit of residence and work does not make up for the nationality. -/
theorem nationality_needed (c : Candidate) (h : c.nationalityAccepted = false) : c.licensable = false := by simp [Candidate.licensable, h]

/-! ## The contract -/

inductive GuardedPlace where
  | insidePropertyOrRound | goodsOrMachinesInStreet | cashMachine | meansOfTransport
  /-- *Polígonos industriales*, *urbanizaciones*, commercial and leisure parks, open grounds, with their ways of common use. -/
  | estateOrPark
  | eventInPublicSpace
  deriving DecidableEq, Repr

/-- [L:2014:5 art. 41] «podrán prestarse fuera de estos espacios sin necesidad de autorización previa, incluso en vías o espacios públicos o de uso común, en los siguientes supuestos» «La vigilancia en polígonos industriales y urbanizaciones delimitados, incluidas sus vías o espacios de uso común.» «La vigilancia en acontecimientos culturales, deportivos o cualquier otro evento de relevancia social que se desarrolle en vías o espacios públicos o de uso común» -/
def GuardedPlace.needsLeave : GuardedPlace → Bool
  | .estateOrPark | .eventInPublicSpace => true
  | _ => false

structure Agreement where
  /-- Before the start; in an urgent case within 72 hours of it. -/
  written : Bool
  /-- Communicated to the ministry or the community. -/
  communicated : Date
  start : Date
  service : Service
  provider : Provider
  /-- Robbery, fire, breakdown and the like that could not be foreseen. -/
  urgent : Bool
  /-- Leave obtained, or none needed (`GuardedPlace.needsLeave`). -/
  leaveInOrder : Bool
  deriving Repr

/-- Must the contract be reported? Every contract of a service reserved to security firms or detectives; not one of porters or of a set joined to no central. [L:2014:5 art. 9] «los contratos de prestación de los distintos servicios de seguridad privada» -/
def Service.reported : Service → Bool
  | .installUnconnected | .connectFireOrTechnicalAlarm | .porter _ | .technicalCameras => false
  | _ => true

/-- In writing and communicated before the start; security firms by the decree three days ahead, counted here as working days, unless the matter is urgent. Changes of the contract are communicated in the same way. The act does not say that an oral contract is void: the breach is one of public law.
    [L:2014:5 art. 9] «No podrá prestarse ningún tipo de servicio de seguridad privada que no haya sido previamente contratado y, en su caso, autorizado.» «deberán, en todo caso, formalizarse por escrito y comunicarse su celebración al Ministerio del Interior o, en su caso, al órgano autonómico competente con antelación a la iniciación de los mismos»
    [RD:1994:2364 art. 20] «Las empresas de seguridad comunicarán con una antelación mínima de tres días, de forma individualizada para cada servicio, la iniciación del mismo» «Las modificaciones de los contratos se comunicarán, en la misma forma y plazos indicados» «se comunicarán por el procedimiento más rápido disponible, antes de comenzar la prestación de los servicios» «quedando obligada la empresa a formalizar el contrato dentro de las setenta y dos horas siguientes a la iniciación del servicio» -/
def Agreement.lawful (p : Place) (a : Agreement) : Bool :=
  a.service.allowed a.provider
    && (!a.service.reported || (a.written && a.leaveInOrder
      && decide ((if a.urgent || a.provider == .detectiveOffice then a.communicated else adminDaysExpiry p a.communicated 3) ≤ a.start)))

/-- Signed and communicated on Thursday 4 June 2026, start on Monday 8: too early by one working day; not so after a burglary. -/
theorem three_working_days :
    Agreement.lawful .plain ⟨true, ⟨2026, 6, 4⟩, ⟨2026, 6, 8⟩, .guarding, .securityFirm, false, true⟩ = false
    ∧ Agreement.lawful .plain ⟨true, ⟨2026, 6, 4⟩, ⟨2026, 6, 9⟩, .guarding, .securityFirm, false, true⟩ = true
    ∧ Agreement.lawful .plain ⟨true, ⟨2026, 6, 4⟩, ⟨2026, 6, 4⟩, .guarding, .securityFirm, true, true⟩ = true := by decide

/-- Clauses no contract may contain. [L:2014:5 art. 8] «No podrán intervenir ni interferir, mientras estén ejerciendo los servicios y funciones que les son propios, en la celebración de reuniones y manifestaciones, ni en el desarrollo de conflictos políticos o laborales.» «No podrán ejercer ningún tipo de control sobre opiniones políticas, sindicales o religiosas» «Tendrán prohibido comunicar a terceros, salvo a las autoridades judiciales y policiales para el ejercicio de sus respectivas funciones, cualquier información que conozcan en el desarrollo de sus servicios» -/
inductive ServiceTerm where
  | interfereInStrike | reportOpinionsOfStaff | passClientDataToThirdParty | reportThefts
  deriving DecidableEq, Repr

def ServiceTerm.allowed : ServiceTerm → Bool
  | .reportThefts => true
  | _ => false

/-! ## Alarms -/

/-- Contract for a system joined to a central: upkeep with a review every quarter and never more than four months apart; yearly and at most fourteen months when the central can check each part. The customer may take the upkeep on himself, if he has qualified staff, or give it to another firm. The same holds where the system is compulsory.
    [RD:1994:2364 art. 43] «comprenderán el mantenimiento de la instalación en estado operativo, con revisiones preventivas cada trimestre, no debiendo, en ningún caso, transcurrir más de cuatro meses entre dos revisiones sucesivas» «la entidad titular de la instalación podrá, sin embargo, asumir por sí misma o contratar el servicio de mantenimiento y la realización de revisiones trimestrales con otra empresa de seguridad» «las revisiones preventivas tendrán una periodicidad anual, no pudiendo transcurrir más de catorce meses entre dos sucesivas» -/
def reviewInTime (remoteCheck : Bool) (last next : Date) : Bool := decide (next ≤ last.addMonths (if remoteCheck then 14 else 4))

/-- [RD:1994:2364 art. 46] «será preciso que la realización de la instalación haya sido efectuada por una empresa de seguridad inscrita en el registro correspondiente» A set that the owner fitted himself cannot be joined to a central. `standardsMet`: «se ajuste a lo dispuesto en los artículos 40, 42 y 43 de este Reglamento» -/
def mayConnect (installedByRegisteredFirm standardsMet : Bool) : Bool := installedByRegisteredFirm && standardsMet

inductive FalseAlarmStep where
  | nothing | requestToRepair | disconnectionUpToOneYear | definitiveDisconnection
  /-- No disconnection, but sanctions remain possible. -/
  | proceedingsOnly
  deriving DecidableEq, Repr

/-- [RD:1994:2364 art. 50] «cuando el sistema origine dos o más falsas alarmas en el plazo de un mes» «se ordenará a la empresa explotadora de la central de alarma que efectúe la inmediata desconexión del sistema con la propia central, por el plazo que se estime conveniente, que podrá tener hasta un año de duración, salvo que se subsanaran en plazo más breve las deficiencias que den lugar a la desconexión, siendo la tercera desconexión de carácter definitivo» «no se procederá a desconectar el sistema de seguridad cuando su titular estuviere obligado» -/
def falseAlarms (inOneMonth : Nat) (requestIgnored compulsorySystem : Bool) (earlierDisconnections : Nat) : FalseAlarmStep :=
  if inOneMonth < 2 then .nothing
  else if !requestIgnored then .requestToRepair
  else if compulsorySystem then .proceedingsOnly
  else if 2 ≤ earlierDisconnections then .definitiveDisconnection
  else .disconnectionUpToOneYear

theorem alarms_example : falseAlarms 1 true false 2 = .nothing ∧ falseAlarms 2 true false 2 = .definitiveDisconnection ∧ falseAlarms 2 true true 2 = .proceedingsOnly := by decide

/-! ## Cameras -/

/-- Cameras for private security do not film the street or a place open to the public (`filmsPublicSpace`) without leave, nor a home without consent of its holder. No leave for cameras of compulsory measures or of an alarm system: [L:2014:5 art. 42] «Las cámaras de videovigilancia que formen parte de medidas de seguridad obligatorias o de sistemas de recepción, verificación y, en su caso, respuesta y transmisión de alarmas, no requerirán autorización administrativa»
    [L:2014:5 art. 42] «No se podrán utilizar cámaras o videocámaras con fines de seguridad privada para tomar imágenes y sonidos de vías y espacios públicos o de acceso público salvo en los supuestos y en los términos y condiciones previstos en su normativa específica, previa autorización administrativa» «Su utilización en el interior de los domicilios requerirá el consentimiento del titular.» «no podrán destinarse a un uso distinto del de su finalidad» -/
def cameraLawful (filmsPublicSpace authorised compulsoryOrAlarm insideHome holderConsents : Bool) : Bool :=
  (!filmsPublicSpace || authorised || compulsoryOrAlarm) && (!insideHome || holderConsents)

/-- Who watches the screens: a guard when the aim is to prevent offences or entry. [L:2014:5 art. 42] «serán prestados necesariamente por vigilantes de seguridad o, en su caso, por guardas rurales» -/
def screensNeedGuard (toPreventOffencesOrEntry : Bool) : Bool := toPreventOffencesOrEntry

/-! ## Detectives -/

structure Investigation where
  writtenContract : Bool
  /-- The client shows a legitimate interest, kept in the file. -/
  legitimateInterestShown : Bool
  insideHomeOrReservedPlace : Bool
  /-- A crime that the prosecutor pursues of his own motion. -/
  crimeOfPublicAction : Bool
  /-- A crime pursued only on complaint. -/
  crimeOnComplaint : Bool
  clientEntitledToComplain : Bool
  /-- Trackers, taps or other means against privacy or secrecy of communications. -/
  intrusiveMeans : Bool
  deriving DecidableEq, Repr

/-- [L:2014:5 art. 25] «Formalizar por escrito un contrato por cada servicio de investigación que les sea encargado»
    [L:2014:5 art. 48] «a la vida personal, familiar o social, exceptuada la que se desarrolle en los domicilios o lugares reservados» «requerirá, en todo caso, la acreditación, por el solicitante de los mismos, del interés legítimo alegado» «En ningún caso se podrá investigar la vida íntima de las personas que transcurra en sus domicilios u otros lugares reservados» «delitos sólo perseguibles a instancia de parte por encargo de los sujetos legitimados en el proceso penal» «Los servicios de investigación privada se ejecutarán con respeto a los principios de razonabilidad, necesidad, idoneidad y proporcionalidad.»
    [L:2014:5 art. 10] «no podrán celebrar contratos que tengan por objeto la investigación de delitos perseguibles de oficio» [L:2014:5 art. 37] «debiendo denunciar inmediatamente ante la autoridad competente cualquier hecho de esta naturaleza que llegara a su conocimiento» -/
def Investigation.lawful (i : Investigation) : Bool :=
  i.writtenContract && i.legitimateInterestShown && !i.insideHomeOrReservedPlace && !i.crimeOfPublicAction
    && (!i.crimeOnComplaint || i.clientEntitledToComplain) && !i.intrusiveMeans

/-- An employer may set a detective on a worker who feigns illness, but not to investigate a theft that the prosecutor pursues: that mandate is forbidden and what comes up must be reported at once. -/
theorem sick_leave_not_theft :
    Investigation.lawful ⟨true, true, false, false, false, false, false⟩ = true ∧ Investigation.lawful ⟨true, true, false, true, false, false, false⟩ = false := by decide

/-- To whom the results go, and how long they are kept; court and police only on request in an investigation or proceedings, apart from the duty to report crimes. [L:2014:5 art. 49] «deberán elaborar un único informe» «Las imágenes y los sonidos grabados durante las investigaciones se destruirán tres años después de su finalización, salvo que estén relacionadas con un procedimiento judicial, una investigación policial o un procedimiento sancionador.» [L:2014:5 art. 50] «no podrán facilitar datos o informaciones sobre éstas más que a las personas que se las encomendaron y a los órganos judiciales y policiales competentes para el ejercicio de sus funciones» -/
inductive Recipient where
  | client | court | police | press | otherParty
  deriving DecidableEq, Repr

def Recipient.mayReceive : Recipient → Bool
  | .client | .court | .police => true
  | _ => false

def destroyImagesOn (finished : Date) (linkedToProceedings : Bool) : Option Date := if linkedToProceedings then none else some (finished.addYears 3)

/-! ## The customer can be fined -/

inductive Class where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Fines in cents: of the firm and of the customer who knew that the firm or the guard had no licence. A minor breach may also end with a warning.
    [L:2014:5 art. 59] «La contratación o utilización a sabiendas de los servicios de empresas de seguridad o despachos de detectives carentes de la autorización específica o declaración responsable necesaria para el desarrollo de los servicios de seguridad privada.» [L:2014:5 art. 63] «Multa de 20.001 a 100.000 euros.» «Multa de 3.001 a 20.000 euros.» «Multa de 300 a 3.000 euros.» [L:2014:5 art. 61] «Multa de 30.001 a 600.000 euros.» «Multa de 3.001 a 30.000 euros.» -/
def firmFine : Class → Nat × Nat
  | .minor => (30000, 300000)
  | .serious => (300100, 3000000)
  | .verySerious => (3000100, 60000000)

def customerFine : Class → Nat × Nat
  | .minor => (30000, 300000)
  | .serious => (300100, 2000000)
  | .verySerious => (2000100, 10000000)

/-- What the customer risks. -/
def customerBreach (providerUnlicensed knew : Bool) : Option Class := if providerUnlicensed && knew then some .verySerious else none

theorem customer_never_more (c : Class) : (customerFine c).2 ≤ (firmFine c).2 := by cases c <;> decide

/-- [L:2014:5 art. 56] «Las infracciones leves prescribirán a los seis meses, las graves al año y las muy graves a los dos años.» `committed`: for a continued activity its end. Proceedings of which the person knows interrupt the time. -/
def lapsesOn (c : Class) (committed : Date) : Date := match c with
  | .minor => committed.addMonths 6
  | .serious => committed.addYears 1
  | .verySerious => committed.addYears 2

end SpanishLaw.Public.PrivateSecurity
