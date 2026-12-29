import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Electronic commerce

Information on a website, advertising by e-mail, cookies, contracts by electronic means, fines and limitation, under Ley 34/2002 on information society services.

COVERS L:2002:34 5
COVERS L:2002:34 10, 20-24, 27-29
COVERS L:2002:34 38, 39, 45
LEFT OUT L:2002:34 10: professions with their own rules, dialling programs
LEFT OUT L:2002:34 20: prizes and competitions; rules of the Autonomous Communities on consumers
LEFT OUT L:2002:34 23: contracts that need a public deed follow their own legislation
LEFT OUT L:2002:34 24: electronic signatures
LEFT OUT L:2002:34 38: infringements of European regulations, of intermediaries and of data services
LEFT OUT L:2002:34 39-bis, 39-ter: a fine of the next lower class in lighter cases; a warning instead of a fine
LEFT OUT L:2002:34 39: prohibition of activity and other additional sanctions
-/

namespace SpanishLaw.Business.ElectronicCommerce

open SpanishLaw.Core

/-- Services that the act leaves to their own rules. [L:2002:34 art. 5] «Los servicios prestados por notarios y registradores de la propiedad y mercantiles en el ejercicio de sus respectivas funciones públicas.» «Los servicios prestados por abogados y procuradores en el ejercicio de sus funciones de representación y defensa en juicio.» Online gambling is within
    the act: «con la excepción de lo establecido en el artículo 7.1, serán aplicables a los servicios de la sociedad de la información relativos a juegos de azar que impliquen apuestas de valor económico, sin perjuicio de lo establecido en su legislación específica estatal o autonómica» -/
def governed (notaryOrRegistrarInOffice lawyerInCourt : Bool) : Bool := !notaryOrRegistrarInOffice && !lawyerInCourt

/-! ## Information on the site -/

/-- What must be found permanently, easily, directly and free of charge. -/
structure SiteInfo where
  nameAddressEmail : Bool
  /-- It is entered in the commercial or another public register; the entry is named. -/
  isRegistered : Bool
  registerNamed : Bool
  taxNumber : Bool
  /-- Prices, where given, say whether tax is included and what shipping costs. -/
  pricesClear : Bool
  /-- Its activity needs a permit; the permit is named. -/
  needsPermit : Bool
  permitNamed : Bool
  deriving DecidableEq, Repr

/-- [L:2002:34 art. 10] «Sin perjuicio de los requisitos que en materia de información se establecen en la normativa vigente» «acceder por medios electrónicos, de forma permanente, fácil, directa y gratuita, a la siguiente información» «El número de identificación fiscal que le corresponda.» «indicando si incluye o no los impuestos aplicables y, en su caso, sobre los
    gastos de envío» «La obligación de facilitar esta información se dará por cumplida si el prestador la incluye en su página o sitio de Internet» -/
def SiteInfo.ok (i : SiteInfo) : Bool := i.nameAddressEmail && (!i.isRegistered || i.registerNamed) && i.taxNumber && i.pricesClear && (!i.needsPermit || i.permitNamed)

/-! ## Advertising by e-mail and the like -/

/-- A message with advertising. -/
structure Mail where
  /-- He asked for it or expressly authorized it, and has not revoked this or objected. -/
  consent : Bool
  /-- There is an earlier contract with the sender, whose contact data were lawfully obtained. -/
  priorContract : Bool
  dataLawfullyObtained : Bool
  /-- It is about the sender's own products, similar to those bought. -/
  ownSimilarProducts : Bool
  /-- He could object, simply and free of charge, when the data were collected. -/
  couldObjectAtCollection : Bool
  /-- He has objected or revoked. -/
  objected : Bool
  /-- It carries a valid electronic address for objecting; the text asks for the address only in messages sent by e-mail, for other means a simple and free way is enough. -/
  hasOptOutAddress : Bool
  /-- Recognizable as advertising, with a recognizable sender. -/
  identifiable : Bool
  deriving DecidableEq, Repr

/-- Whether the message may be sent. It holds for every recipient, a business too.
    [L:2002:34 art. 21] «Queda prohibido el envío de comunicaciones publicitarias o promocionales por correo electrónico u otro medio de comunicación electrónica equivalente que previamente no hubieran sido solicitadas o expresamente autorizadas por los destinatarios de las mismas.» «Lo dispuesto en el apartado anterior no será de aplicación cuando exista una relación contractual
    previa, siempre que el prestador hubiera obtenido de forma lícita los datos de contacto del destinatario y los empleara para el envío de comunicaciones comerciales referentes a productos o servicios de su propia empresa que sean similares a los que inicialmente fueron objeto de contratación con el cliente.» «quedando prohibido el envío de comunicaciones que no incluyan dicha
    dirección» [L:2002:34 art. 22] «El destinatario podrá revocar en cualquier momento el consentimiento prestado a la recepción de comunicaciones comerciales con la simple notificación de su voluntad al remitente.» [L:2002:34 art. 20] «En todo caso, queda prohibido el envío de comunicaciones comerciales en las que se disimule o se oculte la identidad del remitente» -/
def Mail.allowed (m : Mail) : Bool :=
  !m.objected && m.hasOptOutAddress && m.identifiable &&
    (m.consent || (m.priorContract && m.dataLawfullyObtained && m.ownSimilarProducts && m.couldObjectAtCollection))

/-- A stranger may not even write to ask for leave to advertise, if the letter advertises. A customer may be written to about similar products of the same firm, not about those of a partner. -/
theorem mail_examples :
    Mail.allowed ⟨false, false, true, true, true, false, true, true⟩ = false ∧ Mail.allowed ⟨false, true, true, true, true, false, true, true⟩ = true ∧ Mail.allowed ⟨false, true, true, false, true, false, true, true⟩ = false := by decide

theorem no_address_no_mail (m : Mail) (h : m.hasOptOutAddress = false) : m.allowed = false := by simp [Mail.allowed, h]

theorem objection_ends_it (m : Mail) (h : m.objected = true) : m.allowed = false := by simp [Mail.allowed, h]

/-- Whether data may be stored on or read from the device (*cookies*).
    [L:2002:34 art. 22] «a condición de que los mismos hayan dado su consentimiento después de que se les haya facilitado información clara y completa sobre su utilización» «Lo anterior no impedirá el posible almacenamiento o acceso de índole técnica al solo fin de efectuar la transmisión de una comunicación por una red de comunicaciones electrónicas o, en la medida que resulte
    estrictamente necesario, para la prestación de un servicio de la sociedad de la información expresamente solicitado por el destinatario.» -/
def cookieAllowed (informedFirst consent onlyTransmission strictlyNeededForRequestedService : Bool) : Bool :=
  (informedFirst && consent) || onlyTransmission || strictlyNeededForRequestedService

/-- A shopping basket needs no consent; statistics do, and consent without information is none. -/
theorem cookie_examples : cookieAllowed false false false true = true ∧ cookieAllowed true false false false = false ∧ cookieAllowed false true false false = false := by decide

/-! ## Contracts -/

inductive Matter where
  | ordinary
  | familyOrSuccession
  /-- The law requires a public deed, a court, a notary or a registrar. -/
  | needsPublicForm
  deriving DecidableEq, Repr

/-- Whether a contract by electronic means is as good as any other; `none`: its own legislation says.
    [L:2002:34 art. 23] «Los contratos celebrados por vía electrónica producirán todos los efectos previstos por el ordenamiento jurídico, cuando concurran el consentimiento y los demás requisitos necesarios para su validez.» «No será de aplicación lo dispuesto en el presente Título a los contratos relativos al Derecho de familia y sucesiones.» -/
def electronicEqual : Matter → Option Bool
  | .ordinary => some true
  | _ => none

/-- Whether writing required by law is there. [L:2002:34 art. 23] «este requisito se entenderá satisfecho si el contrato o la información se contiene en un soporte electrónico» [L:2002:34 art. 24] «el soporte electrónico en que conste un contrato celebrado por vía electrónica será admisible en juicio como prueba documental» -/
def inWriting (onPaper onElectronicMedium : Bool) : Bool := onPaper || onElectronicMedium

/-- Whether the steps, storage, correction of errors and languages must be explained before the order, and receipt confirmed after it.
    [L:2002:34 art. 27] «El prestador no tendrá la obligación de facilitar la información señalada en el apartado anterior cuando» «Ambos contratantes así lo acuerden y ninguno de ellos tenga la consideración de consumidor» «El contrato se haya celebrado exclusivamente mediante intercambio de correo electrónico u otro tipo de comunicación electrónica equivalente.»
    [L:2002:34 art. 28] «No será necesario confirmar la recepción de la aceptación de una oferta cuando» «cuando estos medios no sean empleados con el exclusivo propósito de eludir el cumplimiento de tal obligación» -/
def informationOwed (agreedOtherwise consumer onlyByEmail : Bool) : Bool := !(agreedOtherwise && !consumer) && !onlyByEmail

def confirmationOwed (agreedOtherwise consumer onlyByEmail toEvade : Bool) : Bool := !(agreedOtherwise && !consumer) && !(onlyByEmail && !toEvade)

/-- A consumer cannot agree to go without either. -/
theorem consumer_cannot_waive (e : Bool) : informationOwed true true false = true ∧ confirmationOwed true true false e = true := by cases e <;> decide

/-- The general conditions must be available before the contract so that he can store them; this has no exception for businesses. [L:2002:34 art. 27] «el prestador de servicios deberá poner a disposición del destinatario las condiciones generales a que, en su caso, deba sujetarse el contrato, de manera que éstas puedan ser almacenadas y reproducidas por el destinatario» -/
def conditionsOwed (_agreedOtherwise _consumer : Bool) : Bool := true

/-- Whether the confirmation was in time; hours from the receipt of the acceptance. `atOnce`: on the screen, storable, as soon as the order was finished.
    [L:2002:34 art. 28] «en el plazo de las veinticuatro horas siguientes a la recepción de la aceptación» «tan pronto como el aceptante haya completado dicho procedimiento, siempre que la confirmación pueda ser archivada por su destinatario» -/
def confirmationInTime (hoursToMail : Option Nat) (atOnceAndStorable : Bool) : Bool :=
  atOnceAndStorable || (match hoursToMail with | some h => decide (h ≤ 24) | none => false)

/-- Whether an offer on the net still stands; a set period goes first. [L:2002:34 art. 27] «Sin perjuicio de lo dispuesto en la legislación específica, las ofertas o propuestas de contratación realizadas por vía electrónica serán válidas durante el período que fije el oferente o, en su defecto, durante todo el tiempo que permanezcan accesibles a los destinatarios del servicio.» -/
def offerStands (withinSetPeriod : Option Bool) (stillAccessible : Bool) : Bool := withinSetPeriod.getD stillAccessible

/-- Where the contract is presumed to be concluded. [L:2002:34 art. 29] «se presumirán celebrados en el lugar en que éste tenga su residencia habitual» «Los contratos electrónicos entre empresarios o profesionales, en defecto de pacto entre las partes, se presumirán celebrados en el lugar en que esté establecido el prestador de servicios.» -/
def placeOf {α : Type} (consumerLivesAt : Option α) (agreed : Option α) (provider : α) : α := consumerLivesAt.getD (agreed.getD provider)

/-- The choice of place that businesses have is not given to a contract with a consumer: the text presumes his home without the words on agreement. It is a presumption only; whether it can be rebutted by the facts the article does not say. -/
theorem agreement_on_place_is_nothing_against_consumer {α : Type} (home provider : α) (agreed : Option α) : placeOf (some home) agreed provider = home := rfl

/-! ## Infringements -/

inductive Gravity where
  | light | serious | verySerious
  deriving DecidableEq, Repr

/-- Unlawful advertising mails: [L:2002:34 art. 38] «El envío masivo de comunicaciones comerciales por correo electrónico u otro medio de comunicación electrónica equivalente, o su envío insistente o sistemático a un mismo destinatario del servicio cuando en dichos envíos no se cumplan los requisitos establecidos en el artículo 21.» is serious; a single one is light: «y no constituya
    infracción grave» -/
def mailGravity (massOrInsistent : Bool) : Gravity := if massOrInsistent then .serious else .light

/-- Lowest and highest fine. [L:2002:34 art. 39] «multa de 150.001 hasta 600.000 euros» «multa de 30.001 hasta 150.000 euros» «multa de hasta 30.000 euros» -/
def fineRange : Gravity → NatCents × NatCents
  | .verySerious => (euros 150001, euros 600000)
  | .serious => (euros 30001, euros 150000)
  | .light => (0, euros 30000)

/-- Last day on which an infringement can be pursued, and a sanction enforced. [L:2002:34 art. 45] «Las infracciones muy graves prescribirán a los tres años, las graves a los dos años y las leves a los seis meses; las sanciones impuestas por faltas muy graves prescribirán a los tres años, las impuestas por faltas graves a los dos años y las impuestas por faltas leves al año.» -/
def infringementMonths : Gravity → Nat
  | .verySerious => 36 | .serious => 24 | .light => 6
def sanctionMonths : Gravity → Nat
  | .verySerious => 36 | .serious => 24 | .light => 12

/-- One unlawful advertising mail costs up to 30,000 euros and is out of reach after six months. -/
theorem single_mail : fineRange (mailGravity false) = (0, euros 30000) ∧ civilExpiry ⟨2026, 6, 28⟩ (.months (infringementMonths (mailGravity false))) = ⟨2026, 12, 28⟩ := by decide

end SpanishLaw.Business.ElectronicCommerce
