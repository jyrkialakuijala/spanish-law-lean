import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money

/-!
# Limits, effects, form and interpretation of contracts

What the parties may agree, whom the contract binds, when a form is needed and what its absence costs, contracts by electronic means, private
documents against third persons, and how doubts are resolved.

COVERS CC 1255-1258, 1278-1289
COVERS CC 6, 1225, 1227, 1230
COVERS L:2002:34 23, 27-29
LEFT OUT CC 1225: when a private document counts as recognised in court is procedure
LEFT OUT CC 1281-1287: which meaning is the literal, usual or intended one is for the court; the order of the rules is modelled
LEFT OUT L:2002:34 27: the information that the provider of an online service must show before the contract, except for standard terms and how long an offer lasts
-/

namespace SpanishLaw.Civil.ContractForm

open SpanishLaw.Core

/-! ## What may be agreed -/

/-- [CC art. 1255] «Los contratantes pueden establecer los pactos, cláusulas y condiciones que tengan por conveniente, siempre que no sean contrarios a las leyes, a
    la moral ni al orden público.» -/
structure ClauseReview where
  againstLaw : Finding
  againstMorals : Finding
  againstPublicOrder : Finding
  deriving DecidableEq, Repr

/-- `none` while a ground is unassessed and none is established. -/
def ClauseReview.allowed (c : ClauseReview) : Option Bool :=
  let l := [c.againstLaw, c.againstMorals, c.againstPublicOrder]
  if l.any (· == .established) then some false
  else if l.all (· == .denied) then some true
  else none

/-- One ground is enough, whatever the others. -/
theorem one_ground_is_enough (c : ClauseReview) :
    c.allowed = some false ↔ c.againstLaw = .established ∨ c.againstMorals = .established ∨ c.againstPublicOrder = .established := by
  obtain ⟨a, b, d⟩ := c
  cases a <;> cases b <;> cases d <;> decide

/-- What a clause leaves to somebody. [CC art. 1256] «La validez y el cumplimiento de los contratos no pueden dejarse al arbitrio de uno de los contratantes.» The article
    does not speak of a third person or of a fact that both can verify. -/
inductive LeftTo where
  | whimOfOneParty | bothTogether | thirdPerson | verifiableFact
  deriving DecidableEq, Repr

def mayDecideValidityOrPerformance : LeftTo → Bool
  | .whimOfOneParty => false
  | _ => true

/-- Waiver of a right that the law gives, or exclusion of the law.
    [CC art. 6] «La exclusión voluntaria de la ley aplicable y la renuncia a los derechos en ella reconocidos sólo serán válidas cuando no contraríen el interés o el orden
    público ni perjudiquen a terceros.» Laws that forbid a waiver outright go before: `forbidden`. -/
def waiverValid (forbidden : Bool) (againstPublicInterestOrOrder harmsThirdPersons : Finding) : Option Bool :=
  if forbidden || againstPublicInterestOrOrder == .established || harmsThirdPersons == .established then some false
  else if againstPublicInterestOrOrder == .denied && harmsThirdPersons == .denied then some true
  else none

inductive Contravention where
  | none_
  | void
  /-- The norm provides another effect, such as the nullity of a clause or a fine. -/
  | ownEffect
  deriving DecidableEq, Repr

/-- `circumvents`: done under cover of the text of another norm with a result that the legal order forbids (*fraude de ley*); then the norm that was to be avoided applies.
    [CC art. 6] «Los actos contrarios a las normas imperativas y a las prohibitivas son nulos de pleno derecho, salvo que en ellas se establezca un efecto distinto para el
    caso de contravención.» «Los actos realizados al amparo del texto de una norma que persigan un resultado prohibido por el ordenamiento jurídico, o contrario a él, se
    considerarán ejecutados en fraude de ley y no impedirán la debida aplicación de la norma que se hubiere tratado de eludir.» -/
def contravention (violatesMandatoryNorm circumvents normHasOwnEffect : Bool) : Contravention :=
  if violatesMandatoryNorm || circumvents then (if normHasOwnEffect then .ownEffect else .void) else .none_

/-- Dressing the act up gains nothing: the result is that of the open violation. -/
theorem circumvention_gains_nothing (e : Bool) : contravention false true e = contravention true false e := rfl

/-! ## Whom the contract binds -/

inductive Person where
  | party
  /-- `personal`: the rights and duties cannot pass on, by their nature, by agreement or by law. -/
  | heir (personal : Bool)
  | stranger
  deriving DecidableEq, Repr

/-- [CC art. 1257] «Los contratos sólo producen efecto entre las partes que los otorgan y sus herederos; salvo, en cuanto a éstos, el caso en que los derechos y
    obligaciones que proceden del contrato no sean transmisibles, o por su naturaleza, o por pacto, o por disposición de la ley.» -/
def bound : Person → Bool
  | .party => true
  | .heir personal => !personal
  | .stranger => false

/-- A stipulation in favour of a third person. [CC art. 1257] «Si el contrato contuviere alguna estipulación en favor de un tercero, éste podrá exigir su cumplimiento, siempre
    que hubiese hecho saber su aceptación al obligado antes de que haya sido aquélla revocada.» -/
def thirdPersonMayDemand (acceptanceMadeKnown revoked : Option Date) : Bool :=
  match acceptanceMadeKnown, revoked with
  | none, _ => false
  | some _, none => true
  | some a, some r => decide (a < r)

/-- Without an acceptance that reached the debtor there is no right, revoked or not; with one, a later revocation is too late. -/
theorem third_person_needs_acceptance (r : Option Date) : thirdPersonMayDemand none r = false := by cases r <;> rfl

theorem later_revocation_is_too_late (a r : Date) (h : a < r) : thirdPersonMayDemand (some a) (some r) = true := by
  simp [thirdPersonMayDemand, h]

/-- What a contract obliges to. [CC art. 1258] «Los contratos se perfeccionan por el mero consentimiento, y desde entonces obligan, no sólo al cumplimiento de lo expresamente
    pactado, sino también a todas las consecuencias que, según su naturaleza, sean conformes a la buena fe, al uso y a la ley.» -/
inductive DutySource where
  | expressAgreement | goodFaith | usage | law | wishOfOneParty
  deriving DecidableEq, Repr

def DutySource.binds : DutySource → Bool
  | .wishOfOneParty => false
  | _ => true

/-! ## Form -/

inductive Form where
  | oral | privateWriting | electronic | publicDeed
  deriving DecidableEq, Repr

/-- Kinds of contract by the form that the Code asks for. The first six are those of art. 1280, the last five those whose own article makes the form a condition of validity or
    effect. -/
inductive Deal where
  | rightInImmovable
  /-- Lease of an immovable. -/
  | lease (years : Nat) (shouldBindThirdPersons : Bool)
  | inheritanceOrMaritalRightsAssigned
  /-- To marry, for lawsuits, to administer property, or for an act that is or must be in a public deed or affects a third person. -/
  | powerOfAttorneyListed
  | assignmentOfRightFromPublicDeed
  /-- Any other contract, with the greater of the two performances in cents. -/
  | other (value : NatCents)
  | marriageSettlement
  | giftOfImmovable
  | giftOfMovable (handedOverAtOnce : Bool)
  | emphyteusis
  /-- Civil partnership to which immovables or real rights are contributed. -/
  | partnershipWithImmovable
  deriving DecidableEq, Repr

/-- The peseta limit of art. 1280 in cents, rounded to the nearest.
    [BOE-A-2001-16691 art. dt-2] «1 euro = 166,386 pesetas» (an act of a region; the rate was fixed for all of them)
    [L:1998:46 art. 11] «deberán redondearse por exceso o por defecto al céntimo más próximo» -/
def pesetasToCents (p : Nat) : NatCents := (p * 100000 + 166386 / 2) / 166386

def writingLimit : NatCents := pesetasToCents 1500

/-- The form that the law asks for.
    [CC art. 1280] «Deberán constar en documento público: 1.º Los actos y contratos que tengan por objeto la creación, transmisión, modificación o extinción de derechos reales sobre
    bienes inmuebles. 2.º Los arrendamientos de estos mismos bienes por seis o más años, siempre que deban perjudicar a tercero. 3.º Las capitulaciones matrimoniales y sus
    modificaciones. 4.º La cesión, repudiación y renuncia de los derechos hereditarios o de los de la sociedad conyugal. 5.º El poder para contraer matrimonio, el general para
    pleitos y los especiales que deban presentarse en juicio; el poder para administrar bienes, y de cualquier otro que tenga por objeto un acto redactado o que deba redactarse
    en escritura pública, o haya de perjudicar a tercero. 6.º La cesión de acciones o derechos procedentes de un acto consignado en escritura pública. También deberán hacerse
    constar por escrito, aunque sea privado, los demás contratos en que la cuantía de las prestaciones de uno o de los dos contratantes exceda de 1.500 pesetas.»
    [CC art. 632] «La donación de cosa mueble podrá hacerse verbalmente o por escrito. La verbal requiere la entrega simultánea de la cosa donada.» -/
def Deal.formAsked : Deal → Form
  | .rightInImmovable | .inheritanceOrMaritalRightsAssigned | .powerOfAttorneyListed | .assignmentOfRightFromPublicDeed => .publicDeed
  | .lease y third => if 6 ≤ y && third then .publicDeed else .privateWriting
  | .other v => if writingLimit < v then .privateWriting else .oral
  | .marriageSettlement | .giftOfImmovable | .emphyteusis | .partnershipWithImmovable => .publicDeed
  | .giftOfMovable now => if now then .oral else .privateWriting

/-- Whether the form is a condition of the contract itself.
    [CC art. 1278] «Los contratos serán obligatorios, cualquiera que sea la forma en que se hayan celebrado, siempre que en ellos concurran las condiciones esenciales para su validez.»
    [CC art. 1327] «Para su validez, las capitulaciones habrán de constar en escritura pública.»
    [CC art. 633] «Para que sea válida la donación de cosa inmueble, ha de hacerse en escritura pública»
    [CC art. 632] «Faltando este requisito, no surtirá efecto si no se hace por escrito y consta en la misma forma la aceptación.»
    [CC art. 1628] «El censo enfitéutico sólo puede establecerse sobre bienes inmuebles y en escritura pública.»
    [CC art. 1667] «La sociedad civil se podrá constituir en cualquier forma, salvo que se aportaren a ella bienes inmuebles o derechos reales, en cuyo caso será necesaria la escritura
    pública.» Not modelled: laws outside the Code that make a form essential, and the hypothec, which needs the entry in the register as well. -/
def Deal.formEssential : Deal → Bool
  | .marriageSettlement | .giftOfImmovable | .emphyteusis | .partnershipWithImmovable => true
  | .giftOfMovable now => !now
  | _ => false

/-- Whether `f` is at least the form asked. [L:2002:34 art. 23] «Siempre que la Ley exija que el contrato o cualquier información relacionada con el mismo conste por escrito, este requisito se
    entenderá satisfecho si el contrato o la información se contiene en un soporte electrónico.» -/
def Form.satisfies : Form → Form → Bool
  | .publicDeed, _ => true
  | _, .oral => true
  | .oral, _ => false
  | _, .privateWriting | _, .electronic => true
  | _, .publicDeed => false

/-- A contract with its three requisites binds the parties in this form. -/
def bindsInForm (d : Deal) (f : Form) : Bool := !d.formEssential || f.satisfies d.formAsked

/-- Each party can make the other complete the form.
    [CC art. 1279] «Si la ley exigiere el otorgamiento de escritura u otra forma especial para hacer efectivas las obligaciones propias de un contrato, los contratantes podrán compelerse
    recíprocamente a llenar aquella forma desde que hubiese intervenido el consentimiento y demás requisitos necesarios para su validez.» -/
def mayCompelForm (d : Deal) (f : Form) : Bool := bindsInForm d f && !f.satisfies d.formAsked

/-- An oral sale of land binds seller and buyer, and each can demand the deed; an oral gift of the same land is nothing and gives no claim to a deed. -/
theorem oral_sale_and_oral_gift_of_land :
    bindsInForm .rightInImmovable .oral = true ∧ mayCompelForm .rightInImmovable .oral = true ∧
    bindsInForm .giftOfImmovable .oral = false ∧ mayCompelForm .giftOfImmovable .oral = false := by decide

/-- Where the form is essential nobody can be compelled to it, and where it can be compelled the contract already binds. -/
theorem compel_only_what_binds (d : Deal) (f : Form) (h : mayCompelForm d f = true) : bindsInForm d f = true ∧ d.formEssential = false := by
  unfold mayCompelForm bindsInForm at *
  cases e : d.formEssential <;> cases g : f.satisfies d.formAsked <;> simp_all

theorem public_deed_always_enough (d : Deal) : bindsInForm d .publicDeed = true := by simp [bindsInForm, Form.satisfies]

/-- FINDING: art. 1280 still asks for a writing above 1 500 pesetas, 9.02 euros, so for almost every contract of daily life; yet by art. 1278 the oral contract of any value binds all the same. The
    limit decides nothing but whether a party may ask for the paper. -/
theorem nine_euros :
    writingLimit = 902 ∧ (∀ v, bindsInForm (.other v) .oral = true) ∧ (∀ v, mayCompelForm (.other v) .oral = decide (902 < v)) := by
  refine ⟨by decide, fun v => rfl, fun v => ?_⟩
  have e : writingLimit = 902 := by decide
  by_cases h : 902 < v <;> simp [mayCompelForm, bindsInForm, Deal.formEssential, Deal.formAsked, e, h, Form.satisfies]

/-- A lease of six years needs the deed only if it is to bind third persons; one of five years never. -/
theorem lease_threshold :
    (Deal.lease 6 true).formAsked = .publicDeed ∧ (Deal.lease 6 false).formAsked = .privateWriting ∧ (Deal.lease 5 true).formAsked = .privateWriting := by
  decide

/-! ## Contracts by electronic means -/

/-- Whether the title on electronic contracts applies. [L:2002:34 art. 23] «No será de aplicación lo dispuesto en el presente Título a los contratos relativos al Derecho de familia y sucesiones.»
    Contracts for which the law requires a public document, a court, a notary or a registrar «se regirán por su legislación específica». -/
def electronicTitleApplies (familyOrSuccession publicFormByLaw : Bool) : Bool := !familyOrSuccession && !publicFormByLaw

/-- [L:2002:34 art. 23] «Los contratos celebrados por vía electrónica producirán todos los efectos previstos por el ordenamiento jurídico, cuando concurran el consentimiento y los demás requisitos
    necesarios para su validez.» «no será necesario el previo acuerdo de las partes sobre la utilización de medios electrónicos» So the agreement on the means is an input without effect. -/
def electronicContractValid (requisitesMet _agreedOnMeans : Bool) : Bool := requisitesMet

inductive ElectronicParties where
  /-- One party is a consumer: whichever side he is on. -/
  | withConsumer
  | betweenBusinesses (agreedPlace : Bool)
  deriving DecidableEq, Repr

inductive Place where
  | habitualResidenceOfConsumer | establishmentOfProvider | asAgreed
  deriving DecidableEq, Repr

/-- [L:2002:34 art. 29] «Los contratos celebrados por vía electrónica en los que intervenga como parte un consumidor se presumirán celebrados en el lugar en que éste tenga su residencia habitual. Los
    contratos electrónicos entre empresarios o profesionales, en defecto de pacto entre las partes, se presumirán celebrados en el lugar en que esté establecido el prestador de servicios.» -/
def presumedPlace : ElectronicParties → Place
  | .withConsumer => .habitualResidenceOfConsumer
  | .betweenBusinesses true => .asAgreed
  | .betweenBusinesses false => .establishmentOfProvider

/-- Whether the offeror must confirm that the acceptance arrived. `byMailOnly`: made only by exchange of e-mail or the like, not chosen in order to avoid the duty.
    [L:2002:34 art. 28] «El envío de un acuse de recibo por correo electrónico u otro medio de comunicación electrónica equivalente a la dirección que el aceptante haya señalado, en el plazo de las
    veinticuatro horas siguientes a la recepción de la aceptación» «No será necesario confirmar la recepción de la aceptación de una oferta cuando: a) Ambos contratantes así lo acuerden y ninguno de
    ellos tenga la consideración de consumidor, o b) El contrato se haya celebrado exclusivamente mediante intercambio de correo electrónico» -/
def confirmationDue (agreedWithout withConsumer byMailOnly : Bool) : Bool := !((agreedWithout && !withConsumer) || byMailOnly)

/-- A consumer cannot be made to do without the confirmation by agreement. -/
theorem consumer_keeps_confirmation (a : Bool) : confirmationDue a true false = true := by cases a <;> decide

/-- Whether an electronic offer is still open. [L:2002:34 art. 27] «Sin perjuicio de lo dispuesto en la legislación específica, las ofertas o propuestas de contratación realizadas por vía electrónica serán válidas
    durante el período que fije el oferente o, en su defecto, durante todo el tiempo que permanezcan accesibles a los destinatarios del servicio.»
    Standard terms must come before: «de manera que éstas puedan ser almacenadas y reproducidas por el destinatario». -/
def offerOpen (fixedUntil : Option Date) (stillAccessible : Bool) (on : Date) : Bool :=
  match fixedUntil with
  | some d => decide (on ≤ d)
  | none => stillAccessible

/-! ## Private documents and third persons -/

/-- The day of a private document that counts against third persons: the first of these events, `none` before any of them.
    [CC art. 1227] «La fecha de un documento privado no se contará respecto de terceros sino desde el día en que hubiese sido incorporado o inscrito en un registro público, desde la muerte de
    cualquiera de los que lo firmaron, o desde el día en que se entregase a un funcionario público por razón de su oficio.»
    Between the parties it is as good as a deed: [CC art. 1225] «El documento privado, reconocido legalmente, tendrá el mismo valor que la escritura pública entre los que lo hubiesen suscrito y sus
    causahabientes.» -/
def dateAgainstThirdPersons (registered signatoryDied handedToOfficial : Option Date) : Option Date :=
  [registered, signatoryDied, handedToOfficial].foldl (fun acc e => match acc, e with
    | some a, some b => some (Date.min a b)
    | none, b => b
    | a, none => a) none

/-- The date written in the document has no place in the rule: without an event it proves nothing against third persons. -/
theorem written_date_is_not_enough : dateAgainstThirdPersons none none none = none := rfl

theorem first_event_counts (a b c : Date) :
    ∃ d, dateAgainstThirdPersons (some a) (some b) (some c) = some d ∧ d ≤ a ∧ d ≤ b ∧ d ≤ c :=
  ⟨_, rfl, Date.le_trans (Date.min_le_left _ _) (Date.min_le_left _ _), Date.le_trans (Date.min_le_left _ _) (Date.min_le_right _ _), Date.min_le_right _ _⟩

/-- A side letter that changes a public deed. [CC art. 1230] «Los documentos privados hechos para alterar lo pactado en escritura pública, no producen efecto contra tercero.» -/
def sideLetterWorksAgainst : Person → Bool := bound

/-! ## Interpretation -/

/-- What decides on a clause. -/
inductive Guide where
  | literalSense
  | evidentIntention
  /-- Arts. 1282-1287: conduct, subject matter, effect, context, nature of the contract, usage. -/
  | furtherRules
  deriving DecidableEq, Repr

/-- [CC art. 1281] «Si los términos de un contrato son claros y no dejan duda sobre la intención de los contratantes, se estará al sentido literal de sus cláusulas. Si las palabras parecieren contrarias a la
    intención evidente de los contratantes, prevalecerá ésta sobre aquéllas.»
    [CC art. 1282] «Para juzgar de la intención de los contratantes, deberá atenderse principalmente a los actos de éstos, coetáneos y posteriores al contrato.»
    [CC art. 1283] «no deberán entenderse comprendidos en él cosas distintas y casos diferentes de aquellos sobre que los interesados se propusieron contratar»
    [CC art. 1284] «deberá entenderse en el más adecuado para que produzca efecto»
    [CC art. 1285] «Las cláusulas de los contratos deberán interpretarse las unas por las otras»
    [CC art. 1286] «en aquella que sea más conforme a la naturaleza y objeto del contrato»
    [CC art. 1287] «El uso o la costumbre del país se tendrán en cuenta para interpretar las ambigüedades de los contratos, supliendo en éstos la omisión de cláusulas que de ordinario suelen
    establecerse.» -/
def guide (termsClear contraryToEvidentIntention : Bool) : Guide :=
  if contraryToEvidentIntention then .evidentIntention else if termsClear then .literalSense else .furtherRules

/-- The evident intention wins even over clear words. -/
theorem intention_over_words (c : Bool) : guide c true = .evidentIntention := rfl

inductive Side where
  | first | second
  deriving DecidableEq, Repr

/-- Whom an obscure clause must not favour. [CC art. 1288] «La interpretación de las cláusulas oscuras de un contrato no deberá favorecer a la parte que hubiese ocasionado la oscuridad.» If both or
    nobody caused it (`none`) the rule is silent. In standard terms the doubt goes to the adherent (`StandardTerms`). -/
def readingAllowed (obscurityBy : Option Side) (favours : Side) : Bool := obscurityBy != some favours

theorem author_of_obscurity_never_gains (s : Side) : readingAllowed (some s) s = false := by cases s <;> decide

inductive LastResort where
  | leastTransfer | greatestReciprocity | contractVoid
  deriving DecidableEq, Repr

/-- When all the rules fail. [CC art. 1289] «si aquéllas recaen sobre circunstancias accidentales del contrato, y éste fuere gratuito, se resolverán en favor de la menor transmisión de derechos e intereses. Si el
    contrato fuere oneroso, la duda se resolverá en favor de la mayor reciprocidad de intereses. Si las dudas de cuya resolución se trata en este artículo recayesen sobre el objeto principal del contrato, de
    suerte que no pueda venirse en conocimiento de cuál fue la intención o voluntad de los contratantes, el contrato será nulo.» -/
def lastResort (onPrincipalObject gratuitous : Bool) : LastResort :=
  if onPrincipalObject then .contractVoid else if gratuitous then .leastTransfer else .greatestReciprocity

/-- An unresolvable doubt destroys the contract exactly when it touches the principal object. -/
theorem void_iff_principal (p g : Bool) : lastResort p g = .contractVoid ↔ p = true := by cases p <;> cases g <;> decide

end SpanishLaw.Civil.ContractForm
