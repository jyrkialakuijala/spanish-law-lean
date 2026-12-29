import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Credit intermediaries: registration, insurance, pay, supervision

Two regimes: real estate credit (Ley 5/2019, chapter III, with Real Decreto 309/2019) and all other credit to consumers (Ley 2/2009, with Real Decreto 106/2011).
Ley 2/2009 changes on 25 January 2027 by Real Decreto-ley 44/2026: `newRulesFrom` parts the old wording from the new one.
The loan contract is in `Civil/MortgageCredit`, `Business/ConsumerCredit` and `Business/ConsumerCreditDefault`.

COVERS L:2009:2 1-3, 7, 8, 19-22
COVERS L:2009:2@2027-03-01 1, 3, 3-bis, 3-ter, 7, 18-ter, 18-quater, 20, 22
COVERS RDL:2026:44@2027-03-01 dt-9, dt-10
COVERS RD:2011:106 2, 7, 9, 12, 13
COVERS L:2019:5 4, 26-30, 32, 33, 35, 36, 38, 39, 42, 44, 46, 47
COVERS RD:2019:309 3-5, da-1
LEFT OUT L:2009:2 4-6, 9-18: prices, board, mortgage loans that Ley 5/2019 does not reach, binding offer, duties of notaries
LEFT OUT L:2009:2 1: sales of movable goods by instalments (Ley 28/1998), relation to other consumer acts
LEFT OUT L:2009:2 20, 21: the whole list of items; the regional rules
LEFT OUT L:2009:2 18-bis, 3-quater, 10, dt-1, dt-2: sources of law, content of registers, complaints
LEFT OUT L:2009:2 3-bis, 3-ter: buyers of loans, exemptions by regulation, wording of the training plan
LEFT OUT L:2009:2 18-ter: duties of the adviser towards the consumer; advice by regulated professions, insolvency administrators and debt advice services
LEFT OUT RD:2011:106 1, 3-6, 8, 10, 11, dt-unica: organisation of the state register, papers, striking off on request
LEFT OUT RD:2019:309 da-1: the least sum for brokers of home loans, which is only in a delegated regulation of the Union
LEFT OUT L:2015:39 30: only that terms in days are working days
LEFT OUT L:2019:5 4: the other definitions
LEFT OUT L:2019:5 31, 34, 37, 40, 41, 43, 45: publicity of registers, brokers passported from and to other member states
LEFT OUT L:2019:5 30: suspension of the three months while papers are asked for
LEFT OUT L:2019:5 42: buyers and administrators of loans
LEFT OUT RDL:2026:44 dt-9, dt-10: cooperatives, tax and fee reliefs, what a lender may still do with old loans
LEFT OUT L:2019:5 26: regional rules
LEFT OUT L:2019:5 46: confidentiality of the central credit register, information for the Banco de España
LEFT OUT RD:2019:309 3: products of the lender only are no advice; pay received from third parties
LEFT OUT RD:2019:309 5: papers, honour and training of the administrators
-/

namespace SpanishLaw.Business.CreditIntermediaries

open SpanishLaw.Core

/-- [L:2009:2@2027-03-01 art. 3-bis] «Los intermediarios de crédito incluidos en el ámbito objetivo de aplicación de esta ley deberán inscribirse en los registros de las comunidades autónomas correspondientes a su domicilio social.» The article does not exist before 25 January 2027. -/
def newRulesFrom : Date := ⟨2027, 1, 25⟩

/-! ## Who is an intermediary, and of which kind -/

inductive Role where
  /-- Bank, branch of a foreign bank or its agent. -/
  | bankOrAgent
  /-- Finance company (*establecimiento financiero de crédito*). -/
  | financeCompany
  /-- `mortgage`: grants mortgage loans; for other credit to consumers, those that Ley 5/2019 does not reach. -/
  | lender (mortgage : Bool)
  /-- Brings borrower and lender together, and offers, prepares or signs the contracts, against pay. -/
  | intermediary
  /-- Shop or service firm that brokers the credit for what it sells, not as its main business. -/
  | sellerOnTheSide (smallOrMedium : Bool)
  /-- Only names a lender or passes the customer on. -/
  | introducerOnly
  | gamblingFirm
  | crowdfundingPlatform
  deriving DecidableEq, Repr

inductive Credit where
  /-- Mortgage on a home, or money to buy or keep land or buildings (borrower a natural person). -/
  | realEstate
  | otherToConsumer
  deriving DecidableEq, Repr

/-- Where a firm must be registered before it starts. -/
inductive Register where
  | none
  | region
  /-- State register: of the consumer administration, for firms with their seat abroad (and, provisionally, where the region has no register). -/
  | state
  | bankOfSpain
  | forbidden
  deriving DecidableEq, Repr

structure Firm where
  role : Role
  /-- Seat (real estate credit: head office) in Spain. -/
  seatInSpain : Bool
  /-- The region of the seat has set up a register. -/
  regionHasRegister : Bool
  /-- Works only with borrowers who live in one and the same region. -/
  onlyOneRegion : Bool
  /-- That region is the one of its head office. -/
  regionOfSeat : Bool
  /-- Real estate credit: brokering is incidental to a regulated profession and closely tied to its main contract. -/
  incidentalToRegulatedProfession : Bool
  deriving DecidableEq, Repr

/-- Register for real estate credit.
    [L:2019:5 art. 27] «deberán estar inscritos en uno de los registros señalados en esta Ley para poder desarrollar, total o parcialmente, de forma válida las actividades de intermediación crediticia»
    [L:2019:5 art. 28] «siempre que tenga la sede de su administración central en España, con independencia de que, adicionalmente, operen» «operen o vayan a operar exclusivamente con prestatarios domiciliados dentro del ámbito territorial de una única Comunidad Autónoma» «los intermediarios de crédito inmobiliario que vayan a operar en España a través de sucursal o en régimen de libre prestación de servicios, cualquiera que sea el ámbito geográfico»
    [L:2019:5 art. 26] «no se aplicarán a las entidades de crédito» «siempre que dichas actividades se ejerzan de forma accesoria en el marco de una actividad profesional regulada»
    [L:2019:5 art. 42] «sólo podrá realizarse por aquellos prestamistas inmobiliarios debidamente inscritos en el registro correspondiente» «No será preciso disponer de dicho registro para ejercer esa actividad por parte de una entidad de crédito, un establecimiento financiero de crédito o una sucursal en España de una entidad de crédito.»
    [L:2019:5 art. 4] «consistente en poner en contacto, directa o indirectamente, a una persona física con un prestamista y en realizar además alguna de las siguientes funciones»: who only introduces is no broker.
    A platform or a gambling firm has no rule of its own here. `none`: see `gap_between_registers`. -/
def realEstateRegister (f : Firm) : Option Register :=
  let byArea : Option Register := if !f.seatInSpain || !f.onlyOneRegion then some .bankOfSpain else if f.regionOfSeat then some .region else none
  match f.role with
  | .bankOrAgent | .financeCompany | .introducerOnly => some .none
  | .lender _ => byArea
  | _ => if f.incidentalToRegulatedProfession then some .none else byArea

/-- FINDING: a broker with its head office in one region that lends only to people of one other region has no register. The Banco de España keeps those that work in more than one region, and a region keeps only those with their head office in it. Yet nobody may work unregistered.
    [L:2019:5 art. 28] «en todo el Estado o en el ámbito territorial de más de una Comunidad Autónoma» «corresponderá al órgano competente de dicha Comunidad Autónoma, siempre que la sede de su administración central esté localizada en la misma» -/
theorem gap_between_registers : realEstateRegister ⟨.intermediary, true, true, true, false, false⟩ = none := by decide

/-- Register for other credit to consumers, by the day.
    [L:2009:2 art. 3] «Con carácter previo al inicio del ejercicio de su actividad, las empresas deberán inscribirse en los registros de las comunidades autónomas correspondientes a su domicilio social.» «domiciliadas fuera de España deberán inscribirse en el Registro estatal»
    [L:2009:2 art. 1] «A los proveedores de bienes y servicios que actúen como intermediarios para la contratación de préstamos o créditos destinados a la financiación de los productos que comercialicen, únicamente les será de aplicación lo dispuesto en el artículo 22.5.» «entidades de crédito o sus agentes» «salvo la prevista en el artículo 2.2 de la Ley 5/2019»
    [RD:2011:106 art. 2] «deberán inscribirse provisionalmente las empresas domiciliadas en España, cuando la comunidad autónoma en que radique su domicilio no haya constituido el correspondiente registro autonómico»
    [L:2009:2@2027-03-01 art. 3-bis] «Como excepción a lo previsto en el apartado anterior, deberán inscribirse en el Registro estatal que se cree en la Dirección General de Consumo los intermediarios de crédito a título subsidiario que no tengan la consideración de PYME.» «Los intermediarios de crédito a título subsidiario que tengan la consideración de PYME.» «Las plataformas de financiación participativa autorizadas» «No podrán adquirir la condición de intermediario de crédito las personas físicas o jurídicas que desarrollen actividades de juego»
    The register of the new act is for brokers *correspondientes a su domicilio social*; for a broker with its seat abroad only the older decree still names the state register: [RD:2011:106 art. 2] «deberán inscribirse las empresas domiciliadas en el extranjero que desarrollen en territorio español las actividades reguladas por la Ley 2/2009, de 31 de marzo».
    A lender without mortgages is outside this act (`none` as register); who may grant such credit is another matter. Old text: finance companies are not named, so no answer. From 2027: [L:2009:2@2027-03-01 art. 1] «que sean prestadas por prestamistas, inscritos en registros del Banco de España», and the agents of finance, payment and electronic money firms are free too.
    Before the change, bringing the parties together or preparing the contract is enough; [L:2009:2@2027-03-01 art. 1] «ni tampoco se limiten a poner en contacto, directa o indirectamente, a un consumidor con un prestamista» leaves the mere introducer out. Under the old text a pure introducer is a borderline case and gets no answer. -/
def consumerRegister (day : Date) (f : Firm) : Option Register :=
  let new := decide (newRulesFrom ≤ day)
  let bySeat := if !f.seatInSpain then Register.state else if f.regionHasRegister then .region else .state
  match f.role with
  | .bankOrAgent => some .none
  | .financeCompany => if new then some .none else none
  | .introducerOnly => if new then some .none else none
  | .sellerOnTheSide small => if new then (if small then some .none else some .state) else some .none
  | .gamblingFirm => if new then some .forbidden else some bySeat
  | .crowdfundingPlatform => if new then some .none else some bySeat
  | .lender mortgage => if mortgage then some bySeat else some .none
  | .intermediary => some bySeat

/-- A chain of shops (not a small firm) that arranges credit for its goods: no register until January 2027, the state register then; a small shop stays free. -/
theorem chain_store_must_register :
    let chain : Firm := ⟨.sellerOnTheSide false, true, true, false, false, false⟩
    consumerRegister ⟨2026, 12, 29⟩ chain = some .none ∧ consumerRegister ⟨2027, 1, 25⟩ chain = some .state ∧
    consumerRegister ⟨2027, 1, 25⟩ { chain with role := .sellerOnTheSide true } = some .none := by decide

/-- One customer from another region is enough to move a broker of home loans from its region to the Banco de España. -/
theorem second_region_moves_register (f : Firm) (h : f.role = .intermediary) (hi : f.incidentalToRegulatedProfession = false) :
    realEstateRegister { f with onlyOneRegion := false } = some .bankOfSpain := by
  simp [realEstateRegister, h, hi]

/-! ## Firms already at work on 25 January 2027 -/

inductive OldFirm where
  /-- Broker of credit to consumers, in a regional or the state register. -/
  | registeredBroker
  | homeLender (naturalPerson : Bool)
  deriving DecidableEq, Repr

/-- Last day of the time to adapt. The broker must hand in the papers that prove the new conditions (from the state register: apply in the region of its seat). The home lender that is a company must apply to become a finance company; the natural person may go on three years at most, and must have that authorisation by then.
    [RDL:2026:44@2027-03-01 art. dt-10] «deberán presentar la documentación acreditativa de todos los requisitos previstos en el artículo 3 ter de la Ley 2/2009, de 31 de marzo, antes del fin del plazo de los doce meses siguientes a la entrada en vigor de este real decreto-ley» «deberán presentar la solicitud de inscripción en el registro de la comunidad autónoma correspondiente a su domicilio social»
    [RDL:2026:44@2027-03-01 art. dt-9] «podrán continuar ejerciendo la actividad para la que han sido autorizados durante un período máximo de tres años» «deberán solicitar autorización para seguir operando como establecimiento financiero de crédito o establecimiento financiero de crédito de actividad limitada según lo previsto en la disposición transitoria quinta dentro de los doce meses siguientes» -/
def OldFirm.adaptBy : OldFirm → Date
  | .homeLender true => civilExpiry newRulesFrom (.months 36)
  | _ => civilExpiry newRulesFrom (.months 12)

/-- A broker that applied in time goes on until the decision is notified. `none`: applied too late or never, and the time is over; the text does not say what becomes of the old entry.
    [RDL:2026:44@2027-03-01 art. dt-10] «podrán ejercer o continuar ejerciendo la actividad de intermediación de crédito hasta que se notifique la resolución expresa a la solicitud de inscripción» -/
def oldBrokerMayGoOn (day : Date) (applied decisionNotified : Option Date) (registered : Bool) : Option Bool :=
  match decisionNotified with
  | some d => if d ≤ day then some registered else some true
  | none =>
      if day ≤ OldFirm.registeredBroker.adaptBy then some true
      else match applied with
        | some a => if a ≤ OldFirm.registeredBroker.adaptBy then some true else none
        | none => none

theorem adaptation_dates :
    OldFirm.registeredBroker.adaptBy = ⟨2028, 1, 25⟩ ∧ (OldFirm.homeLender false).adaptBy = ⟨2028, 1, 25⟩ ∧ (OldFirm.homeLender true).adaptBy = ⟨2030, 1, 25⟩ ∧
    oldBrokerMayGoOn ⟨2028, 6, 1⟩ (some ⟨2028, 1, 10⟩) none false = some true := by decide

/-! ## Registration procedure -/

/-- What silence of the register means when the time is over. -/
inductive SilenceMeans where | registered | refused deriving DecidableEq, Repr

/-- Months for the decision and the meaning of silence. Real estate credit: three, refused. State register of Ley 2/2009: one, registered.
    [L:2019:5 art. 30] «El plazo para resolver será de 3 meses desde la recepción de la solicitud en el registro del órgano competente.» «La solicitud se entenderá desestimada por silencio administrativo si, transcurrido ese plazo máximo, no se hubiera notificado resolución expresa.»
    [RD:2011:106 art. 7] «será notificada al interesado en el plazo de un mes desde la fecha en que la solicitud haya tenido entrada» «se podrá entender estimada la solicitud de inscripción y la Administración vendrá obligada a proceder a la formalización de la misma en el plazo de 10 días» -/
def registrationSilence : Credit → Nat × SilenceMeans
  | .realEstate => (3, .refused)
  | .otherToConsumer => (1, .registered)

/-- FINDING: the same day of silence makes one broker registered and the other refused: after three months without an answer the broker of consumer loans has been in the register (of the state) for two, while the broker of home loans must appeal. The first rule is only in a decree on the state register; for the registers of the regions the general act decides. -/
theorem silence_opposite : (registrationSilence .otherToConsumer).2 = .registered ∧ (registrationSilence .realEstate).2 = .refused ∧ (registrationSilence .otherToConsumer).1 < (registrationSilence .realEstate).1 := by decide

/-- Whether a registration of a broker or lender of home loans may be taken away. The ground may also lie in the lender for which the broker works exclusively.
    [L:2019:5 art. 32] «renuncia expresamente al mismo o no ha llevado a cabo actividades o prestado ninguno de los servicios contemplados en el artículo 4.5), durante los seis meses inmediatamente anteriores al inicio del expediente de revocación» «ha obtenido el reconocimiento por medio de declaraciones falsas o engañosas» «deja de cumplir sobrevenidamente los requisitos» «se impone mediante resolución sancionadora firme» -/
inductive RevocationGround where
  | expressWaiver
  | idle (since opened : Date)
  | falseDeclarations
  | conditionsLost
  | finalSanction
  deriving DecidableEq, Repr

def mayRevoke : RevocationGround → Bool
  | .idle since opened => decide (since.addMonths 6 ≤ opened)
  | _ => true

/-- Longer idleness never saves a registration. -/
theorem idle_monotone (s o₁ o₂ : Date) (h : o₁ ≤ o₂) (hr : mayRevoke (.idle s o₁) = true) : mayRevoke (.idle s o₂) = true := by
  simp only [mayRevoke, decide_eq_true_eq] at *
  exact Date.le_trans hr h

/-! ## Insurance or bank guarantee -/

/-- Least sum insured or guaranteed under Ley 2/2009: 300,000 euros in the first year, times the places of business; later the greater of that sum brought up to date by the price index and 30 % of last year's turnover in this activity.
    `updatedPerPlace`: 300,000 euros brought up to date by the consumer price index.
    [RD:2011:106 art. 12] «El importe mínimo asegurado o avalado será de 300.000 euros para el primer año de la actividad. Dicha cuantía se multiplicará por el número de establecimientos en los que la empresa desarrolle la actividad.» «el importe mínimo asegurado o avalado será el mayor de los dos siguientes: la actualización en función del índice de precios al consumo del referido en el apartado anterior o, el 30 por ciento de la facturación que corresponda a la actividad desarrollada por la empresa» -/
def leastCover (firstYear : Bool) (places updatedPerPlace turnoverLastYear : Nat) : Nat :=
  if firstYear then euros 300000 * places else max (updatedPerPlace * places) (turnoverLastYear * 30 / 100)

theorem cover_grows_with_places (first : Bool) (p q u t : Nat) (h : p ≤ q) : leastCover first p u t ≤ leastCover first q u t := by
  unfold leastCover
  split
  · exact Nat.mul_le_mul_left _ h
  · have := Nat.mul_le_mul_left u h
    exact Nat.max_le.mpr ⟨Nat.le_trans this (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- Three offices: 900,000 euros in the first year. One office with a turnover of 1.5 million euros: 450,000. -/
theorem cover_cases :
    leastCover true 3 0 0 = euros 900000 ∧ leastCover false 1 (euros 330000) (euros 1500000) = euros 450000 ∧ leastCover false 1 (euros 330000) (euros 400000) = euros 330000 := by decide

/-- FINDING: a firm without any place open to the public, which works only online, has no establishment to multiply by: read by the letter the least cover of its first year is nought. The sensible reading counts its seat as one, but the decree does not say so.
    [RD:2011:106 art. 12] «Dicha cuantía se multiplicará por el número de establecimientos en los que la empresa desarrolle la actividad.» -/
theorem no_establishment_no_cover (u t : Nat) : leastCover true 0 u t = 0 := rfl

/-- Whether the duty to insure exists. The least sum for home loans is not in the Spanish texts ([RD:2019:309 art. da-1] «será el establecido en el Reglamento Delegado (UE) No 1125/2014»). Real estate credit: always, but a tied broker may use the cover of the lender. Consumer credit: from 2027 not for sellers on the side.
    [L:2019:5 art. 36] «Los intermediarios de crédito inmobiliario deberán disponer de un seguro de responsabilidad civil profesional o aval bancario» «No obstante, en el caso de los intermediarios de crédito inmobiliario vinculados, el seguro o aval bancario puede ser aportado por un prestamista»
    [L:2009:2 art. 7] «Con carácter previo a su inscripción en los registros previstos en el artículo 3, las empresas deberán contratar un seguro de responsabilidad civil con entidad autorizada o un aval bancario»
    [L:2009:2@2027-03-01 art. 7] «no estarán obligados a contratar el seguro de responsabilidad civil o aval bancario los intermediarios de crédito a título subsidiario» «el seguro o aval bancario puede ser aportado por un prestamista en cuyo nombre el intermediario de crédito esté facultado para actuar» -/
def ownCoverNeeded (c : Credit) (day : Date) (sellerOnTheSide tied coverFromLender : Bool) : Bool :=
  match c with
  | .realEstate => !(tied && coverFromLender)
  | .otherToConsumer => !sellerOnTheSide && !(decide (newRulesFrom ≤ day) && tied && coverFromLender)

/-- Defences of the insurer against the broker (unpaid premium, breach of the policy) do not touch the borrower: always in real estate credit, in consumer credit only from 2027. Under the old text the general insurance act decides, not modelled here.
    [L:2019:5 art. 36] «Las excepciones que puedan corresponder al asegurador contra el intermediario de crédito asegurado, en ningún caso serán aplicables al prestatario.»
    [L:2009:2@2027-03-01 art. 7] «Las excepciones que puedan corresponder al asegurador contra el intermediario de crédito asegurado en ningún caso podrán perjudicar al consumidor.» -/
def insurerDefencesBarred (c : Credit) (day : Date) : Option Bool :=
  match c with
  | .realEstate => some true
  | .otherToConsumer => if newRulesFrom ≤ day then some true else none

/-- When cover lapses the firm may not work, and its entry in the state register is struck off ex officio. [RD:2011:106 art. 12] «La falta de vigencia del seguro o del aval será causa que automáticamente impedirá el ejercicio de la actividad de la empresa» «sin perjuicio de la apertura del expediente sancionador que proceda» -/
def mayWork (registered coverInForce : Bool) : Bool := registered && coverInForce

/-- Yearly proof of cover: ten days after each year since the first entry. Reading adopted: the decree does not say which days; working days, as in every administrative term given in days.
    [RD:2011:106 art. 9] «Justificar anualmente ante el Registro estatal la vigencia de la póliza contratada o del aval» «en el plazo de los 10 días siguientes a aquel en que se cumpla un año o sucesivos periodos de un año desde la inscripción inicial» «dará lugar a la cancelación de oficio de su inscripción en el Registro estatal, sin perjuicio de la apertura del expediente sancionador que proceda» [L:2015:39 art. 30] «Siempre que por Ley o en el Derecho de la Unión Europea no se exprese otro cómputo, cuando los plazos se señalen por días, se entiende que éstos son hábiles» -/
def proofOfCoverBy (p : Place) (registered : Date) (years : Nat) : Date := adminDaysExpiry p (civilExpiry registered (.years years)) 10

/-! ## Pay, money and independence -/

inductive Tie where
  /-- Acts in the name and under the full responsibility of one lender, one group, or a few: for home loans, not the majority of the market ([L:2019:5 art. 4] «un número de prestamistas o grupos que no representa a la mayoría del mercado»), for consumer credit from 2027, no relevant part of it ([L:2009:2@2027-03-01 art. 7] «limitado que no representa una parte relevante del mercado»). In consumer credit before 2027: works exclusively for one or several lenders. -/
  | tied
  | independent
  deriving DecidableEq, Repr

structure Mandate where
  tie : Tie
  /-- Pay agreed with the consumer on paper or another durable medium. -/
  payAgreedInWriting : Bool
  /-- Binding offers of different lenders shown to the consumer. -/
  bindingOffers : Nat
  /-- The broker gets money from a lender or another interested person for the advice. -/
  paidByLender : Bool
  /-- Took a sufficiently large number of the loans on the market into account (an assessment). -/
  wideChoice : Bool
  deriving DecidableEq, Repr

/-- Whether the consumer owes the broker anything (credit other than real estate). A broker who works only for one or several lenders may take nothing from the customer; the others only what is agreed in durable form.
    [L:2009:2 art. 22] «Las empresas que trabajen en exclusiva para una o varias entidades de crédito u otras empresas no podrán percibir retribución alguna de los clientes.» «Las empresas independientes sólo podrán percibir retribución cuando se haya pactado el importe de la remuneración mediante documento en papel u otro soporte duradero.»
    [L:2009:2@2027-03-01 art. 22] «Los intermediarios de crédito vinculados que trabajen en exclusiva para una o varias entidades de crédito u otras empresas no podrán percibir retribución alguna de los clientes.» «deberá constar en papel o en otro soporte duradero» -/
def feeFromConsumerAllowed (m : Mandate) : Bool := m.tie = .independent && m.payAgreedInWriting

/-- A tied broker never earns a fee from the customer, however well it is written down. -/
theorem tied_broker_no_fee (m : Mandate) (h : m.tie = .tied) : feeFromConsumerAllowed m = false := by simp [feeFromConsumerAllowed, h]

/-- The word "independent". The broker must show three binding offers; from 2027 (and for home loans since 2019) he must also have looked at enough loans on the market and take no pay from lenders. `none`: the old text asks for no contractual tie that means *afección* to lenders and is silent on whether a commission is one.
    [L:2009:2 art. 22] «presentándoles, al menos, tres ofertas vinculantes de entidades de crédito u otras empresas»
    [L:2009:2 art. 19] «sin mantener vínculos contractuales que supongan afección con entidades de crédito o empresas que comercialicen créditos o préstamos» «Se presume, en todo caso, que ha existido asesoramiento independiente, profesional e imparcial cuando se presenten las tres ofertas vinculantes previstas en el artículo 22.4.»
    [L:2009:2@2027-03-01 art. 18-quater] «aquellos intermediarios de crédito que no sean vinculados» «Tener en cuenta un número suficientemente grande de contratos de préstamo disponibles en el mercado» «presentarle al consumidor al menos 3 ofertas vinculantes de entidades prestamistas» «No percibir remuneración alguna por esos servicios de asesoramiento de uno o varios prestamistas o de cualquier tercero interesado en la operación.»
    [RD:2019:309 art. 4] «Tener en cuenta un número suficientemente grande de contratos de préstamo disponibles en el mercado» «presentarle al potencial prestatario al menos 3 ofertas vinculantes de entidades prestamistas» «No percibir remuneración alguna por esos servicios de asesoramiento de uno o varios prestamistas o de cualquier tercero interesado en la operación.» -/
def mayCallItselfIndependent (c : Credit) (day : Date) (m : Mandate) : Option Bool :=
  if m.tie ≠ .independent || m.bindingOffers < 3 then some false
  else if c = .otherToConsumer && decide (day < newRulesFrom) then (if m.paidByLender then none else some true)
  else some (m.wideChoice && !m.paidByLender)

/-- A broker of consumer loans with three offers who takes a commission from the lender: the text leaves it open until January 2027 and shuts him out from then on; in home loans it already does. -/
theorem commission_ends_independence :
    let m : Mandate := ⟨.independent, true, 3, true, true⟩
    mayCallItselfIndependent .otherToConsumer ⟨2026, 12, 29⟩ m = none ∧ mayCallItselfIndependent .otherToConsumer ⟨2027, 1, 25⟩ m = some false ∧ mayCallItselfIndependent .realEstate ⟨2026, 12, 29⟩ m = some false := by decide

/-- The broker may never take the loan money or the instalments. [L:2009:2 art. 22] «Se prohíbe a las empresas percibir de los consumidores el precio o los fondos que constituyan el contrato principal.» -/
def mayTakeLoanMoney : Bool := false

/-- Advice is a service of its own with a contract of its own; without it the words "adviser" or "advice" may not be used, but to say that it is not offered. For consumer credit before 2027 this act has no such rule (`none`).
    [RD:2019:309 art. 3] «será objeto de un contrato específico» «Únicamente cuando se preste el servicio de asesoramiento podrá emplearse en la publicidad y en la información precontractual las expresiones «asesor», «asesoría», «asesoramiento» o términos que resulten en la práctica análogos.» «salvo para indicar de forma clara y directa que ese servicio no se incluye»
    [L:2009:2@2027-03-01 art. 18-ter] «No podrán prestar servicios de asesoramiento los proveedores de bienes o los prestadores de servicios autorizados a actuar como prestamistas a título subsidiario o como intermediarios de crédito a título subsidiario.» -/
def mayAdvertiseAdvice (adviceContract sellerOnTheSide : Bool) (c : Credit) (day : Date) : Option Bool :=
  match c with
  | .realEstate => some adviceContract
  | .otherToConsumer => if newRulesFrom ≤ day then some (adviceContract && !sellerOnTheSide) else none

/-! ## The brokerage contract with the consumer (Ley 2/2009) -/

/-- First day on which the brokerage contract may be signed: fifteen calendar days after the information. [L:2009:2 art. 20] «con una antelación mínima de quince días naturales a la celebración del contrato de intermediación y, en todo caso, antes de que asuma cualquier obligación derivada del contrato» -/
def earliestSigning (informed : Date) : Date := informed.addDays 15

/-- Last day to withdraw, without grounds or penalty. [L:2009:2 art. 21] «El consumidor podrá desistir en los catorce días naturales siguientes a la formalización del contrato de intermediación sin alegación de causa alguna y sin penalización.» -/
def withdrawUntil (signed : Date) : Date := signed.addDays 14

/-- Informed on 1 September 2026: signing from the 16th, withdrawal until the 30th. The rights cannot be waived ([L:2009:2 art. 2] «son irrenunciables, siendo nulos la renuncia previa a tales derechos»), and the firm must prove that it complied ([L:2009:2 art. 8] «Corresponde a las empresas la prueba del cumplimiento»). -/
theorem brokerage_dates : earliestSigning ⟨2026, 9, 1⟩ = ⟨2026, 9, 16⟩ ∧ withdrawUntil ⟨2026, 9, 16⟩ = ⟨2026, 9, 30⟩ := by decide

/-- Brokerage contract that stands against the consumer: in durable form, informed in time. Missing information may make it invalid; the act says may, so the answer is left open then.
    [L:2009:2 art. 21] «se harán constar por escrito o cualquier otro soporte duradero que permita su constancia» [L:2009:2 art. 20] «podrá dar lugar a la invalidez de los contratos, de acuerdo con lo previsto en la legislación civil, sin perjuicio de la integración de los contratos» -/
def brokerageStands (durableForm : Bool) (informed : Option Date) (signed : Date) : Finding :=
  match informed with
  | some d => if durableForm && decide (earliestSigning d ≤ signed) then .established else .unassessed
  | none => .unassessed

/-! ## Real estate credit: who answers for whom, and sanctions -/

inductive Answers where
  | lenderAlone
  /-- Lender and broker, jointly and severally. -/
  | lenderAndBroker
  deriving DecidableEq, Repr

/-- Answer before the authorities for acts of the broker of home loans in the lender's name.
    [L:2019:5 art. 33] «El prestamista responderá frente a las autoridades competentes de toda acción u omisión del intermediario de crédito inmobiliario vinculado que actúe en nombre del prestamista» «Si se tratase de un intermediario de crédito no vinculado, el prestamista y el intermediario responderán solidariamente, pudiendo repetir, en su caso, el prestamista contra el intermediario.» «sin perjuicio de las facultades de supervisión de la autoridad competente» -/
def answersForBroker : Tie → Answers
  | .tied => .lenderAlone
  | .independent => .lenderAndBroker

/-- The duty to watch. [L:2019:5 art. 33] «Las actividades de los intermediarios de crédito inmobiliario vinculados a un único prestamista inmobiliario serán vigiladas por éste» -/
def lenderMustWatch (tie : Tie) (singleLender : Bool) : Bool := tie = .tied && singleLender

/-- FINDING: the text makes the lender answer jointly even for a broker with no tie to it, while its duty to watch is only for the broker tied to one lender alone. The act does not say whether that joint answer needs that the broker acted in the name of the lender; the sentence stands in the paragraph on tied brokers.
    [L:2019:5 art. 33] «Las actividades de los intermediarios de crédito inmobiliario vinculados a un único prestamista inmobiliario serán vigiladas por éste» -/
theorem answers_without_watching : lenderMustWatch .independent false = false ∧ answersForBroker .independent = .lenderAndBroker := by decide

/-- Who answers for a representative appointed by a broker. [L:2019:5 art. 38] «éste último responderá de toda acción u omisión del representante designado realizada en nombre del intermediario de crédito inmobiliario vinculado» «En los demás casos, la responsabilidad descrita en el párrafo anterior será asumida por el intermediario de crédito inmobiliario.» «No obstante, el seguro de responsabilidad civil profesional o aval bancario podrá aportarse por el intermediario» «Sin perjuicio de la supervisión de los representantes designados por la autoridad competente, los intermediarios de crédito inmobiliario vigilarán las actividades de sus representantes designados» [L:2019:5 art. 39] «comunicarán al registro correspondiente conforme a lo previsto en el artículo 28 sus representantes designados y sus establecimientos» -/
def representativeLiabilityOnLender (brokerTiedToOneLender : Bool) : Bool := brokerTiedToOneLender

inductive Gravity where | minor | serious | verySerious deriving DecidableEq, Repr

/-- Working without registration as a home lender or broker: very serious if repeated and professional, or if especially relevant by the number of people hit, the repetition or the effects on trust in the financial system (an assessment); otherwise serious, and minor if occasional.
    [L:2019:5 art. 46] «siempre que por el número de afectados, la reiteración de la conducta o los efectos sobre la confianza de la clientela y la estabilidad del sistema financiero tales incumplimientos puedan estimarse como especialmente relevantes» «La realización reiterada y con carácter profesional de actos o negocios señalados en los artículos 2 y 4.5) por parte de un prestamista o intermediario inmobiliario sin estar previamente registrado» «si no se dan las circunstancias descritas en el anterior apartado 1.a), salvo que tales hechos tengan carácter ocasional o aislado» «Son infracciones leves el incumplimiento de cualquier precepto de esta Ley o sus normas de desarrollo que no constituya infracción grave o muy grave» -/
def unregisteredWork (repeatedAndProfessional especiallyRelevant occasional : Bool) : Gravity :=
  if repeatedAndProfessional || especiallyRelevant then .verySerious else if occasional then .minor else .serious

/-- Fixed amounts of the fines for brokers and lenders that are not banks (least, most), in euros; the other measures of Ley 10/2014 (percentage of turnover, multiple of the gain) are not here.
    [L:2019:5 art. 47] «pasará a ser de entre 500.000 y 1.000.000 de euros» «pasará a ser de entre 200.000 y 500.000 euros» «pasará a ser de entre 10.000 y 100.000 euros» «se entenderán sin perjuicio de la aplicación de las correspondientes sanciones que pudieran imponerse a quienes ejerzan cargos de administración o dirección» -/
def fixedFine : Gravity → Nat × Nat
  | .verySerious => (500000, 1000000)
  | .serious => (200000, 500000)
  | .minor => (10000, 100000)

/-- The scale leaves a gap: no fixed fine lies strictly between 100,000 and 200,000 euros. -/
theorem fine_gap (g : Gravity) : (fixedFine g).2 ≤ 100000 ∨ 200000 ≤ (fixedFine g).1 := by cases g <;> decide

/-- Under Ley 2/2009 the breach is a consumer offence, and working without the entry in the state register is very serious. [RD:2011:106 art. 13] «El incumplimiento de la obligación de inscripción en el Registro estatal previsto en el artículo 2 de este real decreto será considerado infracción muy grave» -/
def unregisteredInStateRegister : Gravity := .verySerious

/-- An agreement that lowers the protection of the borrower of a home loan is void. [L:2019:5 art. 44] «cuya finalidad, o efecto sea reducir o menoscabar en cualquier forma la protección otorgada por esta Ley, se considerará nulo de pleno derecho» -/
def waiverValid (lowersProtection : Bool) : Bool := !lowersProtection

/-- What the broker of home loans must tell in durable form before anything else: identity, register and number, ties, whether it advises, its fee, commissions of the lender, and if it takes both, whether the one is set off against the other. A fee of the borrower is told to the lender for the annual rate.
    [L:2019:5 art. 35] «Con antelación suficiente a la prestación de cualquiera de las actividades propias de la intermediación» «Si procede, la existencia y, cuando se conozca, el importe de las comisiones u otros incentivos que el prestamista o un tercero han de abonar» «deberá informar al prestatario si la remuneración se deducirá o no, total o parcialmente, de la comisión» «será comunicada al prestamista por aquel para su inclusión en el cálculo de la TAE» «sin perjuicio de lo previsto en la legislación de protección de datos personales» -/
structure Disclosure where
  identity : Bool
  register : Bool
  ties : Bool
  advice : Bool
  ownFee : Bool
  complaints : Bool
  commissions : Bool
  setOff : Bool
  deriving DecidableEq, Repr

def Disclosure.complete (d : Disclosure) (feeOwed commissionPaid : Bool) : Bool :=
  d.identity && d.register && d.ties && d.advice && d.complaints && (d.ownFee || !feeOwed) && (d.commissions || !commissionPaid) && (d.setOff || !(feeOwed && commissionPaid))

/-- Conditions of the broker of home loans. `laundering`: a representative named for the prevention of money laundering, or none needed. Of the person: competent, honourable, no serious crime, no insolvency (unless rehabilitated); of the firm: cover, procedures, means to settle complaints and a training plan.
    [L:2019:5 art. 29] «carezcan de antecedentes penales por haber cometido delitos graves» «no hayan sido declarados en concurso con anterioridad salvo que hayan sido rehabilitados» «cuenten con la garantía señalada en el artículo 36» «dispongan de medios internos adecuados para la resolución de las reclamaciones de sus prestatarios» «dispongan de un plan de formación» -/
def fitBroker (knowledge honourable seriousRecord insolventBefore rehabilitated cover procedures complaints laundering trainingPlan : Bool) : Bool :=
  knowledge && honourable && !seriousRecord && (!insolventBefore || rehabilitated) && cover && procedures && complaints && laundering && trainingPlan

/-- From 2027 a large seller on the side is taken to meet the conditions of the person (honour, knowledge) just by having a shop open to the public. [L:2009:2@2027-03-01 art. 3-ter] «En caso de intermediarios de crédito a título subsidiario que no sean PYME, se entenderán acreditados los requisitos previstos en el apartado 3 por el hecho de contar con establecimiento abierto al público.» -/
def personTakenAsFit (r : Role) (shopOpen : Bool) : Bool := r = .sellerOnTheSide false && shopOpen

/-- Whether a past insolvency shuts a person out: the broker of home loans always, the lender only if it was culpable. [L:2019:5 art. 29] «no hayan sido declarados en concurso con anterioridad salvo que hayan sido rehabilitados» -/
def insolvencyShutsOut (homeLoanBroker culpable rehabilitated : Bool) : Bool := !rehabilitated && (homeLoanBroker || culpable)

/-- FINDING: a past insolvency shuts out the broker of home loans even if it was not culpable, but the lender only if it was culpable ([RD:2019:309 art. 5] «No hayan sido declarados con anterioridad en concurso de acreedores calificado como culpable, salvo que hayan sido rehabilitados.»), as also the broker of consumer credit from 2027 ([L:2009:2@2027-03-01 art. 3-ter] «Que no hayan sido inhabilitados por la declaración de cualquier concurso como culpable en sentencia firme, salvo que hayan sido rehabilitados.»). The stricter rule falls on the one who puts no money at risk. -/
theorem honest_insolvency_only_bars_broker : insolvencyShutsOut true false false = true ∧ insolvencyShutsOut false false false = false := by decide

end SpanishLaw.Business.CreditIntermediaries
