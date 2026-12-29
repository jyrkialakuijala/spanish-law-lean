import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Days
import SpanishLaw.Core.OpenTexture

/-!
# Prevention of money laundering

Who has the duties, whom they must identify and from what amount, who the beneficial owner (*titular real*) is, simplified and special measures, politicians, reports, silence, ten years of records, internal control by size, and sanctions.
Files on politicians, data protection, the staff's reports, the stopping of operations and frozen money are in `Business/MoneyLaunderingInformation`.
Proof of ownership, identity papers, agents, third parties, the manual and the external examination are in `Business/MoneyLaunderingControl`. The declaration of cash carried by a traveller and the ceiling for payments in cash are in `Tax/CashPayments`.

COVERS L:2010:10 2-4, 4-bis, 7, 11, 12, 14, 17-20, 22-26, 26-ter, 28, 38, 39, 51-58, 60
COVERS RD:2014:304 2-4, 8, 9, 12, 15-17, 19, 21, 27, 28, 31, 35, 38, 42
LEFT OUT L:2010:10 1, 4-ter, 5, 6, 9, 13, 16, 21, 27, 29, 31, 33-37, 40, 41, 43-48, 49, 50, 59, 61-65: definitions, supervision, registers, training of staff, procedure of sanctions (files, protection of staff, data protection and frozen money are in `Business/MoneyLaunderingInformation`)
LEFT OUT L:2010:10 2, 3, 4, 4-bis, 7, 11, 12, 14, 17-20, 22-26, 26-ter, 28, 38, 39, 51-58, 60: intermediaries, special listed structures, form and content of reports, foreign branches, professional secrecy of lawyers, restrictive measures of EU regulations, publication, interruption
LEFT OUT RD:2014:304 1, 5, 7, 10, 18, 20, 22, 26, 29, 30, 34, 41, 43-46, 51-66: insurance, form of the reports, groups and foreign branches, declaration forms, the register of accounts
LEFT OUT RD:2014:304 3, 4, 8, 9, 12, 15-17, 19, 21, 27, 28, 31, 35, 38, 42: investment funds, aggregated reports, organisation of the control bodies, other duties of foundations
-/

namespace SpanishLaw.Business.MoneyLaundering

open SpanishLaw.Core

/-! ## Obliged subjects -/

/-- What a lawyer, court representative or other independent professional does. -/
inductive LegalWork where
  | defenceInCourt
  /-- Advice on the legal position of the client, or on how to begin or avoid a lawsuit. -/
  | adviceOnLegalPosition
  | saleOfRealEstateOrCompany | managingAssets | openingAccounts | formingOrRunningCompanies
  | actingInFinancialOrRealEstateDeal
  | otherWork
  deriving DecidableEq, Repr

inductive Subject where
  | bank | lifeInsurer
  /-- *Empresa de asesoramiento financiero*. -/
  | financialAdviser
  /-- A broker acting for life or investment insurance. -/
  | insuranceBroker
  | investmentFirm | fundManager | pensionManager | ventureCapital | guaranteeCompany | paymentInstitution
  | currencyExchange | postalTransfer | professionalLender | estateDeveloper | agentInSales
  | agentInLease (annualRent monthlyRent : NatCents)
  /-- Auditor, outside accountant, tax adviser. -/
  | taxAdviser
  | notary | registrar
  | lawyer (work : LegalWork)
  | companyServices | casino | jeweller | artDealer | buyBackSeller | cashTransport | gamblingOperator
  | travellerWithCash | goodsTrader | foundationOrAssociation | paymentSystem | cryptoProvider
  deriving DecidableEq, Repr

/-- Rank of the letter of article 2.1 that names the subject; *ñ* is a letter of its own, after *n*. -/
def Subject.letter : Subject → Nat
  | .bank => 1 | .lifeInsurer | .insuranceBroker => 2 | .investmentFirm | .financialAdviser => 3 | .fundManager => 4 | .pensionManager => 5
  | .ventureCapital => 6 | .guaranteeCompany => 7 | .paymentInstitution => 8 | .currencyExchange => 9 | .postalTransfer => 10
  | .professionalLender => 11 | .estateDeveloper | .agentInSales | .agentInLease .. => 12 | .taxAdviser => 13
  | .notary | .registrar => 14 | .lawyer _ => 15 | .companyServices => 16 | .casino => 17 | .jeweller => 18 | .artDealer => 19
  | .buyBackSeller => 20 | .cashTransport => 21 | .gamblingOperator => 22 | .travellerWithCash => 23 | .goodsTrader => 24
  | .foundationOrAssociation => 25 | .paymentSystem => 26 | .cryptoProvider => 27

/-- [L:2010:10 art. 2] «en arrendamientos de bienes inmuebles que impliquen una transacción por una renta total anual igual o superior a 120.000 euros o una renta mensual igual o superior a 10.000 euros» «cuando participen en la concepción, realización o asesoramiento de operaciones por cuenta de clientes relativas a la compraventa de bienes inmuebles o entidades comerciales, la gestión de fondos, valores u otros activos, la apertura o gestión de cuentas corrientes» «o cuando actúen por cuenta de clientes en cualquier operación financiera o inmobiliaria»

The letters v to y (traveller with cash, trader in goods, foundation or association, payment system) are bound only in the terms of their own articles. -/
def Subject.obliged : Subject → Bool
  | .agentInLease annual monthly => decide (euros 120000 ≤ annual ∨ euros 10000 ≤ monthly)
  | .lawyer w => match w with
    | .defenceInCourt | .adviceOnLegalPosition | .otherWork => false
    | _ => true
  | _ => true

/-- Whether the subject has all the duties of the Act, and not only those of articles written for it alone. -/
def Subject.wholeAct (s : Subject) : Bool := s.obliged && !decide (23 ≤ s.letter ∧ s.letter ≤ 26)

/-- [L:2010:10 art. 2] «se considerarán entidades financieras los sujetos obligados mencionados en las letras a) a i) y en la letra z) del apartado 1 de este artículo» -/
def Subject.financial (s : Subject) : Bool := decide (s.letter ≤ 9 ∨ s.letter = 27)

/-- A short but dear lease: the monthly figure is enough, though the year does not reach the annual one. -/
theorem three_months_of_high_rent :
    (Subject.agentInLease (euros 30000) (euros 10000)).obliged = true ∧
    (Subject.agentInLease (euros 119000) (euros 9917)).obliged = false := by decide

inductive DutyBearer where
  | theEmployer | thePerson
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 2] «cuando las personas físicas actúen en calidad de empleados de una persona jurídica, o le presten servicios permanentes o esporádicos, las obligaciones impuestas por esta Ley recaerán sobre dicha persona jurídica respecto de los servicios prestados» -/
def dutyFallsOn (servesLegalPerson : Bool) : DutyBearer := if servesLegalPerson then .theEmployer else .thePerson

/-- Currency exchanged by a business as a side service, such as a hotel. -/
structure SideExchange where
  onlyForOwnClients : Bool
  /-- Largest sum for one client in a calendar quarter. -/
  perClientAndQuarter : NatCents
  perYear : NatCents
  annualTurnover : NatCents

/-- [RD:2014:304 art. 3] «cuando concurran todas las circunstancias siguientes» «exclusivamente, como servicio proporcionado a los clientes de la actividad principal» «no exceda de 1.000 euros en cada trimestre natural» «sin que pueda exceder la cifra de 100.000 euros anuales» «aquella que no exceda del 5 por ciento de la facturación anual del negocio» -/
def SideExchange.excluded (e : SideExchange) : Bool :=
  e.onlyForOwnClients && decide (e.perClientAndQuarter ≤ euros 1000 ∧ e.perYear ≤ euros 100000 ∧ 20 * e.perYear ≤ e.annualTurnover)

/-! ## Whom to identify, and from what amount -/

inductive Operation where
  | ordinary | gamblingPrize | moneyRemittance | managedTransfer
  | beforeNotary
  /-- The notarial acts that article 163 of the notaries' regulation names. -/
  | beforeNotaryArticle163
  | cryptoCashMachine
  deriving DecidableEq, Repr

/-- The identity of a customer who comes for an occasional operation; `amount` counts linked operations together. `signsOrDoubts`: signs of laundering, or doubts about data obtained before.

[L:2010:10 art. 7] «En todo caso los sujetos obligados aplicarán las medidas de diligencia debida cuando concurran indicios de blanqueo de capitales o de financiación del terrorismo, con independencia de cualquier excepción, exención o umbral, o cuando existan dudas sobre la veracidad o adecuación de los datos obtenidos con anterioridad.»
[RD:2014:304 art. 4] «establecer relaciones de negocio o intervenir en cualesquiera operaciones ocasionales cuyo importe sea igual o superior a 1.000 euros» «premios cuyo importe sea igual o superior a 2.500 euros» «En las operaciones de envío de dinero, gestión de transferencias, las efectuadas ante notario, con excepción de los actos notariales recogidos en el artículo 163 del Reglamento Notarial, y las realizadas en cajeros de criptoactivos, deberá procederse a la identificación y comprobación de la identidad en todo caso.»
[RD:2014:304 art. 2] «con independencia de que se alcancen en una única operación o en varias operaciones ligadas entre sí» -/
def mustIdentify (o : Operation) (amount : NatCents) (signsOrDoubts : Bool) : Bool :=
  signsOrDoubts || match o with
    | .ordinary | .beforeNotaryArticle163 => decide (euros 1000 ≤ amount)
    | .gamblingPrize => decide (euros 2500 ≤ amount)
    | .moneyRemittance | .managedTransfer | .beforeNotary | .cryptoCashMachine => true

/-- Whether the identity must be checked again for an operation of a client who was checked when the relationship began.
[RD:2014:304 art. 4] «No será preceptiva la comprobación de la identidad en la ejecución de operaciones cuando no concurran dudas respecto de la identidad del interviniente, quede acreditada su participación en la operación mediante su firma manuscrita o electrónica en los términos previstos por la letra a) del apartado 1 del artículo 21 del presente reglamento, y dicha comprobación se hubiera practicado previamente» -/
def checkAgain (checkedAtBeginning doubts signed : Bool) : Bool := !(checkedAtBeginning && !doubts && signed)

/-- The beneficial owner behind an occasional operation. Before a business relationship both are always identified.
[RD:2014:304 art. 9] «la ejecución de transferencias electrónicas por importe superior a 1.000 euros o a la ejecución de otras operaciones ocasionales por importe superior a 15.000 euros» -/
def mustIdentifyOwner (electronicTransfer : Bool) (amount : NatCents) (signsOrDoubts : Bool) : Bool :=
  signsOrDoubts || decide ((if electronicTransfer then euros 1000 else euros 15000) < amount)

/-- [RD:2014:304 art. 12] «pudiendo omitir la práctica de las medidas de diligencia debida previstas en el párrafo precedente cuando consideren razonablemente que revelarían al cliente o potencial cliente el examen o comunicación de la operación» -/
def mayOmitMeasures (signsOfLaundering wouldWarnClient : Bool) : Bool := signsOfLaundering && wouldWarnClient

/-- One threshold is reached, the other passed: a transfer of exactly 1,000 euros needs the name of the customer, not that of the owner behind it. -/
theorem thousand_euros_exactly :
    mustIdentify .managedTransfer (euros 1000) false = true ∧ mustIdentify .ordinary (euros 1000) false = true ∧
    mustIdentifyOwner true (euros 1000) false = false := by decide

/-- Customer identified, owner not asked for: every ordinary operation between 1,000 and 15,000 euros without signs of laundering. -/
theorem owner_not_asked (amount : NatCents) (h1 : euros 1000 ≤ amount) (h2 : amount ≤ euros 15000) :
    mustIdentify .ordinary amount false = true ∧ mustIdentifyOwner false amount false = false := by
  constructor
  · simp [mustIdentify, h1]
  · simp only [mustIdentifyOwner, Bool.false_or, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr h2

/-- With signs of laundering no threshold helps. -/
theorem signs_defeat_thresholds (o : Operation) (t : Bool) (a : NatCents) :
    mustIdentify o a true = true ∧ mustIdentifyOwner t a true = true := by simp [mustIdentify, mustIdentifyOwner]

inductive GamblingPlace where
  | casino | online | otherPremises
  deriving DecidableEq, Repr

inductive GamblingDuty where
  | nothing | identity | allMeasures
  deriving DecidableEq, Repr

/-- `amount` counts linked operations together. For the lotteries, bingos and machines of type B only the payment of prizes is subject.
[L:2010:10 art. 7] «Los casinos de juego identificarán y comprobarán mediante documentos fehacientes la identidad de cuantas personas pretendan acceder al establecimiento.» «Cuando efectúen transacciones por un valor igual o superior a 2.000 euros en una operación o en varias operaciones entre las que parezca existir algún tipo de relación» «los casinos deberán aplicar el resto de las medidas de diligencia debida» «identificarán y comprobarán la identidad de cuantas personas pretendan participar en estos juegos o apuestas» «Los operadores de juego a través de medios presenciales aplicarán las medidas de diligencia debida cuando efectúen transacciones por un valor igual o superior a 2.000 euros» -/
def gamblingDuty (p : GamblingPlace) (amount : NatCents) : GamblingDuty :=
  if euros 2000 ≤ amount then .allMeasures
  else match p with
    | .casino | .online => .identity
    | .otherPremises => .nothing

/-- FINDING: for a prize paid over the counter the Act asks for the measures of due diligence, of which identification is the first, from 2,000 euros; the regulation asks for the identity of the winner only from 2,500. For a prize of 2,200 euros the two do not agree. They can be reconciled only by taking the higher sum as a waiver under art. 7.7 of the Act, by which the regulation can free small occasional operations; the regulation does not say so. -/
theorem prize_examined_but_not_identified :
    gamblingDuty .otherPremises (euros 2200) = .allMeasures ∧ mustIdentify .gamblingPrize (euros 2200) false = false := by decide

/-! ## Beneficial owner -/

/-- Duties of the company itself: its directors keep the information on the owners. Last day to keep it after somebody stopped being an owner.
[L:2010:10 art. 4-bis] «están obligadas a obtener, conservar y actualizar la información del titular o los titulares reales de esa persona jurídica» «se conservará por un plazo de 10 años a contar desde el cese de su condición de titular real» -/
def companyKeepsUntil (ceased : Date) : Date := civilExpiry ceased (.years 10)

/-- A natural person at the end of the chain; shares in basis points, direct and indirect together. -/
structure Person where
  capital : Nat
  votes : Nat
  controlsOtherwise : Bool
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 4] «un porcentaje superior al 25 por ciento del capital o de los derechos de voto de una persona jurídica, o que por otros medios ejerzan el control, directo o indirecto, de una persona jurídica» -/
def Person.ownsCompany (p : Person) : Bool := decide (2500 < p.capital ∨ 2500 < p.votes) || p.controlsOtherwise

inductive Owners where
  /-- Listed on a regulated market with sufficient disclosure, or a majority-owned subsidiary of such a company. -/
  | notNeeded
  | these (people : List Person)
  /-- The directors, and for a corporate director the natural person it named. -/
  | theDirectors
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 4] «Se exceptúan las sociedades que coticen en un mercado regulado y que estén sujetas a requisitos de información» «Cuando no exista una persona física que posea o controle, directa o indirectamente, un porcentaje superior al 25 por ciento del capital o de los derechos de voto de la persona jurídica, o que por otros medios ejerza el control, directo o indirecto, de la persona jurídica, se considerará que ejerce dicho control el administrador o administradores.»
[RD:2014:304 art. 9] «No será preceptiva la identificación de los accionistas o titulares reales de empresas cotizadas o de sus filiales participadas mayoritariamente»
[RD:2014:304 art. 8] The directors stand in only «salvo prueba en contrario». A share just above a quarter must be put as 2501. -/
def companyOwners (listedWithDisclosure : Bool) (people : List Person) : Owners :=
  if listedWithDisclosure then .notNeeded
  else match people.filter Person.ownsCompany with
    | [] => .theDirectors
    | found => .these found

/-- In a foundation or an association it is the vote in the board that counts.
[RD:2014:304 art. 8] «las personas naturales que posean o controlen un 25 por ciento o más de los derechos de voto del Patronato, en el caso de una fundación, o del órgano de representación, en el de una asociación» -/
def ownsFoundation (boardVotes : Nat) : Bool := decide (2500 ≤ boardVotes)

inductive FoundationOwners where
  | these (shares : List Nat)
  /-- All members of the *Patronato*, or of the board of the association. -/
  | wholeBoard
  deriving DecidableEq, Repr

/-- `boardVotes`: the share of each person in the votes of the board, in basis points.
[RD:2014:304 art. 8] «Cuando no exista una persona o personas físicas que cumplan los criterios establecidos en el párrafo anterior, tendrán la consideración de titulares reales los miembros del Patronato y, en el caso de asociaciones, los miembros del órgano de representación o Junta Directiva.» -/
def foundationOwners (boardVotes : List Nat) : FoundationOwners :=
  match boardVotes.filter ownsFoundation with
  | [] => .wholeBoard
  | found => .these found

/-- A board of four with a vote each: each is an owner on his own; of five: all, for want of one with a quarter. -/
theorem boards_of_four_and_five :
    foundationOwners (List.replicate 4 2500) = .these (List.replicate 4 2500) ∧ foundationOwners (List.replicate 5 2000) = .wholeBoard := by decide

/-- Four equal partners: the company has no owner by shares, and the directors take their place. -/
theorem four_equal_partners :
    companyOwners false (List.replicate 4 ⟨2500, 2500, false⟩) = .theDirectors := by decide

/-- The same quarter is too little in a company and enough in the board of a foundation. -/
theorem a_quarter_counts_differently (p : Person) (hc : p.capital = 2500) (hv : p.votes = 2500) (h : p.controlsOtherwise = false) :
    p.ownsCompany = false ∧ ownsFoundation 2500 = true := by
  constructor
  · simp [Person.ownsCompany, hc, hv, h]
  · decide

/-- Capital and votes are looked at one by one: 20 % of the capital with 30 % of the votes is enough. -/
theorem votes_without_capital : (Person.mk 2000 3000 false).ownsCompany = true := by decide

/-- By shares alone, at most three owners fit into the capital. -/
theorem at_most_three_owners (a b c d : Nat) (ha : 2500 < a) (hb : 2500 < b) (hc : 2500 < c) (hd : 2500 < d) :
    ¬ a + b + c + d ≤ 10000 := by omega

inductive TrustRole where
  | settlor | trustee | protector | beneficiary | otherController
  /-- A creditor or a supplier of the trust. -/
  | outsider
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 4] «tendrán la consideración de titulares reales todas las personas siguientes» «cualquier otra persona física que ejerza en último término el control del fideicomiso» -/
def TrustRole.owner : TrustRole → Bool
  | .outsider => false
  | _ => true

/-! ## When the business must be refused -/

inductive Obstacle where
  | nothing
  /-- Identity, owner, purpose or monitoring cannot be established. -/
  | measuresImpossible
  | structureUnknown
  /-- Bearer shares, and the holders are not known by other means either. -/
  | bearerSharesUnresolved
  /-- Bearer shares, but the obliged subject established the structure otherwise. -/
  | bearerSharesResolved
  /-- The operation turns bearer shares into registered ones, or into book entries. -/
  | conversionOfBearerShares
  deriving DecidableEq, Repr

inductive Course where
  | goOn
  /-- Do not begin, do not execute; and make the special examination to decide on a report. -/
  | refuseAndExamine
  /-- End the relationship and carry out the special examination. -/
  | endAndExamine
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 7] «Los sujetos obligados no establecerán relaciones de negocio ni ejecutarán operaciones cuando no puedan aplicar las medidas de diligencia debida previstas en esta Ley. Cuando se aprecie la imposibilidad en el curso de la relación de negocios, los sujetos obligados pondrán fin a la misma, procediendo a realizar el examen especial a que se refiere el artículo 17.»
[L:2010:10 art. 4] «no establecerán o mantendrán relaciones de negocio con personas jurídicas, o estructuras jurídicas sin personalidad, cuya estructura de propiedad y de control no haya podido determinarse» «salvo que el sujeto obligado determine por otros medios la estructura de propiedad y de control» «Esta prohibición no será aplicable a la conversión de los títulos al portador»
[RD:2014:304 art. 12] Since 28 October 2026, if the measures could not be completed at the beginning, the subjects «analizarán la procedencia de comunicar por indicio dicha circunstancia, en los términos del artículo 18 de la Ley 10/2010, de 28 de abril, previa realización del examen especial» -/
def course (alreadyClient : Bool) : Obstacle → Course
  | .nothing | .bearerSharesResolved | .conversionOfBearerShares => .goOn
  | _ => if alreadyClient then .endAndExamine else .refuseAndExamine

/-- [L:2010:10 art. 7] «no conllevará, salvo que medie enriquecimiento injusto, ningún tipo de responsabilidad para los sujetos obligados» -/
def liableForRefusal (unjustEnrichment : Bool) : Bool := unjustEnrichment

/-! ## Customers at a distance -/

structure RemoteCustomer where
  qualifiedSignature : Bool
  /-- A copy of the identity document issued by a notary or other *fedatario público*. -/
  certifiedCopy : Bool
  /-- From an account of the same customer in Spain, the European Union or an equivalent third country. -/
  firstDepositFromOwnAccount : Bool
  /-- A procedure (such as video) that meets the published general authorisations. -/
  authorisedProcedure : Bool
  /-- What the customer said and other information disagree. -/
  discrepancies : Bool

/-- [L:2010:10 art. 12] «siempre que concurra alguna de las siguientes circunstancias» «Cuando se aprecien discrepancias entre los datos facilitados por el cliente y otra información accesible o en poder del sujeto obligado, será preceptivo proceder a la identificación presencial.»
[RD:2014:304 art. 21] «siempre que dicha copia esté expedida por un fedatario público» «El primer ingreso proceda de una cuenta a nombre del mismo cliente» «otros procedimientos seguros de identificación de clientes en operaciones no presenciales» -/
def RemoteCustomer.accepted (c : RemoteCustomer) : Bool :=
  !c.discrepancies && (c.qualifiedSignature || c.certifiedCopy || c.firstDepositFromOwnAccount || c.authorisedProcedure)

/-- An operator of games on the internet must also check that the means of payment is the player's own.
[RD:2014:304 art. 21] «requerirá la comprobación de que el titular del medio de pago usado en depósitos y retiradas es el titular de la cuenta de juego.» Since 28 October 2026; players registered before may be checked until 28 April 2027, and cannot take out prizes before (first transitional provision of the decree that brought the rule, RD 813/2026). -/
def onlinePlayerAccepted (c : RemoteCustomer) (paymentMeansInOwnName : Bool) : Bool := c.accepted && paymentMeansInOwnName

/-- Last day to obtain a copy of the identity document; `none`: with a qualified signature it is not needed. The other documents of due diligence are due within the month in any case.
[L:2010:10 art. 12] «En este caso no será necesaria la obtención de la copia del documento» «en el plazo de un mes desde el establecimiento de la relación de negocio, los sujetos obligados deberán obtener de estos clientes una copia de los documentos necesarios para practicar la diligencia debida» -/
def identityCopyDue (begun : Date) (qualifiedSignature : Bool) : Option Date :=
  if qualifiedSignature then none else some (civilExpiry begun (.months 1))

/-! ## Less and more than the normal measures -/

inductive Product where
  | lifeInsuranceYearly (premium : NatCents)
  | lifeInsuranceSingle (premium : NatCents)
  /-- Life insurance that covers only death. -/
  | deathCoverOnly
  /-- Electronic money that cannot be loaded again. -/
  | prepaid (stored : NatCents) (boughtWithCash : Bool)
  | rechargeable (perYear redeemedInYear : NatCents) (boughtWithCash : Bool)
  | tourismCommission (amount : NatCents)
  | consumerCredit (amount : NatCents) (repaidOnlyFromDebtorsAccount : Bool)
  | creditCard (limit : NatCents) (repaidOnlyFromClientsAccount : Bool)
  /-- Pension plan or like instrument of art. 51 of the income tax act, or a group insurance for pension commitments that meets the conditions of number c). -/
  | pension (cashOnlyAsInPensionPlans canSecureLoan : Bool)
  /-- Postal order of a public administration or of the postal service itself. -/
  | officialPostalOrder
  /-- For the lenders of a syndicated loan that are not its agent bank; `agentInUnionOrEquivalent`: the seat of that bank. -/
  | syndicatedLoan (agentInUnionOrEquivalent : Bool)
  | other
  deriving DecidableEq, Repr

/-- [RD:2014:304 art. 16] «cuya prima anual no exceda de 1.000 euros o cuya prima única no exceda de 2.500 euros» «cuando no pueda recargarse y el importe almacenado no exceda de 250 euros o cuando, en caso de que pueda recargarse, el importe total disponible en un año natural esté limitado a 2.500 euros, salvo cuando el titular del dinero electrónico solicite el reembolso de una cantidad igual o superior a 1.000 euros en el curso de ese mismo año natural» «Se excluye el dinero electrónico emitido contra entrega de los medios de pago» «reservas en el sector turístico que no superen los 1.000 euros» «Los contratos de crédito al consumo por importe inferior a 2.500 euros» «Los contratos de tarjeta de crédito cuyo límite no supere los 5.000 euros» «cuando la liquidez se encuentre limitada a los supuestos contemplados en la normativa de planes y fondos de pensiones y no puedan servir de garantía para un préstamo» «Los giros postales de las Administraciones Públicas» «Los préstamos sindicados en los que el banco agente sea una entidad de crédito domiciliada en la Unión Europea o en países terceros equivalentes» -/
def Product.simple : Product → Bool
  | .lifeInsuranceYearly p => decide (p ≤ euros 1000)
  | .lifeInsuranceSingle p => decide (p ≤ euros 2500)
  | .deathCoverOnly => true
  | .prepaid s cash => decide (s ≤ euros 250) && !cash
  | .rechargeable y r cash => decide (y ≤ euros 2500 ∧ r < euros 1000) && !cash
  | .tourismCommission a => decide (a ≤ euros 1000)
  | .consumerCredit a own => decide (a < euros 2500) && own
  | .creditCard l own => decide (l ≤ euros 5000) && own
  | .pension limited loan => limited && !loan
  | .officialPostalOrder => true
  | .syndicatedLoan agent => agent
  | .other => false

inductive Customer where
  | publicBody | companyOfPublicBody
  /-- A supervised financial institution of the Union or an equivalent country, or its branch. -/
  | supervisedFinancial
  | supervisedPaymentInstitution
  | listedCompany
  | other
  deriving DecidableEq, Repr

/-- [RD:2014:304 art. 15] «Las entidades de derecho público de los Estados miembros de la Unión Europea o de países terceros equivalentes.» «Las entidades financieras, exceptuadas las entidades de pago» «Las sociedades cotizadas cuyos valores se admitan a negociación en un mercado regulado» -/
def Customer.simple : Customer → Bool
  | .publicBody | .companyOfPublicBody | .supervisedFinancial | .listedCompany => true
  | .supervisedPaymentInstitution | .other => false

/-- [RD:2014:304 art. 17] «No podrán aplicarse medidas simplificadas de diligencia debida o, en su caso, cesará la aplicación de las mismas cuando concurran o surjan indicios o certeza de blanqueo de capitales o de financiación del terrorismo o riesgos superiores al promedio.» -/
def simplifiedAllowed (c : Customer) (p : Product) (signsOfLaundering aboveAverageRisk : Bool) : Bool :=
  (c.simple || p.simple) && !signsOfLaundering && !aboveAverageRisk

inductive Risk where
  | privateBanking
  /-- Alone or added up over the calendar quarter. -/
  | remittance (amount : NatCents)
  | currencyExchange (amount : NatCents)
  | companyWithBearerShares | riskCountry | readyMadeCompany
  | nothingSpecial
  deriving DecidableEq, Repr

/-- [RD:2014:304 art. 19] «Servicios de banca privada.» «Operaciones de envío de dinero cuyo importe, bien singular, bien acumulado por trimestre natural supere los 3.000 euros.» «Operaciones de cambio de moneda extranjera cuyo importe, bien singular, bien acumulado por trimestre natural supere los 6.000 euros.» «sociedades con acciones al portador» «países, territorios o jurisdicciones de riesgo» «Transmisión de acciones o participaciones de sociedades preconstituidas.»

A subject's own risk analysis can add cases; it cannot take these away. -/
def Risk.enhanced : Risk → Bool
  | .remittance a => decide (euros 3000 < a)
  | .currencyExchange a => decide (euros 6000 < a)
  | .nothingSpecial => false
  | _ => true

/-! ## Persons with public responsibility -/

inductive Post where
  | governmentMember | memberOfParliament | judgeOfHighestCourt | ambassador | seniorOfficer
  | boardOfPublicCompany | leaderOfParliamentaryParty | seniorStateOfficial
  /-- Of a court of auditors or the board of a central bank. -/
  | courtOfAuditorsOrCentralBank
  /-- Director, deputy director or board member of an international organisation, or an important function in one accredited in Spain. -/
  | internationalOrganisation
  /-- Senior leader of a party with seats in a regional parliament. -/
  | leaderOfRegionalParty
  /-- Senior leader of a party with seats in the council of this municipality. -/
  | leaderOfLocalParty (inhabitants : Nat) (capitalOfProvinceOrRegion : Bool)
  | regionalGovernmentOrDeputy
  /-- Mayor or councillor of a municipality. -/
  | localCouncil (inhabitants : Nat) (capitalOfProvinceOrRegion : Bool)
  | leaderOfUnionOrEmployers
  /-- A public employee of a middle or lower level. -/
  | ordinaryEmployee
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 14] «los jefes de Estado, jefes de Gobierno, ministros u otros miembros de Gobierno, secretarios de Estado o subsecretarios; los parlamentarios; los magistrados de tribunales supremos» «los alcaldes, concejales» «de los municipios capitales de provincia, o de Comunidad Autónoma y de las Entidades Locales de más de 50.000 habitantes, así como los cargos de alta dirección de partidos políticos con representación en dichas circunscripciones.» «los miembros de tribunales de cuentas o de consejos de bancos centrales» «Los cargos de alta dirección en organizaciones sindicales o empresariales españolas.» «Ninguna de las categorías previstas en los apartados anteriores incluirá empleados públicos de niveles intermedios o inferiores.» -/
def Post.isPublic : Post → Bool
  | .localCouncil n capital | .leaderOfLocalParty n capital => capital || decide (50000 < n)
  | .ordinaryEmployee => false
  | _ => true

inductive Tie where
  | self | spouse | stablePartner | parent | child | partnerOfChild
  | brotherOrSister | grandchild
  /-- Known to own or control a company or trust together with that person, to have other close business relations with them, or to hold one set up for them. -/
  | closeAssociate
  | stranger
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 14] «los familiares y allegados de las personas con responsabilidad pública» «el cónyuge o la persona ligada de forma estable por análoga relación de afectividad, así como los padres e hijos, y los cónyuges o personas ligadas a los hijos de forma estable por análoga relación de afectividad» «Se considerará allegado toda persona física de la que sea notorio» -/
def Tie.reached : Tie → Bool
  | .self | .spouse | .stablePartner | .parent | .child | .partnerOfChild | .closeAssociate => true
  | .brotherOrSister | .grandchild | .stranger => false

/-- Are authorisation by the management, inquiry into the origin of the wealth and close monitoring due on `today`? After the two years the subject decides by the remaining risk.
[L:2010:10 art. 14] «Obtener la autorización del inmediato nivel directivo, como mínimo, para establecer o mantener relaciones de negocios.» «continuarán aplicando las medidas previstas en este artículo por un periodo de dos años» -/
def politicianMeasures (p : Post) (t : Tie) (leftOffice : Option Date) (today : Date) : Bool :=
  p.isPublic && t.reached && match leftOffice with
    | none => true
    | some d => decide (today ≤ civilExpiry d (.years 2))

/-- The daughter-in-law of a deputy is reached, the brother is not. -/
theorem daughter_in_law_but_not_brother (today : Date) :
    politicianMeasures .memberOfParliament .partnerOfChild none today = true ∧
    politicianMeasures .memberOfParliament .brotherOrSister none today = false := by simp [politicianMeasures, Post.isPublic, Tie.reached]

/-- A mayor of a town of exactly 50,000 that is no capital is not reached. -/
theorem small_town_mayor (t : Tie) (today : Date) :
    politicianMeasures (.localCouncil 50000 false) t none today = false := by simp [politicianMeasures, Post.isPublic]

/-! ## Examination, report, refusal to execute, silence -/

/-- `related`: what the written special examination found on the relation with laundering or terrorism. No amount is asked for, and an attempt is enough.
[L:2010:10 art. 17] «cualquier hecho u operación, con independencia de su cuantía»
[L:2010:10 art. 18] «cualquier hecho u operación, incluso la mera tentativa, respecto al que, tras el examen especial a que se refiere el artículo precedente, exista indicio o certeza»
[L:2010:10 art. 22] «Los abogados no estarán sometidos a las obligaciones establecidas en los artículos 7.3, 18 y 21 con respecto a la información que reciban de uno de sus clientes u obtengan sobre él al determinar la posición jurídica en favor de su cliente o desempeñar su misión de defender a dicho cliente» -/
def mustReport (lawyersDefenceInformation : Bool) (related : Finding) : Option Bool :=
  if lawyersDefenceInformation then some false else related.decide true false

inductive Execution where
  | free | abstain
  /-- Carry it out, and report at once with the reasons. -/
  | executeAndReportAtOnce
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 19] «Los sujetos obligados se abstendrán de ejecutar cualquier operación de las señaladas en el artículo precedente. No obstante, cuando dicha abstención no sea posible o pueda dificultar la investigación, los sujetos obligados podrán ejecutar la operación, efectuando inmediatamente una comunicación» -/
def execution (reportable abstentionImpossible wouldHamperInvestigation : Bool) : Execution :=
  if !reportable then .free else if abstentionImpossible || wouldHamperInvestigation then .executeAndReportAtOnce else .abstain

/-- [L:2010:10 art. 18] «Los directivos o empleados de los sujetos obligados podrán comunicar directamente al Servicio Ejecutivo de la Comisión» «en los casos en que, habiendo sido puestas de manifiesto internamente, el sujeto obligado no hubiese informado al directivo o empleado comunicante del curso dado a su comunicación» -/
def employeeMayReportDirectly (raisedInternally toldOfOutcome : Bool) : Bool := raisedInternally && !toldOfOutcome

/-- [L:2010:10 art. 23] «La comunicación de buena fe de información a las autoridades competentes» «no implicará para los sujetos obligados, sus directivos o empleados ningún tipo de responsabilidad» -/
def liableForReport (goodFaith : Bool) : Option Bool := if goodFaith then some false else none

inductive Hearer where
  | client | thirdParty | authority | criminalInvestigation
  /-- Another obliged subject of the same group. -/
  | sameGroup
  /-- Accountants, tax advisers, lawyers in one firm or network. -/
  | sameNetwork
  /-- Same client and same operation, same professional category, equal duties of secrecy; between financial institutions, or between accountants, tax advisers and lawyers. -/
  | sameOperation
  deriving DecidableEq, Repr

inductive Seat where
  | unionOrEquivalent
  /-- Another third country; is it one where the group applies policies that meet the Act? -/
  | otherCountry (groupPolicies : Bool)
  deriving DecidableEq, Repr

/-- The exception for groups, read alone.
[L:2010:10 art. 24] «La comunicación de información entre sujetos obligados que pertenezcan al mismo grupo.» «Esta excepción es aplicable a la comunicación de información con sujetos obligados domiciliados en terceros países, siempre que se aplique en ellos políticas y procedimientos de grupo que cumplan con los requisitos establecidos en esta ley.» -/
def groupException : Hearer → Seat → Bool
  | .sameGroup, .unionOrEquivalent => true
  | .sameGroup, .otherCountry policies => policies
  | _, _ => false

/-- May it be told that a report was made or an operation is examined? The closing prohibition on countries that are not equivalent is applied to all exceptions.
[L:2010:10 art. 24] «no revelarán al cliente ni a terceros que se ha comunicado información al Servicio Ejecutivo de la Comisión, o que se está examinando o puede examinarse alguna operación» «Esta prohibición no incluirá la revelación a las autoridades competentes» «Queda prohibida la comunicación de información con personas o entidades domiciliadas en países terceros no calificados como equivalentes» -/
def mayTell (h : Hearer) (seat : Seat) : Bool :=
  match h with
  | .client | .thirdParty => false
  | .authority | .criminalInvestigation => true
  | .sameGroup | .sameNetwork | .sameOperation => decide (seat = .unionOrEquivalent)

/-- FINDING: article 24.2 lets a group share its reports with members in third countries that apply the policies of the group, and its last paragraph forbids sharing with anybody seated in a third country that is not equivalent, without an exception for groups. The group exception for third countries is thus empty wherever it would be needed. The code follows the prohibition. -/
theorem group_exception_forbidden_again :
    groupException .sameGroup (.otherCountry true) = true ∧ mayTell .sameGroup (.otherCountry true) = false := by decide

/-- [L:2010:10 art. 24] «intenten disuadir a un cliente de una actividad ilegal, ello no constituirá revelación»; only for accountants, tax advisers, lawyers and the like (letters m and ñ). -/
def mayDissuade (s : Subject) : Bool := decide (s.letter = 13 ∨ s.letter = 15)

/-- A bank that talks the client out of the operation is not protected by the rule, a tax adviser is. -/
theorem banks_may_not_dissuade : mayDissuade .taxAdviser = true ∧ mayDissuade .bank = false := by decide

inductive Movement where
  /-- Coins, notes, traveller's cheques, bearer cheques of banks. -/
  | cash (throughClientsAccount : Bool)
  | cashRemittance
  /-- With residents of a country designated by order, or a transfer to or from it. -/
  | designatedCountry
  /-- Declared under article 34. -/
  | declaredCash
  | other
  deriving DecidableEq, Repr

/-- Monthly report without any suspicion. Who has nothing to report says so every six months.
[RD:2014:304 art. 27] «comunicarán mensualmente» «con excepción de las que sean objeto de abono o cargo en la cuenta de un cliente, por importe superior a 30.000 euros» «por importe superior a 1.500 euros» «siempre que el importe de las referidas operaciones sea superior a 30.000 euros» «Las operaciones que supongan movimientos de medios de pago sujetos a declaración obligatoria» «Quedan exceptuados de la obligación de comunicación sistemática los corredores de seguros» «las empresas de asesoramiento financiero y los sujetos obligados mencionados en los párrafos k) a y), ambos inclusive» -/
def monthlyReport (s : Subject) (m : Movement) (amount : NatCents) : Bool :=
  !(decide (s = .insuranceBroker ∨ s = .financialAdviser ∨ (11 ≤ s.letter ∧ s.letter ≤ 26))) && match m with
    | .cash throughAccount => !throughAccount && decide (euros 30000 < amount)
    | .cashRemittance => decide (euros 1500 < amount)
    | .designatedCountry => decide (euros 30000 < amount)
    | .declaredCash => true
    | .other => false

/-! ## Records -/

/-- Last day on which the documents must be kept; then they are deleted.
[L:2010:10 art. 25] «durante un periodo de diez años desde la terminación de la relación de negocios o la ejecución de la operación» «procediendo tras el mismo a su eliminación» -/
def keepUntil (ended : Date) : Date := civilExpiry ended (.years 10)

inductive Reader where
  | controlBody | legalDefence | otherStaff
  deriving DecidableEq, Repr

/-- [L:2010:10 art. 25] «Transcurridos cinco años desde la terminación de la relación de negocios o la ejecución de la operación ocasional, la documentación conservada únicamente será accesible por los órganos de control interno del sujeto obligado, con inclusión de las unidades técnicas de prevención, y, en su caso, aquellos encargados de su defensa legal.» -/
def mayRead (r : Reader) (ended today : Date) : Bool :=
  decide (today ≤ civilExpiry ended (.years 5)) || (decide (today ≤ keepUntil ended) && r != .otherStaff)

/-- A sales clerk of the bank can open the file in the fifth year and not in the sixth; the control body still can. -/
theorem file_closed_after_five_years :
    mayRead .otherStaff ⟨2020, 3, 10⟩ ⟨2025, 3, 10⟩ = true ∧ mayRead .otherStaff ⟨2020, 3, 10⟩ ⟨2025, 3, 11⟩ = false ∧
    mayRead .controlBody ⟨2020, 3, 10⟩ ⟨2025, 3, 11⟩ = true ∧ mayRead .controlBody ⟨2020, 3, 10⟩ ⟨2030, 3, 11⟩ = false := by decide

/-! ## Internal control by size -/

/-- Staff with agents included; turnover and balance of a year. -/
structure Size where
  staff : Nat
  turnover : NatCents
  balance : NatCents

def Size.within (s : Size) (staffBelow : Nat) (money : NatCents) : Bool :=
  decide (s.staff < staffBelow ∧ (s.turnover ≤ money ∨ s.balance ≤ money))

/-- An obliged subject, and the group it belongs to, if any. Of the group only the companies that are obliged subjects themselves count.
[RD:2014:304 art. 36] «se tendrán en consideración únicamente aquellas filiales o sucursales del grupo que tengan la consideración de sujetos obligados» -/
structure Firm where
  subject : Subject
  size : Size
  group : Option Size
  /-- *Empresario o profesional individual*. -/
  individual : Bool

def Firm.small (f : Firm) (staffBelow : Nat) (money : NatCents) : Bool :=
  f.size.within staffBelow money && match f.group with
    | none => true
    | some g => g.within staffBelow money

/-- Freed from the written policies, risk analysis, manual, external examination and training plan; the duties to customers, reports and records stay, and the representative must have had external training. Notaries and registrars follow the policies of their central bodies.
[RD:2014:304 art. 31] «Los corredores de seguros y los sujetos obligados comprendidos en los apartados i) a u), ambos inclusive, del artículo 2.1» «ocupen a menos de 10 personas y cuyo volumen de negocios anual o cuyo balance general anual no supere los 2 millones de euros, quedan exceptuados de las obligaciones referidas en este artículo y en los artículos 32, 33, 38 y 39» «no serán aplicables a los sujetos obligados integrados en un grupo empresarial que supere dichas cifras ni a los sujetos obligados comprendidos en el artículo 2.1 n)» -/
def Firm.freedFromProcedures (f : Firm) : Bool :=
  f.subject.wholeAct && decide (f.subject = .insuranceBroker ∨ (9 ≤ f.subject.letter ∧ f.subject.letter ≤ 22 ∧ f.subject.letter ≠ 14)) && f.small 10 (euros 2000000)

/-- Without it, the representative before the executive service does its work. Subjects who are bound only by articles of their own (letters v to y) need none.
[RD:2014:304 art. 35] «La constitución de un órgano de control interno no será preceptiva en los sujetos obligados comprendidos en el apartado i) y siguientes del artículo 2.1 de la Ley 10/2010, de 28 de abril, y en los corredores de seguros cuando, con inclusión de los agentes, ocupen a menos de 50 personas y cuyo volumen de negocios anual o cuyo balance general anual no supere los 10 millones de euros» -/
def Firm.needsControlBody (f : Firm) : Bool :=
  f.subject.wholeAct && !(decide (f.subject = .insuranceBroker ∨ 9 ≤ f.subject.letter) && f.small 50 (euros 10000000))

/-- Since 28 October 2026 a representative is needed in every size. `newlyBound`: of letters i) to u), fewer than ten persons and no more than two million euros of turnover or balance; these have until 28 July 2027 (second transitional provision of RD 813/2026, nine months). -/
def Firm.needsRepresentative (f : Firm) (newlyBound : Bool) (today : Date) : Bool :=
  f.subject.wholeAct && (!newlyBound || decide (⟨2027, 7, 28⟩ < today))

/-- FINDING: [RD:2014:304 art. 35] «Los sujetos obligados designarán un representante ante el Servicio Ejecutivo de la Comisión» has no exemption by size any more, but [RD:2014:304 art. 26] still says what is to be done by «los sujetos obligados eximidos de la obligación de nombramiento de representante». After the transitional time nobody with all the duties of the Act is in that group. -/
theorem nobody_exempt_from_representative (f : Firm) (n : Bool) (d : Date) (h : f.subject.wholeAct = true) (k : (⟨2027, 7, 28⟩ : Date) < d) :
    f.needsRepresentative n d = true := by simp [Firm.needsRepresentative, h, k]

/-- [RD:2014:304 art. 35] «cuyo volumen de negocios anual exceda de 50 millones de euros o cuyo balance general anual exceda de 43 millones de euros, contarán con una unidad técnica» -/
def Firm.needsTechnicalUnit (f : Firm) : Bool := f.subject.wholeAct && decide (euros 50000000 < f.size.turnover ∨ euros 43000000 < f.size.balance)

/-- The yearly examination as the Act states it.
[L:2010:10 art. 28] «serán objeto de examen anual por un experto externo» «La obligación establecida en este artículo no será exigible a los empresarios o profesionales individuales.» -/
def Firm.examinationByAct (f : Firm) : Bool := f.subject.wholeAct && !f.individual

/-- The yearly examination with the exemption of the regulation.
[RD:2014:304 art. 31] «quedan exceptuados de las obligaciones referidas en este artículo y en los artículos 32, 33, 38 y 39» -/
def Firm.examinationByRegulation (f : Firm) : Bool := f.examinationByAct && !f.freedFromProcedures

private def smallAgency : Firm := ⟨.agentInSales, ⟨4, euros 300000, euros 150000⟩, none, false⟩

/-- FINDING: a limited company with four estate agents owes the yearly external examination by article 28 of the Act, whose only exemption is for individuals, and does not owe it by article 31.1 of the regulation. The Act lets the regulation make exemptions from policies, admission policy and manual (26.7), and article 28 has no such permission. This rests on reading 26.7, which names articles 26.1, 26.2 and 26.5, as the only permission. -/
theorem examination_waived_by_regulation_only :
    smallAgency.examinationByAct = true ∧ smallAgency.examinationByRegulation = false := by decide

/-- Whoever is freed from the procedures also needs no control body. -/
theorem freed_needs_no_body (f : Firm) (h : f.freedFromProcedures = true) : f.needsControlBody = false := by
  have within : ∀ s : Size, s.within 10 (euros 2000000) = true → s.within 50 (euros 10000000) = true := by
    intro s h
    simp only [Size.within, decide_eq_true_eq] at *
    unfold euros NatCents at *
    omega
  have small : f.small 10 (euros 2000000) = true → f.small 50 (euros 10000000) = true := by
    unfold Firm.small
    cases f.group with
    | none => simpa using within f.size
    | some g =>
      simp only [Bool.and_eq_true]
      exact fun h => ⟨within _ h.1, within _ h.2⟩
  simp only [Firm.freedFromProcedures, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : (decide (f.subject = .insuranceBroker ∨ 9 ≤ f.subject.letter) && f.small 50 (euros 10000000)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1.2.imp id (fun k => k.1), small h.2⟩
  simp only [Firm.needsControlBody, e, Bool.not_true, Bool.and_false]

/-- A small bank is never freed, and neither is a small provider of crypto services; but the latter needs no control body. -/
theorem size_does_not_help_financial (n : Size) :
    (Firm.mk .bank n none false).freedFromProcedures = false ∧ (Firm.mk .bank n none false).needsControlBody = true ∧
    (Firm.mk .cryptoProvider n none false).freedFromProcedures = false ∧
    (Firm.mk .cryptoProvider ⟨5, euros 100000, euros 50000⟩ none false).needsControlBody = false := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> simp [Firm.freedFromProcedures, Firm.needsControlBody, Subject.wholeAct, Subject.obliged, Subject.letter]

/-- [L:2010:10 art. 28] «aquellas personas físicas que les hayan prestado o presten cualquier otra clase de servicios retribuidos durante los tres años anteriores o posteriores a la emisión del informe» -/
def expertAllowed (report otherPaidService : Date) : Bool :=
  decide (otherPaidService.addYears 3 < report ∨ report.addYears 3 < otherPaidService)

/-! ## Traders in goods, foundations -/

/-- A trader in goods who is not on the list for another reason. The payment by non-residents only; the ceiling for cash is a separate rule.
[L:2010:10 art. 38] «quedarán sujetas a las obligaciones establecidas en los artículos 3, 17, 18, 19, 21, 24 y 25 respecto de las transacciones en que los cobros o pagos se efectúen por personas físicas no residentes con los medios de pago a que se refiere el artículo 34.2 de esta ley y por importe superior a 10.000 euros» -/
def traderBound (nonResidentIndividual inMeansOfPayment : Bool) (amount : NatCents) : Bool :=
  nonResidentIndividual && inMeansOfPayment && decide (euros 10000 < amount)

/-- The paragraph of article 34 that defines means of payment.
[L:2010:10 art. 34] «3. A los efectos de esta ley se entenderá por medios de pago» -/
def definitionParagraph : Nat := 3

/-- The paragraph that articles 38 of the Act and 16 e) of the regulation cite for it.
[RD:2014:304 art. 16] «los medios de pago a que se refiere el artículo 34.2.a) de la Ley 10/2010» -/
def citedParagraph : Nat := 2

/-- FINDING: the definition of means of payment moved from 34.2 to 34.3 in 2021. Article 34.2 is now on money sent without a carrier, and both the rule for traders in goods and the exclusion for electronic money bought with cash still cite it. The code reads them as references to the definition. -/
theorem outdated_reference : citedParagraph ≠ definitionParagraph := by decide

/-- Must the foundation or association keep the name of this giver or receiver, by the Act?
[L:2010:10 art. 39] «todas las fundaciones conservarán durante el plazo establecido en el artículo 25 registros con la identificación de todas las personas que aporten o reciban a título gratuito fondos o recursos de la fundación» «Lo dispuesto en los párrafos anteriores será asimismo de aplicación a las asociaciones» -/
def namedByAct (freeOfCharge : Bool) : Bool := freeOfCharge

inductive Charity where
  /-- Above-average inherent risk in the analysis of the sector, or activity in countries at risk of terrorist financing. -/
  | higherRisk
  | other
  deriving DecidableEq, Repr

/-- The same by the regulation since 28 October 2026; the others follow only their accounting rules. `channelPossible`: the money can be passed through obliged subjects such as banks. If single givers cannot be named, the group of givers is.
[RD:2014:304 art. 42] «para aquellas transacciones con un importe superior a 1000 euros, en aquellos casos en los que no sea posible la utilización de los mecanismos contemplados en la letra g) del apartado 3» «Para el resto de las asociaciones y fundaciones» «la identificación y conservación de los registros se realizará de acuerdo con las obligaciones en materia de contabilidad y documentación establecidas en su normativa específica» -/
def namedByRegulation (c : Charity) (amount : NatCents) (channelPossible : Bool) : Bool :=
  decide (c = .higherRisk ∧ euros 1000 < amount) && !channelPossible

/-- FINDING: article 39 of the Act wants a register of all who give to or receive from all foundations and associations. The regulation, as in force since 28 October 2026, keeps this only for those of higher risk and above 1,000 euros. The Act has no threshold, and lets the regulation extend duties to them, not reduce them. -/
theorem small_gift_named_by_act_only (c : Charity) (channelPossible : Bool) :
    namedByAct true = true ∧ namedByRegulation c (euros 1000) channelPossible = false := by
  cases c <;> cases channelPossible <;> decide

/-- Whether somebody may sit on the board, be treasurer, manager or owner of a foundation or association without a procedure that controls the risk.
[RD:2014:304 art. 42] «velarán por que ninguna persona que haya sido condenada por delitos contra el patrimonio, contra el orden socioeconómico, contra la Hacienda Pública y la Seguridad Social, contra la Administración Pública y de falsedades y de financiación de terrorismo sea titular real, directivo, tesorero, o forme parte de los órganos de gobierno o representación de estas organizaciones o, alternativamente, establecerán procedimientos que garanticen el control del riesgo derivado de tal circunstancia.» -/
def mayServeCharity (convictedOfListedCrime riskProcedure : Bool) : Bool := !convictedOfListedCrime || riskProcedure

/-! ## Infractions and sanctions -/

inductive Breach where
  /-- No report; did an employee or manager raise the suspicion internally? -/
  | notReported (raisedInternally : Bool)
  /-- Told the client or a third party. -/
  | disclosure
  | obstruction (writtenRequest : Bool)
  /-- Identification, owner, purpose, monitoring, existing customers, enhanced measures, records. -/
  | dueDiligenceOrRecords
  | noSpecialExamination | executedAnyway | noManualOrPolicies | noExternalExamination | noTraining
  /-- Information or cooperation refused after a written request, of the Commission itself or of one of its support bodies. -/
  | requestIgnored (ofCommission : Bool)
  /-- A business relationship or operation that the Act forbids. -/
  | prohibitedBusiness
  /-- Corrective measures ordered by the Standing Committee not taken; `wilful`: with a deliberately rebellious will. -/
  | correctiveMeasuresIgnored (wilful : Bool)
  /-- The representative was not proposed, or the control body not set up. -/
  | noRepresentativeOrBody
  /-- A foundation or association breaks article 39. -/
  | charityRegister
  /-- Cash carried without the declaration of article 34; the fine is another: `cashDeclarationFine`. -/
  | cashNotDeclared
  /-- A duty of the Act that neither list names. -/
  | other
  deriving DecidableEq, Repr

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- `finedForSameBefore`: a final sanction for the same type in the last five years. `isolated`: merely occasional by the share of failures in the sample, and no signs of laundering; the authority then *may* treat the breach as minor, and the code gives that lower degree.
[L:2010:10 art. 51] «cuando algún directivo o empleado del sujeto obligado hubiera puesto de manifiesto internamente la existencia de indicios o la certeza» «El incumplimiento de la prohibición de revelación establecida en el artículo 24» «siempre que medie requerimiento del personal actuante expreso y por escrito al respecto» «La comisión de una infracción grave cuando durante los cinco años anteriores hubiera sido impuesta al sujeto obligado sanción firme en vía administrativa por el mismo tipo de infracción.»
«cuando medie requerimiento escrito de la Comisión de Prevención del Blanqueo de Capitales e Infracciones Monetarias.» «cuando concurra una voluntad deliberadamente rebelde al cumplimiento.»
[L:2010:10 art. 52] «cuando medie requerimiento escrito de uno de los órganos de apoyo» «El establecimiento o mantenimiento de relaciones de negocio o la ejecución de operaciones prohibidas.» «El incumplimiento por fundaciones o asociaciones de las obligaciones establecidas en el artículo 39.» «Salvo que concurran indicios o certeza de blanqueo de capitales o de financiación del terrorismo, las infracciones tipificadas en las letras a), b), c), d), e), f) y l) del apartado anterior podrán ser calificadas como leves cuando el incumplimiento del sujeto obligado deba considerarse como meramente ocasional o aislado»
[L:2010:10 art. 53] «aquellos incumplimientos de obligaciones establecidas específicamente en la presente Ley que no constituyan infracción muy grave o grave» -/
def Breach.gravity (b : Breach) (isolated finedForSameBefore : Bool) : Gravity :=
  match b with
  | .notReported true | .disclosure | .obstruction true | .requestIgnored true | .correctiveMeasuresIgnored true => .verySerious
  | .other => .minor
  | .dueDiligenceOrRecords => if isolated then .minor else if finedForSameBefore then .verySerious else .serious
  | _ => if finedForSameBefore then .verySerious else .serious

/-- Ignoring the warning of an employee makes the same silence graver. -/
theorem ignored_warning_is_graver :
    (Breach.notReported false).gravity false false = .serious ∧ (Breach.notReported true).gravity false false = .verySerious := by decide

/-- What the maximum of the fine depends on. -/
structure Stakes where
  /-- Of a member of a group that must consolidate: the turnover of the last consolidated accounts. -/
  annualTurnover : NatCents
  operation : NatCents
  /-- `none`: the profit cannot be determined. -/
  profit : Option NatCents

/-- Least and greatest fine for the obliged subject. For very serious and serious breaches it always comes together with another sanction, such as a public reprimand or the suspension of the licence. Not for cash that was not declared: `cashDeclarationFine`.
[L:2010:10 art. 56] «Multa cuyo importe mínimo será de 150.000 euros y cuyo importe máximo ascenderá hasta la mayor de las siguientes cifras: el 10 por ciento del volumen de negocios anual total del sujeto obligado, el duplo del contenido económico de la operación, el quíntuplo del importe de los beneficios derivados de la infracción, cuando dichos beneficios puedan determinarse o 10.000.000 euros.»
[L:2010:10 art. 57] «Multa cuyo importe mínimo será de 60.000 euros» «el tanto del contenido económico de la operación, más un 50 por ciento, el triple del importe de los beneficios derivados de la infracción, cuando dichos beneficios puedan determinarse, o 5.000.000 euros»
[L:2010:10 art. 58] «Multa por importe de hasta 60.000 euros.» -/
def fine (g : Gravity) (s : Stakes) : NatCents × NatCents :=
  match g with
  | .verySerious => (euros 150000, max (max (s.annualTurnover / 10) (2 * s.operation)) (max (5 * s.profit.getD 0) (euros 10000000)))
  | .serious => (euros 60000, max (max (s.annualTurnover / 10) (s.operation * 3 / 2)) (max (3 * s.profit.getD 0) (euros 5000000)))
  | .minor => (0, euros 60000)

/-- Least and greatest fine for cash carried without a declaration, by the sum carried.
[L:2010:10 art. 57] «Multa, cuyo importe mínimo será de 600 euros y cuyo importe máximo podrá ascender hasta el 50 por ciento del valor de los medios de pago empleados.» -/
def cashDeclarationFine (carried : NatCents) : NatCents × NatCents := (euros 600, carried / 2)

/-- What a former partner of a dissolved company pays of its fine at most.
[L:2010:10 art. 55] «los antiguos socios responderán solidariamente de las sanciones administrativas pecuniarias impuestas hasta el límite de lo que hubieran recibido como cuota de liquidación» -/
def formerPartnerOwes (fine_ liquidationShare : NatCents) : NatCents := min fine_ liquidationShare

/-- Even a tiny estate agency risks five million for a serious breach, whatever its turnover. -/
theorem maximum_never_small (s : Stakes) : euros 5000000 ≤ (fine .serious s).2 ∧ euros 10000000 ≤ (fine .verySerious s).2 := by
  simp only [fine, euros, NatCents]; omega

/-- A minor breach can cost at most what a serious one costs at least. -/
theorem fines_do_not_overlap (s t : Stakes) : (fine .minor s).2 ≤ (fine .serious t).1 := by simp [fine]

/-- Fine and longest ban for a director or manager who is responsible for the breach; for a serious one also for the external expert.
[L:2010:10 art. 54] «serán responsables de las infracciones cuando éstas sean imputables a su conducta dolosa o negligente»
[L:2010:10 art. 56] «Multa a cada uno de ellos por importe de entre 60.000 y 10.000.000 euros.» «por un plazo máximo de diez años»
[L:2010:10 art. 57] «Multa a cada uno de ellos por un importe mínimo de 3.000 euros y máximo de hasta 5.000.000 euros.» «por un plazo máximo de cinco años» -/
def directorSanction (g : Gravity) (wilfulOrNegligent : Bool) : Option (NatCents × NatCents × Nat) :=
  if !wilfulOrNegligent then none else match g with
    | .verySerious => some (euros 60000, euros 10000000, 10)
    | .serious => some (euros 3000, euros 5000000, 5)
    | .minor => none

/-- Last day before the infraction lapses. `from_`: the act; for due diligence the end of the business relationship; for records the end of the ten years.
[L:2010:10 art. 60] «Las infracciones muy graves y graves prescribirán a los cinco años, y las leves a los dos años» «En el caso de incumplimiento de las obligaciones de diligencia debida el plazo de prescripción se contará desde la fecha de terminación de la relación de negocios, y en el de conservación de documentos desde la expiración del plazo al que se refiere el artículo 25.» -/
def infractionLapses (g : Gravity) (from_ : Date) : Date :=
  civilExpiry from_ (.years (if g = .minor then 2 else 5))

/-- [L:2010:10 art. 60] «prescribirán a los tres años en caso de infracciones muy graves, a los dos años en caso de infracciones graves, y al año en caso de infracciones leves, contados desde la fecha de notificación de la resolución sancionadora» -/
def sanctionLapses (g : Gravity) (notified : Date) : Date :=
  civilExpiry notified (.years (match g with | .verySerious => 3 | .serious => 2 | .minor => 1))

/-- Papers thrown away can still be punished fifteen years after the customer left. -/
theorem lost_records_punished_for_fifteen_years :
    infractionLapses .serious (keepUntil ⟨2015, 6, 1⟩) = ⟨2030, 6, 1⟩ := by decide

end SpanishLaw.Business.MoneyLaundering
