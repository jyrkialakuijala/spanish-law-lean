import SpanishLaw.Business.ClientClassification
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Securities and money of clients: safeguarding, use, collateral, insolvency, guarantee funds

How the assets of clients are held apart, where they may be deposited, when they may be used, which collateral is barred with retail clients, what
happens in the insolvency of the firm, and what the investor guarantee fund and the deposit guarantee fund pay.

COVERS L:2023:6 176, 187-190
LEFT OUT L:2023:6 128: what each class of firm may do, see `Business/InvestmentServices`
COVERS RD:2023:813 6, 72, 74, 76-82, 86, 93, 95
LEFT OUT RD:2023:813 6: conditions of the European regulation on concentration
COVERS RD:2001:948 4-6, 13-14
COVERS RDL:2011:16 8-10
COVERS RD:1996:2606 4, 5-bis, 7-9
LEFT OUT L:2023:6 176: internal organisation, product approval and outsourcing, see `Business/ConflictsAndControl` and `Business/ProductGovernance`
LEFT OUT L:2023:6 187, 189: organisation of the investor fund, exclusion of a firm (the guarantee stays for what was invested until then)
LEFT OUT L:2023:6 188: duty of all Spanish investment and national advice firms to join the fund; branches
LEFT OUT RD:2023:813 72: exceptions of the ministerial order for issues of firms; money of clients is only touched as instrumental accounts
LEFT OUT RD:2023:813 80: letters on lack of cover at the day of settlement (paragraph 3)
LEFT OUT RD:2023:813 74: own-account purchases of portfolio managers
LEFT OUT RD:2023:813 95: information kept ready for the commission, the insolvency administrator and the resolution fund
LEFT OUT RD:2001:948 5, 6: insolvency terms older than the law of 2023, valuation of instruments without a market
LEFT OUT RD:2001:948 13: later claims stay possible, amounts not paid remain at the holders' disposal until they lapse
LEFT OUT RDL:2011:16 8, 9: procedure before the deposit fund
LEFT OUT RD:2001:948 4: countries without supervision or tax havens where the services were given, suspension of payment to suspects
LEFT OUT RD:1996:2606 7-bis: valuation without a market, representatives, time after revocation
LEFT OUT RDL:2005:5 4: persons of the law on financial collateral, cited for one exception
LEFT OUT RD:2023:813 66: capital, see `Business/InvestmentServices`
LEFT OUT RD:1996:2606 9-bis: data that banks send to the fund
LEFT OUT RD:1996:2606 4, 7, 8, 9: suspension of payment to suspects, interest, joint accounts, representatives, subrogation, foreign currency, in `Business/DepositGuarantee`; branches of foreign banks
Scope: articles 72 to 95 of the decree are not in its lists for banks (22.3) and fund managers (23), although articles 77 to 80 and 93 speak in general of any entity that provides investment services.
READING: the closed lists prevail; for those two the functions answer `none`, and what binds them is article 176.2.f) and 176.3.d) of the law.
-/

namespace SpanishLaw.Business.ClientAssets

open SpanishLaw.Core
open SpanishLaw.Business.ClientClassification (ClientClass ProviderKind)

/-! ## Keeping apart -/

/-- What the books and accounts of the firm must do. [RD:2023:813 art. 76] «salvo en el caso de que los clientes manifiesten su consentimiento expreso» the instruments are
    not used for own account; money is kept from own use «salvo en el caso de las entidades de crédito». [RD:2023:813 art. 77] «Deberán mantener los registros y cuentas necesarias para que puedan en todo momento y sin demora distinguir los
    activos de un cliente de los de los otros clientes y de sus propios activos.» «deberán conciliar regularmente sus cuentas y registros internos con los de los terceros en cuyo poder obren los
    activos de su clientela» «Que los instrumentos financieros de clientes depositados en un tercero se distingan de los que pertenezcan a la empresa de servicios de inversión y a dicho
    tercero.» «en una cuenta o cuentas identificadas por separado de aquellas en las que se contabilizan los fondos pertenecientes a la empresa de servicios de inversión» [RD:2023:813 art. 82]
    «designarán una única persona responsable con competencia específica» [RD:2023:813 art. 93] «un informe anual sobre la adecuación de las medidas adoptadas» -/
structure Safeguards where
  eachClientDistinguishableAtOnce : Bool
  ownAssetsApart : Bool
  thirdPartyAccountsNamedApart : Bool
  regularReconciliation : Bool
  oneResponsibleOfficer : Bool
  yearlyAuditorReport : Bool
  /-- Agreement with an entity outside the group for a transfer in block, or an exemption, or deposit with another custodian by agreement with the clients. -/
  blockTransferArranged : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 76] «alcancen acuerdos con otras entidades ajenas al grupo para que, a requerimiento de la CNMV, en el supuesto de que atraviesen dificultades financieras o se manifiesten dudas
    razonables sobre su viabilidad o sobre la adecuada protección de los inversores, puedan acordar el traspaso en bloque de los instrumentos financieros custodiados y del efectivo de su
    clientela» -/
def Safeguards.complete (s : Safeguards) (k : ProviderKind) : Option Bool :=
  if k.decreeBinds 76 then
    some (s.eachClientDistinguishableAtOnce && s.ownAssetsApart && s.thirdPartyAccountsNamedApart && s.regularReconciliation && s.oneResponsibleOfficer &&
      s.yearlyAuditorReport && s.blockTransferArranged)
  else none

/-- What the law itself asks of every provider that holds assets of clients, banks included. [L:2023:6 art. 176] «las medidas oportunas para salvaguardar los derechos de propiedad de sus clientes» «Los registros
    internos de la empresa deberán permitir conocer, en todo momento y sin demora, y especialmente en caso de insolvencia de la empresa, la posición de fondos de cada cliente» -/
def legalMinimumKept (ownershipSafeguarded positionOfEachClientKnownAtOnce : Bool) : Bool := ownershipSafeguarded && positionOfEachClientKnownAtOnce

/-- Whether the provider may hold assets of clients in its own name at all. [RD:2023:813 art. 74] «no podrán poseer u ostentar a su nombre ni los fondos ni los instrumentos financieros puestos a su
    disposición por su clientela para su gestión discrecional» [L:2023:6 art. 128] «Estas empresas no estarán autorizadas a tener fondos o valores de clientes» is said of portfolio managers and advice firms, and
    [RD:2023:813 art. 5] «que no estén autorizadas a tener fondos o valores de clientes» of national advice firms. A securities agency may only if its authorisation says so. For fund managers `none`: custody is among
    their services, but money of clients is not mentioned. -/
def mayHoldClientAssets (k : ProviderKind) (agencyAuthorisedForDeposit : Bool) : Option Bool :=
  match k with
  | .securitiesCompany | .creditInstitution => some true
  | .securitiesAgency => some agencyAuthorisedForDeposit
  | .portfolioManager | .adviceFirm | .nationalAdviceFirm => some false
  | .fundManager => none

/-! ## Money -/

/-- Where the money of clients may lie. -/
inductive Depositary where
  | centralBank
  /-- Bank authorised in a member state. -/
  | euBank
  /-- Bank authorised in a third state. -/
  | thirdStateBank
  /-- *Fondo del mercado monetario habilitado*. -/
  | qualifyingMoneyMarketFund
  | other
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 79] «deberán depositar inmediatamente los fondos que reciban de su clientela en una o varias cuentas abiertas en las siguientes entidades: a) Bancos centrales. b) Entidades de
    crédito autorizadas en los Estados miembros de la Unión Europea. c) Bancos autorizados en terceros Estados. d) Fondos del mercado monetario habilitados.» «el cliente podrá negarse en
    cualquier momento a que sus fondos se depositen en un fondo del mercado monetario, por lo que habrá de otorgar siempre su consentimiento expreso y previo. Dicho consentimiento podrá otorgarse
    con carácter general en el momento de celebrar el contrato» «informarán a la clientela de que los fondos colocados en un fondo del mercado monetario habilitado no se mantendrán con arreglo a
    los requisitos relativos a la salvaguarda» The rule on the deposit «no será de aplicación respecto de la colocación de fondos en un banco central por lo que se refiere a los depósitos
    mantenidos por esa entidad». -/
def depositLawful (k : ProviderKind) (d : Depositary) (immediate expressPriorConsent warnedOfWeakerProtection clientRefused : Bool) : Option Bool :=
  if !k.decreeBinds 79 then none else some <| immediate &&
    (match d with
      | .centralBank | .euBank | .thirdStateBank => true
      | .qualifyingMoneyMarketFund => expressPriorConsent && warnedOfWeakerProtection && !clientRefused
      | .other => false)

/-- The limit for depositaries of the same group, all together. [RD:2023:813 art. 79] «limitarán los fondos que depositan en tal entidad del grupo o en cualquier combinación de dichas entidades, de
    manera que el importe depositado no exceda del 20 % del total de tales fondos. Una empresa de servicios de inversión podrá incumplir dicho límite cuando pueda demostrar que […] el requisito
    establecido anteriormente no es proporcionado.» «notificarán sus evaluaciones inicial y revisada a la CNMV» The reason must lie in the nature, scale and complexity of the business, the safety of
    the depositary and the small balance of money; the client's consent is no reason. -/
def groupDepositLawful (k : ProviderKind) (inGroup total : NatCents) (disproportionDemonstrated assessmentNotified : Bool) : Option Bool :=
  if !k.decreeBinds 79 then none else some <| decide (inGroup * 5 ≤ total) || (disproportionDemonstrated && assessmentNotified)

/-- Whether the firm may use the money of clients for itself. [L:2023:6 art. 176] «Las empresas de servicios de inversión no podrán utilizar por cuenta propia fondos de sus clientes, salvo en los
    supuestos excepcionales que puedan establecerse reglamentariamente y siempre con el consentimiento expreso del cliente.» «A las citadas entidades no les resultará aplicable la prohibición de
    utilizar por cuenta propia los fondos de sus clientes» (banks). The decree read here sets up no such exceptional case, so that consent alone does not help: `exceptionalCase` stands for one. -/
def mayUseMoney (k : ProviderKind) (exceptionalCase expressConsent : Bool) : Bool :=
  k == .creditInstitution || (exceptionalCase && expressConsent)

/-- Cash accounts of an investment firm. [RD:2023:813 art. 76] «las cuentas de efectivo que mantengan a nombre de clientes serán de carácter instrumental y transitorio, y deberán estar relacionadas con la
    ejecución de operaciones realizadas por cuenta de ellos» «incluso sin mediar órdenes previas de los clientes cuando los saldos pierdan su carácter transitorio» So a balance without an operation
    behind it goes back to the client's current account. The rule does not reach a bank, where the money is a deposit, nor by its scope a fund manager. -/
def balanceMustGoBack (k : ProviderKind) (transitory linkedToOperation : Bool) : Bool :=
  k.decreeBinds 76 && !(transitory && linkedToOperation)

/-! ## Securities with a third party -/

/-- A custodian chosen by the firm. -/
structure Custodian where
  dueDiligenceAndPeriodicReview : Bool
  /-- The state subjects custody for others, and this custodian, to specific rules and supervision. -/
  regulatedAndSupervised : Bool
  inEuropeanUnion : Bool
  /-- The nature of the instruments or services requires custody there. -/
  natureRequiresIt : Bool
  /-- A professional client asked for it in writing. -/
  professionalAskedInWriting : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 78] «tal depósito únicamente podrá efectuarse en una jurisdicción en la que la custodia de instrumentos financieros por cuenta de otra persona se encuentre sujeta a una regulación y
    supervisión específica, y cuando dicho tercero esté sometido igualmente a tal regulación y supervisión específica» «si se cumple alguna de las siguientes condiciones: a) Que la naturaleza de los
    instrumentos financieros o de los servicios relacionados con esos instrumentos requiera que la custodia se efectúe en dicha entidad» «Que los instrumentos financieros pertenezcan a un cliente
    profesional y éste solicite por escrito a la empresa» The same for a further delegation by the custodian. -/
def Custodian.lawful (c : Custodian) (k : ProviderKind) (owner : ClientClass) : Option Bool :=
  if !k.decreeBinds 78 then none else some <| c.dueDiligenceAndPeriodicReview &&
    (c.regulatedAndSupervised || (!c.inEuropeanUnion && (c.natureRequiresIt || (owner == .professional && c.professionalAskedInWriting))))

/-! ## Use of the client's securities -/

/-- Securities lending or another use, on own account or for someone else. -/
structure Use where
  /-- Express consent before the use, on precise terms, in writing and signed (or equivalent). -/
  priorSignedConsent : Bool
  withinAcceptedTerms : Bool
  /-- The securities lie in one account with those of other clients. -/
  omnibus : Bool
  /-- All clients of the common account consented individually and beforehand. -/
  allCoHoldersConsented : Bool
  /-- Systems and controls ensure that only securities of clients who consented are used. -/
  systemsEnsureConsent : Bool
  /-- The records show whose securities were used and how many. -/
  recordsByClient : Bool
  /-- The securities are lent to somebody. -/
  lent : Bool
  /-- The borrower gives fitting collateral, which the firm watches and keeps in balance with the value of the securities. -/
  borrowerGivesCollateral : Bool
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 80] «El cliente deberá dar su consentimiento expreso con carácter previo a la utilización de los instrumentos financieros, en condiciones precisas, demostrado claramente por escrito y
    formalizado mediante su firma o un mecanismo equivalente.» «La utilización de los instrumentos financieros se ajustará a las condiciones precisas especificadas y aceptadas por el cliente.» «se deberán
    cumplir al menos uno de los siguientes requisitos: a) Todos los clientes cuyos instrumentos financieros estén depositados conjuntamente en la cuenta global deberán haber expresado su consentimiento
    individual y previo» «La entidad deberá contar con sistemas y controles que garanticen el cumplimiento de lo dispuesto en la letra anterior.» «que el prestatario de los instrumentos financieros de los
    clientes proporcione la garantía real pertinente» Silence, a general term or a consent given afterwards is no consent. -/
def Use.lawful (u : Use) (k : ProviderKind) : Option Bool :=
  if !k.decreeBinds 80 then none else some <| u.priorSignedConsent && u.withinAcceptedTerms && (!u.lent || u.borrowerGivesCollateral) &&
    (!u.omnibus || ((u.allCoHoldersConsented || u.systemsEnsureConsent) && u.recordsByClient))

/-- Positions of clients that a securities agency may keep for itself when it could not carry out precise orders. Two articles say it: by article 6 every agency may, without an authorisation; by article 80.4
    the commission may authorise the entities of article 66.1.b), which today are only the agencies that run a multilateral or organised trading system. READING: the authorisation is asked of those only.
    [RD:2023:813 art. 80] «que el valor total de mercado de tales posiciones no supere el 15 % del
    capital inicial de la entidad» «que tales posiciones revistan un carácter fortuito y provisional» «en un plazo máximo de tres meses. El vencimiento de este plazo máximo sin haberse notificado resolución
    expresa, permite entenderla estimada por silencio administrativo.» -/
def residualPositionLawful (runsTradingSystem authorised fromImpossibleOrders fortuitousAndProvisional : Bool) (marketValue initialCapital : NatCents) : Bool :=
  (!runsTradingSystem || authorised) && fromImpossibleOrders && fortuitousAndProvisional && decide (marketValue * 100 ≤ initialCapital * 15)

/-! ## Collateral -/

/-- Security interests over the assets of a client. -/
inductive Collateral where
  /-- *Garantía financiera con cambio de titularidad*. -/
  | titleTransfer
  /-- Pledge or set-off that lets a third party recover debts that do not concern the client or services to it.
      `byMarketOrClearingEntity`: concluded by an entity of article 4.1.d) of RDL 5/2005 (operator of a market, clearing or settlement entity, its members as such), whom its paragraph 4 names. -/
  | forForeignDebts (requiredByThirdCountryLaw : Bool) (byMarketOrClearingEntity : Bool)
  /-- Pledge for the client's own debts or for the services given to it. -/
  | forOwnDebts
  deriving DecidableEq, Repr

/-- [RD:2023:813 art. 86] «no celebrarán acuerdos de garantía financiera con cambio de titularidad, con clientes minoristas con objeto de garantizar o cubrir las obligaciones actuales o futuras, reales, contingentes o
    posibles de clientes» «Queda prohibida la constitución de prendas o la celebración de acuerdos de compensación de créditos sobre los instrumentos financieros o sobre los fondos de clientes minoristas que
    permitan a un tercero disponer de tales instrumentos o fondos para recuperar deudas que no atañan al cliente o a la prestación de servicios al cliente, salvo cuando así lo exija la legislación aplicable en la
    jurisdicción de un país tercero en que se mantengan los fondos o instrumentos financieros del cliente. Queda exceptuada de esta prohibición la constitución de prendas o la celebración de acuerdos de compensación
    de créditos cuando se celebren por alguna de las entidades previstas en el artículo 4.4 del Real Decreto-ley 5/2005» With a retail client the consent changes nothing. For a bank or fund manager with a retail client `none`: the law leaves the matter to the regulations, and
    article 86 is not in their lists. -/
def Collateral.allowed (g : Collateral) (k : ProviderKind) (c : ClientClass) : Option Bool :=
  match c, g with
  | .retail, .titleTransfer => if k.decreeBinds 86 then some false else none
  | .retail, .forForeignDebts req party => if req || party then some true else if k.decreeBinds 86 then some false else none
  | _, _ => some true

/-- Papers of a pledge or set-off over assets of clients. [RD:2023:813 art. 86] «revelarán tal información a los clientes, advirtiéndoles de los riesgos asociados a tales mecanismos» «tales derechos deberán registrarse en los contratos de los
    clientes y en las cuentas propias de la empresa» -/
def collateralPapersOk (toldWithRisks inClientContract inOwnAccounts : Bool) : Bool := toldWithRisks && inClientContract && inOwnAccounts

/-- Title transfer with a professional or a counterparty. [RD:2023:813 art. 81] «estarán en disposición de demostrar que han realizado la consideración y valoración» «informarán de forma destacada a los clientes
    profesionales y las contrapartes elegibles de los riesgos asociados y el efecto de cualquier acuerdo de esa índole» The factors are a weak link with the client's obligation, an amount far above it, or all
    assets of all clients without looking at what each owes. -/
structure TitleTransfer where
  assessmentDocumented : Bool
  risksToldProminently : Bool
  /-- Outcome of the weighing of the three factors. -/
  appropriate : Finding
  deriving DecidableEq, Repr

def TitleTransfer.lawful (t : TitleTransfer) (k : ProviderKind) (c : ClientClass) : Option Bool :=
  if !k.decreeBinds 81 then none
  else some (c != .retail && t.assessmentDocumented && t.risksToldProminently && t.appropriate.isEstablished)

/-! ## Trouble and insolvency -/

/-- When the block transfer has not been made. [RD:2023:813 art. 76] «Si transcurrido el plazo de tres meses desde que se hubiera puesto de manifiesto alguna de las circunstancias a que se refiere el párrafo anterior no
    se hubiera efectuado el traspaso, y sin perjuicio de la responsabilidad administrativa en que se hubiera podido incurrir, la CNMV solicitará manifestaciones de interés de otras entidades autorizadas» -/
def commissionSeeksTakerAfter (p : Place) (troubleManifest : Date) : Date := adminExpiry p troubleManifest (.months 3)

/-- Securities in the insolvency of the depositary. [L:2023:6 art. 176] «la CNMV, sin perjuicio de las competencias del Banco de España y del FROB, podrá disponer de forma inmediata y sin coste para el inversor, el
    traslado de los valores depositados por cuenta de sus clientes a otra entidad habilitada para desarrollar esta actividad, incluso si tales activos se encuentran depositados en terceras entidades a nombre de la
    entidad que preste el servicio de depósito» What the client pays for the transfer. -/
def transferCostForInvestor (_tariff : NatCents) : NatCents := 0

/-- Whether assets of clients enter the insolvent estate. [RD:2023:813 art. 76] «La clientela mantendrá el derecho de propiedad sobre los fondos entregados a la entidad incluso cuando éstos se materialicen en activos a
    nombre de esta por cuenta de sus clientes.» For a bank the money is a deposit, a claim, and the deposit fund steps in; see below. -/
def inEstate (k : ProviderKind) (isMoney : Bool) : Bool := k == .creditInstitution && isMoney

/-! ## The investor guarantee fund -/

/-- Investors for whom the investor fund does not pay. [RD:2001:948 art. 4] «Quedan excluidos de la garantía del fondo el dinero y los valores e instrumentos confiados por los siguientes inversores» -/
inductive Investor where
  /-- Private client who is none of the others. -/
  | ordinary
  /-- Investment firm, bank, insurer, collective investment, pension fund, private equity, their managers and similar. -/
  | financialEntity
  | sameGroup
  /-- *Administraciones públicas*. -/
  | publicAdministration
  /-- Manager, director, attorney, holder of at least 5 % of the capital, or auditor of the firm or its group, with spouses and relatives of the first degree. -/
  | insiderOfFirm
  /-- Responsible for the bad state of the firm or beneficiary of the acts that caused it. -/
  | responsibleForDeterioration
  /-- Money or securities placed in breach of the rules against money laundering. -/
  | launderingLinked
  /-- Professional by law; one on request is `ordinary`, see `coveredByInvestorFund`. -/
  | professional
  deriving DecidableEq, Repr

/-- [RD:2001:948 art. 4] «los socios poseedores de al menos el 5 por 100 del capital social» «los cónyuges y familiares en primer grado de unos y otros» «Los inversores profesionales a los que se refiere el artículo 194 de
    la Ley 6/2023, de 17 de marzo, y en el artículo 112 de este real decreto.» Article 194 is about professionals by law; a retail client treated as professional on request comes from article 195. The letter
    therefore excludes only professionals by law: enter one on request as `ordinary`. -/
def Investor.coveredByInvestorFund : Investor → Bool
  | .ordinary => true
  | _ => false

/-- The most that either fund pays per investor or depositor. [RD:2001:948 art. 6] «con el límite cuantitativo de 100.000 euros» [RDL:2011:16 art. 10] «El importe garantizado de los depósitos tendrá como límite la cuantía de 100.000
    euros» -/
def guaranteeLimit : NatCents := euros 100000

/-- An account of an investor at one firm: balance (a debt of the investor is negative) and number of holders. -/
structure Account where
  balance : Int
  holders : Nat
  deriving DecidableEq, Repr

/-- The share of one holder, when the contract says nothing. [RD:2001:948 art. 6] «Cuando una cuenta tenga más de un titular, su importe se dividirá entre los titulares, de acuerdo con lo previsto en el correspondiente contrato
    de prestación de servicios, depósito o registro celebrado con la empresa de servicios de inversión y, en su defecto, a partes iguales.» -/
def Account.share (a : Account) : Int := a.balance / (max a.holders 1 : Nat)

/-- What the investor fund pays. All accounts at the firm count together, with their sign. [RD:2001:948 art. 6] «contabilizando todas las cuentas o posiciones abiertas a su nombre en una empresa de servicios de inversión, teniendo en
    cuenta el signo de sus saldos, cualesquiera que fuesen las monedas de denominación, hasta establecer su posición acreedora global frente a dicha empresa» «El importe garantizado se aplicará por inversor, sea persona
    natural o jurídica, y cualesquiera que sean el número y clase de cuentas» Not covered are losses of value: [RD:2001:948 art. 4] «La cobertura del fondo no alcanzará a las pérdidas del valor de la inversión o cualquier riesgo de
    crédito.» -/
def investorFundPays (i : Investor) (accounts : List Account) : NatCents :=
  if i.coveredByInvestorFund then min (accounts.map Account.share).sum.toNat guaranteeLimit else 0

/-- When the fund may be called. [L:2023:6 art. 190] «Que la entidad haya sido declarada en concurso. b) Que se tenga judicialmente por solicitada la declaración de concurso de la entidad. c) Que la CNMV declare que la empresa de
    servicios de inversión no puede, aparentemente y por razones directamente relacionadas con su situación financiera, cumplir las obligaciones contraídas con los inversores, siempre que los inversores hubieran solicitado
    a la empresa de servicios de inversión la devolución de fondos o valores que le hubieran confiado y no hubieran obtenido satisfacción por parte de la misma en un plazo máximo de veintiún días hábiles.» -/
structure Default where
  insolvencyDeclared : Bool
  insolvencyPetitionAdmitted : Bool
  commissionDeclaredInability : Bool
  /-- Working days that passed since an investor asked for restitution without success. -/
  workingDaysSinceClaim : Nat
  deriving DecidableEq, Repr

def Default.triggersFund (d : Default) : Bool :=
  d.insolvencyDeclared || d.insolvencyPetitionAdmitted || (d.commissionDeclaredInability && decide (21 ≤ d.workingDaysSinceClaim))

/-- Last day for the fund to pay after the position and its amount are determined. [RD:2001:948 art. 13] «lo más pronto posible y, a más tardar, tres meses después de haber determinado la posición del inversor y su importe» «una prórroga no
    superior a tres meses» -/
def investorFundPaysBy (p : Place) (determined : Date) (extended : Bool) : Date := adminExpiry p determined (.months (if extended then 6 else 3))

/-- Advertising with the fund. [RD:2001:948 art. 14] «no podrán utilizar su pertenencia a los mismos en su publicidad, si bien podrán incluir una mención a aquélla sin añadir otros datos o informaciones sobre los fondos» So a leaflet
    that praises a guarantee of 100 000 euros is barred, the bare mention of membership is not. -/
def fundInAdvertising (mentionOnly : Bool) : Bool := mentionOnly

/-! ## The deposit guarantee fund -/

inductive Depositor where
  | ordinary
  /-- Bank, investment firm, insurer, investment company, manager of funds with its funds, advice firm, private equity, other financial institution. -/
  | financialEntity
  /-- *Entidad local*, with its yearly budget. -/
  | localEntity (budget : NatCents)
  | otherPublicAdministration
  | unidentified
  deriving DecidableEq, Repr

/-- [RD:1996:2606 art. 4] «Los depósitos constituidos en la entidad por las Administraciones Públicas con la excepción de los constituidos por entidades locales con un presupuesto anual igual o inferior a 500.000 euros.» «Los depósitos
    cuyo titular no haya sido identificado, conforme a lo dispuesto en la Ley 10/2010» A company of any size is covered. -/
def Depositor.covered : Depositor → Bool
  | .ordinary => true
  | .localEntity b => decide (b ≤ euros 500000)
  | .financialEntity | .otherPublicAdministration | .unidentified => false

/-- Money paid in for a special reason, with the day of the payment. -/
structure SpecialDeposit where
  amount : NatCents
  paidIn : Date
  deriving DecidableEq, Repr

/-- [RDL:2011:16 art. 10] «quedarán garantizados los siguientes depósitos con independencia de su importe durante tres meses a contar a partir del momento en que el importe haya sido abonado» «Los procedentes de transacciones con bienes inmuebles de
    naturaleza residencial y carácter privado.» «estén ligados al matrimonio, el divorcio, la jubilación, el despido, la invalidez o el fallecimiento» «Los que estén basados en el pago de prestaciones de seguros o en la indemnización por
    perjuicios que sean consecuencia de un delito o de un error judicial.» Counted here from the payment; the text adds the day on which the money became legally transferable, when that is later. -/
def SpecialDeposit.protectedOn (s : SpecialDeposit) (day : Date) : Bool :=
  decide (s.paidIn ≤ day) && decide (day ≤ civilExpiry s.paidIn (.months 3))

/-- What the deposit fund pays one depositor of one bank: ordinary balances together up to the limit, and the special ones in full during their three months, afterwards as ordinary ones. [RD:1996:2606 art. 7] «se aplicarán por depositante,
    sea persona natural o jurídica y cualesquiera que sean el número y clase de depósitos de efectivo en que figure como titular en la misma entidad» «salvo que la fecha de exigibilidad de dichas deudas sea anterior o igual a las fechas de
    referencia previstas en el apartado anterior y las disposiciones legales y contractuales por las que se rija el contrato entre la entidad de crédito y el depositante así lo contemplen» (`dueDebts`: only debts for which both hold). -/
def depositFundPays (d : Depositor) (ordinary : NatCents) (special : List SpecialDeposit) (dueDebts : NatCents) (day : Date) : NatCents :=
  if d.covered then
    let live := ((special.filter (·.protectedOn day)).map (·.amount)).sum
    let past := ((special.filter (fun s => !s.protectedOn day)).map (·.amount)).sum
    live + min (ordinary + past - dueDebts) guaranteeLimit
  else 0

/-- Securities at a bank have a guarantee of their own beside the deposits. [RDL:2011:16 art. 10] «será independiente del previsto en el párrafo precedente y alcanzará como máximo la cuantía de 100.000 euros» [RD:1996:2606 art. 7-bis] «Las garantías previstas en este artículo se
    aplicarán por inversor, sea persona natural o jurídica» Excluded are only financial entities and public administrations (the letter on unidentified holders is not named): [RD:1996:2606 art. 4] «No se considerarán valores garantizados a los efectos de este real decreto aquellos de los que sean titulares las personas mencionadas en los párrafos a) y e) precedentes.» -/
def bankSecuritiesGuarantee (d : Depositor) (value : NatCents) : NatCents :=
  if d.covered || d == .unidentified then min value guaranteeLimit else 0

/-- Products that a branch sells and that are no deposit. [RD:1996:2606 art. 4] «No tienen, por tanto, la consideración de depósitos las cesiones temporales de activos y los certificados de depósito al portador.» «Si el principal no es reembolsable por su
    valor nominal.» [RD:2023:813 art. 24] «garantizará el principal de los depósitos estructurados con garantía del principal recibidos por la entidad de crédito» [RD:1996:2606 art. 4] «Los valores representativos de deuda emitidos por la entidad de crédito, incluso los pagarés y efectos negociables.» -/
inductive Product where
  | currentAccount
  | termDeposit
  | structuredDepositFullPrincipal
  | structuredDepositPrincipalAtRisk
  | repo
  | bearerCertificate
  | bankBond
  | promissoryNoteOfBank
  deriving DecidableEq, Repr

def Product.isDeposit : Product → Bool
  | .currentAccount | .termDeposit | .structuredDepositFullPrincipal => true
  | _ => false

/-- Last day for the deposit fund to pay. [RD:1996:2606 art. 9] «dentro de los siete días hábiles siguientes a las fechas de referencia establecidas en el artículo 7 bis.1» «sin que los depositantes lo soliciten» No claim is needed. Working days
    of an authority. Article 7 bis.1 fixes the day for securities by the events of article 8.2; for deposits the events are those of article 8.1. -/
def depositFundPaysBy (p : Place) (reference : Date) : Date := adminDaysExpiry p reference 7

/-- What a depositor gets from its bank about the fund. [RD:1996:2606 art. 5-bis] «Antes de la celebración de un contrato de depósito, las entidades proporcionarán a los depositantes la información indicada en el apartado anterior y estos
    acusarán recibo de dicha información.» «Esta hoja informativa será transmitida al depositante al menos una vez al año.» «Sin perjuicio de lo establecido en los párrafos anteriores de este mismo apartado, las entidades integradas en el Fondo
    no podrán utilizar su pertenencia al mismo en su publicidad» «podrá comunicársele electrónicamente, salvo que el depositante expresamente solicite que se le comunique en papel impreso» -/
structure DepositNotice where
  sheetBeforeContract : Bool
  receiptAcknowledged : Bool
  sheetEveryYear : Bool
  confirmationInStatements : Bool
  paperIfAsked : Bool
  deriving DecidableEq, Repr

def DepositNotice.lawful (n : DepositNotice) : Bool :=
  n.sheetBeforeContract && n.receiptAcknowledged && n.sheetEveryYear && n.confirmationInStatements && n.paperIfAsked

/-- After the notice of a merger or division of the bank. [RD:1996:2606 art. 5-bis] «las entidades de crédito informarán a los depositantes al menos un mes antes de que la operación surta efecto legal, salvo que el Banco de España permita un plazo
    más corto por motivos de secreto comercial o de estabilidad financiera. Los depositantes dispondrán de un plazo de tres meses tras la notificación de la fusión o transformación u operación similar, para retirar o transferir a otra entidad de
    crédito, sin ningún tipo de costes, sus depósitos admisibles» Last day of free withdrawal. -/
def freeWithdrawalUntil (notified : Date) : Date := civilExpiry notified (.months 3)

/-! ## Theorems -/

/-- FINDING: the letter that keeps professional investors out of the investor guarantee refers to an article 112 of the same royal decree, but the decree of 2001 has 33 articles. Meant is article 112 of Royal Decree 813/2023, which was
    published shortly before. [RD:2001:948 art. 4] «y en el artículo 112 de este real decreto» Here: no article number up to the last is 112. -/
theorem dead_reference_to_article_112 : ∀ n ∈ List.range' 1 33, n ≠ 112 := by decide

/-- FINDING: a professional by law (a large company, say) loses the investor guarantee at an investment firm but has it for the same securities at a bank, where the decree on deposits excludes only financial entities and public
    administrations. The law orders the exclusion only for the first fund ([L:2023:6 art. 190] «entre los que figurarán los inversores profesionales del artículo 194»). -/
theorem professional_covered_only_at_bank (v : NatCents) (hv : 0 < v) :
    investorFundPays .professional [⟨v, 1⟩] = 0 ∧ 0 < bankSecuritiesGuarantee .ordinary v := by
  refine ⟨by simp [investorFundPays, Investor.coveredByInvestorFund], ?_⟩
  simp only [bankSecuritiesGuarantee, Depositor.covered, Bool.true_or, ite_true, guaranteeLimit, euros]
  unfold NatCents at *
  omega

/-- FINDING: the authorisation of article 80.4 for leftover positions is given to the entities of article 66.1.b), the agencies that run a trading system, while article 6 allows the same positions, with the same ceiling of 15 %, to every agency
    without asking the commission; so an agency without a trading system needs none and one with a system does. [RD:2023:813 art. 6] «Las agencias de valores que ejecuten órdenes de inversores relativas a instrumentos financieros podrán mantenerlos por
    cuenta propia siempre que se cumplan las siguientes condiciones» [RD:2023:813 art. 66] «Las agencias de valores autorizadas a prestar los servicios de gestión de un SMN o SOC; 150.000 euros.» -/
theorem finding_leftover_positions (v c : NatCents) (h : v * 100 ≤ c * 15) : residualPositionLawful false false true true v c = true ∧ residualPositionLawful true false true true v c = false := by
  simp [residualPositionLawful, h]

/-- No consent makes title transfer possible with a retail client. -/
theorem no_title_transfer_retail (t : TitleTransfer) (k : ProviderKind) : t.lawful k .retail ≠ some true := by
  unfold TitleTransfer.lawful; split <;> simp

/-- In a common account the consent of the client whose securities are used is not enough. -/
theorem omnibus_needs_more (u : Use) (k : ProviderKind) (ho : u.omnibus = true) (h1 : u.allCoHoldersConsented = false) (h2 : u.systemsEnsureConsent = false) :
    u.lawful k ≠ some true := by unfold Use.lawful; split <;> simp [ho, h1, h2]

/-- An investment firm may never use money of clients on consent alone; a bank may without. -/
theorem money_use (c : Bool) : mayUseMoney .securitiesCompany false c = false ∧ mayUseMoney .creditInstitution false c = true := by simp [mayUseMoney]

/-- The investor fund never pays more than the limit, however many accounts there are. -/
theorem investor_fund_bounded (i : Investor) (as : List Account) : investorFundPays i as ≤ guaranteeLimit := by
  unfold investorFundPays
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- Splitting a balance over two accounts of the same investor gains nothing. -/
theorem splitting_is_useless (a b : Nat) : investorFundPays .ordinary [⟨a, 1⟩, ⟨b, 1⟩] = investorFundPays .ordinary [⟨a + b, 1⟩] := by
  simp [investorFundPays, Investor.coveredByInvestorFund, Account.share]

/-- An unregulated custodian outside the Union is closed to retail clients unless the instrument itself requires it. -/
theorem retail_unregulated_custody (c : Custodian) (k : ProviderKind) (h : c.regulatedAndSupervised = false) (hn : c.natureRequiresIt = false) :
    c.lawful k .retail ≠ some true := by unfold Custodian.lawful; split <;> simp [h, hn]

/-! ## Worked cases -/

/-- 2 100 000 euros of 10 000 000 with two banks of the group: over a fifth. -/
example : groupDepositLawful .securitiesCompany (euros 2000000) (euros 10000000) false false = some true ∧
    groupDepositLawful .securitiesCompany (euros 2100000) (euros 10000000) false false = some false ∧
    groupDepositLawful .securitiesCompany (euros 2100000) (euros 10000000) true false = some false := by decide

/-- Couple with a joint account of 260 000 euros, one of them owes 10 000 on margin: 100 000 for one, 100 000 for the other. With 180 000: 80 000 and 90 000. -/
example : investorFundPays .ordinary [⟨18000000, 2⟩, ⟨-1000000, 1⟩] = euros 80000 ∧ investorFundPays .ordinary [⟨18000000, 2⟩] = euros 90000 ∧
    investorFundPays .ordinary [⟨26000000, 2⟩, ⟨-1000000, 1⟩] = guaranteeLimit := by decide

/-- 300 000 euros from the sale of a home, paid in on 10 March 2026, with 50 000 of savings: on 10 June all is covered, on 11 June 100 000. -/
example : depositFundPays .ordinary (euros 50000) [⟨euros 300000, ⟨2026, 3, 10⟩⟩] 0 ⟨2026, 6, 10⟩ = euros 350000 ∧
    depositFundPays .ordinary (euros 50000) [⟨euros 300000, ⟨2026, 3, 10⟩⟩] 0 ⟨2026, 6, 11⟩ = euros 100000 := by decide

end SpanishLaw.Business.ClientAssets
