import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture

/-!
# Bank accounts of clients

Right to a basic account, its refusal, end and price; change of the bank; what a bank must tell its clients and for what it can charge; complaints; balances that nobody touches for twenty years.

COVERS RDL:2017:19 2-9, 11-14
COVERS RD:2019:164 1-4, 6
COVERS BOE-A-2019-3113 3-4
COVERS BOE-A-2011-17015 2, 3, 8, 15
COVERS L:2003:33 18
COVERS L:2002:44 29, 29-bis, 29-ter, 29-quater, 29-septies, 30
LEFT OUT RDL:2017:19 6: the act on payment services that it reserves is repealed; its successor is in `Business/PaymentServices`
LEFT OUT RDL:2017:19 5, 7, 8, 9: remedies in the notice, services that the bank does not offer, criteria by which the order sets the maximum fees
LEFT OUT BOE-A-2019-3113 5-13: law of the contract, forms and information, steps of the change of bank
LEFT OUT RDL:2017:19 11, 13, 14: what information goes from bank to bank, force majeure
LEFT OUT RD:2019:164 1, 4: papers that prove the situation
LEFT OUT BOE-A-2011-17015 2, 3, 8, 15: lists of services, cash machines, contents of the statements
LEFT OUT L:2003:33 18: use of the money, audit
LEFT OUT L:2002:44 29, 30: organisation of the service, contents of the information
LEFT OUT L:2002:44 29-bis, 29-ter, 29-quater, 29-quinquies, 29-sexies, 29-septies: contents of the complaint, evidence, withdrawal, contents of the decision
LEFT OUT RDL:2017:19 2: definitions beyond the client
-/

namespace SpanishLaw.Business.BankAccounts

open SpanishLaw.Core

/-! ## Basic accounts -/

inductive Status where
  /-- Lives lawfully in the European Union, with or without a fixed home. -/
  | lawfulResident
  | asylumSeeker
  /-- Has no permit but cannot be expelled for legal or factual reasons. -/
  | cannotBeExpelled
  | other
  deriving DecidableEq, Repr

/-- Whether a bank that offers payment accounts must open a basic one. `privatePerson`: [RDL:2017:19 art. 2] «Personas físicas que actúen con un propósito ajeno a su actividad comercial, empresarial, oficio o profesión.» `otherAccount`: he has an account in Spain with the same services whose contract was not ended by the provider.
    [RDL:2017:19 art. 3] «Residan legalmente en la Unión Europea, incluidos los clientes que no tengan domicilio fijo; b) sean solicitantes de asilo; c) no tengan un permiso de residencia pero su expulsión sea imposible por razones jurídicas o de hecho.»
    [RDL:2017:19 art. 4] «El potencial cliente no aporte la información requerida por la entidad en función del nivel de riesgo de blanqueo de capitales» «el potencial cliente ya sea titular en España de una cuenta en un proveedor de servicios de pago que le permita realizar los servicios contemplados en el artículo 8.1, salvo que éste le haya notificado su decisión unilateral de resolver el contrato marco de cuenta de pago.» «El acceso a la cuenta de pago
    básica no podrá supeditarse a la adquisición de otros servicios» -/
def mustOpenBasic (s : Status) (privatePerson informationGiven publicSecurityObjection otherAccount : Bool) : Bool :=
  privatePerson && s != .other && informationGiven && !publicSecurityObjection && !otherAccount

/-- A person without a home or a residence permit is no reason to refuse. -/
theorem no_permit_no_reason : mustOpenBasic .cannotBeExpelled true true false false = true := rfl

/-- A company or a self-employed person for the business has no right to a basic account. -/
theorem no_basic_account_for_business (s : Status) (i o a : Bool) : mustOpenBasic s false i o a = false := by simp [mustOpenBasic]

/-- Why a bank says no. -/
inductive RefusalReason where
  /-- The papers that the bank needs under the rules against money laundering are missing. -/
  | informationMissing
  /-- National security or public order; `councilDecided`: the Council of Ministers so decided. -/
  | security (councilDecided : Bool)
  /-- An account in Spain with the services of a basic one; `endedByProvider`: its provider has told him that it ends the contract. -/
  | otherAccount (endedByProvider : Bool)
  /-- The person will not take another product of the bank, or shares in it. `imposedByLaw`: a rule in force imposes it; `askedOfAllClients`: it is an unavoidable condition for the whole clientele of the bank. -/
  | tiedProductDeclined (imposedByLaw askedOfAllClients : Bool)
  /-- Anything else: no income, no fixed home, debts, a bad payment record, nationality. -/
  | anythingElse
  deriving DecidableEq, Repr

/-- Whether the reason is one for which the bank may say no. The first three are the whole list of the article, and there the bank must refuse.
    [RDL:2017:19 art. 4] «Las entidades de crédito denegarán el acceso a las cuentas de pago básicas cuando se de alguna de las siguientes circunstancias» «en los supuestos en que así se haya acordado por el Consejo de Ministros, a propuesta del Ministro de Economía, Industria y Competitividad»
    The last one stands apart: «El acceso a la cuenta de pago básica no podrá supeditarse a la adquisición de otros servicios, ni a la adquisición de participaciones en el capital, o instrumentos análogos, de la entidad de crédito, salvo que fuese impuesto por la normativa aplicable o bien requisito ineludible para toda la clientela de la entidad.»
    Reading adopted: where the exception holds, access may hang on the product, so that whoever declines it can be refused. -/
def RefusalReason.lawful : RefusalReason → Bool
  | .informationMissing => true
  | .security decided => decided
  | .otherAccount ended => !ended
  | .tiedProductDeclined law all => law || all
  | .anythingElse => false

/-- Whether the bank must open the account when it has these reasons against it: only the lawful ones count. For the persons see `mustOpenBasic`. -/
def mustOpenDespite (s : Status) (privatePerson : Bool) (reasons : List RefusalReason) : Bool := privatePerson && s != .other && reasons.all (!·.lawful)

/-- With the three reasons of the list the two definitions say the same. -/
theorem same_as_without_tied_products (s : Status) (p i sec o : Bool) :
    mustOpenDespite s p ((if i then [] else [.informationMissing]) ++ [.security sec, .otherAccount (!o)]) = mustOpenBasic s p i sec o := by
  cases s <;> cases p <;> cases i <;> cases sec <;> cases o <;> rfl

/-- No income and an insurance declined: the account must be opened. If the bank asks the same of all its clients, as a cooperative bank may ask for a share, it may refuse. -/
theorem insurance_declined :
    mustOpenDespite .lawfulResident true [.tiedProductDeclined false false, .anythingElse] = true ∧ mustOpenDespite .lawfulResident true [.tiedProductDeclined false true] = false ∧
    mustOpenDespite .asylumSeeker true [.security false, .otherAccount true] = true := by decide

/-- Use that the basic account covers: in good faith, not plainly beyond what a client does, and not for a business.
    [BOE-A-2019-3113 art. 3] «responderá a los principios de buena fe y uso razonable, no pudiendo amparar» «la utilización de servicios de pago que por su frecuencia, su naturaleza o sus características resulten ostensiblemente distintos de los que corresponden a un cliente» «su uso para finalidades profesionales distintas de las que corresponden a un consumidor» -/
def basicUseCovered (plainlyBeyondAClient forBusiness : Bool) : Bool := !plainlyBeyondAClient && !forBusiness

/-- Highest fee for a basic account in a month, one for all the services together. The Banco de España may bring it up to date every two years; a newer figure is not among the texts. Persons in a vulnerable situation do not pay it (`freeBasicAccount`, `freeAccountYearlyCostMaximum`).
    [BOE-A-2019-3113 art. 4] «La entidad podrá cobrar mensualmente al cliente una comisión máxima, única y conjunta no superior a 3 euros» «El Banco de España podrá actualizar cada 2 años la comisión máxima mensual señalada en el apartado 2» -/
def basicMonthlyFeeMaximum : NatCents := euros 3

/-- Direct debits and transfers in euros within the Union, in a year, that may cost something apart from the monthly fee, and then not more than the average fee of the bank for that kind of operation.
    [BOE-A-2019-3113 art. 4] «hasta 120 operaciones de pago anuales en euros dentro de la Unión Europea consistentes en pagos realizados en ejecución de adeudos domiciliados y transferencias» «Las comisiones o gastos por las operaciones que excedan de cada una de las cuantías señaladas en el del apartado 2.e) no podrán ser superiores en cómputo anual a las comisiones o gastos medios que aplique la entidad para cada tipo de operación.» -/
def chargeableOperations (inTheYear : Nat) : Nat := inTheYear - 120

/-- Most that a basic account can cost in a year: twelve monthly fees, the average fee for each operation above 120, and what the bank must itself pay to another bank for the use of its cash machine.
    [BOE-A-2019-3113 art. 4] «la entidad no podrá cobrar ninguna comisión, ni repercutir costes o cargar gastos al cliente, salvo lo previsto en este artículo» «La entidad podrá repercutir al cliente las comisiones o gastos que deba satisfacer a una tercera entidad» -/
def basicYearlyCostMaximum (operations : Nat) (averageFee paidToOtherBanks : NatCents) : NatCents := 12 * basicMonthlyFeeMaximum + chargeableOperations operations * averageFee + paidToOtherBanks

/-- 150 transfers and direct debits in a year at an average fee of 50 cents: 36 euros and 15 more. -/
theorem basic_account_cost : basicYearlyCostMaximum 150 50 0 = euros 51 ∧ basicYearlyCostMaximum 120 50 0 = euros 36 := by decide

/-- The same for an account that is free because of the vulnerable situation of its holders: only the monthly fee falls away, from the day on which it was asked for; operations above 120 and the fees of other banks for their cash machines can still be charged.
    [RD:2019:164 art. 2] «no podrá exigir la comisión establecida en el artículo 4.2 de la Orden ECE/228/2019, de 28 de febrero, por la prestación de los servicios señalados en dicho apartado y con los límites previstos en dicho artículo 4» «Los efectos de dicho reconocimiento se producirán a partir de la fecha de solicitud del cliente a la entidad de crédito.» -/
def freeAccountYearlyCostMaximum (operations : Nat) (averageFee paidToOtherBanks : NatCents) : NatCents := chargeableOperations operations * averageFee + paidToOtherBanks

/-- The free account saves 36 euros a year, whatever the use. -/
theorem free_account_saves_the_monthly_fee (n : Nat) (f o : NatCents) : basicYearlyCostMaximum n f o = euros 36 + freeAccountYearlyCostMaximum n f o := by
  simp only [basicYearlyCostMaximum, freeAccountYearlyCostMaximum, basicMonthlyFeeMaximum, euros]
  unfold NatCents at *
  omega

/-- [RDL:2017:19 art. 5] «por escrito y de manera gratuita, expresando las razones concretas en las que se funda, sin demora injustificada, y a más tardar en un plazo máximo de diez días hábiles a contar desde la fecha de recepción de la solicitud completa.» Not where money-laundering rules or security forbid it. -/
def refusalToldBy (p : Place) (complete : Date) : Date := adminDaysExpiry p complete 10

/-- Services without limit of number: [RDL:2017:19 art. 8] «Las cuentas de pago básicas permitirán al cliente, al menos, ejecutar una cantidad ilimitada de operaciones de los siguientes servicios» -/
inductive Service where
  | openUseClose | deposit
  /-- Cash at the branches of the bank or cash machines in the Union. -/
  | cash
  | directDebit | debitCard | transfer
  | overdraft | creditCard
  deriving DecidableEq, Repr

def Service.basic : Service → Bool
  | .overdraft | .creditCard => false
  | _ => true

inductive EndReason where
  /-- Used deliberately for unlawful ends. -/
  | unlawfulUse
  /-- No operation for more than 24 months in a row. -/
  | dormant
  /-- Obtained with wrong information without which he had no right to it. -/
  | wrongInformation
  /-- No longer a lawful resident of the Union, and not one who cannot be expelled. -/
  | notResident
  /-- He later opened another account with the same services in Spain. -/
  | secondAccount
  /-- Papers for the checks on money laundering not given. -/
  | papersMissing
  deriving DecidableEq, Repr

/-- When the end of a basic account by the bank takes effect at the earliest. For no other reason can the bank end it.
    [RDL:2017:19 art. 6] «Que no se haya efectuado ninguna operación en la cuenta durante más de 24 meses consecutivos.» «Que el cliente no resida legalmente en la Unión Europea, con excepción del supuesto previsto en el artículo 3.c).»
    [RDL:2017:19 art. 7] «al menos dos meses antes de que la resolución sea efectiva» «Si la entidad de crédito resuelve el contrato por las razones indicadas en las letras a), c) o f) del artículo anterior, la resolución será efectiva de forma inmediata» -/
def basicEndsFrom (r : EndReason) (told : Date) : Date :=
  match r with
  | .dormant | .notResident | .secondAccount => civilExpiry told (.months 2)
  | .unlawfulUse | .wrongInformation | .papersMissing => told

/-- Household of a client, for the free basic account. -/
structure Household where
  /-- Persons; one if he belongs to no family unit. -/
  members : Nat
  largeFamily : Bool
  /-- A member with a recognised disability of 33 per cent or more. -/
  disabled33 : Bool
  /-- Gross income of a year of the whole unit. -/
  income : NatCents
  /-- A member owns real estate besides the home, or a right on it, or is the beneficial owner of a company. -/
  ownsOtherProperty : Bool
  victimOfTrafficking : Bool

/-- Threshold in half multiples of the *IPREM* of twelve payments. [RD:2019:164 art. 3] «Tres veces el indicador público de renta de efectos múltiples de doce pagas, vigente en el momento de efectuar la solicitud cuando se trate de personas no integradas en ninguna unidad familiar. 2.º Tres veces y media dicho indicador cuando se trate de personas integradas en alguna de las modalidades de unidad familiar con menos de cuatro miembros. 3.º Cuatro veces dicho
    indicador cuando se trate de unidades familiares integradas por cuatro o más miembros o que tengan reconocida su condición de familia numerosa» -/
def Household.halves (h : Household) : Nat :=
  if h.members ≥ 4 || h.largeFamily || (h.disabled33 && decide (2 ≤ h.members)) then 8 else if h.members ≥ 2 then 7 else 6

/-- Whether the basic account is free. All holders and authorised persons must be in this situation. [RD:2019:164 art. 2] «cuando todos los titulares y autorizados de una cuenta de pago básica se encuentren en la situación especial de vulnerabilidad o riesgo de exclusión financiera»
    [RD:2019:164 art. 3] «No concurra titularidad, directa o indirecta, o derecho real alguno sobre bienes inmuebles, excluida la vivienda habitual, ni titularidad real de sociedades mercantiles, por parte de ninguno de los miembros que integren la unidad familiar. c) Sea víctima de trata o explotación sexual, en cuyo caso quedará exenta de cumplir los requisitos de los apartados a) y b).» -/
def freeBasicAccount (hs : List Household) (iprem12 : NatCents) : Bool :=
  hs.all fun h => h.victimOfTrafficking || (decide (2 * h.income ≤ h.halves * iprem12) && !h.ownsOtherProperty)

/-- FINDING: [RD:2019:164 art. 3] the higher threshold for a disability is given to «unidades familiares que tengan en su seno a una persona con grado de discapacidad igual o superior al 33 por ciento», so that a disabled person who lives alone and is in no family unit has the lowest one, with a third less income allowed than for the same person with a relative. -/
theorem disabled_alone_lowest (i : NatCents) :
    (Household.mk 1 false true i false false).halves = 6 ∧ (Household.mk 2 false true i false false).halves = 8 := by constructor <;> rfl

/-- Whether the account counts as recognised as free on `today` although the bank said nothing. `papersComplete`: day on which the client had given all the papers.
    [RD:2019:164 art. 4] «El reconocimiento o la denegación de la condición de gratuidad se comunicará al cliente, por escrito y de manera gratuita, en el plazo máximo de treinta días desde la fecha de la aportación completa por el cliente de la información» «Se entenderá que la entidad de crédito reconoce la gratuidad una vez transcurrido ese plazo sin haber remitido comunicación al cliente.» -/
def freeBySilence (papersComplete : Date) (answered : Bool) (today : Date) : Bool := !answered && decide (papersComplete.addDays 30 < today)

/-- The account stays free for two years, renewed for two years each time if the situation goes on. `effectsFrom` is the day of the application: [RD:2019:164 art. 2] «Los efectos de dicho reconocimiento se producirán a partir de la fecha de solicitud del cliente a la entidad de crédito.» [RD:2019:164 art. 6] «se mantendrá durante el periodo de dos años a contar desde la fecha de los efectos de su reconocimiento, salvo que la entidad pueda acreditar que el cliente ha dejado de estar dentro de colectivo de vulnerabilidad» -/
def freeUntil (effectsFrom : Date) : Date := civilExpiry effectsFrom (.years 2)

/-! ## Change of the bank -/

/-- Last days for the two banks: the new one asks within two working days after the authorisation, the old one answers within five. [RDL:2017:19 art. 13] «En el plazo máximo de dos días hábiles a contar desde la recepción de la autorización del cliente» «en un plazo máximo de cinco días hábiles.» The day of the change set by the client «no podrá ser inferior a seis días hábiles» after the new bank has the information. All holders must ask for it. -/
def newBankAsksBy (p : Place) (authorised : Date) : Date := adminDaysExpiry p authorised 2
def oldBankAnswersBy (p : Place) (asked : Date) : Date := adminDaysExpiry p asked 5
def earliestChange (p : Place) (informationReceived : Date) : Date := adminDaysExpiry p informationReceived 6

set_option maxRecDepth 4000 in
/-- At the longest thirteen working days pass until a change that the client wants as soon as possible. -/
example : earliestChange .plain (oldBankAnswersBy .plain (newBankAsksBy .plain ⟨2026, 3, 2⟩)) = ⟨2026, 3, 19⟩ := by decide

/-- [RDL:2017:19 art. 12] «podrán denegar la transferencia del saldo acreedor de una cuenta de pago a aquellos clientes que tengan obligaciones exigibles y pendientes de cargo en dicha cuenta» [RDL:2017:19 art. 14] For its mistakes a bank pays «cualquier perjuicio financiero, incluidos los gastos e intereses». -/
def mayKeepBalance (dueDebtsOnAccount : Bool) : Bool := dueDebtsOnAccount

/-! ## Transparency -/

/-- Whether the order on transparency applies. [BOE-A-2011-17015 art. 2] «Se entenderá, a estos efectos, por clientes y clientes potenciales a las personas físicas.» «Cuando el cliente actúe en el ámbito de su actividad profesional o empresarial, las partes podrán acordar que no se aplique total o parcialmente lo previsto en esta orden, con la excepción de lo establecido en el capítulo II del título III.»
    That chapter is on the loans of the act on credit for real estate (L 5/2019): `mortgageChapter`. -/
def orderApplies (naturalPerson businessPurpose excludedByContract mortgageChapter : Bool) : Bool :=
  naturalPerson && !(businessPurpose && excludedByContract && !mortgageChapter)

/-- Whether a fee can be charged. [BOE-A-2011-17015 art. 3] «Sólo podrán percibirse comisiones o repercutirse gastos por servicios solicitados en firme o aceptados expresamente por un cliente y siempre que respondan a servicios efectivamente prestados o gastos habidos.» -/
def feeAllowed (requestedOrAccepted renderedOrCostIncurred : Bool) : Bool := requestedOrAccepted && renderedOrCostIncurred

inductive Change where
  /-- Any term that the bank may change alone. -/
  | term
  /-- Limits or new drawings after a breach by the client. -/
  | limitAfterBreach
  /-- Better for the client. -/
  | favourable
  deriving DecidableEq, Repr

/-- First day of a change that the bank may make alone, for contracts other than on payment services, where two months hold (`PaymentServices.changeBinds`). [BOE-A-2011-17015 art. 8] «con una antelación no inferior a un mes, siempre que la duración inicial del contrato exceda de este plazo» «con una antelación no inferior a diez días. No obstante, las modificaciones que fuesen más favorables para el cliente podrán aplicarse inmediatamente.» -/
def changeFrom (c : Change) (told : Date) : Date :=
  match c with
  | .term => civilExpiry told (.months 1)
  | .limitAfterBreach => told.addDays 10
  | .favourable => told

/-- Statement of an account: [BOE-A-2011-17015 art. 15] «deberán comunicar gratuitamente al cliente, al menos mensualmente, el extracto de todos los movimientos producidos en su cuenta corriente, si los hubiera» And each January the fees and interest of the year before.
    Heirs: [BOE-A-2011-17015 art. 8] «Las entidades de crédito deberán facilitar la información que permita a los herederos de un cliente, una vez acreditada tal condición, conocer su situación patrimonial en la entidad de crédito al tiempo del fallecimiento del causante.» -/
def heirMayAsk (provedHeir : Bool) (balanceDay death : Date) : Bool := provedHeir && decide (balanceDay = death)

/-! ## Complaints -/

/-- Who must answer the complaints of clients by the act on financial reform. -/
inductive Entity where
  /-- Banks, savings banks, credit cooperatives, financial credit establishments. -/
  | creditInstitution
  | paymentOrEMoneyInstitution
  | insurer | insuranceBroker
  | investmentFirm | fundManager | pensionFundManager
  /-- Lender of loans on real estate that is no bank. -/
  | mortgageLender
  /-- `wide`: works in more than one autonomous community. -/
  | creditIntermediary (wide : Bool)
  /-- Firm that gives consumer credit and is none of the above. -/
  | otherLender
  deriving DecidableEq, Repr

/-- [L:2002:44 art. 29] «los prestamistas inmobiliarios que no sean entidades de crédito, los intermediarios de crédito, cuando operen en el ámbito geográfico superior al de una comunidad autónoma, las entidades financieras que operen en España en régimen de libre prestación de servicios, las entidades aseguradoras, las empresas de servicios de inversión y las sucursales en España de las entidades enumeradas con domicilio social en otro Estado estarán obligadas a atender y resolver las quejas y reclamaciones»
    Art. 29 has a new wording from 25 April 2027 by the consolidated text (its note says 25 May), which adds authorised high-cost lenders, credit establishments of limited activity and administrators of doubtful credits. -/
def Entity.mustAnswer : Entity → Bool
  | .creditIntermediary wide => wide
  | .otherLender => false
  | _ => true

/-- Form of a complaint: [L:2002:44 art. 29-ter] «en soporte papel o por medios informáticos, electrónicos o telemáticos, siempre que éstos permitan la lectura, impresión y conservación de los documentos, no pudiendo presentarse las quejas o reclamaciones por vía telefónica.» -/
def complaintInForm (onPaper durableElectronic byTelephone : Bool) : Bool := !byTelephone && (onPaper || durableElectronic)

/-- Last day for the decision of the entity. `pause`: calendar days that the client took to complete his papers or to answer a proposed refusal, ten at most each time.
    [L:2002:44 art. 29-bis] «dispondrán de un plazo de un mes, o, en el caso de los servicios de pago, del plazo de resolución previsto en el artículo 69 del Real Decreto-ley 19/2018, de 23 de noviembre, a contar desde la presentación ante ellas de la queja o reclamación, para dictar un pronunciamiento.»
    [L:2002:44 art. 29-quater] «interrumpirá el cómputo del plazo previsto en el artículo 29 bis.» For payment services: `PaymentServices.complaintAnsweredBy`. Reading adopted: the days of the pause are added; if the interruption starts the month anew, the term is longer. -/
def entityDecidesBy (filed : Date) (pause : Nat) : Date := (civilExpiry filed (.months 1)).addDays pause

/-- The decision reaches the client within ten days more: [L:2002:44 art. 29-septies] «en el plazo de diez días naturales a contar desde su fecha» -/
def decisionNotifiedBy (decided : Date) : Date := decided.addDays 10

/-- Grounds for not dealing with a complaint; no other counts. -/
inductive Refusal where
  /-- Essential data are missing and cannot be completed. -/
  | essentialDataMissing
  /-- It belongs to a court, an arbitrator or an authority, or is pending or decided there. -/
  | otherForum
  | noConcreteOperation
  /-- The same client on the same facts, already decided. -/
  | repeated
  /-- After the term set by the rules of the entity, which must be stated there. -/
  | afterTermOfRules
  /-- The claim is prescribed, or five years have gone since the facts. -/
  | tooOld (prescribed : Bool) (facts : Date)
  | anything
  deriving DecidableEq, Repr

/-- [L:2002:44 art. 29-quater] «Sólo podrá rechazarse la admisión a trámite de las quejas y reclamaciones en los casos siguientes» «en todo caso cuando haya transcurrido un plazo de 5 años desde la producción de los hechos sin que se haya presentado la reclamación o queja.» The client has ten calendar days to answer a proposed refusal. -/
def Refusal.allowed (r : Refusal) (filed : Date) : Bool :=
  match r with
  | .tooOld prescribed facts => prescribed || decide (civilExpiry facts (.years 5) < filed)
  | .anything => false
  | _ => true

/-- Whom a decision for the client binds: the entity, if the client's defender (*Defensor de la Clientela*) made it. [L:2002:44 art. 29] «La decisión del Defensor de la Clientela favorable a la reclamación vinculará a la entidad. Esta vinculación no será obstáculo a la plenitud de tutela judicial» -/
def bindsEntity (byDefender forClient : Bool) : Bool := byDefender && forClient

/-- First day on which a client can go to the complaints service of the Bank of Spain (for investments the *CNMV*, for insurance and pensions the *DGSFP*), if the entity has not decided. The complaint to the entity must have been in writing. [L:2002:44 art. 30] «deberá acreditar que ha transcurrido el plazo de un mes desde la fecha de presentación de la reclamación sin que haya sido resuelta o que ha sido denegada la admisión de la reclamación o desestimada su petición.»
    The entity itself has a month (`entityDecidesBy`), on payment services fifteen working days. -/
def mayComplainFrom (filed : Date) (refused : Option Date) : Date := refused.getD ((civilExpiry filed (.months 1)).addDays 1)

/-- The service answers in ninety calendar days, with a report that binds nobody. [L:2002:44 art. 30] «El plazo máximo para la resolución del expediente será de 90 días naturales» «que no tendrán en ningún caso carácter de acto administrativo recurrible.» After a report against it the entity must say within a month whether it corrected its conduct. -/
def reportBy (complete : Date) : Date := complete.addDays 90

/-- FINDING: a client with a complaint on a card payment has an answer due after fifteen working days, but the supervisor demands that a month has passed. The shorter term of the act on payment services therefore does not open the way to the supervisor any sooner, unless the bank refuses expressly. -/
theorem shorter_term_does_not_help : adminDaysExpiry .plain ⟨2026, 3, 2⟩ 15 < mayComplainFrom ⟨2026, 3, 2⟩ none := by decide

/-! ## Balances that nobody touches -/

/-- Whether money or securities at a bank belong to the State. `lastAct`: the last act by which an interested person exercised his right.
    [L:2003:33 art. 18] «Corresponden a la Administración General del Estado los valores, dinero y demás bienes muebles depositados en la Caja General de Depósitos y en entidades de crédito, sociedades o agencias de valores o cualesquiera otras entidades financieras, así como los saldos de cuentas corrientes, libretas de ahorro u otros instrumentos similares abiertos en estos establecimientos, respecto de los cuales no se haya practicado gestión alguna por los
    interesados que implique el ejercicio de su derecho de propiedad en el plazo de veinte años.» -/
def belongsToState (lastAct today : Date) : Bool := decide (civilExpiry lastAct (.years 20) < today)

/-- Any act within the twenty years starts them anew. -/
theorem act_saves (a t : Date) (h : t ≤ civilExpiry a (.years 20)) : belongsToState a t = false := by
  have : ¬ civilExpiry a (.years 20) < t := fun k => Int.lt_irrefl _ (Int.lt_of_lt_of_le k h)
  simp [belongsToState, this]

end SpanishLaw.Business.BankAccounts
