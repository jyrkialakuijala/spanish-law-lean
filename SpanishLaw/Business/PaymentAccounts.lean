import SpanishLaw.Business.PaymentServices

/-!
# Payment accounts: value dates, changes of rates, payment institutions, electronic money

From which day money counts on an account and from when it can be used, how interest and exchange rates may change, who may offer payment services, what a payment institution needs and how it keeps the money
of its users apart, and electronic money: issue, refund, fees, the ban on interest. Cards, transfers, refunds and the change of the other terms are in `Business/PaymentServices`; basic accounts in `Business/BankAccounts`.
Titles II and III of the decree-law (arts. 28 to 69), and so the rules on value dates and rates, hold from 24 February 2019, three months after the publication of 24 November 2018.

COVERS RDL:2018:19 2, 5, 10-11, 13-21, 23-24, 33, 54, 56-58, da-1
COVERS RD:2019:736 4, 14, 16, 21-22
COVERS L:2011:21 2, 6, 8-9, 15-18, disposicon-adicional-primera
COVERS RD:2012:778 14, 16
COVERS L:2014:10 17, 21
LEFT OUT RDL:2018:19 11, 13: contents of the file and of the register
LEFT OUT RDL:2018:19 2: which duties of information hold for payments in other currencies or with a provider outside the Union; no discrimination of users
LEFT OUT RDL:2018:19 5: services from other member states without a branch
LEFT OUT RDL:2018:19 14, 23: rules against money laundering, which hold beside
LEFT OUT RDL:2018:19 15: which duties of information hold for services on account information
LEFT OUT RDL:2018:19 18: payments already begun when the licence is revoked, which are carried out
LEFT OUT RDL:2018:19 20: access to payment systems
LEFT OUT RDL:2018:19 33: form of the proposal of the other changes, in `PaymentServices`
LEFT OUT RDL:2018:19 12: grounds for refusing the licence: sound management, fit shareholders and directors, no obstacle to supervision, minimum capital
LEFT OUT RDL:2018:19 17: what an acquirer must file; the rules on credit institutions, which hold beside this article
LEFT OUT RDL:2018:19 19: own funds by volume of business, which a regulation sets; groups
LEFT OUT RDL:2018:19 22: services in other member states
LEFT OUT RDL:2018:19 34: the other terms for instruments for small sums and for electronic money, in `PaymentServices`
LEFT OUT RDL:2018:19 25, 26, 27: accounts and audit, supervision, fines
LEFT OUT RD:2019:736 1-3, 5-13, 15, 17-20, 23-25: steps of the licence, outsourcing, calculation of own funds, limited networks
LEFT OUT RD:2019:736 16, 21: a credit by art. 20.3 of the decree-law stands apart from the red balance; which assets have no risk weight, in an EU regulation
LEFT OUT L:2011:21 1, 3-5, 7, 10-14, 16-bis, 19-23: definitions, licence, own funds, branches abroad, complaints, supervision
LEFT OUT L:2011:21 2, 8: sanctions; credit by an electronic money institution, on terms like those of `PaymentCredit`, also for services of initiation; a separate company when other business endangers it
LEFT OUT RD:2012:778 16: contents of the guarantee, the same as for payment institutions
LEFT OUT L:2014:10 17: assessment of the buyer; shares held for the placing of an issue
LEFT OUT RD:2012:778 1-13, 15, 17-29: steps of the licence, own funds, branches, supervision
-/

namespace SpanishLaw.Business.PaymentAccounts

open SpanishLaw.Core
open SpanishLaw.Business.PaymentServices (User cashAvailable changeBinds)

/-! ## Value dates and use of the money -/

/-- What the provider of the payee must exchange before it credits the money. -/
inductive Conversion where
  | none
  /-- Between the euro and the currency of a member state, or between the currencies of two member states. -/
  | withinUnionCurrencies
  | other
  deriving DecidableEq, Repr

/-- Whether the value date given to a credit is lawful. `reached`: the business day on which the sum was credited to the account of the payee's provider. The parties cannot agree on less, whatever the currency.
    [RDL:2018:19 art. 58] «La fecha de valor del abono en la cuenta de pago del beneficiario no será posterior al día hábil en que el importe de la operación de pago se abonó en la cuenta del proveedor de servicios de pago del beneficiario.» «La obligación impuesta en el presente apartado será aplicable también a los pagos efectuados en el ámbito interno de un proveedor de servicios de pago.»
    [RDL:2018:19 art. 54] «salvo lo dispuesto en el artículo 58 que no es disponible por las partes» -/
def creditValueDateLawful (reached valueDate : Date) : Bool := decide (valueDate ≤ reached)

/-- Whether the value date given to a debit is lawful. [RDL:2018:19 art. 58] «La fecha de valor del cargo en la cuenta de pago del ordenante no será anterior al momento en que el importe de la operación de pago se cargue en dicha cuenta.» -/
def debitValueDateLawful (debited valueDate : Date) : Bool := decide (debited ≤ valueDate)

/-- Day from which the payee can use the money: at once. `none`: the provider must change money from or into a currency from outside the Union, for which the article sets no time; the rule on the value date holds even then.
    [RDL:2018:19 art. 58] «se asegurará de que el importe de la operación de pago esté a disposición del beneficiario inmediatamente después de que dicho importe haya sido abonado en la cuenta del proveedor de servicios de pago del beneficiario, si por parte del proveedor de servicios de pago del beneficiario» «no hay conversión de moneda» «hay conversión de moneda entre el euro y la divisa de un Estado miembro o entre las divisas de dos Estados miembros» -/
def usableFrom (c : Conversion) (reached : Date) : Option Date :=
  match c with
  | .none | .withinUnionCurrencies => some reached
  | .other => none

/-- No day of interest can be lost between two accounts in the same bank: when the debit and the credit are made on one day, the credit counts not later than the debit. -/
theorem no_day_lost_inside_a_bank (day debitValue creditValue : Date) (h : debitValueDateLawful day debitValue = true) (k : creditValueDateLawful day creditValue = true) :
    creditValue ≤ debitValue := by
  simp only [debitValueDateLawful, creditValueDateLawful, decide_eq_true_eq] at h k
  exact Date.le_trans k h

/-- A transfer that reached the bank on Monday 9 March 2026 may have that day or an earlier one as its value date, not Tuesday. Money changed from dollars has the same value date, but no set time for its use. -/
theorem value_date_example :
    creditValueDateLawful ⟨2026, 3, 9⟩ ⟨2026, 3, 9⟩ = true ∧ creditValueDateLawful ⟨2026, 3, 9⟩ ⟨2026, 3, 10⟩ = false ∧ debitValueDateLawful ⟨2026, 3, 9⟩ ⟨2026, 3, 8⟩ = false ∧
    usableFrom .withinUnionCurrencies ⟨2026, 3, 9⟩ = some ⟨2026, 3, 9⟩ ∧ usableFrom .other ⟨2026, 3, 9⟩ = none := by decide

/-- Entries on an account that are no payment service. -/
inductive OtherEntry where
  /-- Interest, sale of securities, repayment of a deposit and the like, on a payment account or a sight account with a credit institution. -/
  | plain
  /-- A cheque, or another entry that depends on a condition; `firm`: the day on which the bank was firmly credited. -/
  | conditional (firm : Option Date)
  deriving DecidableEq, Repr

/-- Day from which the rule on value dates counts for such an entry of the day `entered`; `none`: it does not hold yet.
    [RDL:2018:19 art. da-1] «Lo dispuesto en el artículo 58 se aplicará a aquellas operaciones distintas de las contempladas en el apartado 2 del artículo 1, cuyo abono o adeudo se produzca en cuentas de pago u otras cuentas a la vista mantenidas en entidades de crédito.» «En el caso de cheques u otras operaciones sujetas a cláusula suspensiva, lo dispuesto en el artículo 58 sólo será de aplicación cuando se haya producido el abono en firme en la cuenta del proveedor de servicios de pago.» -/
def OtherEntry.countsFrom (e : OtherEntry) (entered : Date) : Option Date :=
  match e with
  | .plain => some entered
  | .conditional firm => firm

/-- Value date of cash paid in, in the currency of the account: the day itself for a consumer or a very small enterprise, a day without banking included; for others the day on which the money can be used.
    [RDL:2018:19 art. 57] «La fecha de valor del ingreso será la del día en que se realice el mismo.» «Igual fecha valor habrá de otorgarse, en ese caso, a los fondos ingresados.» `agreedLater`: the contract puts off the use to the next business day.
    With nothing agreed the firm has the money at once in `cashAvailable`, by reading. Not under this rule: cash in a currency that is not that of a member state, for which arts. 53 to 57 do not hold, or in another currency than that of the account. -/
def cashValueDate (p : Place) (u : User) (agreedLater : Bool) (paidIn : Date) : Date := cashAvailable p u agreedLater paidIn

/-- Whether the article itself gives the day: always for a consumer or a very small enterprise, for a firm only where a later day was agreed. -/
def cashDayFixedByText (u : User) (agreedLater : Bool) : Bool := u != .other || agreedLater

/-- FINDING: for a firm the article says only what may be agreed; when nothing was agreed neither its first paragraph, which is for consumers and very small enterprises, nor the second gives a day. -/
theorem firm_without_agreement_forgotten (u : User) (a : Bool) : cashDayFixedByText u a = false ↔ u = .other ∧ a = false := by cases u <;> cases a <;> decide

/-- Cash paid in on Friday 6 March 2026: a consumer can use it on Friday, a firm that agreed to it on Monday, with the same value date. [RDL:2018:19 art. 57] «se podrá establecer que se disponga del importe ingresado como máximo al día hábil siguiente al de la recepción de los fondos» -/
theorem cash_example :
    cashValueDate .plain .consumer true ⟨2026, 3, 6⟩ = ⟨2026, 3, 6⟩ ∧ cashValueDate .plain .other true ⟨2026, 3, 6⟩ = ⟨2026, 3, 9⟩ ∧
    cashValueDate .plain .microenterprise true ⟨2026, 3, 7⟩ = ⟨2026, 3, 7⟩ := by decide

/-- Currency of a payment, as far as the time of execution hangs on it. -/
inductive Currency where
  /-- In euros; within one country in the currency of a member state outside the euro; or with one change between the two made in that member state, sent in euros. -/
  | core
  /-- Any other payment in the currency of a member state. -/
  | otherMemberCurrency
  | outsideUnion
  deriving DecidableEq, Repr

/-- Most business days for the execution of a transfer; `agreed`: what the user and the provider agreed; `bothInUnion`: no provider is outside the Union. `none`: the section does not hold.
    [RDL:2018:19 art. 54] «No obstante, cuando el usuario de servicios de pago y su proveedor de servicios de pago acuerden un plazo de ejecución superior» «Las previsiones que se establecen son asimismo de aplicación para las restantes operaciones de pago, salvo acuerdo en contrario entre el usuario de servicios de pago y su proveedor de servicios de pago» «dicho plazo no excederá de cuatro días hábiles a contar desde el momento de la recepción de la orden de pago»
    [RDL:2018:19 art. 55] «como máximo al final del día hábil siguiente. No obstante, el plazo señalado podrá prolongarse en un día hábil para las operaciones de pago iniciadas en papel»
    [RDL:2018:19 art. 2] «el título III, salvo los artículos 53 a 57» for currencies from outside the Union; where a provider is outside, not «el artículo 55.1»
    Other periods may be agreed with any user for an instrument for small sums (`PaymentServices.SmallSumTerm`): [RDL:2018:19 art. 34] «no obstante lo dispuesto en los artículos 55 y 56, se apliquen otros períodos de ejecución» -/
def executionDaysMaximum (c : Currency) (bothInUnion onPaper : Bool) (agreed : Option Nat) : Option Nat :=
  let usual := if onPaper then 2 else 1
  if !bothInUnion then none else match c with
    | .core => some usual
    | .otherMemberCurrency => some (match agreed with | some n => min n 4 | none => usual)
    | .outsideUnion => none

/-- Six days agreed for a transfer in zlotys are cut to four, for one in euros to the next business day. -/
theorem agreed_days_are_cut :
    executionDaysMaximum .otherMemberCurrency true false (some 6) = some 4 ∧ executionDaysMaximum .core true false (some 6) = some 1 ∧ executionDaysMaximum .otherMemberCurrency true true none = some 2 := by decide

/-- A payee without an account with the provider that receives the money: put at his disposal by the end of the business day after the receipt; `onPaper` one day more.
    [RDL:2018:19 art. 56] «deberá ponerlos a disposición de éste en el plazo establecido en el artículo 55» Reading adopted: the time runs from the day on which that provider received the money. -/
def atDisposalWithoutAccount (p : Place) (received : Date) (onPaper : Bool) : Date := adminDaysExpiry p received (if onPaper then 2 else 1)

/-! ## Changes of interest and exchange rates -/

/-- A change of a rate under a framework contract. -/
structure RateChange where
  /-- Better for the user. -/
  favourable : Bool
  /-- The contract says that rates can change at once and without notice. -/
  atOnceAgreed : Bool
  /-- The change follows from the reference rate agreed. -/
  followsAgreedReference : Bool
  deriving DecidableEq, Repr

/-- Whether it may be applied at once and without notice.
    [RDL:2018:19 art. 33] «Las modificaciones de los tipos de interés o de cambio podrán aplicarse de inmediato y sin previo aviso, siempre que así se haya acordado en el contrato marco y que las variaciones se basen en los tipos de interés o de cambio de referencia acordados.» «No obstante, los cambios en los tipos de interés o de cambio que sean más favorables para los usuarios de servicios de pago podrán aplicarse sin previo aviso.»
    A loan or credit on the side is not a payment service; its rate follows its own contract and the rules on credit.
    With a user who is neither a consumer nor a very small enterprise the contract may set this article aside: [RDL:2018:19 art. 28] «podrán acordar que no se aplique, en todo o en parte, este título y sus disposiciones de desarrollo» (`PaymentServices.mayDepart`). -/
def RateChange.atOnce (r : RateChange) : Bool := r.favourable || (r.atOnceAgreed && r.followsAgreedReference)

/-- Whether the change binds the user from `effective`: at once in the cases above, else as any other change, two months after the proposal and with his consent. -/
def RateChange.binds (r : RateChange) (proposed effective : Date) (accepted rejected silenceCounts : Bool) : Bool :=
  r.atOnce || changeBinds proposed effective r.favourable accepted rejected silenceCounts

/-- Whether the user must be told of the change as soon as possible afterwards. `interest`: it is an interest rate; `ownFrequencyAgreed`: the contract sets how often or in what way he learns of it.
    [RDL:2018:19 art. 33] «El usuario de servicios de pago será informado de toda modificación del tipo de interés lo antes posible, a menos que las partes hayan acordado una frecuencia específica o un procedimiento de comunicación o puesta a disposición de la información.»
    Rates must be applied «de una forma neutra y que no resulte discriminatoria con respecto a los usuarios de servicios de pago». -/
def toldSoonAfter (interest ownFrequencyAgreed : Bool) : Bool := interest && !ownFrequencyAgreed

/-- FINDING: exchange rates may change at once and without notice as interest rates may, but the duty to tell the user afterwards is written for interest rates only. -/
theorem exchange_rate_changes_untold (agreed : Bool) : toldSoonAfter false agreed = false ∧ toldSoonAfter true false = true := ⟨rfl, rfl⟩

/-- An index rises and the contract follows it: at once. The bank raises its margin on its own: only two months after the proposal, and not if the user says no. -/
theorem margin_is_no_reference :
    (RateChange.mk false true true).binds ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ false false false = true ∧ (RateChange.mk false true false).binds ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ false false true = false ∧
    (RateChange.mk false true false).binds ⟨2026, 3, 2⟩ ⟨2026, 5, 2⟩ false false true = true ∧ (RateChange.mk false true false).binds ⟨2026, 3, 2⟩ ⟨2026, 5, 2⟩ false true true = false := by decide

/-! ## Who may offer payment services -/

/-- The payment services of the act. [RDL:2018:19 art. 1] «Los servicios que permiten el ingreso de efectivo en una cuenta de pago» «Los servicios que permiten la retirada de efectivo de una cuenta de pago» «La ejecución de operaciones de pago, incluida la transferencia de fondos» «La ejecución de operaciones de pago cuando los fondos estén cubiertos por una línea de crédito» «La emisión de instrumentos de pago o adquisición de operaciones de pago.» «El envío de dinero.» «Los servicios de iniciación de pagos.» «Los servicios de información sobre cuentas.» -/
inductive Service where
  | cashIn | cashOut | execution | executionOnCredit | instruments | remittance | initiation | accountInformation
  deriving DecidableEq, Repr

/-- The services a) to f), in which the provider holds money of the users. -/
def Service.holdsMoney : Service → Bool
  | .initiation | .accountInformation => false
  | _ => true

/-- A business that offers payment services by profession. -/
inductive Offeror where
  | creditInstitution
  /-- Electronic money institution; for a Spanish branch of a foreign one, services tied to its electronic money. -/
  | electronicMoneyInstitution
  /-- With a licence of the Banco de España and in its register. -/
  | paymentInstitution
  /-- In the register without a licence: small ones (`mayStayExempt`), and those that only give information on accounts. -/
  | registeredOnly
  | postOffice
  /-- Central bank, state, region or municipality; `asAuthority`: acting as a public authority. -/
  | publicBody (asAuthority : Bool)
  /-- An institution of another member state with the right to serve here. -/
  | fromOtherMemberState
  | anybodyElse
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 5] «solo podrán prestar, con carácter profesional, los servicios de pago relacionados en el artículo 1 las siguientes categorías de proveedores de servicios de pago» «Se prohíbe prestar cualquiera de los servicios de pago enumerados en el artículo 1 a toda persona física o jurídica que no sea proveedor de servicios de pago ni esté explícitamente excluida del ámbito de aplicación de este real decreto-ley.»
    «cuando no actúen en su condición de autoridades públicas» Activities outside the act (`PaymentServices`) need no licence. -/
def Offeror.mayOffer : Offeror → Bool
  | .anybodyElse => false
  | .publicBody asAuthority => !asAuthority
  | _ => true

/-- Day after which a silent Banco de España has refused the licence; `complete`: the day on which it had the whole file. An answer must still come.
    [RDL:2018:19 art. 11] «La solicitud de autorización deberá ser resuelta dentro de los tres meses siguientes a su recepción o al momento en que se complete la documentación necesaria para adoptar la decisión. La solicitud de autorización se entenderá desestimada por silencio administrativo si transcurrido ese plazo máximo no se hubiera notificado resolución expresa» -/
def licenceRefusedAfter (p : Place) (complete : Date) : Date := adminExpiry p complete (.months 3)

/-- Whether the business may begin: licence, company in the commercial register, and entry in the register of the Banco de España. [RDL:2018:19 art. 13] «Una vez obtenida la autorización y tras su constitución e inscripción en el Registro Mercantil, las entidades de pago deberán, antes de iniciar sus actividades, quedar inscritas en el registro especial del Banco de España.» -/
def mayBegin (licensed inCommercialRegister inSpecialRegister : Bool) : Bool := licensed && inCommercialRegister && inSpecialRegister

/-- Whether a small business may offer the services with the entry in the register alone. `monthlyAverage`: average of the last twelve months, by month, its agents included; for a new one, that of its business plan.
    [RDL:2018:19 art. 14] «quedarán exentas del régimen previsto en este título, si bien deberán inscribirse» «el valor total medio de las operaciones de pago ejecutadas en los 12 meses precedentes por la persona de que se trate, incluidos los posibles agentes con respecto a los cuales asume plena responsabilidad, no exceda de 3.000.000 euros mensuales» «a menos que el Banco de España exija la modificación de dicho plan» «ninguna de las personas físicas responsables de la gestión o el ejercicio de la actividad haya sido condenada por delitos de blanqueo de capitales o financiación del terrorismo u otros delitos de carácter financiero»
    It cannot serve other countries of the Union: «no podrá ejercer los derechos de establecimiento y libre prestación de servicios en el territorio de la Unión Europea». The article on keeping the users' money apart (21) is not among those that it keeps: «les será de aplicación lo previsto en los artículos 20, 23, 26, y 27». -/
def mayStayExempt (services : List Service) (monthlyAverage : NatCents) (managerConvicted : Bool) : Bool :=
  services.all Service.holdsMoney && decide (monthlyAverage ≤ euros 3000000) && !managerConvicted

/-- Day after which the entry of a small business counts as made, if the Banco de España has said nothing. Here silence is a yes, unlike with the licence.
    [RD:2019:736 art. 4] «Transcurridos veinte días desde la presentación de la documentación prevista en párrafo anterior se entenderá producido el registro.» Working days, by the general rule on procedure (reading adopted). -/
def entryMadeAfter (p : Place) (filed : Date) : Date := adminDaysExpiry p filed 20

/-- Last day to ask for the full licence once the average has gone over. [RDL:2018:19 art. 14] «Deberá solicitar la autorización prevista en el artículo 11 en el plazo de 30 días naturales a contar desde el momento en el que el valor total medio de las operaciones de pago ejecutadas en los 12 meses precedentes exceda de 3.000.000 euros mensuales.» -/
def fullLicenceAskedBy (p : Place) (exceeded : Date) : Date := adminExpiry p exceeded (.days 30)

/-- How a business came to offer payment services. -/
inductive Standing where
  | licensed | exempt | informationOnly
  deriving DecidableEq, Repr

/-- Whether the money of the users must be kept apart or insured. `demanded`: the Banco de España has asked it of a small business.
    [RDL:2018:19 art. 21] «Las entidades de pago que presten los servicios de pago a que se refieren las letras a) a f) del artículo 1.2 protegerán los fondos recibidos de los usuarios de servicios de pago»
    [RD:2019:736 art. 4] «exentas del régimen de autorización previsto en el artículo 1, así como del resto de disposiciones de este real decreto, salvo los artículos 5, 8, 12 a 15, y 27, en lo que les corresponda» «El Banco de España podrá exigir el cumplimiento de los requisitos de garantía previstos en el artículo 16, cuando, a su juicio, sea necesario para garantizar la protección del usuario de servicios de pago y la confianza en los sistemas de pago.»
    For information on accounts [RDL:2018:19 art. 15] «no les será de aplicación lo previsto en los artículos 10.1, 11, 12, 14, 16.1, 17, 18, 19, 20 y 21». -/
def Standing.mustSafeguard (s : Standing) (services : List Service) (demanded : Bool) : Bool :=
  services.any Service.holdsMoney && match s with
    | .licensed => true
    | .exempt => demanded
    | .informationOnly => false

/-- FINDING: a small money remitter that handles up to three million euros a month need not keep the money of its users apart: art. 21 is not among the articles left to it, nor art. 16 of the decree. Only a demand of the Banco de España in the single case brings the duty. -/
theorem small_firms_need_not_safeguard :
    mayStayExempt [.remittance] (euros 3000000) false = true ∧ Standing.exempt.mustSafeguard [.remittance] false = false ∧ Standing.exempt.mustSafeguard [.remittance] true = true ∧ Standing.licensed.mustSafeguard [.remittance] false = true ∧
    mayStayExempt [.remittance] (euros 3000000 + 1) false = false ∧ mayStayExempt [.initiation] 0 false = false := by decide

/-- Least capital, at all times. The own funds that grow with the business come on top. `none`: only information on accounts, for which the article asks none.
    [RDL:2018:19 art. 19] «en caso de que la entidad de pago solo preste el servicio de pago a que se refiere el artículo 1.2.f), su capital no será en ningún momento inferior a 20.000 EUR» «en caso de que la entidad de pago preste el servicio de pago a que se refiere el artículo 1.2.g), su capital no será en ningún momento inferior a 50.000 EUR» «en caso de que la entidad de pago preste cualquiera de los servicios de pago a que se refieren las letras a) a e) del artículo 1.2, su capital no será en ningún momento inferior a 125.000 EUR»
    Reading adopted: money remittance together with information on accounts keeps the 20 000, although the first letter speaks of who offers «solo» the one service, and no other letter names this pair. -/
def leastCapital (services : List Service) : Option NatCents :=
  if services.any (fun s => s.holdsMoney && s != .remittance) then some (euros 125000)
  else if services.contains .initiation then some (euros 50000)
  else if services.contains .remittance then some (euros 20000)
  else none

theorem capital_example :
    leastCapital [.remittance] = some (euros 20000) ∧ leastCapital [.remittance, .initiation] = some (euros 50000) ∧ leastCapital [.remittance, .instruments] = some (euros 125000) ∧ leastCapital [.accountInformation] = none := by decide

/-- Whether professional liability insurance, or a guarantee like it, is a condition. [RDL:2018:19 art. 16] «Las entidades de pago que soliciten autorización para prestar los servicios de pagos señalados en el artículo 1.2.g) estarán obligadas, como condición para su autorización, a tener un seguro de responsabilidad civil profesional» «Las entidades prestadoras del servicio de información sobre cuentas quedarán obligadas, como condición para su registro, a tener un seguro de responsabilidad civil profesional» -/
def needsInsurance (services : List Service) : Bool := services.any (!·.holdsMoney)

/-- Whether a planned purchase or sale of a share must be told to the Banco de España beforehand, in writing. Shares of the capital or votes in hundredths of a per cent; `control`: control would be won or lost.
    [RDL:2018:19 art. 17] «de tal manera que la proporción de derechos de voto o de capital poseída pase a ser igual o superior al 20, 30 o 50 por ciento, o que, en virtud de la adquisición, pudiera llegar a controlar la entidad de pago, deberá notificar su intención previamente y por escrito al Banco de España» «pase a ser inferior al 20, 30 o 50 por ciento»
    A share is significant from ten per cent, or below it with a notable influence; the rules on credit institutions hold too: «a las entidades de pago les resultará de aplicación el régimen en materia de participaciones significativas previsto para las entidades de crédito». So `false` here is no leave to say nothing: see `significantShareToldBefore`. -/
def shareChangeToldBefore (before after : BasisPoints) (control : Bool) : Bool :=
  control || [2000, 3000, 5000].any fun t => decide (before < t) != decide (after < t)

/-- The same with the rules on credit institutions, which hold for payment institutions too: to reach ten per cent, or to fall below it, must also be told beforehand. A holding below ten per cent with a notable influence is significant as well (not modelled).
    [L:2014:10 art. 17] «haya decidido bien adquirir, directa o indirectamente, una participación significativa en una entidad de crédito española» [L:2014:10 art. 21] «haya decidido dejar de tener, directa o indirectamente, una participación significativa en una entidad de crédito, lo notificará con carácter previo al Banco de España» -/
def significantShareToldBefore (before after : BasisPoints) (control : Bool) : Bool :=
  shareChangeToldBefore before after control || decide (before < 1000) != decide (after < 1000)

/-- Whether a holding just acquired must be told at once, in writing, to the Banco de España and to the institution: from five per cent on. [L:2014:10 art. 17] «el porcentaje de derechos de voto o de capital poseído resulte igual o superior al 5 por ciento, lo comunicará inmediatamente y por escrito al Banco de España y a la entidad de crédito correspondiente» -/
def shareToldAtOnce (after : BasisPoints) : Bool := decide (500 ≤ after)

/-- From nothing to twelve per cent: art. 17 of the decree-law alone names no such step, the rules on credit institutions do. From twelve to nineteen: neither. -/
theorem ten_per_cent_is_told :
    shareChangeToldBefore 0 1200 false = false ∧ significantShareToldBefore 0 1200 false = true ∧ significantShareToldBefore 1200 1900 false = false ∧ significantShareToldBefore 1900 2000 false = true ∧
    significantShareToldBefore 1200 900 false = true ∧ shareToldAtOnce 500 = true := by decide

/-- Whether the licence or the entry may be taken away for lack of use. `interruptedFrom`: the day on which a running business in fact stopped. The other grounds: false statements, conditions no longer met, no insurance, renunciation, danger to the payment system, a sanction.
    [RDL:2018:19 art. 18] «Si no hace uso de la autorización o registro en un plazo de doce meses.» «Si interrumpe de hecho las actividades autorizadas o registradas durante un período superior a seis meses.» The day on which the twelve months end still belongs to them. -/
def lapsedThroughDisuse (licensed : Date) (begun : Bool) (interruptedFrom : Option Date) (today : Date) : Bool :=
  (!begun && decide (licensed.addMonths 12 < today)) || match interruptedFrom with
    | some d => begun && decide (d.addMonths 6 < today)
    | none => false

/-- Licensed on 2 March 2026: a start on 2 March 2027 is still in time, the day after the licence can be taken away. -/
theorem disuse_example :
    lapsedThroughDisuse ⟨2026, 3, 2⟩ false none ⟨2027, 3, 2⟩ = false ∧ lapsedThroughDisuse ⟨2026, 3, 2⟩ false none ⟨2027, 3, 3⟩ = true ∧
    lapsedThroughDisuse ⟨2026, 3, 2⟩ true (some ⟨2026, 9, 1⟩) ⟨2027, 3, 1⟩ = false ∧ lapsedThroughDisuse ⟨2026, 3, 2⟩ true (some ⟨2026, 9, 1⟩) ⟨2027, 3, 2⟩ = true := by decide

/-! ## What a payment institution may do -/

/-- Things that a payment institution does with money. -/
inductive Activity where
  /-- Deposits or other money of the public that must be paid back. -/
  | takeDeposits
  | issueElectronicMoney
  /-- Accounts used for payments and nothing else. -/
  | paymentAccount
  /-- A savings account, or one used for other ends too. -/
  | otherAccount
  /-- Currency exchange, safekeeping, data, guarantee of payments, payment systems, other business. -/
  | ancillary
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 10] «Las entidades de pago no podrán llevar a cabo la captación de depósitos u otros fondos reembolsables del público» «ni emitir dinero electrónico» [RDL:2018:19 art. 20] «Las entidades de pago únicamente podrán mantener cuentas de pago que se utilicen de forma exclusiva para operaciones de pago.» «la prestación de servicios operativos o servicios auxiliares estrechamente relacionados» «las actividades empresariales distintas de la prestación de servicios de pago»
    If the other business endangers it, the Banco de España may ask for a separate company. -/
def Activity.allowed : Activity → Bool
  | .paymentAccount | .ancillary => true
  | _ => false

/-- A credit given by a payment institution. -/
structure PaymentCredit where
  /-- For a payment on a credit line or with a payment instrument (letters d and e). -/
  forCreditLineOrInstrument : Bool
  /-- Credit is not the main business, and this one is only for the execution of a payment. -/
  ancillary : Bool
  months : Nat
  fromUsersMoney : Bool
  ownFundsAdequate : Bool
  deriving DecidableEq, Repr

/-- [RDL:2018:19 art. 20] «Que no constituya su actividad principal y se trate de un crédito concedido exclusivamente en relación con la ejecución de una operación de pago, sin perjuicio de lo dispuesto en la normativa de crédito al consumo respecto a la concesión de créditos mediante tarjeta de crédito» «sea reembolsado dentro de un plazo corto que, en ningún caso, supere los doce meses» «Que dicho crédito no se conceda con cargo a los fondos recibidos o en posesión a efectos de la ejecución de una operación de pago» «Que los fondos propios de la entidad de pago sean en todo momento adecuados»
    The rules on consumer credit hold beside: [RD:2019:736 art. 22] «así como a la Ley 16/2011, de 24 de junio, de contratos de crédito al consumo» -/
def PaymentCredit.lawful (c : PaymentCredit) : Bool := c.forCreditLineOrInstrument && c.ancillary && decide (c.months ≤ 12) && !c.fromUsersMoney && c.ownFundsAdequate

/-- Whether a payment account with a payment institution (not one with a bank) may stand in the red without a credit of that kind. `byPayee`: the debit came from a payment started by the payee, as a direct debit or a card. `since`: the day on which it went below zero.
    [RD:2019:736 art. 21] «únicamente podrán presentar saldo deudor como resultado de la prestación de servicios de pago iniciados por el beneficiario de los mismos, pero nunca por operaciones de pago iniciadas directamente por el ordenante titular de la cuenta de pago» «deberán reponerse en el plazo máximo de un mes y su importe no podrá exceder, en ningún momento, de la cuantía de 600 euros» -/
def debitBalanceAllowed (byPayee : Bool) (debit : NatCents) (since today : Date) : Bool := byPayee && decide (debit ≤ euros 600) && decide (today ≤ civilExpiry since (.months 1))

theorem debit_balance_example :
    debitBalanceAllowed true (euros 600) ⟨2026, 3, 2⟩ ⟨2026, 4, 2⟩ = true ∧ debitBalanceAllowed true (euros 600) ⟨2026, 3, 2⟩ ⟨2026, 4, 3⟩ = false ∧ debitBalanceAllowed false (euros 5) ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ = false := by decide

/-! ## The money of the users -/

/-- Last day by whose end money that is still held must be in a separate account with a credit institution, or in safe assets: the business day after the receipt.
    [RDL:2018:19 art. 21] «Los fondos no se confundirán en ningún momento con los fondos de ninguna persona física o jurídica que no sean usuarios de servicios de pago» «en caso de que todavía estén en posesión de la entidad de pago y aún no se hayan entregado al beneficiario o transferido a otro proveedor de servicios de pago al final del día hábil siguiente al día en que se recibieron los fondos, se depositarán en una cuenta separada en una entidad de crédito o se invertirán en activos seguros, líquidos y de bajo riesgo» -/
def separatedBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 1

/-- One of the two methods. -/
inductive Safeguard where
  /-- `named`: the sight deposit names them as balances of clients of the institution; `bankInUnion`: with a supervised credit institution domiciled in the Union. Or `noRiskAssets`: assets without a risk weight. -/
  | separate (named bankInUnion noRiskAssets : Bool)
  /-- `sameGroup`: the insurer or bank belongs to the group of the institution; `firstDemand`: direct and on first demand; `cancellable`: the guarantor alone may cancel or shorten it; `covered`: the sum. -/
  | guarantee (sameGroup firstDemand cancellable coversAgents : Bool) (covered : NatCents)
  deriving DecidableEq, Repr

/-- Whether the method does for `held`, the money of the users at that time, that with agents and in transit included.
    [RDL:2018:19 art. 21] «una compañía de seguros o de una entidad de crédito que no pertenezcan al mismo grupo que la propia entidad de pago, por una cantidad equivalente a la que habría sido separada en caso de no existir la póliza de seguro u otra garantía comparable»
    [RD:2019:736 art. 16] «Depósitos a la vista en entidades de crédito sometidas a supervisión prudencial y domiciliadas en Estados miembros de la Unión Europea.» «Activos que tengan una ponderación nula a efectos del riesgo de crédito» «La garantía será directa y a primer requerimiento.» «permita al proveedor de la garantía o seguro, cancelar unilateralmente o reducir el vencimiento de dicha garantía o seguro» «Cubrirá asimismo los fondos en poder de los agentes de la entidad de pago.» Not modelled, but needed: the guarantor «deberá estar autorizada para prestar servicios en España». -/
def Safeguard.enough (s : Safeguard) (held : NatCents) : Bool :=
  match s with
  | .separate named bankInUnion noRiskAssets => (named && bankInUnion) || noRiskAssets
  | .guarantee sameGroup firstDemand cancellable coversAgents covered => !sameGroup && firstDemand && !cancellable && coversAgents && decide (held ≤ covered)

/-- What the users have when the institution becomes insolvent. -/
inductive InInsolvency where
  /-- They take their money out of the insolvency before all creditors. -/
  | absoluteSeparation
  /-- The insurer or bank pays. -/
  | paidByGuarantor
  deriving DecidableEq, Repr

/-- `deposited`: the money was already in the separate account. `none`: the act says nothing special.
    [RDL:2018:19 art. 21] «Una vez depositados los fondos en una cuenta separada, los fondos quedarán protegidos y los usuarios de servicios de pago, en caso de concurso de la entidad de pago, gozarán de un derecho absoluto de separación sobre las cuentas y activos mencionados en el párrafo precedente, con respecto a posibles reclamaciones de otros acreedores de la entidad de pago.» «que se hará efectiva en caso de que la entidad de pago sea incapaz de hacer frente a sus obligaciones financieras»
    [RD:2019:736 art. 16] «La garantía o seguro se hará efectiva en caso de que haya sido dictado auto de declaración de concurso de la entidad de pago.» -/
def inInsolvency (s : Safeguard) (deposited : Bool) : Option InInsolvency :=
  match s with
  | .separate .. => if deposited then some .absoluteSeparation else none
  | .guarantee .. => some .paidByGuarantor

/-- FINDING: with a separate account the right of separation begins only once the money is there, and that may lawfully be the end of the next business day. Money received on Thursday 2 April 2026, before Good Friday, may wait until Monday 6 April; if the institution fails on Saturday, the act gives these users no right of their own. A guarantee has no such gap. -/
theorem gap_before_the_deposit :
    separatedBy .plain ⟨2026, 4, 2⟩ = ⟨2026, 4, 6⟩ ∧ inInsolvency (.separate true true false) false = none ∧ inInsolvency (.guarantee false true false true (euros 1000)) false = some .paidByGuarantor := by decide

/-- A change of the method binds the users only after two months, as any change of the contract; a change of the guarantor does not need it.
    [RD:2019:736 art. 16] «El cambio del sistema de salvaguarda, aunque no el cambio de garante, se sujetará al régimen previsto en el artículo 33.1 del Real Decreto-ley 19/2018, de 23 de noviembre, sobre la modificación de las condiciones del contrato marco.» The method stands in the register, in the contracts, on the web page and in the advertising. -/
def safeguardChangeProposed (onlyGuarantorChanges : Bool) : Bool := !onlyGuarantorChanges

/-- Whether own money may lie in the separate account above that of the users. `told`: the day on which the Banco de España was told of it and of the sum.
    [RD:2019:736 art. 16] «únicamente cuando esta circunstancia, así como el importe del exceso, se haya comunicado al Banco de España al menos con un mes de antelación y la entidad de pago cuente, en todo momento, con fondos propios suficientes» -/
def ownMoneyInAccountAllowed (told : Option Date) (from_ : Date) (ownFundsStillEnough : Bool) : Bool :=
  match told with
  | some t => decide (civilExpiry t (.months 1) ≤ from_) && ownFundsStillEnough
  | none => false

/-! ## Agents -/

/-- Day by which the Banco de España says whether it has entered the agent; `complete`: it had the information. [RDL:2018:19 art. 23] «En un plazo de dos meses a partir de la recepción de la información a que se refiere el apartado 1, el Banco de España comunicará a la entidad si el agente ha sido incluido o no en el registro a que se refiere el artículo 13.» -/
def agentAnswerBy (p : Place) (complete : Date) : Date := adminExpiry p complete (.months 2)

/-- An agent may begin only when entered; the lapse of the two months is no entry. [RDL:2018:19 art. 23] «Los agentes podrán comenzar a prestar servicios de pago una vez inscritos en el registro.» -/
def agentMayBegin (enteredOn : Option Date) (today : Date) : Bool := match enteredOn with | some d => decide (d ≤ today) | none => false

/-- Persons through whom an institution acts. -/
inductive ActsThrough where
  | employee | agent
  /-- Somebody to whom the agent passed the task on. -/
  | delegateOfAgent
  | outsourced
  deriving DecidableEq, Repr

/-- The institution answers for all of them towards the user. [RDL:2018:19 art. 23] «Las entidades serán plenamente responsables de los actos de sus empleados y de cualesquiera agentes, personas físicas o jurídicas, a las que se hayan externalizado sus actividades.» [RD:2019:736 art. 14] «respecto de los actos realizados por sus agentes, tanto por sí mismos como por terceros en los que estos últimos puedan, en su caso, delegar»
    It checks each agent at least once a year; the agent says for whom he acts, and that he acts for two if he does. -/
def institutionLiableFor : ActsThrough → Bool := fun _ => true

/-! ## Electronic money -/

/-- Who may issue electronic money by profession. The institution of another member state stands with `electronicMoneyInstitution`, once its supervisor has told the Banco de España: [L:2011:21 art. 12] «podrán emitir dinero electrónico o prestar servicios de pago no vinculados a dicha emisión, bien mediante apertura de sucursal, bien en régimen de libre prestación de servicios».
    [L:2011:21 art. 2] «Se prohíbe a toda persona física o jurídica distinta de las recogidas en el apartado anterior emitir, con carácter profesional, dinero electrónico» «El Banco de España, cuando no actúe en su condición de autoridad monetaria.» «La Administración General del Estado, las Comunidades Autónomas y las Entidades Locales, cuando actúen en su condición de autoridades públicas.» -/
inductive Issuer where
  | creditInstitution | electronicMoneyInstitution | postOffice
  | centralBank (asMonetaryAuthority : Bool)
  | administration (asAuthority : Bool)
  /-- A payment institution, a shop, anybody else. -/
  | anybodyElse
  deriving DecidableEq, Repr

def Issuer.mayIssue : Issuer → Bool
  | .creditInstitution | .electronicMoneyInstitution | .postOffice => true
  | .centralBank asMonetaryAuthority => !asMonetaryAuthority
  | .administration asAuthority => asAuthority
  | .anybodyElse => false

/-- FINDING: the two acts turn the condition for the administration round: it may offer payment services when it does not act as a public authority, and issue electronic money when it does. -/
theorem administration_the_other_way_round (b : Bool) : (Issuer.administration b).mayIssue = !(Offeror.publicBody b).mayOffer := by simp [Issuer.mayIssue, Offeror.mayOffer]

/-- [L:2011:21 art. 6] «Las entidades de dinero electrónico deberán disponer de un capital inicial mínimo de 350.000 euros.» -/
def electronicMoneyLeastCapital : NatCents := euros 350000

/-- Electronic money for the sum received: at par and at once. [L:2011:21 art. 17] «Los emisores de dinero electrónico emitirán, al recibo de los fondos, dinero electrónico por su valor nominal.» [L:2011:21 art. 8] «se cambiarán de manera inmediata por dinero electrónico» -/
def issuedFor (received : NatCents) : NatCents := received

/-- Whether the issuer may pay this for the holding of electronic money. `growsWithTime`: interest, or any other benefit tied to the time for which it is held; a discount on purchases is not.
    [L:2011:21 art. 18] «Se prohíbe la concesión de intereses o cualquier otro beneficio relacionado con el tiempo durante el cual un titular de dinero electrónico está en posesión de dinero electrónico.» [L:2011:21 art. 8] «Dichas cuentas no podrán devengar intereses» -/
def benefitAllowed (growsWithTime : Bool) : Bool := !growsWithTime

/-- What an electronic money institution does through others. -/
inductive ThroughOthers where
  | issue | distributeOrRefund | paymentServices
  deriving DecidableEq, Repr

/-- `registered`: the person was entered with the Banco de España beforehand. [L:2011:21 art. 15] [L:2011:21 art. disposicon-adicional-primera] «No obstante lo dispuesto en el apartado anterior, las entidades de dinero electrónico no emitirán dinero electrónico por intermediación de agentes.» [L:2011:21 art. 15] «podrán distribuir y rembolsar dinero electrónico por intermediación de personas físicas o jurídicas que actúen en su nombre»
    [RD:2012:778 art. 14] «previo registro en el Banco de España» -/
def ThroughOthers.allowed (t : ThroughOthers) (registered : Bool) : Bool := t != .issue && registered

/-- Last day by whose end the money received for electronic money must be apart. Paid with a payment instrument (a card, say), it need not be before it reaches the account of the issuer (`reachedIssuer`), but in any case five business days after the issue.
    [L:2011:21 art. 9] «no deberán ser salvaguardados de acuerdo con el apartado anterior hasta que no hayan sido ingresados en la cuenta de pago de la entidad de dinero electrónico o se hayan puesto de alguna otra forma a disposición de ésta» «En cualquier caso, estos fondos habrán de ser salvaguardados transcurridos, como máximo, cinco días hábiles desde la emisión del dinero electrónico.»
    With the leave of the Banco de España it may use a guarantee instead: «No obstante lo anterior, el Banco de España, atendiendo a la singularidad del negocio de las entidades de dinero electrónico»
    [RD:2012:778 art. 16] «sujetándose al procedimiento previsto en el artículo 21.1.a) del Real Decreto-ley 19/2018» «salvo que el Banco de España autorice, conforme al artículo 9.3 de la Ley 21/2011, la utilización del método de salvaguarda previsto en el artículo 21.1.b) del citado Real Decreto-ley»
    Reading adopted: once the money has reached the issuer it has the next business day, as other money of users, but never beyond the five. -/
def electronicMoneySeparatedBy (p : Place) (issued : Date) (byInstrument : Bool) (reachedIssuer : Option Date) : Date :=
  if !byInstrument then separatedBy p issued
  else match reachedIssuer with
    | some r => Date.min (separatedBy p r) (adminDaysExpiry p issued 5)
    | none => adminDaysExpiry p issued 5

/-- Issued on Monday 2 March 2026 against a card payment that never arrives: the issuer puts the sum aside from its own money by Monday 9 March. Against a transfer: by Tuesday 3 March. -/
theorem electronic_money_set_aside :
    electronicMoneySeparatedBy .plain ⟨2026, 3, 2⟩ true none = ⟨2026, 3, 9⟩ ∧ electronicMoneySeparatedBy .plain ⟨2026, 3, 2⟩ false none = ⟨2026, 3, 3⟩ ∧
    electronicMoneySeparatedBy .plain ⟨2026, 3, 2⟩ true (some ⟨2026, 3, 4⟩) = ⟨2026, 3, 5⟩ := by decide

/-- A request to change electronic money back. -/
structure Refund where
  asked : Date
  /-- The day on which the contract ended; `none`: it still runs. -/
  contractEnded : Option Date
  /-- The contract had a set end, and the holder ended it before. -/
  holderEndedEarly : Bool
  /-- The fee stands clearly in the contract, and was told before it bound him. -/
  feeInContract : Bool
  /-- The fee is in proportion to the real cost. -/
  feeProportional : Bool
  deriving DecidableEq, Repr

/-- Whether a fee may be asked for the refund. The holder can always ask, at par: [L:2011:21 art. 17] «reembolsarán al titular del mismo, cuando éste lo solicite, en todo momento y por su valor nominal, el valor monetario del dinero electrónico de que disponga».
    [L:2011:21 art. 17] «El reembolso podrá estar sujeto a gastos únicamente si así se estipula en el contrato de conformidad con el apartado anterior y sólo en alguno de los siguientes casos» «cuando el reembolso se solicite antes de la finalización del contrato» «cuando el contrato determine una fecha de finalización y el titular del dinero electrónico haya resuelto el contrato con anterioridad a dicha fecha» «cuando el reembolso se solicite una vez transcurrido un año desde la fecha de finalización del contrato» «Todo gasto será proporcional y adecuado a los costes reales en que incurra el emisor de dinero electrónico.»
    A shop that takes electronic money as payment follows its contract with the issuer, save when it asks as a holder: «No obstante, lo previsto en los apartados 4, 5 y 6 anteriores les será de aplicación cuando soliciten el reembolso en su condición de titulares de dinero electrónico.» -/
def Refund.feeAllowed (r : Refund) : Bool :=
  r.feeInContract && r.feeProportional && (r.holderEndedEarly || match r.contractEnded with
    | none => true
    | some e => decide (r.asked < e) || decide (civilExpiry e (.years 1) < r.asked))

/-- Whether a part may be asked back, and not only all: before the end of the contract; in the year after it the whole value is paid out. [L:2011:21 art. 17] «Cuando el reembolso se solicite antes de la finalización del contrato, el titular del dinero electrónico podrá solicitar el reembolso total o parcial.» «Se reembolsará el valor monetario total del dinero electrónico que se posea.» After that year the article speaks no more of a part (`false`); the right to the whole goes on. -/
def Refund.partMayBeAsked (r : Refund) : Bool := match r.contractEnded with | none => true | some e => decide (r.asked < e)

/-- A prepaid card whose contract ended on 30 June 2025: no fee until 30 June 2026, a fee from 1 July 2026 if the contract had it. A fee that the contract does not name is never due. -/
theorem refund_fee_example :
    (Refund.mk ⟨2026, 6, 30⟩ (some ⟨2025, 6, 30⟩) false true true).feeAllowed = false ∧ (Refund.mk ⟨2026, 7, 1⟩ (some ⟨2025, 6, 30⟩) false true true).feeAllowed = true ∧
    (Refund.mk ⟨2026, 7, 1⟩ (some ⟨2025, 6, 30⟩) false false true).feeAllowed = false ∧ (Refund.mk ⟨2025, 2, 3⟩ none false true true).feeAllowed = true := by decide

/-- No fee without a clause, at any time. -/
theorem no_fee_without_clause (r : Refund) (h : r.feeInContract = false) : r.feeAllowed = false := by simp [Refund.feeAllowed, h]

/-! ## Papers -/

/-- Least years for which the papers are kept. [RDL:2018:19 art. 24] «Las entidades de pago conservarán todos los documentos necesarios a efectos del presente Título durante, al menos, seis años, sin perjuicio de lo dispuesto en la Ley 10/2010» [L:2011:21 art. 16] «Las entidades de dinero electrónico conservarán todos los documentos necesarios a efectos de esta Ley durante, al menos, cinco años, sin perjuicio de lo dispuesto en la Ley 10/2010» The rules against money laundering may ask for more. -/
def paymentPapersYears : Nat := 6
def electronicMoneyPapersYears : Nat := 5

/-- FINDING: an electronic money institution stands under both numbers. Its act takes over art. 24 of the decree-law on payment services with the six years, but [L:2011:21 art. disposicon-adicional-primera] «Sin perjuicio de lo dispuesto en esta ley», which has five; and the article with five yields too, [L:2011:21 art. 16] «así como en otras disposiciones de la Unión Europea o nacionales aplicables». Each gives way to the other. Who keeps the papers for six years breaks neither. -/
theorem five_or_six_years : electronicMoneyPapersYears < paymentPapersYears := by decide

end SpanishLaw.Business.PaymentAccounts
