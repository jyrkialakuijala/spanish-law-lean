import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Notaries

What a notary may attest and where, what makes his deed void, which deeds can be signed by video, which copy can be enforced, and three things he does in place of a court: offers of payment, demands for a debt, conciliation. Of the regulation on notaries (*Reglamento Notarial*, 1944) only the articles on witnesses and copies are read, because there the act of 1862 as printed says something else.

COVERS BOE-A-1862-4073 1, 2, 8, 17, 17-bis, 17-ter, 18, 20-29, 49, 69-71, 81-83
COVERS BOE-A-1944-6578 180-182, 224, 233
LEFT OUT BOE-A-1944-6578 180, 181: protests; nationality and age of witnesses
LEFT OUT BOE-A-1944-6578 224: electronic copies carried over to paper
LEFT OUT BOE-A-1944-6578 233: stamp duty and proof against a copy
LEFT OUT BOE-A-1862-4073 17: electronic protocol, index and tax data
LEFT OUT BOE-A-1862-4073 1, 83: definition of a notary; copies of a conciliation
LEFT OUT BOE-A-1862-4073 17-ter: consent of the bank to its policy; reading of the document on screen
LEFT OUT BOE-A-1862-4073 17-bis: electronic copies carried over to paper
LEFT OUT BOE-A-1862-4073 23, 24: tax numbers, means of payment, liability for a wrong identification
LEFT OUT CC 1: read only for the rank of rules
LEFT OUT L:2015:15 99: course of the deposit in court, read here only to compare
LEFT OUT L:2000:1 517: the other titles that can be enforced
LEFT OUT BOE-A-1862-4073 70, 71: where the demand is served; several debtors
-/

namespace SpanishLaw.Public.Notaries

open SpanishLaw.Core

/-! ## Deeds -/

/-- [BOE-A-1862-4073 art. 17] «Las escrituras públicas tienen como contenido propio las declaraciones de voluntad, los actos jurídicos que impliquen prestación de consentimiento, los contratos y los negocios jurídicos de todas clases.» «Las pólizas intervenidas tienen como contenido exclusivo los actos y contratos de carácter mercantil y financiero que sean propios del tráfico habitual y ordinario de al menos uno de sus
    otorgantes, quedando excluidos de su ámbito los demás actos y negocios jurídicos, especialmente los inmobiliarios.» «Las actas notariales tienen como contenido la constatación de hechos o la percepción que de los mismos tenga el Notario, siempre que por su índole no puedan calificarse de actos y contratos» -/
inductive Instrument where
  | deed      -- escritura
  | policy    -- póliza
  | record    -- acta
  deriving DecidableEq, Repr

inductive Matter where
  | realEstateContract
  /-- Commercial or financial contract in the ordinary trade of one of the parties. -/
  | ordinaryTradeContract
  | otherContractOrDeclaration
  | fact
  deriving DecidableEq, Repr

def fits : Instrument → Matter → Bool
  | .deed, .fact => false
  | .deed, _ => true
  | .policy, .ordinaryTradeContract => true
  | .policy, _ => false
  | .record, .fact => true
  | .record, _ => false

theorem no_land_by_policy : fits .policy .realEstateContract = false ∧ fits .deed .realEstateContract = true := by decide

/-- A notary who refuses without a just cause is liable. [BOE-A-1862-4073 art. 2] «negare sin justa causa la intervención de su oficio, incurrirá en la responsabilidad a que hubiere lugar» -/
def refusalLawful (justCause : Finding) : Option Bool := justCause.decide true false

/-- Who may be a witness. The regulation adds husbands, wives and, for the notary only, partners; it also shuts out those without discernment and those convicted of forgery or false testimony. [BOE-A-1862-4073 art. 21] «No podrán ser testigos en los instrumentos públicos los parientes, escribientes o criados del Notario autorizante. Tampoco podrán serlo los parientes de las partes interesadas en los instrumentos, ni los del Notario, unos y otros dentro del cuarto grado de consanguinidad o segundo de afinidad.»
    [BOE-A-1944-6578 art. 182] «El cónyuge o persona con análoga relación de afectividad y los parientes» «Los empleados del notario autorizante» «Los cónyuges y los parientes de los otorgantes» -/
inductive Tie where
  | none
  | spouse
  /-- Lives with the person as a husband or wife would. -/
  | partner
  | blood (degree : Nat)
  | marriage (degree : Nat)
  /-- Clerk or servant of the notary. -/
  | employee
  deriving DecidableEq, Repr

/-- Kinship within the fourth degree by blood or the second by marriage. -/
def Tie.near : Tie → Bool
  | .blood n => decide (n ≤ 4)
  | .marriage n => decide (n ≤ 2)
  | _ => false

def mayWitness (toNotary toParty : Tie) : Bool :=
  !toNotary.near && decide (toNotary ≠ .employee ∧ toNotary ≠ .spouse ∧ toNotary ≠ .partner) && !toParty.near && decide (toParty ≠ .spouse)

/-- The clerk of a party may be a witness; the clerk of the notary may not. -/
theorem whose_clerk : mayWitness .none .employee = true ∧ mayWitness .employee .none = false ∧ mayWitness .none (.blood 4) = false ∧ mayWitness .none (.blood 5) = true := by decide

theorem husbands_and_wives : mayWitness .none .spouse = false ∧ mayWitness .spouse .none = false ∧ mayWitness .partner .none = false := by decide

/-- How the notary makes sure who appears before him. [BOE-A-1862-4073 art. 23] «La afirmación de dos personas, con capacidad civil, que conozcan al otorgante y sean conocidas del Notario» «La identificación de una de las partes contratantes por la otra, siempre que de esta última dé fe de conocimiento el Notario.» «La referencia a carnets o documentos de identidad con retrato y firma expedidos por las autoridades
    públicas, cuyo objeto sea identificar a las personas.» «El cotejo de firma con la indubitada de un instrumento público anterior» -/
inductive Identified where
  | knownToNotary
  | twoPersonsKnownToNotary
  | byOtherPartyKnownToNotary
  | officialPhotoDocument
  | signatureInEarlierInstrument
  | notAtAll
  deriving DecidableEq, Repr

/-- State of an instrument between the living.
    [BOE-A-1862-4073 art. 27] «Serán nulos los instrumentos públicos» «Que contengan alguna disposición a favor del Notario que los autorice.» «En que sean testigos los parientes de las partes en ellos interesadas en el grado de que queda hecho mérito, o los parientes, escribientes o criados del mismo Notario.» «Aquellos en que el Notario no de fe del conocimiento de los otorgantes, o no supla esta diligencia en la forma
    establecida en el artículo 23 de esta Ley, o en que no aparezcan las firmas de las partes y testigos cuando deban hacerlo, y la firma, rúbrica y signo del notario.» [BOE-A-1862-4073 art. 8] «Los Notarios podrán ejercer indistintamente dentro del partido judicial en que se halle su Notaría.» -/
structure Draft where
  benefitsNotary : Bool
  /-- Relative, clerk or servant: the witnesses named in art. 27. A husband or wife is shut out by the regulation only, which does not say that the deed is void. -/
  excludedWitness : Bool
  identified : Identified
  signaturesComplete : Bool
  deriving DecidableEq, Repr

def Draft.void (d : Draft) : Bool := d.benefitsNotary || d.excludedWitness || decide (d.identified = .notAtAll) || !d.signaturesComplete

/-- A gift to a relative of the notary makes no void instrument; that clause alone has no effect, and the notary should not have attested the contract.
    [BOE-A-1862-4073 art. 22] «Ningún Notario podrá autorizar contratos que contengan disposición en su favor, o en que alguno de los otorgantes sea pariente suyo dentro del cuarto grado civil o segundo de afinidad.» [BOE-A-1862-4073 art. 28] «No producirán efecto las disposiciones a favor de parientes, dentro del grado anteriormente prohibido, del que autorizó el instrumento» `none` for the husband, wife or partner of the notary: art. 28 speaks of relatives. -/
def clauseEffective (d : Draft) (beneficiaryToNotary : Tie) : Option Bool :=
  if d.void || beneficiaryToNotary.near then some false else if beneficiaryToNotary = .spouse ∨ beneficiaryToNotary = .partner then none else some true

theorem only_the_clause_falls : (Draft.mk false false .officialPhotoDocument true).void = false ∧ clauseEffective ⟨false, false, .officialPhotoDocument, true⟩ (.blood 3) = some false := by decide

/-- How many witnesses an instrument between the living needs. Reading adopted: the regulation is followed, so two only if the notary or a party asks for them or a party cannot read or write; the act as printed asks for two always.
    [BOE-A-1944-6578 art. 180] «En la autorización de las escrituras públicas no será necesaria la intervención de testigos instrumentales, salvo que la reclamen el Notario autorizante o cualquiera de las partes, o cuando alguno de los otorgantes no sepa o no pueda leer ni escribir.» «Se exceptúan de esta disposición los testamentos, que se regirán por lo establecido en el Código Civil.»
    [BOE-A-1862-4073 art. 20] «No podrán autorizar los Notarios ningún instrumento público inter vivos sin la presencia al menos de dos testigos.» [BOE-A-1862-4073 art. 29] «no es aplicable a los testamentos, y demás disposiciones mortis causa» -/
def witnessesNeeded (byWill askedFor partyCannotReadOrWrite : Bool) : Option Nat :=
  if byWill then none else some (if askedFor || partyCannotReadOrWrite then 2 else 0)
def witnessesInActOf1862 (byWill : Bool) : Option Nat := if byWill then none else some 2

/-- Whether a deed between the living that nobody witnessed is void. It is where witnesses were needed, since the signatures of witnesses who had to sign are then missing (art. 27, third case); it is not in the ordinary case. This rests on the reading above. -/
def voidWithoutWitnesses (askedFor partyCannotReadOrWrite : Bool) : Bool := decide (witnessesNeeded false askedFor partyCannotReadOrWrite ≠ some 0)

/-- FINDING: the act of 1862 as printed still forbids every instrument between the living without two witnesses, and the regulation of 1944, which ranks below it, says that they are not necessary. Nothing in the texts at hand repeals art. 20. The article on deeds, rewritten since, speaks of their signatures with the words *en su caso*, which fits the regulation better but does not
    settle it. The ordinary deed without witnesses is treated here as good.
    [BOE-A-1862-4073 art. 17] «firmada por los otorgantes, por los testigos instrumentales, o de conocimiento en su caso, y firmada y signada por el mismo Notario» [CC art. 1] «Carecerán de validez las disposiciones que contradigan otra de rango superior.» -/
theorem act_and_regulation_disagree : witnessesInActOf1862 false = some 2 ∧ witnessesNeeded false false false = some 0 ∧ voidWithoutWitnesses false false = false ∧ voidWithoutWitnesses false true = true := by decide

/-- Language and writing: Castilian by the act, read to the parties or by them; corrections count only if saved at the end with their consent.
    [BOE-A-1862-4073 art. 25] «Los instrumentos públicos se redactarán en lengua castellana, y se escribirán con letra clara, sin abreviaturas y sin blancos.» «Los Notarios darán fe de haber leído a las partes y a los testigos instrumentales la escritura íntegra, o de haberles permitido que la lean, a su elección, antes de que la firmen» [BOE-A-1862-4073 art. 26] «Serán nulas las adiciones, apostillas, entrerenglonaduras, raspaduras y
    testados en las escrituras matrices, siempre que no se salven al fin de éstas con aprobación expresa de las partes y firmas de los que deban de suscribir el instrumento.» [BOE-A-1862-4073 art. 24] «su nombre y vecindad, los nombres y vecindad de los testigos, y el lugar, año y día del otorgamiento» -/
def correctionValid (savedAtEnd approvedByParties signed : Bool) : Bool := savedAtEnd && approvedByParties && signed

/-! ## By video -/

/-- [BOE-A-1862-4073 art. 17-ter] «Las pólizas mercantiles.» «La constitución de sociedades, nombramientos y apoderamientos mercantiles de toda clase previstos en la legislación mercantil, así como el otorgamiento de cualquier otro acto societario» «siempre que en caso de contener aportaciones de los socios al capital social sean dinerarias» «No será posible la autorización por videoconferencia de poderes generales o preventivos.» «La revocación de poderes, excepto los generales preventivos.» «Las cartas de pago y las cancelaciones de garantías.» «Las actas de junta general y las de referencia en sentido estricto.» «Los testimonios de legitimación de firmas.» «Los testamentos en situación de epidemia declarada mientras dure
    la obligación de confinamiento.» «Las declaraciones de obra nueva sin extinción de condominio, ni adjudicación de propiedad, y la división de la propiedad horizontal.» «La conciliación, salvo que el notario considere conveniente la presencia física para el buen fin del expediente.» -/
inductive RemoteAct where
  | commercialPolicy
  /-- Formation, increase of capital or any other act of a company. -/
  | companyAct (contributionsInKind : Bool)
  /-- Appointment in a company or power under commercial law, of any kind, general ones too. Reading: the bar on general powers stands in the letter on powers for lawsuits, offices and single acts. -/
  | commercialAppointmentOrPower
  | minutesOfGeneralMeetingOrReference
  | certificationOfSignature
  | powerForLawsuitOrSingleAct
  /-- Outside commercial law. -/
  | generalOrPreventivePower
  | revocationOfPower (generalPreventive : Bool)
  | receiptOrReleaseOfSecurity
  | will (confinementInEpidemic : Bool)
  | newBuildingOrHorizontalDivision
  | conciliation (notaryWantsPresence : Bool)
  | saleOfRealEstate
  | mortgage
  deriving DecidableEq, Repr

/-- The list is closed, save for what a regulation adds: [BOE-A-1862-4073 art. 17-ter] «Aquellos actos y negocios jurídicos para los que, conforme a su naturaleza, se establezca reglamentariamente.» No such regulation has been read here. -/
def byVideo : RemoteAct → Bool
  | .commercialPolicy | .commercialAppointmentOrPower | .minutesOfGeneralMeetingOrReference | .certificationOfSignature | .powerForLawsuitOrSingleAct | .receiptOrReleaseOfSecurity | .newBuildingOrHorizontalDivision => true
  | .companyAct inKind => !inKind
  | .generalOrPreventivePower | .saleOfRealEstate | .mortgage => false
  | .revocationOfPower p => !p
  | .will e => e
  | .conciliation w => !w

/-- A house is not sold by video, but the mortgage on it can be released so. -/
theorem house_by_video : byVideo .saleOfRealEstate = false ∧ byVideo .receiptOrReleaseOfSecurity = true := by decide

/-- The managing director gets his general power by video, the ageing father does not give one so. -/
theorem general_power : byVideo .commercialAppointmentOrPower = true ∧ byVideo .generalOrPreventivePower = false := by decide

/-- An electronic instrument is worth the same as one on paper; if the two versions differ, paper prevails.
    [BOE-A-1862-4073 art. 17-bis] «ha de estar sujeta a las mismas garantías y requisitos que la de todo documento público notarial y producirá los mismos efectos» «gozan de fe pública y su contenido se presume veraz e íntegro» [BOE-A-1862-4073 art. 17] «En caso de contradicción entre el contenido de la matriz en soporte papel y del protocolo electrónico prevalecerá el contenido de aquella sobre el de este.» -/
def prevailing {α : Type} (paper electronic : Option α) : Option α := match paper with
  | some p => some p
  | none => electronic

/-! ## Copies -/

/-- Whether a copy can be enforced: of a deed only one asked for as such; of a policy the certified transcript or authorised copy, with the certificate of the balance due where that is asked for. [L:2000:1 art. 517] «El testimonio expedido por el notario del original de la póliza debidamente conservada en su Libro-Registro o la copia autorizada de la misma, acompañada de la certificación a que se refiere el artículo 572.2 de esta ley.» [BOE-A-1862-4073 art. 17] «se considerará título ejecutivo aquella copia que el interesado solicite que se expida con tal carácter» [BOE-A-1862-4073 art. 17-bis] «copia simple electrónica con mero valor informativo» -/
inductive Copy where
  | firstCopyAskedForEnforcement
  | authorisedCopy
  | ofPolicy (withCertificate : Bool)
  | simpleCopy
  deriving DecidableEq, Repr

def Copy.enforceable : Copy → Bool
  | .firstCopyAskedForEnforcement => true
  | .ofPolicy c => c
  | _ => false

/-- A second copy by the act of 1862. [BOE-A-1862-4073 art. 18] «No podrán expedirse segundas o posteriores copias de la escritura matriz sino en virtud de mandato judicial, y con citación de los interesados» «Será innecesaria dicha citación en los actos unilaterales, y aun en los demás cuando pidan la copia todos los interesados.» -/
def secondCopyInActOf1862 (courtOrder summonsMade unilateral allAsk : Bool) : Bool := courtOrder && (summonsMade || unilateral || allAsk)

/-- Who gets a copy, first or later, from the notary himself. The Supreme Court annulled in 2008 the words of paragraph 4 of art. 224 that made electronic copies expire after sixty days; paragraph 1, quoted here, stands.
    [BOE-A-1944-6578 art. 224] «Además de cada uno de los otorgantes, según el artículo 17 de la Ley, tienen derecho a obtener copia, en cualquier tiempo, todas las personas a cuyo favor resulte de la escritura o póliza incorporada al protocolo algún derecho» «quienes acrediten, a juicio del notario, tener interés legítimo en el documento»
    [BOE-A-1862-4073 art. 17] «El otorgante o quien acredite interés legítimo, previa su comparecencia electrónica en la sede electrónica notarial mediante sistemas de identificación electrónica debidamente homologados, podrá solicitar al notario a cargo del protocolo, copia electrónica o en papel.»
    [BOE-A-1862-4073 art. 17-bis] «El notario podrá expedir copias autorizadas con su firma electrónica cualificada bajo las mismas condiciones que las copias en papel» -/
def copyFromNotary (partyOrHasRightInDeed : Bool) (legitimateInterest : Finding) : Option Bool := if partyOrHasRightInDeed then some true else legitimateInterest.decide true false

/-- A second copy that can be enforced: only for the one who had the first. Under what conditions, the regulation leaves to a rule of the procedure act that no longer states any, so `none`.
    [BOE-A-1944-6578 art. 233] «Expedida una copia con eficacia ejecutiva sólo podrá obtener nueva copia con tal eficacia el mismo interesado con sujeción a lo dispuesto en el artículo 517.2.4.º de la Ley de Enjuiciamiento Civil.» [L:2000:1 art. 517] «La copia de la escritura pública matriz que el interesado solicite que se expida con tal carácter.» -/
def secondEnforceableCopy (sameCreditor : Bool) : Option Bool := if sameCreditor then none else some false

/-- FINDING: the act of 1862 still asks a court order for every second copy, even when all parties ask; what its last sentence spares is the summons only. The regulation gives the parties a copy at any time, and the article of the act rewritten in 2023 lets them ask the notary himself. The older article was left as it stood. -/
theorem second_copy_two_answers : secondCopyInActOf1862 false true true true = false ∧ copyFromNotary true .unassessed = some true := by decide

/-! ## In place of a court -/

/-- [BOE-A-1862-4073 art. 49] «el Notario autorizará una escritura pública» «el Notario procederá a extender y autorizar un acta» -/
def formOfProceeding (declaresWill : Bool) : Instrument := if declaresWill then .deed else .record

/-- Offer and deposit before a notary: the creditor has ten working days; if he takes it, that is the end; if he does nothing or refuses, everything goes back to the debtor. What happens after allegations is not said.
    [BOE-A-1862-4073 art. 69] «en el plazo de diez días hábiles acepten el pago, retiren la cosa debida o realicen las alegaciones que consideren oportunas» «Si transcurrido dicho plazo no procediera a retirarla, no realizara ninguna alegación o se negara a recibirla, se procederá a la devolución de lo consignado sin más trámites y se archivará el expediente.» -/
inductive Creditor where
  | accepts
  | silent
  | refuses
  | makesAllegations
  deriving DecidableEq, Repr

inductive Deposit where
  | handedToCreditor
  | returnedToDebtor
  deriving DecidableEq, Repr

def afterOffer : Creditor → Option Deposit
  | .accepts => some .handedToCreditor
  | .silent | .refuses => some .returnedToDebtor
  | .makesAllegations => none

/-- Whether the debt is at an end: by acceptance, or when a court declares the deposit good. [CC art. 1180] «La aceptación de la consignación por el acreedor o la declaración judicial de que está bien hecha, extinguirá la obligación» «Mientras tanto, el deudor podrá retirar la cosa o cantidad consignada, dejando subsistente la obligación.» -/
def debtEnded (c : Creditor) (courtDeclaredGood : Bool) : Bool := decide (c = .accepts) || courtDeclaredGood

/-- What the debtor can do in court when the creditor will not take the thing: keep the deposit there and have a judge decide on it.
    [L:2015:15 art. 99] «se dará traslado al promotor para que inste, en el plazo de cinco días, la devolución de lo consignado o el mantenimiento de la consignación» «resolverá declarando o no estar bien hecha la misma» -/
def courtDepositStays (c : Creditor) (debtorKeepsIt : Bool) : Bool := decide (c ≠ .accepts) && debtorKeepsIt

/-- FINDING: the code lets a debtor whose creditor refuses without reason free himself by a deposit with the court or with a notary, as he likes. But the notary must give the thing back as soon as the creditor refuses or keeps silent, and no court has then found the deposit good, so the debt goes on. In court the debtor can keep the deposit and ask for that finding. The way through the notary works
    only with a willing creditor, for whom no deposit is needed; the other debtor must begin again in court.
    [CC art. 1176] «se negare, de manera expresa o de hecho, sin razón a admitirlo» «el deudor quedará libre de responsabilidad mediante la consignación de la cosa debida» [CC art. 1178] «poniendo las cosas debidas a disposición del Juzgado o del Notario» -/
theorem deposit_comes_back (c : Creditor) (h : c = .silent ∨ c = .refuses) :
    afterOffer c = some .returnedToDebtor ∧ debtEnded c false = false ∧ courtDepositStays c true = true := by
  rcases h with h | h <;> subst h <;> decide

/-- Debts that can be demanded through a notary.
    [BOE-A-1862-4073 art. 70] «El acreedor que pretenda el pago de una deuda dineraria de naturaleza civil o mercantil, cualquiera que sea su cuantía y origen, líquida, determinada, vencida y exigible» «Las deudas que se funden en un contrato entre un empresario o profesional y un consumidor o usuario.» «Las basadas en el artículo 21 de la Ley 49/1960, de 21 de julio, de Propiedad Horizontal.» «Las deudas de alimentos en las que
    estén interesados menores, ni las que recaigan sobre materias indisponibles u operaciones sujetas a autorización judicial.» «Las reclamaciones en la que esté concernida una Administración Publica.» -/
structure Debt where
  liquidAndDue : Bool
  /-- [BOE-A-1862-4073 art. 70] «La deuda habrá de desglosar necesariamente principal, intereses remuneratorios y de demora aplicados.» -/
  brokenDown : Bool
  /-- Shown by a document that leaves the notary no doubt. -/
  documentBeyondDoubt : Bool
  tradeWithConsumer : Bool
  ownersCommunity : Bool
  maintenanceOfMinorsOrIndisposable : Bool
  publicBody : Bool
  deriving DecidableEq, Repr

def Debt.accepted (d : Debt) : Bool :=
  d.liquidAndDue && d.brokenDown && d.documentBeyondDoubt && !d.tradeWithConsumer && !d.ownersCommunity && !d.maintenanceOfMinorsOrIndisposable && !d.publicBody

theorem consumer_debts_excluded (d : Debt) (h : d.tradeWithConsumer = true) : d.accepted = false := by simp [Debt.accepted, h]

/-- What follows the demand. Twenty working days.
    [BOE-A-1862-4073 art. 70] «el Notario requerirá al deudor para que, en el plazo de veinte días hábiles, pague al peticionario» «Si el deudor no pudiere ser localizado» [BOE-A-1862-4073 art. 71] «con confirmación expresa por el acreedor» «quedando a salvo los derechos de aquel para la reclamación de la deuda en la vía judicial» «Si en el plazo establecido el deudor no compareciere o no alegare motivos de oposición, el Notario dejará constancia de
    dicha circunstancia. En este caso, el acta será documento que llevara aparejada ejecución» -/
inductive Debtor where
  | notFound
  /-- The whole debt. -/
  | paysNotary
  | paysCreditor (creditorConfirms : Bool)
  | opposesWithReasons
  | silent
  | appearsWithoutReasons
  deriving DecidableEq, Repr

inductive Outcome where
  | receipt
  | courtOpen
  | enforceableRecord
  deriving DecidableEq, Repr

def Debtor.outcome : Debtor → Outcome
  | .paysNotary => .receipt
  | .paysCreditor c => if c then .receipt else .courtOpen
  | .notFound | .opposesWithReasons => .courtOpen
  | .silent | .appearsWithoutReasons => .enforceableRecord

/-- Last day for the debtor. Reading: working days as in administrative times, Saturdays, Sundays and holidays left out; the act does not say who counts them. -/
def payBy (p : Place) (demanded : Date) : Date := adminDaysExpiry p demanded 20

/-- Silence makes a title without a judge; a word of reasoned opposition undoes the whole. -/
theorem silence_and_opposition : Debtor.outcome .silent = .enforceableRecord ∧ Debtor.outcome .opposesWithReasons = .courtOpen := by decide
theorem pay_example : payBy .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 30⟩ := by decide

/-- Conciliation before a notary. [BOE-A-1862-4073 art. 81] «cualquier controversia contractual, mercantil, sucesoria o familiar siempre que no recaiga sobre materia indisponible» «Las cuestiones previstas en la Ley Concursal no podrán conciliarse siguiendo este trámite.» «Las cuestiones en las que se encuentren interesados los menores.» «Las cuestiones en las que estén interesados el Estado, las Comunidades Autónomas y las demás
    Administraciones públicas» [BOE-A-1862-4073 art. 83] «estará dotada de eficacia ejecutiva» [BOE-A-1862-4073 art. 82] «La modificación del contenido pactado habrá de constar, asimismo, en escritura pública notarial siempre que no se hubiere iniciado la ejecución judicial.» -/
def conciliationOpen (disposable minorsConcerned publicBodyConcerned insolvencyMatter : Bool) : Bool :=
  disposable && !minorsConcerned && !publicBodyConcerned && !insolvencyMatter

/-- Parents cannot conciliate before a notary on their minor children, a couple without them can. -/
theorem minors_keep_it_out : conciliationOpen true true false false = false ∧ conciliationOpen true false false false = true := by decide

end SpanishLaw.Public.Notaries
