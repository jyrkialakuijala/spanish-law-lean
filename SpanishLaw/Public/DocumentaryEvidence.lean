import SpanishLaw.Core.Time
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Documents as evidence, on paper and electronic

What a public and a private document prove in court, against whom, what happens when their authenticity is contested, and what an electronic signature or other trust service changes. The date of a private document against third persons and side letters to a deed (arts. 1225, 1227, 1230 of the Civil Code) are in Civil/ContractForm.

COVERS L:2000:1 268, 317-326
COVERS CC 1216-1224, 1228, 1229
COVERS L:2020:6 1-5, 7, 9-11, da-1, da-2, da-3
LEFT OUT L:2000:1 268: originals kept in an archive
LEFT OUT L:2000:1 317: list of the officers
LEFT OUT L:2000:1 319: documents of the administration that no act calls full proof
LEFT OUT L:2000:1 320: who makes the comparison, and where
LEFT OUT CC 1222: entry in a register of a lost document
LEFT OUT L:2020:6 5: other grounds of revocation; transfer to another provider
LEFT OUT L:2020:6 1, 2: subject; providers abroad
LEFT OUT L:2020:6 7, 9: how a provider checks identity; its insurance and records
LEFT OUT L:2020:6 da-1, da-2, da-3: officers who attest; systems of the administrations; the identity card, which everybody must accept
-/

namespace SpanishLaw.Public.DocumentaryEvidence

open SpanishLaw.Core

/-! ## Public documents -/

/-- [L:2000:1 art. 317] «A efectos de prueba en el proceso, se consideran documentos públicos» «Los autorizados por notario con arreglo a derecho.» [CC art. 1216] «Son documentos públicos los autorizados por un Notario o empleado público competente, con las solemnidades requeridas por la ley.» [L:2000:1 art. 324] «aquellos que no se hallen en ninguno de los casos del artículo 317»
    [CC art. 1223] «La escritura defectuosa, por incompetencia del Notario o por otra falta en la forma, tendrá el concepto de documento privado, si estuviese firmada por los otorgantes.» [CC art. 1217] «se regirán por la legislación notarial» -/
inductive Kind where
  | publicDocument
  | privateDocument
  /-- Nothing that the act calls a document. -/
  | noDocument
  deriving DecidableEq, Repr

def kindOfDeed (competentOfficer formObserved signedByParties : Bool) : Kind :=
  if competentOfficer && formObserved then .publicDocument else if signedByParties then .privateDocument else .noDocument

/-- A failed deed is not nothing: it lives on as a private document. -/
theorem failed_deed : kindOfDeed false true true = .privateDocument ∧ kindOfDeed true false true = .privateDocument := by decide

/-- What is proved. -/
inductive Content where
  /-- That the act took place, its date, who attested it and who took part. -/
  | actDateAndPersons
  /-- That what the parties declared is true. -/
  | truthOfDeclarations
  deriving DecidableEq, Repr

inductive Against where
  | partyOrSuccessor
  | thirdParty
  deriving DecidableEq, Repr

/-- Whether a public document proves it by itself. For the declarations the code speaks only of the parties and those who take from them.
    [L:2000:1 art. 319] «harán prueba plena del hecho, acto o estado de cosas que documenten, de la fecha en que se produce esa documentación y de la identidad de los fedatarios y demás personas que, en su caso, intervengan en ella» «En materia de usura, los tribunales resolverán en cada caso formando libremente su convicción»
    [CC art. 1218] «Los documentos públicos hacen prueba, aun contra tercero, del hecho que motiva su otorgamiento y de la fecha de éste.» «También harán prueba contra los contratantes y sus causahabientes, en cuanto a las declaraciones que en ellos hubiesen hecho los primeros.» -/
def provedBy (usury : Bool) : Content → Against → Bool
  | .actDateAndPersons, _ => !usury
  | .truthOfDeclarations, .partyOrSuccessor => !usury
  | .truthOfDeclarations, .thirdParty => false

/-- A price said in a deed to be paid is not proved against a creditor who was not there. -/
theorem price_and_third_party : provedBy false .truthOfDeclarations .thirdParty = false ∧ provedBy false .actDateAndPersons .thirdParty = true := by decide

/-- In what shape it reaches the court. [L:2000:1 art. 318] «en original o por copia o certificación fehaciente» «si, habiendo sido aportado por copia simple, en soporte papel o imagen digitalizada, conforme a lo previsto en el artículo 267, no se hubiere impugnado su autenticidad» [L:2000:1 art. 321] «no hará prueba plena mientras no se complete con las adiciones que solicite el litigante a quien pueda
    perjudicarle» -/
inductive Shape where
  | originalOrCertifiedCopy
  | simpleCopy
  /-- Certified copy of a part, the other side asking for the rest. -/
  | incomplete
  deriving DecidableEq, Repr

def fullProof (s : Shape) (contested : Bool) (comparisonConfirms : Bool) : Bool := match s with
  | .originalOrCertifiedCopy | .simpleCopy => !contested || comparisonConfirms
  | .incomplete => false

theorem uncontested_photocopy : fullProof .simpleCopy false false = true := by decide

/-- How a contested one is checked. [L:2000:1 art. 320] «se cotejarán o comprobarán con los originales» «En el caso de documentos electrónicos se verificará la validez de la firma electrónica.» [L:2000:1 art. 322] «Harán prueba plena en juicio, sin necesidad de comprobación o cotejo y salvo prueba en contrario» «todas aquellas cuyo protocolo o matriz hubiese desaparecido»
    [CC art. 1220] «sólo tendrán fuerza probatoria cuando hayan sido debidamente cotejadas» «Si resultare alguna variante entre la matriz y la copia, se estará al contenido de la primera.» -/
inductive Check where
  | compareWithOriginal
  | verifySignature
  /-- No comparison is possible: full proof unless the contrary is proved. -/
  | standsUntilDisproved
  deriving DecidableEq, Repr

def check (electronic originalExists : Bool) : Check := if electronic then .verifySignature else if originalExists then .compareWithOriginal else .standsUntilDisproved

/-- Copies when the original deed has been lost. [CC art. 1221] «Las primeras copias, sacadas por el funcionario público que las autorizara.» «Las copias ulteriores, libradas por mandato judicial, con citación de los interesados.» «Las que, sin mandato judicial, se hubiesen sacado en presencia de los interesados y con su conformidad.» «A falta de las copias mencionadas, harán prueba cualesquiera otras que tengan la antigüedad de treinta o más años, siempre que hubiesen sido
    tomadas del original por el funcionario que lo autorizó u otro encargado de su custodia» «Las copias de menor antigüedad, o que estuviesen autorizadas por funcionario público en quien no concurran las circunstancias mencionadas en el párrafo anterior» «sólo servirán como un principio de prueba por escrito» «La fuerza probatoria de las copias de copia será apreciada por los Tribunales según las circunstancias.» -/
inductive Copy where
  | first
  | laterByCourtOrder
  | withConsentOfParties
  | byKeeperOfOriginal (years : Nat)
  | byAnotherOfficer
  | copyOfCopy
  deriving DecidableEq, Repr

inductive Weight where
  | proof
  /-- *Principio de prueba por escrito*: needs more. -/
  | beginningOfProof
  | courtAssesses
  deriving DecidableEq, Repr

/-- `betterCopyExists`: one of the first three kinds is at hand. What an old copy is then worth is not said, so `none`. -/
def copyWeight (betterCopyExists : Bool) : Copy → Option Weight
  | .first | .laterByCourtOrder | .withConsentOfParties => some .proof
  | .byKeeperOfOriginal y => if 30 ≤ y then (if betterCopyExists then none else some .proof) else some .beginningOfProof
  | .byAnotherOfficer => some .beginningOfProof
  | .copyOfCopy => some .courtAssesses

/-- Age alone turns the copy of the same keeper from a beginning of proof into proof. -/
theorem thirty_years : copyWeight false (.byKeeperOfOriginal 29) = some .beginningOfProof ∧ copyWeight false (.byKeeperOfOriginal 30) = some .proof ∧ copyWeight false .byAnotherOfficer = some .beginningOfProof := by decide

/-- Counter-deeds and deeds of recognition. [CC art. 1219] «sólo producirán efecto contra terceros cuando el contenido de aquéllas hubiese sido anotado en el registro público competente o al margen de la escritura matriz y del traslado o copia en cuya virtud hubiera procedido el tercero» [CC art. 1224] «nada prueban contra el documento en que éstos hubiesen sido consignados, si por exceso u omisión se
    apartaren de él, a menos que conste expresamente la novación del primero» -/
def counterDeedBinds (a : Against) (inRegister noteOnOriginal noteOnCopyUsed : Bool) : Bool := match a with
  | .partyOrSuccessor => true
  | .thirdParty => inRegister || (noteOnOriginal && noteOnCopyUsed)

def recognitionPrevails (departsFromFirst novationExpress : Bool) : Bool := !departsFromFirst || novationExpress

/-- Foreign public documents without a treaty. [L:2000:1 art. 323] «los requisitos que se exijan en el país donde se hayan otorgado para que el documento haga prueba plena en juicio» «la legalización o apostilla y los demás requisitos necesarios para su autenticidad en España» «pero su eficacia será la que determinen las normas españolas y extranjeras aplicables en materia de capacidad, objeto y forma» -/
def foreignIsPublic (treatyOrSpecialActSaysSo fullProofAtHome apostilleOrLegalised : Bool) : Bool := treatyOrSpecialActSaysSo || (fullProofAtHome && apostilleOrLegalised)

/-! ## Private documents -/

/-- Trust service used for an electronic document. -/
inductive Service where
  /-- Paper, or an electronic document without any such service. -/
  | none
  | nonQualified
  /-- Qualified, and on the trust list at the time that matters. -/
  | qualifiedOnList
  /-- Said to be qualified, but not on the list then. -/
  | notOnList
  deriving DecidableEq, Repr

inductive Burden where
  /-- Nobody contests: full proof. -/
  | nothingToProve
  | onWhoPresentsIt
  | onWhoContests
  deriving DecidableEq, Repr

/-- Who has to prove authenticity.
    [L:2000:1 art. 326] «harán prueba plena en el proceso, en los términos del artículo 319, cuando su autenticidad no sea impugnada por la parte a quien perjudiquen» «el que lo haya presentado podrá pedir el cotejo pericial de letras o proponer cualquier otro medio de prueba» «se presumirá que el documento reúne la característica cuestionada y que el servicio de confianza se ha prestado correctamente si
    figuraba, en el momento relevante a los efectos de la discrepancia, en la lista de confianza de prestadores y servicios cualificados» «la carga de realizar la comprobación corresponderá a quien haya presentado la impugnación» [L:2020:6 art. 3] «en los que se hubiese utilizado un servicio de confianza no cualificado se regirá por lo dispuesto en el apartado 3 del artículo 326» -/
def burden (contested : Bool) (s : Service) : Burden :=
  if !contested then .nothingToProve else match s with
    | .qualifiedOnList => .onWhoContests
    | _ => .onWhoPresentsIt

/-- A qualified signature turns the burden round; any other one leaves it where it was with paper. An electronic document has the value of its kind with or without a signature.
    [L:2020:6 art. 3] «Los documentos electrónicos públicos, administrativos y privados, tienen el valor y la eficacia jurídica que corresponda a su respectiva naturaleza, de conformidad con la legislación que les resulte aplicable.» -/
theorem qualified_turns_burden : burden true .qualifiedOnList = .onWhoContests ∧ burden true .nonQualified = burden true .none := by decide

/-- If nothing is proved about a contested document, the court weighs it; it is not thrown out. [L:2000:1 art. 326] «Cuando no se pudiere deducir su autenticidad o no se hubiere propuesto prueba alguna, el tribunal lo valorará conforme a las reglas de la sana crítica.» [L:2000:1 art. 325] «Los documentos privados se presentarán del modo establecido en el artículo 268» [L:2000:1 art. 268] «que surtirá los
    mismos efectos que el original, siempre que la conformidad de aquélla con éste no sea cuestionada por cualquiera de las demás partes» -/
def contestedWeight (authenticityProved : Option Bool) : Weight := match authenticityProved with
  | some true => .proof
  | _ => .courtAssesses

/-- Private notes of one person. They prove against the writer what is clearly set down, never for him, and whoever relies on them must take them whole; a note by the creditor on the paper that proves the debt works for the debtor.
    [CC art. 1228] «Los asientos, registros y papeles privados únicamente hacen prueba contra el que los ha escrito en todo aquello que conste con claridad; pero el que quiera aprovecharse de ellos habrá de aceptarlos en la parte que le perjudiquen.»
    [CC art. 1229] «La nota escrita o firmada por el acreedor a continuación, al margen o al dorso de una escritura que obre en su poder, hace prueba en todo lo que sea favorable al deudor.» «En ambos casos, el deudor que quiera aprovecharse de lo que le favorezca, tendrá que pasar por lo que le perjudique.» -/
def noteProves (againstWriter clear otherSideTakesItWhole : Bool) : Bool := againstWriter && clear && otherSideTakesItWhole

theorem nobody_writes_his_own_proof (c w : Bool) : noteProves false c w = false := rfl

/-- Most and least fine for a reckless challenge that failed; on top of it come the costs of the check.
    [L:2000:1 art. 320] «Si, a juicio del tribunal, la impugnación hubiese sido temeraria, podrá imponerle, además, una multa de 120 a 600 euros.» [L:2000:1 art. 326] «podrá imponerle, además, una multa de 300 a 1200 euros» -/
def recklessFine (qualifiedService : Bool) : NatCents × NatCents := if qualifiedService then (euros 300, euros 1200) else (euros 120, euros 600)

/-- FINDING: contesting a private message signed with a qualified service recklessly costs up to twice as much as contesting a notary's deed recklessly. -/
theorem deed_is_cheaper_to_contest : (recklessFine false).2 = euros 600 ∧ (recklessFine true).2 = 2 * (recklessFine false).2 := by decide

/-! ## Certificates -/

/-- A qualified certificate. [L:2020:6 art. 4] «El período de vigencia de los certificados cualificados no será superior a cinco años.» [L:2020:6 art. 5] «Fallecimiento del firmante» «Solicitud formulada por el firmante» «Violación o puesta en peligro del secreto de los datos de creación de firma» -/
structure Certificate where
  issued : Date
  expires : Date
  revoked : Option Date
  /-- Suspended on the day of the signature. -/
  suspended : Bool
  deriving DecidableEq, Repr

def Certificate.lawful (c : Certificate) : Bool := decide (c.expires ≤ c.issued.addYears 5)

/-- `none` on the day of the revocation: it has a date and an hour, and only the day is given here. [L:2020:6 art. 5] «la fecha y la hora» -/
def Certificate.inForce (c : Certificate) (day : Date) : Option Bool :=
  if day < c.issued ∨ c.expires < day ∨ c.suspended then some false else match c.revoked with
    | none => some true
    | some r => if day < r then some true else if day = r then none else some false

theorem six_years_is_too_long : Certificate.lawful ⟨⟨2026, 1, 1⟩, ⟨2032, 1, 1⟩, none, false⟩ = false := by decide

/-- Whether the provider is free of liability towards the holder or a third party in good faith. [L:2020:6 art. 11] «Negligencia en la conservación de sus datos de creación de firma» «No solicitar la suspensión o revocación del certificado electrónico en caso de duda» «No haber proporcionado al prestador de servicios de confianza información veraz, completa y exacta» «cuando haya expirado el período de validez del
    certificado electrónico» «Se entenderá que el destinatario actúa de forma negligente cuando no tenga en cuenta la suspensión o pérdida de vigencia del certificado electrónico, o cuando no verifique la firma o sello electrónico.» [L:2020:6 art. 10] «asumirán toda la responsabilidad frente a terceros por la actuación de las personas u otros prestadores en los que deleguen» -/
structure Loss where
  holderCareless : Bool
  recipientDidNotCheck : Bool
  /-- Wrong data that a public document had shown to the provider. -/
  wrongDataFromPublicDocument : Bool
  deriving DecidableEq, Repr

def providerFree (l : Loss) : Bool := l.holderCareless || l.recipientDidNotCheck || l.wrongDataFromPublicDocument

/-- Signed the day before the revocation, the day itself, the day after. -/
theorem revoked_certificate : [⟨2026, 5, 3⟩, ⟨2026, 5, 4⟩, ⟨2026, 5, 5⟩].map (Certificate.inForce ⟨⟨2025, 1, 1⟩, ⟨2028, 1, 1⟩, some ⟨2026, 5, 4⟩, false⟩) =
    [some true, none, some false] := by decide

end SpanishLaw.Public.DocumentaryEvidence
