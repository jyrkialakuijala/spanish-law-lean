import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Contracts on copyright

Transfer (*cesión*) of the economic rights of authors: scope, time, writing, payment, exclusive and simple licences, works of employees, revocation; the publishing contract, performance on stage, films, performers and producers of phonograms.

COVERS RDLEG:1996:1 43-53, 55-65, 67-71, 75-76, 81-82, 88-90, 106-108, 110, 113, 115-117
COVERS RDLEG:1996:1 48-bis, 110-bis
COVERS RDL:2021:24 74-75
LEFT OUT RDLEG:1996:1 42: inheritance of the rights
LEFT OUT RDLEG:1996:1 52: other use of an article by its author
LEFT OUT RDLEG:1996:1 46: lump sums for small or first editions in detail
LEFT OUT RDLEG:1996:1 50: licences of collecting societies
LEFT OUT RDLEG:1996:1 53: mortgage and seizure of proceeds
LEFT OUT RDLEG:1996:1 59: articles in periodicals
LEFT OUT RDLEG:1996:1 62: editions in several languages
LEFT OUT RDLEG:1996:1 64: proofs and accounts
LEFT OUT RDLEG:1996:1 65: proofs
LEFT OUT RDLEG:1996:1 66: changes in proof
LEFT OUT RDLEG:1996:1 68: insolvency of the publisher; the author's damages
LEFT OUT RDLEG:1996:1 71: how many copies a music publisher must make
LEFT OUT RDLEG:1996:1 74, 77-80: definition of the contract of performance; duties of author and theatre
LEFT OUT RDLEG:1996:1 88: single contributions to a film
LEFT OUT RDLEG:1996:1 89, 90: rental rights; advertising films; lump sums for export; how the societies collect
LEFT OUT RDLEG:1996:1 108, 109, 116, 117: satellite and cable; rental, lending; how the societies collect
LEFT OUT RDLEG:1996:1 111, 118, 120-126: groups of performers; who may sue; producers of films as holders of a right; broadcasters
LEFT OUT RDLEG:1996:1 110-bis: groups; deductions from periodic payments
LEFT OUT RDLEG:1996:1 113: who defends the name of a dead performer
LEFT OUT RDL:2021:24 75: information from later transferees
-/

namespace SpanishLaw.Business.CopyrightContracts

open SpanishLaw.Core

/-! ## Transfer in general -/

/-- A transfer of economic rights by contract; `none`: the contract says nothing. -/
structure Transfer where
  written : Bool
  years : Option Nat
  territoryStated : Bool
  modesStated : Bool
  /-- Says expressly that it is exclusive. -/
  expresslyExclusive : Bool
  /-- Covers everything that the author may create in future. -/
  allFutureWorks : Bool
  deriving DecidableEq, Repr

/-- Years of a transfer. [RDLEG:1996:1 art. 43] «La falta de mención del tiempo limita la transmisión a cinco años y la del ámbito territorial al país en el que se realice la cesión.» -/
def Transfer.duration (t : Transfer) : Nat := t.years.getD 5

inductive Territory where
  | asStated | countryOfContract
  deriving DecidableEq, Repr
def Transfer.territory (t : Transfer) : Territory := if t.territoryStated then .asStated else .countryOfContract

inductive Modes where
  | asStated
  /-- Only the one that follows necessarily from the contract and is indispensable for its purpose. -/
  | indispensableForPurpose
  deriving DecidableEq, Repr
/-- [RDLEG:1996:1 art. 43] «la cesión quedará limitada a aquella que se deduzca necesariamente del propio contrato y sea indispensable para cumplir la finalidad del mismo» -/
def Transfer.modes (t : Transfer) : Modes := if t.modesStated then .asStated else .indispensableForPurpose

/-- Whether a use is covered: never one that did not exist or was not known at the time. [RDLEG:1996:1 art. 43] «no alcanza a las modalidades de utilización o medios de difusión inexistentes o desconocidos al tiempo de la cesión» -/
def coversUse (statedOrIndispensable knownAtTheTime : Bool) : Bool := statedOrIndispensable && knownAtTheTime

/-- [RDLEG:1996:1 art. 43] «Será nula la cesión de derechos de explotación respecto del conjunto de las obras que pueda crear el autor en el futuro.» «Serán nulas las estipulaciones por las que el autor se comprometa a no crear alguna obra en el futuro.» -/
def futureWorksValid (allFutureWorks : Bool) : Bool := !allFutureWorks
def promiseNotToCreateValid : Bool := false

/-- What want of writing means in a transfer in general: it is not void, but the author can end it if the other refuses after a formal demand (*requerimiento fehaciente*). The publishing contract is stricter, see below.
    [RDLEG:1996:1 art. 45] «Toda cesión deberá formalizarse por escrito. Si, previo requerimiento fehaciente, el cesionario incumpliere esta exigencia, el autor podrá optar por la resolución del contrato.» -/
def authorMayEndForWantOfWriting (written demanded refused : Bool) : Bool := !written && demanded && refused

/-- One document for each mode of exploitation. The text attaches no consequence of its own to one document for several; the general rule on writing, above, is all there is. [RDLEG:1996:1 art. 57] «Las cesiones de derechos para cada una de las distintas modalidades de explotación deberán formalizarse en documentos independientes.» -/
def documentsNeeded (modesOfExploitation : Nat) : Nat := modesOfExploitation

/-- A silent contract: five years, the country of the contract, simple. -/
theorem silent_contract :
    let t : Transfer := ⟨true, none, false, false, false, false⟩
    t.duration = 5 ∧ t.territory = .countryOfContract ∧ t.modes = .indispensableForPurpose ∧ t.expresslyExclusive = false := by decide

/-- Benefits for authors in this title cannot be waived unless the act itself allows it. [RDLEG:1996:1 art. 55] «Salvo disposición de la propia Ley, los beneficios que se otorgan en el presente Título a los autores y a sus derechohabientes serán irrenunciables.» -/
def waiverValid (actAllowsAgreement : Bool) : Bool := actAllowsAgreement

/-- A minor over sixteen who lives independently with consent can transfer. [RDLEG:1996:1 art. 44] «Los autores menores de dieciocho años y mayores de dieciséis, que vivan de forma independiente con consentimiento de sus padres o tutores» -/
def mayTransfer (age : Nat) (independentWithConsent : Bool) : Bool := decide (18 ≤ age) || (decide (16 ≤ age) && independentWithConsent)

/-- Buying the painting buys no copyright; the owner of the original may show it in public unless excluded at the sale. [RDLEG:1996:1 art. 56] «no tendrá, por este solo título, ningún derecho de explotación sobre esta última» «No obstante, el propietario del original de una obra de artes plásticas o de una obra fotográfica tendrá el derecho de exposición pública de la obra, aunque ésta no haya sido divulgada, salvo que el autor hubiera excluido expresamente este derecho en el acto de enajenación del original.» The author can stop a show that harms his honour. -/
def ownerMayExhibit (originalOfArtOrPhotograph excludedAtSale harmsHonour : Bool) : Bool := originalOfArtOrPhotograph && !excludedAtSale && !harmsHonour
def ownerMayReproduce : Bool := false

/-! ## Exclusive and simple transfers -/

inductive Kind where
  | exclusive | simple
  deriving DecidableEq, Repr
def Transfer.kind (t : Transfer) : Kind := if t.expresslyExclusive then .exclusive else .simple

/-- [RDLEG:1996:1 art. 48] «deberá otorgarse expresamente con este carácter» «la facultad de explotar la obra con exclusión de otra persona, comprendido el propio cedente, y, salvo pacto en contrario, las de otorgar autorizaciones no exclusivas a terceros» «Esta cesión constituye al cesionario en la obligación de poner todos los medios necesarios para la efectividad de la explotación concedida» [RDLEG:1996:1 art. 50] «en concurrencia tanto con otros cesionarios como con el propio cedente. Su derecho será intransmisible, salvo en los supuestos previstos en el párrafo tercero del artículo anterior.» -/
def Kind.authorMayStillExploit : Kind → Bool | .exclusive => false | .simple => true
def Kind.maySueInfringers : Kind → Bool | .exclusive => true | .simple => false
/-- Whether the transferee may give simple leave to others. -/
def Kind.mayLicenseOthers (k : Kind) (agreedOtherwise : Bool) : Bool := decide (k = .exclusive) && !agreedOtherwise

/-- What a passing on to a third person does. -/
inductive PassingOn where
  | valid
  /-- Valid, but both answer to the author. -/
  | validBothLiable
  | notPossible
  deriving DecidableEq, Repr

/-- [RDLEG:1996:1 art. 49] «El cesionario en exclusiva podrá transmitir a otro su derecho con el consentimiento expreso del cedente.» «En defecto de consentimiento, los cesionarios responderán solidariamente frente al primer cedente de las obligaciones de la cesión.» «No será necesario el consentimiento cuando la transmisión se lleve a efecto como consecuencia de la disolución o del cambio de titularidad de la empresa cesionaria.» Reading adopted: without consent the exclusive right still passes, since the text attaches only joint liability. -/
def Kind.passOn (k : Kind) (expressConsent changeOfOwnershipOfFirm : Bool) : PassingOn :=
  if changeOfOwnershipOfFirm then .valid
  else match k with | .exclusive => if expressConsent then .valid else .validBothLiable | .simple => .notPossible

theorem simple_licence_cannot_be_sold (c : Bool) : Kind.simple.passOn c false = .notPossible := by cases c <;> rfl

/-! ## Payment, revision, revocation -/

/-- The author gets a share of the income; a lump sum only in the listed cases. [RDLEG:1996:1 art. 46] «una participación proporcional en los ingresos de la explotación, en la cuantía convenida con el cesionario» «Podrá estipularse, no obstante, una remuneración a tanto alzado para el autor en los siguientes casos» «exista dificultad grave en la determinación de los ingresos» «carácter accesorio respecto de la actividad o del objeto material a los que se destinen» «no constituya un elemento esencial de la creación intelectual en la que se integre» «En el caso de la primera o única edición de las siguientes obras no divulgadas previamente» [RDLEG:1996:1 art. 52] «podrá consistir en un tanto alzado» -/
structure LumpSumCase where
  incomeHardToDetermine : Bool
  accessoryUse : Bool
  notEssentialPart : Bool
  /-- First or only edition of a dictionary, preface, scientific work, illustration, translation or cheap popular edition not published before. -/
  firstEditionOfListedWork : Bool
  periodical : Bool
  deriving DecidableEq, Repr
def LumpSumCase.allowed (c : LumpSumCase) : Bool := c.incomeHardToDetermine || c.accessoryUse || c.notEssentialPart || c.firstEditionOfListedWork || c.periodical

/-- What is owed besides the agreed terms since 4 November 2021: pay that is adequate and proportionate, and information at least once a year on the modes of use, the income and the pay. Not to authors of programs, nor where the contribution is not significant, unless it is needed to ask for a revision. [RDL:2021:24 art. 74] «tendrán derecho a recibir una remuneración adecuada y proporcionada» [RDL:2021:24 art. 75] «al menos una vez al año y por medios electrónicos, información actualizada sobre la explotación de sus obras o prestaciones» «Lo dispuesto en este artículo no será aplicable a los autores de programas de ordenador.» «cuando la contribución del autor o del artista intérprete o ejecutante no sea significativa en relación con la obra o prestación, a menos que necesite esa información para el ejercicio de la acción prevista en el artículo 47» If full information is out of proportion to the income, a reasonable level is enough. -/
def yearlyInformationOwed (program significantContribution neededForRevision : Bool) : Bool := !program && (significantContribution || neededForRevision)

/-- Revision of a pay that proves manifestly out of proportion to all later income. `lastDay`: the ten years after the transfer. [RDLEG:1996:1 art. 47] «Si en la cesión se produjese una manifiesta desproporción entre la remuneración inicialmente pactada por el autor en comparación con la totalidad de los ingresos subsiguientes derivados de la explotación de las obras obtenidos por el cesionario o su derechohabiente» «dentro de los diez años siguientes al de la cesión, siempre que no exista pacto expreso acordado al efecto, convenio colectivo o acuerdo sectorial» «no será aplicable a los autores de los
    programas de ordenador» Reading adopted: *siguientes al de la cesión* counts from the year of the transfer, so the last day is 31 December of the tenth year after it. -/
def mayAskRevision (transferred today : Date) (disproportion : Finding) (agreedProcedure program : Bool) : Option Bool :=
  if agreedProcedure || program || decide ((⟨transferred.year + 10, 12, 31⟩ : Date) < today) then some false else disproportion.decide true false

/-- Revocation of an exclusive transfer when the work is not exploited: after five years, with notice of at least a year. [RDLEG:1996:1 art. 48-bis] «podrá resolver, en todo o en parte, la autorización o cesión si la obra no está siendo explotada» «una vez transcurridos cinco años desde la autorización o cesión de los derechos siempre que no exista pacto expreso acordado al efecto, convenio colectivo o acuerdo sectorial en el que se regule el ejercicio de este derecho» «La comunicación del autor fijará un plazo no inferior a un año» «El presente apartado no será de aplicación si la ausencia de explotación se debe principalmente a circunstancias que se puede razonablemente esperar sean subsanadas por el autor o el artista intérprete o ejecutante.» «Quedan excluidas de lo dispuesto en el apartado anterior las obras colectivas, las obras
    en colaboración y los programas de ordenador.» -/
structure Revocation where
  kind : Kind
  transferred : Date
  exploited : Bool
  /-- The want of exploitation is mainly due to circumstances that the author can be expected to remedy. -/
  causeOnAuthorsSide : Bool
  collectiveJointOrProgram : Bool
  agreementOnThisRight : Bool
  deriving DecidableEq, Repr

/-- First day on which he may give notice. Reading adopted: the notice itself waits for the five years ([RDLEG:1996:1 art. 48-bis] «Este derecho podrá ejercerse, previa comunicación, una vez transcurridos cinco años»); the text can also be read so that a notice given in the fifth year takes effect after it. Instead of ending the transfer he can end only its exclusivity. -/
def Revocation.noticeFrom (r : Revocation) : Option Date :=
  if r.kind = .simple ∨ r.exploited ∨ r.causeOnAuthorsSide ∨ r.collectiveJointOrProgram ∨ r.agreementOnThisRight then none else some ((civilExpiry r.transferred (.years 5)).addDays 1)
/-- Earliest day of the end after a notice. -/
def revocationEnds (notice : Date) : Date := civilExpiry notice (.years 1)

theorem revocation_example : Revocation.noticeFrom ⟨.exclusive, ⟨2022, 3, 1⟩, false, false, false, false⟩ = some ⟨2027, 3, 2⟩ ∧ revocationEnds ⟨2027, 3, 2⟩ = ⟨2028, 3, 2⟩ := by decide

/-- FINDING: the right cannot be waived, but it does not exist where an express agreement regulates its use, and the text asks nothing of the content of such an agreement; a clause that postpones the right by thirty years is not caught by the words. [RDLEG:1996:1 art. 48-bis] «El derecho regulado en este artículo será irrenunciable.» -/
theorem agreement_removes_unwaivable_right (d : Date) : Revocation.noticeFrom ⟨.exclusive, d, false, false, false, true⟩ = none := by simp [Revocation.noticeFrom]

/-! ## Works of employees and in periodicals -/

/-- What the employer has. -/
inductive EmployerRight where
  | asAgreed
  /-- Exclusive, as far as needed for the usual activity of the employer when the work was delivered. -/
  | exclusiveForUsualActivity
  /-- Everything, unless agreed otherwise: computer programs, see `Software.lean`. -/
  | allExploitationRights
  | nothing
  deriving DecidableEq, Repr

/-- [RDLEG:1996:1 art. 51] «se regirá por lo pactado en el contrato, debiendo éste realizarse por escrito» «A falta de pacto escrito, se presumirá que los derechos de explotación han sido cedidos en exclusiva y con el alcance necesario para el ejercicio de la actividad habitual del empresario en el momento de la entrega de la obra realizada en virtud de dicha relación laboral.» «La titularidad de los derechos sobre un programa de ordenador creado por un trabajador asalariado en el ejercicio de sus funciones o siguiendo las instrucciones de su empresario se regirá por lo previsto en el apartado 4 del artículo 97 de esta Ley.» For a program any agreement to the contrary counts, for other works only a written one. A work made outside the employment stays with its author. -/
def employerRight (madeUnderEmployment writtenAgreement oralAgreement program : Bool) : EmployerRight :=
  if !madeUnderEmployment then .nothing
  else if writtenAgreement || (program && oralAgreement) then .asAgreed
  else if program then .allExploitationRights else .exclusiveForUsualActivity

theorem oral_agreement_only_for_programs : employerRight true false true false = .exclusiveForUsualActivity ∧ employerRight true false true true = .asAgreed := by decide

/-- [RDLEG:1996:1 art. 51] «En ningún caso podrá el empresario utilizar la obra o disponer de ella para un sentido o fines diferentes de los que se derivan de lo establecido en los dos apartados anteriores.» A freelancer's work is not covered at all: without words on time his client has five years. -/
def employerMayUse (withinAgreementOrUsualActivity : Bool) : Bool := withinAgreementOrUsualActivity

/-- An article sent to a paper: free again if it does not appear within a month (daily) or six months. [RDLEG:1996:1 art. 52] «si ésta no se reprodujese en el plazo de un mes desde su envío o aceptación en las publicaciones diarias o en el de seis meses en las restantes, salvo pacto en contrario» -/
def freeAgainAfter (sentOrAccepted : Date) (daily : Bool) : Date := civilExpiry sentOrAccepted (.months (if daily then 1 else 6))

/-! ## The publishing contract (*contrato de edición*) -/

inductive Music where
  | notMusic
  /-- Music, with rights of public communication given to the publisher; symphonic or dramatic-musical works apart. -/
  | song | symphonicOrStage
  deriving DecidableEq, Repr

structure PublishingContract where
  written : Bool
  /-- Highest and lowest number of copies. -/
  copiesStated : Bool
  payStated : Bool
  /-- Months until the only or first edition is on sale, from delivery; `none`: not stated. -/
  monthsToPublish : Option Nat
  /-- Anthology, dictionary, encyclopaedia, or preface, notes or illustrations to works of others. -/
  excepted : Bool
  music : Music
  deriving DecidableEq, Repr

/-- Void without writing, numbers of copies, or pay; music publishing does not need the numbers: [RDLEG:1996:1 art. 71] «Será válido el contrato aunque no se exprese el número de ejemplares.» Future works, commissions and pieces for periodicals are no publishing contract at all: [RDLEG:1996:1 art. 59] «Las obras futuras no son objeto del contrato de edición regulado en esta Ley.» [RDLEG:1996:1 art. 61] «Será nulo el contrato no formalizado por escrito, así como el que no exprese los extremos exigidos en los apartados 3.º y 5.º del artículo anterior.» [RDLEG:1996:1 art. 60] «El número máximo y mínimo de ejemplares que alcanzará la edición o cada una de las que se convengan.» [RDLEG:1996:1 art. 57] «se regirá, respectivamente y en todo caso, por lo establecido en las disposiciones específicas de este Libro I» [RDLEG:1996:1 art. 58] «mediante compensación económica, el derecho de reproducir su obra y el de distribuirla» -/
def PublishingContract.valid (c : PublishingContract) : Bool := c.written && (c.copiesStated || decide (c.music ≠ .notMusic)) && c.payStated

/-- [RDLEG:1996:1 art. 60] «no podrá exceder de dos años contados desde que el autor entregue al editor la obra en condiciones adecuadas para realizar la reproducción de la misma» [RDLEG:1996:1 art. 63] «no será de aplicación a las ediciones de los siguientes tipos de obras» A missing term is filled in by agreement or by the court: [RDLEG:1996:1 art. 61] «dará acción a los contratantes para compelerse recíprocamente a subsanar la falta» [RDLEG:1996:1 art. 71] «Para las obras sinfónicas y dramático-musicales el límite de tiempo previsto en el apartado 6.º del artículo 60 será de cinco años.» -/
def PublishingContract.termAllowed (c : PublishingContract) : Bool := match c.monthsToPublish with | none => true | some m => c.excepted || decide (m ≤ if c.music = .symphonicOrStage then 60 else 24)

/-- Writing matters more for a book than for other transfers: without it the publishing contract is void, another transfer stands until the author ends it. -/
theorem writing_differs (b c : Bool) (m : Option Nat) (e : Bool) (k : Music) : PublishingContract.valid ⟨false, b, c, m, e, k⟩ = false ∧ authorMayEndForWantOfWriting false false false = false := by simp [PublishingContract.valid, authorMayEndForWantOfWriting]

theorem music_needs_no_numbers : PublishingContract.valid ⟨true, false, true, none, false, .song⟩ = true ∧ PublishingContract.valid ⟨true, false, true, none, false, .notMusic⟩ = false := by decide

/-- Latest end of a publishing contract; `none`: no end set by the act. `agreedEnd`: end of the agreed term, if any. [RDLEG:1996:1 art. 69] «Por la terminación del plazo pactado.» «Por el transcurso de diez años desde la cesión si la remuneración se hubiera pactado exclusivamente a tanto alzado de acuerdo con lo establecido en el artículo 46, apartado 2.d), de esta Ley.» «En todo caso, a los quince años de haber puesto el autor al editor en condiciones de realizar la reproducción de la obra.» Not for music: [RDLEG:1996:1 art. 71] «en las cláusulas 2.ª, 3.ª y 4.ª del artículo 69» -/
def publishingEnds (transferred delivered : Date) (agreedEnd : Option Date) (lumpSumOnlyUnder46_2_d music : Bool) : Option Date :=
  if music then agreedEnd else some <|
  let lim := civilExpiry delivered (.years 15)
  let lim := if lumpSumOnlyUnder46_2_d then min' (civilExpiry transferred (.years 10)) lim else lim
  match agreedEnd with | some a => min' a lim | none => lim
where min' (a b : Date) : Date := if a ≤ b then a else b

theorem publishing_ends_examples :
    publishingEnds ⟨2020, 1, 1⟩ ⟨2021, 1, 1⟩ (some ⟨2050, 1, 1⟩) false false = some ⟨2036, 1, 1⟩ ∧ publishingEnds ⟨2020, 1, 1⟩ ⟨2021, 1, 1⟩ none true false = some ⟨2030, 1, 1⟩ ∧ publishingEnds ⟨2020, 1, 1⟩ ⟨2021, 1, 1⟩ none false true = none := by decide

/-- Whether an edition counts as sold out; then the publisher has a year from the demand for the next agreed edition. [RDLEG:1996:1 art. 68] «cuando el número de ejemplares sin vender sea inferior al 5 por 100 del total de la edición y, en todo caso, inferior a 100» «no efectúe la siguiente edición en el plazo de un año desde que fuese requerido para ello por el autor» -/
def soldOut (unsold edition : Nat) : Bool := decide (100 * unsold < 5 * edition) && decide (unsold < 100)

/-- Both limits must be met, so the words *en todo caso* do not make 100 copies a second way: of 10,000 copies 499 unsold are below five per cent, but the edition is not sold out. -/
theorem large_edition_not_sold_out : soldOut 499 10000 = false ∧ soldOut 99 10000 = true ∧ soldOut 60 1000 = false := by decide

/-- Grounds on which the author can end the contract. -/
inductive PublisherBreach where
  /-- Not published in the time and way agreed. -/
  | notPublished
  /-- Proofs, continuous exploitation, pay or accounts. -/
  | proofsExploitationOrPay
  | remaindersAgainstRules
  | undueTransfer
  /-- The next agreed edition not made within a year from the author's demand. -/
  | nextEditionNotMade
  /-- Firm wound up or changed hands before the reproduction began. -/
  | firmChangedBeforePrinting
  deriving DecidableEq, Repr

/-- [RDLEG:1996:1 art. 68] «no obstante el requerimiento expreso del autor exigiéndole su cumplimiento» «Si el editor cede indebidamente sus derechos a un tercero.» «En los supuestos de liquidación o cambio de titularidad de la empresa editorial, siempre que no se haya iniciado la reproducción de la obra» The ground on remainders does not hold for music: [RDLEG:1996:1 art. 71] «No será de aplicación a este contrato lo dispuesto en el apartado 1.c) del artículo 68» -/
def PublisherBreach.ends (b : PublisherBreach) (demanded music : Bool) : Bool :=
  match b with
  | .proofsExploitationOrPay | .nextEditionNotMade => demanded
  | .remaindersAgainstRules => !music
  | _ => true

/-- First day on which the publisher may sell the rest as remainders without consent; the author, told of it, has thirty days to buy them at that price or, if he is paid by a share, to take 10 % of what is invoiced. [RDLEG:1996:1 art. 67] «El editor no podrá, sin consentimiento del autor, vender como saldo la edición antes de dos años de la inicial puesta en circulación de los ejemplares.» «ejerciendo tanteo sobre el precio de saldo o, en el caso de remuneración proporcional, percibir el 10 por 100 del facturado por el editor» «dentro de los treinta días siguientes al recibo de la notificación» -/
def remaindersFrom (onSale : Date) : Date := civilExpiry onSale (.years 2)
def remaindersOptionUntil (told : Date) : Date := civilExpiry told (.days 30)
def shareOfRemainders (paidByShare : Bool) (invoiced : NatCents) : NatCents := if paidByShare then invoiced / 10 else 0

/-- Last day on which the publisher may sell his stock after the end, unless agreed otherwise; the author can buy it at 60 % of the shop price. [RDLEG:1996:1 art. 70] «Extinguido el contrato, y salvo estipulación en contrario, el editor, dentro de los tres años siguientes y cualquiera que sea la forma de distribución convenida, podrá enajenar los ejemplares que, en su caso, posea» «por el 60 por 100 de su precio de venta al público» -/
def sellOffUntil (ended : Date) : Date := civilExpiry ended (.years 3)
def authorBuysAt (shopPrice : NatCents) : NatCents := shopPrice * 60 / 100

/-- Languages of a book: silence gives only the original; if the contract names several official Spanish languages, those not published five years after delivery can be taken back. [RDLEG:1996:1 art. 62] «sólo dará derecho al editor a publicarla en el idioma original de la misma» «Si transcurridos cinco años desde que el autor entregue la obra, el editor no la hubiese publicado en todas las lenguas previstas en el contrato, el autor podrá resolverlo respecto de las lenguas en las que no se haya publicado.» -/
def otherLanguagesCovered (languagesStated : Bool) : Bool := languagesStated
def languagesTakenBackAfter (delivered : Date) : Date := civilExpiry delivered (.years 5)

/-! ## Performance and films -/

/-- Exclusive leave to perform lasts at most five years; the first performance is due within the agreed time, at most two years, or one year if nothing is said. [RDLEG:1996:1 art. 75] «En todo caso, la duración de la cesión en exclusiva no podrá exceder de cinco años.» «Dicho plazo no podrá ser superior a dos años desde la fecha del contrato» «Si el plazo no fuese fijado, se entenderá otorgado por un año.» For the stage it is then the season: `none`. «el referido plazo será el de duración de la temporada correspondiente al momento de la conclusión del contrato» -/
def exclusivePerformanceYears (agreed : Nat) : Nat := min agreed 5
def firstPerformanceMonths (agreed : Option Nat) (onStage : Bool) : Option Nat :=
  match agreed with | some m => some (min m 24) | none => if onStage then none else some 12

theorem performance_examples : firstPerformanceMonths none false = some 12 ∧ firstPerformanceMonths none true = none ∧ firstPerformanceMonths (some 36) true = some 24 := by decide

/-- Silence on the modes covers only recital and performance in places with paid entry. The author can end the contract if the first performance is late, if the holder of an exclusive right stops for a year, or, after a demand, for the other breaches. [RDLEG:1996:1 art. 76] «recitación y representación en teatros, salas o recintos cuya entrada requiera el pago de una cantidad de dinero» [RDLEG:1996:1 art. 81] «una vez iniciadas las representaciones públicas de la obra, las interrumpiere durante un año» «después de haber sido requerido por el autor para su cumplimiento» [RDLEG:1996:1 art. 82] «hubiese sido rechazada claramente por el público y así se hubiese expresado en el contrato» -/
def performanceEndsByAuthor (firstPerformanceLate exclusiveAndStoppedForAYear otherBreachAfterDemand : Bool) : Bool := firstPerformanceLate || exclusiveAndStoppedForAYear || otherBreachAfterDemand

/-- In a contract for the production of a film the rights of reproduction, distribution and public communication, dubbing and subtitles are presumed given exclusively to the producer; for home copies and broadcasting of cinema films the authors must consent expressly. [RDLEG:1996:1 art. 88] «se presumirán cedidos en exclusiva al productor» «No obstante, en las obras cinematográficas será siempre necesaria la autorización expresa de los autores para su explotación, mediante la puesta a disposición del público de copias en cualquier sistema o formato, para su utilización en el ámbito doméstico, o mediante su comunicación pública a través de la radiodifusión.» -/
def producerMay (agreedOtherwise cinemaFilm homeCopiesOrBroadcast expressLeave : Bool) : Bool := expressLeave || (!agreedOtherwise && !(cinemaFilm && homeCopiesOrBroadcast))

/-- The silent contract does not let the producer broadcast a cinema film. -/
theorem broadcast_needs_leave : producerMay false true true false = false ∧ producerMay false false true false = true := by decide

/-- The author of a novel turned into a film keeps, unless agreed otherwise, the book and the stage; and, whatever was agreed, he can give it to another film after fifteen years. [RDLEG:1996:1 art. 89] «Salvo pacto en contrario, el autor de la obra preexistente conservará sus derechos a explotarla en forma de edición gráfica y de representación escénica y, en todo caso, podrá disponer de ella para otra obra audiovisual a los quince años de haber puesto su aportación a disposición del productor.» -/
def newFilmFrom (contributionDelivered : Date) : Date := civilExpiry contributionDelivered (.years 15)

/-- Pay of the authors of a film: set for each mode of exploitation; a percentage of the box office, and the tariffs for other public showings, cannot be given up or transferred. [RDLEG:1996:1 art. 90] «deberán determinarse para cada una de las modalidades de explotación concedidas» «un porcentaje de los ingresos procedentes de dicha exhibición pública» «Los derechos establecidos en los apartados 3 y 4 de este artículo serán irrenunciables e intransmisibles por actos «inter vivos» y no serán de aplicación a los autores de obras audiovisuales de carácter publicitario.» -/
def boxOfficeShareOwed (paidEntry advertisingFilm _waivedInContract : Bool) : Bool := paidEntry && !advertisingFilm

/-- Performers: leave to record, to reproduce and to communicate must be in writing. [RDLEG:1996:1 art. 106] «Dicha autorización deberá otorgarse por escrito.» [RDLEG:1996:1 art. 107] «Dicha autorización deberá otorgarse por escrito.» [RDLEG:1996:1 art. 108] «En ambos casos, la autorización deberá otorgarse por escrito.» -/
def performersLeaveInOrder (written : Bool) : Bool := written

/-- What a contract with a producer of records or films does to the right of making available online: it is presumed transferred unless agreed otherwise, but the performer keeps a fair payment from whoever makes it available, which he cannot give up. [RDLEG:1996:1 art. 108] «se presumirá que, salvo pacto en contrario en el contrato y a salvo del derecho irrenunciable a la remuneración equitativa» «conservará el derecho irrenunciable a obtener una remuneración equitativa de quien realice tal puesta a disposición» -/
def onlineRightPassesToProducer (agreedOtherwise : Bool) : Bool := !agreedOtherwise
def fairPaymentKept (_waived : Bool) : Bool := true

/-- Old records: when fifty years have passed since the publication (or, failing that, the communication) and the record is not on sale in sufficient number or not online, the performer can give notice; if the producer does not do both within a year the performer can end the contract. No waiver. For a single payment the performers then share a fund of 20 % of the yearly gross income. [RDLEG:1996:1 art. 110-bis] «en el plazo de un año desde la notificación fehaciente del artista intérprete o ejecutante de su intención de resolver el contrato de cesión» «el productor no lleva a cabo ambos actos de explotación mencionados en dicho párrafo. Esta posibilidad de resolución no podrá ser objeto de renuncia» «será igual al 20 por ciento de los ingresos brutos que haya obtenido, en el año precedente» -/
def mayEndRecordContract (published noticeGiven today : Date) (onSaleAndOnlineAgain : Bool) : Bool :=
  decide (civilExpiry published (.years 50) < noticeGiven) && decide (civilExpiry noticeGiven (.years 1) < today) && !onSaleAndOnlineAgain
def fundForPerformers (grossIncomeYearBefore : NatCents) : NatCents := grossIncomeYearBefore * 20 / 100

/-- Dubbing a performer in his own language needs his express leave all his life; his name on the work cannot be given up. [RDLEG:1996:1 art. 113] «Será necesaria la autorización expresa del artista, durante toda su vida, para el doblaje de su actuación en su propia lengua.» -/
def dubbingAllowed (inOwnLanguage performerAlive expressLeave : Bool) : Bool := !(inOwnLanguage && performerAlive) || expressLeave

/-- Who can forbid the use of a commercial record. The producer has his own right in reproduction, distribution and making available; for other public communication, such as a disco or the radio, there is only a payment, shared equally between producers and performers if they agree nothing. [RDLEG:1996:1 art. 115] «Corresponde al productor de fonogramas el derecho exclusivo de autorizar su reproducción» [RDLEG:1996:1 art. 117] «el derecho exclusivo de autorizar la distribución» [RDLEG:1996:1 art. 116] «tienen obligación de pagar una remuneración equitativa y única a los productores de fonogramas y a los artistas intérpretes o ejecutantes» «A falta de acuerdo entre ellos sobre dicho reparto, éste se realizará por partes iguales.» -/
inductive RecordUse where
  | reproduction | distribution | makingAvailableOnline | otherPublicCommunication
  deriving DecidableEq, Repr
def RecordUse.producerCanForbid (u : RecordUse) : Bool := decide (u ≠ .otherPublicCommunication)

/-- Performers: an employer, and also a client under a contract for services, acquires the rights of reproduction and public communication that follow from the contract. [RDLEG:1996:1 art. 110] «Si la interpretación o ejecución se realiza en cumplimiento de un contrato de trabajo o de arrendamiento de servicios, se entenderá, salvo estipulación en contrario, que el empresario o el arrendatario adquieren sobre aquéllas los derechos exclusivos» Not the rights of payment: «no será de aplicación a los derechos de remuneración reconocidos en los apartados 3, 4 y 5 del artículo 108» Revision, revocation and yearly information hold for performers as for authors. -/
def performerRightsPass (employedOrHired agreedOtherwise : Bool) : Bool := employedOrHired && !agreedOtherwise

end SpanishLaw.Business.CopyrightContracts
