import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.Terms

/-!
# Cultural heritage: export, sale, pre-emption, finds, works

Ley 16/1985 and Real Decreto 111/1986. What holds everywhere is the protection against export and plunder, which belongs to the State: [L:1985:16 art. 6] «cuando así se indique de modo expreso o resulte necesaria su intervención para la defensa frente a la exportación ilícita y la expoliación». For notice, works, visits, finds and fines the competent body is that of the community (same article), and nearly every community has a heritage act of its own with further classes, pre-emptions and other figures: those are not here, and where one governs the thing, read it before the rules below on these matters.

COVERS L:1985:16 5-6, 9, 11, 13, 18-19, 23, 26, 28-33, 36-38, 42, 44, 75-76, 79, dt-5
COVERS RD:1986:111 40-45, 49-50, 61
COVERS RDL:2026:12 da-2
COVERS L:2021:6 da-unica
LEFT OUT L:1985:16 5: exchanges between States
LEFT OUT L:1985:16 9: how the declaration is made and undone
LEFT OUT L:1985:16 18: removal of a building for force majeure
LEFT OUT L:1985:16 26: thresholds of value for the duty to tell (Real Decreto 111/1986, article 26)
LEFT OUT L:1985:16 30: tariff of the export fee, in pesetas, which does not say whether it works by bands
LEFT OUT L:1985:16 32: tax reliefs
LEFT OUT L:1985:16 33: which imports are exempt is under article 32
LEFT OUT L:1985:16 38: order between State and communities
LEFT OUT L:1985:16 44: deposit until delivery, notice of parts of listed buildings, other liability
LEFT OUT L:1985:16 76: facts that are crimes
LEFT OUT L:1985:16 79: rules of procedure
LEFT OUT RD:1986:111 41: publication of the order
LEFT OUT RD:1986:111 61: fiscal effects
-/

namespace SpanishLaw.Public.CulturalHeritage

open SpanishLaw.Core

inductive Protection where
  /-- Declared of cultural interest (*bien de interés cultural*), or with proceedings for it begun. -/
  | culturalInterest
  /-- In the general inventory of movables. -/
  | inventory
  /-- Declared not exportable as a measure of caution. -/
  | declaredInexportable
  /-- Of artistic or historical interest, in no list. -/
  | unlisted
  deriving DecidableEq, Repr

/-- Proceedings begun give the full protection for the time being. [L:1985:16 art. 11] «la aplicación provisional del mismo régimen de protección previsto para los bienes declarados de interés cultural» No work of a living author against its owner's will. [L:1985:16 art. 9] «la obra de un autor vivo, salvo si existe autorización expresa de su propietario o media su adquisición por la Administración» -/
def effectiveProtection (declarationBegun : Bool) (p : Protection) : Protection := if declarationBegun then .culturalInterest else p

/-! ## Export -/

inductive ExportRule where
  | forbidden | needsPermit | free
  deriving DecidableEq, Repr

/-- Export for good, also to another country of the Union.
    [L:1985:16 art. 5] «con más de cien años de antigüedad y, en todo caso, de los inscritos en el Inventario General previsto en el artículo 26 de esta Ley precisarán para su exportación autorización expresa y previa de la Administración del Estado» «queda prohibida la exportación de los bienes declarados de interés cultural, así como la de aquellos otros que, por su pertenencia al Patrimonio Histórico Español, la Administración del Estado declare expresamente inexportables»
    [RD:1986:111 art. 45] «incluidas aquellas que tengan por destino los países de la Unión Europea» -/
def definitiveExport (p : Protection) (ageYears : Nat) : ExportRule :=
  match p with
  | .culturalInterest | .declaredInexportable => .forbidden
  | .inventory => .needsPermit
  | .unlisted => if 100 < ageYears then .needsPermit else .free

/-- The decree. [RD:1986:111 art. 45] «con cien o más años de antigüedad, o que estén incluidos en el Inventario General o tengan incoado expediente para su inclusión» -/
def definitiveExportByDecree (p : Protection) (ageYears : Nat) : ExportRule :=
  match p with
  | .culturalInterest | .declaredInexportable => .forbidden
  | .inventory => .needsPermit
  | .unlisted => if 100 ≤ ageYears then .needsPermit else .free

/-- FINDING: act and decree disagree on a work of exactly one hundred years: free by the act (more than a hundred), under permit by the decree (a hundred or more). -/
theorem hundred_years_exactly : definitiveExport .unlisted 100 = .free ∧ definitiveExportByDecree .unlisted 100 = .needsPermit := by decide

theorem they_agree_otherwise (p : Protection) (n : Nat) (h : n ≠ 100) : definitiveExport p n = definitiveExportByDecree p n := by
  have e : (100 < n) ↔ (100 ≤ n) := by omega
  cases p <;> simp [definitiveExport, definitiveExportByDecree, e]

/-- For a time, as for a show abroad, all of them may leave with a permit; not coming back is unlawful export. [L:1985:16 art. 31] «podrá autorizar la salida temporal de España» «Los bienes así exportados no podrán ser objeto del ejercicio del derecho de preferente adquisición.» «tendrá consideración de exportación ilícita» -/
def temporaryExport (p : Protection) (ageYears : Nat) : ExportRule :=
  match p with
  | .unlisted => definitiveExportByDecree .unlisted ageYears
  | _ => .needsPermit

/-- To ask for a permit is to offer the thing for sale: the State, if it refuses the permit, may take it at the declared value within six months and pay within a year from acceptance. Not for things lawfully imported within ten years.
    [L:1985:16 art. 33] «la declaración de valor hecha por el solicitante será considerada oferta de venta irrevocable en favor de la Administración del Estado que, de no autorizar dicha exportación, dispondrá de un plazo de seis meses para aceptar la oferta y de un año a partir de ella para efectuar el pago que proceda» «La negativa a la solicitud de exportación no supone la aceptación de la oferta, que siempre habrá de ser expresa.»
    [RD:1986:111 art. 50] «dispondrá de seis meses, a partir de la resolución, para aceptar la oferta de venta» «supondrá la caducidad de su derecho de adquisición» -/
def stateMayBuyUntil (p : Place) (refused : Date) (importedUnderArticle32 : Bool) : Option Date :=
  if importedUnderArticle32 then none else some (adminExpiry p refused (.months 6))

/-- The price is what the owner declared, not the market value: a low value to save the fee is a cheap offer. -/
def priceIfStateBuys (declaredValue _marketValue : Nat) : Nat := declaredValue

/-- Three months for the answer; silence can be read as consent. [RD:1986:111 art. 49] «deberá dictarse en el plazo de tres meses» «podrá entenderse que aquélla es estimatoria de la solicitud» The article also asks for a certificate of the silence under the procedure act of 1992, which is no longer in force. -/
def permitBySilence (p : Place) (entered today : Date) (answered : Bool) : Bool := !answered && decide (adminExpiry p entered (.months 3) < today)

/-- A movable imported lawfully and with papers cannot be declared for ten years, leaves with a licence that must be granted, and is free of pre-emption; the holder must ask to prolong before the ten years end. How long each extension runs the text does not say in years, only in the same terms as the first.
    [L:1985:16 art. 32] «no podrán ser declarados de interés cultural en un plazo de diez años a contar desde la fecha de su importación» «sin que pueda ejercitarse derecho alguno de preferente adquisición respecto de ellos» «si los poseedores de dichos bienes no solicitan, en tiempo y forma, prorrogar el régimen de importación, dichos bienes quedarán sometidos al régimen general de la presente ley» -/
def firstImportShelterEnds (imported : Date) : Date := imported.addYears 10

/-- Exported without permit, the thing belongs to the State. A former owner who proves loss or theft can ask for it back against costs. [L:1985:16 art. 29] «Pertenecen al Estado los bienes muebles integrantes del Patrimonio Histórico Español que sean exportados sin la autorización requerida» «Cuando el anterior titular acreditase la pérdida o sustracción previa del bien ilegalmente exportado, podrá solicitar su cesión del Estado, obligándose a abonar el importe de los gastos derivados de su recuperación»
    [L:1985:16 art. 75] «constituirá delito, o en su caso, infracción de contrabando» «Serán responsables solidarios de la infracción o delito cometido cuantas personas hayan intervenido en la exportación del bien» -/
inductive Owner where
  | formerOwner | state
  deriving DecidableEq, Repr

def ownerAfterExport (rule : ExportRule) (permit : Bool) : Owner :=
  match rule with
  | .free => .formerOwner
  | .needsPermit => if permit then .formerOwner else .state
  | .forbidden => .state

/-! ## Sale: notice and pre-emption -/

/-- Whoever means to sell a thing declared or inventoried tells the authorities the price and terms first. Unlisted things: only the auctioneer tells.
    [L:1985:16 art. 38] «Quien tratare de enajenar un bien declarado de interés cultural o incluido en el Inventario General al que se refiere el artículo 26 deberá notificarlo a los Organismos mencionados en el artículo 6.º y declarar el precio y condiciones en que se proponga realizar la enajenación. Los subastadores deberán notificar igualmente»
    [RD:1986:111 art. 40] «al órgano de la Comunidad Autónoma correspondiente encargado de la protección del Patrimonio Histórico Español y al Ministerio de Cultura» «con un plazo de antelación no superior a seis semanas ni inferior a cuatro» In a historic quarter only buildings of fifty years or more with integral protection count. -/
def noticeNeeded (p : Protection) (atAuction : Bool) : Bool :=
  match p with
  | .culturalInterest | .inventory => true
  | _ => atAuction

inductive Preemption where
  /-- Until this day the State may step in before the sale. -/
  | beforeSaleUntil (d : Date)
  /-- Until this day it may take the thing from the buyer. -/
  | fromBuyerUntil (d : Date)
  /-- Not notified and the State does not know yet: no term runs. -/
  | openEnded
  | notApplicable
  deriving DecidableEq, Repr

/-- Private sale. `notified`: a correct notice, with price and terms. `stateKnewOfSale`: reliable knowledge of a sale that was not properly notified. The community has the same rights in the same terms; the State goes first for its museums, archives and libraries: [L:1985:16 art. 38] «puedan ser ejercidos en idénticos términos por los demás Organismos competentes para la ejecución de esta Ley» «tendrá carácter preferente siempre que se trate de adquirir bienes muebles para un Museo, Archivo o Biblioteca de titularidad estatal»
    [L:1985:16 art. 38] «Dentro de los dos meses siguientes a la notificación referida en el apartado anterior, la Administración del Estado podrá hacer uso del derecho de tanteo para sí, para una entidad benéfica o para cualquier entidad de derecho público, obligándose al pago del precio convenido, o, en su caso, el de remate en un período no superior a dos ejercicios económicos, salvo acuerdo con el interesado en otra forma de pago.» «Cuando el propósito de enajenación no se hubiera notificado correctamente» «el de retracto en el plazo de seis meses a partir de la fecha en que tenga conocimiento fehaciente de la enajenación» -/
def preemption (p : Place) (prot : Protection) (importShelter : Bool) (notified : Option Date) (stateKnewOfSale : Option Date) : Preemption :=
  if importShelter || !noticeNeeded prot false then .notApplicable
  else match notified, stateKnewOfSale with
    | some d, _ => .beforeSaleUntil (adminExpiry p d (.months 2))
    | none, some k => .fromBuyerUntil (adminExpiry p k (.months 6))
    | none, none => .openEnded

/-- A sale kept from the authorities is never safe: while the State does not know of it, the six months do not begin, and the act sets no outer limit. -/
theorem silent_sale_never_safe (p : Place) : preemption p .inventory false none none = .openEnded := by rfl

theorem notice_example : preemption .plain .culturalInterest false (some ⟨2026, 3, 10⟩) none = .beforeSaleUntil ⟨2026, 5, 11⟩ := by decide

/-- At auction the State speaks at the fall of the hammer and confirms in seven working days. [RD:1986:111 art. 41] «En un plazo de siete días hábiles, a partir de la celebración de la subasta, se comunicará al subastador el ejercicio del derecho de tanteo.» [RD:1986:111 art. 42] «se notificará al vendedor y al comprador» -/
def auctionConfirmBy (p : Place) (auction : Date) : Date := adminDaysExpiry p auction 7

/-- Who sells: the window of four to six weeks is for auctioneers only; an owner who sells by himself has no such window, but the two months of the State begin with his notice. -/
inductive Seller where
  | owner | auctioneer
  deriving DecidableEq, Repr

/-- Who must tell the authorities. The auctioneer tells of any thing of the heritage, listed or not; the owner only of what is declared, under proceedings for it, or inventoried.
    [RD:1986:111 art. 40] «Quien tratare de enajenar un bien que haya sido declarado de Interés Cultural, o que tenga incoado expediente para su declaración, o esté incluido en el Inventario General, deberá notificarlo» «Los subastadores, con un plazo de antelación no superior a seis semanas ni inferior a cuatro, deberán notificar a los citados organismos las subastas públicas en las que se pretenda enajenar cualquier bien integrante del Patrimonio Histórico Español, mediante la remisión de los datos que figurarán en los correspondientes catálogos.» -/
def mustNotify (s : Seller) (p : Protection) : Bool := noticeNeeded p (decide (s = .auctioneer))

/-- Is the notice in its window? For the auctioneer not later than four weeks and not earlier than six weeks before the auction. For the owner the article names no days, only that he tells while he still means to sell. What a notice outside the window leads to neither text says: whether it is one "not correctly" made, which opens the six months against the buyer, is left open. -/
def noticeInWindow (s : Seller) (told sale : Date) : Bool :=
  match s with
  | .owner => decide (told ≤ sale)
  | .auctioneer => decide (told.addDays 28 ≤ sale) && decide (sale ≤ told.addDays 42)

/-- Auction on 1 June 2026: told on 4 May is the last day, on 20 April the first; seven weeks before is too early. -/
theorem window_examples :
    noticeInWindow .auctioneer ⟨2026, 5, 4⟩ ⟨2026, 6, 1⟩ = true ∧ noticeInWindow .auctioneer ⟨2026, 5, 5⟩ ⟨2026, 6, 1⟩ = false ∧
    noticeInWindow .auctioneer ⟨2026, 4, 20⟩ ⟨2026, 6, 1⟩ = true ∧ noticeInWindow .auctioneer ⟨2026, 4, 13⟩ ⟨2026, 6, 1⟩ = false ∧
    noticeInWindow .owner ⟨2026, 4, 13⟩ ⟨2026, 6, 1⟩ = true := by decide

/-- The unlisted painting: its owner may sell it without a word, the auction house may not. -/
theorem only_the_auctioneer_tells_of_unlisted : mustNotify .owner .unlisted = false ∧ mustNotify .auctioneer .unlisted = true := by decide

/-- FINDING: a timely notice of an auction, even the earliest, leaves the two months of the act still running when the hammer falls; the sale would be under pre-emption for weeks after it. The regulation closes this for the State only by the statement in the room and the seven working days. -/
theorem two_months_outlast_the_auction :
    noticeInWindow .auctioneer ⟨2026, 4, 20⟩ ⟨2026, 6, 1⟩ = true ∧ (⟨2026, 6, 1⟩ : Date) < adminExpiry .plain ⟨2026, 4, 20⟩ (.months 2) ∧
    auctionConfirmBy .plain ⟨2026, 6, 1⟩ < adminExpiry .plain ⟨2026, 4, 20⟩ (.months 2) := by decide

/-- A house in a historic quarter: the duty to tell is only for those of fifty years or more that the catalogue protects as a whole. A house that is itself declared follows the general rule.
    [RD:1986:111 art. 40] «En los supuestos de inmuebles situados en conjuntos históricos afectados por expedientes de declaración de interés cultural, la obligación de notificación se circunscribe a los que reúnan las condiciones señaladas en el artículo 61.2 de este Real Decreto.» [RD:1986:111 art. 61] «Contar con una antigüedad igual o superior a cincuenta años.» «como objeto de protección integral» -/
def quarterHouseMustNotify (itselfDeclared : Bool) (ageYears : Nat) (integralProtection : Bool) : Bool :=
  itselfDeclared || (decide (50 ≤ ageYears) && integralProtection)

/-- Which community is told. [RD:1986:111 art. 40] «será la correspondiente al lugar de ubicación del bien que conste en el Registro General o en el Inventario General» «será la que ha incoado dicho expediente» «será la de ubicación del bien en el momento en que se efectúe la subasta» -/
inductive CommunityTold where
  | placeInRegister | thatBeganProceedings | placeAtTheAuction
  deriving DecidableEq, Repr
def communityTold (listed proceedingsBegun : Bool) : CommunityTold :=
  if listed then .placeInRegister else if proceedingsBegun then .thatBeganProceedings else .placeAtTheAuction

/-- After the order is published the thing is kept by the ministry, or by its owners as a deposit. [RD:1986:111 art. 43] «quedará bajo la custodia del Ministerio de Cultura en el lugar que designe, pudiendo también acordar que quede bajo la custodia de sus propietarios en concepto de depósito» -/
def ownerKeepsCustody (ministryLeavesIt : Bool) : Bool := ministryLeavesIt

/-- No entry in the register without proof of the notice. [L:1985:16 art. 38] «no inscribirán documento alguno por el que se transmita la propiedad o cualquier otro derecho real sobre los bienes a que hace referencia este artículo sin que se acredite haber cumplido cuantos requisitos en él se recogen» -/
def registrable (p : Protection) (noticeProved : Bool) : Bool := !noticeNeeded p false || noticeProved

inductive Party where
  | privateHolder | church | administration
  deriving DecidableEq, Repr

/-- Does the ban on sales by the church reach every movable of the heritage on that day, listed or not? The act of 1985 said so for ten years, and the term was prolonged again and again. `none`: days before 30 April 2021, and the days between two terms.
    [L:1985:16 art. dt-5] «lo dispuesto en el artículo 28.1 de la misma se entenderá referido a los bienes muebles integrantes del Patrimonio Histórico Español en posesión de las instituciones eclesiásticas» [L:2021:6 art. da-unica] «Se amplía por cinco años el plazo previsto en la Ley 16/1985, de 25 de junio, del Patrimonio Histórico Español, en relación con el Inventario de Bienes Muebles de la Iglesia» [RDL:2026:12 art. da-2] «Se amplía por cinco años el plazo previsto en la Ley 16/1985, de 25 de junio, del Patrimonio Histórico Español, en relación con la transmisión, cesión e Inventario de Bienes Muebles de la Iglesia» In force on 30 April 2021 and on 28 May 2026; counted from there, as the notes of the BOE do. -/
def churchBanOnAll (day : Date) : Option Bool :=
  if day < ⟨2021, 4, 30⟩ then none
  else if day ≤ ⟨2026, 4, 30⟩ then some true
  else if day < ⟨2026, 5, 28⟩ then none
  else some (decide (day ≤ ⟨2031, 5, 28⟩))

/-- FINDING: the term of 2021 ended on 30 April 2026 and the decree-law that prolongs it came into force on 28 May; it does not say from which day it counts, so for four weeks it is open whether a parish could sell an unlisted work. -/
theorem four_weeks_open : churchBanOnAll ⟨2026, 4, 30⟩ = some true ∧ churchBanOnAll ⟨2026, 5, 15⟩ = none ∧ churchBanOnAll ⟨2026, 5, 28⟩ = some true := by decide

/-- Movables of the heritage that the church or an administration holds. Gifts and loans to private persons are barred to the church as well. A sale against the rule is void, and the public prosecutor sues for it.
    [L:1985:16 art. 28] «no podrán transmitirse por título oneroso o gratuito ni cederse a particulares ni a entidades mercantiles. Dichos bienes sólo podrán ser enajenados o cedidos al Estado, a entidades de Derecho Público o a otras instituciones eclesiásticas.» «no podrán ser enajenados por las Administraciones Públicas, salvo las transmisiones que entre sí mismas éstas efectúen y lo dispuesto en los artículos 29 y 34 de esta Ley» «Los bienes a que se refiere este artículo serán imprescriptibles.»
    [RD:1986:111 art. 44] «efectuada en contravención de lo dispuesto en el artículo 28 y en la Disposición transitoria quinta de la Ley 16/1985, es nula, correspondiendo al Ministerio Fiscal ejercitar» -/
def transferValid (seller buyer : Party) (p : Protection) (day : Date) : Option Bool :=
  match seller with
  | .privateHolder => some true
  | .church =>
    if buyer != .privateHolder || p == .culturalInterest || p == .inventory then some (buyer != .privateHolder)
    else (churchBanOnAll day).map (!·)
  | .administration => some (buyer == .administration)

/-- In December 2026 a parish cannot sell even an unlisted old painting to a collector; a town cannot sell it, not even to the church. -/
theorem parish_and_town : transferValid .church .privateHolder .unlisted ⟨2026, 12, 1⟩ = some false ∧ transferValid .administration .church .unlisted ⟨2026, 12, 1⟩ = some false ∧ transferValid .church .administration .inventory ⟨2026, 12, 1⟩ = some true := by decide

/-- Later changes of an inventoried thing are told to the administration, also by inheritance. [L:1985:16 art. 26] «La transmisión por actos ínter vivos o mortis causa, así como cualquier otra modificación en la situación de los bienes deberá comunicarse a la Administración competente» -/
def tellAfterInheritance (p : Protection) : Bool := p == .inventory

/-! ## Duties of the owner, works -/

/-- Public visits: at least four days a month. [L:1985:16 art. 13] «al menos cuatro días al mes, en días y horas previamente señalados» «podrá ser dispensado total o parcialmente por la Administración competente cuando medie causa justificada» -/
def visitDaysDue (p : Protection) (dispensed : Bool) : Nat := if p == .culturalInterest && !dispensed then 4 else 0

/-- Upkeep is due for every thing of the heritage; a change of use of a listed one needs leave; neglect of a declared one is a ground of expropriation. [L:1985:16 art. 36] «deberán ser conservados, mantenidos y custodiados por sus propietarios o, en su caso, por los titulares de derechos reales o por los poseedores de tales bienes» «Cualquier cambio de uso deberá ser autorizado» -/
def changeOfUseNeedsLeave (p : Protection) : Bool := p == .culturalInterest || p == .inventory

inductive Work where
  | insideMonument | facadeSign | surroundings | commercialAdvertising | visibleCablesOnFacade
  deriving DecidableEq, Repr

/-- On a monument declared of cultural interest. Advertising and visible cables no leave can heal.
    [L:1985:16 art. 19] «no podrá realizarse obra interior o exterior que afecte directamente al inmueble o a cualquiera de sus partes integrantes o pertenencias sin autorización expresa» «Queda prohibida la colocación de publicidad comercial y de cualquier clase de cables, antenas y conducciones aparentes en los Jardines Históricos y en las fachadas y cubiertas de los Monumentos declarados de interés cultural.» [L:1985:16 art. 18] «es inseparable de su entorno» -/
def Work.lawful (heritageLeave : Bool) : Work → Bool
  | .commercialAdvertising | .visibleCablesOnFacade => false
  | _ => heritageLeave

/-- A municipal licence does not replace it. [L:1985:16 art. 23] «No podrán otorgarse licencias para la realización de obras que, conforme a lo previsto en la presente Ley, requieran cualquier autorización administrativa hasta que ésta haya sido concedida.» «serán ilegales y los Ayuntamientos o, en su caso, la Administración competente en materia de protección del Patrimonio Histórico Español podrán ordenar su reconstrucción o demolición con cargo al responsable» -/
def worksLegal (w : Work) (municipalLicence heritageLeave : Bool) : Bool := municipalLicence && w.lawful heritageLeave

theorem licence_alone_fails (w : Work) : worksLegal w true false = false := by cases w <;> rfl

/-- Works on a thing not yet declared can be stopped for thirty working days. [L:1985:16 art. 37] «En tal supuesto la Administración resolverá en el plazo máximo de treinta días hábiles en favor de la continuación de la obra o intervención iniciada o procederá a incoar la declaración de Bien de Interés Cultural.» -/
def stopEnds (p : Place) (stopped : Date) : Date := adminDaysExpiry p stopped 30

/-! ## Finds -/

inductive Discovery where
  | byChance | authorisedExcavation
  /-- Digging or searching without leave, unlawful by article 42. -/
  | unlawfulExcavation
  deriving DecidableEq, Repr

/-- Reward in cents: finder, owner of the place. `none`: an unlawful dig, for which the act takes the reward away in no express words. What is found belongs to the public domain, never to either.
    [L:1985:16 art. 44] «Son bienes de dominio público todos los objetos y restos materiales que posean los valores que son propios del Patrimonio Histórico Español y sean descubiertos como consecuencia de excavaciones, remociones de tierra u obras de cualquier índole o por azar.» «en el plazo máximo de treinta días e inmediatamente cuando se trate de hallazgos casuales» «tienen derecho, en concepto de premio en metálico, a la mitad del valor que en tasación legal se le atribuya, que se distribuirá entre ellos por partes iguales» «privará al descubridor y, en su caso, al propietario del derecho al premio indicado» «Se exceptúa de lo dispuesto en este artículo el hallazgo de partes integrantes de la estructura arquitectónica de un inmueble incluido en el Registro de Bienes de Interés Cultural.»
    [L:1985:16 art. 42] «En ningún caso será de aplicación a estos objetos lo dispuesto en el artículo 44.3 de la presente Ley.» «Toda excavación o prospección arqueológica deberá ser expresamente autorizada» -/
def reward (value : Nat) (d : Discovery) (toldInTime partOfListedBuilding : Bool) : Option (Nat × Nat) :=
  if d == .authorisedExcavation || !toldInTime || partOfListedBuilding then some (0, 0)
  else if d == .unlawfulExcavation then none
  else some (value / 4, value / 4)

theorem never_above_half (v : Nat) (d : Discovery) (t b : Bool) (x : Nat × Nat) (h : reward v d t b = some x) : x.1 + x.2 ≤ v / 2 := by
  unfold reward at h
  split at h
  · cases h; simp
  · split at h
    · cases h
    · cases h; simp only; omega

/-- The owner of the land gets a quarter of the value when a labourer hits on a hoard, and nothing when archaeologists dig it up with a permit. -/
theorem owner_better_off_by_chance : reward 4000000 .byChance true false = some (1000000, 1000000) ∧ reward 4000000 .authorisedExcavation true false = some (0, 0) := by decide

/-! ## Sanctions -/

inductive Breach where
  /-- Sale without notice, no upkeep, no visits. -/
  | dutiesOfOwner
  /-- Works without leave, unlawful digging. -/
  | works
  /-- Demolition, unlawful export, no return. -/
  | demolitionOrExport
  deriving DecidableEq, Repr

/-- If the damage can be valued, one to four times its amount; otherwise ceilings in cents by group.
    [L:1985:16 art. 76] «Cuando la lesión al Patrimonio Histórico Español ocasionada por las infracciones a que se refiere el apartado anterior sea valorable económicamente, la infracción será sancionada con multa del tanto al cuádruplo del valor del daño causado.» «Multa de hasta 60.101,21 euros en los supuestos a) y b) del apartado 1.» «Multa de hasta 150.253,03 euros en los supuestos c), d), e) y f) del apartado 1.» «Multa de hasta 601.012,10 euros en los supuestos g), h), i) y j) del apartado 1.» -/
def maximumFine (b : Breach) (damage : Option Nat) : Nat :=
  match damage, b with
  | some d, _ => 4 * d
  | none, .dutiesOfOwner => 6010121
  | none, .works => 15025303
  | none, .demolitionOrExport => 60101210

/-- [L:1985:16 art. 79] «prescribirán a los cinco años de haberse cometido, salvo las contenidas en los apartados g), h), i) y j) del artículo 76.1, que prescribirán a los diez años» -/
def lapseYears : Breach → Nat
  | .demolitionOrExport => 10
  | _ => 5

end SpanishLaw.Public.CulturalHeritage
