import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Patents and utility models

Ley 24/2015: what can be patented, who has the right to the patent, inventions of employees, duration, scope and exceptions, contracts and licences, infringement, nullity and lapse; utility models.

COVERS L:2015:24 4-10, 12, 15-21, 58-61, 63, 65, 67, 71-72, 74, 78-80, 82-90, 92, 102-104, 108, 117, 137, 139-140, 148
COVERS L:2015:24 dt-2
LEFT OUT L:2015:24 4, 5: biological matter
LEFT OUT L:2015:24 6: older applications published later; substances for a new medical use
LEFT OUT L:2015:24 12: co-ownership claimed by one of several
LEFT OUT L:2015:24 18: collaboration of both; application by the employee in the name of an idle employer
LEFT OUT L:2015:24 21: size of the share of researchers in the profits; contracts of the bodies with others
LEFT OUT L:2015:24 59, 61, 62: biological matter, ships and aircraft; farmers and breeders
LEFT OUT L:2015:24 67: micro-organisms
LEFT OUT L:2015:24 86: recourse between the two
LEFT OUT L:2015:24 88, 89: fees; how the office fixes the payment for a licence of right
LEFT OUT L:2015:24 103: defendant and limitation of the claims
LEFT OUT L:2015:24 71: seizure and destruction, intermediaries
LEFT OUT L:2015:24 79: register
LEFT OUT L:2015:24 82: other acts on licences
LEFT OUT L:2015:24 90, 92: procedure for compulsory licences
LEFT OUT L:2015:24 102: partial nullity
LEFT OUT L:2015:24 104: enforced judgments and performed contracts are not undone, see the text
LEFT OUT L:2015:24 108: fees and declaration by the office
LEFT OUT L:2015:24 117: application for registration
LEFT OUT L:2015:24 148: report on the state of the art before a claim
LEFT OUT L:2015:24 dt-2: grounds of nullity of older utility models
-/

namespace SpanishLaw.Business.Patents

open SpanishLaw.Core

/-- Entry into force of the act; older titles keep the rules of the act of 1986 on what can be protected and on employees' inventions. [L:2015:24 art. dt-2] «les serán de aplicación las disposiciones contenidas en los títulos y capítulos de la presente Ley que se enuncian a continuación» -/
def inForce : Date := ⟨2017, 4, 1⟩

/-! ## What can be patented -/

private def allMet (fs : List Finding) : Option Bool :=
  if fs.any (· = .denied) then some false else if fs.all (·.isEstablished) then some true else none

/-- `excludedAsSuch`: the application claims only a discovery, theory, mathematical method, work of art, plan, business method, computer program or presentation of information as such, or a matter that art. 5 excludes (against public order, plant and animal varieties, methods of treatment, the human body).
    [L:2015:24 art. 4] «las invenciones que sean nuevas, impliquen actividad inventiva y sean susceptibles de aplicación industrial» «solamente en la medida en que la solicitud de patente o la patente se refiera exclusivamente a una de ellas considerada como tal» [L:2015:24 art. 5] «No podrán ser objeto de patente» [L:2015:24 art. 8] «si aquélla no resulta del estado de la técnica de una manera evidente para un experto en la materia» [L:2015:24 art. 9] «puede ser fabricado o utilizado en cualquier clase de industria, incluida la agrícola» -/
def patentable (excludedAsSuch : Bool) (isNew inventiveStep industrial : Finding) : Option Bool := if excludedAsSuch then some false else allMet [isNew, inventiveStep, industrial]

/-- How the invention became known before the application. -/
inductive DisclosureCause where
  | byInventorOrThird
  /-- Evident abuse against the applicant. -/
  | abuse
  /-- Shown at an officially recognized exhibition, declared at the application. -/
  | officialExhibition
  deriving DecidableEq, Repr

/-- Whether an earlier disclosure destroys novelty. [L:2015:24 art. 6] «todo lo que antes de la fecha de presentación de la solicitud de patente se ha hecho accesible al público en España o en el extranjero por una descripción escrita u oral, por una utilización o por cualquier otro medio» [L:2015:24 art. 7] «acaecida dentro de los seis meses anteriores a la fecha de presentación de la solicitud» «De un abuso evidente frente al solicitante o su causante.» -/
def destroysNovelty (public_ : Bool) (disclosed filed : Date) (cause : DisclosureCause) : Bool :=
  public_ && decide (disclosed < filed) && !(decide (cause ≠ .byInventorOrThird) && decide (filed ≤ civilExpiry disclosed (.months 6)))

/-- The inventor who presents his own invention a week before the application loses the patent; a secret told in confidence does no harm. -/
theorem own_publication :
    destroysNovelty true ⟨2026, 5, 1⟩ ⟨2026, 5, 8⟩ .byInventorOrThird = true ∧ destroysNovelty true ⟨2026, 5, 1⟩ ⟨2026, 5, 8⟩ .abuse = false ∧ destroysNovelty false ⟨2026, 5, 1⟩ ⟨2026, 5, 8⟩ .byInventorOrThird = false := by decide

/-! ## Who has the right -/

/-- Between independent inventors the first to file wins, not the first to invent. [L:2015:24 art. 10] «El derecho a la patente pertenece al inventor o a sus causahabientes» «el derecho a la patente pertenecerá a aquella cuya solicitud tenga una fecha anterior de presentación en España, siempre que dicha solicitud se publique» -/
def firstWins (filedA filedB : Date) (publishedA : Bool) : Bool := decide (filedA < filedB) && publishedA

/-- Last day to claim a patent granted to another; `none`: no limit, since he knew that he had no right. [L:2015:24 art. 12] «sólo serán ejercitables en un plazo de dos años desde la fecha en que se publicó la mención de la concesión» «Este plazo no será aplicable si el titular, en el momento de la concesión o de la adquisición de la patente conocía que no tenía derecho a la misma.» -/
def vindicationUntil (grantPublished : Date) (holderKnew : Bool) : Option Date := if holderKnew then none else some (civilExpiry grantPublished (.years 2))

structure EmployeeInvention where
  /-- Made during the contract of employment or services. -/
  duringContract : Bool
  /-- Fruit of research that is, expressly or by implication, the object of the contract. -/
  researchIsObject : Bool
  employee : Bool
  /-- Related to his work in the firm. -/
  relatedToWork : Bool
  /-- Knowledge gained in the firm or its means had a predominant influence. -/
  predominantInfluence : Finding
  /-- Made in his functions by research staff of a public research body, public university, or State foundation or company, under whatever relation. -/
  publicResearch : Bool
  deriving DecidableEq, Repr

inductive InventionOwner where
  | employer
  | inventor
  /-- The inventor's, but the employer may take it or a right of use, against fair compensation. -/
  | inventorEmployerMayTake
  deriving DecidableEq, Repr

/-- [L:2015:24 art. 15] «Las invenciones realizadas por el empleado o prestador de servicios durante la vigencia de su contrato o relación de empleo o de servicios con el empresario que sean fruto de una actividad de investigación explícita o implícitamente constitutiva del objeto de su contrato pertenecen al empresario.» [L:2015:24 art. 16] «Las invenciones en cuya realización no concurran las circunstancias previstas en el artículo 15.1 pertenecen al autor de las mismas.» [L:2015:24 art. 17] «No obstante lo dispuesto en el artículo 16, cuando el empleado realizase una invención relacionada con su actividad profesional en la empresa y en su
    obtención hubiesen influido predominantemente conocimientos adquiridos dentro de la empresa o la utilización de medios proporcionados por ésta, el empresario tendrá derecho a asumir la titularidad de la invención o a reservarse un derecho de utilización de la misma.» [L:2015:24 art. 21] «pertenecerán a las entidades cuyos investigadores las hayan obtenido en el ejercicio de las funciones que les son propias, cualquiera que sea la naturaleza de la relación jurídica por la que estén vinculados a ellas» Civil servants and other public employees follow the general rules: [L:2015:24 art. 20] «serán asimismo aplicables a los funcionarios, empleados y trabajadores del Estado, Comunidades Autónomas, Provincias, Municipios y demás Entes Públicos, sin perjuicio de lo previsto en el artículo siguiente» Art. 17 names only the employee (*empleado*), not one who renders services. -/
def EmployeeInvention.owner (i : EmployeeInvention) : Option InventionOwner :=
  if i.publicResearch || (i.duringContract && i.researchIsObject) then some .employer
  else if !(i.employee && i.relatedToWork) then some .inventor
  else match i.predominantInfluence with | .established => some .inventorEmployerMayTake | .denied => some .inventor | .unassessed => none

/-- A sales clerk who invents at work with the firm's machines: the firm may take it; a freelance consultant not hired for research keeps his. -/
theorem owner_examples :
    EmployeeInvention.owner ⟨true, false, true, true, .established, false⟩ = some .inventorEmployerMayTake ∧ EmployeeInvention.owner ⟨true, false, false, true, .established, false⟩ = some .inventor ∧ EmployeeInvention.owner ⟨true, true, false, true, .unassessed, false⟩ = some .employer ∧
    EmployeeInvention.owner ⟨true, false, false, true, .denied, true⟩ = some .employer := by decide

/-- Extra pay for a research employee: only beyond his contract. For an invention taken over compensation is always due. `rightsLost`: the employee did not report in time and in writing, see `reportUntil`. A public researcher always shares in the profits: [L:2015:24 art. 21] «El investigador tendrá en todo caso derecho a participar en los beneficios que obtengan las entidades» [L:2015:24 art. 15] «excepto si su aportación personal a la invención y la importancia de la misma para el empresario exceden de manera evidente del contenido explícito o implícito de su contrato o relación de empleo» [L:2015:24 art. 17] «el empleado tendrá derecho a una compensación económica justa» -/
def compensationDue (o : InventionOwner) (employerTook publicResearcher rightsLost : Bool) (evidentlyExceedsContract : Finding) : Option Bool :=
  if rightsLost then some false
  else if publicResearcher && decide (o = .employer) then some true
  else match o with | .employer => evidentlyExceedsContract.decide true false | .inventor => some false | .inventorEmployerMayTake => some employerTook

theorem late_report_costs_the_pay : compensationDue .inventorEmployerMayTake true false true .established = some false ∧ compensationDue .inventorEmployerMayTake true false false .denied = some true := by decide

/-- Improvements that cannot be patented but give the employer, as a secret, a position like that of an exclusive right: reasonable compensation once he uses them. [L:2015:24 art. 18] «ofrezcan al empleador una posición ventajosa similar a la obtenida a partir de un derecho de propiedad industrial, darán derecho a reclamar del empleador una compensación razonable» «tan pronto como este último explote la propuesta» -/
def improvementPaid (advantageLikeExclusiveRight : Finding) (employerUsesIt : Bool) : Option Bool := if !employerUsesIt then some false else advantageLikeExclusiveRight.decide true false

/-- Last day for the employee to report the invention, one month from its completion; without the report he loses his rights under this title. [L:2015:24 art. 18] «en el plazo de un mes a contar desde la fecha en que se haya concluido la invención. El incumplimiento de esta obligación llevará consigo la pérdida de los derechos que se reconocen al empleado en este Título.» Researchers in public bodies have three months: [L:2015:24 art. 21] «en el plazo de tres meses desde la conclusión de la invención» -/
def reportUntil (completed : Date) (publicResearcher : Bool) : Date := civilExpiry completed (.months (if publicResearcher then 3 else 1))

/-- Last day for the employer to take the invention, or a right of use, in writing; then his right lapses. A public body has the same three months to say that it keeps the invention, and nothing may be published before; if it is silent the researcher may apply. [L:2015:24 art. 18] «en el plazo de tres meses contados a partir del día siguiente al de la recepción de la comunicación» «caducará su derecho, pudiendo el empleado presentar la solicitud de patente» -/
def employerTakesUntil (reportReceived : Date) : Date := civilExpiry reportReceived (.months 3)

theorem report_and_answer : reportUntil ⟨2026, 1, 15⟩ false = ⟨2026, 2, 15⟩ ∧ employerTakesUntil ⟨2026, 2, 10⟩ = ⟨2026, 5, 10⟩ := by decide

/-- Applications within a year after the end of the job are presumed for inventions made during it. [L:2015:24 art. 19] «Salvo prueba en contrario, las invenciones para las que se presente una solicitud de patente o de otro título de protección exclusiva dentro del año siguiente a la extinción de la relación de empleo o de servicios, se presumen realizadas durante la vigencia de ésta» «Será nula toda renuncia anticipada del empleado a los derechos que la Ley le otorga en este Título.» -/
def presumedDuringContract (ended filed : Date) (contraryProved : Bool) : Bool := decide (ended < filed) && decide (filed ≤ civilExpiry ended (.years 1)) && !contraryProved
def advanceWaiverValid : Bool := false

theorem application_after_leaving : presumedDuringContract ⟨2026, 3, 31⟩ ⟨2027, 3, 31⟩ false = true ∧ presumedDuringContract ⟨2026, 3, 31⟩ ⟨2027, 4, 1⟩ false = false := by decide

/-! ## Term and scope -/

inductive Title where
  | patent | utilityModel
  deriving DecidableEq, Repr

/-- Last day. The text counts twenty or ten years from the date of filing, without extension. [L:2015:24 art. 58] «La patente tiene una duración de veinte años improrrogables, contados a partir de la fecha de presentación de la solicitud y produce sus efectos desde el día en que se publica la mención de que ha sido concedida.» [L:2015:24 art. 148] «será de diez años improrrogables, contados desde la fecha de presentación de la solicitud» -/
def Title.years : Title → Nat | .patent => 20 | .utilityModel => 10
def Title.until_ (t : Title) (filed : Date) : Date := civilExpiry filed (.years t.years)

theorem term_examples : Title.patent.until_ ⟨2020, 6, 15⟩ = ⟨2040, 6, 15⟩ ∧ Title.utilityModel.until_ ⟨2020, 6, 15⟩ = ⟨2030, 6, 15⟩ := by decide

/-- A utility model protects a shape, structure or composition that brings a practical advantage; no processes, biological matter or medicines. Its inventive step is lower. [L:2015:24 art. 137] «dar a un objeto o producto una configuración, estructura o composición de la que resulte alguna ventaja prácticamente apreciable para su uso o fabricación» «las invenciones de procedimiento, las que recaigan sobre materia biológica y las sustancias y composiciones farmacéuticas» [L:2015:24 art. 140] «si no resulta del estado de la técnica de una manera muy evidente para un experto en la materia» Novelty is judged against the same art: [L:2015:24 art. 139] «será el mismo que el
    establecido en el artículo 6.2 para las patentes de invención» -/
def utilityModelAllowed (processBiologicalOrPharmaceutical : Bool) (isNew notVeryObvious advantage : Finding) : Option Bool := if processBiologicalOrPharmaceutical then some false else allMet [isNew, notVeryObvious, advantage]

inductive Act where
  /-- Making, offering, selling, using, or importing or holding for these ends. -/
  | commercialUseOfProduct
  /-- Use of a patented process; `knows`: he knows or it is evident that it is forbidden. -/
  | processUse (knows : Bool)
  /-- Offering, selling, using or importing a product obtained directly by the patented process. -/
  | productOfProcess
  /-- Supply of means for an essential element to one who has no right; `knows`: that they are fit and meant for it; goods common in trade are free unless he incites. -/
  | supplyOfMeans (knows commonGoods incites : Bool)
  /-- Medicine made in a pharmacy for a single prescription. -/
  | pharmacyPreparation
  /-- Use of goods sold by one who has paid the holder adequate damages. -/
  | goodsAlreadyPaidFor
  | privateNonCommercial
  | experimentOnInvention
  | trialsForMedicineApproval
  /-- Goods put on the market in the European Economic Area by the holder or with his consent; `legitimateReason` of the holder to object. -/
  | resaleOfMarketedGoods (legitimateReason : Bool)
  /-- By one who in good faith used the invention in Spain, or prepared seriously to do so, before the priority date, in the same way and as far as his firm needs; this right passes on only with the firm. -/
  | earlierUser
  deriving DecidableEq, Repr

/-- Whether the holder can forbid it. [L:2015:24 art. 59] «La fabricación, el ofrecimiento para la venta, la introducción en el comercio o la utilización de un producto objeto de la patente o la importación o posesión del mismo para alguno de los fines mencionados.» «cuando el tercero sabe, o las circunstancias hacen evidente que la utilización del procedimiento está prohibida sin el consentimiento del titular de la patente» [L:2015:24 art. 61] «A los actos realizados en un ámbito privado y con fines no comerciales.» «A los actos realizados con fines experimentales que se refieran al objeto de la invención patentada.» «después de que ese producto haya sido puesto en el
    comercio en el Espacio Económico Europeo por el titular de la patente o con su consentimiento a menos que existan motivos legítimos» [L:2015:24 art. 63] «quienes de buena fe y con anterioridad a la fecha de prioridad de la patente hubiesen venido explotando en España» «en la medida adecuada para atender a las necesidades razonables de su empresa» [L:2015:24 art. 60] «medios para la puesta en práctica de la invención patentada relativos a un elemento esencial de la misma a personas no habilitadas para explotarla» «a no ser que el tercero incite a la persona a la que realiza la entrega a cometer actos prohibidos» [L:2015:24 art. 61] «A la preparación de medicamentos realizada en las farmacias extemporáneamente y por unidad en ejecución de una receta médica» [L:2015:24 art. 78] «frente a quienes exploten los objetos que hayan sido introducidos en el comercio por personas que le hayan indemnizado en forma adecuada» -/
def Act.forbidden : Act → Bool
  | .commercialUseOfProduct | .productOfProcess => true
  | .supplyOfMeans knows common incites => knows && (!common || incites)
  | .processUse k => k
  | .resaleOfMarketedGoods r => r
  | .privateNonCommercial | .experimentOnInvention | .trialsForMedicineApproval | .earlierUser | .pharmacyPreparation | .goodsAlreadyPaidFor => false

/-- One who holds a later patent that needs an earlier one of another cannot use his own without leave or a compulsory licence; nor may the earlier holder use the later. [L:2015:24 art. 65] «ni el titular de la patente posterior podrá explotar ninguna de las dos patentes durante la vigencia de la patente anterior, a no ser que cuente con el consentimiento del titular de la misma o haya tenido una licencia obligatoria» -/
def laterHolderMayUse (needsEarlierPatent earlierInForce consentOrCompulsoryLicence : Bool) : Bool := !needsEarlierPatent || !earlierInForce || consentOrCompulsoryLicence

/-- Between publication of the application (or notice of it to the user) and the grant there is only reasonable compensation. [L:2015:24 art. 67] «el derecho a exigir una indemnización, razonable y adecuada a las circunstancias» «aun antes de la publicación de la solicitud frente a la persona a quien se hubiera notificado la presentación y el contenido de ésta» «cuando hubiera sido o se considere retirada, o cuando hubiere sido denegada o revocada» -/
def provisionalCompensation (applicationPublishedOrNotified withdrawnRefusedOrRevoked : Bool) : Bool := applicationPublishedOrNotified && !withdrawnRefusedOrRevoked

/-! ## Contracts -/

/-- Transfers and licences between living persons need writing to be valid, and the register to work against third persons in good faith. [L:2015:24 art. 82] «Los actos a que se refiere el apartado anterior, cuando se realicen entre vivos, deberán constar por escrito para que sean válidos.» [L:2015:24 art. 79] «sólo surtirán efectos frente a terceros de buena fe desde que hubieren sido inscritos en el Registro de Patentes» -/
def contractValid (written : Bool) : Bool := written
def worksAgainst (written registered thirdPersonInGoodFaith : Bool) : Bool := written && (registered || !thirdPersonInGoodFaith)

/-- Licence; `none` or `false` where the contract is silent. -/
structure Licence where
  agreedExclusive : Bool
  licensorReservedUse : Bool
  sublicensingAgreed : Bool
  /-- Limits agreed; without them the licence is for every use, the whole country and the whole term. -/
  limited : Bool
  knowHowExcluded : Bool
  exclusiveMayNotSue : Bool
  deriving DecidableEq, Repr

/-- [L:2015:24 art. 83] «Los titulares de licencias contractuales no podrán cederlas a terceros, ni conceder sublicencias, a no ser que se hubiere convenido lo contrario.» «Salvo pacto en contrario, el titular de una licencia contractual tendrá derecho a realizar todos los actos que integran la explotación de la invención patentada, en todas sus aplicaciones, en todo el territorio nacional y durante toda la duración de la patente.» «Se presumirá que la licencia no es exclusiva y que el licenciante podrá conceder otras licencias y explotar por sí mismo la invención.» «el licenciante sólo podrá explotar la
    invención si en el contrato se hubiera reservado expresamente ese derecho» -/
def Licence.licensorMayUse (l : Licence) : Bool := !l.agreedExclusive || l.licensorReservedUse
def Licence.licensorMayLicenseOthers (l : Licence) : Bool := !l.agreedExclusive
def Licence.mayPassOn (l : Licence) : Bool := l.sublicensingAgreed
def Licence.wholeTermAndCountry (l : Licence) : Bool := !l.limited
/-- [L:2015:24 art. 84] «Salvo pacto en contrario, quien transmita una solicitud de patente o una patente o conceda una licencia sobre las mismas, está obligado a poner a disposición del adquirente o del licenciatario los conocimientos técnicos que posea y que resulten necesarios» -/
def Licence.knowHowOwed (l : Licence) : Bool := !l.knowHowExcluded
/-- First day on which the licensee may sue infringers in his own name, `none` if he must first ask. The exclusive licensee at once unless agreed otherwise (urgent interim measures can be asked for before the three months are over); others after a formal demand to the holder that is refused or left three months. [L:2015:24 art. 117] «Salvo pacto en contrario, el titular de una licencia exclusiva podrá ejercitar en su propio nombre todas las acciones» «Si el titular se negara o no ejercitara la oportuna acción dentro de un plazo de tres meses, podrá el licenciatario entablarla en su propio nombre» -/
def Licence.maySueFrom (l : Licence) (today : Date) (demanded : Option Date) (holderRefused : Option Date) : Option Date :=
  if l.agreedExclusive && !l.exclusiveMayNotSue then some today
  else match holderRefused, demanded with
    | some r, _ => some r
    | none, some d => some ((civilExpiry d (.months 3)).addDays 1)
    | none, none => none

theorem silent_licence :
    let l : Licence := ⟨false, false, false, false, false, false⟩
    l.licensorMayUse = true ∧ l.mayPassOn = false ∧ l.wholeTermAndCountry = true ∧ l.knowHowOwed = true ∧ l.maySueFrom ⟨2026, 9, 1⟩ (some ⟨2026, 9, 1⟩) none = some ⟨2026, 12, 2⟩ := by decide

/-- Seller and licensor answer to injured third persons, jointly with the buyer or licensee, for defects inherent in the invention. [L:2015:24 art. 86] «responderá solidariamente con el adquirente o con el licenciatario de las indemnizaciones a que hubiere lugar como consecuencia de los daños y perjuicios ocasionados a terceras personas por defectos inherentes a la invención» -/
def licensorAnswersToThirdPersons (defectInherentInInvention : Bool) : Bool := defectInherentInInvention

/-- Licences of right: the holder offers simple licences to everybody, not while an exclusive licence is registered or applied for; one who gives notice may use the invention a month after he receives it back from the office, and the office fixes the payment if they do not agree. [L:2015:24 art. 87] «un ofrecimiento público de licencias contractuales no exclusivas» [L:2015:24 art. 88] «No podrá hacerse el ofrecimiento de licencias de pleno derecho cuando figure inscrita en el Registro de Patentes una licencia exclusiva o cuando hubiere sido presentada una solicitud de inscripción de una licencia de esa clase.» [L:2015:24 art. 89] «en el plazo de un mes contado desde la recepción de la notificación» -/
def offerOfRightPossible (exclusiveLicenceInRegisterOrAppliedFor : Bool) : Bool := !exclusiveLicenceInRegisterOrAppliedFor
def licenceOfRightFrom (noticeReceived : Date) : Date := civilExpiry noticeReceived (.months 1)

/-- Liability of one who sold for a price, or licensed, and had no right. Bad faith is presumed if he hid reports or decisions on patentability that he knew; it can be excluded by contract only in good faith. Claims within six months of the final decision. [L:2015:24 art. 85] «responderá, salvo pacto en contrario, si posteriormente se declarara que carecía de la titularidad» «El transmitente o licenciante responderá siempre, cuando hubiere actuado de mala fe. La mala fe se presume, salvo prueba en contrario, cuando no hubiere dado a conocer al otro contratante» «prescribirán a los seis meses, contados desde la fecha de la resolución definitiva o de la sentencia firme que les sirva de fundamento» Nullity, refusal or withdrawal
    is another matter: the contract then follows art. 104.3, see `royaltiesPaidBeforeNullityReturned`; only a greater liability can be agreed: «se aplicará en todo caso lo dispuesto en el artículo 104.3, a no ser que se hubiera pactado una responsabilidad mayor para el transmitente o el licenciante» -/
def sellerAnswers (forPriceOrLicence lackedRight excluded badFaith hidReports contraryProved : Bool) : Bool := forPriceOrLicence && lackedRight && (!excluded || badFaith || (hidReports && !contraryProved))
def claimOnTitleUntil (finalDecision : Date) : Date := civilExpiry finalDecision (.months 6)

/-- Co-owners without an agreement: each may use the invention after telling the others, and sell his share, on which they have pre-emption; a licence needs all, or the court. [L:2015:24 art. 80] «Explotar la invención previa notificación a los demás cotitulares.» «deberá ser otorgada conjuntamente por todos los partícipes, a no ser que el órgano jurisdiccional por razones de equidad» «El plazo para el ejercicio del derecho de tanteo será de dos meses, contados a partir desde el envío de la notificación, y el del retracto, de un mes a partir de la inscripción de la cesión en el Registro de Patentes.» -/
def coOwnerMayLicense (allAgree courtLeave : Bool) : Bool := allAgree || courtLeave
def preemptionUntil (notificationSent : Date) : Date := civilExpiry notificationSent (.months 2)

/-! ## Infringement -/

/-- Whether an infringer owes damages. Makers, importers and users of the process always; others only with knowledge or fault, and knowledge is taken for given after a warning that identifies the patent and demands to stop. [L:2015:24 art. 72] «Quien, sin consentimiento del titular de la patente, fabrique, importe objetos protegidos por ella o utilice el procedimiento patentado, estará obligado en todo caso a responder de los daños y perjuicios causados.» «sólo estarán obligados a indemnizar los daños y perjuicios causados si hubieren actuado a sabiendas o mediando culpa o negligencia» «se entenderá que el infractor ha actuado a sabiendas si hubiera sido advertido por el titular de la patente» -/
def owesDamages (makerImporterOrProcessUser warned knewOrAtFault : Bool) : Bool := makerImporterOrProcessUser || warned || knewOrAtFault

/-- A shopkeeper who innocently sells infringing goods pays nothing until he is warned. -/
theorem innocent_dealer : owesDamages false false false = false ∧ owesDamages false true false = true ∧ owesDamages true false false = true := by decide

/-- Measures of the loss, at the choice of the holder. [L:2015:24 art. 74] «a elección del perjudicado» «los beneficios que el titular habría obtenido previsiblemente de la explotación de la invención patentada si no hubiera existido la competencia del infractor o alternativamente, los beneficios que este último haya obtenido de la explotación del invento patentado» «Una cantidad a tanto alzado que al menos comprenda la cantidad que el infractor hubiera debido pagar al titular de la patente por la concesión de una licencia» If he does not work the patent as he must, the lost gain is the licence fee: «la ganancia dejada de obtener se fijará de acuerdo con lo establecido en el párrafo b) del apartado anterior» [L:2015:24 art. 71]
    «La indemnización de los daños y perjuicios sufridos.» `none`: the text fixes only the gain that he failed to make, and does not say whether he may still choose the infringer's profits. Moral damage and the cost of inquiry come besides. -/
inductive Measure where
  | holdersLostProfit | infringersProfit | licenceFee
  deriving DecidableEq, Repr
def measureAllowed (m : Measure) (holderWorksPatentAsHeMust : Bool) : Option Bool :=
  if holderWorksPatentAsHeMust then some true
  else match m with | .licenceFee => some true | .holdersLostProfit => some false | .infringersProfit => none

/-- Last day to sue. [L:2015:24 art. 78] «prescriben a los cinco años, contados desde el momento en que pudieron ejercitarse» -/
def claimUntil (couldAct : Date) : Date := civilExpiry couldAct (.years 5)

/-- The patent must be worked within four years of filing or three of the grant, whichever ends later; then anyone may ask for a compulsory licence if there is no legitimate excuse, or if working stopped for more than a year. [L:2015:24 art. 90] «dentro del plazo de cuatro años desde la fecha de presentación de la solicitud de patente, o de tres años desde la fecha en que se publique su concesión en el «Boletín Oficial de la Propiedad Industrial», aplicándose automáticamente el plazo que expire más tarde» [L:2015:24 art. 92] «salvo excusas legítimas, no se ha iniciado la explotación de la patente o cuando tal explotación, una vez transcurrido dicho plazo, haya sido interrumpida durante más de un año» -/
def workingDueBy (filed grantPublished : Date) : Date :=
  let a := civilExpiry filed (.years 4); let b := civilExpiry grantPublished (.years 3); if a ≤ b then b else a

theorem working_example : workingDueBy ⟨2020, 1, 10⟩ ⟨2022, 6, 1⟩ = ⟨2025, 6, 1⟩ := by decide

/-- Nullity reaches back to the beginning; contracts performed before stand, but equity may give money back. Bad faith of the holder gives damages. [L:2015:24 art. 104] «La declaración de nulidad implica que la patente no fue nunca válida» «A los contratos concluidos antes de la declaración de nulidad, en la medida en que hubieran sido ejecutados con anterioridad a la misma. Esto no obstante, por razones de equidad y en la medida que lo justifiquen las circunstancias, será posible reclamar la restitución de sumas pagadas en virtud del contrato.» Grounds: [L:2015:24 art. 102] «no concurre, respecto del objeto de la patente, alguno de los requisitos de patentabilidad» «no describa la invención de forma suficientemente clara y completa» -/
def royaltiesPaidBeforeNullityReturned (equityRequires : Finding) : Option Bool := equityRequires.decide true false

/-- Anybody can bring the action for nullity (only the one entitled if the ground is that the holder had no right), as long as the patent lives and five years after its lapse. [L:2015:24 art. 103] «Será pública la acción para impugnar la validez de la patente.» «durante toda la vida legal de la patente y durante los cinco años siguientes a la caducidad de ésta» -/
def nullityActionUntil (lapsed : Date) : Date := civilExpiry lapsed (.years 5)

/-- Lapse frees the invention from the day of its cause. [L:2015:24 art. 108] «la caducidad de una patente incorpora el objeto patentado al dominio público desde el momento en que se produjeron los hechos u omisiones que dieron lugar a ella, salvo en la parte en que ese mismo objeto estuviere amparado por otra patente anterior y vigente» For an unpaid yearly fee that day is the beginning of the year for which it was not paid, but lapse does not come before six months of delay: «se entiende que la omisión que da lugar a la caducidad se produce al comienzo del año de la vida de la patente para el cual no hubiere sido abonada la anualidad» «Por falta de pago en tiempo oportuno de una anualidad y, en su caso, de la sobretasa correspondiente.» -/
def free (lapsed coveredByOtherPatent : Bool) : Bool := lapsed && !coveredByOtherPatent

end SpanishLaw.Business.Patents
