import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Industrial designs

Ley 20/2003: what can be registered as a design (*diseño*), who has the right, duration, scope and exceptions, licences, infringement. Designs not registered are protected by European law, which is not here, and by copyright if they are works of art.

COVERS L:2003:20 1, 5-16, 43-50, 53-62, 65
COVERS L:2003:20 da-10, dt-3
LEFT OUT L:2003:20 13, 65: who may invoke each ground
LEFT OUT L:2003:20 61: urgent measures before the three months are over; mutual notice; joining the action
LEFT OUT L:2003:20 14, 16: joint designers; designers working apart; co-owner entered by claim
LEFT OUT L:2003:20 32: publication put off for up to thirty months
LEFT OUT L:2003:20 48: foreign ships and aircraft
LEFT OUT L:2003:20 51, 52: limits by other acts, actions in general
LEFT OUT L:2003:20 53: destruction of goods, intermediaries
LEFT OUT L:2003:20 59: register
-/

namespace SpanishLaw.Business.Designs

open SpanishLaw.Core

/-- The appearance of a product or part of it. Programs are no products. [L:2003:20 art. 1] «la apariencia de la totalidad o de una parte de un producto» «con exclusión de los programas informáticos» [L:2003:20 art. 11] «dictadas exclusivamente por su función técnica» «hayan de ser necesariamente reproducidas en su forma y dimensiones exactas para permitir que el producto al que se aplique o incorpore el diseño pueda ser conectado mecánicamente a otro producto» [L:2003:20 art. 8] «una vez incorporado al producto complejo, sigue siendo visible durante la utilización normal de éste» [L:2003:20 art. 11] «No obstante lo dispuesto en el apartado anterior los derechos derivados del registro se reconocerán sobre los diseños que permitan el ensamble o la conexión múltiple de productos intercambiables dentro de un sistema modular» -/
structure Design where
  /-- No identical design, or one that differs only in irrelevant details, was available to the public before. -/
  isNew : Finding
  /-- It makes a different overall impression on the informed user. -/
  singular : Finding
  /-- All its features are dictated only by the technical function, or by the need to fit another product mechanically. Features that let parts of a modular system be joined do not count here. If only some features are of this kind, the rest stays protected. -/
  onlyTechnicalFunction : Bool
  /-- A part of a complex product that can be seen in normal use; `none`: no such part. -/
  partVisibleInUse : Option Bool
  /-- Against public order or good morals. -/
  againstPublicOrder : Finding
  /-- Uses an official emblem, or an earlier mark or protected work of another, without leave, or meets an earlier application published later. -/
  againstEarlierRight : Bool
  deriving DecidableEq, Repr

/-- [L:2003:20 art. 5] «Podrán registrarse los diseños que sean nuevos y posean carácter singular.» [L:2003:20 art. 6] «cuando ningún otro diseño idéntico haya sido hecho accesible al público antes de la fecha de presentación de la solicitud de registro» [L:2003:20 art. 7] «cuando la impresión general que produzca en el usuario informado difiera de la impresión general producida en dicho usuario por cualquier otro diseño» [L:2003:20 art. 12] «No se registrarán los diseños contrarios al orden público o a las buenas costumbres.» [L:2003:20 art. 13] «El diseño suponga un uso no autorizado de una obra protegida en España por un derecho de propiedad intelectual.» «incorpore una marca u otro signo distintivo anteriormente protegido en España» -/
def Design.protectable (d : Design) : Option Bool :=
  if d.onlyTechnicalFunction || d.partVisibleInUse = some false || d.isNew = .denied || d.singular = .denied || d.againstPublicOrder = .established || d.againstEarlierRight then some false
  else if d.isNew = .established ∧ d.singular = .established ∧ d.againstPublicOrder = .denied then some true else none

/-- A part under the bonnet cannot be protected. -/
theorem hidden_part : Design.protectable ⟨.established, .established, false, some false, .denied, false⟩ = some false := by decide

/-- Whether a disclosure counts against the applicant. His own within the twelve months before does not, nor one by abuse in that time, nor one in confidence, nor one that the trade in the Union could not reasonably know of (`couldBecomeKnown`). [L:2003:20 art. 10] «Por el autor, su causahabiente, o un tercero como consecuencia de la información facilitada o de los actos realizados por el autor o su causahabiente» «Durante el período de doce meses que preceda a la fecha de presentación de la solicitud» [L:2003:20 art. 9] «salvo que estos hechos, razonablemente, no hayan podido llegar a ser conocidos en el curso normal de los negocios por los círculos especializados del sector de que se trate que operen en la Unión Europea» «bajo condiciones tácitas o expresas de confidencialidad» -/
def disclosureHarms (disclosed filed : Date) (fromAuthorOrAbuse confidential couldBecomeKnown : Bool) : Bool :=
  !confidential && couldBecomeKnown && decide (disclosed < filed) && !(fromAuthorOrAbuse && decide (filed ≤ civilExpiry disclosed (.years 1)))

/-- The designer has a year to test the market, the inventor of a patent has none. -/
theorem year_of_grace : disclosureHarms ⟨2025, 9, 1⟩ ⟨2026, 9, 1⟩ true false true = false ∧ disclosureHarms ⟨2025, 9, 1⟩ ⟨2026, 9, 2⟩ true false true = true := by decide

/-- Who has the right to register. [L:2003:20 art. 14] «El derecho a registrar el diseño pertenece al autor o a su causahabiente.» [L:2003:20 art. 15] «Cuando el diseño haya sido desarrollado por un empleado en ejecución de sus funciones o siguiendo las instrucciones del empresario o empleador, o por encargo en el marco de una relación de servicios, el derecho a registrar el diseño corresponderá al empresario o a la parte contractual que haya encargado la realización del diseño, salvo que en el contrato se disponga otra cosa.» -/
def principalHasRight (employeeInFunctions commissionedUnderServices agreedOtherwise : Bool) : Bool := (employeeInFunctions || commissionedUnderServices) && !agreedOtherwise

/-- A trap: for a commissioned design the silent contract gives the registration to the client, while the copyright in the same drawing, if it is creative enough to be a work of art, stays with the designer, and both protections add up ([L:2003:20 art. da-10] «será independiente, acumulable y compatible con la que pueda derivarse de la propiedad intelectual», [RDLEG:1996:1 art. 43] «quedando limitada la cesión al derecho o derechos cedidos»). The contract should name both. -/
theorem commissioned_design : principalHasRight false true false = true ∧ principalHasRight false true true = false := by decide

/-- Last day for the one entitled to claim a design registered by another; `none`: no limit, since he acted in bad faith. [L:2003:20 art. 16] «antes de que transcurran tres años contados desde la fecha de publicación del registro del diseño» «Este plazo no será aplicable cuando la persona no legitimada haya actuado de mala fe al solicitar el registro o al adquirir los derechos reivindicados.» -/
def vindicationUntil (registrationPublished : Date) (badFaith : Bool) : Option Date := if badFaith then none else some (civilExpiry registrationPublished (.years 3))

/-- Last day after `renewals` renewals: five years each, twenty-five at most, from the filing. [L:2003:20 art. 43] «por cinco años contados desde la fecha de presentación de la solicitud de registro, y podrá renovarse por uno o más períodos sucesivos de cinco años hasta un máximo de 25 años computados desde dicha fecha» Renewal is asked as for marks, within the last six months, or in the six after with a surcharge: [L:2003:20 art. 44] «con la obligación de abonar, de forma simultánea, un recargo del 25 por ciento de la cuota si el ingreso tiene lugar durante los tres primeros meses, y de un 50 por ciento si se efectúa dentro de los tres siguientes» -/
def expires (filed : Date) (renewals : Nat) : Date := civilExpiry filed (.years (min 25 (5 * (renewals + 1))))

theorem never_longer_than_25 (d : Date) (n : Nat) (h : 4 ≤ n) : expires d n = civilExpiry d (.years 25) := by
  unfold expires; rw [show min 25 (5 * (n + 1)) = 25 by omega]
theorem term_example : expires ⟨2020, 3, 3⟩ 0 = ⟨2025, 3, 3⟩ ∧ expires ⟨2020, 3, 3⟩ 9 = ⟨2045, 3, 3⟩ := by decide

inductive Use where
  /-- Making, offering, selling, importing, exporting, using or storing for these ends. -/
  | commercial
  | privateNonCommercial | experiment
  /-- For illustration or teaching, honest, harmless to the holder, with the source. -/
  | teaching
  /-- Of goods marketed in the European Economic Area by the holder or with his consent. -/
  | resale
  /-- By one who in good faith began or seriously prepared the use in Spain before the filing, with a design that is no copy, in the same form and for the same purpose; he can give no licences, and the right passes on only with the firm. -/
  | earlierUser
  /-- Use of a part of a complex product, on whose look the design depends, to repair it to its original look: bumpers, headlamps. `directiveChangesIncorporated`: Spain has incorporated the later changes of the directive on designs, on which this freedom ends or changes. -/
  | repairOfComplexProduct (directiveChangesIncorporated : Bool)
  deriving DecidableEq, Repr

/-- Whether the holder can forbid it. It covers any design that does not make a different overall impression. [L:2003:20 art. 45] «el derecho exclusivo a utilizarlo y a prohibir su utilización por terceros sin su consentimiento» [L:2003:20 art. 47] «se extenderá a cualquier diseño que no produzca en el usuario informado una impresión general diferente» [L:2003:20 art. 48] «Los actos realizados en un ámbito privado y con fines no comerciales.» «Los actos realizados con fines experimentales.» [L:2003:20 art. 49] «haya sido puesto en el comercio en el Espacio Económico Europeo por el titular del diseño registrado o con su consentimiento»
    [L:2003:20 art. 50] «demuestren que han comenzado a explotar de buena fe en España un diseño que esté comprendido en el ámbito de protección del registrado y no sea copia del mismo» [L:2003:20 art. 46] «produce sus efectos desde la fecha de su publicación. No obstante, la solicitud de registro del diseño confiere a su titular una protección provisional» [L:2003:20 art. dt-3] «No obstante, y en tanto no se incorporen al ordenamiento interno español las modificaciones de la Directiva 98/71/CE» «no podrán ser ejercitados para impedir la utilización de diseños de componentes de un producto complejo» «permitir la reparación del producto complejo para restituir su apariencia original» -/
def Use.forbidden (u : Use) (differentImpression : Finding) (registrationPublished : Bool) : Option Bool :=
  if !registrationPublished then some false
  else match u with
    | .commercial => differentImpression.decide false true
    | .repairOfComplexProduct true => none
    | _ => some false

/-- As long as the changes of the directive are not incorporated, a registered design does not stop the sale of spare parts for repair, though the part is new, visible and registered. -/
theorem spare_parts_free (f : Finding) (p : Bool) : (Use.repairOfComplexProduct false).forbidden f p = some false := by cases p <;> simp [Use.forbidden]

/-- Before the publication of the registration only reasonable compensation, from one who had been formally told of the application, and to be claimed after the publication. [L:2003:20 art. 46] «se le hubiere notificado fehacientemente la presentación de la solicitud y el contenido de ésta» «La protección provisional sólo podrá reclamarse después de la publicación del registro» «cuando la solicitud haya sido retirada o denegada, o el registro del diseño haya sido cancelado» -/
def provisionalCompensation (userNotified registrationPublished withdrawnRefusedOrCancelled : Bool) : Bool := userNotified && registrationPublished && !withdrawnRefusedOrCancelled

/-- Licence and transfer. Writing is needed for validity; a silent licence is simple, for the whole term, country and use, and cannot be passed on. [L:2003:20 art. 59] «cuando se realicen inter vivos deberán constar por escrito para que sean válidos, y sólo podrán oponerse frente a terceros de buena fe una vez inscritos en el Registro de Diseños» [L:2003:20 art. 60] «Se entenderá, salvo pacto en contrario, que la licencia no es exclusiva» «el otorgante de la licencia sólo podrá explotar el diseño si en el contrato se hubiere reservado expresamente ese derecho» «Salvo pacto en contrario, el titular de una licencia tendrá derecho a explotar el diseño durante toda la duración del registro, incluidas las
    renovaciones, en todo el territorio español y para todas sus aplicaciones.» «no podrá cederla a terceros ni conceder sublicencias, a no ser que se hubiere convenido lo contrario» -/
structure Licence where
  written : Bool
  agreedExclusive : Bool
  licensorReservedUse : Bool
  sublicensingAgreed : Bool
  deriving DecidableEq, Repr
def Licence.valid (l : Licence) : Bool := l.written
def Licence.licensorMayUse (l : Licence) : Bool := !l.agreedExclusive || l.licensorReservedUse
def Licence.mayPassOn (l : Licence) : Bool := l.sublicensingAgreed
def Licence.licensorMayLicenseOthers (l : Licence) : Bool := !l.agreedExclusive

/-- First day on which a licensee may sue infringers in his own name if the contract says nothing; `none`: not yet. He needs the express leave of the holder; the exclusive licensee can also call on the holder formally and sue when he refuses or does nothing for three months. [L:2003:20 art. 61] «Salvo que el contrato de licencia disponga otra cosa, el titular de la licencia sólo podrá ejercitar en su propio nombre las acciones que se reconocen al titular del diseño frente a terceros con autorización expresa de dicho titular» «Si el titular del diseño se negare o no ejercitase la oportuna acción dentro del plazo de tres meses, podrá el titular de la licencia exclusiva entablarla en su propio nombre» -/
def Licence.maySueFrom (l : Licence) (today : Date) (expressLeave : Bool) (demanded refused : Option Date) : Option Date :=
  if expressLeave then some today
  else if !l.agreedExclusive then none
  else match refused, demanded with
    | some r, _ => some r
    | none, some d => some ((civilExpiry d (.months 3)).addDays 1)
    | none, none => none

/-- The simple licensee of a design, unlike that of a patent, gains nothing by a formal demand. -/
theorem simple_licensee_cannot_sue (w r s : Bool) (t : Date) (d f : Option Date) : (Licence.mk w false r s).maySueFrom t false d f = none := by simp [Licence.maySueFrom]

/-- One who sold for a price, or licensed, without having the right answers, unless excluded; an exclusion in bad faith is void. Claims within six months of the final decision. If the registration is annulled or cancelled, performed contracts stand, but equity may give money back, see art. 68.2. [L:2003:20 art. 62] «responderá, salvo pacto en contrario, si posteriormente se declarara que carecía de la titularidad» «Será nulo todo pacto de exclusión o limitación de responsabilidad si el transmitente u otorgante hubiese actuado de mala fe.» «a no ser que se hubiere pactado una responsabilidad mayor» «prescribirán a los seis meses contados desde la fecha de la resolución definitiva o de la sentencia firme que les sirva de fundamento» -/
def answersForTitle (forPriceOrLicence lackedRight excludedByContract badFaith : Bool) : Bool := forPriceOrLicence && lackedRight && (badFaith || !excludedByContract)
def claimOnTitleUntil (finalDecision : Date) : Date := civilExpiry finalDecision (.months 6)

/-- Co-owners who agreed nothing: each may use the design after telling the others; a licence needs the majority of the Civil Code; a share sold gives the others a month. [L:2003:20 art. 58] «Explotar por sí mismo el diseño, previa notificación a los demás cotitulares.» «requerirá el acuerdo de la mayoría de los partícipes» «en el plazo de un mes a contar desde la notificación» -/
def coOwnersMayLicense (majorityAgrees : Bool) : Bool := majorityAgrees

/-- The action for nullity: while the registration lives and five years after it. [L:2003:20 art. 65] «durante la vigencia del registro y durante los cinco años siguientes a su caducidad o extinción» -/
def nullityActionUntil (lapsed : Date) : Date := civilExpiry lapsed (.years 5)

theorem oral_licence_void (a b c : Bool) : (Licence.mk false a b c).valid = false := rfl

/-- Who owes damages. [L:2003:20 art. 54] «Quienes sin consentimiento del titular del derecho fabriquen o importen objetos que incorporen un diseño comprendido dentro del ámbito de protección del registrado, así como los responsables de la primera comercialización de éstos, estarán obligados, en todo caso, a responder de los daños y perjuicios causados.» A warning counts if it is formal, names the design and demands to stop: «si hubieran sido advertidos fehacientemente por el titular del mismo» «o cuando en su actuación hubiere mediado culpa o negligencia» -/
def owesDamages (makerImporterOrFirstMarketer warned atFault : Bool) : Bool := makerImporterOrFirstMarketer || warned || atFault

/-- At least 1 % of the turnover with the goods, more if proved. [L:2003:20 art. 55] «en todo caso y sin necesidad de prueba adicional alguna, derecho a percibir en concepto de indemnización de daños y perjuicios el uno por ciento de la cifra de negocios realizada por el infractor con los productos que incorporen el diseño protegido» [L:2003:20 art. 53] «La indemnización de los daños y perjuicios sufridos.» After a judgment to stop at least 600 euros a day: [L:2003:20 art. 55] «no inferior a 600 euros por día transcurrido hasta que se produzca la cesación efectiva de la infracción» -/
def damages (turnover provedLoss : NatCents) : NatCents := max (turnover / 100) provedLoss
def penaltyAtLeast (days : Nat) : NatCents := days * euros 600

theorem damages_example : damages (euros 80000) (euros 500) = euros 800 ∧ penaltyAtLeast 10 = euros 6000 := by decide

/-- Goods bought in good faith for personal use are left alone. [L:2003:20 art. 53] «Lo dispuesto en el apartado anterior no se aplicará a los objetos adquiridos de buena fe para uso personal.» Nor goods sold by one who has paid adequate damages: [L:2003:20 art. 56] «por personas que le hayan indemnizado en forma adecuada los daños y perjuicios causados» -/
def goodsCanBeReached (goodFaithPersonalUse sellerHasPaid : Bool) : Bool := !goodFaithPersonalUse && !sellerHasPaid

/-- Limitation. [L:2003:20 art. 57] «prescriben a los cinco años contados desde el día en que pudieron ejercitarse» «solamente podrá exigirse en relación con los actos de infracción realizados durante los cinco años anteriores a la fecha en que se ejercite la correspondiente acción» -/
def claimUntil (couldAct : Date) : Date := civilExpiry couldAct (.years 5)
def actCounts (act claimed : Date) : Bool := decide (act ≤ claimed) && decide (claimed ≤ civilExpiry act (.years 5))

end SpanishLaw.Business.Designs
