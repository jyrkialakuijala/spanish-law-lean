import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Trade marks and trade names

Ley 17/2001: signs that can be registered, earlier rights, duration and renewal, rights and their limits, use, licences and transfer, infringement and damages, nullity and lapse. Trade names (*nombres comerciales*) follow the same rules. The European Union mark has its own regulation.

COVERS L:2001:17 2, 4-10, 31-32, 34, 36-39, 41-48, 51-52, 54, 57, 60, 87-88
COVERS L:2001:17 41-bis
LEFT OUT L:2001:17 41-bis: later marks of the European Union
LEFT OUT L:2001:17 2: licences after a change of owner by judgment
LEFT OUT L:2001:17 3: who can register
LEFT OUT L:2001:17 51, 52: nullity for a part of the goods; one attack with all earlier rights
LEFT OUT L:2001:17 55: marks seized, mortgaged or in dispute, which do not lapse at once for want of renewal
LEFT OUT L:2001:17 6: marks not registered but well known; age claimed for a European mark
LEFT OUT L:2001:17 34: packaging, goods in transit, removal of marks
LEFT OUT L:2001:17 35, 40: dictionaries; civil and criminal actions in general
LEFT OUT L:2001:17 38: refused applications
LEFT OUT L:2001:17 41: destruction of goods, intermediaries
LEFT OUT L:2001:17 46: action by one co-owner; mortgage; order of entries
LEFT OUT L:2001:17 60: judgments already enforced
LEFT OUT L:2001:17 87: other rules for trade names
-/

namespace SpanishLaw.Business.TradeMarks

open SpanishLaw.Core

/-! ## Registration -/

/-- A sign. -/
structure Sign where
  /-- Fit to distinguish goods or services of one firm and to be shown clearly in the register. -/
  distinguishesAndRepresentable : Finding
  /-- Only describes kind, quality, use, value, origin, or is usual in the trade, or has no distinctive character. -/
  descriptiveUsualOrNotDistinctive : Finding
  /-- It became distinctive by use before the registration was granted. -/
  distinctiveThroughUse : Bool
  /-- Consists only of a form or other feature given by the nature of the goods, by a technical result, or giving them substantial value. -/
  functionalForm : Finding
  /-- Against the law, public order or good morals, or misleading to the public. -/
  unlawfulOrMisleading : Finding
  /-- Protected designation of origin, traditional term or speciality, plant variety, or official emblem used without authorization. -/
  protectedNameOrEmblem : Bool
  deriving DecidableEq, Repr

/-- Absolute bars. [L:2001:17 art. 4] «especialmente las palabras, incluidos los nombres de personas, los dibujos, las letras, las cifras, los colores, la forma del producto o de su embalaje, o los sonidos» [L:2001:17 art. 5] «Los que carezcan de carácter distintivo.» «Los que puedan inducir al público a error, por ejemplo, sobre la naturaleza, la calidad o el origen geográfico del producto o servicio.» «No se denegará el registro de una marca de conformidad con lo dispuesto en el apartado 1, letras b), c) o d), si, antes de la fecha de concesión del registro, debido al uso que se ha hecho de la misma, hubiese adquirido un carácter distintivo.» «a menos que medie la debida autorización» «salvo que su registro sea autorizado por la autoridad competente» -/
def Sign.registrable (s : Sign) : Option Bool :=
  let descriptive := if s.distinctiveThroughUse then Finding.denied else s.descriptiveUsualOrNotDistinctive
  if s.distinguishesAndRepresentable = .denied ∨ descriptive = .established ∨ s.functionalForm = .established ∨ s.unlawfulOrMisleading = .established ∨ s.protectedNameOrEmblem then some false
  else if s.distinguishesAndRepresentable = .established ∧ descriptive = .denied ∧ s.functionalForm = .denied ∧ s.unlawfulOrMisleading = .denied then some true else none

/-- Use cures a descriptive word, not a functional form. -/
theorem use_cures_description_only :
    Sign.registrable ⟨.established, .established, true, .denied, .denied, false⟩ = some true ∧ Sign.registrable ⟨.established, .denied, true, .established, .denied, false⟩ = some false := by decide

inductive Likeness where
  | identical | similar | different
  deriving DecidableEq, Repr

/-- Conflict of a sign with an earlier mark or trade name, or of a later use with a registered mark: the same three cases.
    [L:2001:17 art. 6] «Que sean idénticos a una marca anterior que designe productos o servicios idénticos.» «exista un riesgo de confusión en el público; el riesgo de confusión incluye el riesgo de asociación con la marca anterior» [L:2001:17 art. 7] «Que sean idénticos a un nombre comercial anterior que designe actividades idénticas a los productos o servicios para los que se solicita la marca.» [L:2001:17 art. 8] «con independencia de que los productos o servicios para los cuales se haga la solicitud sean idénticos o sean o no similares» «realizado sin justa causa, se pudiera obtener una ventaja desleal del carácter distintivo o del renombre de
    la marca anterior, o dicho uso pudiera ser perjudicial para dicho carácter distintivo o dicho renombre» [L:2001:17 art. 34] «El signo sea idéntico a la marca y se utilice para productos o servicios idénticos a aquellos para los que la marca esté registrada.» «Sin perjuicio de los derechos adquiridos por los titulares antes de la fecha de presentación de la solicitud de registro» -/
def conflict (signs goods : Likeness) (confusion : Finding) (renowned : Bool) (unfairAdvantageOrHarm : Finding) : Option Bool :=
  if signs = .different then some false
  else if signs = .identical ∧ goods = .identical then some true
  else
    let a : Finding := if goods = .different then .denied else confusion
    let b : Finding := if renowned then unfairAdvantageOrHarm else .denied
    if a = .established ∨ b = .established then some true else if a = .denied ∧ b = .denied then some false else none

/-- The same sign for quite different goods is free, unless the mark is renowned. Double identity needs no confusion. -/
theorem conflict_examples :
    conflict .identical .different .established false .established = some false ∧ conflict .identical .different .denied true .established = some true ∧ conflict .identical .identical .denied false .denied = some true := by decide

/-- Rights of others that also bar registration without their leave: name or image of a person, a work protected by copyright, a company name used or known in the whole country. [L:2001:17 art. 9] «El nombre civil o la imagen que identifique a una persona distinta del solicitante de la marca.» «Los signos que reproduzcan, imiten o transformen creaciones protegidas por un derecho de autor o por otro derecho de propiedad industrial distinto de los contemplados en los artículos 6 y 7.» «el titular de esos signos habrá de probar el uso o conocimiento notorio de dichos signos en el conjunto del territorio nacional» -/
def companyNameBars (identicalOrSimilarWithConfusion knownInWholeCountry leave : Bool) : Bool := identicalOrSimilarWithConfusion && knownInWholeCountry && !leave

/-- A distributor or agent cannot register the mark of his principal in his own name without consent, unless he justifies it; the holder may oppose, ask for nullity or cessation, or take the mark over. [L:2001:17 art. 10] «A menos que justifique su actuación, el agente o representante del titular de una marca no podrá registrar esa marca a su nombre sin el consentimiento de dicho titular.» -/
def agentMayRegister (holdersConsent justified : Bool) : Bool := holdersConsent || justified

/-- The right comes from registration. One who registered in fraud of another can be made to give the mark up: before the registration, or within five years of its publication or of the beginning of use. Two starting days are named; the later is taken, since the text gives them as alternatives. [L:2001:17 art. 2] «se adquiere por el registro válidamente efectuado» «con anterioridad a la fecha de registro o en el plazo de cinco años a contar desde la publicación de éste o desde el momento en que la marca registrada hubiera comenzado a ser utilizada conforme a lo previsto en el artículo 39» -/
def vindicationUntil (published : Date) (useBegan : Option Date) : Date :=
  let a := civilExpiry published (.years 5)
  match useBegan with | none => a | some u => let b := civilExpiry u (.years 5); if a ≤ b then b else a

/-! ## Term and renewal -/

/-- Last day of the current ten years after `renewals` renewals. [L:2001:17 art. 31] «se otorga por diez años contados desde la fecha de presentación de la solicitud y podrá renovarse por períodos sucesivos de diez años» -/
def expires (filed : Date) (renewals : Nat) : Date := civilExpiry filed (.years (10 * (renewals + 1)))

inductive RenewalTime where
  | tooEarly | inTime
  /-- With a surcharge of so many per cent. -/
  | late (surcharge : Nat)
  | tooLate
  deriving DecidableEq, Repr

/-- [L:2001:17 art. 32] «en los seis meses anteriores a la expiración del registro» «con la obligación de satisfacer, de forma simultánea, un recargo del 25 por ciento de la cuota si el ingreso tiene lugar durante los tres primeros meses, y de un 50 por ciento si se efectúa dentro de los tres siguientes» Beginning of the six months before: the same day of the month six months earlier, given as `opens`. -/
def renewalAt (opens expiry asked : Date) : RenewalTime :=
  if asked < opens then .tooEarly else if asked ≤ expiry then .inTime
  else if asked ≤ civilExpiry expiry (.months 3) then .late 25
  else if asked ≤ civilExpiry expiry (.months 6) then .late 50 else .tooLate

theorem renewal_examples :
    expires ⟨2016, 4, 20⟩ 0 = ⟨2026, 4, 20⟩ ∧ renewalAt ⟨2025, 10, 20⟩ ⟨2026, 4, 20⟩ ⟨2026, 7, 20⟩ = .late 25 ∧ renewalAt ⟨2025, 10, 20⟩ ⟨2026, 4, 20⟩ ⟨2026, 7, 21⟩ = .late 50 ∧ renewalAt ⟨2025, 10, 20⟩ ⟨2026, 4, 20⟩ ⟨2026, 10, 21⟩ = .tooLate := by decide

/-! ## Limits of the right -/

inductive OtherUse where
  /-- A natural person uses his own name or address. -/
  | ownName (naturalPerson : Bool)
  /-- Words without distinctive character, or on kind, quality, origin. -/
  | descriptive
  /-- The mark itself to name the holder's goods, such as for spare parts and accessories. -/
  | referenceToHoldersGoods
  /-- Goods marketed with the mark in the European Economic Area by the holder or with his consent. -/
  | resale (goodsAlteredOrOtherReason : Bool)
  deriving DecidableEq, Repr

/-- [L:2001:17 art. 37] «De su nombre o dirección, cuando el tercero sea una persona física.» «en particular cuando el uso de esa marca sea necesario para indicar el destino de un producto o de un servicio, en particular como accesorios o piezas de recambio» «solo se aplicará si la utilización por el tercero es conforme a las prácticas leales en materia industrial o comercial» [L:2001:17 art. 36] «productos comercializados en el Espacio Económico Europeo con dicha marca por el titular o con su consentimiento» «El apartado 1 no se aplicará cuando existan motivos legítimos que justifiquen que el titular se oponga a la comercialización ulterior de los productos» -/
def OtherUse.free (u : OtherUse) (honestPractice : Bool) : Bool :=
  match u with
  | .ownName n => n && honestPractice
  | .descriptive | .referenceToHoldersGoods => honestPractice
  | .resale r => !r

/-- A company cannot rely on its own name against a mark. -/
theorem company_name_no_defence (h : Bool) : (OtherUse.ownName false).free h = false := rfl

/-! ## Use -/

/-- The years without use after which the mark is exposed; use before the registration became final does not make them begin earlier. `finalRegistration`: the day on which the registration became final; `lastUse`: last day of real use in Spain, by the holder or with his consent, also on goods for export; `excused`: circumstances outside his will.
    [L:2001:17 art. 39] «Si en el plazo de cinco años contados desde la fecha de su registro, la marca no hubiere sido objeto por parte de su titular de un uso efectivo en España para los productos o servicios para los cuales esté registrada, o si tal uso hubiere sido suspendido durante un plazo ininterrumpido de cinco años» «salvo que existan causas que justifiquen la falta de uso» «se iniciará a partir del día en que el registro de la marca sea firme» «El uso de la marca con consentimiento del titular se considerará hecho por el titular.» -/
def exposedAfter (finalRegistration : Date) (lastUse : Option Date) (excused : Bool) : Option Date :=
  let start := match lastUse with | none => finalRegistration | some u => if u ≤ finalRegistration then finalRegistration else u
  if excused then none else some (civilExpiry start (.years 5))

/-- Whether an application for lapse because of non-use succeeds. `resumed`: day on which real use began again. Use begun within three months before the application does not count if it was prepared after the holder heard of it.
    [L:2001:17 art. 57] «corresponderá al titular de la misma demostrar que ha sido usada con arreglo al artículo 39» «No podrá declararse la caducidad de la marca si, en el intervalo entre la expiración del período de cinco años a que se refiere el artículo 39 y la presentación de la solicitud o demanda reconvencional de caducidad, se hubiera iniciado o reanudado un uso efectivo de la marca; no obstante, el comienzo o la reanudación del uso en un plazo de tres meses anterior a la presentación» «plazo que empezará a correr en fecha no anterior a la de expiración del período ininterrumpido de cinco años de no utilización» [L:2001:17 art. 54] «Cuando no hubiera sido usada conforme al artículo 39 de esta Ley.» -/
def lapsesForNonUse (exposed : Option Date) (applied : Date) (resumed : Option Date) (preparedAfterWarning : Bool) : Bool :=
  match exposed with
  | none => false
  | some e => decide (e < applied) && (match resumed with
    | none => true
    | some r => !decide (r < applied) || (preparedAfterWarning && decide (e < r) && decide (applied ≤ civilExpiry r (.months 3))))

theorem non_use_examples :
    exposedAfter ⟨2020, 2, 1⟩ none false = some ⟨2025, 2, 1⟩ ∧ exposedAfter ⟨2020, 2, 1⟩ (some ⟨2018, 1, 1⟩) false = some ⟨2025, 2, 1⟩ ∧ lapsesForNonUse (some ⟨2025, 2, 1⟩) ⟨2026, 2, 1⟩ none false = true ∧ lapsesForNonUse (some ⟨2025, 2, 1⟩) ⟨2026, 2, 1⟩ (some ⟨2025, 12, 15⟩) true = true ∧ lapsesForNonUse (some ⟨2025, 2, 1⟩) ⟨2026, 2, 1⟩ (some ⟨2025, 6, 1⟩) true = false := by decide

/-- A defendant can demand proof of use in the five years before the claim, once the mark has been registered for five. [L:2001:17 art. 41] «siempre que el registro definitivo de la marca se hubiera producido al menos cinco años antes de la fecha de presentación de la acción» -/
def proofOfUseCanBeDemanded (finalRegistration claimed : Date) : Bool := decide (civilExpiry finalRegistration (.years 5) ≤ claimed)

/-- A mark that could be declared lapsed for want of use forbids nothing. [L:2001:17 art. 41] «podrá prohibir la utilización de un signo solo en la medida en que los derechos del titular no puedan ser objeto de una declaración de caducidad con arreglo al artículo 54, apartado 1, letra a) en el momento de entablar la acción por violación» -/
def mayForbid (conflictFound couldLapseForNonUse : Bool) : Bool := conflictFound && !couldLapseForNonUse

/-- Lapse also if the mark became the usual name through the holder's conduct, or misleads through his use. [L:2001:17 art. 54] «se hubiera convertido, por la actividad o inactividad de su titular, en la designación usual de un producto o de un servicio» -/
def becameGenericByHolder (usualName byHolder : Bool) : Bool := usualName && byHolder

/-- Lapse too if the mark, through the use made of it by the holder or with his consent, can mislead. [L:2001:17 art. 54] «la marca pueda inducir al público a error, especialmente acerca de la naturaleza, la calidad o la procedencia geográfica de estos productos o servicios» -/
def becameMisleading (canMislead throughHoldersUse : Bool) : Bool := canMislead && throughHoldersUse

/-! ## Contracts -/

/-- A licence that is silent: not exclusive, whole term with renewals, whole country, all goods; not to be passed on. [L:2001:17 art. 48] «El titular de una licencia no podrá cederla a terceros, ni conceder sublicencias, a no ser que se hubiere convenido lo contrario.» «Salvo pacto en contrario, el titular de una licencia tendrá derecho a utilizar la marca durante toda la duración del registro, incluidas las renovaciones, en todo el territorio nacional y en relación con todos los productos o servicios para los cuales la marca esté registrada.» «Se entenderá, salvo pacto en contrario, que la licencia no es exclusiva» «Cuando la licencia sea exclusiva el licenciante sólo podrá utilizar la marca si en el contrato se
    hubiera reservado expresamente ese derecho.» -/
structure Licence where
  agreedExclusive : Bool
  licensorReservedUse : Bool
  sublicensingAgreed : Bool
  /-- The holder consents to actions of the licensee, in the contract or for the case. -/
  holderConsentsToSue : Bool
  deriving DecidableEq, Repr
def Licence.licensorMayLicenseOthers (l : Licence) : Bool := !l.agreedExclusive
def Licence.licensorMayUse (l : Licence) : Bool := !l.agreedExclusive || l.licensorReservedUse
def Licence.mayPassOn (l : Licence) : Bool := l.sublicensingAgreed

/-- Unlike a patent licensee, even the exclusive licensee of a mark needs the holder's consent to sue, unless the holder was called on and did nothing. The contract may provide otherwise. [L:2001:17 art. 48] «Sin perjuicio de lo estipulado en el contrato de licencia, el licenciatario solo podrá ejercer acciones relativas a la violación de una marca con el consentimiento del titular de esta. Sin embargo, el titular de una licencia exclusiva podrá ejercer tal acción cuando el titular de la marca, habiendo sido requerido, no haya ejercido por sí mismo la acción por violación.» `holderCalledOnAndInactive`: he refused, or three months have passed, as in the patents act, which is applied: «será de aplicación al licenciatario exclusivo de marca lo dispuesto en el artículo 117.3 y 4 de la Ley 24/2015». Any licensee may join the holder's action to claim his own loss: «podrá intervenir cualquier licenciatario a fin de obtener reparación del perjuicio que se le haya causado» -/
def Licence.maySue (l : Licence) (holderCalledOnAndInactive : Bool) : Bool := l.holderConsentsToSue || (l.agreedExclusive && holderCalledOnAndInactive)

theorem exclusive_licensee_needs_consent : (Licence.mk true false false false).maySue false = false ∧ (Licence.mk true false false false).maySue true = true ∧ (Licence.mk false false false false).maySue true = false := by decide

/-- Which breaches of the licence are also infringements of the mark. [L:2001:17 art. 48] «relativas a su duración, a la forma protegida por el registro, a la naturaleza de los productos o servicios, al territorio en el cual pueda ponerse la marca o a la calidad de los productos fabricados o de los servicios prestados por el licenciatario» -/
inductive LicenceTerm where
  | duration | form | goods | territory | quality | other
  deriving DecidableEq, Repr
def LicenceTerm.breachInfringes (t : LicenceTerm) : Bool := decide (t ≠ .other)

/-- Unpaid royalties are a matter of contract, not of the mark. -/
theorem unpaid_royalty : LicenceTerm.other.breachInfringes = false := by decide

/-- The mark goes with the whole business unless agreed otherwise or the circumstances clearly say so; it can be sold without the business. [L:2001:17 art. 47] «La transmisión de la empresa en su totalidad implicará la cesión de la marca, a no ser que exista acuerdo en contrario o que las circunstancias determinen claramente lo contrario.» [L:2001:17 art. 46] «Con independencia de la transmisión de la totalidad o de parte de la empresa, la marca y su solicitud podrán transmitirse» «sólo podrán oponerse frente a terceros de buena fe una vez inscritos en el Registro de Marcas» -/
def passesWithBusiness (wholeBusiness agreedOtherwise circumstancesOtherwise : Bool) : Bool := wholeBusiness && !agreedOtherwise && !circumstancesOtherwise
def worksAgainst (registered thirdPersonInGoodFaith : Bool) : Bool := registered || !thirdPersonInGoodFaith

/-- Last day for the co-owners to buy the share that one of them wants to sell, a month from the notice of its terms; without notice, a month from the publication of the entry. Licences and use by each need the majority of the Civil Code. [L:2001:17 art. 46] «La concesión de licencias y el uso independiente de la marca por cada partícipe deberán ser acordados conforme a lo dispuesto en el artículo 398 del Código Civil.» «en el plazo de un mes a contar desde el momento en que fueran notificados» «el derecho de retracto, en igual plazo, desde la publicación de la inscripción de la cesión en el Registro de Marcas» -/
def coOwnersBuyUntil (notifiedOrEntryPublished : Date) : Date := civilExpiry notifiedOrEntryPublished (.months 1)

/-! ## Infringement -/

/-- Whether damages are owed. `appliedSignOrFirstMarketer`: also one who puts the sign on packaging, labels or devices of authenticity, or trades in these (art. 34.4); `warned`: of the mark, duly identified, and its infringement, with the demand to stop. [L:2001:17 art. 42] «así como los responsables de la primera comercialización de los productos o servicios ilícitamente marcados, estarán obligados en todo caso a responder de los daños y perjuicios causados» «solo estarán obligados a indemnizar los daños y perjuicios causados si hubieran sido advertidos suficientemente por el titular de la marca» «o cuando en su actuación hubiere mediado culpa o negligencia o la marca en cuestión fuera renombrada» -/
def owesDamages (appliedSignOrFirstMarketer warned atFault renowned : Bool) : Bool := appliedSignOrFirstMarketer || warned || atFault || renowned

/-- What is due: at least 1 % of the turnover with the wrongly marked goods, without any proof; more if a greater loss is proved. [L:2001:17 art. 43] «en todo caso y sin necesidad de prueba alguna, derecho a percibir en concepto de indemnización de daños y perjuicios el 1 por ciento de la cifra de negocios realizada por el infractor con los productos o servicios ilícitamente marcados» «una indemnización mayor si prueba que la violación de su marca le ocasionó daños o perjuicios superiores» -/
def damages (turnoverWithMarkedGoods provedLoss : NatCents) : NatCents := max (turnoverWithMarkedGoods / 100) provedLoss

theorem one_per_cent (t p : NatCents) : t / 100 ≤ damages t p ∧ p ≤ damages t p := ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
theorem damages_example : damages (euros 300000) 0 = euros 3000 ∧ damages (euros 300000) (euros 9000) = euros 9000 := by decide

/-- At least 600 euros for each day until the infringement stops, as the court fixes. [L:2001:17 art. 44] «no inferior a 600 euros por día transcurrido hasta que se produzca la cesación efectiva de la violación» -/
def penaltyAtLeast (days : Nat) : NatCents := days * euros 600

/-- Claims: five years; and damages only for acts of the five years before the claim. [L:2001:17 art. 45] «prescriben a los cinco años, contados desde el día en que pudieron ejercitarse» «solamente podrá exigirse en relación con los actos de violación realizados durante los cinco años anteriores a la fecha en que se ejercite la correspondiente acción» -/
def claimUntil (couldAct : Date) : Date := civilExpiry couldAct (.years 5)
def actCounts (act claimed : Date) : Bool := decide (act ≤ claimed) && decide (claimed ≤ civilExpiry act (.years 5))

/-- Before the grant the applicant can only ask for reasonable compensation, from publication of the application or notice to the user, and only after the grant. [L:2001:17 art. 38] «sólo se podrá hacer valer ante terceros a partir de la publicación de su concesión. No obstante, la solicitud de registro de marca confiere a su titular, desde la fecha de su publicación, una protección provisional consistente en el derecho a exigir una indemnización razonable» «sólo podrá reclamarse después de la publicación de la concesión del registro de la marca» -/
def provisionalCompensation (applicationPublishedOrNotified granted : Bool) : Bool := applicationPublishedOrNotified && granted

/-! ## Nullity -/

/-- Which right the attack on a registered mark rests on. -/
inductive EarlierRight where
  /-- Earlier mark, trade name, renowned mark, or another right of art. 9.1. -/
  | arts6to9
  /-- The holder's mark registered by his agent (art. 10). -/
  | againstAgent
  deriving DecidableEq, Repr

/-- Absolute nullity never lapses; one who knowingly tolerated the use of a later registered mark for five years on end cannot attack it any more for the goods for which it was used, unless it was applied for in bad faith; nor one who expressly consented to its registration. The rule on tolerance does not name the claim against an agent. [L:2001:17 art. 51] «La acción para pedir la nulidad absoluta de una marca registrada es imprescriptible.» «Cuando al presentar la solicitud de marca el solicitante hubiera actuado de mala fe.» [L:2001:17 art. 52] «El titular de un derecho anterior de los contemplado en los artículos 6, 7, 8 y 9.1 que haya tolerado el uso de una marca posterior registrada durante un período de cinco años consecutivos con conocimiento de dicho uso» «salvo que la solicitud de esta se hubiera efectuado de mala fe» «hubiera dado expresamente su consentimiento al registro de esa marca» -/
def earlierHolderMayAttack (r : EarlierRight) (knewOfUseSince : Option Date) (today : Date) (badFaith consented : Bool) : Bool :=
  !consented && (badFaith || decide (r = .againstAgent) || (match knewOfUseSince with | none => true | some k => decide (today ≤ civilExpiry k (.years 5))))

theorem tolerance : earlierHolderMayAttack .arts6to9 (some ⟨2021, 1, 1⟩) ⟨2026, 1, 2⟩ false false = false ∧ earlierHolderMayAttack .arts6to9 (some ⟨2021, 1, 1⟩) ⟨2026, 1, 2⟩ true false = true := by decide

/-- Then the two marks live side by side: what cannot be annulled cannot be forbidden either, and the later holder cannot turn against the earlier mark. `later`: whether the holder of the later mark is the one who sues; `laterMarkCanBeAnnulled`: not barred by tolerance (art. 52.2), by the weakness of the earlier mark when the later was applied for (art. 53) or by want of its use (art. 59.5). [L:2001:17 art. 41-bis] «no podrá prohibir la utilización de una marca registrada posterior si esta última no pudiera declararse nula» «el titular de esta marca posterior no podrá prohibir la utilización de la marca anterior en una acción por violación, aunque el derecho de dicha marca anterior no pueda ya invocarse frente a la marca posterior» -/
def mayForbidOtherRegisteredMark (later laterMarkCanBeAnnulled : Bool) : Bool := !later && laterMarkCanBeAnnulled

/-- A mark registered though it was descriptive is saved if it became distinctive by use before the attack; one in bad faith is not. [L:2001:17 art. 51] «hubiera adquirido, antes de la fecha de presentación de la solicitud de nulidad o demanda reconvencional de nulidad, un carácter distintivo» -/
def absoluteNullity (badFaith otherAbsoluteBar descriptiveBar distinctiveByNow : Bool) : Bool := badFaith || otherAbsoluteBar || (descriptiveBar && !distinctiveByNow)

/-- Contracts performed before stand, but equity may give money back. [L:2001:17 art. 60] «por razones de equidad, y en la medida en que lo justifiquen las circunstancias, será posible reclamar la restitución de sumas pagadas en virtud del contrato» -/
def royaltiesPaidBeforeReturned (equityRequires : Finding) : Option Bool := equityRequires.decide true false

/-- Effects: nullity from the beginning, lapse from the application or an earlier day of its cause if asked. [L:2001:17 art. 60] «a partir de la fecha de la solicitud de caducidad o de la demanda de reconvención» «A instancia de parte podrá fijarse en la resolución sobre la solicitud o demanda de caducidad una fecha anterior en que se hubiera producido alguna de las causas de caducidad.» «desde el principio» -/
def ineffectiveFrom (nullity : Bool) (beginning applied : Date) (earlierFixed : Option Date) : Date := if nullity then beginning else earlierFixed.getD applied

/-- A trade name identifies the firm, a mark its goods. [L:2001:17 art. 87] «identifica a una empresa en el tráfico mercantil y que sirve para distinguirla de las demás empresas que desarrollan actividades idénticas o similares» «serán de aplicación al nombre comercial, en la medida en que no sean incompatibles con su propia naturaleza, las normas de la presente Ley relativas a las marcas» [L:2001:17 art. 88] «Los que puedan afectar a algún derecho anterior de los previstos en los artículos 6 a 10 de esta Ley.» -/
def tradeNameFollowsMarkRules (compatibleWithItsNature : Bool) : Bool := compatibleWithItsNature

end SpanishLaw.Business.TradeMarks
