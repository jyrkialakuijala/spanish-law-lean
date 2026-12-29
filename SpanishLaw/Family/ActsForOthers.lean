import SpanishLaw.Core.Money
import SpanishLaw.Family.CapacitySupport

/-!
# Acts of minors and for minors

Contracts of minors, representation by parents and guardians, acts that need a court, protection of minors by the public body. Civil Code, artt. 162-168,
172-174, 199-238, 1263; Ley Orgánica 1/1996; Ley 15/2015. A regional civil law may have its own rules on these matters. What needs a court for
adults with support is in `CapacitySupport`.

COVERS CC 162-168
COVERS CC 172-174
COVERS CC 199-238
COVERS CC 1259, 1263, 1264
COVERS L:2015:15 27-30, 59, 61-66
COVERS LO:1996:1 9, 18, 19
LEFT OUT CC 164: diligence, and administration of what a disinherited or unworthy parent cannot manage
LEFT OUT CC 165: parents without means ask the court for a part of the fruits
LEFT OUT CC 172: provisional guard, notice to the prosecutor, end of the public guardianship beyond the finding below
LEFT OUT CC 172-ter: choice and conditions of foster care, contribution of the parents
LEFT OUT CC 173, 174: relations with the foster family, supervision by the prosecutor
LEFT OUT CC 200, 203-210: supervision, promotion and setting up of guardianship; property given with rules of its own
LEFT OUT CC 212, 215: legal persons as guardians, brothers and sisters together
LEFT OUT CC 218-221: several guardians
LEFT OUT CC 223: removal and excuse, as for a curator
LEFT OUT CC 227, 229, 230, 233: general duties, pay, damages and interest
LEFT OUT CC 236-238: rules on the defender and the guardian in fact by reference to those for persons with disability
LEFT OUT L:2015:15 27, 28, 30: procedure for naming a defender
LEFT OUT L:2015:15 61-63: competence, who applies, documents
LEFT OUT LO:1996:1 9: manner of hearing the minor
LEFT OUT LO:1996:1 18: list of circumstances that amount to neglect
LEFT OUT L:2000:1 780: course of the proceeding
LEFT OUT LO:1996:1 4: actions of the prosecutor for the image of a minor
LEFT OUT L:2002:41 9: treatment without consent, adults who cannot decide, clinical trials
LEFT OUT CC 287: the list with its exceptions, which is in `CapacitySupport`
LEFT OUT CC 1459: other persons who cannot buy
LEFT OUT LO:2018:3 7: legal acts for which the parents must assist
-/

namespace SpanishLaw.Family.ActsForOthers

open SpanishLaw.Core

/-! ## What a minor does alone -/

/-- What a minor who is not emancipated wants to do. -/
inductive MinorAct where
  /-- Goods and services of everyday life, usual at that age. -/
  | everyday (usualAtThatAge : Finding)
  /-- A contract that a statute lets the minor make: alone, or with help. -/
  | allowedByStatute (alone : Bool)
  | otherContract
  /-- A gift without condition or burden. -/
  | acceptPureGift
  | acceptBurdenedGift
  /-- Ordinary administration of what the minor, over sixteen, earned by work. -/
  | manageOwnEarnings
  deriving DecidableEq, Repr

/-- Whether the minor can do it without the representative; `none`: for a court to say.
    [CC art. 1263] «Los menores de edad no emancipados podrán celebrar aquellos contratos que las leyes les permitan realizar por sí mismos o con asistencia de sus representantes y los relativos a
    bienes y servicios de la vida corriente propios de su edad de conformidad con los usos sociales.»
    [CC art. 1264] «Lo previsto en el artículo anterior se entiende sin perjuicio de las prohibiciones legales o de los requisitos especiales de capacidad que las leyes puedan establecer.»
    [CC art. 625] «Podrán aceptar donaciones todos los que no estén especialmente incapacitados por la ley para ello.»
    [CC art. 626] «Las personas que no pueden contratar no podrán aceptar donaciones condicionales u onerosas sin la intervención de sus legítimos representantes.»
    [CC art. 164] «Los que el hijo mayor de dieciséis años hubiera adquirido con su trabajo o industria. Los actos de administración ordinaria serán realizados por el hijo, que necesitará el consentimiento de los
    padres para los que excedan de ella.» -/
def MinorAct.alone (birth on : Date) : MinorAct → Option Bool
  | .everyday usual => usual.decide true false
  | .allowedByStatute a => some a
  | .otherContract | .acceptBurdenedGift => some false
  | .acceptPureGift => some true
  | .manageOwnEarnings => some (decide (16 ≤ completedAgeYears birth on))

inductive Asker where
  | minor | representative | otherParty
  deriving DecidableEq, Repr

/-- Annulment of a contract that the minor could not make: who can ask. The other party never can (art. 1302.4, in `CapacitySupport`).
    [CC art. 1302] «Los contratos celebrados por menores de edad podrán ser anulados por sus representantes legales o por ellos cuando alcancen la mayoría de edad. Se exceptúan aquellos que puedan celebrar
    válidamente por sí mismos.» -/
def annullable (couldDoAlone : Bool) (asker : Asker) (ofAgeNow : Bool) : Bool :=
  !couldDoAlone && match asker with
    | .representative => true
    | .minor => ofAgeNow
    | .otherParty => false

/-! ## Consent in personal matters -/

/-- Personal matters with a fixed age or a test of maturity. -/
inductive PersonalMatter where
  | personalData
  | healthTreatment (graveRisk : Bool)
  | imageOrPrivacy
  | hearingInProceedings
  deriving DecidableEq, Repr

inductive Decider where
  | minor
  | representative
  deriving DecidableEq, Repr

/-- Who gives the consent (or is heard in person). Not for emancipated minors. `mature` is the assessment for the matter at hand.
    [CC art. 162] «Los padres que ostenten la patria potestad tienen la representación legal de sus hijos menores no emancipados. Se exceptúan: 1.º Los actos relativos a los derechos de la personalidad que
    el hijo, de acuerdo con su madurez, pueda ejercitar por sí mismo. No obstante, los responsables parentales intervendrán en estos casos en virtud de sus deberes de cuidado y asistencia.»
    [LO:2018:3 art. 7] «El tratamiento de los datos personales de un menor de edad únicamente podrá fundarse en su consentimiento cuando sea mayor de catorce años.» «Se exceptúan los supuestos en que la ley exija la asistencia de los titulares de la patria potestad o
    tutela para la celebración del acto o negocio jurídico» (the exception is not modelled)
    [L:2002:41 art. 9] «Cuando el paciente menor de edad no sea capaz intelectual ni emocionalmente de comprender el alcance de la intervención. En este caso, el consentimiento lo dará el representante
    legal del menor, después de haber escuchado su opinión» «Cuando se trate de menores emancipados o mayores de 16 años que no se encuentren en los supuestos b) y c) del apartado anterior, no cabe
    prestar el consentimiento por representación. No obstante lo dispuesto en el párrafo anterior, cuando se trate de una actuación de grave riesgo para la vida o salud del menor, según el criterio
    del facultativo, el consentimiento lo prestará el representante legal del menor, una vez oída y tenida en cuenta la opinión del mismo.»
    [LO:1982:1 art. 3] «El consentimiento de los menores e incapaces deberá prestarse por ellos mismos si sus condiciones de madurez lo permiten, de acuerdo con la legislación civil.»
    [LO:1996:1 art. 9] «Se considera, en todo caso, que tiene suficiente madurez cuando tenga doce años cumplidos.» «Siempre que en vía administrativa o judicial se deniegue la comparecencia o audiencia de los
    menores directamente o por medio de persona que le represente, la resolución será motivada» The words older than fourteen or sixteen are read as completed years. -/
def PersonalMatter.decider (birth on : Date) (mature : Finding) : PersonalMatter → Option Decider
  | .personalData => some (if 14 ≤ completedAgeYears birth on then .minor else .representative)
  | .healthTreatment true => some .representative
  | .healthTreatment false | .imageOrPrivacy => mature.decide .minor .representative
  | .hearingInProceedings => if 12 ≤ completedAgeYears birth on then some .minor else mature.decide .minor .representative

/-- Grave risk takes the decision from every minor, the most mature included. -/
theorem grave_risk (b o : Date) (m : Finding) : PersonalMatter.decider b o m (.healthTreatment true) = some .representative := rfl

/-- At twelve the minor is heard whatever anybody thinks of the maturity. -/
theorem heard_at_twelve (b o : Date) (m : Finding) (h : 12 ≤ completedAgeYears b o) :
    PersonalMatter.decider b o m .hearingInProceedings = some .minor := by simp [PersonalMatter.decider, h]

/-- What the representative has to do for the image or privacy of a child who is not mature.
    [LO:1982:1 art. 3] «el consentimiento habrá de otorgarse mediante escrito por su representante legal, quien estará obligado a poner en conocimiento previo del Ministerio Fiscal el consentimiento proyectado. Si en
    el plazo de ocho días el Ministerio Fiscal se opusiere, resolverá el Juez.»
    [L:2015:15 art. 59] «cuando el Ministerio Fiscal se hubiera opuesto al consentimiento otorgado por el representante legal de un menor»
    [LO:1996:1 art. 4] «cualquier utilización de su imagen o su nombre en los medios de comunicación que pueda implicar menoscabo de su honra o reputación, o que sea contraria a sus intereses incluso si consta el
    consentimiento del menor o de sus representantes legales» -/
def imageUseLawful (validConsent writtenByRepresentative toldProsecutor : Bool) (prosecutorOpposed courtAllowed : Bool) (byMinor againstInterests : Bool) : Bool :=
  !againstInterests && validConsent && (byMinor || (writtenByRepresentative && toldProsecutor && (!prosecutorOpposed || courtAllowed)))

/-- No consent at all covers a use in the media against the interests of the minor. -/
theorem consent_does_not_cover (a b c d e f : Bool) : imageUseLawful a b c d e f true = false := by simp [imageUseLawful]

/-! ## Who represents -/

inductive Representative where
  | bothParents | otherParent | judicialDefender | administratorNamed | theMinor
  deriving DecidableEq, Repr

/-- The matter for which a child under parental authority needs representation. -/
structure Matter where
  /-- Parents whose interest is opposed to the child's. -/
  parentsInConflict : Nat
  /-- Both parents hold the authority. -/
  twoParents : Bool
  /-- Property that the giver has withdrawn from the parents. -/
  withdrawnProperty : Bool
  /-- Right of personality that the child is mature enough to exercise. -/
  personalAndMature : Bool
  deriving DecidableEq, Repr

/-- [CC art. 162] «2.º Aquellos en que exista conflicto de intereses entre los padres y el hijo. 3.º Los relativos a bienes que estén excluidos de la administración de los padres.»
    [CC art. 163] «Siempre que en algún asunto los progenitores tengan un interés opuesto al de sus hijos no emancipados, se nombrará a éstos un defensor que los represente en juicio y fuera de él.» «Si el conflicto de
    intereses existiera solo con uno de los progenitores, corresponde al otro por Ley y sin necesidad de especial nombramiento representar al menor o completar su capacidad.»
    [CC art. 164] «Los bienes adquiridos por título gratuito cuando el disponente lo hubiere ordenado de manera expresa.»
    [CC art. 235] «Se nombrará un defensor judicial del menor en los casos siguientes: 1.º Cuando en algún asunto exista conflicto de intereses entre los menores y sus representantes legales, salvo en los casos en que la ley
    prevea otra forma de salvarlo. 2.º Cuando, por cualquier causa, el tutor no desempeñare sus funciones, hasta que cese la causa determinante o se designe otra persona. 3.º Cuando el menor emancipado
    requiera el complemento de capacidad» -/
def Matter.representative (m : Matter) : Representative :=
  if m.personalAndMature then .theMinor
  else if m.withdrawnProperty then .administratorNamed
  else if m.parentsInConflict = 0 then .bothParents
  else if m.parentsInConflict = 1 ∧ m.twoParents then .otherParent
  else .judicialDefender

/-- One parent in conflict: a defender is needed only when there is no other parent. A widow who shares an inheritance with her child needs one. -/
theorem defender_only_without_other_parent (t : Bool) :
    Matter.representative ⟨1, t, false, false⟩ = .judicialDefender ↔ t = false := by cases t <;> decide

/-- While a defender is being named the periods of limitation stand still.
    [L:2015:15 art. 29] «Desde que se solicite la habilitación y hasta que acepte su cargo el defensor judicial o se archive el expediente por resolución firme, quedará suspendido el transcurso de los plazos de prescripción o
    de caducidad que afecten a la acción de cuyo ejercicio se trate.» The new last day, given the old one. -/
def limitationAfterSuspension (oldLastDay requested accepted : Date) : Date :=
  if oldLastDay < requested then oldLastDay else oldLastDay.addDays (accepted.toEpochDays - requested.toEpochDays)

/-- A contract that binds the child to work or perform in person. [CC art. 162] «Para celebrar contratos que obliguen al hijo a realizar prestaciones personales se requiere el previo consentimiento de éste si tuviere suficiente
    juicio, sin perjuicio de lo establecido en el artículo 158.» -/
def personalServiceContract (parentsConsent childConsents : Bool) (enoughJudgment : Finding) : Option Bool :=
  if !parentsConsent then some false else enoughJudgment.decide childConsents true

/-- One who acts for another without power. [CC art. 1259] «El contrato celebrado a nombre de otro por quien no tenga su autorización o representación legal será nulo, a no ser que lo ratifique la persona a cuyo nombre se otorgue antes
    de ser revocado por la otra parte contratante.» -/
def boundWithoutPower (ratified : Option Date) (revoked : Option Date) : Bool :=
  match ratified, revoked with
  | none, _ => false
  | some _, none => true
  | some r, some v => decide (r < v)

/-! ## Acts on the property of a minor -/

inductive Goods where
  | realEstate
  | business
  | preciousObject
  | listedSecurities
  | unlistedSecurities
  | subscriptionRight
  /-- Another movable of extraordinary value: a yacht. -/
  | extraordinaryMovable
  | otherMovable
  deriving DecidableEq, Repr

inductive PropertyAct where
  | sellOrCharge (g : Goods)
  /-- A settlement about such goods; `small`: of little economic weight. -/
  | settle (g : Goods) (small : Bool)
  | waive (small : Bool)
  | refuseInheritance
  | borrow
  | lease (realEstate : Bool) (months : Nat)
  | sue (urgentOrSmall : Bool)
  | partition
  deriving DecidableEq, Repr

/-- What the representative needs. -/
inductive Route where
  | alone
  /-- Authorisation of the court beforehand. -/
  | court
  /-- Approval of the court afterwards. -/
  | approval
  /-- Forbidden, without a word on authorisation. -/
  | forbidden
  deriving DecidableEq, Repr

/-- What art. 166 names. -/
def Goods.guardedFromParents : Goods → Bool
  | .realEstate | .business | .preciousObject | .listedSecurities | .unlistedSecurities => true
  | _ => false

def Goods.security : Goods → Bool
  | .listedSecurities | .unlistedSecurities => true
  | _ => false

/-- What parents need. `sixteenInDeed`: the child has completed sixteen years and consents in a public document; `reinvested`: the price of the securities goes into safe goods or securities; it helps a sale, not a pledge.
    [CC art. 166] «Los padres no podrán renunciar a los derechos de que los hijos sean titulares ni enajenar o gravar sus bienes inmuebles, establecimientos mercantiles o industriales, objetos preciosos y valores mobiliarios, salvo
    el derecho de suscripción preferente de acciones, sino por causas justificadas de utilidad o necesidad y previa la autorización del Juez del domicilio, con audiencia del Ministerio Fiscal. Los padres deberán
    recabar autorización judicial para repudiar la herencia o legado deferidos al hijo. Si el Juez denegase la autorización, la herencia sólo podrá ser aceptada a beneficio de inventario. No será necesaria
    autorización judicial si el menor hubiese cumplido dieciséis años y consintiere en documento público, ni para la enajenación de valores mobiliarios siempre que su importe se reinvierta en bienes o
    valores seguros.»
    [CC art. 1810] «Para transigir sobre los bienes y derechos de los hijos bajo la patria potestad se aplicarán las mismas reglas que para enajenarlos.»
    [CC art. 1548] «Los progenitores o tutores, respecto de los bienes de los menores, y los administradores de bienes que no tengan poder especial, no podrán dar en arrendamiento las cosas por término que exceda de seis años.»
    [CC art. 1060] «Cuando los menores estén legalmente representados en la partición, no será necesaria la intervención ni la autorización judicial, pero el tutor necesitará aprobación judicial de la ya efectuada.» «si el Letrado de la
    Administración de Justicia no hubiera dispuesto otra cosa al hacer el nombramiento» «salvo que se hubiera dispuesto otra cosa al hacer el nombramiento» (both for a defender)
    Loans and lawsuits are in none of these lists, so parents act alone there. -/
def parentsNeed (sixteenInDeed reinvested : Bool) : PropertyAct → Route
  | .sellOrCharge g => if !g.guardedFromParents || sixteenInDeed || (g.security && reinvested) then .alone else .court
  | .settle g _ => if !g.guardedFromParents || sixteenInDeed || (g.security && reinvested) then .alone else .court
  | .waive _ | .refuseInheritance => if sixteenInDeed then .alone else .court
  | .borrow | .sue _ | .partition => .alone
  | .lease _ m => if m ≤ 72 then .alone else .forbidden

/-- What a guardian needs. The list is that of the curator. Art. 1548 (see `parentsNeed`) forbids the lease of more than six years to parents and guardians alike. Reading adopted: for real estate art. 287, to which
    art. 224 leads, opens the way through the court; for other things, which art. 287 does not name, the prohibition stays.
    [CC art. 224] «Serán aplicables a la tutela, con carácter supletorio, las normas de la curatela.»
    [CC art. 225] «El tutor es el representante del menor, salvo para aquellos actos que este pueda realizar por si solo o para los que únicamente precise asistencia.»
    [CC art. 1811] «El tutor y el curador con facultades de representación necesitarán autorización judicial para transigir sobre cuestiones relativas a los intereses de la persona cuya representación ostentan, salvo que se trate de
    asuntos de escasa relevancia económica.»
    [CC art. 287] «valores mobiliarios no cotizados en mercados oficiales de la persona con medidas de apoyo, dar inmuebles en arrendamiento por término inicial que exceda de seis años» «Dar y tomar dinero a préstamo y prestar aval o
    fianza.» -/
def guardianNeeds : PropertyAct → Route
  | .sellOrCharge .listedSecurities | .sellOrCharge .subscriptionRight | .sellOrCharge .otherMovable => .alone
  | .sellOrCharge _ => .court
  | .settle _ small | .waive small => if small then .alone else .court
  | .refuseInheritance | .borrow => .court
  | .lease realEstate m => if m ≤ 72 then .alone else if realEstate then .court else .forbidden
  | .sue urgentOrSmall => if urgentOrSmall then .alone else .court
  | .partition => .approval

/-- FINDING: the reform of 2021 rewrote the list for curators, which guardians follow, but not art. 166 for parents, so the two no longer nest. A guardian may sell the listed shares of the child without a court, the parents may
    not; the parents may take a loan in the name of the child without one, a guardian may not. -/
theorem parents_and_guardian_cross :
    parentsNeed false false (.sellOrCharge .listedSecurities) = .court ∧ guardianNeeds (.sellOrCharge .listedSecurities) = .alone ∧
    parentsNeed false false .borrow = .alone ∧ guardianNeeds .borrow = .court := by decide

/-- FINDING: the consent in a public document of a child of sixteen replaces the court only for parents. The rules on curators know nothing like it, so for a child under guardianship of the same age the court stays necessary for the
    sale of a flat. (Reading: the last paragraph of art. 166 speaks of parents alone.) -/
theorem sixteen_counts_only_with_parents (r : Bool) :
    parentsNeed true r (.sellOrCharge .realEstate) = .alone ∧ guardianNeeds (.sellOrCharge .realEstate) = .court := by cases r <;> decide

/-- FINDING: two articles collide on leases of more than six years. [CC art. 1548] «Los progenitores o tutores, respecto de los bienes de los menores» cannot grant them, without a word on authorisation; art. 287, which guardians follow under [CC art. 224] «con
    carácter supletorio», has the court authorise them for real estate. If the prohibition, being the direct rule for guardians, goes before the supplementary one, no guardian can let for seven years at all; here the
    other reading is adopted, and then only the guardian, not the parents, has a way. For parents no article names one; that an authorisation, or the consent of a child of sixteen, which is enough to sell the house, would do for the lease
    is nowhere said. -/
theorem long_lease (r : Bool) : parentsNeed true r (.lease true 84) = .forbidden ∧ parentsNeed true r (.sellOrCharge .realEstate) = .alone ∧
    guardianNeeds (.lease true 84) = .court ∧ guardianNeeds (.lease false 84) = .forbidden := by
  cases r <;> decide

/-- With the child's consent at sixteen no act of the parents goes to court. -/
theorem no_court_with_consent (r : Bool) (a : PropertyAct) : parentsNeed true r a ≠ .court := by
  cases a with
  | lease r m => simp only [parentsNeed]; split <;> simp
  | _ => simp [parentsNeed]

/-- Who submits a dispute of the minor to arbitrators. -/
inductive Submitter where
  | parents | guardian
  deriving DecidableEq, Repr

/-- Whether a representative can bind the minor to arbitration, and what he needs; `none`: the text gives no answer.
    For a guardian the list of curators names it beside the settlement. [CC art. 287] «Renunciar derechos, así como transigir o someter a arbitraje cuestiones relativas a los intereses de la persona cuya curatela ostenta, salvo que sean de escasa relevancia económica. No se precisará la autorización judicial para el arbitraje de consumo.»
    For parents art. 1810 speaks of the settlement alone, and art. 166 names neither. Reading adopted: about goods that they can dispose of alone they can also go to arbitration, for its subject is what the parties can freely dispose of, [L:2003:60 art. 2] «Son susceptibles de arbitraje las controversias sobre materias de libre disposición conforme a derecho.»; about the others the answer is open. -/
def arbitrationNeeds (r : Submitter) (g : Goods) (small consumer sixteenInDeed : Bool) : Option Route :=
  match r with
  | .guardian => some (if small || consumer then .alone else .court)
  | .parents => if parentsNeed sixteenInDeed false (.settle g small) = .alone then some .alone else none

/-- FINDING: since 2021 the Code says when a guardian needs the court to submit a dispute of the child to arbitrators, and nothing says it for parents: art. 1810 sends only the settlement to the rules on sale. For the house of the child parents must ask the court before they settle, and whether they must before they let arbitrators decide is not written; even in a consumer arbitration, which a guardian enters alone, only their power over the goods gives an answer. -/
theorem no_word_on_arbitration_by_parents :
    parentsNeed false false (.settle .realEstate false) = .court ∧ arbitrationNeeds .parents .realEstate false false false = none ∧
    arbitrationNeeds .guardian .realEstate false false false = some .court ∧ arbitrationNeeds .guardian .otherMovable false true false = some .alone := by decide

/-- FINDING: the small settlement. A guardian settles alone what is [CC art. 1811] «de escasa relevancia económica»; for parents art. 1810 leads to art. 166, which has no such exception, so that for ten listed shares of the child they need the court and the guardian does not. -/
theorem small_settlement : parentsNeed false false (.settle .listedSecurities true) = .court ∧ guardianNeeds (.settle .listedSecurities true) = .alone := by decide

/-- A claim for money, such as damages for an accident, is among none of the goods of art. 166: as `.otherMovable` parents settle it alone, whatever its amount; a plain waiver of the right goes to the court. (Reading: what each side gives up in a settlement is no waiver of its own.) The guardian needs the court for both. -/
theorem damages_of_the_child :
    parentsNeed false false (.settle .otherMovable false) = .alone ∧ parentsNeed false false (.waive false) = .court ∧
    guardianNeeds (.settle .otherMovable false) = .court ∧ guardianNeeds (.waive false) = .court := by decide

/-- Mortgage: reinvestment helps only for the sale of securities, never for real estate. -/
theorem reinvesting_a_flat (s : Bool) : parentsNeed s true (.sellOrCharge .realEstate) = parentsNeed s false (.sellOrCharge .realEstate) := by
  cases s <;> rfl

/-- What remains for the inheritance once the court has refused the authorisation. -/
inductive InheritanceOutcome where
  | refused | benefitOfInventoryOnly
  deriving DecidableEq, Repr

def inheritanceAfterRequest (granted : Bool) : InheritanceOutcome := if granted then .refused else .benefitOfInventoryOnly

/-- Ground for the authorisation: justified causes of utility or need; the court decides. The file of Ley 15/2015.
    [L:2015:15 art. 61] «Se aplicarán las disposiciones de este Capítulo en todos los casos en que el representante legal del menor o la persona que preste apoyo a la persona con discapacidad o el administrador de un patrimonio protegido
    necesite autorización o aprobación judicial para la validez de actos de disposición, gravamen u otros» «salvo que hubiera establecida una tramitación específica»
    [L:2015:15 art. 62] «No será preceptiva la intervención de abogado ni procurador siempre que el valor del acto para el que se inste el expediente no supere los 6.000 euros. Cuando lo supere, la solicitud inicial podrá realizarse sin
    necesidad de ambos profesionales, sin perjuicio de que el Juez pueda ordenar la actuación de todos los interesados por medio de abogado cuando la complejidad de la operación así lo requiera o comparezcan sujetos con
    intereses enfrentados.»
    [L:2015:15 art. 63] «podrá también incluirse en la solicitud la petición de que la autorización se extienda a la celebración de venta directa, sin necesidad de subasta»
    [L:2015:15 art. 64] «a la persona con discapacidad y al menor que tenga suficiente madurez y, en todo caso, cuando sea mayor de doce años»
    [L:2015:15 art. 65] «La resolución será recurrible en apelación con efectos suspensivos.»
    [L:2015:15 art. 66] «El Juez podrá adoptar las medidas necesarias para asegurar que la cantidad obtenida» «se aplique a la finalidad en atención a la que se hubiere concedido la autorización» -/
def judgeMayOrderLawyers (value : NatCents) (complexOrOpposed : Bool) : Bool := decide (euros 6000 < value) && complexOrOpposed

/-- Nobody needs a lawyer to ask; and up to 6 000 euros not even the judge can order one. -/
theorem no_lawyer_up_to_6000 (v : NatCents) (x : Bool) (h : v ≤ euros 6000) : judgeMayOrderLawyers v x = false := by
  simp [judgeMayOrderLawyers, Nat.not_lt.mpr h]

/-! ### Accounts of the parents -/

/-- [CC art. 165] «Pertenecen siempre al hijo no emancipado los frutos de sus bienes, así como todo lo que adquiera con su trabajo o industria. No obstante, los padres podrán destinar los del menor que viva con ambos o con uno sólo de ellos,
    en la parte que le corresponda, al levantamiento de las cargas familiares, y no estarán obligados a rendir cuentas de lo que hubiesen consumido en tales atenciones.»
    [CC art. 167] «Cuando la administración de los progenitores ponga en peligro el patrimonio del hijo, el Juez, a petición del propio hijo, del Ministerio Fiscal o de cualquier pariente del menor, podrá adoptar las medidas que estime
    necesarias»
    [CC art. 168] «Al término de la patria potestad podrán los hijos exigir a los padres la rendición de cuentas de la administración que ejercieron sobre sus bienes hasta entonces. La acción para exigir el cumplimiento de esta obligación
    prescribirá a los tres años. En caso de pérdida o deterioro de los bienes por dolo o culpa grave, responderán los padres de los daños y perjuicios sufridos.» -/
def parentsAccountsUntil (authorityEnded : Date) : Date := civilExpiry authorityEnded (.years 3)

/-- Whether a loss is to be made good, by who caused it. [CC art. 234] «El tutor responderá de los daños que hubiese causado al menor por su culpa o negligencia. La acción para reclamar esta responsabilidad prescribe a los tres años contados
    desde la rendición final de cuentas.» -/
def liable (guardian : Bool) : Fault → Bool
  | .intent | .gross => true
  | .slight => guardian
  | .none => false

/-- Ordinary carelessness costs a guardian, not a parent. -/
theorem parents_answer_less : liable false .slight = false ∧ liable true .slight = true := by decide

/-! ## Guardians -/

/-- [CC art. 199] «Quedan sujetos a tutela: 1.º Los menores no emancipados en situación de desamparo. 2.º Los menores no emancipados no sujetos a patria potestad.»
    [CC art. 222] «La tutela de los menores que se encuentren en situación de desamparo corresponderá por ministerio de la ley a la entidad pública a la que en el respectivo territorio esté encomendada la protección de menores. No obstante, se
    procederá al nombramiento de tutor conforme a las reglas ordinarias cuando existan personas físicas que, por sus relaciones con el menor o por otras circunstancias, puedan asumir la tutela en interés de este.» -/
inductive Guardian where
  | publicBody | ordinary | noneNeeded
  deriving DecidableEq, Repr

def guardianFor (unprotected suitableRelative underParentalAuthority : Bool) : Guardian :=
  if unprotected then (if suitableRelative then .ordinary else .publicBody)
  else if underParentalAuthority then .noneNeeded else .ordinary

/-- [CC art. 211] «Podrán ser tutores todas las personas físicas que, a juicio de la autoridad judicial, cumplan las condiciones de aptitud suficientes para el adecuado desempeño de su función»
    [CC art. 216] «No podrán ser tutores: 1.º Los que por resolución judicial estuvieran privados o suspendidos en el ejercicio de la patria potestad o, total o parcialmente, de los derechos de guarda y protección. 2.º Los que hubieren sido
    legalmente removidos de una tutela, curatela o guarda anterior.»
    [CC art. 217] «La autoridad judicial no podrá nombrar a las personas siguientes: 1.º A quien haya sido excluido por los progenitores del tutelado. 2.º A quien haya sido condenado en sentencia firme por cualquier delito que haga suponer
    fundadamente que no desempeñará bien la tutela. 3.º Al administrador que hubiese sido sustituido en sus facultades de administración durante la tramitación del procedimiento concursal. 4.º A quien le sea imputable la
    declaración como culpable de un concurso, salvo que la tutela lo sea solo de la persona. 5.º A quien tenga conflicto de intereses con la persona sujeta a tutela.» -/
inductive GuardianBar where
  | lostParentalAuthority | removedBefore | excludedByParents | convicted | replacedInInsolvency
  | culpableInsolvency (guardianshipOfPersonOnly : Bool)
  | conflictOfInterests
  deriving DecidableEq, Repr

def GuardianBar.excludes : GuardianBar → Bool
  | .culpableInsolvency personOnly => !personOnly
  | _ => true

/-- For a guardian a conviction or a conflict of interests bars always; a curator can be named in spite of them for exceptional reasons. -/
theorem guardian_bars_are_absolute :
    GuardianBar.excludes .convicted = true ∧ CapacitySupport.Obstacle.bar .convicted = .unlessExceptional := by decide

/-- Who is preferred; the lower first. The court may depart from the order for the interests of the minor.
    [CC art. 201] «Los progenitores podrán en testamento o documento público notarial designar tutor»
    [CC art. 202] «vincularán a la autoridad judicial al constituir la tutela, salvo que el interés superior del menor exija otra cosa»
    [CC art. 204] «Serán ineficaces las disposiciones hechas en testamento o documento público notarial sobre la tutela si, en el momento de adoptarlas, el disponente hubiese sido privado de la patria potestad.»
    [CC art. 213] «Para el nombramiento de tutor se preferirá: 1.º A la persona o personas designadas por los progenitores en testamento o documento público notarial. 2.º Al ascendiente o hermano que designe la autoridad judicial.»
    [CC art. 214] «En defecto de las personas mencionadas en el artículo anterior, la autoridad judicial designará tutor a quien, por sus relaciones con el tutelado y en el interés superior de este, considere más idóneo.» -/
inductive GuardianCandidate where
  | namedByParent (inWillOrNotarialDocument parentHadLostAuthority : Bool)
  | ascendantOrSibling
  | anotherPerson
  deriving DecidableEq, Repr

def GuardianCandidate.rank : GuardianCandidate → Nat
  | .namedByParent form lost => if form && !lost then 1 else 3
  | .ascendantOrSibling => 2
  | .anotherPerson => 3

/-- [CC art. 226] «Se prohíbe al tutor: 1.º Recibir liberalidades del tutelado o de sus causahabientes, mientras no se haya aprobado definitivamente su gestión. 2.º Representar al tutelado cuando en el mismo acto intervenga en nombre propio o de un
    tercero y existiera conflicto de intereses. 3.º Adquirir por título oneroso bienes del tutelado o transmitirle por su parte bienes por igual título.»
    [CC art. 1459] «No podrán adquirir por compra, aunque sea en subasta pública o judicial, por sí ni por persona alguna intermedia: 1.º Los que desempeñen el cargo de tutor o funciones de apoyo, los bienes de la persona o personas a quienes
    representen.» -/
def guardianMayReceiveGift (accountsApproved : Bool) (_customaryOrSmall : Bool) : Bool := accountsApproved

/-- FINDING: a guardian may not take even a birthday present from the ward, while one who supports an adult may: the exception for customary and small gifts of art. 251 is missing in art. 226.
    (Reading: art. 226 is complete, so that the rules on curators do not fill it.) -/
theorem birthday_present : guardianMayReceiveGift false true = false ∧
    CapacitySupport.Dealing.forbidden (.receiveGift true false) .curatorship false = false := by decide

/-- Yearly and final accounts.
    [CC art. 228] «A informar a la autoridad judicial anualmente sobre la situación del menor y a rendirle cuenta anual de su administración.»
    [CC art. 231] «La tutela se extingue: 1.º Por la mayoría de edad, emancipación o concesión del beneficio de la mayoría de edad al menor. 2.º Por la adopción del menor. 3.º Por muerte o declaración de fallecimiento del menor. 4.º Cuando, habiéndose
    originado por privación o suspensión de la patria potestad, el titular de esta la recupere, o cuando desaparezca la causa que impedía al titular de la patria potestad ejercitarla de hecho.»
    [CC art. 232] «El tutor, sin perjuicio de la obligación de rendición anual de cuentas, al cesar en sus funciones deberá rendir ante la autoridad judicial la cuenta general justificada de su administración en el plazo de tres meses, prorrogables por
    el tiempo que fuere necesario si concurre justa causa. La acción para exigir la rendición de esta cuenta prescribe a los cinco años, contados desde la terminación del plazo establecido para efectuarla.» -/
def guardianAccountsUntil (ceased : Date) : Date := civilExpiry ceased (.months 3)
def guardianAccountsActionUntil (ceased : Date) : Date := civilExpiry (guardianAccountsUntil ceased) (.years 5)

/-- A child has three years to ask the parents for accounts, a former ward five years and three months to ask the guardian. -/
theorem child_has_less_time : parentsAccountsUntil ⟨2026, 5, 10⟩ = ⟨2029, 5, 10⟩ ∧ guardianAccountsActionUntil ⟨2026, 5, 10⟩ = ⟨2031, 8, 10⟩ := by decide

/-! ## Protection by the public body -/

/-- Whether there is *desamparo*, neglect that puts the child under the guardianship of the public body.
    [CC art. 172] «Se considera como situación de desamparo la que se produce de hecho a causa del incumplimiento o del imposible o inadecuado ejercicio de los deberes de protección establecidos por las leyes para la guarda de los menores, cuando éstos
    queden privados de la necesaria asistencia moral o material.» «La asunción de la tutela atribuida a la Entidad Pública lleva consigo la suspensión de la patria potestad o de la tutela ordinaria. No obstante, serán válidos los actos de
    contenido patrimonial que realicen los progenitores o tutores en representación del menor y que sean en interés de éste.»
    [LO:1996:1 art. 18] «La situación de pobreza de los progenitores, tutores o guardadores no podrá ser tenida en cuenta para la valoración de la situación de desamparo. Asimismo, en ningún caso se separará a un menor de sus progenitores en razón de una
    discapacidad del menor, de ambos progenitores o de uno de ellos.» -/
structure Neglect where
  dutiesNotFulfilled : Finding
  withoutNecessaryAssistance : Finding
  /-- Circumstances that may not count; no function reads them. -/
  povertyOfParents : Bool
  disability : Bool
  deriving DecidableEq, Repr

def Neglect.declared (n : Neglect) : Option Bool :=
  if n.dutiesNotFulfilled == .denied || n.withoutNecessaryAssistance == .denied then some false
  else if n.dutiesNotFulfilled == .established && n.withoutNecessaryAssistance == .established then some true
  else none

theorem poverty_does_not_count (n : Neglect) (p d : Bool) : ({ n with povertyOfParents := p, disability := d } : Neglect).declared = n.declared := rfl

/-- Terms. [CC art. 172] «de forma inmediata sin que sobrepase el plazo máximo de cuarenta y ocho horas» (notice to parents, and to the child of more than twelve years or enough maturity) «Durante el plazo de dos años desde la notificación de la resolución
    administrativa por la que se declare la situación de desamparo, los progenitores que continúen ostentando la patria potestad pero la tengan suspendida» «podrán solicitar a la Entidad Pública que cese la suspensión y quede revocada la declaración»
    «En todo caso, transcurridos los dos años, únicamente el Ministerio Fiscal estará legitimado para oponerse a la resolución de la Entidad Pública.» -/
def parentsMayAskUntil (notified : Date) : Date := civilExpiry notified (.years 2)

def mayOppose (notified on : Date) (prosecutor : Bool) : Bool := prosecutor || decide (on ≤ parentsMayAskUntil notified)

/-- Under the Code the parents are out after two years, however much has changed for the better; the public body itself can still revoke. -/
theorem parents_out_after_two_years : mayOppose ⟨2024, 6, 1⟩ ⟨2026, 6, 1⟩ false = true ∧ mayOppose ⟨2024, 6, 1⟩ ⟨2026, 6, 2⟩ false = false ∧
    mayOppose ⟨2024, 6, 1⟩ ⟨2026, 6, 2⟩ true = true := by decide

/-- Last day of the opposition before the civil courts. [L:2000:1 art. 780] «La oposición a las mismas podrá formularse en el plazo de dos meses desde su notificación.» «los menores afectados por la resolución, los
    progenitores, tutores, acogedores, guardadores, el Ministerio Fiscal» Reading adopted: counted from date to date, as in the Code. -/
def courtOppositionUntil (notified : Date) : Date := civilExpiry notified (.months 2)

/-- FINDING: the Code lets the parents oppose the decisions during two years from the notice of the declaration of neglect, [CC art. 172] «Igualmente, durante el mismo plazo podrán oponerse a las decisiones que se adopten respecto a la
    protección del menor.», and the prosecutor even after them; the law of civil procedure gives everybody, the prosecutor too, two months from the notice of each decision. The starting points differ: a decision of the
    twenty-third month leaves one month under the Code and two under the other law. (Reading: *oponerse* in art. 172 is the opposition before the civil courts. The article can also be read as speaking of an opposition before the
    public body itself; then the terms stand side by side, but no article says so.) For the declaration itself a parent who waits for the third month is in time under one text and late under the other. -/
theorem two_years_or_two_months :
    mayOppose ⟨2024, 6, 1⟩ ⟨2024, 9, 1⟩ false = true ∧ courtOppositionUntil ⟨2024, 6, 1⟩ < ⟨2024, 9, 1⟩ := by decide

/-- Longest duration of the measures, in months; `none`: no limit.
    [CC art. 172-bis] «no podrá sobrepasar dos años como plazo máximo de cuidado temporal del menor, salvo que el interés superior del menor aconseje, excepcionalmente, la prórroga de las medidas»
    [LO:1996:1 art. 19] «La guarda voluntaria tendrá una duración máxima de dos años, salvo que el interés superior del menor aconseje, excepcionalmente, la prórroga de la medida por la previsible reintegración familiar en un plazo breve de tiempo.»
    [CC art. 173-bis] «Acogimiento familiar de urgencia, principalmente para menores de seis años, que tendrá una duración no superior a seis meses» «Este acogimiento tendrá una duración máxima de dos años, salvo que el interés superior del menor
    aconseje la prórroga de la medida por la previsible e inmediata reintegración familiar, o la adopción de otra medida de protección definitiva.» «Acogimiento familiar permanente»
    [CC art. 172-ter] «será revisada, al menos cada seis meses» -/
inductive Care where
  | guardAtRequestOfParents (extended : Bool)
  | urgentFostering
  | temporaryFostering (extended : Bool)
  | permanentFostering
  deriving DecidableEq, Repr

def Care.maxMonths : Care → Option Nat
  | .guardAtRequestOfParents x | .temporaryFostering x => if x then none else some 24
  | .urgentFostering => some 6
  | .permanentFostering => none

/-- Consent to fostering. [CC art. 173] «El acogimiento requerirá el consentimiento de los acogedores y del menor acogido si tuviera suficiente madurez y, en todo caso, si fuera mayor de doce años.» -/
def fosteringConsent (hosts minorConsents : Bool) (birth on : Date) (mature : Finding) : Option Bool :=
  if !hosts then some false
  else if 12 ≤ completedAgeYears birth on then some minorConsents
  else mature.decide minorConsents true

/-- FINDING: the public guardianship ends [CC art. 172] «por alguno de los supuestos previstos en los artículos 276 y 277.1». Since Ley 8/2021 these articles say who is named curator of an adult and when there can be several; the ends of guardianship of a
    minor are in art. 231. -/
theorem end_of_guardianship_cited_wrongly : ¬ (231 ∈ [276, 277]) := by decide

end SpanishLaw.Family.ActsForOthers
