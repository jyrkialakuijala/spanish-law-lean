import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Majority, emancipation and support for persons with disability

Civil Code, artt. 239-299, in the wording of Ley 8/2021 (in force from 3 September 2021), and what follows for contracts and payments. A regional civil
law may have its own rules on these matters.

COVERS CC 239-299
COVERS CC 1163, 1301, 1302, 1304
COVERS L:2015:15 42-bis-b, 53
LEFT OUT CC 252: rules laid down by one who gives property to a person in need of support
LEFT OUT CC 262: mandate without power, treated alike
LEFT OUT CC 265, 266, 270: supervision and expenses of the guardian in fact, control measures
LEFT OUT CC 273, 274: order of substitutes, delegated choice
LEFT OUT CC 277, 278, 280-284: several curators, removal, pay, taking office, bond
LEFT OUT CC 288, 290: authorisation for a series of acts, hearing before authorisation (`Family/SecuritiesOfProtectedPersons`)
LEFT OUT CC 293, 296-298: costs of the accounts, details on the judicial defender
LEFT OUT CC 1301: the action between spouses, which is in `PropertyRegime`, and defects of consent
LEFT OUT L:2015:15 53: lawyers in the file on emancipation
LEFT OUT CC 299: liability in tort, which rests on the general rules
LEFT OUT L:2015:15 42-bis-b: evidence and hearing
-/

namespace SpanishLaw.Family.CapacitySupport

open SpanishLaw.Core

/-! ## Majority and emancipation -/

/-- Whether a person is of age on a day. [CC art. 240] «La mayor edad empieza a los dieciocho años cumplidos. Para el cómputo de los años de la mayoría de edad se incluirá completo el día
    del nacimiento.» -/
def ofAge (birth on : Date) : Bool := decide (18 ≤ completedAgeYears birth on)

/-- The ways to emancipation before eighteen.
    [CC art. 239] «La emancipación tiene lugar: 1.º Por la mayor edad. 2.º Por concesión de los que ejerzan la patria potestad. 3.º Por concesión judicial.» -/
inductive Way where
  /-- [CC art. 241] «se requiere que el menor tenga dieciséis años cumplidos y que la consienta. Esta emancipación se otorgará por escritura pública o por comparecencia ante el
      encargado del Registro Civil.» -/
  | byParents (minorConsents publicDeedOrRegistrar : Bool)
  /-- [CC art. 243] «Se reputará para todos los efectos como emancipado al hijo mayor de dieciséis años que, con el consentimiento de los progenitores, viviere independientemente de estos.
      Los progenitores podrán revocar este consentimiento.» -/
  | independentLife (parentsConsentStands livesIndependently : Bool)
  /-- [CC art. 244] «La autoridad judicial podrá conceder la emancipación de los hijos mayores de dieciséis años si estos la pidieren y previa audiencia de los progenitores: 1.º Cuando quien ejerce
      la patria potestad contrajere nupcias o conviviere maritalmente con persona distinta del otro progenitor. 2.º Cuando los progenitores vivieren separados. 3.º Cuando concurra
      cualquier causa que entorpezca gravemente el ejercicio de la patria potestad.» -/
  | byCourt (minorAsks ground granted : Bool)
  /-- For a minor under guardianship. [CC art. 245] «También podrá la autoridad judicial, previo informe del Ministerio Fiscal, conceder el beneficio de la mayor edad al sujeto a tutela mayor de
      dieciséis años que lo solicitare.» -/
  | benefitOfMajority (minorAsks granted : Bool)
  deriving DecidableEq, Repr

/-- Whether a person not yet eighteen is emancipated. The words of artt. 243-245, older than sixteen, are read like those of art. 241:
    sixteen completed. -/
def emancipated (birth on : Date) (w : Way) : Bool :=
  decide (16 ≤ completedAgeYears birth on) && match w with
    | .byParents c f => c && f
    | .independentLife c l => c && l
    | .byCourt a g d => a && g && d
    | .benefitOfMajority a d => a && d

theorem never_before_sixteen (b o : Date) (w : Way) (h : completedAgeYears b o < 16) : emancipated b o w = false := by
  simp [emancipated]; omega

/-- Whether the grant can be taken back. [CC art. 242] «La concesión de la emancipación habrá de inscribirse en el Registro Civil, no produciendo entre tanto efectos contra terceros. Concedida la
    emancipación no podrá ser revocada.» Only the consent to an independent life can. -/
def Way.revocable : Way → Bool
  | .independentLife _ _ => true
  | _ => false

def bindsThirdParties (granted registered : Bool) : Bool := granted && registered

/-- What an emancipated minor does. [CC art. 246] «El mayor de edad puede realizar todos los actos de la vida civil, salvo las excepciones establecidas en casos especiales por este Código.» -/
inductive EmancipatedAct where
  | borrowMoney
  | sellOrCharge (realEstateBusinessOrExtraordinaryValue : Bool)
  | goToCourt
  | anyOther
  deriving DecidableEq, Repr

/-- Whose consent is needed.
    [CC art. 247] «hasta que llegue a la mayor edad no podrá el emancipado tomar dinero a préstamo, gravar o enajenar bienes inmuebles y establecimientos mercantiles o industriales u objetos de
    extraordinario valor sin consentimiento de sus progenitores y, a falta de ambos, sin el de su defensor judicial. El menor emancipado podrá por sí solo comparecer en juicio. Lo
    dispuesto en este artículo es aplicable también al menor que hubiere obtenido judicialmente el beneficio de la mayor edad.» -/
inductive Consent where
  | noneNeeded | parents | judicialDefender
  deriving DecidableEq, Repr

def EmancipatedAct.consent (a : EmancipatedAct) (aParentLives : Bool) : Consent :=
  match a with
  | .borrowMoney | .sellOrCharge true => if aParentLives then .parents else .judicialDefender
  | _ => .noneNeeded

/-- He may sue alone over the flat, but not sell it alone; and he may buy one alone, if he pays cash. -/
theorem court_yes_sale_no (p : Bool) :
    EmancipatedAct.consent .goToCourt p = .noneNeeded ∧ EmancipatedAct.consent (.sellOrCharge true) p ≠ .noneNeeded ∧
    EmancipatedAct.consent .anyOther p = .noneNeeded := by cases p <;> decide

/-- A married minor who sells common property of that kind: whether the parents (or defender) of the minor have to consent besides both spouses.
    [CC art. 248] «Para que el casado menor de edad pueda enajenar o gravar bienes inmuebles, establecimientos mercantiles u objetos de extraordinario valor que sean comunes, basta, si es mayor el otro
    cónyuge, el consentimiento de los dos; si también es menor, se necesitará además el de los progenitores o defensor judicial de uno y otro.» -/
def marriedMinorNeedsParents (otherSpouseOfAge : Bool) : Bool := !otherSpouseOfAge

/-- FINDING: the law on voluntary jurisdiction still sends the judge to articles that no longer speak of emancipation: [L:2015:15 art. 53] «por encontrarse en alguno de los supuestos previstos en el artículo
    320 del Código Civil» and «de acuerdo con lo previsto en el artículo 321 del Código Civil». The rules have stood in artt. 244 and 245 since Ley 8/2021. -/
theorem emancipation_cited_wrongly : (320, 321) ≠ ((244, 245) : Nat × Nat) := by decide

/-! ## The measures of support -/

/-- [CC art. 250] «Las medidas de apoyo para el ejercicio de la capacidad jurídica de las personas que lo precisen son, además de las de naturaleza voluntaria, la guarda de hecho, la curatela y el
    defensor judicial.» «La curatela es una medida formal de apoyo que se aplicará a quienes precisen el apoyo de modo continuado.» «El nombramiento de defensor judicial como medida formal de
    apoyo procederá cuando la necesidad de apoyo se precise de forma ocasional, aunque sea recurrente.» -/
inductive Measure where
  | voluntary
  | guardianInFact     -- guarda de hecho
  | curatorship        -- curatela
  | judicialDefender   -- defensor judicial
  deriving DecidableEq, Repr

/-- What there is around a person who needs support. -/
structure Situation where
  /-- Measures the person has set up, or a lasting power, and they are enough. -/
  voluntaryEnough : Bool
  /-- Somebody cares in fact, and that is enough. -/
  guardianEnough : Bool
  /-- The need is lasting, not occasional. -/
  continuous : Bool
  deriving DecidableEq, Repr

/-- The measure in question. The court comes last.
    [CC art. 249] «Las de origen legal o judicial solo procederán en defecto o insuficiencia de la voluntad de la persona de que se trate. Todas ellas deberán ajustarse a los principios de necesidad y
    proporcionalidad.»
    [CC art. 255] «Solo en defecto o por insuficiencia de estas medidas de naturaleza voluntaria, y a falta de guarda de hecho que suponga apoyo suficiente, podrá la autoridad judicial adoptar otras
    supletorias o complementarias.»
    [CC art. 269] «La autoridad judicial constituirá la curatela mediante resolución motivada cuando no exista otra medida de apoyo suficiente para la persona con discapacidad.»
    [CC art. 295] «5.º Cuando la persona con discapacidad requiera el establecimiento de medidas de apoyo de carácter ocasional, aunque sea recurrente.» The other cases of a judicial defender (conflict of
    interests, absence, interim administration) are not modelled. -/
def Situation.measure (s : Situation) : Measure :=
  if s.voluntaryEnough then .voluntary
  else if s.guardianEnough then .guardianInFact
  else if s.continuous then .curatorship
  else .judicialDefender

/-- No curatorship where the person's own arrangement, or a relative who cares, is enough. -/
theorem curatorship_is_last (s : Situation) (h : s.measure = .curatorship) :
    s.voluntaryEnough = false ∧ s.guardianEnough = false ∧ s.continuous = true := by
  rcases s with ⟨v, g, c⟩
  cases v <;> cases g <;> cases c <;> simp_all [Situation.measure]

/-- Contents that a judgment on support may have.
    [CC art. 269] «Sólo en los casos excepcionales en los que resulte imprescindible por las circunstancias de la persona con discapacidad, la autoridad judicial determinará en resolución motivada los
    actos concretos en los que el curador habrá de asumir la representación de la persona con discapacidad.» «En ningún caso podrá incluir la resolución judicial la mera privación de derechos.» -/
inductive Content where
  | assistance
  | representation (concreteActsNamed : Bool)
  | deprivationOfRights
  deriving DecidableEq, Repr

def Content.admitted (indispensable : Finding) : Content → Option Bool
  | .assistance => some true
  | .representation acts => if acts then indispensable.decide true false else some false
  | .deprivationOfRights => some false

/-- No finding on the person, however grave, lets a court take away rights. -/
theorem no_deprivation (f : Finding) : Content.admitted f .deprivationOfRights = some false := rfl

/-- Urgent support by the public body where there is no guardian in fact; it has to tell the prosecutor in hours.
    [CC art. 253] «Cuando una persona se encuentre en una situación que exija apoyo para el ejercicio de su capacidad jurídica de modo urgente y carezca de un guardador de hecho, el apoyo se prestará de
    modo provisional por la entidad pública que en el respectivo territorio tenga encomendada esta función. La entidad dará conocimiento de la situación al Ministerio Fiscal en el plazo de
    veinticuatro horas.» -/
def publicBodySupports (urgent hasGuardianInFact : Bool) : Bool := urgent && !hasGuardianInFact
def reportToProsecutorHours : Nat := 24

/-- Whether support for the time after majority can be ordered already.
    [CC art. 254] «Cuando se prevea razonablemente en los dos años anteriores a la mayoría de edad que un menor sujeto a patria potestad o a tutela pueda, después de alcanzada aquella, precisar de apoyo en
    el ejercicio de su capacidad jurídica, la autoridad judicial podrá acordar» «Estas medidas se adoptarán si el mayor de dieciséis años no ha hecho sus propias previsiones para cuando alcance
    la mayoría de edad.» -/
def orderBeforeMajority (birth on : Date) (ownArrangements : Bool) : Bool :=
  decide (16 ≤ completedAgeYears birth on) && !ofAge birth on && !ownArrangements

/-! ### Who may give support, and what they may not do -/

/-- [CC art. 250] «No podrán ejercer ninguna de las medidas de apoyo quienes, en virtud de una relación contractual, presten servicios asistenciales, residenciales o de naturaleza análoga a la persona que
    precisa el apoyo.» The Code has no exception, not even for one chosen by the person. -/
def careProviderExcluded (underContract : Bool) : Bool := underContract

inductive Dealing where
  | receiveGift (customaryOrSmall accountsApproved : Bool)
  | actInConflict
  | buyFromOrSellTo
  deriving DecidableEq, Repr

/-- [CC art. 251] «Se prohíbe a quien desempeñe alguna medida de apoyo: 1.º Recibir liberalidades de la persona que precisa el apoyo o de sus causahabientes, mientras que no se haya aprobado
    definitivamente su gestión, salvo que se trate de regalos de costumbre o bienes de escaso valor. 2.º Prestar medidas de apoyo cuando en el mismo acto intervenga en nombre propio o de un
    tercero y existiera conflicto de intereses. 3.º Adquirir por título oneroso bienes de la persona que precisa el apoyo o transmitirle por su parte bienes por igual título. En las medidas
    de apoyo voluntarias estas prohibiciones no resultarán de aplicación cuando el otorgante las haya excluido expresamente en el documento de constitución de dichas medidas.» -/
def Dealing.forbidden (d : Dealing) (m : Measure) (expresslyAllowed : Bool) : Bool :=
  if m == .voluntary && expresslyAllowed then false
  else match d with
    | .receiveGift small approved => !(small || approved)
    | .actInConflict | .buyFromOrSellTo => true

/-- Only the person's own deed lifts the prohibitions; for a curator or a guardian in fact nothing does. -/
theorem only_own_deed_lifts (d : Dealing) (m : Measure) (h : m ≠ .voluntary) : d.forbidden m true = d.forbidden m false := by
  cases m <;> simp_all [Dealing.forbidden]

/-! ### Lasting powers -/

/-- A power given in advance.
    [CC art. 256] «El poderdante podrá incluir una cláusula que estipule que el poder subsista si en el futuro precisa apoyo en el ejercicio de su capacidad.»
    [CC art. 257] «El poderdante podrá otorgar poder solo para el supuesto de que en el futuro precise apoyo en el ejercicio de su capacidad.»
    [CC art. 260] «Los poderes preventivos a que se refieren los artículos anteriores habrán de otorgarse en escritura pública.» -/
structure Power where
  publicDeed : Bool
  /-- Clause that it goes on when support is needed. -/
  continues : Bool
  /-- Given only for the case that support is needed. -/
  onlyForNeed : Bool
  /-- It covers all the business of the principal. -/
  general : Bool
  /-- The holder is the spouse or partner. -/
  toPartner : Bool
  /-- The principal wants it to go on when the life together ends. -/
  survivesEndOfCohabitation : Bool
  deriving DecidableEq, Repr

inductive Cohabitation where
  | goesOn | ended | endedByInternment
  deriving DecidableEq, Repr

/-- Whether the power can be used while the principal needs support, a curator with powers of representation having been named or not.
    [CC art. 258] «Los poderes a que se refieren los artículos anteriores mantendrán su vigencia pese a la constitución de otras medidas de apoyo en favor del poderdante, tanto si estas han sido
    establecidas judicialmente como si han sido previstas por el propio interesado. Cuando se hubieren otorgado a favor del cónyuge o de la pareja de hecho del poderdante, el cese de la
    convivencia producirá su extinción automática, salvo que medie voluntad contraria del otorgante o que el cese venga determinado por el internamiento de este.» «podrán solicitar
    judicialmente la extinción de los poderes preventivos, si en el apoderado concurre alguna de las causas previstas para la remoción del curador, salvo que el poderdante hubiera previsto
    otra cosa»
    [CC art. 1732] «El mandato se acaba:» «5.º Por la constitución en favor del mandante de la curatela representativa como medida de apoyo para el ejercicio de su capacidad jurídica, a salvo lo dispuesto en
    este Código respecto de los mandatos preventivos.» -/
def Power.usable (p : Power) (representativeCuratorship : Bool) (c : Cohabitation) : Bool :=
  if p.publicDeed && (p.continues || p.onlyForNeed) then
    !(p.toPartner && c == .ended && !p.survivesEndOfCohabitation)
  else !p.onlyForNeed && !representativeCuratorship

/-- An ordinary power ends when a representative curatorship is set up; a lasting one stays. -/
theorem lasting_power_survives (c : Cohabitation) :
    Power.usable ⟨true, true, false, true, false, false⟩ true c = true ∧ Power.usable ⟨true, false, false, true, false, false⟩ true c = false := by
  cases c <;> decide

/-- A partner put into an institution does not lose the partner's help; a separation ends it at once. -/
theorem internment_is_not_separation :
    Power.usable ⟨true, true, false, true, true, false⟩ false .endedByInternment = true ∧
    Power.usable ⟨true, true, false, true, true, false⟩ false .ended = false := by decide

/-- Whether the holder of the power is bound by the rules on curators, court authorisation included.
    [CC art. 259] «Cuando el poder contenga cláusula de subsistencia para el caso de que el poderdante precise apoyo en el ejercicio de su capacidad o se conceda solo para ese supuesto y, en ambos casos,
    comprenda todos los negocios del otorgante, el apoderado, sobrevenida la situación de necesidad de apoyo, quedará sujeto a las reglas aplicables a la curatela en todo aquello no previsto
    en el poder, salvo que el poderdante haya determinado otra cosa.»
    [CC art. 261] «El ejercicio de las facultades representativas será personal, sin perjuicio de la posibilidad de encomendar la realización de uno o varios actos concretos a terceras personas.» -/
def Power.curatorRules (p : Power) (needArisen principalSaidOtherwise matterSettledInPower : Bool) : Bool :=
  (p.continues || p.onlyForNeed) && p.general && needArisen && !principalSaidOtherwise && !matterSettledInPower

/-- FINDING: the rules on curators, with their court authorisation for sales, bind only the holder of a power that covers everything. A power that lists all but one of the assets escapes them, although the
    principal is just as exposed. -/
theorem special_power_escapes (p : Power) (n s m : Bool) : ({ p with general := false } : Power).curatorRules n s m = false := by
  simp [Power.curatorRules]

/-! ## Acts that need a court -/

/-- Kinds of property. The second kind holds shops and businesses, things of special personal meaning or extraordinary value, precious objects, and securities not listed. -/
inductive Property where
  | realEstate
  | businessOrPreciousOrUnlisted
  | listedSecurities
  | subscriptionRight
  | ordinaryMovable
  deriving DecidableEq, Repr

/-- The acts of art. 287, in its order.
    [CC art. 287] «El curador que ejerza funciones de representación de la persona que precisa el apoyo necesita autorización judicial para los actos que determine la resolución y, en todo caso, para los
    siguientes: 1.º Realizar actos de transcendencia personal o familiar cuando la persona afectada no pueda hacerlo por sí misma, todo ello a salvo lo dispuesto legalmente en materia de
    internamiento, consentimiento informado en el ámbito de la salud o en otras leyes especiales. 2.º Enajenar o gravar bienes inmuebles, establecimientos mercantiles o industriales, bienes o
    derechos de especial significado personal o familiar, bienes muebles de extraordinario valor, objetos preciosos y valores mobiliarios no cotizados en mercados oficiales de la persona con
    medidas de apoyo, dar inmuebles en arrendamiento por término inicial que exceda de seis años, o celebrar contratos o realizar actos que tengan carácter dispositivo y sean susceptibles de
    inscripción. Se exceptúa la venta del derecho de suscripción preferente de acciones.» «3.º Disponer a título gratuito de bienes o derechos de la persona con medidas de apoyo, salvo los que
    tengan escasa relevancia económica y carezcan de especial significado personal o familiar. 4.º Renunciar derechos, así como transigir o someter a arbitraje cuestiones relativas a los
    intereses de la persona cuya curatela ostenta, salvo que sean de escasa relevancia económica. No se precisará la autorización judicial para el arbitraje de consumo. 5.º Aceptar sin
    beneficio de inventario cualquier herencia o repudiar esta o las liberalidades. 6.º Hacer gastos extraordinarios en los bienes de la persona a la que presta apoyo. 7.º Interponer demanda en
    nombre de la persona a la que presta apoyo, salvo en los asuntos urgentes o de escasa cuantía.» «8.º Dar y tomar dinero a préstamo y prestar aval o fianza. 9.º Celebrar contratos de seguro
    de vida, renta vitalicia y otros análogos, cuando estos requieran de inversiones o aportaciones de cuantía extraordinaria.» -/
inductive Act where
  | personalOrFamily (personCanActAlone governedBySpecialLaw : Bool)
  | sellOrCharge (kind : Property)
  /-- Of real estate, for so many months at first. -/
  | lease (initialMonths : Nat)
  | otherRegistrableDisposal
  | gift (small personalMeaning : Bool)
  | waiveOrSettle (small : Bool)
  | consumerArbitration
  | acceptInheritance (withBenefitOfInventory : Bool)
  | refuseInheritanceOrGift
  | extraordinaryExpense
  | sue (urgentOrSmall : Bool)
  /-- The person asks for a review of the measures. -/
  | reviewOfSupport
  | lendBorrowOrGuarantee
  | lifeInsuranceOrAnnuity (extraordinaryAmount : Bool)
  /-- Partition of an inheritance or division of a common thing (art. 289). -/
  | partition
  /-- Anything else that the judgment does not name. -/
  | ordinary
  deriving DecidableEq, Repr

/-- Whether a curator with powers of representation needs the court beforehand. What the judgment adds is not in this list. Personal acts under a special law (health, internment) are for that law: `none`.
    [CC art. 287] «No será precisa la autorización judicial cuando la persona con discapacidad inste la revisión de la resolución judicial en que previamente se le hubiesen determinado los apoyos.»
    [CC art. 287] «La enajenación de los bienes mencionados en este párrafo se realizará mediante venta directa salvo que el Tribunal considere que es necesaria la enajenación en subasta judicial»
    [CC art. 289] «No necesitarán autorización judicial la partición de herencia o la división de cosa común realizada por el curador representativo, pero una vez practicadas requerirán aprobación
    judicial.» «salvo que se hubiera dispuesto otra cosa al hacer el nombramiento» (for a judicial defender) -/
def Act.needsCourt : Act → Option Bool
  | .personalOrFamily alone special => if special then none else some !alone
  | .sellOrCharge .realEstate | .sellOrCharge .businessOrPreciousOrUnlisted => some true
  | .sellOrCharge _ => some false
  | .lease m => some (decide (72 < m))
  | .otherRegistrableDisposal => some true
  | .gift small meaning => some !(small && !meaning)
  | .waiveOrSettle small => some !small
  | .consumerArbitration => some false
  | .acceptInheritance benefit => some !benefit
  | .refuseInheritanceOrGift | .extraordinaryExpense | .lendBorrowOrGuarantee => some true
  | .sue u => some !u
  | .reviewOfSupport => some false
  | .lifeInsuranceOrAnnuity x => some x
  | .partition | .ordinary => some false

def Act.needsApprovalAfterwards : Act → Bool
  | .partition => true
  | _ => false

/-- Six years to the day are free, a month more is not. -/
theorem lease_limit : Act.needsCourt (.lease 72) = some false ∧ Act.needsCourt (.lease 73) = some true := by decide

/-- A gift is free only if it is both small and without personal meaning; the old watch of the father needs a court. -/
theorem small_gift (s m : Bool) : Act.needsCourt (.gift s m) = some false ↔ s = true ∧ m = false := by cases s <;> cases m <;> decide

/-- Borrowing and guaranteeing have no small exception: a loan of one euro needs a court, a gift of one euro does not. -/
theorem no_small_loan : Act.needsCourt .lendBorrowOrGuarantee = some true ∧ Act.needsCourt (.gift true false) = some false := by decide

/-- How a guardian in fact may act for the person.
    [CC art. 263] «Quien viniere ejerciendo adecuadamente la guarda de hecho de una persona con discapacidad continuará en el desempeño de su función incluso si existen medidas de apoyo de naturaleza
    voluntaria o judicial, siempre que estas no se estén aplicando eficazmente.»
    [CC art. 264] «Cuando, excepcionalmente, se requiera la actuación representativa del guardador de hecho, este habrá de obtener la autorización para realizarla a través del correspondiente expediente de
    jurisdicción voluntaria, en el que se oirá a la persona con discapacidad.» «En todo caso, quien ejerza la guarda de hecho deberá recabar autorización judicial conforme a lo indicado en el
    párrafo anterior para prestar consentimiento en los actos enumerados en el artículo 287. No será necesaria autorización judicial cuando el guardador solicite una prestación económica a
    favor de la persona con discapacidad, siempre que esta no suponga un cambio significativo en la forma de vida de la persona, o realice actos jurídicos sobre bienes de esta que tengan escasa
    relevancia económica y carezcan de especial significado personal o familiar.» -/
inductive GuardianAct where
  | claimBenefit (changesWayOfLife : Bool)
  | smallAct (personalMeaning : Bool)
  | representation (a : Act)
  deriving DecidableEq, Repr

def GuardianAct.needsCourt : GuardianAct → Bool
  | .claimBenefit change => change
  | .smallAct meaning => meaning
  | .representation _ => true

/-- A curator with representation may sell listed shares alone, a guardian in fact may not: for him the authorisation is the rule. -/
theorem guardian_in_fact_is_tighter : Act.needsCourt (.sellOrCharge .listedSecurities) = some false ∧
    GuardianAct.needsCourt (.representation (.sellOrCharge .listedSecurities)) = true := by decide

/-- [CC art. 267] «La guarda de hecho se extingue: 1.º Cuando la persona a quien se preste apoyo solicite que este se organice de otro modo. 2.º Cuando desaparezcan las causas que la motivaron. 3.º Cuando el
    guardador desista de su actuación, en cuyo caso deberá ponerlo previamente en conocimiento de la entidad pública» «4.º Cuando, a solicitud del Ministerio Fiscal o de quien se interese
    por ejercer el apoyo de la persona bajo guarda, la autoridad judicial lo considere conveniente.» -/
def guardianInFactEnds (personAsks causesGone guardianStops courtEnds : Bool) : Bool := personAsks || causesGone || guardianStops || courtEnds

/-! ## The curator -/

/-- What stands against a person as curator.
    [CC art. 275] «Podrán ser curadores las personas mayores de edad que, a juicio de la autoridad judicial, sean aptas para el adecuado desempeño de su función. Asimismo, podrán ser curadores las fundaciones y
    demás personas jurídicas sin ánimo de lucro, públicas o privadas, entre cuyos fines figure la promoción de la autonomía y asistencia a las personas con discapacidad.»
    «No podrán ser curadores: 1.º Quienes hayan sido excluidos por la persona que precise apoyo. 2.º Quienes por resolución judicial estuvieran privados o suspendidos en el ejercicio de la patria potestad
    o, total o parcialmente, de los derechos de guarda y protección. 3.º Quienes hubieren sido legalmente removidos de una tutela, curatela o guarda anterior.»
    «La autoridad judicial no podrá nombrar curador, salvo circunstancias excepcionales debidamente motivadas, a las personas siguientes: 1.º A quien haya sido condenado por cualquier delito que haga suponer
    fundadamente que no desempeñará bien la curatela. 2.º A quien tenga conflicto de intereses con la persona que precise apoyo. 3.º Al administrador que hubiese sido sustituido en sus facultades de
    administración durante la tramitación del procedimiento concursal. 4.º A quien le sea imputable la declaración como culpable de un concurso, salvo que la curatela lo sea solamente de la
    persona.» -/
inductive Obstacle where
  | minorAge | excludedByPerson | parentalAuthorityLost | removedBefore | caresUnderContract
  | convicted | conflictOfInterests | replacedInInsolvency
  | culpableInsolvency (curatorshipOfPersonOnly : Bool)
  deriving DecidableEq, Repr

inductive Bar where
  | absolute | unlessExceptional | noBar
  deriving DecidableEq, Repr

def Obstacle.bar : Obstacle → Bar
  | .minorAge | .excludedByPerson | .parentalAuthorityLost | .removedBefore | .caresUnderContract => .absolute
  | .convicted | .conflictOfInterests | .replacedInInsolvency => .unlessExceptional
  | .culpableInsolvency personOnly => if personOnly then .noBar else .unlessExceptional

/-- The order without a proposal of the person.
    [CC art. 276] «En defecto de tal propuesta, la autoridad judicial nombrará curador: 1.º Al cónyuge, o a quien se encuentre en una situación de hecho asimilable, siempre que convivan con la persona que precisa el
    apoyo. 2.º Al hijo o descendiente. Si fueran varios, será preferido el que de ellos conviva con la persona que precisa el apoyo. 3.º Al progenitor o, en su defecto, ascendiente. Si fueren varios,
    será preferido el que de ellos conviva con la persona que precisa el apoyo. 4.º A la persona o personas que el cónyuge o la pareja conviviente o los progenitores hubieran dispuesto en testamento o
    documento público. 5.º A quien estuviera actuando como guardador de hecho. 6.º Al hermano, pariente o allegado que conviva con la persona que precisa la curatela. 7.º A una persona jurídica» -/
inductive Candidate where
  | partner (livesWith : Bool)
  | descendant (livesWith : Bool)
  | parent (livesWith : Bool)
  | remoterAscendant (livesWith : Bool)
  | namedByPartnerOrParents
  | guardianInFact
  | siblingRelativeOrFriend (livesWith : Bool)
  | legalPerson
  deriving DecidableEq, Repr

/-- The lower is asked first; `none`: not called by law. -/
def Candidate.rank : Candidate → Option Nat
  | .partner l => if l then some 10 else none
  | .descendant l => some (if l then 20 else 21)
  | .parent l => some (if l then 30 else 31)
  | .remoterAscendant l => some (if l then 32 else 33)
  | .namedByPartnerOrParents => some 40
  | .guardianInFact => some 50
  | .siblingRelativeOrFriend l => if l then some 60 else none
  | .legalPerson => some 70

/-- A spouse who lives elsewhere is not called at all, a child who lives elsewhere is; a sister must share the home. -/
theorem living_together : Candidate.rank (.partner false) = none ∧ Candidate.rank (.descendant false) ≠ none ∧
    Candidate.rank (.siblingRelativeOrFriend false) = none := by decide

/-- Whether the court is bound to the curator proposed by the person.
    [CC art. 271] «Cualquier persona mayor de edad o menor emancipada, en previsión de la concurrencia de circunstancias que puedan dificultarle el ejercicio de su capacidad jurídica en igualdad de condiciones con las
    demás, podrá proponer en escritura pública el nombramiento o la exclusión de una o varias personas determinadas para el ejercicio de la función de curador.»
    [CC art. 272] «La propuesta de nombramiento y demás disposiciones voluntarias a que se refiere el artículo anterior vincularán a la autoridad judicial al constituir la curatela. No obstante, la autoridad judicial
    podrá prescindir total o parcialmente de esas disposiciones voluntarias» «si existen circunstancias graves desconocidas por la persona que las estableció o alteración de las causas expresadas por
    ella o que presumiblemente tuvo en cuenta en sus disposiciones»
    [CC art. 276] «La autoridad judicial nombrará curador a quien haya sido propuesto» «salvo que concurra alguna de las circunstancias previstas en el párrafo segundo del artículo 272. La autoridad judicial estará
    también a lo dispuesto en el artículo 275.» «La autoridad judicial podrá alterar el orden del apartado anterior, una vez oída la persona que precise apoyo.» -/
def proposalBinds (publicDeed : Bool) (o : Option Obstacle) (graveUnknownOrChanged : Finding) : Option Bool :=
  if !publicDeed then some false
  else match o.map Obstacle.bar with
    | some .absolute => some false
    | some .unlessExceptional => none
    | _ => graveUnknownOrChanged.decide false true

/-! ### Terms -/

/-- Latest day of the next review.
    [CC art. 268] «Las medidas de apoyo adoptadas judicialmente serán revisadas periódicamente en un plazo máximo de tres años. No obstante, la autoridad judicial podrá, de manera excepcional y motivada, en el procedimiento
    de provisión o, en su caso, de modificación de apoyos, establecer un plazo de revisión superior que no podrá exceder de seis años. Sin perjuicio de lo anterior, las medidas de apoyo adoptadas
    judicialmente se revisarán, en todo caso, ante cualquier cambio en la situación de la persona que pueda requerir una modificación de dichas medidas.» -/
def reviewYears (ordered : Nat) (exceptionalReasoned : Bool) : Nat := min ordered (if exceptionalReasoned then 6 else 3)
def reviewUntil (measure : Date) (ordered : Nat) (exceptionalReasoned : Bool) : Date := civilExpiry measure (.years (reviewYears ordered exceptionalReasoned))

/-- No measure of a court is for life. -/
theorem never_for_life (n : Nat) (x : Bool) : reviewYears n x ≤ 6 := by cases x <;> simp [reviewYears] <;> omega

/-- [CC art. 279] «El interesado que alegue causa de excusa deberá hacerlo dentro del plazo de quince días a contar desde que tuviera conocimiento del nombramiento. Si la causa fuera sobrevenida podrá hacerlo en cualquier
    momento.» -/
def excuseUntil (knew : Date) : Date := civilExpiry knew (.days 15)

/-- Only for a curator with powers of representation.
    [CC art. 285] «El curador con facultades representativas estará obligado a hacer inventario del patrimonio de la persona en cuyo favor se ha establecido el apoyo dentro del plazo de sesenta días, a contar desde aquel en que
    hubiese tomado posesión de su cargo.» «podrá prorrogar el plazo»
    [CC art. 286] «En el caso de que el curador no incluya en el inventario los créditos que tenga contra la persona a la que presta apoyo, se entenderá que renuncia a ellos.» -/
def inventoryUntil (tookOffice : Date) (representative : Bool) : Option Date := if representative then some (civilExpiry tookOffice (.days 60)) else none

/-- [CC art. 291] «La curatela se extingue de pleno derecho por la muerte o declaración de fallecimiento de la persona con medidas de apoyo. Asimismo, la curatela se extingue por resolución judicial cuando ya no sea precisa esta
    medida de apoyo o cuando se adopte una forma de apoyo más adecuada para la persona sometida a curatela.»
    [CC art. 292] «El curador, sin perjuicio de la obligación de rendición periódica de cuentas que en su caso le haya impuesto la autoridad judicial, al cesar en sus funciones deberá rendir ante ella la cuenta general justificada de su administración en el plazo de tres meses, prorrogables por el tiempo que fuere necesario si concurre justa causa. La acción para
    exigir la rendición de esta cuenta prescribe a los cinco años, contados desde la terminación del plazo establecido para efectuarla.» Without an extension. -/
def accountsUntil (ceased : Date) : Date := civilExpiry ceased (.months 3)
def accountsActionUntil (ceased : Date) : Date := civilExpiry (accountsUntil ceased) (.years 5)

/-- [CC art. 294] «El curador responderá de los daños que hubiese causado por su culpa o negligencia a la persona a la que preste apoyo. La acción para reclamar esta responsabilidad prescribe a los tres años contados desde la rendición
    final de cuentas.» While no final accounts are given the time does not run. -/
def liabilityUntil (finalAccounts : Option Date) : Option Date := finalAccounts.map (civilExpiry · (.years 3))

theorem terms_example : accountsUntil ⟨2026, 11, 30⟩ = ⟨2027, 2, 28⟩ ∧ accountsActionUntil ⟨2026, 11, 30⟩ = ⟨2032, 2, 28⟩ ∧
    liabilityUntil none = none := by decide

/-- What the opposition of anybody concerned does to the file of voluntary jurisdiction, and how long provisional measures last then.
    [L:2015:15 art. 42-bis-b] «La oposición de la persona con discapacidad a cualquier tipo de apoyo, la oposición del Ministerio Fiscal o la oposición de cualquiera de los interesados en la adopción de las medidas de apoyo solicitadas
    pondrá fin al expediente, sin perjuicio de que la autoridad judicial pueda adoptar provisionalmente las medidas de apoyo de aquella o de su patrimonio que considere convenientes. Dichas medidas
    podrán mantenerse por un plazo máximo de treinta días, siempre que con anterioridad no se haya presentado la correspondiente demanda de adopción de medidas de apoyo en juicio contencioso.»
    «No se considerará oposición a los efectos señalados en el párrafo anterior la relativa únicamente a la designación como curador de una persona concreta.» -/
/- The thirty days below hold if no claim in contentious proceedings has been filed before they are over. -/
def oppositionEndsFile (onlyAgainstTheCuratorNamed : Bool) : Bool := !onlyAgainstTheCuratorNamed
def provisionalUntilAtMost (adopted : Date) : Date := civilExpiry adopted (.days 30)

/-! ## Contracts and payments without support -/

/-- How the contract was made. -/
structure Unsupported where
  /-- Measures for contracts of this kind were in place, and were needed. -/
  measuresInPlace : Bool
  /-- The other party knew of them when the contract was made, or took unfair advantage of the disability in another way. -/
  otherKnewOrProfited : Bool
  deriving DecidableEq, Repr

inductive Claimant where
  | person
  /-- Heirs, in what is left of the time. -/
  | heirs
  /-- The one who should have given support. -/
  | supporter
  | otherParty
  deriving DecidableEq, Repr

/-- Whether the contract can be annulled for want of support.
    [CC art. 1302] «Los contratos celebrados por personas con discapacidad provistas de medidas de apoyo para el ejercicio de su capacidad de contratar prescindiendo de dichas medidas cuando fueran precisas, podrán ser anulados por ellas,
    con el apoyo que precisen. También podrán ser anulados por sus herederos durante el tiempo que faltara para completar el plazo, si la persona con discapacidad hubiere fallecido antes del transcurso del
    tiempo en que pudo ejercitar la acción. Los contratos mencionados en el párrafo anterior también podrán ser anulados por la persona a la que hubiera correspondido prestar el apoyo. En este caso, la
    anulación solo procederá cuando el otro contratante fuera conocedor de la existencia de medidas de apoyo en el momento de la contratación o se hubiera aprovechado de otro modo de la situación de
    discapacidad obteniendo de ello una ventaja injusta.» «Los contratantes no podrán alegar la minoría de edad ni la falta de apoyo de aquel con el que contrataron» -/
def Unsupported.annulledBy (u : Unsupported) : Claimant → Bool
  | .person | .heirs => u.measuresInPlace
  | .supporter => u.measuresInPlace && u.otherKnewOrProfited
  | .otherParty => false

/-- The good faith of the other party stops the supporter, not the person. -/
theorem good_faith_stops_supporter_only : Unsupported.annulledBy ⟨true, false⟩ .person = true ∧ Unsupported.annulledBy ⟨true, false⟩ .supporter = false := by decide

/-- FINDING: annulment for want of support is only for persons for whom measures are in place. One who needed support as much, but for whom nothing had been arranged, has no action on this ground, even against a party who took unfair
    advantage; what remains are the general defects of consent. [CC art. 1302] «celebrados por personas con discapacidad provistas de medidas de apoyo» -/
theorem nobody_annuls_without_measures (k : Bool) (c : Claimant) : Unsupported.annulledBy ⟨false, k⟩ c = false := by cases c <;> cases k <;> rfl

/-- Last day of the action for annulment.
    [CC art. 1301] «La acción de nulidad caducará a los cuatro años. Ese tiempo empezará a correr:» «3.º Cuando la acción se refiera a los contratos celebrados por los menores, desde que salieren de la patria potestad o la tutela. 4.º Cuando la
    acción se refiera a los contratos celebrados por personas con discapacidad prescindiendo de las medidas de apoyo previstas cuando fueran precisas, desde la celebración del contrato.» -/
def minorAnnulmentUntil (leftAuthority : Date) : Date := civilExpiry leftAuthority (.years 4)
def unsupportedAnnulmentUntil (contract : Date) : Date := civilExpiry contract (.years 4)

/-- A minor's contract never lapses before that of a person with disability made on the same day. -/
theorem minor_has_longer (contract left : Date) (hc : Real contract) (hl : Real left) (h : contract ≤ left) :
    unsupportedAnnulmentUntil contract ≤ minorAnnulmentUntil left := addMonths_mono_start _ _ hc hl h _

/-- The minor in person, from majority. `none`: emancipated but not of age. The article below says majority; [CC art. 247] «La emancipación habilita al menor para regir su persona y bienes como si fuera mayor».
    [CC art. 1302] «Los contratos celebrados por menores de edad podrán ser anulados por sus representantes legales o por ellos cuando alcancen la mayoría de edad. Se exceptúan aquellos que puedan celebrar válidamente por sí mismos.» -/
def minorMayAnnulHimself (birth left on : Date) (emancipated : Bool) : Option Bool :=
  if ¬ on ≤ minorAnnulmentUntil left then some false
  else if ofAge birth on then some true
  else if emancipated then none else some false

/-- FINDING: the two articles do not fit for a minor emancipated early. The four years run from the day the minor leaves parental authority. Art. 1302 lets the minor act from majority, art. 247 treats the
    emancipated as if of age; if the first is taken at its word, up to two of the four years pass while neither the minor nor a legal representative can act. Born on 1 March 2008 and emancipated on
    1 March 2024: open on 28 February 2026, and the last day is in any case 1 March 2028. One who stays under authority until majority has until 1 March 2030. -/
theorem emancipation_halves_the_action :
    minorMayAnnulHimself ⟨2008, 3, 1⟩ ⟨2024, 3, 1⟩ ⟨2026, 2, 28⟩ true = none ∧ minorMayAnnulHimself ⟨2008, 3, 1⟩ ⟨2024, 3, 1⟩ ⟨2026, 3, 1⟩ true = some true ∧
    minorAnnulmentUntil ⟨2024, 3, 1⟩ = ⟨2028, 3, 1⟩ ∧ minorAnnulmentUntil ⟨2026, 3, 1⟩ = ⟨2030, 3, 1⟩ := by decide

/-- What has to be given back when the contract falls.
    [CC art. 1304] «Cuando la nulidad proceda de la minoría de edad, el contratante menor no estará obligado a restituir sino en cuanto se enriqueció con la prestación recibida. Esta regla será aplicable cuando la nulidad proceda de haber
    prescindido de las medidas de apoyo establecidas cuando fueran precisas, siempre que el contratante con derecho a la restitución fuera conocedor de la existencia de medidas de apoyo en el momento de la contratación o
    se hubiera aprovechado de otro modo de la situación de discapacidad obteniendo de ello una ventaja injusta.» -/
def toReturn (minor otherKnewOrProfited : Bool) (received stillEnriching : Nat) : Nat :=
  if minor || otherKnewOrProfited then min received stillEnriching else received

/-- What was spent uselessly is lost to the other party in the case of a minor; a person with disability owes it to a party in good faith. -/
theorem wasted_money (r : Nat) : toReturn true false r 0 = 0 ∧ toReturn false true r 0 = 0 ∧ toReturn false false r 0 = r := by simp [toReturn]

/-- How much of a payment discharges the debtor.
    [CC art. 1163] «El pago hecho a una persona menor de edad será válido en cuanto se hubiere convertido en su utilidad. Esta regla también será aplicable a los pagos realizados a una persona con discapacidad con medidas de apoyo establecidas para
    recibirlo y que actúe sin dichos apoyos, en caso de que el deudor o la persona que realice el pago conociera de la existencia de medidas de apoyo en el momento de la contratación o se hubiera aprovechado de otro
    modo de la situación de discapacidad obteniendo de ello una ventaja injusta.» -/
def discharged (minor supportForReceiving payerKnewOrProfited : Bool) (paid useful : Nat) : Nat :=
  if minor || (supportForReceiving && payerKnewOrProfited) then min paid useful else paid

theorem discharge_at_most_paid (m s k : Bool) (p u : Nat) : discharged m s k p u ≤ p := by
  unfold discharged; split <;> omega

/-! ## Leftovers of the old system -/

/-- Who can be under guardianship (*tutela*) now. [CC art. 199] «Quedan sujetos a tutela: 1.º Los menores no emancipados en situación de desamparo. 2.º Los menores no emancipados no sujetos a patria potestad.» -/
def underGuardianship (minor emancipated unprotected noParentalAuthority : Bool) : Bool := minor && !emancipated && (unprotected || noParentalAuthority)

/-- Nobody of age can be under guardianship any more: support measures have taken its place. -/
theorem no_guardianship_of_adults (e u n : Bool) : underGuardianship false e u n = false := by simp [underGuardianship]

end SpanishLaw.Family.CapacitySupport
