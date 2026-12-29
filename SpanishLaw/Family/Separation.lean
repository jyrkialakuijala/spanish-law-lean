import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Separation and divorce

Civil Code, artt. 81-107: ways to separate and divorce, the three months, the agreement on the effects (*convenio regulador*), custody and
visits, use of the family home, pets, the pension for economic imbalance, provisional measures. The title of the Code
to which these articles belong is the same in all Spain, its rules on matrimonial property excepted: see `Marriage.governedByCode`.

COVERS CC 81-107
COVERS L:2000:1 771-771
LEFT OUT CC 107: applicable law in international cases
LEFT OUT CC 103: the list of provisional measures; only their beginning and end are modelled
LEFT OUT L:2000:1 771: procedure of the hearing; only the thirty days of section 5
LEFT OUT L:2000:1 777: only the thresholds before judge and clerk
LEFT OUT BOE-A-1862-4073 54: only competence of the notary and the lawyer
-/

namespace SpanishLaw.Family.Separation

open SpanishLaw.Core

/-! ## The way: before a judge, or by deed or before the clerk of the court -/

inductive Action where
  | separation
  | divorce
  deriving DecidableEq, Repr

/-- Who asks. -/
inductive Request where
  | joint             -- both, or one with the consent of the other
  | unilateral
  deriving DecidableEq, Repr

/-- Children who keep the case before the judge. Whose children is not said in art. 81; for divorce the same facts decide. -/
structure Children where
  unemancipatedMinors : Bool
  /-- Adults for whom a court has set support measures attributed to their parents. -/
  adultsSupportedByParents : Bool
  deriving DecidableEq, Repr

/-- [CC art. 81] «Se decretará judicialmente la separación cuando existan hijos menores no emancipados o hijos mayores respecto de los que se
    hayan establecido judicialmente medidas de apoyo atribuidas a sus progenitores, cualquiera que sea la forma de celebración del matrimonio»
    [CC art. 86] «Se decretará judicialmente el divorcio, cualquiera que sea la forma de celebración del matrimonio, a petición de uno solo de
    los cónyuges, de ambos o de uno con el consentimiento del otro, cuando concurran los requisitos y circunstancias exigidos en el artículo
    81.» -/
def Children.needJudge (c : Children) : Bool := c.unemancipatedMinors || c.adultsSupportedByParents

/-- Bodies that can pronounce or record a separation or divorce. -/
inductive Body where
  | judge
  | courtClerk
  | notary
  /-- A diplomatic or consular officer acting as notary. -/
  | consul
  deriving DecidableEq, Repr

/-- Whether the body can deal with the request, the time apart.
    [CC art. 82] «1. Los cónyuges podrán acordar su separación de mutuo acuerdo transcurridos tres meses desde la celebración del matrimonio
    mediante la formulación de un convenio regulador ante el letrado de la Administración de Justicia o en escritura pública ante Notario» «Los
    funcionarios diplomáticos o consulares, en ejercicio de las funciones notariales que tienen atribuidas, no podrán autorizar la escritura
    pública de separación.» «2. No será de aplicación lo dispuesto en este artículo cuando existan hijos en la situación a la que se refiere el
    artículo anterior.»
    [CC art. 87] «Los cónyuges también podrán acordar su divorcio de mutuo acuerdo mediante la formulación de un convenio regulador ante el
    Secretario judicial o en escritura pública ante Notario, en la forma y con el contenido regulado en el artículo 82, debiendo concurrir los
    mismos requisitos y circunstancias exigidas en él. Los funcionarios diplomáticos o consulares, en ejercicio de las funciones notariales que
    tienen atribuidas, no podrán autorizar la escritura pública de divorcio.»
    Not modelled: whether spouses without such children who agree can still choose the judge. -/
def Body.open (b : Body) (r : Request) (c : Children) : Bool :=
  match b with
  | .judge => true
  | .courtClerk | .notary => r == .joint && !c.needJudge
  | .consul => false

/-- One spouse alone, or one minor child who is not emancipated, closes the notary's door; the judge's is always open. -/
theorem notary_only_when (r : Request) (c : Children) :
    Body.open .notary r c = true ↔ r = .joint ∧ c.unemancipatedMinors = false ∧ c.adultsSupportedByParents = false := by
  cases r <;> cases c with | mk a b => cases a <;> cases b <;> decide

/-! ### The three months -/

/-- The facts on which a request may do without the three months.
    [CC art. 81] «No será preciso el transcurso de este plazo para la interposición de la demanda cuando se acredite la existencia de un riesgo
    para la vida, la integridad física, la libertad, la integridad moral o libertad e indemnidad sexual del cónyuge demandante o de los hijos
    de ambos o de cualquiera de los miembros del matrimonio.» The exception stands in number 2.º, on the request of one spouse alone. -/
def exemptFromWaiting (b : Body) (r : Request) (riskShown : Bool) : Bool := b == .judge && r == .unilateral && riskShown

/-- Whether a request made on day `on` is in time.
    [CC art. 81] «1.º A petición de ambos cónyuges o de uno con el consentimiento del otro, una vez transcurridos tres meses desde la
    celebración del matrimonio.» «2.º A petición de uno solo de los cónyuges, una vez transcurridos tres meses desde la celebración del
    matrimonio.»
    Reading adopted: the months have passed when their last day is over. No reason for the separation or the divorce is asked. -/
def inTime (b : Body) (r : Request) (riskShown : Bool) (married on : Date) : Bool :=
  exemptFromWaiting b r riskShown || decide (civilExpiry married (.months 3) < on)

/-- A request once in time stays in time. -/
theorem inTime_mono (b : Body) (r : Request) (k : Bool) (m d e : Date) (h : d ≤ e) (hd : inTime b r k m d = true) :
    inTime b r k m e = true := by
  simp only [inTime, Bool.or_eq_true, decide_eq_true_eq] at *
  exact hd.imp id fun x => Date.lt_of_lt_of_le x h

/-- FINDING: the exception for danger to life or freedom belongs only to the spouse who sues alone. The same two spouses who agree must wait,
    and the notary knows no exception: agreement makes the way out longer. -/
theorem agreement_loses_the_exception (m d : Date) (h : ¬ civilExpiry m (.months 3) < d) :
    inTime .judge .unilateral true m d = true ∧ inTime .judge .joint true m d = false ∧ inTime .notary .joint true m d = false := by
  simp [inTime, exemptFromWaiting, h]

theorem three_months_example :
    inTime .notary .joint false ⟨2026, 11, 30⟩ ⟨2027, 2, 28⟩ = false ∧ inTime .notary .joint false ⟨2026, 11, 30⟩ ⟨2027, 3, 1⟩ = true := by
  decide

/-! ### The deed -/

/-- Conditions of the deed or of the record before the clerk.
    [CC art. 82] «Los cónyuges deberán intervenir en el otorgamiento de modo personal, sin perjuicio de que deban estar asistidos por letrado en
    ejercicio, prestando su consentimiento ante el letrado de la Administración de Justicia o notario. Igualmente los hijos mayores o menores
    emancipados deberán otorgar el consentimiento ante el letrado de la Administración de Justicia o Notario respecto de las medidas que les
    afecten por carecer de ingresos propios y convivir en el domicilio familiar.»
    [BOE-A-1862-4073 art. 54] «Los cónyuges deberán estar asistidos en el otorgamiento de la escritura pública de Letrado en ejercicio.» -/
structure Deed where
  bothInPerson : Bool
  lawyer : Bool
  unequivocalWill : Bool
  agreementOnEffects : Bool
  /-- For each adult or emancipated child with no income of his own living in the family home whom a measure affects: did he consent? -/
  dependentChildrenConsent : List Bool
  deriving DecidableEq, Repr

def Deed.complete (d : Deed) : Bool :=
  d.bothInPerson && d.lawyer && d.unequivocalWill && d.agreementOnEffects && d.dependentChildrenConsent.all id

/-- One adult child who lives at home without income and refuses can stop the deed. -/
theorem child_can_stop_deed (d : Deed) (h : false ∈ d.dependentChildrenConsent) : d.complete = false := by
  have : d.dependentChildrenConsent.all id = false := by simp only [List.all_eq_false]; exact ⟨false, h, by simp⟩
  simp [Deed.complete, this]

/-- Notaries who can receive the deed. [BOE-A-1862-4073 art. 54] «Deberán prestar su consentimiento ante el Notario del último domicilio común o el
    del domicilio o residencia habitual de cualquiera de los solicitantes.» -/
def notaryCompetent (ofLastCommonHome ofHomeOrResidenceOfOne : Bool) : Bool := ofLastCommonHome || ofHomeOrResidenceOfOne

/-! ## The agreement on the effects -/

/-- What the agreement must settle, where it applies.
    [CC art. 90] «deberá contener, al menos y siempre que fueran aplicables, los siguientes extremos: a) El cuidado de los hijos sujetos a la
    patria potestad de ambos, el ejercicio de ésta y, en su caso, el régimen de comunicación y estancia de los hijos con el progenitor que no
    viva habitualmente con ellos. b) Si se considera necesario, el régimen de visitas y comunicación de los nietos con sus abuelos, teniendo en
    cuenta, siempre, el interés de aquéllos. b) bis El destino de los animales de compañía, en caso de que existan» «c) La atribución del uso
    de la vivienda y ajuar familiar. d) La contribución a las cargas del matrimonio y alimentos, así como sus bases de actualización y garantías
    en su caso. e) La liquidación, cuando proceda, del régimen económico del matrimonio. f) La pensión que conforme al artículo 97
    correspondiere satisfacer, en su caso, a uno de los cónyuges.» -/
inductive Item where
  | childCare
  | grandparents
  | pets
  | homeUse
  | burdensAndSupport
  | liquidation
  | pension
  deriving DecidableEq, Repr

/-- The items that apply and that the agreement does not settle. -/
def missingItems (applicable settled : List Item) : List Item := applicable.filter fun i => !settled.contains i

theorem nothing_missing_iff (applicable settled : List Item) :
    missingItems applicable settled = [] ↔ ∀ i ∈ applicable, i ∈ settled := by
  simp [missingItems, List.filter_eq_nil_iff]

/-- How bad a term is for a person, as assessed. -/
inductive Harm where
  | none
  | harmful        -- dañoso
  | grave          -- gravemente perjudicial
  deriving DecidableEq, Repr

/-- The assessment of the terms of an agreement. -/
structure Assessment where
  forChildren : Harm
  forASpouse : Harm
  /-- Gravely harmful to the welfare of the pets. -/
  gravelyForPets : Bool
  deriving DecidableEq, Repr

/-- [CC art. 90] «serán aprobados por el juez salvo si son dañosos para los hijos o gravemente perjudiciales para uno de los cónyuges. Si
    fueran gravemente perjudiciales para el bienestar de los animales de compañía, la autoridad judicial ordenará las medidas a adoptar, sin
    perjuicio del convenio aprobado.» -/
def judgeApproves (a : Assessment) : Bool := a.forChildren == .none && a.forASpouse != .grave

/-- The notary or the clerk goes on with the deed. Reading adopted: art. 90 names one threshold, harm or grave prejudice, for a spouse and for the
    children alike.
    [CC art. 90] «considerasen que, a su juicio, alguno de ellos pudiera ser dañoso o gravemente perjudicial para uno de los cónyuges o para los
    hijos mayores o menores emancipados afectados, o gravemente perjudiciales para el bienestar de los animales de compañía, lo advertirán a los
    otorgantes y darán por terminado el expediente. En este caso, los cónyuges sólo podrán acudir ante el juez para la aprobación de la propuesta de
    convenio regulador.»
    [L:2000:1 art. 777] «alguno de los acuerdos del convenio pudiera ser dañoso o gravemente perjudicial para uno de los cónyuges o para los hijos
    mayores o menores emancipados afectados, lo advertirá a los otorgantes y dará por terminado el procedimiento» -/
def notaryGoesOn (a : Assessment) : Bool := a.forChildren == .none && a.forASpouse == .none && !a.gravelyForPets

/-- What the notary lets pass the judge approves. -/
theorem notary_stricter (a : Assessment) (h : notaryGoesOn a = true) : judgeApproves a = true := by
  simp only [notaryGoesOn, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  simp [judgeApproves, h.1.1, h.1.2]

/-- FINDING: a term that is harmful, but not gravely, to one of the spouses ends the proceeding before the notary; the judge to whom the spouses
    are then sent must approve it. (Under the reading of `notaryGoesOn`. The words could also be shared out, harm for the children and grave prejudice for a spouse; then there
    is no gap: [CC art. 90] «dañoso o gravemente perjudicial para uno de los cónyuges o para los hijos».) -/
theorem harmful_to_spouse_gap :
    let a : Assessment := ⟨.none, .harmful, false⟩
    notaryGoesOn a = false ∧ judgeApproves a = true := by decide

/-- The judge can approve visits of the grandchildren with their grandparents only if these were heard and agree.
    [CC art. 90] «Si las partes proponen un régimen de visitas y comunicación de los nietos con los abuelos, el juez podrá aprobarlo previa audiencia de los
    abuelos en la que estos presten su consentimiento.» -/
def grandparentVisitsApprovable (heard consent : Bool) : Bool := heard && consent

/-- How a later change comes about. -/
inductive Change where
  /-- A paper of the spouses, without approval or form. -/
  | privatePaper
  /-- A new agreement before the clerk of the court or in a public deed, with all that art. 82 asks for. -/
  | formalAgreement
  /-- A new agreement approved by the judge. -/
  | approvedByJudge
  /-- By decision of the judge, without agreement. -/
  | byJudge
  deriving DecidableEq, Repr

/-- A later change of what was settled. `none`: a finding is missing, or the articles do not name the case (a judge who changes, or approves a change of,
    what was agreed without him).
    [CC art. 90] «podrán ser modificadas judicialmente o por nuevo convenio aprobado por el juez, cuando así lo aconsejen las nuevas necesidades de los
    hijos o el cambio de las circunstancias de los cónyuges» «Las medidas que hubieran sido convenidas ante el letrado de la Administración de Justicia
    o en escritura pública podrán ser modificadas por un nuevo acuerdo, sujeto a los mismos requisitos exigidos en este Código.»
    [CC art. 91] «Estas medidas podrán ser modificadas cuando se alteren sustancialmente las circunstancias.» -/
def mayModify (settledBy : Body) (c : Change) (circumstancesChanged : Finding) : Option Bool :=
  match settledBy, c with
  | .consul, _ => none
  | _, .privatePaper => some false
  | .judge, .formalAgreement => some false
  | .judge, _ => circumstancesChanged.decide true false
  | _, .formalAgreement => some true
  | _, _ => none

/-- A private paper of the spouses changes nothing, whoever settled the measures; a deed changes what was settled in a deed, not what a judge settled. -/
theorem private_paper_changes_nothing (b : Body) (h : b ≠ .consul) (f : Finding) :
    mayModify b .privatePaper f = some false ∧ mayModify .judge .formalAgreement f = some false ∧
    mayModify .notary .formalAgreement f = some true := by
  cases b <;> simp_all [mayModify]

/-! ## When the effects begin and end -/

/-- Day from which the separation or divorce has effect.
    [CC art. 83] «Los efectos de la separación matrimonial se producirán desde la firmeza de la sentencia o decreto que así la declare o desde la
    manifestación del consentimiento de ambos cónyuges otorgado en escritura pública conforme a lo dispuesto en el artículo 82.»
    [CC art. 89] «Los efectos de la disolución del matrimonio por divorcio se producirán desde la firmeza de la sentencia o decreto que así lo
    declare o desde la manifestación del consentimiento de ambos cónyuges otorgado en escritura pública conforme a lo dispuesto en el artículo 87.» -/
def effectiveFrom (b : Body) (consentInDeed : Date) (finalDecision : Option Date) : Option Date :=
  match b with
  | .notary => some consentInDeed
  | .judge | .courtClerk => finalDecision
  | .consul => none

/-- Against third parties in good faith the entry in the civil register counts.
    [CC art. 83] «sin que, hasta que esta tenga lugar, se produzcan plenos efectos frente a terceros de buena fe»
    [CC art. 89] «No perjudicará a terceros de buena fe sino a partir de su respectiva inscripción en el Registro Civil.» -/
def bindsThirdParty (registered goodFaith : Bool) : Bool := registered || !goodFaith

/-- What separation and divorce end.
    [CC art. 83] «producen la suspensión de la vida común de los casados y cesa la posibilidad de vincular bienes del otro cónyuge en el ejercicio
    de la potestad doméstica»
    [CC art. 85] «El matrimonio se disuelve, sea cual fuere la forma y el tiempo de su celebración, por la muerte o la declaración de fallecimiento
    de uno de los cónyuges y por el divorcio.»
    [CC art. 95] «producirán, respecto de los bienes del matrimonio, la disolución o extinción del régimen económico matrimonial» -/
inductive Effect where
  | marriageDissolved
  | lifeTogetherSuspended
  | householdPowerOverOtherAssetsEnds
  | propertyRegimeEnds
  deriving DecidableEq, Repr

def Action.has : Action → Effect → Bool
  | .separation, .marriageDissolved => false
  | _, _ => true

/-- The separated are still married and the property regime is over all the same. -/
theorem separated_not_free :
    Action.has .separation .marriageDissolved = false ∧ Action.has .separation .propertyRegimeEnds = true := by decide

/-- What reconciliation undoes.
    [CC art. 84] «La reconciliación pone término al procedimiento de separación y deja sin efecto ulterior lo resuelto en él, pero ambos cónyuges
    separadamente deberán ponerlo en conocimiento del Juez que entienda o haya entendido en el litigio. Ello no obstante, mediante resolución
    judicial, serán mantenidas o modificadas las medidas adoptadas en relación a los hijos, cuando exista causa que lo justifique. Cuando la
    separación hubiere tenido lugar sin intervención judicial, en la forma prevista en el artículo 82, la reconciliación deberá formalizase en
    escritura pública o acta de manifestaciones.»
    [CC art. 88] «La acción de divorcio se extingue por la muerte de cualquiera de los cónyuges y por su reconciliación, que deberá ser expresa
    cuando se produzca después de interpuesta la demanda. La reconciliación posterior al divorcio no produce efectos legales, si bien los
    divorciados podrán contraer entre sí nuevo matrimonio.» -/
def reconciliationUndoes (a : Action) (alreadyPronounced : Bool) : Bool :=
  match a with
  | .separation => true
  | .divorce => !alreadyPronounced

/-- Form of the reconciliation, by the articles quoted at `reconciliationUndoes`. Not modelled: the notice to the judge and, for third parties, the entry in the civil register. -/
def reconciliationFormKept (a : Action) (separatedWithoutJudge claimFiled : Bool) (inDeedOrRecord express : Bool) : Bool :=
  match a with
  | .separation => !separatedWithoutJudge || inDeedOrRecord
  | .divorce => !claimFiled || express

theorem divorce_is_final : reconciliationUndoes .divorce true = false ∧ reconciliationUndoes .separation true = true := by decide

/-! ## Children -/

/-- What bars joint custody. (A judgment of the Constitutional Court of 2012 annulled a word in number 8 of art. 92; the wording quoted in this section is from 2021.)
    [CC art. 92] «7. No procederá la guarda conjunta cuando cualquiera de los progenitores esté incurso en un proceso penal iniciado por intentar
    atentar contra la vida, la integridad física, la libertad, la integridad moral o la libertad e indemnidad sexual del otro cónyuge o de los
    hijos que convivan con ambos. Tampoco procederá cuando el juez advierta, de las alegaciones de las partes y las pruebas practicadas, la
    existencia de indicios fundados de violencia doméstica o de género. Se apreciará también a estos efectos la existencia de malos tratos a animales, o la
    amenaza de causarlos, como medio para controlar o victimizar a cualquiera de estas personas.»
    [CC art. 94] «No procederá el establecimiento de un régimen de visita o estancia, y si existiera se suspenderá, respecto del progenitor que esté
    incurso en un proceso penal iniciado por atentar contra la vida, la integridad física, la libertad, la integridad moral o la libertad e
    indemnidad sexual del otro cónyuge o sus hijos. Tampoco procederá cuando la autoridad judicial advierta, de las alegaciones de las partes y las
    pruebas practicadas, la existencia de indicios fundados de violencia doméstica o de género.» -/
structure Violence where
  criminalProceeding : Bool
  foundedSigns : Bool
  /-- In prison, on remand or by final judgment, for one of these offences. -/
  inPrisonForIt : Bool
  deriving DecidableEq, Repr

/-- What stands against joint custody. Reading adopted: a parent in prison for such an offence, whom art. 92 does not name, is barred like one who is prosecuted. -/
def Violence.bars (v : Violence) : Bool := v.criminalProceeding || v.foundedSigns || v.inPrisonForIt

/-- Whether joint custody can be ordered. In number 8 the Constitutional Court annulled a word in 2012; the wording quoted here is from 2021 and no longer has it. The agreement of the parents needs approval like every other: `harmful` says whether it harms the children.
    [CC art. 90] «serán aprobados por el juez salvo si son dañosos para los hijos»
    [CC art. 92] «5. Se acordará el ejercicio compartido de la guarda y custodia de los hijos cuando así lo soliciten los padres en la propuesta de
    convenio regulador o cuando ambos lleguen a este acuerdo en el transcurso del procedimiento.» «8. Excepcionalmente, aun cuando no se den los
    supuestos del apartado cinco de este artículo, el Juez, a instancia de una de las partes, con informe del Ministerio Fiscal, podrá acordar la
    guarda y custodia compartida fundamentándola en que solo de esta forma se protege adecuadamente el interés superior del menor.» -/
def jointCustody (v : Violence) (bothAgree : Bool) (harmful : Finding) (oneAsks prosecutorHeard : Bool) (onlyWayForChild : Finding) : Option Bool :=
  if v.bars then some false
  else if bothAgree then harmful.decide false true
  else if oneAsks && prosecutorHeard then onlyWayForChild.decide true false
  else some false

/-- The bar is absolute for joint custody: agreement of the parents does not lift it. -/
theorem no_joint_custody_with_violence (v : Violence) (h : v.bars = true) (a o p : Bool) (g f : Finding) :
    jointCustody v a g o p f = some false := by simp [jointCustody, h]

/-- Without agreement and without a request nobody imposes joint custody: the judge does not order it of his own motion. -/
theorem no_joint_custody_unasked (v : Violence) (p : Bool) (g f : Finding) : jointCustody v false g false p f = some false := by
  simp [jointCustody]

/-- What the parents may agree on parental authority: who exercises it, in the agreement on the effects; they cannot give it up.
    [CC art. 92] «4. Los padres podrán acordar en el convenio regulador o el Juez podrá decidir, en beneficio de los hijos, que la patria potestad sea ejercida total o
    parcialmente por uno de los cónyuges.» That the authority itself does not end by agreement: `Parenthood.EndOfAuthority.ends`. -/
def authorityClauseAllowed (givesUpAuthorityItself inAgreementOnEffects : Bool) : Bool := !givesUpAuthorityItself && inAgreementOnEffects

/-- Whether visits can be set for the parent.
    [CC art. 94] «No obstante, la autoridad judicial podrá establecer un régimen de visita, comunicación o estancia en resolución motivada en el
    interés superior del menor o en la voluntad, deseos y preferencias del mayor con discapacidad necesitado de apoyos y previa evaluación de la
    situación de la relación paternofilial. No procederá en ningún caso el establecimiento de un régimen de visitas respecto del progenitor en
    situación de prisión, provisional o por sentencia firme, acordada en procedimiento penal por los delitos previstos en el párrafo anterior.» -/
def visits (v : Violence) (reasonedInChildsInterest : Finding) : Option Bool :=
  if v.inPrisonForIt then some false
  else if v.criminalProceeding || v.foundedSigns then reasonedInChildsInterest.decide true false
  else some true

/-- Pending proceedings bar joint custody without exception, visits only until a judge gives reasons; prison bars both. -/
theorem custody_stricter_than_visits :
    let v : Violence := ⟨true, true, false⟩
    jointCustody v true .denied true true .established = some false ∧ visits v .established = some true ∧
    visits ⟨true, true, true⟩ .established = some false := by decide

/-- Duties toward children do not end with the marriage. (The annulled word in art. 92, see `Violence`, was in number 8.)
    [CC art. 92] «1. La separación, la nulidad y el divorcio no eximen a los padres de sus obligaciones para con los hijos.»
    [CC art. 93] «Si convivieran en el domicilio familiar hijos mayores de edad o emancipados que carecieran de ingresos propios, el Juez, en la
    misma resolución, fijará los alimentos que sean debidos conforme a los artículos 142 y siguientes de este Código.» Whether the judgment sets
    support for a child. -/
def supportInJudgment (minorNotEmancipated livesInFamilyHome ownIncome : Bool) : Bool :=
  minorNotEmancipated || (livesInFamilyHome && !ownIncome)

/-! ## Pets -/

/-- [CC art. 94-bis] «La autoridad judicial confiará para su cuidado a los animales de compañía a uno o ambos cónyuges, y determinará, en su caso, la
    forma en la que el cónyuge al que no se le hayan confiado podrá tenerlos en su compañía, así como el reparto de las cargas asociadas al
    cuidado del animal, todo ello atendiendo al interés de los miembros de la familia y al bienestar del animal, con independencia de la
    titularidad dominical de este y de a quién le haya sido confiado para su cuidado.» Who keeps the pet; `none`: not assessed. -/
def petGoesTo (interestOfFamilyAndPet : Option (List (Fin 2))) (_owner : Option (Fin 2)) : Option (List (Fin 2)) := interestOfFamilyAndPet

/-- Ownership does not decide where the pet lives. -/
theorem owner_irrelevant (i : Option (List (Fin 2))) (a b : Option (Fin 2)) : petGoesTo i a = petGoesTo i b := rfl

/-! ## The family home -/

/-- The children in common when the marriage breaks. Adults count as minors where their disability calls for it.
    [CC art. 96] «los hijos comunes mayores de edad que al tiempo de la nulidad, separación o divorcio estuvieran en una situación de discapacidad que
    hiciera conveniente la continuación en el uso de la vivienda familiar, se equiparan a los hijos menores que se hallen en similar situación» -/
inductive HomeSituation where
  /-- Minor children, all in the care of one spouse. -/
  | minorsWithOneSpouse
  /-- Some children with each. -/
  | childrenSplit
  /-- Minor children in the joint custody of both. -/
  | jointCustody
  /-- No children. -/
  | noChildren
  /-- Only children of full age without a disability that calls for the use of the home. -/
  | adultChildrenOnly
  deriving DecidableEq, Repr

/-- To whom the use of the home goes. -/
inductive HomeUse where
  /-- As the spouses agreed, once the court approved it. -/
  | asAgreed
  /-- To the minor children and the spouse with whom they stay, until all are of full age. -/
  | childrenAndCarer
  /-- The court decides what is right. -/
  | courtDecides
  /-- To the spouse who does not own it, for a time the court fixes. -/
  | nonOwnerForATime
  /-- No attribution under this rule: the title decides. -/
  | noAttribution
  deriving DecidableEq, Repr

/-- `none`: a finding is missing, or the article does not name the case.
    [CC art. 96] «1. En defecto de acuerdo de los cónyuges aprobado por la autoridad judicial, el uso de la vivienda familiar y de los objetos de uso
    ordinario de ella corresponderá a los hijos comunes menores de edad y al cónyuge en cuya compañía queden, hasta que todos aquellos alcancen
    la mayoría de edad.» «Cuando algunos de los hijos queden en la compañía de uno de los cónyuges y los restantes en la del otro, la autoridad
    judicial resolverá lo procedente. 2. No habiendo hijos, podrá acordarse que el uso de tales bienes corresponda al cónyuge no titular por el
    tiempo que prudencialmente se fije siempre que, atendidas las circunstancias, lo hicieran aconsejable y su interés fuera el más necesitado de
    protección.» -/
def homeUse (approvedAgreement : Bool) (s : HomeSituation) (nonOwnerNeedsProtectionMost : Finding) : Option HomeUse :=
  if approvedAgreement then some .asAgreed
  else match s with
    | .minorsWithOneSpouse => some .childrenAndCarer
    | .childrenSplit => some .courtDecides
    | .noChildren => nonOwnerNeedsProtectionMost.decide .nonOwnerForATime .noAttribution
    | .jointCustody | .adultChildrenOnly => none

/-- FINDING: art. 96 has a rule for minor children and one for the case that there are no children; for a couple whose children are all of full age
    it gives none, nor for minor children in joint custody, a regime that art. 92 knows. (Reading: the words [CC art. 96] «No habiendo hijos» are taken literally, and children in joint custody stay in the
    company of both.) The support due to such children is all it mentions: [CC art. 96] «las necesidades de vivienda de los que carezcan de independencia
    económica se atenderán según lo previsto en el Título VI de este Libro, relativo a los alimentos entre parientes» -/
theorem home_without_rule (f : Finding) :
    homeUse false .adultChildrenOnly f = none ∧ homeUse false .jointCustody f = none ∧
    (homeUse false .noChildren .established).isSome = true := ⟨rfl, rfl, rfl⟩

/-- Last day of the use by the children: the youngest comes of age. A child with a disability can have it for longer, for a term set by the court.
    [CC art. 96] «Si entre los hijos menores hubiera alguno en una situación de discapacidad que hiciera conveniente la continuación en el uso de
    la vivienda familiar después de su mayoría de edad, la autoridad judicial determinará el plazo de duración de ese derecho, en función de las
    circunstancias concurrentes.» -/
def childrenUseEnds : List Date → Option Date
  | [] => none
  | b :: bs =>
      match childrenUseEnds bs with
      | none => some (b.addYears 18)
      | some d => some (Date.max (b.addYears 18) d)

/-- As long as one child is a minor the use goes on: no eighteenth birthday comes after its end. -/
theorem use_lasts_for_all (bs : List Date) (e : Date) (h : childrenUseEnds bs = some e) : ∀ b ∈ bs, b.addYears 18 ≤ e := by
  induction bs generalizing e with
  | nil => simp
  | cons c bs ih =>
      intro b hb
      cases hc : childrenUseEnds bs with
      | none =>
          have : bs = [] := by
            cases bs with
            | nil => rfl
            | cons x xs => simp only [childrenUseEnds] at hc; split at hc <;> cases hc
          subst this
          simp only [childrenUseEnds, Option.some.injEq] at h
          simp only [List.mem_singleton] at hb
          subst hb h; exact Date.le_refl _
      | some d =>
          simp only [childrenUseEnds, hc, Option.some.injEq] at h
          subst h
          rcases List.mem_cons.1 hb with rfl | hb
          · exact Date.le_max_left _ _
          · exact Date.le_trans (ih d hc b hb) (Date.le_max_right _ _)

/-- Whether the owner can dispose of the home whose use was attributed.
    [CC art. 96] «3. Para disponer de todo o parte de la vivienda y bienes indicados cuyo uso haya sido atribuido conforme a los párrafos anteriores, se
    requerirá el consentimiento de ambos cónyuges o, en su defecto, autorización judicial.» -/
def mayDisposeOfHome (bothConsent courtAuthorises : Bool) : Bool := bothConsent || courtAuthorises

/-- Whether the buyer is safe although the disposal lacked the consent.
    [CC art. 96] «La manifestación errónea o falsa del disponente sobre el uso de la vivienda no perjudicará al adquirente de buena fe.» «Esta
    restricción en la facultad dispositiva sobre la vivienda familiar se hará constar en el Registro de la Propiedad.» The statement must have been
    made: silence of the seller is not covered by these words. -/
def buyerProtected (wrongStatementMade buyerInGoodFaith : Bool) : Bool := wrongStatementMade && buyerInGoodFaith

/-! ## Pension for economic imbalance -/

inductive Break where
  | separation
  | divorce
  | nullity
  deriving DecidableEq, Repr

inductive Compensation where
  /-- Temporary or indefinite pension, or a single payment. -/
  | forImbalance
  /-- Indemnity of the spouse in good faith in a void marriage. -/
  | indemnity
  | nothing
  deriving DecidableEq, Repr

/-- What the spouse can ask. `imbalance`: both an imbalance against the other's position and a worsening against the situation in the marriage.
    [CC art. 97] «El cónyuge al que la separación o el divorcio produzca un desequilibrio económico en relación con la posición del otro, que implique
    un empeoramiento en su situación anterior en el matrimonio, tendrá derecho a una compensación que podrá consistir en una pensión temporal o por
    tiempo indefinido, o en una prestación única, según se determine en el convenio regulador o en la sentencia.»
    [CC art. 98] «El cónyuge de buena fe cuyo matrimonio haya sido declarado nulo tendrá derecho a una indemnización si ha existido convivencia
    conyugal, atendidas las circunstancias previstas en el artículo 97.» -/
def compensation (b : Break) (imbalance goodFaith : Finding) (livedTogether : Bool) : Option Compensation :=
  match b with
  | .separation | .divorce => imbalance.decide .forImbalance .nothing
  | .nullity => if livedTogether then goodFaith.decide .indemnity .nothing else some .nothing

/-- In a void marriage the imbalance is no condition, in the other two good faith is none. -/
theorem compensation_conditions (i j g k : Finding) (l m : Bool) :
    compensation .nullity i g l = compensation .nullity j g l ∧ compensation .divorce i g l = compensation .divorce i k m := ⟨rfl, rfl⟩

/-- Events after the pension was fixed.
    [CC art. 101] «El derecho a la pensión se extingue por el cese de la causa que lo motivó, por contraer el acreedor nuevo matrimonio o por vivir
    maritalmente con otra persona. El derecho a la pensión no se extingue por el solo hecho de la muerte del deudor. No obstante, los herederos de
    éste podrán solicitar del Juez la reducción o supresión de aquélla, si el caudal hereditario no pudiera satisfacer las necesidades de la deuda o
    afectara a sus derechos en la legítima.» -/
inductive PensionEvent where
  | causeCeased
  | creditorRemarries
  | creditorLivesWithAnother
  | debtorRemarries
  | debtorDies
  deriving DecidableEq, Repr

def endsPension : PensionEvent → Bool
  | .causeCeased | .creditorRemarries | .creditorLivesWithAnother => true
  | .debtorRemarries | .debtorDies => false

/-- Whether the heirs of the debtor may ask for a cut. -/
def heirsMayAskCut (estateCannotPay affectsForcedShare : Bool) : Bool := estateCannotPay || affectsForcedShare

/-- Whether a fixed pension can be changed. For a pension agreed before clerk or notary the article names only a new agreement: `none` without one.
    [CC art. 100] «Fijada la pensión y las bases de su actualización en la sentencia de separación o de divorcio, sólo podrá ser modificada por
    alteraciones en la fortuna de uno u otro cónyuge que así lo aconsejen. La pensión y las bases de actualización fijadas en el convenio regulador
    formalizado ante el Secretario judicial o Notario podrán modificarse mediante nuevo convenio, sujeto a los mismos requisitos exigidos en este
    Código.» -/
def pensionMayChange (fixedByJudgment : Bool) (fortuneChanged : Finding) (newFormalAgreement : Bool) : Option Bool :=
  if fixedByJudgment then fortuneChanged.decide true false else if newFormalAgreement then some true else none

/-- What can take the place of the pension, at any time and only by agreement.
    [CC art. 99] «En cualquier momento podrá convenirse la sustitución de la pensión fijada judicialmente o por convenio regulador formalizado conforme al
    artículo 97 por la constitución de una renta vitalicia, el usufructo de determinados bienes o la entrega de un capital en bienes o en
    dinero.» -/
inductive Substitute where
  | lifeAnnuity
  | usufruct
  | capital
  deriving DecidableEq, Repr

/-! ## Provisional effects -/

/-- What the admission of a claim of nullity, separation or divorce brings by law, without a decision.
    [CC art. 102] «Admitida la demanda de nulidad, separación o divorcio, se producen, por ministerio de la Ley, los efectos siguientes: 1.° Los
    cónyuges podrán vivir separados y cesa la presunción de convivencia conyugal. 2.° Quedan revocados los consentimientos y poderes que
    cualquiera de los cónyuges hubiera otorgado al otro. Asimismo, salvo pacto en contrario, cesa la posibilidad de vincular los bienes privativos
    del otro cónyuge en el ejercicio de la potestad doméstica.»
    [CC art. 106] «Los efectos y medidas previstos en este capítulo terminan, en todo caso, cuando sean sustituidos por los de la sentencia
    estimatoria o se ponga fin al procedimiento de otro modo. La revocación de consentimientos y poderes se entiende definitiva.» -/
inductive Stage where
  | beforeAdmission
  | pending
  | endedWithoutJudgment   -- withdrawn, dismissed, reconciled
  deriving DecidableEq, Repr

/-- A power one spouse had given the other before the claim is still in force. -/
def powerStands : Stage → Bool
  | .beforeAdmission => true
  | .pending | .endedWithoutJudgment => false

def mayLiveApart : Stage → Bool
  | .pending => true
  | .beforeAdmission | .endedWithoutJudgment => false

/-- When the proceeding ends without a judgment the permission to live apart ends with it; the powers do not come back. -/
theorem revocation_outlives_proceeding :
    mayLiveApart .endedWithoutJudgment = mayLiveApart .beforeAdmission ∧
    powerStands .endedWithoutJudgment ≠ powerStands .beforeAdmission := by decide

/-- Last day to file the claim after measures were granted before it, in days of the calendar.
    [CC art. 104] «Estos efectos y medidas sólo subsistirán si, dentro de los treinta días siguientes a contar desde que fueron inicialmente
    adoptados, se presenta la demanda ante el Juez o Tribunal competente.» -/
def claimAfterMeasuresCivil (granted : Date) : Date := civilExpiry granted (.days 30)

/-- The same term as a term of procedure.
    [L:2000:1 art. 771] «Los efectos y medidas acordados de conformidad con lo dispuesto en este artículo sólo subsistirán si, dentro de los treinta días
    siguientes a su adopción se presenta la demanda de nulidad, separación o divorcio.» -/
def claimAfterMeasuresCourt (p : Place) (granted : Date) : Date := courtDaysExpiry p false granted 30

/-- FINDING: the same thirty days stand in the Civil Code and in the law of civil procedure. Counted as each act counts they end two weeks
    apart in an ordinary month, and six weeks apart in July. Which count holds the texts do not say; who files within the shorter is safe under both. -/
theorem thirty_days_twice :
    claimAfterMeasuresCivil ⟨2026, 9, 1⟩ = ⟨2026, 10, 1⟩ ∧ claimAfterMeasuresCourt .plain ⟨2026, 9, 1⟩ = ⟨2026, 10, 14⟩ ∧
    claimAfterMeasuresCivil ⟨2026, 7, 10⟩ = ⟨2026, 8, 9⟩ ∧ claimAfterMeasuresCourt .plain ⟨2026, 7, 10⟩ = ⟨2026, 9, 21⟩ := by decide

/-- Whether a spouse who left home broke the duty to live together.
    [CC art. 105] «No incumple el deber de convivencia el cónyuge que sale del domicilio conyugal por una causa razonable y en el plazo de treinta
    días presenta la demanda o solicitud a que se refieren los artículos anteriores.» -/
def leavingExcused (reasonableCause : Finding) (left filed : Date) : Option Bool :=
  if civilExpiry left (.days 30) < filed then some false else reasonableCause.decide true false

/-- The choice in a void marriage in which one spouse alone was in bad faith.
    [CC art. 95] «Si la sentencia de nulidad declarara la mala fe de uno solo de los cónyuges, el que hubiere obrado de buena fe podrá optar por aplicar en
    la liquidación del régimen económico matrimonial las disposiciones relativas al régimen de participación y el de mala fe no tendrá derecho a
    participar en las ganancias obtenidas por su consorte.» -/
def mayChooseParticipation (badFaithA badFaithB : Bool) : Option (Fin 2) :=
  match badFaithA, badFaithB with
  | true, false => some 1
  | false, true => some 0
  | _, _ => none

/-- Support measures for a child who is not yet of age, set in the judgment.
    [CC art. 91] «Cuando al tiempo de la nulidad, separación o divorcio existieran hijos comunes mayores de dieciséis años que se hallasen en situación de
    necesitar medidas de apoyo por razón de su discapacidad, la sentencia correspondiente, previa audiencia del menor, resolverá también sobre el
    establecimiento y modo de ejercicio de éstas, las cuáles, en su caso, entrarán en vigor cuando el hijo alcance los dieciocho años de edad.» -/
def childSupportMeasuresFrom (birth judgment : Date) : Option Date :=
  if 16 ≤ completedAgeYears birth judgment ∧ completedAgeYears birth judgment < 18 then some (birth.addYears 18) else none

/-- Decided at sixteen, in force at eighteen; at fourteen there is nothing to decide yet, and for an adult the ordinary procedure is open. -/
theorem child_support_measures_example :
    childSupportMeasuresFrom ⟨2009, 5, 4⟩ ⟨2026, 3, 1⟩ = some ⟨2027, 5, 4⟩ ∧ childSupportMeasuresFrom ⟨2011, 5, 4⟩ ⟨2026, 3, 1⟩ = none ∧
    childSupportMeasuresFrom ⟨2005, 5, 4⟩ ⟨2026, 3, 1⟩ = none := by decide

end SpanishLaw.Family.Separation
