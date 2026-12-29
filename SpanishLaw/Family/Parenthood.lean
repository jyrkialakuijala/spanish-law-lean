import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Parents and children: filiation, parental authority, adoption, assisted reproduction

Civil Code, artt. 108-141, 154-161, 169-170, 175-180, and the law on assisted reproduction (Ley 14/2006). What parents can do with the property
of their children is in `ActsForOthers`. The rules of the Code hold where no regional civil law has its own: ask through `CivilLaw.answer`.

COVERS CC 108-141
COVERS CC 154-161
COVERS CC 169-170
COVERS CC 175-180
COVERS L:2006:14 5-10
COVERS L:2015:15 37-37
LEFT OUT CC 109: surnames
LEFT OUT CC 113: proof of filiation
LEFT OUT CC 114: correction of entries in the register
LEFT OUT CC 122: naming of the other parent in a recognition
LEFT OUT CC 134: effect of a claim on a contrary filiation
LEFT OUT CC 155: duties of children; no rule on validity, time or amounts
LEFT OUT CC 158: measures a judge can take for a child; only their list
LEFT OUT CC 160: visits to a parent in prison
LEFT OUT CC 176: assessment of suitability
LEFT OUT CC 178: effects on kinship, in `Kinship`; agreed contact with the family of origin
LEFT OUT CC 179: exclusion of an adoptive parent
LEFT OUT L:2006:14 5: confidentiality and registers of donors
LEFT OUT L:2015:15 37: course of the file when parents claim that their assent is needed
LEFT OUT L:2006:14 7, 8: general reference to the civil laws; the paper signed by a man who is not married, for the register
-/

namespace SpanishLaw.Family.Parenthood

open SpanishLaw.Core

/-- Of age on a day. [CC art. 240] «La mayor edad empieza a los dieciocho años cumplidos.» -/
def ofAge (birth on : Date) (years : Nat) : Bool := decide ((years : Int) ≤ completedAgeYears birth on)

/-! ## The presumption of paternity in marriage -/

/-- Whether the child is presumed to be the husband's. `ended`: dissolution, or separation in law or in fact, whichever came first.
    [CC art. 116] «Se presumen hijos del marido los nacidos después de la celebración del matrimonio y antes de los trescientos días siguientes a su
    disolución o a la separación legal o de hecho de los cónyuges.»
    Reading adopted: a birth on the day of the marriage counts as after it; one on the three hundredth day no longer comes before the three
    hundred days. -/
def presumedHusbands (married : Date) (ended : Option Date) (birth : Date) : Bool :=
  decide (married ≤ birth) && match ended with
    | none => true
    | some e => decide (birth < e.addDays 300)

/-- A later end of the marriage never takes the presumption away. -/
theorem presumption_mono (m b e f : Date) (h : e.addDays 300 ≤ f.addDays 300) (hp : presumedHusbands m (some e) b = true) :
    presumedHusbands m (some f) b = true := by
  simp only [presumedHusbands, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨hp.1, Date.lt_of_lt_of_le hp.2 h⟩

/-- Facts on which the husband can destroy the presumption by a declaration.
    [CC art. 117] «Nacido el hijo dentro de los ciento ochenta días siguientes a la celebración del matrimonio, podrá el marido destruir la
    presunción mediante declaración auténtica en contrario formalizada dentro de los seis meses siguientes al conocimiento del parto. Se
    exceptúan los casos en que hubiere reconocido la paternidad expresa o tácitamente o hubiese conocido el embarazo de la mujer con
    anterioridad a la celebración del matrimonio, salvo que, en este último supuesto, la declaración auténtica se hubiera formalizado con el
    consentimiento de ambos, antes del matrimonio o después del mismo, dentro de los seis meses siguientes al nacimiento del hijo.» -/
structure Denial where
  married : Date
  birth : Date
  knewOfBirth : Date
  declared : Date
  recognizedPaternity : Bool
  knewOfPregnancyBeforeMarriage : Bool
  bothConsent : Bool

def Denial.destroysPresumption (d : Denial) : Bool :=
  decide (d.married ≤ d.birth) && decide (d.birth ≤ d.married.addDays 180) && !d.recognizedPaternity &&
    (if d.knewOfPregnancyBeforeMarriage then d.bothConsent && decide (d.declared ≤ civilExpiry d.birth (.months 6))
     else decide (d.declared ≤ civilExpiry d.knewOfBirth (.months 6)))

/-- For a child born later than 180 days after the wedding the declaration is of no use; the husband must sue. -/
theorem later_child_needs_action (d : Denial) (h : ¬ d.birth ≤ d.married.addDays 180) : d.destroysPresumption = false := by
  simp [Denial.destroysPresumption, h]

/-- The spouse of the mother. Art. 108 treats all married parents alike, but the presumption of art. 116 still speaks of the husband only. For the wife of the
    mother there is no presumption by law: she must declare her consent under the special law, and only for children of assisted reproduction.
    [CC art. 108] «Es matrimonial cuando los progenitores están casados entre sí.»
    [L:2006:14 art. 7] «3. Cuando la mujer estuviere casada, y no separada legalmente o de hecho, con otra mujer, esta última podrá manifestar conforme a
    lo dispuesto en la Ley del Registro Civil que consiente en que se determine a su favor la filiación respecto al hijo nacido de su cónyuge.» -/
inductive SpouseOfMother where
  | husband
  | wife
  deriving DecidableEq, Repr

/-- Filiation without recognition or judgment. `inPresumptionTime`: born in the time of art. 116 (`presumedHusbands`), which goes on for a while after a separation;
    `separated`: in law or in fact. -/
def filiationOfSpouse (s : SpouseOfMother) (inPresumptionTime separated consentDeclared : Bool) : Bool :=
  match s with
  | .husband => inPresumptionTime
  | .wife => inPresumptionTime && !separated && consentDeclared

/-- FINDING: see `SpouseOfMother`: born in marriage and without any declaration, the child has a second parent by presumption of law only if the mother is
    married to a man. -/
theorem no_presumption_for_wife (sep : Bool) :
    filiationOfSpouse .husband true sep false = true ∧ filiationOfSpouse .wife true sep false = false := by cases sep <;> decide

/-- Filiation by consent of both though the presumption fails. [CC art. 118] «Aun faltando la presunción de paternidad del marido por causa de la
    separación legal o de hecho de los cónyuges, podrá inscribirse la filiación como matrimonial si concurre el consentimiento de ambos.»
    [CC art. 119] «La filiación adquiere el carácter de matrimonial desde la fecha del matrimonio de los progenitores cuando éste tenga lugar con
    posterioridad al nacimiento del hijo siempre que el hecho de la filiación quede determinado legalmente»
    [CC art. 115] «La filiación matrimonial materna y paterna quedará determinada legalmente: 1.° Por la inscripción del nacimiento junto con la del
    matrimonio de los padres. 2.° Por sentencia firme.» From when the filiation is matrimonial; `none`: not at all. -/
def matrimonialSince (birth : Date) (parentsMarried : Option Date) (determined : Bool) : Option Date :=
  if determined then parentsMarried.map (Date.max birth) else none

/-! ## Filiation outside marriage: recognition -/

/-- [CC art. 120] «La filiación no matrimonial quedará determinada legalmente: 1.º En el momento de la inscripción del nacimiento, por la declaración
    conforme realizada por el padre o progenitor no gestante en el correspondiente formulario oficial a que se refiere la legislación del Registro
    Civil. 2.º Por el reconocimiento ante el Encargado del Registro Civil, en testamento o en otro documento público. 3.º Por resolución recaída
    en expediente tramitado con arreglo a la legislación del Registro Civil. 4.º Por sentencia firme. 5.º Respecto de la madre o progenitor gestante,
    cuando se haga constar su filiación en la inscripción de nacimiento practicada dentro de plazo» -/
inductive Form where
  | officialForm
  | beforeRegistrar
  | will
  | otherPublicDocument
  | privateDocument
  deriving DecidableEq, Repr

def Form.sufficient : Form → Bool
  | .privateDocument => false
  | _ => true

/-- The child at the time of the recognition. -/
inductive Child where
  | minor
  | adult
  | dead
  deriving DecidableEq, Repr

/-- The consents of those concerned. -/
structure Consents where
  /-- The child of full age, expressly or tacitly. -/
  child : Bool
  /-- The legal representative of the minor, expressly. -/
  representative : Bool
  /-- The court, after hearing the prosecutor and the known parent. -/
  court : Bool
  /-- The descendants of a dead child. -/
  descendants : Bool
  deriving DecidableEq, Repr

/-- Whether a recognition is valid and has effect.
    [CC art. 121] «El reconocimiento otorgado por menores no emancipados necesitará para su validez aprobación judicial con audiencia del Ministerio
    Fiscal.»
    [CC art. 123] «El reconocimiento de un hijo mayor de edad no producirá efectos sin su consentimiento expreso o tácito.»
    [CC art. 124] «La eficacia del reconocimiento de la persona menor de edad requerirá el consentimiento expreso de su representante legal o la
    aprobación judicial con audiencia del Ministerio Fiscal y del progenitor legalmente conocido. No será necesario el consentimiento o la aprobación
    si el reconocimiento se hubiere efectuado en testamento o dentro del plazo establecido para practicar la inscripción del nacimiento.»
    [CC art. 126] «El reconocimiento del ya fallecido sólo surtirá efecto si lo consintieren sus descendientes por sí o por sus representantes legales.»
    Not modelled: recognition by a person with support measures; a minor whose parents are close kin (`incest`). -/
def recognitionEffective (f : Form) (byUnemancipatedMinor courtApprovedMinor : Bool) (c : Child) (withinBirthEntryTerm : Bool) (k : Consents) : Bool :=
  f.sufficient && (!byUnemancipatedMinor || courtApprovedMinor) &&
    match c with
    | .adult => k.child
    | .minor => k.representative || k.court || f == .will || withinBirthEntryTerm
    | .dead => k.descendants

/-- No recognition, not even one in a will, has effect on an adult child against the child's will. A judgment is another matter. -/
theorem adult_child_must_consent (f : Form) (m a w : Bool) (k : Consents) (h : k.child = false) :
    recognitionEffective f m a .adult w k = false := by simp [recognitionEffective, h]

/-- In a will the recognition of a minor needs nobody's consent. -/
theorem recognition_in_will (k : Consents) (w : Bool) : recognitionEffective .will false false .minor w k = true := by
  simp [recognitionEffective, Form.sufficient]

/-- Last day on which the mother can have the entry of the father suspended.
    [CC art. 124] «La inscripción de la filiación del padre o progenitor no gestante así practicada podrá suspenderse a simple petición de la madre o
    progenitor gestante durante el año siguiente al nacimiento. Si el padre o progenitor no gestante solicitara la confirmación de la inscripción,
    será necesaria la aprobación judicial con audiencia del Ministerio Fiscal.» -/
def suspensionUntil (birth : Date) : Date := civilExpiry birth (.years 1)

/-- The second filiation where the parents are siblings or in the direct line by blood.
    [CC art. 125] «legalmente determinada la filiación respecto de uno, solo podrá quedar determinada legalmente respecto del otro previa autorización
    judicial, que se otorgará con audiencia del Ministerio Fiscal, cuando convenga al interés del menor. El menor podrá, alcanzada la mayoría de
    edad, invalidar mediante declaración auténtica esta última determinación si no la hubiere consentido.» -/
def incest (firstDetermined courtAuthorises : Bool) : Bool := !firstDetermined || courtAuthorises

/-- A parent who has no authority still owes care and support.
    [CC art. 110] «Aunque no ostenten la patria potestad, ambos progenitores están obligados a velar por los hijos menores y a prestarles alimentos.»
    [CC art. 111] «Quedará excluido de la patria potestad y demás funciones tuitivas y no ostentará derechos por ministerio de la Ley respecto del hijo o de
    sus descendientes, o en sus herencias, el progenitor: 1.° Cuando haya sido condenado a causa de las relaciones a que obedezca la generación,
    según sentencia penal firme. 2.° Cuando la filiación haya sido judicialmente determinada contra su oposición.» «Quedarán siempre a salvo las
    obligaciones de velar por los hijos y prestarles alimentos.»
    [CC art. 112] «La filiación produce sus efectos desde que tiene lugar. Su determinación legal tiene efectos retroactivos siempre que la
    retroactividad sea compatible con la naturaleza de aquéllos y la Ley no dispusiere lo contrario.» -/
structure Parent where
  convictedForGeneration : Bool
  determinedAgainstOpposition : Bool
  /-- [CC art. 111] «Dejarán de producir efecto estas restricciones por determinación del representante legal del hijo aprobada judicialmente, o por voluntad del propio hijo
      una vez alcanzada la plena capacidad.» -/
  lifted : Bool
  deriving DecidableEq, Repr

def Parent.excluded (p : Parent) : Bool := (p.convictedForGeneration || p.determinedAgainstOpposition) && !p.lifted
def Parent.hasAuthority (p : Parent) : Bool := !p.excluded
def Parent.inheritsFromChild (p : Parent) : Bool := !p.excluded
def Parent.owesSupport (_ : Parent) : Bool := true

/-- The exclusion is one-sided: rights go, duties stay. -/
theorem excluded_still_owes (p : Parent) (h : p.excluded = true) :
    p.hasAuthority = false ∧ p.inheritsFromChild = false ∧ p.owesSupport = true := by simp [Parent.hasAuthority, Parent.inheritsFromChild, Parent.owesSupport, h]

/-! ## Actions of filiation -/

inductive Filiation where
  | matrimonial
  | nonMatrimonial
  deriving DecidableEq, Repr

/-- Last day of an action. -/
inductive Limit where
  | never
  | until (d : Date)
  deriving DecidableEq, Repr

def Limit.inTime (l : Limit) (on : Date) : Bool :=
  match l with
  | .never => true
  | .until d => decide (on ≤ d)

/-- Claims by a parent where the possession of status is wanting. The Constitutional Court held the first paragraph of art. 133 of 1981 unconstitutional (STC 273/2005); the article
    quoted here is the one written in 2015.
    [CC art. 132] «A falta de la correspondiente posesión de estado, la acción de reclamación de la filiación matrimonial, que es imprescriptible,
    corresponde a cualquiera de los dos progenitores o al hijo.»
    [CC art. 133] «2. Igualmente podrán ejercitar la presente acción de filiación los progenitores en el plazo de un año contado desde que hubieran
    tenido conocimiento de los hechos en que hayan de basar su reclamación.» -/
def claimByParent (f : Filiation) (knewFacts : Date) : Limit :=
  match f with
  | .matrimonial => .never
  | .nonMatrimonial => .until (civilExpiry knewFacts (.years 1))

/-- The child's own claim never ends while he lives.
    [CC art. 133] «1. La acción de reclamación de filiación no matrimonial, cuando falte la respectiva posesión de estado, corresponderá al hijo durante toda
    su vida.» With possession of status anybody with a legitimate interest can claim.
    [CC art. 131] «Cualquier persona con interés legítimo tiene acción para que se declare la filiación manifestada por la constante posesión de estado. Se
    exceptúa el supuesto en que la filiación que se reclame contradiga otra legalmente determinada.» -/
def claimByChild (_ : Filiation) : Limit := .never

/-- Claim by the heirs of the child: only if he died within four years of full age, or within the year after the evidence came to light.
    [CC art. 133] «Si el hijo falleciere antes de transcurrir cuatro años desde que alcanzare la mayoría de edad o desde que se eliminaren las medidas de
    apoyo que tuviera previstas a tales efectos, o durante el año siguiente al descubrimiento de las pruebas en que se funde la demanda, su acción
    corresponderá a sus herederos por el tiempo que faltare para completar dichos plazos.»
    `freeSince`: the eighteenth birthday, or the end of the support measures. Evidence that comes to light after the death opens no term of its own. -/
def claimByHeirs (freeSince : Date) (evidence : Option Date) (death : Date) : Option Date :=
  let a := civilExpiry freeSince (.years 4)
  let first := if death ≤ a then some a else none
  let second := match evidence with
    | some e => let b := civilExpiry e (.years 1); if e ≤ death ∧ death ≤ b then some b else none
    | none => none
  match first, second with
  | some x, some y => some (Date.max x y)
  | some x, none => some x
  | none, y => y

/-- The heirs get only what was left: the end of their term is on or after the day of death, and `none` if both terms had run out. -/
theorem heirs_get_the_rest (f : Date) (e : Option Date) (d l : Date) (h : claimByHeirs f e d = some l) : d ≤ l := by
  unfold claimByHeirs at h
  simp only at h
  split at h <;> rename_i h1 h2
  · split at h1
    · rename_i ha; simp only [Option.some.injEq] at h h1; subst h h1; exact Date.le_trans ha (Date.le_max_left _ _)
    · cases h1
  · split at h1
    · rename_i ha; simp only [Option.some.injEq] at h h1; subst h h1; exact ha
    · cases h1
  · split at h
    · split at h
      · rename_i hb; simp only [Option.some.injEq] at h; subst h; exact hb.2
      · cases h
    · cases h

/-- The husband's challenge of his paternity. The Constitutional Court held the first paragraph of art. 136 of 1981 unconstitutional (STC 138/2005); the article quoted here is the one
    written in 2015, whose number 2 starts the year when he learns that he is not the father.
    [CC art. 136] «1. El marido podrá ejercitar la acción de impugnación de la paternidad en el plazo de un año contado desde la inscripción de la filiación
    en el Registro Civil. Sin embargo, el plazo no correrá mientras el marido ignore el nacimiento.» «2. Si el marido, pese a conocer el hecho del
    nacimiento de quien ha sido inscrito como hijo suyo, desconociera su falta de paternidad biológica, el cómputo del plazo de un año comenzará a
    contar desde que tuviera tal conocimiento.» «3. Si el marido falleciere antes de transcurrir el plazo señalado en los párrafos anteriores, la
    acción corresponderá a cada heredero por el tiempo que faltare para completar dicho plazo.» `knewNotFather`: when he learned that he is not the father. -/
def challengeByHusband (registered knewBirth knewNotFather : Date) : Date :=
  civilExpiry (Date.max registered (Date.max knewBirth knewNotFather)) (.years 1)

/-- The heir of a husband who died without knowing of the birth. [CC art. 136] «Fallecido el marido sin conocer el nacimiento, el año se contará desde que lo conozca el heredero.» -/
def challengeByHeirOfUnawareHusband (heirKnewBirth : Date) : Date := civilExpiry heirKnewBirth (.years 1)

/-- The child's challenge of a filiation in marriage; for one outside marriage see `challengeNonMatrimonial`.
    [CC art. 137] «1. La filiación del padre o progenitor no gestante podrá ser impugnada por el hijo durante el año siguiente a la inscripción de la
    filiación. Si fuere menor o persona con discapacidad con medidas de apoyo, para impugnarla, el plazo del año se contará desde la mayoría de edad
    o desde la extinción de las medidas de apoyo.» «2. Si el hijo, pese a haber transcurrido más de un año desde la inscripción en el registro, desde
    su mayoría de edad o desde la extinción de la medida de apoyo, desconociera la falta de paternidad biológica de quien aparece inscrito como su
    padre o progenitor no gestante, el cómputo del plazo de un año comenzará a contar desde que tuviera tal conocimiento.» «4. Si falta en las relaciones
    familiares la posesión de estado de filiación matrimonial, la demanda podrá ser interpuesta en cualquier tiempo por el hijo o sus herederos.» -/
def challengeByChild (registered freeSince knewNotFather : Date) (possessionOfStatus : Bool) : Limit :=
  if possessionOfStatus then .until (civilExpiry (Date.max registered (Date.max freeSince knewNotFather)) (.years 1)) else .never

/-- In the child's interest the mother with parental authority, the representative or the prosecutor have one year from the entry, whatever they knew.
    [CC art. 137] «El ejercicio de la acción, en interés del hijo que sea menor, corresponderá, asimismo, durante el año siguiente a la inscripción de la
    filiación, a la madre o progenitor gestante que ostente la patria potestad, a su representante legal o al Ministerio Fiscal.» -/
def challengeForMinor (registered : Date) : Date := civilExpiry registered (.years 1)

/-- Challenge of a filiation outside marriage.
    [CC art. 140] «Cuando falte en las relaciones familiares la posesión de estado, la filiación paterna o materna no matrimonial podrá ser impugnada por
    aquellos a quienes perjudique. Cuando exista posesión de estado, la acción de impugnación corresponderá a quien aparece como hijo o progenitor
    y a quienes por la filiación puedan resultar afectados en su calidad de herederos forzosos. La acción caducará pasados cuatro años desde que el
    hijo, una vez inscrita la filiación, goce de la posesión de estado correspondiente. Los hijos tendrán en todo caso acción durante un año después de
    alcanzar la mayoría de edad o de recobrar capacidad suficiente a tales efectos.» `possessionSince`: not before the entry in the register. `childOfAge`: for the action of the child, the day of full age.
    Without possession of status the article names no term. -/
def challengeNonMatrimonial (possessionSince : Option Date) (childOfAge : Option Date) : Limit :=
  match possessionSince with
  | none => .never
  | some p =>
      let four := civilExpiry p (.years 4)
      match childOfAge with
      | none => .until four
      | some a => .until (Date.max four (civilExpiry a (.years 1)))

/-- Challenge of a recognition given by mistake, violence or intimidation.
    [CC art. 141] «La acción de impugnación del reconocimiento realizado mediante error, violencia o intimidación corresponde a quien lo hubiere otorgado. La
    acción caducará al año del reconocimiento o desde que cesó el vicio de consentimiento, y podrá ser ejercitada o continuada por los herederos de
    aquél, si hubiere fallecido antes de transcurrir el año.»
    [CC art. 138] «podrán ser impugnados por vicio de consentimiento según lo dispuesto en el artículo 141» -/
def challengeForDefectiveConsent (recognized : Date) (defectCeased : Option Date) : Date :=
  civilExpiry ((defectCeased.map (Date.max recognized)).getD recognized) (.years 1)

/-- The mother's challenge has two grounds only and no term.
    [CC art. 139] «La madre o progenitor que conste como gestante podrá ejercitar la acción de impugnación de la filiación justificando la suposición del
    parto o no ser cierta la identidad del hijo.» -/
def motherMayChallenge (birthFeigned childExchanged : Bool) : Bool := birthFeigned || childExchanged

/-- A husband who learns the truth later has longer, never shorter. -/
theorem husband_later_knowledge (r b k l : Date) (h : Real (Date.max r (Date.max b k))) (h' : Real (Date.max r (Date.max b l)))
    (hkl : Date.max r (Date.max b k) ≤ Date.max r (Date.max b l)) : challengeByHusband r b k ≤ challengeByHusband r b l :=
  addMonths_mono_start _ _ h h' hkl _

/-- FINDING: the husband's year runs from the day on which he learns that he is not the father, without an outer limit; for a man who recognized the child
    outside marriage four years of possession of status close the action of art. 140 whatever he knew. Both learn on 1 June 2026 that a child born,
    entered and treated as theirs since January 2020 is another man's: the husband is in time until 1 June 2027, the action of the other ended in
    January 2024. What may be left to him is the action of art. 141, if he can show that the recognition itself was given by mistake. -/
theorem husband_and_unmarried_father :
    challengeByHusband ⟨2020, 1, 10⟩ ⟨2020, 1, 5⟩ ⟨2026, 6, 1⟩ = ⟨2027, 6, 1⟩ ∧
    challengeNonMatrimonial (some ⟨2020, 1, 10⟩) none = .until ⟨2024, 1, 10⟩ := by decide

/-- FINDING: a married parent can claim the child at any time, an unmarried one only for a year from the facts, although the Code gives
    both filiations the same effects. [CC art. 108] «La filiación matrimonial y la no matrimonial, así como la adoptiva, surten los mismos efectos,
    conforme a las disposiciones de este Código.» -/
theorem parents_claims_differ (k on : Date) (h : civilExpiry k (.years 1) < on) :
    (claimByParent .matrimonial k).inTime on = true ∧ (claimByParent .nonMatrimonial k).inTime on = false := by
  refine ⟨rfl, ?_⟩
  simp only [claimByParent, Limit.inTime, decide_eq_false_iff_not]
  intro h2
  have h1 : (civilExpiry k (.years 1)).toEpochDays < on.toEpochDays := h
  have h3 : on.toEpochDays ≤ (civilExpiry k (.years 1)).toEpochDays := h2
  omega

/-! ## Assisted reproduction -/

/-- A contract by which a woman bears a child for another.
    [L:2006:14 art. 10] «1. Será nulo de pleno derecho el contrato por el que se convenga la gestación, con o sin precio, a cargo de una mujer que renuncia a la
    filiación materna a favor del contratante o de un tercero. 2. La filiación de los hijos nacidos por gestación de sustitución será determinada
    por el parto. 3. Queda a salvo la posible acción de reclamación de la paternidad respecto del padre biológico, conforme a las reglas
    generales.» -/
structure SurrogacyContract where
  price : NatCents
  womanRenouncesFiliation : Bool
  inFavourOfThirdParty : Bool
  deriving DecidableEq, Repr

/-- Whether this article makes it void; on a woman who keeps the filiation it says nothing, and `false` does not mean valid. -/
def SurrogacyContract.void (c : SurrogacyContract) : Bool := c.womanRenouncesFiliation

/-- Neither the price, nor its absence, nor the person of the beneficiary saves the contract. -/
theorem surrogacy_always_void (p : NatCents) (t : Bool) : (SurrogacyContract.mk p true t).void = true := rfl

/-- The mother in law. `genetic` does not matter. -/
def motherInLaw (gaveBirth _genetic : Nat) : Nat := gaveBirth

/-- Who can use the techniques.
    [L:2006:14 art. 6] «1. Toda mujer mayor de 18 años y con plena capacidad de obrar podrá ser receptora o usuaria de las técnicas reguladas en esta Ley,
    siempre que haya prestado su consentimiento escrito a su utilización de manera libre, consciente y expresa. La mujer podrá ser usuaria o
    receptora de las técnicas reguladas en esta Ley con independencia de su estado civil y orientación sexual.» «3. Si la mujer estuviera casada, se
    precisará, además, el consentimiento de su marido, a menos que estuvieran separados legalmente o de hecho y así conste de manera
    fehaciente.» The article asks for the consent of a husband, not of a wife. -/
structure Treatment where
  adultWithCapacity : Bool
  writtenConsent : Bool
  marriedToMan : Bool
  provenSeparation : Bool
  husbandConsents : Bool
  deriving DecidableEq, Repr

def Treatment.allowed (t : Treatment) : Bool :=
  t.adultWithCapacity && t.writtenConsent && (!t.marriedToMan || t.provenSeparation || t.husbandConsents)

/-- Challenge after consent to fertilisation with a donor.
    [L:2006:14 art. 8] «1. Ni la mujer progenitora ni el marido, cuando hayan prestado su consentimiento formal, previo y expreso a determinada fecundación con
    contribución de donante o donantes, podrán impugnar la filiación matrimonial del hijo nacido como consecuencia de tal fecundación.» «3. La
    revelación de la identidad del donante en los supuestos en que proceda conforme al artículo 5.5 de esta Ley no implica en ningún caso
    determinación legal de la filiación.» -/
def mayChallengeDonorChild (formalPriorExpressConsent : Bool) : Bool := !formalPriorExpressConsent

/-- Filiation of a child conceived after the death of the husband or partner: whether it can be determined. For a man who was not married the consent is only the title with which
    the file at the register begins. `use`: day of the fertilisation.
    [L:2006:14 art. 9] «1. No podrá determinarse legalmente la filiación ni reconocerse efecto o relación jurídica alguna entre el hijo nacido por la
    aplicación de las técnicas reguladas en esta Ley y el marido fallecido cuando el material reproductor de éste no se halle en el útero de la mujer
    en la fecha de la muerte del varón. 2. No obstante lo dispuesto en el apartado anterior, el marido podrá prestar su consentimiento, en el
    documento a que se hace referencia en el artículo 6.3, en escritura pública, en testamento o documento de instrucciones previas, para que su
    material reproductor pueda ser utilizado en los 12 meses siguientes a su fallecimiento para fecundar a su mujer.» «Se presume otorgado el
    consentimiento a que se refiere el párrafo anterior cuando el cónyuge supérstite hubiera estado sometido a un proceso de reproducción asistida ya
    iniciado para la transferencia de preembriones constituidos con anterioridad al fallecimiento del marido. 3. El varón no unido por vínculo
    matrimonial podrá hacer uso de la posibilidad prevista en el apartado anterior; dicho consentimiento servirá como título para iniciar el expediente
    del apartado 8 del artículo 44 de la Ley 20/2011, de 21 de julio, del Registro Civil, sin perjuicio de la acción judicial de reclamación de
    paternidad.» -/
structure Posthumous where
  death : Date
  use : Date
  inWombAtDeath : Bool
  consentInDueForm : Bool
  revoked : Bool
  embryosAlreadyMade : Bool
  deriving Repr

def Posthumous.filiation (p : Posthumous) : Bool :=
  p.inWombAtDeath ||
    ((p.consentInDueForm || p.embryosAlreadyMade) && !p.revoked && decide (p.use ≤ civilExpiry p.death (.months 12)))

/-- Without consent, given or presumed, there is no filiation however soon after the death. -/
theorem posthumous_needs_consent (p : Posthumous) (h : p.inWombAtDeath = false) (c : p.consentInDueForm = false) (e : p.embryosAlreadyMade = false) :
    p.filiation = false := by simp [Posthumous.filiation, h, c, e]

/-- Donation of gametes and embryos.
    [L:2006:14 art. 5] «1. La donación de gametos y preembriones para las finalidades autorizadas por esta Ley es un contrato gratuito, formal y confidencial
    concertado entre el donante y el centro autorizado.» «3. La donación nunca tendrá carácter lucrativo o comercial. La compensación económica
    resarcitoria que se pueda fijar sólo podrá compensar estrictamente las molestias físicas y los gastos de desplazamiento y laborales que se puedan
    derivar de la donación y no podrá suponer incentivo económico para ésta.» «4. El contrato se formalizará por escrito» «6. Los donantes deberán
    tener más de 18 años, buen estado de salud psicofísica y plena capacidad de obrar.» «7. El número máximo autorizado de hijos nacidos en España que
    hubieran sido generados con gametos de un mismo donante no deberá ser superior a seis.» -/
structure Donation where
  donorAdultHealthyCapable : Bool
  written : Bool
  /-- Money beyond physical discomfort, travel and loss of work. -/
  paidBeyondCosts : NatCents
  childrenBornSoFar : Nat
  deriving DecidableEq, Repr

def Donation.allowed (d : Donation) : Bool :=
  d.donorAdultHealthyCapable && d.written && d.paidBeyondCosts == 0 && decide (d.childrenBornSoFar < 6)

/-- One cent more than the costs makes the donation unlawful. -/
theorem no_payment (d : Donation) (h : 0 < d.paidBeyondCosts) : d.allowed = false := by
  have : (d.paidBeyondCosts == 0) = false := by simp only [beq_eq_false_iff_ne]; exact Nat.pos_iff_ne_zero.mp h
  simp [Donation.allowed, this]

/-- [L:2006:14 art. 5] «2. La donación sólo será revocable cuando el donante precisase para sí los gametos donados, siempre que en la fecha de la revocación
    aquéllos estén disponibles. A la revocación procederá la devolución por el donante de los gastos de todo tipo originados al centro receptor.» -/
def donationRevocable (donorNeedsThem stillAvailable : Bool) : Bool := donorNeedsThem && stillAvailable

/-! ## Parental authority -/

/-- How an act of one parent alone came about. -/
structure ActOfOneParent where
  otherConsents : Bool              -- expressly or tacitly
  socialUseOrUrgentNeed : Bool
  thirdPartyInGoodFaith : Bool
  deriving DecidableEq, Repr

/-- Whether the act of one parent stands, in the ordinary exercise of the authority.
    [CC art. 156] «La patria potestad se ejercerá conjuntamente por ambos progenitores o por uno solo con el consentimiento expreso o tácito del otro. Serán
    válidos los actos que realice uno de ellos conforme al uso social y a las circunstancias o en situaciones de urgente necesidad.» «respecto de
    terceros de buena fe, se presumirá que cada uno de los progenitores actúa en el ejercicio ordinario de la patria potestad con el consentimiento del
    otro.» -/
def ActOfOneParent.stands (a : ActOfOneParent) : Bool := a.otherConsents || a.socialUseOrUrgentNeed || a.thirdPartyInGoodFaith

/-- Change of the child's habitual residence: use and good faith of others do not replace the consent of the other parent.
    [CC art. 154] «3.º Decidir el lugar de residencia habitual de la persona menor de edad, que solo podrá ser modificado con el consentimiento de ambos
    progenitores o, en su defecto, por autorización judicial.» -/
def mayMoveChild (bothConsent courtAuthorises : Bool) : Bool := bothConsent || courtAuthorises

/-- Who is subject to the authority. [CC art. 154] «Los hijos e hijas no emancipados están bajo la patria potestad de los progenitores.»
    [CC art. 169] «La patria potestad se acaba: 1.° Por la muerte o la declaración de fallecimiento de los padres o del hijo. 2.° Por la emancipación. 3.°
    Por la adopción del hijo.»
    [CC art. 170] «Cualquiera de los progenitores podrá ser privado total o parcialmente de su potestad por sentencia fundada en el incumplimiento de los
    deberes inherentes a la misma o dictada en causa criminal o matrimonial.» -/
inductive EndOfAuthority where
  | death
  | emancipation
  | adoption
  | judgmentForBreach
  | judgmentInCriminalOrMatrimonialCase
  | agreementOfParents
  deriving DecidableEq, Repr

/-- Parents cannot give the authority up by agreement: no article lists it, and art. 169 lists the ways it ends. That one of them alone exercises it they may agree
    (`Separation.authorityClauseAllowed`). -/
def EndOfAuthority.ends : EndOfAuthority → Bool
  | .agreementOfParents => false
  | _ => true

/-- Who exercises the authority.
    [CC art. 156] «En defecto o por ausencia o imposibilidad de uno de los progenitores, la patria potestad será ejercida exclusivamente por el otro. Si los
    progenitores viven separados, la patria potestad se ejercerá por aquel con quien el hijo conviva. Sin embargo, la autoridad judicial, a solicitud
    fundada del otro progenitor, podrá, en interés del hijo, atribuir al solicitante la patria potestad para que la ejerza conjuntamente con el otro
    progenitor o distribuir entre ambos las funciones inherentes a su ejercicio.» -/
inductive Exercise where
  | both
  | oneAlone
  deriving DecidableEq, Repr

def whoExercises (oneMissing liveApart courtGaveBoth : Bool) : Exercise :=
  if oneMissing then .oneAlone else if liveApart && !courtGaveBoth then .oneAlone else .both

/-- When a judge settles a disagreement, and for how long.
    [CC art. 156] «quien, después de oír a ambos y al hijo si tuviera suficiente madurez y, en todo caso, si fuera mayor de doce años, atribuirá la facultad de
    decidir a uno de los dos progenitores. Si los desacuerdos fueran reiterados o concurriera cualquier otra causa que entorpezca gravemente el
    ejercicio de la patria potestad, podrá atribuirla total o parcialmente a uno de los progenitores o distribuir entre ellos sus funciones. Esta medida
    tendrá vigencia durante el plazo que se fije, que no podrá nunca exceder de dos años.» -/
def lastDayOfAttribution (ordered : Date) (months : Nat) : Date := civilExpiry ordered (.months (min months 24))

/-- However long the judge writes, two years are the end. -/
theorem attribution_two_years (d : Date) (h : Real d) (m : Nat) : lastDayOfAttribution d m ≤ d.addYears 2 :=
  addMonths_mono d h (Nat.min_le_right _ _)

/-- Whether a child must be heard before a decision.
    [CC art. 159] «El Juez oirá, antes de tomar esta medida, a los hijos que tuvieran suficiente juicio y, en todo caso, a los que fueran mayores de doce
    años.» -/
def mustBeHeard (birth on : Date) (matureEnough : Bool) : Bool := matureEnough || ofAge birth on 12

/-- Psychological care of a child when the other parent is prosecuted for violence, or the mother is assisted by a specialised service.
    [CC art. 156] «bastará el consentimiento de este para la atención y asistencia psicológica de los hijos e hijas menores de edad, debiendo el primero ser
    informado previamente» «Si la asistencia hubiera de prestarse a los hijos e hijas mayores de dieciséis años se precisará en todo caso el
    consentimiento expreso de estos.» -/
def psychologicalCare (otherParentConsents violenceCase informedBefore : Bool) (over16 childConsents : Bool) : Bool :=
  (otherParentConsents || (violenceCase && informedBefore)) && (!over16 || childConsents)

/-- [CC art. 157] «El menor no emancipado ejercerá la patria potestad sobre sus hijos con la asistencia de sus padres y, a falta de ambos, de su tutor; en
    casos de desacuerdo o imposibilidad, con la del Juez.» Who must assist a parent who is a minor. -/
inductive Assistant where
  | parents | guardian | judge
  deriving DecidableEq, Repr

def assistantOfMinorParent (hasParent hasGuardian disagreementOrImpossible : Bool) : Assistant :=
  if disagreementOrImpossible then .judge else if hasParent then .parents else if hasGuardian then .guardian else .judge

/-! ## Contact with the family -/

/-- With whom the minor has a right to personal relations. -/
inductive Contact where
  /-- A parent, with or without parental authority. -/
  | parent
  /-- Brothers, sisters, grandparents, other relatives and persons close to the child. -/
  | relativeOrFriend
  /-- The family of origin of a child adopted by another. -/
  | originAfterAdoption
  deriving DecidableEq, Repr

/-- Whether the relations can be prevented. `ordered`: a court has restricted them, or the public body has, for a child under its protection. `keptInAdoption`: the court kept them when it made
    the adoption. An agreement of the parents is no ground.
    [CC art. 160] «1. Los hijos menores tienen derecho a relacionarse con sus progenitores aunque éstos no ejerzan la patria potestad, salvo que se disponga otra cosa por resolución
    judicial o por la Entidad Pública en los casos establecidos en el artículo 161.» «Los menores adoptados por otra persona, solo podrán relacionarse con su familia de origen
    en los términos previstos en el artículo 178.4. 2. No podrán impedirse sin justa causa las relaciones personales del menor con sus hermanos, abuelos y otros parientes y
    allegados. En caso de oposición, el Juez, a petición del menor, hermanos, abuelos, parientes o allegados, resolverá atendidas las circunstancias.»
    [CC art. 161] «pudiendo acordar motivadamente, en interés del menor, la suspensión temporal de las mismas previa audiencia de los afectados y del menor si tuviere suficiente
    madurez y, en todo caso, si fuera mayor de doce años» -/
def Contact.mayBePrevented (ordered keptInAdoption : Bool) (justCause : Finding) : Contact → Option Bool
  | .parent => some ordered
  | .relativeOrFriend => if ordered then some true else justCause.decide true false
  | .originAfterAdoption => some (!keptInAdoption || ordered)

/-- A just cause is enough against grandparents, not against a parent: there it takes a decision. -/
theorem parents_need_a_decision (k : Bool) (f : Finding) : Contact.mayBePrevented false k f .parent = some false ∧
    Contact.mayBePrevented false k .established .relativeOrFriend = some true ∧ Contact.mayBePrevented false k .denied .relativeOrFriend = some false :=
  ⟨rfl, rfl, rfl⟩

/-! ## Adoption -/

/-- An adoption that is asked for. One or two adopters, each by day of birth. -/
structure Adoption where
  adopter : Date
  second : Option Date
  /-- The two are married or an established couple. -/
  couple : Bool
  adoptee : Date
  adopteeEmancipated : Bool
  /-- Foster care with the adopters, or a year of stable life with them, right before the emancipation or full age. -/
  fosteredBefore : Bool
  /-- The adopters are ready to take siblings or a minor with special needs. -/
  siblingsOrSpecialNeeds : Bool
  isDescendant : Bool
  /-- Collateral relative of the second degree by blood or affinity. -/
  isSiblingOrInLaw : Bool
  /-- Ward of an adopter whose final account has not been approved. -/
  wardWithoutAccount : Bool
  orphanThirdDegreeKin : Bool
  childOfSpouseOrPartner : Bool
  /-- More than a year in care with a view to adoption, or under the adopter's guardianship. -/
  yearInCareOrGuardianship : Bool
  proposedByPublicBody : Bool
  /-- [CC art. 175] «No pueden ser adoptantes los que no puedan ser tutores de acuerdo con lo previsto en este código.» For the bars see `ActsForOthers.GuardianBar`. -/
  adopterBarredAsGuardian : Bool

/-- [CC art. 175] «La adopción requiere que el adoptante sea mayor de veinticinco años. Si son dos los adoptantes bastará con que uno de ellos haya alcanzado
    dicha edad.» -/
def Adoption.adopterOldEnough (a : Adoption) (on : Date) : Bool := ofAge a.adopter on 25 || (a.second.map (ofAge · on 25)).getD false

/-- Circumstances in which the public body need not propose the adoption.
    [CC art. 176] «No obstante, no se requerirá tal propuesta cuando en el adoptando concurra alguna de las circunstancias siguientes: 1.ª Ser huérfano y
    pariente del adoptante en tercer grado por consanguinidad o afinidad. 2.ª Ser hijo del cónyuge o de la persona unida al adoptante por análoga
    relación de afectividad a la conyugal. 3.ª Llevar más de un año en guarda con fines de adopción o haber estado bajo tutela del adoptante por el
    mismo tiempo. 4.ª Ser mayor de edad o menor emancipado.» -/
def Adoption.withoutProposal (a : Adoption) (on : Date) : Bool :=
  a.orphanThirdDegreeKin || a.childOfSpouseOrPartner || a.yearInCareOrGuardianship || ofAge a.adoptee on 18 || a.adopteeEmancipated

/-- Difference of age. `none`: less than sixteen years in one of the cases of art. 176.2, where the text does not make clear whether the exception
    reaches the lower limit too.
    [CC art. 175] «En todo caso, la diferencia de edad entre adoptante y adoptando será de, al menos, dieciséis años y no podrá ser superior a cuarenta y
    cinco años, salvo en los casos previstos en el artículo 176.2. Cuando fueran dos los adoptantes, será suficiente con que uno de ellos no tenga
    esa diferencia máxima de edad con el adoptando. Si los futuros adoptantes están en disposición de adoptar grupos de hermanos o menores con
    necesidades especiales, la diferencia máxima de edad podrá ser superior.» -/
def Adoption.ageGap (a : Adoption) (on : Date) : Option Bool :=
  let all := a.adopter :: a.second.toList
  let low := all.all fun b => decide (b.addYears 16 ≤ a.adoptee)
  let high := all.any fun b => decide (a.adoptee ≤ b.addYears 45)
  if !low then (if a.withoutProposal on then none else some false)
  else some (high || a.siblingsOrSpecialNeeds || a.withoutProposal on)

/-- Who can be adopted.
    [CC art. 175] «2. Únicamente podrán ser adoptados los menores no emancipados. Por excepción, será posible la adopción de un mayor de edad o de un menor
    emancipado cuando, inmediatamente antes de la emancipación, hubiere existido una situación de acogimiento con los futuros adoptantes o de
    convivencia estable con ellos de, al menos, un año. 3. No puede adoptarse: 1.º A un descendiente. 2.º A un pariente en segundo grado de la línea
    colateral por consanguinidad o afinidad. 3.º A un pupilo por su tutor hasta que haya sido aprobada definitivamente la cuenta general justificada de
    la tutela. 4. Nadie podrá ser adoptado por más de una persona, salvo que la adopción se realice conjunta o sucesivamente por ambos cónyuges o por una
    pareja unida por análoga relación de afectividad a la conyugal.» -/
def Adoption.adopteeEligible (a : Adoption) (on : Date) : Bool :=
  ((!ofAge a.adoptee on 18 && !a.adopteeEmancipated) || a.fosteredBefore) &&
    !a.isDescendant && !a.isSiblingOrInLaw && !a.wardWithoutAccount && (a.second.isNone || a.couple)

/-- The conditions checked together; suitability, consents and the interest of the child come on top.
    [CC art. 176] «1. La adopción se constituirá por resolución judicial, que tendrá en cuenta siempre el interés del adoptando y la idoneidad del adoptante o
    adoptantes para el ejercicio de la patria potestad. 2. Para iniciar el expediente de adopción será necesaria la propuesta previa de la Entidad
    Pública» -/
def Adoption.possible (a : Adoption) (on : Date) : Option Bool :=
  if a.adopterOldEnough on && !a.adopterBarredAsGuardian && a.adopteeEligible on && (a.proposedByPublicBody || a.withoutProposal on) then a.ageGap on else some false

/-- A grandchild, a brother and a brother-in-law can never be adopted, whatever the rest. -/
theorem no_adoption_of_descendant_or_sibling (a : Adoption) (on : Date) (h : a.isDescendant = true ∨ a.isSiblingOrInLaw = true) :
    a.possible on = some false := by
  have : a.adopteeEligible on = false := by rcases h with h | h <;> simp [Adoption.adopteeEligible, h]
  simp [Adoption.possible, this]

private def ordinary : Adoption :=
  ⟨⟨1980, 5, 1⟩, none, false, ⟨2020, 5, 1⟩, false, false, false, false, false, false, false, false, false, true, false⟩

/-- Forty years of difference pass, forty-six do not, unless a second adopter is young enough; without a proposal of the public body a stranger's
    child cannot be adopted; a stepchild can. -/
theorem adoption_examples :
    let on : Date := ⟨2026, 1, 10⟩
    ordinary.possible on = some true ∧
    ({ ordinary with adopter := ⟨1974, 4, 1⟩ } : Adoption).possible on = some false ∧
    ({ ordinary with adopter := ⟨1974, 4, 1⟩, second := some ⟨1985, 1, 1⟩, couple := true } : Adoption).possible on = some true ∧
    ({ ordinary with proposedByPublicBody := false } : Adoption).possible on = some false ∧
    ({ ordinary with proposedByPublicBody := false, childOfSpouseOrPartner := true } : Adoption).possible on = some true ∧
    ({ ordinary with adopter := ⟨2005, 1, 1⟩ } : Adoption).possible on = some false ∧
    ({ ordinary with adopterBarredAsGuardian := true } : Adoption).possible on = some false := by decide

/-- Consents to the adoption.
    [CC art. 177] «1. Habrán de consentir la adopción, en presencia del Juez, el adoptante o adoptantes y el adoptando mayor de doce años. 2. Deberán asentir a la
    adopción: 1.º El cónyuge o persona unida al adoptante por análoga relación de afectividad a la conyugal salvo que medie separación o divorcio
    legal o ruptura de la pareja que conste fehacientemente, excepto en los supuestos en los que la adopción se vaya a formalizar de forma conjunta.
    2.º Los progenitores del adoptando que no se hallare emancipado, a menos que estuvieran privados de la patria potestad por sentencia firme o
    incursos en causa legal para tal privación.» -/
structure AdoptionConsents where
  adopters : Bool
  adopteeOver12 : Bool
  adoptee : Bool
  adopterHasPartnerNotAdopting : Bool
  partner : Bool
  /-- Parents whose assent is needed: the child is not emancipated and none of the reasons to do without it holds. -/
  parentsNeeded : Bool
  parents : Bool
  deriving DecidableEq, Repr

def AdoptionConsents.complete (c : AdoptionConsents) : Bool :=
  c.adopters && (!c.adopteeOver12 || c.adoptee) && (!c.adopterHasPartnerNotAdopting || c.partner) && (!c.parentsNeeded || c.parents)

/-- First day on which the mother can assent.
    [CC art. 177] «El asentimiento de la madre no podrá prestarse hasta que hayan transcurrido seis semanas desde el parto.» «En las adopciones que exijan
    propuesta previa no se admitirá que el asentimiento de los progenitores se refiera a adoptantes determinados.» Reading adopted: the six weeks
    are forty-two whole days after the day of birth. -/
def motherMayAssentFrom (birth : Date) : Date := birth.addDays 43

/-- An agreement by which a mother promises her child to a certain couple fails where the public body must propose. -/
def assentToChosenAdopters (proposalNeeded : Bool) : Bool := !proposalNeeded

/-- An assent given before the file began, to the public body or in a public document, serves for six months; after that the person is summoned to give it before the judge.
    Reading adopted: `on` is the day on which the court decides whom to summon.
    [L:2015:15 art. 37] «No serán citados aquellos que, siendo necesario su asentimiento, lo hubieran prestado con anterioridad a la iniciación del expediente ante la
    correspondiente Entidad Pública o en documento público, salvo que hubieran transcurrido más de seis meses desde que lo hicieron.» -/
def earlierAssentServes (toPublicBodyOrInPublicDocument : Bool) (assented on : Date) : Bool :=
  toPublicBodyOrInPublicDocument && decide (on ≤ civilExpiry assented (.months 6))

theorem earlier_assent_example : earlierAssentServes true ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ = true ∧ earlierAssentServes true ⟨2026, 1, 15⟩ ⟨2026, 7, 16⟩ = false ∧
    earlierAssentServes false ⟨2026, 1, 15⟩ ⟨2026, 1, 16⟩ = false := by decide

/-- What became of the opposition of the parents to the declaration of neglect. -/
inductive Opposition where
  | never
  | pending
  | dismissed
  deriving DecidableEq, Repr

/-- Assent of a parent whose authority is suspended is no longer needed. `none`: the opposition was dismissed before the two years were over; the sentence can be read as asking for
    both or for the dismissal alone.
    [CC art. 177] «Tampoco será necesario el asentimiento de los progenitores que tuvieren suspendida la patria potestad cuando hubieran transcurrido dos años desde
    la notificación de la declaración de situación de desamparo, en los términos previstos en el artículo 172.2, sin oposición a la misma o cuando,
    interpuesta en plazo, hubiera sido desestimada.» -/
def suspendedParentsAssentNeeded (notified on : Date) (o : Opposition) : Option Bool :=
  match o with
  | .pending => some true
  | .never => some (decide (on ≤ civilExpiry notified (.years 2)))
  | .dismissed => if on ≤ civilExpiry notified (.years 2) then none else some false

/-- After two years only an opposition still pending keeps the assent necessary. -/
theorem assent_after_two_years (n on : Date) (o : Opposition) (h : ¬ on ≤ civilExpiry n (.years 2)) :
    suspendedParentsAssentNeeded n on o = some true ↔ o = .pending := by
  cases o <;> simp [suspendedParentsAssentNeeded, h]

/-- Last day for the proposal to the court after care with a view to adoption was delegated.
    [CC art. 176-bis] «La propuesta de adopción al Juez tendrá que realizarse en el plazo más breve posible y, en todo caso, antes de transcurridos tres meses
    desde el día en el que se hubiera acordado la delegación de guarda con fines de adopción. No obstante, cuando la Entidad Pública considere
    necesario, en función de la edad y circunstancias del menor, establecer un período de adaptación del menor a la familia, dicho plazo de tres
    meses podrá prorrogarse hasta un máximo de un año.» «Salvo que convenga otra cosa al interés del menor, la Entidad Pública procederá a suspender el
    régimen de visitas y relaciones con la familia de origen cuando se inicie el período de convivencia preadoptiva a que se refiere el apartado
    anterior, excepto en los casos previstos en el artículo 178.4.» -/
def proposalBefore (delegated : Date) (adaptationPeriod : Bool) : Date :=
  civilExpiry delegated (if adaptationPeriod then .years 1 else .months 3)

/-- Whether a parent who had no part in the proceedings can have the adoption undone.
    [CC art. 180] «1. La adopción es irrevocable. 2. El Juez acordará la extinción de la adopción a petición de cualquiera de los progenitores que, sin culpa suya,
    no hubieren intervenido en el expediente en los términos expresados en el artículo 177. Será también necesario que la demanda se interponga dentro
    de los dos años siguientes a la adopción y que la extinción solicitada no perjudique gravemente al menor. Si el adoptado fuere mayor de edad, la
    extinción de la adopción requerirá su consentimiento expreso.» -/
def adoptionUndone (leftOutWithoutFault : Bool) (adopted filed : Date) (gravelyHarmful : Finding) (adopteeAdult adopteeConsents : Bool) : Option Bool :=
  if !leftOutWithoutFault || (adopteeAdult && !adopteeConsents) || decide (civilExpiry adopted (.years 2) < filed) then some false
  else gravelyHarmful.decide false true

/-- After two years, or where the parent took part, nothing undoes an adoption. -/
theorem adoption_irrevocable (d f : Date) (g : Finding) (a c : Bool) :
    adoptionUndone false d f g a c = some false ∧ (civilExpiry d (.years 2) < f → adoptionUndone true d f g a c = some false) := by
  constructor
  · simp [adoptionUndone]
  · intro h; simp [adoptionUndone, h]

end SpanishLaw.Family.Parenthood
