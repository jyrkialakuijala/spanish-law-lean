import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.Punishment

/-!
# Suspension of prison, expulsion instead of prison, conditional release

COVERS LO:1995:10 80-94
LEFT OUT LO:1995:10 80: comparison of the personal circumstances weighed by the court; it is the input `noNeedToServe`
LEFT OUT LO:1995:10 80: the hearing of the victim in offences prosecuted only at his request
LEFT OUT LO:1995:10 83, 85: content and change of the rules of conduct
LEFT OUT LO:1995:10 88, 93: suppressed
LEFT OUT LO:1995:10 89: the return before time and detention for removal
LEFT OUT LO:1995:10 90, 91, 92: the assessments of the judge, the special requirements for terrorism beyond their existence, and revocation
-/

namespace SpanishLaw.Criminal.Suspension

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Who can have a sentence suspended -/

/-- An earlier conviction, also of another State of the Union.
    [LO:1995:10 art. 94-bis] «las condenas firmes de jueces o tribunales impuestas en otros Estados de la Unión Europea tendrán el mismo valor que las impuestas por los jueces o tribunales españoles salvo que sus antecedentes hubieran sido cancelados, o pudieran serlo con arreglo al Derecho español» -/
structure Earlier where
  negligent : Bool
  light : Bool
  /-- The light offences make up a type aggravated by repetition. -/
  partOfRepeatedType : Bool
  cancelledOrShouldBe : Bool
  irrelevantForRisk : Finding
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 80] «Que el condenado haya delinquido por primera vez. A tal efecto no se tendrán en cuenta las anteriores condenas por delitos imprudentes o por delitos leves, salvo que estos integren un tipo agravado por multirreincidencia de delitos leves, ni los antecedentes penales
    que hayan sido cancelados, o debieran serlo con arreglo a lo dispuesto en el artículo 136. Tampoco se tendrán en cuenta los antecedentes penales correspondientes a delitos que, por su naturaleza o circunstancias, carezcan de relevancia para valorar la probabilidad de comisión de delitos futuros.» -/
def Earlier.weighs (e : Earlier) : Bool :=
  !(e.negligent || (e.light && !e.partOfRepeatedType) || e.cancelledOrShouldBe || e.irrelevantForRisk.isEstablished)

def firstOffence (es : List Earlier) : Bool := es.all (fun e => !e.weighs)

/-- Three offences of one chapter within five years, all with a conviction.
    [LO:1995:10 art. 94] «se consideran reos habituales los que hubieren cometido tres o más delitos de los comprendidos en un mismo capítulo, en un plazo no superior a cinco años, y hayan sido condenados por ello» «por una parte, el momento de posible suspensión o sustitución de la pena conforme al
    artículo 88 y, por otra parte, la fecha de comisión de aquellos delitos»
    Reading adopted: the five years are counted back from the decision on suspension. `committed`: days of the offences of one chapter. -/
def habitual (committed : List Date) (decision : Date) : Prop :=
  3 ≤ committed.countP (fun d => decide (decision ≤ (Span.years 5).lastDay d) && decide (d ≤ decision))
instance (l : List Date) (d : Date) : Decidable (habitual l d) := inferInstanceAs (Decidable (_ ≤ _))

/-- Articles of the section on suspension that are in force. -/
def sectionInForce : List Nat := [80, 81, 82, 83, 84, 85, 86, 87]

/-- FINDING: art. 94 still counts from the substitution of the penalty under art. 88, an article suppressed in 2015. [LO:1995:10 art. 94] «conforme al artículo 88» -/
theorem article_88_is_gone : 88 ∉ sectionInForce := by decide

/-- One case before the court. Lengths in penalty days; `prison` lists the prison terms imposed, without the days that stand for an unpaid fine. -/
structure Case where
  prison : List Nat
  earlier : List Earlier
  habitualOffender : Bool
  /-- It is reasonable to expect that the penalty need not be served to avoid new offences. -/
  noNeedToServe : Finding
  /-- Damages paid and confiscation done, or a credible promise according to means. -/
  damagesAndConfiscation : Finding
  /-- For exceptional suspension: circumstances and effort of repair advise it. -/
  exceptionalReasons : Finding
  incurableGraveIllness : Finding
  suspendedBeforeForIllness : Bool
  causedByAddiction : Finding
  curedOrInTreatment : Finding
  deriving DecidableEq, Repr

def Case.sum (c : Case) : Nat := c.prison.foldr (· + ·) 0

/-- The ordinary way.
    [LO:1995:10 art. 80] «las penas privativas de libertad no superiores a dos años cuando sea razonable esperar que la ejecución de la pena no sea necesaria para evitar la comisión futura por el penado de nuevos delitos» «Que la pena o la suma de las impuestas no sea superior a dos años, sin incluir en
    tal cómputo la derivada del impago de la multa. 3.ª Que se hayan satisfecho las responsabilidades civiles que se hubieren originado y se haya hecho efectivo el decomiso acordado» «cuando el penado asuma el compromiso de satisfacer las responsabilidades civiles de acuerdo a su capacidad económica» -/
def Case.ordinary (c : Case) : Prop :=
  c.sum ≤ years 2 ∧ firstOffence c.earlier = true ∧ c.damagesAndConfiscation.isEstablished = true ∧ c.noNeedToServe.isEstablished = true
instance (c : Case) : Decidable c.ordinary := inferInstanceAs (Decidable (_ ∧ _))

/-- The exceptional way; repair and a fine or work are then always imposed.
    [LO:1995:10 art. 80] «Excepcionalmente, aunque no concurran las condiciones 1.ª y 2.ª del apartado anterior, y siempre que no se trate de reos habituales, podrá acordarse la suspensión de las penas de prisión que individualmente no excedan de dos años»
    Reading adopted: the third condition, damages, stays. -/
def Case.exceptional (c : Case) : Prop :=
  (∀ p ∈ c.prison, p ≤ years 2) ∧ c.habitualOffender = false ∧ c.damagesAndConfiscation.isEstablished = true ∧ c.exceptionalReasons.isEstablished = true
instance (c : Case) : Decidable c.exceptional := inferInstanceAs (Decidable (_ ∧ _))

/-- [LO:1995:10 art. 80] «sin sujeción a requisito alguno en el caso de que el penado esté aquejado de una enfermedad muy grave con padecimientos incurables, salvo que en el momento de la comisión del delito tuviera ya otra pena suspendida por el mismo motivo» -/
def Case.forIllness (c : Case) : Prop := c.incurableGraveIllness.isEstablished = true ∧ c.suspendedBeforeForIllness = false
instance (c : Case) : Decidable c.forIllness := inferInstanceAs (Decidable (_ ∧ _))

/-- [LO:1995:10 art. 80] «Aun cuando no concurran las condiciones 1.ª y 2.ª previstas en el apartado 2 de este artículo, el juez o tribunal podrá acordar la suspensión de la ejecución de las penas privativas de libertad no superiores a cinco años de los penados que hubiesen cometido el hecho delictivo a
    causa de su dependencia de las sustancias señaladas en el numeral 2.º del artículo 20, siempre que se certifique suficientemente» «que el condenado se encuentra deshabituado o sometido a tratamiento» -/
def Case.forAddiction (c : Case) : Prop :=
  (∀ p ∈ c.prison, p ≤ years 5) ∧ c.causedByAddiction.isEstablished = true ∧ c.curedOrInTreatment.isEstablished = true ∧ c.damagesAndConfiscation.isEstablished = true
instance (c : Case) : Decidable c.forAddiction := inferInstanceAs (Decidable (_ ∧ _))

/-- The court may suspend in one of the four ways; it is never obliged to. -/
def Case.maySuspend (c : Case) : Prop := c.ordinary ∨ c.exceptional ∨ c.forIllness ∨ c.forAddiction
instance (c : Case) : Decidable c.maySuspend := inferInstanceAs (Decidable (_ ∨ _))

/-- Whoever cannot cover the damages and shows no credible promise to do so has only the way of illness. -/
theorem no_damages_no_suspension (c : Case) (h : c.damagesAndConfiscation.isEstablished = false) (hi : ¬ c.forIllness) : ¬ c.maySuspend := by
  rintro (k | k | k | k)
  · have := k.2.2.1; simp_all
  · have := k.2.2.1; simp_all
  · exact hi k
  · have := k.2.2.2; simp_all

/-- Two terms of thirteen months: together over two years, so the ordinary way is closed to a first offender, and the exceptional one is open. A single one of two years and a day is closed in both. -/
theorem sum_or_single :
    let c : Case := ⟨[months 13, months 13], [], false, .established, .established, .established, .denied, false, .denied, .denied⟩
    ¬ c.ordinary ∧ c.exceptional ∧ ¬ ({ c with prison := [years 2 + 1] } : Case).maySuspend := by decide

/-- FINDING: habitual offenders are kept out of the exceptional suspension of up to two years, and the rule on addiction, which reaches five years, sets aside the first two conditions and says nothing about them. An addict in treatment can have five years suspended where another habitual offender cannot have one. -/
theorem habitual_addict_can_be_suspended :
    let e : Earlier := ⟨false, false, false, false, .denied⟩
    let c : Case := ⟨[years 5], [e, e, e], true, .denied, .established, .established, .denied, false, .established, .established⟩
    c.maySuspend ∧ ¬ ({ c with prison := [years 1], causedByAddiction := .denied } : Case).maySuspend := by decide

/-- For fraud on the tax office, social security or subsidies the debt itself must be paid too, or credibly promised, and nothing hidden.
    [LO:1995:10 art. 308-bis] «requerirá, además del cumplimiento de los requisitos regulados en el artículo 80, que el penado haya abonado la deuda tributaria o con la Seguridad Social, o que haya procedido al reintegro de las subvenciones o ayudas indebidamente recibidas o utilizadas» «La suspensión no se concederá
    cuando conste que el penado ha facilitado información inexacta o insuficiente sobre su patrimonio.» -/
def Case.maySuspendTaxOffence (c : Case) (debtPaidOrPromised gaveFalseAssetInformation : Finding) : Prop :=
  c.maySuspend ∧ debtPaidOrPromised.isEstablished = true ∧ gaveFalseAssetInformation.isEstablished = false
instance (c : Case) (a b : Finding) : Decidable (c.maySuspendTaxOffence a b) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Terms and conditions -/

/-- Length of the suspension in months. [LO:1995:10 art. 81] «de dos a cinco años para las penas privativas de libertad no superiores a dos años, y de tres meses a un año para las penas leves» «En el caso de que la suspensión hubiera sido acordada de conformidad con lo dispuesto en el apartado 5 del artículo
    anterior, el plazo de suspensión será de tres a cinco años.» -/
def termMonths (lightPenalty forAddiction : Bool) : Nat × Nat :=
  if forAddiction then (36, 60) else if lightPenalty then (3, 12) else (24, 60)

/-- `defaultDays`: days in which the convict hid from the court. [LO:1995:10 art. 82] «No se computará como plazo de suspensión aquél en el que el penado se hubiera mantenido en situación de rebeldía.»
    [LO:1995:10 art. 82] «se computará desde la fecha de la resolución que la acuerda. Si la suspensión hubiera sido acordada en sentencia, el plazo de la suspensión se computará desde la fecha en que aquélla hubiere devenido firme» -/
def termStart (grantedInJudgment : Bool) (decision final : Date) : Date := if grantedInJudgment then final else decision
def termEnd (grantedInJudgment : Bool) (decision final : Date) (mths defaultDays : Nat) : Date := (civilExpiry (termStart grantedInJudgment decision final) (.months mths)).addDays defaultDays

/-- Longest fine (in quotas) and longest work (in days) that can be put as a condition.
    [LO:1995:10 art. 84] «que no podrá ser superior a la que resultase de aplicar dos cuotas de multa por cada día de prisión sobre un límite máximo de dos tercios de su duración» «sin que pueda exceder de la que resulte de computar un día de trabajos por cada día de prisión sobre un límite máximo de dos
    tercios de su duración» -/
def maxFineQuotas (prison : Nat) : Nat := 2 * (2 * prison / 3)
def maxWorkDays (prison : Nat) : Nat := 2 * prison / 3

/-- In an exceptional suspension one of the two is compulsory, and at least this long.
    [LO:1995:10 art. 80] «se impondrá siempre una de las medidas a que se refieren los numerales 2.ª o 3.ª del mismo precepto, con una extensión que no podrá ser inferior a la que resulte de aplicar los criterios de conversión fijados en el mismo sobre un quinto de la pena impuesta»
    A minimum is rounded up. Repair according to means, or the agreement of mediation, is a condition too. -/
def minExceptionalQuotas (prison : Nat) : Nat := (2 * prison + 4) / 5
def minExceptionalWork (prison : Nat) : Nat := (prison + 4) / 5

/-- The compulsory minimum is never above the maximum, so there is a lawful measure for every sentence of two days or more. -/
theorem exceptional_measure_exists (p : Nat) (h : 2 ≤ p) : minExceptionalQuotas p ≤ maxFineQuotas p ∧ minExceptionalWork p ≤ maxWorkDays p := by
  simp only [minExceptionalQuotas, maxFineQuotas, minExceptionalWork, maxWorkDays]; omega

/-- A fine is no condition where offender and victim of domestic violence are bound by money.
    [LO:1995:10 art. 84] «solamente podrá imponerse cuando conste acreditado que entre ellos no existen relaciones económicas derivadas de una relación conyugal, de convivencia o filiación, o de la existencia de una descendencia común» -/
def fineConditionAllowed (familyVictim noEconomicTies : Bool) : Bool := !familyVictim || noEconomicTies

/-- What the court does on a breach.
    [LO:1995:10 art. 86] «Sea condenado por un delito cometido durante el período de suspensión y ello ponga de manifiesto que la expectativa en la que se fundaba la decisión de suspensión adoptada ya no puede ser mantenida. b) Incumpla de forma grave o reiterada las prohibiciones y deberes» «o se sustraiga al control de los servicios de gestión de penas y medidas alternativas de la Administración penitenciaria. c) Incumpla de forma grave o reiterada las condiciones que, para la suspensión, hubieran sido impuestas conforme al artículo 84. d) Facilite información inexacta o insuficiente sobre el paradero de bienes u objetos cuyo decomiso hubiera sido acordado» «no dé cumplimiento al
    compromiso de pago de las responsabilidades civiles a que hubiera sido condenado, salvo que careciera de capacidad económica para ello»
    `conduct`: prohibitions, duties and the conditions of art. 84; `falseAssetInformation`: about the own assets or the confiscated goods. -/
inductive Breach where
  | newOffence (expectationGone : Finding)
  | conduct (graveOrRepeated : Finding)
  | unpaidDamages (couldPay : Finding)
  | evadesControl
  | falseAssetInformation
  deriving DecidableEq, Repr

def Breach.revokes : Breach → Bool
  | .newOffence f | .conduct f | .unpaidDamages f => f.isEstablished
  | .evadesControl | .falseAssetInformation => true

/-- Prison left after a revocation. [LO:1995:10 art. 86] «los gastos que hubiera realizado el penado para reparar el daño causado por el delito conforme al apartado 1 del artículo 84 no serán restituidos. Sin embargo, el juez o tribunal abonará a la pena los pagos y la prestación de trabajos que hubieran sido realizados o cumplidos»
    Reading adopted: the credit uses the rates of art. 84, two quotas or one day of work for a day of prison. -/
def leftAfterRevocation (prison quotasPaid workDays : Nat) : Nat := prison - quotasPaid / 2 - workDays

/-- Whoever had paid the highest fine and is revoked still serves a third at least. -/
theorem revocation_leaves_a_third (p : Nat) : p - 2 * p / 3 ≤ leftAfterRevocation p (maxFineQuotas p) 0 := by
  simp only [leftAfterRevocation, maxFineQuotas]; omega

/-- Not paying the damages for want of money never sends to prison. -/
theorem poverty_does_not_revoke : (Breach.unpaidDamages .denied).revokes = false := rfl

/-- [LO:1995:10 art. 86] «Prorrogar el plazo de suspensión, sin que en ningún caso pueda exceder de la mitad de la duración del que hubiera sido inicialmente fijado.» -/
def maxExtension (initialMonths : Nat) : Nat := initialMonths / 2

/-- Months more for an addict whose treatment must go on at the end of the term. [LO:1995:10 art. 87] «podrá conceder razonadamente una prórroga del plazo de suspensión por tiempo no superior a dos años» -/
def maxTreatmentExtension : Nat := 24

/-- Remission at the end. [LO:1995:10 art. 87] «Transcurrido el plazo de suspensión fijado sin haber cometido el sujeto un delito que ponga de manifiesto que la expectativa en la que se fundaba la decisión de suspensión adoptada ya no puede ser mantenida, y cumplidas de forma suficiente las reglas de conducta» «No
    obstante, para acordar la remisión de la pena que hubiera sido suspendida conforme al apartado 5 del artículo 80, deberá acreditarse la deshabituación del sujeto o la continuidad del tratamiento. De lo contrario, el juez o tribunal ordenará su cumplimiento, salvo que, oídos los informes correspondientes, estime
    necesaria la continuación del tratamiento» -/
def remitted (termOver disqualifyingOffence rulesKept forAddiction curedOrStillTreated : Bool) : Bool :=
  termOver && !disqualifyingOffence && rulesKept && (!forAddiction || curedOrStillTreated)

/-! ## Expulsion of foreigners -/

inductive Origin where
  | national
  | unionCitizen (graveThreat : Finding) (tenYearsResident : Bool) (seriousOffenceOrTerrorism : Finding)
  | thirdCountry
  deriving DecidableEq, Repr

/-- Whether prison is replaced by expulsion, wholly or for its rest. `trafficking`: arts. 177 bis, 312, 313 and 318 bis.
    [LO:1995:10 art. 89] «Las penas de prisión de más de un año impuestas a un ciudadano extranjero serán sustituidas por su expulsión del territorio español.» «No procederá la sustitución cuando, a la vista de las circunstancias del hecho y las personales del autor, en particular su arraigo en España, la expulsión resulte
    desproporcionada. La expulsión de un ciudadano de la Unión Europea solamente procederá cuando represente una amenaza grave para el orden público o la seguridad pública» «Si hubiera residido en España durante los diez años anteriores procederá la expulsión cuando además» «No serán sustituidas las penas que se hubieran impuesto por la
    comisión de los delitos a que se refieren los artículos 177 bis, 312, 313 y 318 bis.» -/
def expulsion (o : Origin) (prison : Nat) (disproportionate : Finding) (trafficking : Bool) : Prop :=
  years 1 < prison ∧ disproportionate.isEstablished = false ∧ trafficking = false ∧
  match o with
  | .national => False
  | .thirdCountry => True
  | .unionCitizen threat ten serious => threat.isEstablished = true ∧ (ten = true → serious.isEstablished = true)
instance (o : Origin) (p : Nat) (f : Finding) (b : Bool) : Decidable (expulsion o p f b) := by unfold expulsion; cases o <;> infer_instance

/-- How much must be served first. [LO:1995:10 art. 89] «podrá acordar la ejecución de una parte de la pena que no podrá ser superior a dos tercios de su extensión» «Cuando hubiera sido impuesta una pena de más de cinco años de prisión, o varias penas que excedieran de esa duración, el juez o tribunal acordará la ejecución de todo o
    parte de la pena» «En estos supuestos será en todo caso de aplicación lo dispuesto en el apartado 2 de este artículo.»
    `prison`: the penalty, or the sum of several. `tenYearCitizen`: a citizen of the Union resident for ten years, to whom the rule of the long penalties applies always. Third grade or conditional release bring the expulsion forward. -/
def longestServedBeforeExpulsion (prison : Nat) (tenYearCitizen : Bool) : Nat := if years 5 < prison || tenYearCitizen then prison else 2 * prison / 3

/-- The same three years: two served at most by a newcomer, all three by a citizen of the Union resident for ten years. -/
theorem long_resident_serves_more : longestServedBeforeExpulsion (years 3) false = years 2 ∧ longestServedBeforeExpulsion (years 3) true = years 3 := by decide

/-- [LO:1995:10 art. 89] «El extranjero no podrá regresar a España en un plazo de cinco a diez años, contados desde la fecha de su expulsión» -/
def returnBanYears : Nat × Nat := (5, 10)

/-- Exactly one year of prison is not replaced; it takes a day more. For who trafficked in persons expulsion is no way out of prison. -/
theorem expulsion_limits :
    ¬ expulsion .thirdCountry (years 1) .denied false ∧ expulsion .thirdCountry (years 1 + 1) .denied false ∧ ¬ expulsion .thirdCountry (years 4) .denied true
    ∧ ¬ expulsion (.unionCitizen .denied false .denied) (years 4) .denied false := by decide

/-! ## Conditional release -/

/-- The way to conditional release. -/
inductive Release where | general | active | advanced (yearsServed : Nat) | firstShortSentence | ageOrIllness
  deriving DecidableEq, Repr

/-- Days to be served before release from a sentence of `s` days; the other requirements (third grade, good conduct, damages, activities) are the court's.
    [LO:1995:10 art. 90] «Que haya extinguido las tres cuartas partes de la pena impuesta.» «Que hayan extinguido dos terceras parte de su condena.» «podrá adelantar, una vez extinguida la mitad de la condena, la concesión de la libertad condicional en relación con el plazo previsto en el apartado anterior, hasta un máximo de noventa
    días por cada año transcurrido de cumplimiento efectivo de condena» «Que se encuentren cumpliendo su primera condena de prisión y que ésta no supere los tres años de duración. b) Que hayan extinguido la mitad de su condena.»
    [LO:1995:10 art. 91] «los penados que hubieran cumplido la edad de setenta años, o la cumplan durante la extinción de la condena, y reúnan los requisitos exigidos en el artículo anterior, excepto el de haber extinguido las tres cuartas partes de aquélla, las dos terceras partes o, en su caso, la mitad de la condena» «cuando se trate de
    enfermos muy graves con padecimientos incurables»
    Reading adopted: the advance is taken from the two thirds and never goes below the half. -/
def Release.daysToServe (r : Release) (s : Nat) : Nat :=
  match r with
  | .general => (3 * s + 3) / 4
  | .active => (2 * s + 2) / 3
  | .advanced y => max ((s + 1) / 2) ((2 * s + 2) / 3 - 90 * y)
  | .firstShortSentence => (s + 1) / 2
  | .ageOrIllness => 0

/-- Which way is open. [LO:1995:10 art. 90] «Este régimen no será aplicable a los penados que lo hayan sido por la comisión de un delito contra la libertad e indemnidad sexuales.» «Los apartados 2 y 3 no serán aplicables a las personas condenadas por la comisión de alguno de los delitos regulados en el Capítulo VII del Título XXII del Libro
    II de este Código o por delitos cometidos en el seno de organizaciones criminales.» -/
def Release.open_ (r : Release) (s : Nat) (firstPrison sexualOffence terrorismOrOrganised seventyOrIncurable : Bool) : Bool :=
  match r with
  | .general => true
  | .active | .advanced _ => !terrorismOrOrganised
  | .firstShortSentence => firstPrison && s ≤ years 3 && !sexualOffence && !terrorismOrOrganised
  | .ageOrIllness => seventyOrIncurable

/-- The ways are ordered: activity never costs time against the general rule, and nobody leaves by the first three before the half. -/
theorem release_order (s y : Nat) :
    Release.daysToServe .active s ≤ Release.daysToServe .general s ∧ Release.daysToServe (.advanced y) s ≤ Release.daysToServe .active s
    ∧ Release.daysToServe .firstShortSentence s ≤ Release.daysToServe (.advanced y) s := by
  simp only [Release.daysToServe]; omega

/-- [LO:1995:10 art. 90] «El plazo de suspensión de la ejecución del resto de la pena será de dos a cinco años. En todo caso, el plazo de suspensión de la ejecución y de libertad condicional no podrá ser inferior a la duración de la parte de pena pendiente de cumplimiento.»
    Reading adopted: where more than five years are left, the term is exactly what is left. -/
def releaseTerm (rest chosen : Nat) : Prop := years 2 ≤ chosen ∧ rest ≤ chosen ∧ chosen ≤ max (years 5) rest
instance (a b : Nat) : Decidable (releaseTerm a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whoever is released with one month left is under supervision for two years: conditional release can bind for longer than the penalty. If it is revoked the time outside is lost.
    [LO:1995:10 art. 90] «El tiempo transcurrido en libertad condicional no será computado como tiempo de cumplimiento de la condena.» -/
theorem release_can_outlast_penalty (chosen : Nat) (h : releaseTerm (months 1) chosen) : months 1 < chosen := by
  simp only [releaseTerm, years, months] at *; omega

/-- Permanent prison: first review and length of the suspension, in years.
    [LO:1995:10 art. 92] «Que el penado haya cumplido veinticinco años de su condena, sin perjuicio de lo dispuesto en el artículo 78 bis para los casos regulados en el mismo. b) Que se encuentre clasificado en tercer grado.» «La suspensión de la ejecución tendrá una duración de cinco a diez años.» «al menos cada dos años» «un plazo de hasta un año
    dentro del cual, tras haber sido rechazada una petición, no se dará curso a sus nuevas solicitudes» -/
def permanentReview (served : Nat) (specialMinimum78bis : Option Nat) (thirdGrade prognosis : Finding) : Prop :=
  specialMinimum78bis.getD 25 ≤ served ∧ thirdGrade.isEstablished = true ∧ prognosis.isEstablished = true
instance (n : Nat) (o : Option Nat) (a b : Finding) : Decidable (permanentReview n o a b) := inferInstanceAs (Decidable (_ ∧ _))

end SpanishLaw.Criminal.Suspension
