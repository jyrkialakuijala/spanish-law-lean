import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Free legal aid

Who litigates free of charge, up to what income, what it includes, how the application moves the times, and what happens with the costs at the end. The income index (*IPREM*) is an input: its amount is fixed elsewhere each year.

COVERS L:1996:1 2-8, 12, 14-20, 27, 28, 32-36, da-2, da-8
LEFT OUT L:1996:1 2: end of the aid of a victim after an acquittal; crimes that make a victim
LEFT OUT L:1996:1 2: disputes across borders (arts. 46-54)
LEFT OUT L:1996:1 3, 4, 13: family unit for income tax; outward signs of wealth; papers
LEFT OUT L:1996:1 6: assistance of detained persons; experts
LEFT OUT L:1996:1 12: several persons under one defence
LEFT OUT L:1996:1 15, 33: steps between the bar and the commission
LEFT OUT L:1996:1 17: checks and notices
LEFT OUT L:1996:1 18, 19: fees after a refusal; review by the commission
LEFT OUT L:1996:1 20: procedure of the challenge
LEFT OUT L:1996:1 27: private lawyer who waives his fees
LEFT OUT L:1996:1 28: when the waiver is declared
LEFT OUT L:1996:1 34, 35: second lawyer; appeals
LEFT OUT L:1996:1 36: advance on costs between spouses
LEFT OUT L:1996:1 da-2: conditions of the consumer associations
-/

namespace SpanishLaw.Public.LegalAid

open SpanishLaw.Core

local macro "cents" : tactic => `(tactic| ((try dsimp only [NatCents] at *); omega))

/-! ## Income -/

/-- The three limits, in tenths of the yearly index.
    [L:1996:1 art. 3] «Dos veces el indicador público de renta de efectos múltiples vigente en el momento de efectuar la solicitud cuando se trate de personas no integradas en ninguna unidad familiar.» «Dos veces y media el indicador público de renta de efectos múltiples vigente en el momento de efectuar la solicitud cuando se trate de personas integradas en alguna de
    las modalidades de unidad familiar con menos de cuatro miembros.» «El triple de dicho indicador cuando se trate de unidades familiares integradas por cuatro o más miembros o que tengan reconocida su condición de familia numerosa» [L:1996:1 art. da-8] «al salario mínimo interprofesional se entenderán hechas al indicador público de renta de efectos múltiples» -/
inductive Household where
  | alone
  | family (members : Nat) (recognisedLargeFamily : Bool)
  deriving DecidableEq, Repr

def Household.tenths : Household → Nat
  | .alone => 20
  | .family n large => if 4 ≤ n || large then 30 else 25

/-- Whether income is within the limit; the limit itself still qualifies. Income is gross, yearly, of the whole unit; only the applicant's own when the interests in the case are opposed.
    [L:1996:1 art. 3] «unos recursos e ingresos económicos brutos, computados anualmente por todos los conceptos y por unidad familiar, que no superen los siguientes umbrales» «Los medios económicos serán valorados individualmente cuando el solicitante acredite la existencia de intereses familiares contrapuestos en el litigio» -/
def withinLimit (index income : NatCents) (h : Household) : Bool := decide (10 * income ≤ h.tenths * index)

/-- Income that counts. -/
def countedIncome (own ofUnit : NatCents) (opposedInterests : Bool) : NatCents := if opposedInterests then own else ofUnit

/-- With an index of 8.000 € a year: 16.000, 20.000 and 24.000 €. -/
theorem limits_example :
    withinLimit (euros 8000) (euros 16000) .alone = true ∧ withinLimit (euros 8000) (euros 16001) .alone = false ∧
    withinLimit (euros 8000) (euros 20000) (.family 3 false) = true ∧ withinLimit (euros 8000) (euros 24000) (.family 3 true) = true := by decide

/-- A larger household is never worse off. -/
theorem larger_household (i x : NatCents) (n : Nat) (l : Bool) (h : withinLimit i x .alone = true) : withinLimit i x (.family n l) = true := by
  have k := of_decide_eq_true h
  apply decide_eq_true
  simp only [Household.tenths, NatCents] at *
  split <;> omega

/-- Means of a natural person who claims for himself. Wealth is assessed too: real estate other than the home counts.
    [L:1996:1 art. 3] «careciendo de patrimonio suficiente» [L:1996:1 art. 4] «la titularidad de bienes inmuebles siempre que no constituyan la vivienda habitual del solicitante, así como los rendimientos del capital mobiliario»
    [L:1996:1 art. 5] «la Comisión de Asistencia Jurídica Gratuita ante la que se presente la solicitud podrá conceder excepcionalmente, mediante resolución motivada, el reconocimiento del derecho a las personas cuyos recursos e ingresos, aun superando los límites previstos en el artículo 3, no excedan del quíntuplo del indicador público de renta de efectos múltiples» «siempre que se
    trate de procedimientos que guarden relación con las circunstancias de salud o discapacidad» -/
inductive Means where
  | qualifies
  /-- The commission may grant it for family, health or disability. -/
  | exceptional
  | tooMuch
  deriving DecidableEq, Repr

def means (index income : NatCents) (h : Household) (enoughWealth : Finding) : Option Means :=
  if 5 * index < income then some .tooMuch
  else enoughWealth.decide .tooMuch (if withinLimit index income h then .qualifies else .exceptional)

/-- A flat that is let out can defeat the claim of a person without income. -/
theorem wealth_defeats (i : NatCents) (h : Household) : means i 0 h .established = some .tooMuch := by
  have k : ¬ 5 * i < (0 : NatCents) := by cents
  simp only [means, k, ite_false, Finding.decide]

/-! ## Persons -/

/-- In 2003 the Constitutional Court annulled in letter a) of art. 2 the word that asked of foreigners that their residence be legal; the text in force asks only that they be in Spain.
    [L:1996:1 art. 2] «Los ciudadanos españoles, los nacionales de los demás Estados miembros de la Unión Europea y los extranjeros que se encuentren en España, cuando acrediten insuficiencia de recursos para litigar.» «Las Entidades Gestoras y Servicios Comunes de la Seguridad Social, en todo caso.» «Asociaciones de utilidad pública» «Fundaciones inscritas en el Registro Público
    correspondiente.» «En el orden jurisdiccional social, además, los trabajadores y beneficiarios del sistema de Seguridad Social, tanto para la defensa en juicio como para el ejercicio de acciones para la efectividad de los derechos laborales en los procedimientos concursales.» «los ciudadanos extranjeros que acrediten insuficiencia de recursos para litigar» «a los deudores personas físicas o
    jurídicas que tengan la consideración de microempresa» «siempre que acrediten insuficiencia de recursos para litigar» «los sindicatos estarán exentos de efectuar depósitos y consignaciones en todas sus actuaciones» «Con independencia de la existencia de recursos para litigar, se reconoce el derecho de asistencia jurídica gratuita, que se les prestará de inmediato, a las víctimas de
    violencia de género, de terrorismo y de trata de seres humanos» «a quienes a causa de un accidente acrediten secuelas permanentes que les impidan totalmente la realización de las tareas de su ocupación laboral o profesional habitual y requieran la ayuda de otras personas» «inferiores a cuatro veces el indicador público de renta de efectos múltiples» «En el orden penal, las personas
    jurídicas, cuando por requerimiento judicial haya de designarse defensa letrada» «siempre que la sociedad haya sido declarada judicialmente en situación de insolvencia actual o inminente, se encuentre en concurso de acreedores o no conste actividad económica en el último ejercicio cuando, en este último caso, la sociedad se halle disuelta»
    [L:1996:1 art. da-2] «la Cruz Roja Española tendrá reconocido el derecho a la asistencia jurídica gratuita, sin necesidad de acreditar insuficiencia de recursos para litigar» «a las asociaciones de utilidad pública que tengan como fin la promoción y defensa de los derechos de las personas con discapacidad» «Sin perjuicio de lo dispuesto en el artículo 2» -/
inductive Applicant where
  /-- Spaniard or citizen of the Union, or a foreigner who is in Spain. -/
  | person
  /-- Foreigner who is not in Spain and falls under no other letter. -/
  | foreignerAbroad
  | socialSecurityBody
  | publicUtilityAssociation
  | registeredFoundation
  /-- Worker or beneficiary, before the labour courts, on social security, or for labour rights in an insolvency. -/
  | workerInLabourMatter
  /-- Foreigner in proceedings on entry, return, expulsion or asylum. -/
  | foreignerInExpulsionOrAsylum
  | microEnterprise (naturalPerson : Bool)
  | unionInInsolvency
  /-- Victim, in cases that come from it. -/
  | victim
  | disabledByAccidentForDamages
  | terrorismVictimsAssociation
  /-- Person who reported an infringement, for cases that follow from it. -/
  | informant
  | insolventCompanyAccused
  | redCrossOrDisabilityAssociation
  /-- Any other company, association or community. -/
  | otherLegalPerson
  deriving DecidableEq, Repr

inductive Test where
  /-- No means test. -/
  | noTest
  /-- Limits of a household. -/
  | household
  /-- Result of the year below three times the index. [L:1996:1 art. 3] «el resultado contable de la entidad en cómputo anual fuese inferior a la cantidad equivalente al triple del indicador público de renta de efectos múltiples» -/
  | yearlyResult
  /-- Below four times the index. -/
  | fourfold
  /-- Must prove that means are lacking, by a measure that the act does not give. -/
  | withoutMeasure
  deriving DecidableEq, Repr

def Applicant.test : Applicant → Option Test
  | .foreignerAbroad | .otherLegalPerson => none
  | .person | .foreignerInExpulsionOrAsylum => some .household
  | .publicUtilityAssociation | .registeredFoundation => some .yearlyResult
  | .microEnterprise natural => some (if natural then .household else .withoutMeasure)
  | .informant => some .fourfold
  | _ => some .noTest

/-- An ordinary company has no legal aid in a civil case, however poor. -/
theorem companies_pay : Applicant.otherLegalPerson.test = none := rfl

theorem worker_needs_no_proof : Applicant.workerInLabourMatter.test = some .noTest ∧ Applicant.victim.test = some .noTest := by decide

/-- FINDING: the act lets a company that is a micro-enterprise litigate free of charge in the special insolvency procedure if it proves that its means are not enough, but gives no measure for it: the limits by household are for natural persons, and the yearly result is only for the legal persons of letter c), associations of public utility and foundations.
    [L:1996:1 art. 3] «Se reconocerá el derecho de asistencia jurídica gratuita a las personas jurídicas mencionadas en el apartado c) del artículo anterior» -/
theorem small_company_without_measure : (Applicant.microEnterprise false).test = some .withoutMeasure := by decide

/-- FINDING: art. 6 gives certain victims advice before they file a complaint, in the terms of letter g) of art. 2. Letter g) is now about insolvent micro-enterprises and unions; the victims are in letter h).
    [L:1996:1 art. 6] «en los términos establecidos en la letra g) del artículo 2, la asistencia jurídica gratuita comprenderá asesoramiento y orientación gratuitos en el momento inmediatamente previo a la interposición de denuncia o querella» -/
inductive Letter where
  | g
  | h
  deriving DecidableEq, Repr

def letterOfVictims : Letter := .h
theorem wrong_letter : letterOfVictims ≠ .g := by decide

/-! ## What it includes -/

/-- [L:1996:1 art. 6] «cuando la intervención de estos profesionales sea legalmente preceptiva o cuando, no siéndolo, se dé alguna de las siguientes circunstancias» «la persona frente a la que se dirige el proceso penal haya ejercitado su derecho a estar asistido de abogado y así se acuerde por el juzgado o tribunal» «Exención del pago de tasas judiciales, así como del pago de depósitos necesarios para la interposición de recursos.» «sin perjuicio de que si no se le reconoce con posterioridad el derecho a la asistencia jurídica gratuita, deba
    abonar al abogado los honorarios devengados» «Excepcionalmente y cuando por inexistencia de técnicos en la materia» «cuando en el eventual proceso judicial la intervención de este profesional sea legalmente preceptiva o cuando, no siéndolo, la parte contraria actúe con él» -/
structure Case where
  lawyerCompulsory : Bool
  /-- The court asked for a lawyer by a reasoned order, so that the parties are equal. -/
  courtRequiresLawyer : Bool
  /-- A negotiation needed before suing, not the case itself. -/
  negotiation : Bool
  otherSideHasLawyer : Bool
  /-- Minor offence: the accused wants a lawyer and the court agrees, weighing the offence and the person. -/
  minorOffenceCourtAgrees : Bool
  deriving DecidableEq, Repr

def Case.freeLawyer (c : Case) : Bool := c.lawyerCompulsory || c.minorOffenceCourtAgrees || (if c.negotiation then c.otherSideHasLawyer else c.courtRequiresLawyer)

/-- In a small claim, aid gives no lawyer although the other side has one, unless the court asks for him; in the negotiation before it the lawyer of the other side is enough. -/
theorem small_claim_two_answers : Case.freeLawyer ⟨false, false, false, true, false⟩ = false ∧ Case.freeLawyer ⟨false, false, true, true, false⟩ = true := by decide

/-- What is left of notaries' and registrars' fees: a fifth, and nothing below the index itself. [L:1996:1 art. 6] «Reducción del 80 por 100 de los derechos arancelarios» «no se percibirán cuando el interesado acredite ingresos por debajo del indicador público de renta de efectos múltiples» -/
def registryFee (index income fee : NatCents) : NatCents := if income < index then 0 else applyBpsFloor fee 2000

/-- What the aid reaches in time: the whole instance with enforcement and the appeals, but no other case. [L:1996:1 art. 7] «en el transcurso de una misma instancia se extiende a todos sus trámites e incidencias, incluida la ejecución, pero no podrá aplicarse a un proceso distinto» «se mantendrá para la interposición y sucesivos trámites de los recursos» -/
inductive Step where
  | sameInstance
  | enforcement
  | appeal
  | otherCase
  deriving DecidableEq, Repr

def covered : Step → Bool
  | .otherCase => false
  | _ => true

/-! ## Application -/

/-- Whether an application comes in time: before the claim or the answer, or later if the need arose later; never after the case has ended, save for enforcement. No effect backwards.
    [L:1996:1 art. 8] «No se reconocerá el derecho a la asistencia jurídica gratuita ni a prestaciones distintas de las solicitadas al actor una vez presentada la demanda, o al demandado una vez formulada su contestación, salvo que en su solicitud acrediten» «No procederá la solicitud del derecho cuando el proceso ya hubiera finalizado mediante resolución firme, salvo que se refiera a su
    ejecución.» -/
def applicationInTime (ownPleadingFiled needAroseLater caseFinal forEnforcement : Bool) : Bool :=
  if caseFinal then forEnforcement else !ownPleadingFiled || needAroseLater

theorem too_late_after_claim : applicationInTime true false false false = false := by decide

/-- The application by itself does not stop the case; the clerk can stop it if it was made within the procedural time.
    [L:1996:1 art. 16] «La solicitud de reconocimiento del derecho a la asistencia jurídica gratuita no suspenderá el curso del proceso o expediente administrativo.» «No obstante, a fin de evitar que el transcurso de los plazos pueda provocar la preclusión de un trámite o la indefensión de cualquiera de las partes, el secretario judicial o el órgano administrativo, de oficio o a petición de
    éstas, podrá decretar la suspensión» «siempre que la solicitud del derecho se hubiera formulado en los plazos establecidos en las leyes procesales o administrativas» -/
def caseStops (clerkOrdersStay appliedInTime : Bool) : Bool := clerkOrdersStay && appliedInTime

/-- An application before the case interrupts prescription and suspends lapse; the prescription runs again from the notice of the provisional lawyer or of the decision, and in any event two months after the application.
    [L:1996:1 art. 16] «éstas quedarán interrumpidas o suspendidas, respectivamente, hasta la designación provisional de abogado» «se reanudará desde la notificación al solicitante de la designación provisional de abogado por el Colegio de Abogados o, en su caso, desde la notificación del reconocimiento o denegación del derecho por la Comisión de Asistencia Jurídica Gratuita y, en todo caso, en el
    plazo de dos meses desde la presentación de la solicitud»
    An application that was refused, clearly abusive and made only to gain time can be disregarded by the court, so `none` for it: «el órgano judicial que conozca de la causa podrá computar los plazos en los estrictos términos legalmente previstos». -/
def runsAgainAfter (abusiveAndRefused : Bool) (applied : Date) (lawyerOrDecisionNotified : Option Date) : Option Date :=
  if abusiveAndRefused then none else some (match lawyerOrDecisionNotified with
    | some d => Date.min d (applied.addMonths 2)
    | none => applied.addMonths 2)
/-- The ordinary case. -/
def runsAgain (applied : Date) (lawyerOrDecisionNotified : Option Date) : Date := (runsAgainAfter false applied lawyerOrDecisionNotified).getD applied

theorem two_months_at_most (a : Date) (n : Option Date) : runsAgain a n ≤ a.addMonths 2 := by
  cases n with
  | none => exact Date.le_refl _
  | some d => exact Date.min_le_right _ _

/-- FINDING: the prescription is said to be interrupted, and then to be resumed. After an interruption the whole time starts anew; what is resumed after a pause is the rest. The article uses the words of the pause for both, and leaves open which the claimant has when the lawyer is named. The two readings, for a claim with a time in months of which some were used: -/
def leftInterrupted (total _used : Nat) : Nat := total
def leftResumed (total used : Nat) : Nat := total - used
theorem two_readings (t u : Nat) (h : 0 < u) (k : u ≤ t) : leftResumed t u < leftInterrupted t u := by simp only [leftResumed, leftInterrupted]; omega

/-- Silence of the commission for thirty days confirms what the bar decided; if the bar too was silent, the aid is granted.
    [L:1996:1 art. 17] «dictará resolución, en el plazo máximo de treinta días, contados a partir de la recepción del expediente por la Comisión» «quedarán ratificadas las decisiones que previamente hubieran podido adoptar los Colegios de Abogados o de Procuradores» «Si el Colegio de Abogados no hubiere dictado ninguna resolución, el silencio de la Comisión será positivo.»
    [L:1996:1 art. 15] «procederá en el plazo máximo de quince días» -/
def onSilence (barNamedLawyer : Option Bool) : Bool := barNamedLawyer.getD true

theorem silence : onSilence none = true ∧ onSilence (some false) = false ∧ onSilence (some true) = true := by decide

/-- Days to complete the papers, and to challenge the decision, without a lawyer and in writing. Working days are said only of the first. [L:1996:1 art. 14] «en el plazo de diez días hábiles» [L:1996:1 art. 20] «en el plazo de diez días desde la notificación de la resolución» -/
def daysToComplete : Nat := 10
def daysToChallenge : Nat := 10

/-- Withdrawn when a wrong or false statement was decisive, or when the court finds abuse, recklessness, bad faith or evasion. [L:1996:1 art. 19] «La declaración errónea, el falseamiento u ocultación de datos por los solicitantes de asistencia jurídica gratuita, que hayan sido determinantes para el reconocimiento del derecho» «abuso de derecho, temeridad, mala fe o fraude de ley en su ejercicio» -/
def withdrawn (wrongData decisive : Bool) (abuse : Finding) : Option Bool := if wrongData && decisive then some true else abuse.decide true false

/-- An error in good faith is enough. -/
theorem honest_error_too : withdrawn true true .denied = some true := by decide

/-- The lawyer who thinks the claim hopeless has fifteen days from his appointment to say so; after that he must act. A defendant in a criminal case is always defended.
    [L:1996:1 art. 32] «dentro de los 15 días siguientes a su designación» «éste queda obligado a asumir la defensa» «Salvo lo dispuesto en el artículo anterior, la defensa del acusado o imputado será obligatoria.» [L:1996:1 art. 34] «En caso de que el Colegio de Abogados y el Ministerio Fiscal estimaran indefendible la pretensión, la Comisión de Asistencia Jurídica Gratuita desestimará la
    solicitud.» -/
def refusedAsHopeless (lawyerSaysInTime barAgrees prosecutorAgrees criminalDefendant : Bool) : Bool := !criminalDefendant && lawyerSaysInTime && barAgrees && prosecutorAgrees

/-- Aid without the appointed lawyer: both lawyer and *procurador* are chosen, or neither. [L:1996:1 art. 28] «afectando simultáneamente esta renuncia al abogado y procurador» «no implicará la pérdida de las demás prestaciones reconocidas» [L:1996:1 art. 27] «sin que en ningún caso puedan actuar simultáneamente un abogado de oficio y un procurador libremente elegido, o viceversa, salvo que el
    profesional de libre elección renunciara por escrito a percibir sus honorarios» -/
def mixAllowed (appointedLawyer appointedProcurador chosenOneWaivesFees : Bool) : Bool := appointedLawyer == appointedProcurador || chosenOneWaivesFees

/-! ## Costs at the end -/

/-- What the person with aid owes when the case is over.
    [L:1996:1 art. 36] «éste quedará obligado a pagar las causadas en su defensa y las de la parte contraria, si dentro de los tres años siguientes a la terminación del proceso viniere a mejor fortuna» «venciendo en el pleito el beneficiario de la justicia gratuita, deberá éste pagar las costas causadas en su defensa, siempre que no excedan de la tercera parte de lo que en él haya obtenido. Si
    excedieren se reducirán a lo que importe dicha tercera parte» «deberá la parte contraria abonar las costas causadas en la defensa y representación de aquella» -/
inductive End where
  | wonWithCosts
  /-- Won, no decision on costs. -/
  | wonWithoutCosts (obtained : NatCents)
  | condemnedToCosts (fortuneImprovedOn : Option Date) (ended : Date) (costsOfOther : NatCents)
  | lostWithoutCosts
  deriving DecidableEq, Repr

def owes (ownCosts : NatCents) : End → NatCents
  | .wonWithCosts | .lostWithoutCosts => 0
  | .wonWithoutCosts o => min ownCosts (o / 3)
  | .condemnedToCosts (some d) e other => if d ≤ e.addYears 3 then ownCosts + other else 0
  | .condemnedToCosts none _ _ => 0

theorem never_more_than_a_third (c o : NatCents) : 3 * owes c (.wonWithoutCosts o) ≤ o := by simp only [owes]; cents

theorem costs_example :
    owes (euros 3000) (.wonWithoutCosts (euros 6000)) = euros 2000 ∧
    owes (euros 3000) (.condemnedToCosts (some ⟨2029, 5, 10⟩) ⟨2026, 5, 10⟩ (euros 1000)) = euros 4000 ∧
    owes (euros 3000) (.condemnedToCosts (some ⟨2029, 5, 11⟩) ⟨2026, 5, 10⟩ (euros 1000)) = 0 := by decide

/-- Presumed improvement of fortune. The act measures it by twice the module of art. 3; two readings: the limit of the household, or the index itself.
    [L:1996:1 art. 36] «Se presume que ha venido a mejor fortuna cuando sus ingresos y recursos económicos por todos los conceptos superen el doble del módulo previsto en el artículo 3, o si se hubieran alterado sustancialmente las circunstancias y condiciones tenidas en cuenta» -/
def betterFortuneByLimit (index income : NatCents) (h : Household) : Bool := decide (2 * h.tenths * index < 10 * income)
def betterFortuneByIndex (index income : NatCents) : Bool := decide (2 * index < income)

/-- FINDING: art. 36 takes twice "the module provided for in art. 3", but art. 3 provides for no module: it sets limits (*umbrales*) of two, two and a half and three times the index. If the module is the index, a family of four that was entitled to aid with an income of three times the index is presumed to have come to better fortune on the day it was granted, although nothing has
    changed. Only the limit of the household fits all households. The presumption is declared by the commission and can be challenged.
    [L:1996:1 art. 3] «que no superen los siguientes umbrales» [L:1996:1 art. 36] «Le corresponderá a la Comisión la declaración de si el beneficiario ha venido a mejor fortuna» -/
theorem fortune_without_change : withinLimit (euros 8000) (euros 24000) (.family 4 false) = true ∧ betterFortuneByIndex (euros 8000) (euros 24000) = true ∧
    betterFortuneByLimit (euros 8000) (euros 24000) (.family 4 false) = false := by decide

/-- By the limit, nobody who still qualifies has come to better fortune. -/
theorem limit_reading_is_safe (i x : NatCents) (h : Household) (k : withinLimit i x h = true) : betterFortuneByLimit i x h = false := by
  simp only [withinLimit, betterFortuneByLimit, decide_eq_true_eq, decide_eq_false_iff_not] at *
  have e : 2 * h.tenths * i = 2 * (h.tenths * i) := Nat.mul_assoc _ _ _
  rw [e]
  generalize h.tenths * i = y at *
  cents

end SpanishLaw.Public.LegalAid
