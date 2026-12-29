import SpanishLaw.Core.Terms
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Family.IntestateSuccession

/-!
# What a will may say: heirs, substitutes, trusts, conditions

The institution of heir, substitution and its limits (*sustitución fideicomisaria*, bans on alienation, successive usufructs), conditions,
charges and terms.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 763-805
LEFT OUT CC 763: the free part, in `Family/ForcedHeirship`
LEFT OUT CC 766: heirs who transmit nothing, in `Family/Incapacity`
LEFT OUT CC 772, 773: how the heir is designated, and errors in the name
LEFT OUT CC 782: the burden for an heir with a disability, in `Family/ForcedHeirship`
LEFT OUT CC 788: capitalisation of a perpetual charity charge
LEFT OUT CC 791: what the law of conditional obligations adds
LEFT OUT CC 804: what an administrator may and must do; the rules on the goods of an absentee
-/

namespace SpanishLaw.Family.WillProvisions

open SpanishLaw.Core

/-! ## The institution of heir -/

/-- A will without an heir is a will.
    [CC art. 764] «El testamento será válido aunque no contenga institución de heredero, o ésta no comprenda la totalidad de los bienes, y aunque el
    nombrado no acepte la herencia, o sea incapaz de heredar. En estos casos se cumplirán las disposiciones testamentarias hechas con arreglo a las
    leyes, y el remanente de los bienes pasará a los herederos legítimos.»
    `named`: the fractions of the heirs named; the result is what goes to the heirs of the law. -/
def restToIntestate (named : List Rat) : Rat := if named.sum ≤ 1 then 1 - named.sum else 0

theorem will_and_law_make_the_whole (named : List Rat) (h : named.sum ≤ 1) : named.sum + restToIntestate named = 1 := by
  simp only [restToIntestate, h, ite_true]; grind

/-- Testate and intestate heirs can live side by side.
    [CC art. 658] «Podrá también deferirse en una parte por voluntad del hombre, y en otra por disposición de la ley.» -/
theorem both_successions_together : restToIntestate [1 / 2, 1 / 4] = 1 / 4 := by decide +kernel

/-- What a person named in the will is.
    [CC art. 768] «El heredero instituido en una cosa cierta y determinada será considerado como legatario.» -/
inductive Position where
  | heir | legatee
  deriving DecidableEq, Repr

def positionOf (certainThingOnly : Bool) : Position := if certainThingOnly then .legatee else .heir

/-- Shares of heirs named without shares.
    [CC art. 765] «Los herederos instituidos sin designación de partes heredarán por partes iguales.»
    [CC art. 769] «los colectivamente nombrados se considerarán como si lo fueran individualmente, a no ser que conste de un modo claro que ha sido
    otra la voluntad del testador»
    [CC art. 771] «Cuando el testador llame a la sucesión a una persona y a sus hijos, se entenderán todos instituidos simultánea y no
    sucesivamente.» `singles`: the persons named one by one; `groups`: the size of each class named together. -/
def headShare (singles : Nat) (groups : List Nat) : Rat := 1 / (singles + groups.sum : Nat)

/-- To N., to M. and to the children of O., who are three: a fifth to each, not a third to the children together. -/
theorem class_counts_by_heads : headShare 2 [3] = 1 / 5 := by decide +kernel

/-- Siblings called by that word alone are the exception.
    [CC art. 770] «Si el testador instituye a sus hermanos, y los tiene carnales y de padre o madre solamente, se dividirá la herencia como en el caso de
    morir intestado.» -/
def siblingsByWill (ss : List IntestateSuccession.Sibling) : List (Nat × Rat) := IntestateSuccession.siblingShares ss 1

theorem half_brother_by_will :
    siblingsByWill [⟨1, true, .takes, []⟩, ⟨2, false, .takes, []⟩] = [(1, 2 / 3), (2, 1 / 3)] := by decide +kernel

/-- Whether a disposition with a false or unlawful motive stands; the motive itself is not written.
    [CC art. 767] «La expresión de una causa falsa de la institución de heredero o del nombramiento de legatario será considerada como no escrita, a no
    ser que del testamento resulte que el testador no habría hecho tal institución o legado si hubiese conocido la falsedad de la causa. La expresión
    de una causa contraria a derecho, aunque sea verdadera, se tendrá también por no escrita.» -/
def standsDespiteMotive (falseMotive wouldNotHaveDisposed : Bool) : Bool := !(falseMotive && wouldNotHaveDisposed)

/-! ## Simple substitution -/

/-- Why the heir named first does not take. -/
inductive Failure where
  | diedBefore | doesNotWant | cannot
  deriving DecidableEq, Repr

/-- `cases` lists the cases that the testator named; an empty list is a substitution without named cases.
    [CC art. 774] «Puede el testador sustituir una o más personas al heredero o herederos instituidos para el caso en que mueran antes que él, o no
    quieran, o no puedan aceptar la herencia. La sustitución simple, y sin expresión de casos, comprende los tres expresados en el párrafo anterior, a
    menos que el testador haya dispuesto lo contrario.» -/
def substituteTakes (named : List Failure) (f : Failure) : Bool := named.isEmpty || named.contains f

theorem bare_substitution_covers_all (f : Failure) : substituteTakes [] f = true := rfl

/-- To name one case leaves the others to the co-heirs by accretion or to the heirs of the law. -/
theorem named_case_only (f g : Failure) (h : f ≠ g) : substituteTakes [f] g = false := by
  cases f <;> cases g <;> first | rfl | exact absurd rfl h

/-- What passes to the substitute.
    [CC art. 780] «El sustituto quedará sujeto a las mismas cargas y condiciones impuestas al instituido, a menos que el testador haya dispuesto
    expresamente lo contrario, o que los gravámenes o condiciones sean meramente personales del instituido.» -/
def chargePassesToSubstitute (testatorExcluded purelyPersonal : Bool) : Bool := !testatorExcluded && !purelyPersonal

/-- Shares when heirs of unequal parts substitute each other: the vacant part `v` is divided in the proportion of the others' parts,
    whose sum is `restOfOthers`.
    [CC art. 779] «Si los herederos instituidos en partes desiguales fueren sustituidos recíprocamente, tendrán en la sustitución las mismas partes que
    en la institución, a no ser que claramente aparezca haber sido otra la voluntad del testador.»
    [CC art. 778] «Pueden ser sustituidas dos o más personas a una sola; y al contrario, una sola a dos o más herederos.» -/
def reciprocalShare (own restOfOthers v : Rat) : Rat := own + v * own / restOfOthers

theorem reciprocal_shares_make_the_whole (a b v : Rat) (h : a + b ≠ 0) :
    reciprocalShare a (a + b) v + reciprocalShare b (a + b) v = a + b + v := by unfold reciprocalShare; grind

/-- A parent or ascendant may name the heir of a child who dies before fourteen, the age from which the child can make a will.
    [CC art. 775] «Los padres y demás ascendientes podrán nombrar sustitutos a sus descendientes menores de catorce años, de ambos sexos, para el caso
    de que mueran antes de dicha edad.»
    [CC art. 777] «Las sustituciones de que hablan los dos artículos anteriores, cuando el sustituido tenga herederos forzosos, sólo serán válidas en
    cuanto no perjudiquen los derechos legitimarios de éstos.» -/
def pupillarySubstitution (byAscendant : Bool) (ageAtDeath : Nat) : Bool := byAscendant && decide (ageAtDeath < 14)

/-- The articles on such substitutes, with whether they still have a text. The second was removed in 2021. -/
def substitutionArticles : List (Nat × Bool) := [(775, true), (776, false)]

/-- FINDING: art. 777 speaks of the substitutions of the two preceding articles, and one of these, art. 776, has no text any more. The
    reference is half dead: the protection of the forced heirs now covers the substitute of the child under fourteen only. -/
theorem half_dead_reference : (substitutionArticles.filter (·.2)).map (·.1) = [775] := by decide

/-- The substitute of art. 775 and a will of the child never compete: whoever can still be substituted cannot make a will.
    [CC art. 663] «La persona menor de catorce años.» -/
theorem no_gap_between_substitute_and_will (a : Bool) (age : Nat) (h : pupillarySubstitution a age = true) : age < 14 := by
  simp [pupillarySubstitution] at h; exact h.2

/-! ## Fideicommissary substitution and bonds on property -/

/-- A chain of persons called one after the other after the first heir. `calls` counts the substitutions, `allAliveAtDeath` tells whether all
    those called live when the testator dies. -/
structure Chain where
  express : Bool
  calls : Nat
  allAliveAtDeath : Bool
  deriving DecidableEq, Repr

/-- [CC art. 781] «Las sustituciones fideicomisarias en cuya virtud se encarga al heredero que conserve y transmita a un tercero el todo o parte de la
    herencia, serán válidas y surtirán efecto siempre que no pasen del segundo grado, o que se hagan en favor de personas que vivan al tiempo del
    fallecimiento del testador.»
    Reading adopted: a degree is a call, so that two calls after the first heir are the limit for persons not yet alive. -/
def Chain.withinLimit (c : Chain) : Bool := decide (c.calls ≤ 2) || c.allAliveAtDeath

/-- [CC art. 783] «Para que sean válidos los llamamientos a la sustitución fideicomisaria, deberán ser expresos.»
    [CC art. 785] «Las sustituciones fideicomisarias que no se hagan de una manera expresa, ya dándoles este nombre, ya imponiendo al sustituido la
    obligación terminante de entregar los bienes a un segundo heredero.» -/
def Chain.valid (c : Chain) : Bool := c.express && c.withinLimit

/-- Among the living there is no limit of number, for the unborn it is two. -/
theorem living_without_limit (n : Nat) : (Chain.mk true n true).valid = true ∧ (3 ≤ n → (Chain.mk true n false).valid = false) := by
  constructor
  · simp [Chain.valid, Chain.withinLimit]
  · intro h; simp [Chain.valid, Chain.withinLimit]; omega

/-- On what the chain lies. [CC art. 782] «Las sustituciones fideicomisarias nunca podrán gravar la legítima, salvo cuando se establezcan, en los
    términos establecidos en el artículo 808, en beneficio de uno o varios hijos del testador que se encuentren en una situación de discapacidad. Si la
    sustitución fideicomisaria recayere sobre el tercio destinado a mejora, solo podrá establecerse a favor de los descendientes.» -/
inductive Part where
  | freePart | improvementThird | strictPortion
  deriving DecidableEq, Repr

def chainAllowedOn (p : Part) (forDescendants forChildWithDisability : Bool) : Bool :=
  match p with
  | .freePart => true
  | .improvementThird => forDescendants
  | .strictPortion => forChildWithDisability

/-- Bonds that a testator lays on the heir. -/
inductive Bond where
  | chain (c : Chain)
  /-- A ban on alienation. `calls` and `allAlive` as in `Chain`; `forever` is a ban without end. -/
  | noAlienation (forever : Bool) (calls : Nat) (allAlive : Bool)
  /-- Rent or pension to be paid to several persons one after the other. -/
  | successivePensions (persons : Nat)
  /-- Goods left to be used by secret instructions of the testator. -/
  | secretInstructions
  /-- Usufruct to several persons one after the other. -/
  | successiveUsufructs (persons : Nat) (allAlive : Bool)
  deriving DecidableEq, Repr

/-- [CC art. 785] «Las disposiciones que contengan prohibición perpetua de enajenar, y aun la temporal, fuera del límite señalado en el artículo 781.»
    «Las que impongan al heredero el encargo de pagar a varias personas sucesivamente, más allá del segundo grado, cierta renta o pensión.»
    «Las que tengan por objeto dejar a una persona el todo o parte de los bienes hereditarios para que los aplique o invierta según instrucciones
    reservadas que le hubiese comunicado el testador.»
    [CC art. 787] «Si llamare al usufructo a varias personas no simultánea, sino sucesivamente, se estará a lo dispuesto en el artículo 781.»
    `none`: three usufructs in a row for persons not all alive. In a chain the first heir is no degree; the articles do not say whether the
    first usufructuary is one. For the pension the heir who pays is the first person, so each receiver is a degree. -/
def Bond.effective : Bond → Option Bool
  | .chain c => some c.valid
  | .noAlienation forever calls alive => some (!forever && (Chain.mk true calls alive).withinLimit)
  | .successivePensions n => some (decide (n ≤ 2))
  | .secretInstructions => some false
  | .successiveUsufructs n alive =>
      if (Chain.mk true n alive).withinLimit then some true else if n = 3 then none else some false

/-- The exception for persons alive at the death holds for trusts, usufructs and bans on alienation, by reference to art. 781, but
    the rule on pensions repeats only the second degree: three living sisters can have a usufruct one after the other, and not a pension. -/
theorem pension_and_usufruct_for_the_living :
    (Bond.successiveUsufructs 3 true).effective = some true ∧ (Bond.successivePensions 3).effective = some false := by decide

/-- What is left of a disposition whose bond is void.
    [CC art. 786] «La nulidad de la sustitución fideicomisaria no perjudicará a la validez de la institución ni a los herederos del primer
    llamamiento; sólo se tendrá por no escrita la cláusula fideicomisaria.» For the other bonds the article is silent. -/
def firstHeirKeeps (b : Bond) : Option Bool :=
  match b with
  | .chain _ => some true
  | b => if b.effective = some true then some true else none

/-- What the first heir must hand over.
    [CC art. 783] «El fiduciario estará obligado a entregar la herencia al fideicomisario, sin otras deducciones que las que correspondan por gastos
    legítimos, créditos y mejoras, salvo el caso en que el testador haya dispuesto otra cosa.» -/
def handedOver (estate expensesCreditsImprovements : Rat) : Rat := estate - expensesCreditsImprovements

/-- [CC art. 784] «El fideicomisario adquirirá derecho a la sucesión desde la muerte del testador, aunque muera antes que el fiduciario. El derecho de
    aquél pasará a sus herederos.» -/
def finalHeirTransmits (outlivedTestator _outlivedFirstHeir : Bool) : Bool := outlivedTestator

/-- [CC art. 789] «Todo lo dispuesto en este capítulo respecto a los herederos se entenderá también aplicable a los legatarios.» So the rules above
    do not ask which of the two is bound. -/
def appliesTo (_ : Position) : Bool := true

/-! ## Conditions -/

inductive Condition where
  | impossible
  | againstLawOrMorals
  /-- Never to marry, or not again, without any limit; whether laid on a widowed person by the deceased spouse or the ascendants or
      descendants of the deceased spouse. -/
  | noMarriage (byDeceasedSpouseOrFamily : Bool)
  /-- That the heir dispose in his or her own will in favour of the testator or of another. -/
  | returnFavour
  | lawful
  deriving DecidableEq, Repr

/-- What the condition does to the disposition. -/
inductive ConditionEffect where
  | disregarded
  | binds
  | voidsDisposition
  deriving DecidableEq, Repr

/-- [CC art. 790] «Las disposiciones testamentarias, tanto a título universal como particular, podrán hacerse bajo condición.»
    [CC art. 792] «Las condiciones imposibles y las contrarias a las leyes o a las buenas costumbres se tendrán por no puestas y en nada perjudicarán al
    heredero o legatario, aun cuando el testador disponga otra cosa.»
    [CC art. 793] «La condición absoluta de no contraer primero o ulterior matrimonio se tendrá por no puesta, a menos que lo haya sido al viudo o viuda
    por su difunto consorte o por los ascendientes o descendientes de éste. Podrá, sin embargo, legarse a cualquiera el usufructo, uso o habitación, o
    una pensión o prestación personal, por el tiempo que permanezca soltero o viudo.»
    [CC art. 794] «Será nula la disposición hecha bajo condición de que el heredero o legatario haga en su testamento alguna disposición en favor del
    testador o de otra persona.» -/
def Condition.effect : Condition → ConditionEffect
  | .impossible | .againstLawOrMorals => .disregarded
  | .noMarriage byFamily => if byFamily then .binds else .disregarded
  | .returnFavour => .voidsDisposition
  | .lawful => .binds

/-- The same condition in a contract. [CC art. 1116] «Las condiciones imposibles, las contrarias a las buenas costumbres y las prohibidas por la ley
    anularán la obligación que de ellas dependa.» -/
def Condition.effectInContract : Condition → Option ConditionEffect
  | .impossible | .againstLawOrMorals => some .voidsDisposition
  | .lawful => some .binds
  | _ => none

/-- An impossible or unlawful condition is struck out of a will and strikes down a contract. -/
theorem will_is_saved_contract_is_not (c : Condition) (h : c = .impossible ∨ c = .againstLawOrMorals) :
    c.effect = .disregarded ∧ c.effectInContract = some .voidsDisposition := by
  rcases h with rfl | rfl <;> decide

/-- A benefit for the time of being unmarried or widowed. -/
def whileUnmarriedAllowed (usufructUseHabitationOrPension : Bool) : Bool := usufructUseHabitationOrPension

/-- A father who leaves the house to his daughter on condition that she never marry leaves it without the condition; if he leaves her the
    usufruct for as long as she is single, it ends with the marriage. The same will is struck out in one wording and holds in the other. -/
theorem single_life_in_two_wordings :
    (Condition.noMarriage false).effect = .disregarded ∧ whileUnmarriedAllowed true = true := by decide

inductive Kind where
  /-- It depends on the will of the heir alone. -/
  | potestative
  | casualOrMixed
  deriving DecidableEq, Repr

/-- When a condition was met. -/
structure Fulfilment where
  kind : Kind
  /-- Met only after the death, with knowledge of the condition. -/
  afterDeathKnowingly : Bool
  metBeforeWill : Bool
  testatorKnew : Bool
  /-- It can happen again. -/
  repeatable : Bool
  /-- Met at all; for a casual or mixed one, in the time that the testator set, if any. -/
  met : Bool
  deriving DecidableEq, Repr

/-- [CC art. 795] «La condición puramente potestativa impuesta al heredero o legatario ha de ser cumplida por éstos, una vez enterados de ella,
    después de la muerte del testador. Exceptúase el caso en que la condición, ya cumplida, no pueda reiterarse.»
    [CC art. 796] «Cuando la condición fuere casual o mixta, bastará que se realice o cumpla en cualquier tiempo, vivo o muerto el testador, si éste no
    hubiese dispuesto otra cosa. Si hubiese existido o se hubiese cumplido al hacerse el testamento, y el testador lo ignoraba, se tendrá por cumplida.
    Si lo sabía, sólo se tendrá por cumplida cuando fuere de tal naturaleza que no pueda ya existir o cumplirse de nuevo.» -/
def Fulfilment.counts (f : Fulfilment) : Bool :=
  f.met && match f.kind with
  | .potestative => f.afterDeathKnowingly || !f.repeatable
  | .casualOrMixed => !(f.metBeforeWill && f.testatorKnew) || !f.repeatable

/-- What cannot be done again counts whenever it was done. -/
theorem unrepeatable_counts (f : Fulfilment) (h : f.met = true) (hr : f.repeatable = false) : f.counts = true := by
  cases hk : f.kind <;> simp [Fulfilment.counts, h, hr, hk]

/-- A negative condition that depends on the heir: he or she gets the goods at once against security.
    [CC art. 800] «Si la condición potestativa impuesta al heredero o legatario fuere negativa, o de no hacer o no dar, cumplirán con afianzar que no harán o
    no darán lo que fue prohibido por el testador, y que, en caso de contravención, devolverán lo percibido con sus frutos e intereses.»
    [CC art. 801] «Si el heredero fuere instituido bajo condición suspensiva, se pondrán los bienes de la herencia en administración hasta que la condición
    se realice o haya certeza de que no podrá cumplirse. Lo mismo se hará cuando el heredero o legatario no preste la fianza en el caso del artículo
    anterior.» -/
def getsGoodsAtOnce (negativePotestative security : Bool) : Bool := negativePotestative && security

/-- Who administers the goods while a suspensive condition is pending. -/
inductive Administrator where
  | unconditionalCoheirs
  | conditionalHeir
  /-- Who would inherit if the condition failed (*heredero presunto*). -/
  | presumptiveHeir
  | thirdPersonNamedByCourt
  deriving DecidableEq, Repr

/-- `accretion`: there are heirs named without a condition, and accretion holds between them and the conditional heir.
    [CC art. 802] «La administración de que habla el artículo precedente se confiará al heredero o herederos instituidos sin condición, cuando entre ellos y el
    heredero condicional hubiere derecho de acrecer. Lo mismo se entenderá respecto de los legatarios.»
    [CC art. 803] «Si el heredero condicional no tuviere coherederos, o teniéndolos no existiese entre ellos derecho de acrecer, entrará aquél en la
    administración, dando fianza. Si no la diere, se conferirá la administración al heredero presunto, también bajo fianza; y, si ni uno ni otro
    afianzaren, los Tribunales nombrarán tercera persona, que se hará cargo de ella, también bajo fianza, la cual se prestará con intervención del
    heredero.» -/
def administrator (accretion conditionalGivesSecurity presumptiveGivesSecurity : Bool) : Administrator :=
  if accretion then .unconditionalCoheirs
  else if conditionalGivesSecurity then .conditionalHeir
  else if presumptiveGivesSecurity then .presumptiveHeir
  else .thirdPersonNamedByCourt

/-- [CC art. 803] «también bajo fianza» Art. 802 asks none of the co-heirs. -/
def Administrator.givesSecurity (a : Administrator) : Bool := a != .unconditionalCoheirs

/-- The conditional heir administers only with security and only if no co-heir would gain by accretion. -/
theorem conditional_heir_administers_iff (a c p : Bool) : administrator a c p = .conditionalHeir ↔ a = false ∧ c = true := by
  cases a <;> cases c <;> cases p <;> decide

/-- What passes to the heirs of one who died after the testator and before the condition was met, by art. 759.
    [CC art. 759] «El heredero o legatario que muera antes de que la condición se cumpla, aunque sobreviva al testador, no transmite derecho alguno a sus
    herederos.» -/
def transmitsUnder759 : Bool := false

/-- The same by art. 799.
    [CC art. 799] «La condición suspensiva no impide al heredero o legatario adquirir sus respectivos derechos y transmitirlos a sus herederos, aun antes de
    que se verifique su cumplimiento.» -/
def transmitsUnder799 : Bool := true

/-- FINDING: the Code answers one question twice, with yes and with no. The heir under a suspensive condition who outlives the testator and dies
    before the condition is met transmits nothing by art. 759 and transmits the right by art. 799. Neither article refers to the other. -/
theorem death_before_the_condition : transmitsUnder759 ≠ transmitsUnder799 := by decide

/-- So the model gives no answer in that case; if the condition was met before the heir died, and the heir outlived the
    testator, the right passes. -/
def transmits (conditionMetBeforeDeath : Bool) : Option Bool := if conditionMetBeforeDeath then some true else none

/-! ## Charges, purposes, terms -/

/-- Whether words of purpose or charge make a condition.
    [CC art. 797] «La expresión del objeto de la institución o legado, o la aplicación que haya de darse a lo dejado por el testador, o la carga que el
    mismo impusiere, no se entenderán como condición, a no parecer que ésta era su voluntad. Lo dejado de esta manera puede pedirse desde luego, y es
    transmisible a los herederos que afiancen el cumplimiento de lo mandado por el testador, y la devolución de lo percibido con sus frutos e intereses,
    si faltaren a esta obligación.» -/
def chargeIsCondition (meantAsCondition : Finding) : Bool := meantAsCondition.isEstablished

/-- In doubt a charge is not a condition and what was left can be claimed at once. -/
theorem doubt_makes_a_charge : chargeIsCondition .unassessed = false := rfl

/-- What becomes of the charge when it cannot be carried out in the terms of the will.
    [CC art. 798] «deberá cumplirse en otros, los más análogos y conformes a su voluntad» «Cuando el interesado en que se cumpla, o no, impidiere su
    cumplimiento sin culpa o hecho propio del heredero o legatario, se considerará cumplida la condición.» -/
inductive ChargeOutcome where
  | asWritten | inTheClosestTerms | deemedFulfilled | returnWithFruits
  deriving DecidableEq, Repr

def chargeOutcome (possibleAsWritten heirAtFault preventedByInterested : Bool) : ChargeOutcome :=
  if heirAtFault then .returnWithFruits
  else if preventedByInterested then .deemedFulfilled
  else if possibleAsWritten then .asWritten else .inTheClosestTerms

/-- Who holds the goods on day `today` if the heir is called from a day or until a day.
    [CC art. 805] «Será válida la designación de día o de tiempo en que haya de comenzar o cesar el efecto de la institución de heredero o del legado. En
    ambos casos, hasta que llegue el término señalado, o cuando éste concluya, se entenderá llamado el sucesor legítimo. Mas en el primer caso, no
    entrará éste en posesión de los bienes sino después de prestar caución suficiente, con intervención del instituido.» -/
inductive Holder where
  | namedHeir | heirOfTheLaw (mustGiveSecurity : Bool)
  deriving DecidableEq, Repr

def holderOn (begins ends : Option Date) (today : Date) : Holder :=
  match begins, ends with
  | some b, _ => if today < b then .heirOfTheLaw true else
      match ends with
      | some e => if e < today then .heirOfTheLaw false else .namedHeir
      | none => .namedHeir
  | none, some e => if e < today then .heirOfTheLaw false else .namedHeir
  | none, none => .namedHeir

/-- The heir of the law gives security only while waiting to hand over. -/
theorem security_only_before (b e : Option Date) (t : Date) (h : holderOn b e t = .heirOfTheLaw true) : ∃ d, b = some d ∧ t < d := by
  cases b with
  | none => cases e <;> simp [holderOn] at h <;> split at h <;> simp at h
  | some d =>
      by_cases ht : t < d
      · exact ⟨d, rfl, ht⟩
      · cases e <;> simp [holderOn, ht] at h
        split at h <;> simp at h

end SpanishLaw.Family.WillProvisions
