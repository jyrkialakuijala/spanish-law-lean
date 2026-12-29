import SpanishLaw.Core.Time
import SpanishLaw.Core.OpenTexture

/-!
# Conflict of laws

Which country's law governs persons, marriage, succession, property, contracts, damage and form; public policy and evasion of the law; proof of foreign law. The rules of the Union and the treaties go first where they exist; they are not in the cache. Contracts, damage and other obligations without a contract, succession and the property of spouses
are governed mostly by regulations of the Union: between countries they get no answer here. For these the module gives only what the code says, which still settles conflicts between the civil laws within Spain.

COVERS CC 8-12
COVERS L:2015:29 33
LEFT OUT CC 6: read only for evasion of the law
LEFT OUT CC 16: law of Aragon and spouses, in RegionalCivilStatus
LEFT OUT L:2000:1 df-26: read only for its title: certificates and enforcement under the regulation on succession
LEFT OUT CC 9: protection and support measures, parental responsibility, adoption and maintenance, all by treaty or special act; mergers
LEFT OUT CC 10: copyright; labour contracts under police laws; bodies that act for others
LEFT OUT L:2000:1 281: proof of facts
-/

namespace SpanishLaw.Public.ForeignLaw

open SpanishLaw.Core

/-- A country, by a number. Spain is 0. -/
abbrev Country := Nat
def spain : Country := 0

/-- Between whom the conflict arises: two countries, or two civil laws within Spain. In the second case the regional civil status (*vecindad civil*) takes the place of nationality, and a number stands for a territory.
    [CC art. 16] «Los conflictos de leyes que puedan surgir por la coexistencia de distintas legislaciones civiles en el territorio nacional se resolverán según las normas contenidas en el capítulo IV» «Será ley personal la determinada por la vecindad civil.» -/
inductive Conflict where
  | betweenCountries
  | withinSpain
  deriving DecidableEq, Repr

/-- What the rule of the code is worth in a matter for which the Union has its own regulation: nothing between countries, everything within Spain. Which older cases still fall under the code, the texts at hand do not say, so they get no answer either.
    [L:2015:29 art. 2] «Las normas de la Unión Europea y los tratados internacionales en los que España sea parte.» That article says so for cooperation between courts. For consumer contracts [RDLEG:2007:1 art. 67] «se determinará por lo previsto en el Reglamento (CE) n.º 593/2008 del Parlamento Europeo
    y del Consejo, de 17 de junio de 2008, sobre la ley aplicable a las obligaciones contractuales (Roma I)». For succession the procedure act has rules on Regulation 650/2012, whose own title names the law that applies. For damage and the property of spouses no text at hand names a regulation; that there is one is taken from outside the sources. -/
def underUnionRules {α : Type} (k : Conflict) (codeAnswer : α) : Option α := match k with
  | .betweenCountries => none
  | .withinSpain => some codeAnswer

/-! ## Persons -/

/-- [CC art. 9] «La ley personal correspondiente a las personas físicas es la determinada por su nacionalidad. Dicha ley regirá la capacidad y el estado
    civil, los derechos y deberes de familia y la sucesión por causa de muerte.» «respecto de las situaciones de doble nacionalidad previstas en las leyes
    españolas se estará a lo que determinen los tratados internacionales, y, si nada estableciesen, será preferida la nacionalidad coincidente con la última
    residencia habitual y, en su defecto, la última adquirida. Prevalecerá en todo caso la nacionalidad española del que ostente además otra no prevista en
    nuestras leyes o en los tratados internacionales. Si ostentare dos o más nacionalidades y ninguna de ellas fuera la española, se estará a lo que
    establece el apartado siguiente.» «Se considerará como ley personal de los que carecieren de nacionalidad o la tuvieren indeterminada, la ley del lugar
    de su residencia habitual.» -/
structure Person where
  /-- In the order in which they were acquired. -/
  nationalities : List Country
  residence : Option Country
  /-- Dual nationality that Spanish acts or treaties provide for, no treaty saying which one counts. -/
  recognisedDual : Bool
  deriving DecidableEq, Repr

def Person.law (p : Person) : Option Country := match p.nationalities with
  | [] => p.residence
  | [n] => some n
  | ns =>
    if spain ∈ ns then
      if p.recognisedDual then
        (match p.residence with
          | some r => if r ∈ ns then some r else ns.getLast?
          | none => ns.getLast?)
      else some spain
    else p.residence

theorem one_nationality (n : Country) (r : Option Country) (d : Bool) : (Person.mk [n] r d).law = some n := rfl

/-- A Spaniard with a second passport that no Spanish rule foresees stays under Spanish law wherever he lives; two foreign passports count for nothing, the
    residence decides. -/
theorem two_passports : (Person.mk [0, 7] (some 7) false).law = some spain ∧ (Person.mk [0, 7] (some 7) true).law = some 7 ∧
    (Person.mk [4, 7] (some 9) false).law = some 9 := by decide

/-- Coming of age is not lost with a change of nationality.
    [CC art. 9] «El cambio de ley personal no afectará a la mayoría de edad adquirida de conformidad con la ley personal anterior.» -/
def ofAge (byNewLaw hadBecomeOfAge : Bool) : Bool := byNewLaw || hadBecomeOfAge

/-- Whether a person can plead an incapacity of his foreign law against a contract made in Spain.
    [CC art. 10] «las personas físicas que gocen de capacidad de conformidad con la ley española solo podrán invocar su discapacidad resultante de la ley de
    otro país si, en el momento de la celebración del contrato, la otra parte hubiera conocido tal discapacidad o la hubiera ignorado en virtud de
    negligencia por su parte» -/
def mayPlead (bothInSpain capableBySpanishLaw otherKnewOrCareless : Bool) : Bool := !(bothInSpain && capableBySpanishLaw) || otherKnewOrCareless

/-- A company follows its nationality.
    [CC art. 9] «regirá en todo lo relativo a capacidad, constitución, representación, funcionamiento, transformación, disolución y extinción» -/
def companyLaw (nationality : Country) : Country := nationality

/-! ## Family and succession -/

/-- Effects of marriage, step by step. For the property of the spouses see `Marriage.propertyLaw`; nullity, separation and divorce have their own article (CC 107), not modelled here.
    [CC art. 9] «Los efectos del matrimonio se regirán por la ley personal común de los cónyuges al tiempo de contraerlo; en defecto de esta ley, por la ley
    personal o de la residencia habitual de cualquiera de ellos, elegida por ambos en documento auténtico otorgado antes de la celebración del matrimonio; a
    falta de esta elección, por la ley de la residencia habitual común inmediatamente posterior a la celebración, y, a falta de dicha residencia, por la del
    lugar de celebración del matrimonio.» -/
structure Marriage where
  lawA : Option Country
  lawB : Option Country
  residenceA : Option Country
  residenceB : Option Country
  /-- Chosen by both in an authentic document before the wedding. -/
  chosen : Option Country
  commonResidenceAfter : Option Country
  place : Country
  deriving DecidableEq, Repr

def Marriage.choice (m : Marriage) : Option Country :=
  m.chosen.filter fun c => some c = m.lawA || some c = m.lawB || some c = m.residenceA || some c = m.residenceB

def Marriage.law (m : Marriage) : Country :=
  if m.lawA = m.lawB ∧ m.lawA.isSome then m.lawA.getD m.place
  else match m.choice with
    | some c => c
    | none => m.commonResidenceAfter.getD m.place

/-- Law of the property of the spouses. -/
def Marriage.propertyLaw (m : Marriage) (k : Conflict) : Option Country := underUnionRules k m.law

/-- By the code a couple of the same nationality cannot choose. -/
theorem same_nationality_no_choice (m : Marriage) (c : Country) (h : m.lawA = some c) (k : m.lawB = some c) : m.law = c := by simp [Marriage.law, h, k]

/-- A choice of a law with no link to either of them counts for nothing. -/
theorem mixed_couple :
    (Marriage.mk (some 0) (some 7) (some 0) (some 7) none (some 9) 0).law = 9 ∧
    (Marriage.mk (some 0) (some 7) (some 0) (some 7) (some 7) (some 9) 0).law = 7 ∧
    (Marriage.mk (some 0) (some 7) (some 0) (some 7) (some 5) (some 9) 0).law = 9 := by decide

/-- By the code marriage contracts are good under any of these laws.
    [CC art. 9] «serán válidos cuando sean conformes bien a la ley que rija los efectos del matrimonio, bien a la ley de la nacionalidad o de la residencia
    habitual de cualquiera de las partes al tiempo del otorgamiento» -/
def contractOnPropertyValid (k : Conflict) (validUnder : List Country) (effects : Country) (nationalitiesAndResidences : List Country) : Option Bool :=
  underUnionRules k ((effects :: nationalitiesAndResidences).any validUnder.contains)

/-- Descent: the residence of the child, then its nationality, then Spanish law, each time when the one before is missing or does not let it be established.
    [CC art. 9] «se regirán por la ley de la residencia habitual del hijo en el momento del establecimiento de la filiación. A falta de residencia habitual
    del hijo, o si esta ley no permitiere el establecimiento de la filiación, se aplicará la ley nacional del hijo en ese momento. Si esta ley no permitiere
    el establecimiento de la filiación o si el hijo careciere de residencia habitual y de nacionalidad, se aplicará la ley sustantiva española.» -/
def descentLaw (residence nationality : Option Country) (allows : Country → Bool) : Country :=
  match residence.filter allows with
  | some r => r
  | none => match nationality.filter allows with
    | some n => n
    | none => spain

theorem favours_descent : descentLaw (some 7) (some 5) (fun c => c == 5) = 5 ∧ descentLaw (some 7) (some 5) (fun _ => false) = spain := by decide

/-- Succession by the Civil Code: the national law at death for the whole estate wherever it lies. A will good under the national law when it was made stays
    good; the forced shares follow the law at death. What the act gives the surviving spouse follows the effects of marriage, save the forced shares of the
    descendants.
    [CC art. 9] «se regirá por la Ley nacional del causante en el momento de su fallecimiento, cualesquiera que sean la naturaleza de los bienes y el país
    donde se encuentren» «conservarán su validez, aunque sea otra la ley que rija la sucesión, si bien las legítimas se ajustarán, en su caso, a esta última»
    «se regirán por la misma ley que regule los efectos del matrimonio, a salvo siempre las legítimas de los descendientes» -/
inductive EstateQuestion where
  | whoInherits
  | validityOfWill
  | forcedShares
  | spousesLegalRights
  deriving DecidableEq, Repr

def successionByCode (nationalAtDeath nationalAtWill effectsOfMarriage : Country) : EstateQuestion → Country
  | .whoInherits | .forcedShares => nationalAtDeath
  | .validityOfWill => nationalAtWill
  | .spousesLegalRights => effectsOfMarriage

def successionLaw (k : Conflict) (nationalAtDeath nationalAtWill effectsOfMarriage : Country) (q : EstateQuestion) : Option Country :=
  underUnionRules k (successionByCode nationalAtDeath nationalAtWill effectsOfMarriage q)

/-- Within Spain a new regional status changes the forced shares, not the validity of the will. Where the goods lie is not even an input. -/
theorem will_survives_new_status : successionLaw .withinSpain 0 7 7 .validityOfWill = some 7 ∧ successionLaw .withinSpain 0 7 7 .forcedShares = some 0 := by decide

/-! ## Property and obligations -/

/-- [CC art. 10] «La posesión, la propiedad, y los demás derechos sobre bienes inmuebles, así como su publicidad, se regirán por la ley del lugar donde se
    hallen. La misma ley será aplicable a los bienes muebles.» «éstos se considerarán situados en el lugar de su expedición, salvo que el remitente y el
    destinatario hayan convenido, expresa o tácitamente, que se consideren situados en el lugar de su destino» «quedarán sometidos a la ley del lugar de su
    abanderamiento, matrícula o registro. Los automóviles y otros medios de transporte por carretera quedarán sometidos a la ley del lugar donde se hallen.»
    «La emisión de los títulos-valores se atendrá a la ley del lugar en que se produzca.» -/
inductive Thing where
  | landOrMovable (place : Country)
  | inTransit (sentFrom destination : Country) (agreedDestination : Bool)
  | shipAircraftOrTrain (register : Country)
  | roadVehicle (place : Country)
  | security (issuedIn : Country)
  deriving DecidableEq, Repr

def Thing.law : Thing → Country
  | .landOrMovable p | .roadVehicle p | .security p => p
  | .inTransit s d agreed => if agreed then d else s
  | .shipAircraftOrTrain r => r

theorem goods_on_the_way : (Thing.inTransit 7 0 false).law = 7 ∧ (Thing.inTransit 7 0 true).law = 0 := by decide

/-- Contracts. The choice must be express and have some connection. Without it, land follows its place and a sale in a shop the shop; the others go by common
    nationality, common residence, place of making.
    [CC art. 10] «Se aplicará a las obligaciones contractuales la ley a que las partes se hayan sometido expresamente, siempre que tenga alguna conexión con
    el negocio de que se trate; en su defecto, la ley nacional común a las partes; a falta de ella, la de la residencia habitual común, y, en último término,
    la ley del lugar de celebración del contrato.» «No obstante lo dispuesto en el párrafo anterior, a falta de sometimiento expreso, se aplicará a los
    contratos relativos a bienes inmuebles la ley del lugar donde estén sitos, y a las compraventas de muebles corporales realizadas en establecimientos
    mercantiles, la ley del lugar en que éstos radiquen.» «en defecto de sometimiento expreso de las partes» «les será de aplicación la ley del lugar donde
    se presten los servicios» -/
inductive ContractKind where
  | onLand (place : Country)
  | saleInShop (place : Country)
  | labour (workedIn : Country)
  | gift (nationalityOfDonor : Country)
  | other
  deriving DecidableEq, Repr

structure Contract where
  kind : ContractKind
  /-- Law chosen expressly, and whether it has a connection with the business. -/
  chosen : Option (Country × Bool)
  commonNationality : Option Country
  commonResidence : Option Country
  madeIn : Country
  deriving DecidableEq, Repr

def Contract.codeLaw (c : Contract) : Country := match c.kind with
  | .gift n => n
  | k => match c.chosen with
    | some (l, true) => l
    | _ => match k with
      | .onLand p | .saleInShop p | .labour p => p
      | _ => (c.commonNationality.orElse fun _ => c.commonResidence).getD c.madeIn

def Contract.law (c : Contract) (k : Conflict) : Option Country := underUnionRules k c.codeLaw

/-- By the code a gift takes no choice of law. [CC art. 10] «Las donaciones se regirán, en todo caso, por la, ley nacional del donante.» -/
theorem gift_without_choice (n m : Country) (ch : Option (Country × Bool)) (a b : Option Country) : (Contract.mk (.gift n) ch a b m).codeLaw = n := rfl

/-- By the code a law chosen without any link to the business is not applied; a tacit choice is none. -/
theorem choice_needs_link : (Contract.mk .other (some (9, false)) none none 0).codeLaw = 0 ∧ (Contract.mk .other (some (9, true)) none none 0).codeLaw = 9 := by decide

/-- FINDING: the code still gives rules for contracts as if they were the first to be asked, while the consumer act says that contracts with consumers follow
    the regulation of the Union known as Rome I. The code does not say that it stands back; who reads it alone takes the wrong rule. Between countries the
    model gives no answer, whatever the contract. -/
theorem code_silent_on_union_rules (c : Contract) : c.law .betweenCountries = none ∧ c.law .withinSpain = some c.codeLaw := by constructor <;> rfl

/-- Obligations without a contract.
    [CC art. 10] «Las obligaciones no contractuales se regirán por la ley del lugar donde hubiere ocurrido el hecho de que deriven. La gestión de negocios se
    regulará por la ley del lugar donde el gestor realice la principal actividad. En el enriquecimiento sin causa se aplicará la ley en virtud de la cual se
    produjo la transferencia del valor patrimonial» -/
inductive Without where
  | damage (happenedIn : Country)
  | actingForAnother (mainActivityIn : Country)
  | enrichment (lawOfTransfer : Country)
  deriving DecidableEq, Repr

def Without.codeLaw : Without → Country
  | .damage p | .actingForAnother p | .enrichment p => p

def Without.law (k : Conflict) (w : Without) : Option Country := underUnionRules k w.codeLaw

/-- Between countries: no answer for damage, for succession or for the property of spouses. -/
theorem no_answer_between_countries (w : Without) (a b e : Country) (q : EstateQuestion) (m : Marriage) :
    w.law .betweenCountries = none ∧ successionLaw .betweenCountries a b e q = none ∧ m.propertyLaw .betweenCountries = none := by refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- What an agent can do towards third persons, and the manner of performance; the contract between principal and agent is a contract like others. [CC art. 10] «de no mediar sometimiento expreso, la ley del país en donde se ejerciten las facultades conferidas» «Sin embargo, se
    aplicará la ley del lugar de cumplimiento a las modalidades de la ejecución que requieran intervención judicial o administrativa.» -/
def agencyLaw (chosen : Option Country) (exercisedIn : Country) : Country := chosen.getD exercisedIn
def performanceLaw (ofObligation placeOfPerformance : Country) (needsCourtOrAuthority : Bool) : Country :=
  if needsCourtOrAuthority then placeOfPerformance else ofObligation

/-- Criminal, police and public safety laws bind all who are in Spain.
    [CC art. 8] «Las leyes penales, las de policía y las de seguridad pública obligan a todos los que se hallen en territorio español.» -/
def spanishPoliceLawBinds (inSpain : Bool) : Bool := inSpain

/-! ## Form -/

/-- An act is good in form if one of these laws is satisfied, but a form that the law of the contents makes a condition of validity is always needed.
    [CC art. 11] «se regirán por la ley del país en que se otorguen. No obstante, serán también válidos los celebrados con las formas y solemnidades exigidas
    por la ley aplicable a su contenido, así como los celebrados conforme a la ley personal del disponente o la común de los otorgantes. Igualmente serán
    válidos los actos y contratos relativos a bienes inmuebles otorgados con arreglo a las formas y solemnidades del lugar en que éstos radiquen.» «Si la ley
    reguladora del contenido de los actos y contratos exigiere para su validez una determinada forma o solemnidad, será siempre aplicada, incluso en el caso de
    otorgarse aquéllos en el extranjero.» «Será de aplicación la ley española a los contratos, testamentos y demás actos jurídicos autorizados por funcionarios
    diplomáticos o consulares de España en el extranjero.» «Si tales actos fueren otorgados a bordo de buques o aeronaves durante su navegación, se entenderán
    celebrados en el país de su abanderamiento» -/
structure FormFacts where
  /-- Attested by a Spanish consul or diplomat abroad: Spanish form counts. -/
  bySpanishConsul : Bool
  spanishFormKept : Bool
  formOfPlaceKept : Bool
  formOfContentsLawKept : Bool
  formOfPersonalLawKept : Bool
  onLand : Bool
  formOfPlaceOfLandKept : Bool
  /-- The law of the contents makes its form a condition of validity. -/
  formIsEssential : Bool
  deriving DecidableEq, Repr

def FormFacts.valid (f : FormFacts) : Bool :=
  (!f.formIsEssential || f.formOfContentsLawKept) &&
  (if f.bySpanishConsul then f.spanishFormKept
   else f.formOfPlaceKept || f.formOfContentsLawKept || f.formOfPersonalLawKept || (f.onLand && f.formOfPlaceOfLandKept))

/-- If the law of the contents asks a public deed on pain of nullity, the easier form of the place of signing does not save the act. -/
theorem essential_form_travels (f : FormFacts) (h : f.formIsEssential = true) (k : f.formOfContentsLawKept = false) : f.valid = false := by
  simp [FormFacts.valid, h, k]

theorem local_form_is_enough : FormFacts.valid ⟨false, false, true, false, false, false, false, false⟩ = true := by decide

/-! ## Limits -/

/-- What becomes of the reference to a foreign law.
    [CC art. 12] «La calificación para determinar la norma de conflicto aplicable se hará siempre con arreglo a la ley española.» «La remisión al derecho
    extranjero se entenderá hecha a su ley material, sin tener en cuenta el reenvío que sus normas de conflicto puedan hacer a otra ley que no sea la
    española.» «En ningún caso tendrá aplicación la ley extranjera cuando resulte contraria al orden público.» «Se considerará como fraude de ley la utilización
    de una norma de conflicto con el fin de eludir una ley imperativa española.» «la determinación del que sea aplicable entre ellos se hará conforme a la
    legislación de dicho Estado» «Los Tribunales y autoridades aplicarán de oficio las normas de conflicto del derecho español.» -/
structure Reference where
  country : Country
  /-- Where the conflict rules of that country send the matter. -/
  sentOnTo : Option Country
  againstPublicPolicy : Finding
  /-- A conflict rule used in order to escape a mandatory Spanish law. -/
  evasion : Finding
  contentsProved : Bool
  deriving DecidableEq, Repr

/-- Only a reference back to Spain is followed. The code allows it and does not command it: the result is Spanish law where the court takes it up. -/
def Reference.afterReturn (r : Reference) (courtTakesUpReturn : Bool) : Country :=
  if r.sentOnTo = some spain && courtTakesUpReturn then spain else r.country

/-- Law applied in the end. Evasion leads to the Spanish law that was to be evaded. `none` while the court has not assessed public policy or evasion, when public policy shuts the foreign law out (the code does not say what takes its place), or when the contents are not proved and the court has not said
    what follows.
    [CC art. 6] «no impedirán la debida aplicación de la norma que se hubiere tratado de eludir»
    [L:2015:29 art. 33] «Con carácter excepcional, en aquellos supuestos en los que no haya podido acreditarse por las partes el contenido y vigencia del
    Derecho extranjero, podrá aplicarse el Derecho español.» [L:2000:1 art. 281] «El derecho extranjero deberá ser probado en lo que respecta a su contenido y
    vigencia, pudiendo valerse el tribunal de cuantos medios de averiguación estime necesarios para su aplicación.» -/
def Reference.applied (r : Reference) (courtTakesUpReturn courtFallsBackOnSpanishLaw : Bool) : Option Country :=
  let l := r.afterReturn courtTakesUpReturn
  if l = spain then some spain
  else if r.evasion = .established then some spain
  else if r.evasion = .unassessed ∨ r.againstPublicPolicy ≠ .denied then none
  else if r.contentsProved then some l
  else if courtFallsBackOnSpanishLaw then some spain else none

/-- A reference on to a third country is never followed. -/
theorem no_third_country (c d : Country) (h : d ≠ spain) (t : Bool) (x y : Finding) (p : Bool) : (Reference.mk c (some d) x y p).afterReturn t = c := by
  simp [Reference.afterReturn, h]

theorem evasion_brings_spanish_law (r : Reference) (h : r.evasion = .established) (a b : Bool) : r.applied a b = some spain := by
  simp only [Reference.applied, h, ite_true]
  split <;> rfl

/-- FINDING: the code says that a foreign law against public policy is not applied, but not what is applied in its place. For a foreign law that cannot be
    proved the act on cooperation says at least that Spanish law can be applied, as an exception; for public policy no text says as much. -/
theorem gap_after_public_policy (fallBack : Bool) : (Reference.mk 7 none .established .denied true).applied false fallBack = none ∧
    (Reference.mk 7 none .denied .denied false).applied false true = some spain := by cases fallBack <;> decide

/-- For consumers the rule is firm: contents that cannot be established give way to Spanish law; and the protection from unfair terms holds whatever law was
    chosen, if the contract is closely linked with a state of the European Economic Area.
    [RDLEG:2007:1 art. 67] «Cuando no se haya podido determinar el contenido de la ley extranjera, se aplicará subsidiariamente la ley material española.»
    «serán aplicables a los consumidores y usuarios, cualquiera que sea la ley elegida por las partes para regir el contrato, cuando éste mantenga una
    estrecha relación con el territorio de un Estado miembro del Espacio Económico Europeo» Without that link and under a foreign law: `none`. -/
def spanishUnfairTermsRulesHold (chosen : Country) (closeLinkWithEEA : Bool) : Option Bool := if closeLinkWithEEA ∨ chosen = spain then some true else none

end SpanishLaw.Public.ForeignLaw
