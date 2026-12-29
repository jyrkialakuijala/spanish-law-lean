import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Insurance of persons

Life, accident, sickness, funeral costs and dependency: on whose life a policy can be made, who gets the money, wrong declarations and wrong age, suicide, and unpaid
premiums.

COVERS L:1980:50 80-106
COVERS L:1980:50 106-bis, 106-ter, 106-quater
LEFT OUT L:1980:50 80, 81, 105: what insurance of persons and insurance of groups are
LEFT OUT L:1980:50 83: definition of life insurance; support of an insured person with a disability is modelled as a consent of a representative
LEFT OUT L:1980:50 87, 94, 97: advances and the tables of surrender values of the policy
LEFT OUT L:1980:50 88: that in insolvency the representatives of the creditors can ask for the reduction of the insurance
LEFT OUT L:1980:50 95: reduction on request of the policyholder
LEFT OUT L:1980:50 98: that the parties may agree on surrender where the act does not give it
LEFT OUT L:1980:50 104: degree of disability by medical experts
LEFT OUT L:1980:50 106-ter: what the insurer of dependency promises
LEFT OUT L:1980:50 106-quater: list of providers

The general part (declaration of the risk, premium, default interest) is in `Civil/Insurance.lean`. An insurance linked to a mortgage loan: `Civil/MortgageCredit.lean`.
-/

namespace SpanishLaw.Civil.LifeInsurance

open SpanishLaw.Core

/-! ## Contract -/

structure DeathCover where
  policyholderIsInsured : Bool
  /-- Written consent of the insured. -/
  insuredConsents : Bool
  /-- His interest in the insurance can be presumed otherwise. -/
  interestPresumed : Bool
  insuredAge : Nat
  /-- The insured has a disability and somebody with a representative measure of support. -/
  representedForDisability : Bool
  /-- Written authorisation of the legal representatives or of that person. -/
  representativeAuthorises : Bool
  /-- The cover for death is not above the premium paid or the surrender value. -/
  onlyReturnsPremium : Bool
  deriving DecidableEq, Repr

/-- Whether an insurance for the case of death can be made on that life.
    [L:1980:50 art. 83] «En los seguros para caso de muerte, si son distintas las personas del tomador del seguro y del asegurado, será preciso
    el consentimiento de este, dado por escrito, salvo que pueda presumirse de otra forma su interés por la existencia del seguro.» «Si el
    asegurado es menor de edad, será necesaria, además, la autorización por escrito de sus representantes legales. Si el asegurado es una persona
    con discapacidad, será necesaria igualmente la autorización por escrito de la persona que ejerza la medida de apoyo representativa. No se
    podrá contratar un seguro para caso de muerte sobre la cabeza de menores de catorce años de edad. Se exceptúan de esta prohibición, los
    contratos de seguros en los que la cobertura de muerte resulte inferior o igual a la prima satisfecha por la póliza o al valor de rescate.» -/
def DeathCover.valid (c : DeathCover) : Bool :=
  (c.policyholderIsInsured || c.insuredConsents || c.interestPresumed) &&
    ((decide (18 ≤ c.insuredAge) && !c.representedForDisability) || c.representativeAuthorises) &&
    (decide (14 ≤ c.insuredAge) || c.onlyReturnsPremium)

/-- Nobody can win by the death of a child under fourteen, not even with the consent of all. -/
theorem no_gain_from_a_childs_death (c : DeathCover) (a : c.insuredAge < 14) (p : c.onlyReturnsPremium = false) : c.valid = false := by
  have : ¬ 14 ≤ c.insuredAge := by omega
  simp [DeathCover.valid, this, p]

/-- A grave illness at the start does not take the risk away. [L:1980:50 art. 83] «en los seguros sobre la vida se entiende que existe riesgo si
    en el momento de la contratación no se ha producido el evento objeto de la cobertura otorgada en la póliza.» Text since 26 July 2025. -/
def riskExists (eventHappened _alreadyIll : Bool) : Bool := !eventHappened

/-! ## Beneficiary -/

/-- Forms in which a beneficiary is named. A revocation needs the form in which he had been named; that comparison is not modelled. These rules
    and those on consent and on several beneficiaries hold for accident insurance too (art. 100).
    [L:1980:50 art. 84] «El tomador del seguro podrá designar beneficiario o modificar la designación anteriormente realizada, sin necesidad de
    consentimiento del asegurador. La designación del beneficiario podrá hacerse en la póliza, en una posterior declaración escrita comunicada al
    asegurador o en testamento.»
    [L:1980:50 art. 87] «La revocación deberá hacerse en la misma forma establecida para la designación.» -/
inductive Naming where
  | inPolicy
  | writtenDeclaration (toldInsurer : Bool)
  | inWill
  | orally
  deriving DecidableEq, Repr

def Naming.valid : Naming → Bool
  | .inPolicy | .inWill => true
  | .writtenDeclaration t => t
  | .orally => false

/-- Whether the policyholder can still revoke. [L:1980:50 art. 87] «El tomador del seguro puede revocar la designación del beneficiario en
    cualquier momento, mientras no haya renunciado expresamente y por escrito a tal facultad.» «El tomador perderá los derechos de rescate,
    anticipo, reducción y pignoración de la póliza si renuncia a la facultad de revocación.» -/
def mayRevoke (waivedExpresslyInWriting : Bool) : Bool := !waivedExpresslyInWriting
def keepsSurrenderRights (waivedExpresslyInWriting : Bool) : Bool := !waivedExpresslyInWriting

/-- How a beneficiary was described. -/
inductive Description where
  | byName
  | childrenOf
  | heirsOfPolicyholder | heirsOfInsured | heirsUnspecified
  | spouse
  deriving DecidableEq, Repr

/-- A person who claims under the description, as things were on the day of the death of the insured. -/
structure Claimant where
  named : Bool
  /-- Descendant of the person named, with a right to the inheritance; grandchildren count. -/
  descendantWithRight : Bool
  heirOfPolicyholder : Bool
  heirOfInsured : Bool
  spouseThen : Bool
  /-- Spouse on the day on which the policy was made. -/
  spouseAtContract : Bool
  renouncedInheritance : Bool
  deriving DecidableEq, Repr

/-- [L:1980:50 art. 85] «En caso de designación genérica de los hijos de una persona como beneficiarios, se entenderán como hijos todos sus
    descendientes con derecho a herencia. Si la designación se hace en favor de los herederos del tomador, del asegurado o de otra persona, se
    considerarán como tales los que tengan dicha condición en el momento del fallecimiento del asegurado. Si la designación se hace en favor de
    los herederos sin mayor especificación, se considerarán como tales los del tomador del seguro que tengan dicha condición en el momento del
    fallecimiento del asegurado. La designación del cónyuge como beneficiario atribuirá tal condición igualmente al que lo sea en el momento del
    fallecimiento del asegurado. Los beneficiarios que sean herederos conservarán dicha condición aunque renuncien a la herencia.» Reading
    adopted for the spouse: only the one at the time of the death counts; *igualmente* means "likewise", as for heirs, not "also". -/
def Description.fits (d : Description) (c : Claimant) : Bool := match d with
  | .byName => c.named
  | .childrenOf => c.descendantWithRight
  | .heirsOfPolicyholder | .heirsUnspecified => c.heirOfPolicyholder
  | .heirsOfInsured => c.heirOfInsured
  | .spouse => c.spouseThen

/-- The divorced spouse gets nothing under "my spouse", the new one does; an heir who refused an inheritance full of debts keeps the insurance. -/
theorem who_is_meant :
    Description.spouse.fits ⟨false, false, false, false, false, true, false⟩ = false ∧ Description.spouse.fits ⟨false, false, false, false, true, false, false⟩ = true ∧
    Description.heirsUnspecified.fits ⟨false, false, true, false, false, false, true⟩ = true := by decide

/-- Share of one beneficiary, down to whole cents. Equal parts, or for heirs by their share in the inheritance (`num / den`), unless agreed
    otherwise. The part of one who does not acquire goes to the others, so only those who acquire are counted.
    [L:1980:50 art. 86] «la prestación convenida se distribuirá, salvo estipulación en contrario, por partes iguales. Cuando se haga en favor de
    los herederos, la distribución tendrá lugar en proporción a la cuota hereditaria, salvo pacto en contrario. La parte no adquirida por un
    beneficiario acrecerá a los demás.» -/
def beneficiaryShare (benefit : NatCents) (asHeirs : Bool) (acquiring : Nat) (num den : Nat) : NatCents :=
  if asHeirs then benefit * num / den else benefit / acquiring

/-- Where the money goes.
    [L:1980:50 art. 84] «Si en el momento del fallecimiento del asegurado no hubiere beneficiario concretamente designado, ni reglas para su
    determinación, el capital formará parte del patrimonio del tomador.»
    [L:1980:50 art. 92] «La muerte del asegurado, causada dolosamente por el beneficiario, privará a éste del derecho a la prestación establecida
    en el contrato, quedando ésta integrada en el patrimonio del tomador.» -/
inductive Recipient where
  | beneficiary | estateOfPolicyholder
  deriving DecidableEq, Repr

def recipient (beneficiaryDeterminable beneficiaryKilledWithIntent : Bool) : Recipient :=
  if beneficiaryDeterminable && !beneficiaryKilledWithIntent then .beneficiary else .estateOfPolicyholder

/-- FINDING: a killer may still gain. What a beneficiary who killed loses goes to the estate of the policyholder, and the act does not keep the
    killer from inheriting it; that depends on the rules on unworthiness in the Civil Code, which ask for a conviction and look at the family of
    the one who is inherited from: [CC art. 756] «El que fuera condenado por sentencia firme por haber atentado contra la vida» Where the killer is
    the policyholder himself, the money stays in his own estate. Not said: whether with several beneficiaries his part goes to the others by
    art. 86 instead. [L:1980:50 art. 92] «quedando ésta integrada en el patrimonio del
    tomador» -/
theorem killer_beneficiary (d : Bool) : recipient d true = .estateOfPolicyholder := by cases d <;> rfl

/-- Creditors and heirs of the policyholder cannot stop the payment; they can claim premiums paid in fraud of their rights from the beneficiary.
    [L:1980:50 art. 88] «La prestación del asegurador deberá ser entregada al beneficiario, en cumplimiento del contrato, aun contra las
    reclamaciones de los herederos legítimos y acreedores de cualquier clase del tomador del seguro. Unos y otros podrán, sin embargo, exigir al
    beneficiario el reembolso del importe de las primas abonadas por el contratante en fraude de sus derechos.» -/
def othersCanClaim (_benefit premiumsInFraud : NatCents) : NatCents := premiumsInFraud

/-- They reach the premiums, never the capital. -/
theorem capital_is_safe (b₁ b₂ p : NatCents) : othersCanClaim b₁ p = othersCanClaim b₂ p := rfl

/-! ## Wrong declarations -/

/-- Whether the insurer can still attack the contract for a wrong declaration. `shorter`: end of a shorter term set in the policy. The age has a
    rule of its own below.
    [L:1980:50 art. 89] «Sin embargo, el asegurador no podrá impugnar el contrato una vez transcurrido el plazo de un año, a contar desde la
    fecha de su conclusión, a no ser que las partes hayan fijado un término más breve en la póliza y, en todo caso, salvo que el tomador del
    seguro haya actuado con dolo. Se exceptúa de esta norma la declaración inexacta relativa a la edad del asegurado» -/
def mayAttack (concluded today : Date) (shorter : Option Date) (intent : Bool) : Bool :=
  intent || decide (today ≤ Date.min (civilExpiry concluded (.years 1)) (shorter.getD (civilExpiry concluded (.years 1))))

/-- Concluded on 5 May 2025: on 5 May 2026 it can be attacked, on the 6th only for intent. Gross fault is no longer enough. -/
theorem attack_example :
    mayAttack ⟨2025, 5, 5⟩ ⟨2026, 5, 5⟩ none false = true ∧ mayAttack ⟨2025, 5, 5⟩ ⟨2026, 5, 6⟩ none false = false ∧ mayAttack ⟨2025, 5, 5⟩ ⟨2040, 1, 1⟩ none true = true := by decide

/-- Wrong age: what the insurer pays, and what premium he gives back without interest. `proper`: premium of the true age. `beyondLimit`: the true
    age at the start was above the limit of admission; then he can attack the contract.
    [L:1980:50 art. 90] «el asegurador sólo podrá impugnar el contrato si la verdadera edad del asegurado en el momento de la entrada en vigor
    del contrato excede de los límites de admisión establecidos por aquél. En otro caso, si como consecuencia de una declaración inexacta de la
    edad, la prima pagada es inferior a la que correspondería pagar, la prestación del asegurador se reducirá en proporción a la prima percibida.
    Si, por el contrario, la prima pagada es superior a la que debería haberse abonado, el asegurador está obligado a restituir el exceso de las
    primas percibidas sin intereses.» -/
def wrongAge (benefit paid proper : Nat) (beyondLimit : Bool) : Option (Nat × Nat) :=
  if beyondLimit then none
  else if paid < proper then some (benefit * paid / proper, 0) else some (benefit, paid - proper)

theorem wrong_age_example :
    wrongAge (euros 60000) (euros 400) (euros 500) false = some (euros 48000, 0) ∧ wrongAge (euros 60000) (euros 500) (euros 400) false = some (euros 60000, euros 100) := by decide

/-! ## Death -/

/-- Suicide: covered after a year, unless the policy sets another rule. Only a conscious and voluntary act counts.
    [L:1980:50 art. 93] «Salvo pacto en contrario, el riesgo de suicidio del asegurado quedará cubierto a partir del transcurso de un año del
    momento de la conclusión del contrato. A estos efectos se entiende por suicidio la muerte causada consciente y voluntariamente por el propio
    asegurado.»
    [L:1980:50 art. 91] «En el seguro para caso de muerte el asegurador sólo se libera de su obligación si el fallecimiento del asegurado tiene
    lugar por alguna de las circunstancias expresamente excluidas en la póliza.» -/
def suicideCovered (concluded death : Date) (consciousAndVoluntary : Bool) (agreed : Option Bool) : Bool :=
  !consciousAndVoluntary || agreed.getD (decide (civilExpiry concluded (.years 1) < death))

theorem suicide_example :
    suicideCovered ⟨2025, 3, 1⟩ ⟨2026, 3, 1⟩ true none = false ∧ suicideCovered ⟨2025, 3, 1⟩ ⟨2026, 3, 2⟩ true none = true ∧ suicideCovered ⟨2025, 3, 1⟩ ⟨2025, 4, 1⟩ false none = true := by decide

/-- Any other death is covered unless the policy excludes its cause in express words. [L:1980:50 art. 91] «sólo se libera de su obligación» -/
def deathCovered (causeExpresslyExcluded : Bool) : Bool := !causeExpresslyExcluded

/-! ## Unpaid premium, surrender -/

inductive Kind where
  | wholeLifeOrMixed
  /-- Paid on survival only, or for death within a term. -/
  | survivalOrTermDeath
  deriving DecidableEq, Repr

inductive UnpaidEffect where
  /-- Cover suspended after a month, by the general rule. -/
  | suspension
  /-- The insurance goes on for a smaller sum by the table of the policy. -/
  | reducedSum
  deriving DecidableEq, Repr

/-- What an unpaid later premium does. `termInPolicy`: months after which the sum is reduced only; it cannot be longer than two years.
    [L:1980:50 art. 95] «Una vez transcurrido el plazo previsto en la póliza, que no podrá ser superior a dos años desde la vigencia del
    contrato, no se aplicará el párrafo dos del artículo quince sobre falta de pago de la prima. A partir de dicho plazo, la falta de pago de la
    prima producirá la reducción del seguro conforme a la tabla de valores inserta en la póliza.»
    [L:1980:50 art. 98] «En los seguros de supervivencia y en los seguros temporales para caso de muerte no será de aplicación lo dispuesto en
    los artículos noventa y cuatro, noventa y cinco, noventa y seis y noventa y siete.» -/
def unpaidEffect (k : Kind) (inForce dueOn : Date) (termInPolicy : Nat) : UnpaidEffect := match k with
  | .survivalOrTermDeath => .suspension
  | .wholeLifeOrMixed => if civilExpiry inForce (.months (min termInPolicy 24)) < dueOn then .reducedSum else .suspension

/-- A term insurance for death, such as most of those tied to a loan, never keeps a reduced value, however long it was paid. -/
theorem term_insurance_keeps_nothing (a b : Date) (t : Nat) : unpaidEffect .survivalOrTermDeath a b t = .suspension := rfl

/-- Right to surrender the policy for money. [L:1980:50 art. 96] «El tomador que haya pagado las dos primeras anualidades de la prima a la que
    corresponda el plazo inferior previsto en la póliza podrá ejercitar el derecho de rescate mediante la oportuna solicitud, conforme a las
    tablas de valores fijadas en la póliza.» -/
def maySurrender (k : Kind) (yearsPaid : Nat) (irrevocableBeneficiary agreedInPolicy : Bool) : Bool :=
  !irrevocableBeneficiary && ((k == .wholeLifeOrMixed && decide (2 ≤ yearsPaid)) || agreedInPolicy)

/-- Rehabilitation of the policy. [L:1980:50 art. 95] «El tomador tiene derecho a la rehabilitación de la póliza, en cualquier momento, antes del
    fallecimiento del asegurado, debiendo cumplir para ello las condiciones establecidas en la póliza.» -/
def mayRehabilitate (insuredAlive meetsConditions : Bool) : Bool := insuredAlive && meetsConditions

/-- Assignment or pledge of the policy: whether it is open, and it revokes the beneficiary. [L:1980:50 art. 99] «El tomador podrá, en cualquier
    momento, ceder o pignorar la póliza, siempre que no haya sido designado beneficiario con carácter irrevocable. La cesión o pignoración de la
    póliza implica la revocación del beneficiario.» -/
def mayAssign (irrevocableBeneficiary : Bool) : Bool := !irrevocableBeneficiary
def beneficiaryAfterAssignment (assigned : Bool) : Bool := !assigned

/-! ## Recourse, accidents, sickness -/

/-- What the insurer who paid can ask of the one who caused death or injury: nothing but the costs of medical care.
    [L:1980:50 art. 82] «En los seguros de personas el asegurador, aun después de pagada la indemnización, no puede subrogarse en los derechos
    que en su caso correspondan al asegurado contra un tercero como consecuencia del siniestro. Se exceptúa de lo dispuesto en el párrafo
    anterior lo relativo a los gastos de asistencia sanitaria.» -/
def recourseAgainstCulprit (_capitalPaid medicalCosts : NatCents) : NatCents := medicalCosts

/-- The family keeps both the insurance and the whole claim against the culprit. -/
theorem insurance_and_damages_add_up (capital : NatCents) : recourseAgainstCulprit capital 0 = 0 := rfl

/-- What an accident is, if the policy does not draw it otherwise.
    [L:1980:50 art. 100] «Sin perjuicio de la delimitación del riesgo que las partes efectúen en el contrato, se entiende por accidente la lesión
    corporal que deriva de una causa violenta súbita, externa y ajena a la intencionalidad del asegurado, que produzca invalidez temporal o
    permanente o muerte.» -/
def isAccident (bodilyInjury violent sudden external intended disablesOrKills : Bool) : Bool :=
  bodilyInjury && violent && sudden && external && !intended && disablesOrKills

/-- Who caused the accident with intent. -/
inductive CausedBy where
  | nobodyWithIntent | insured | beneficiary
  deriving DecidableEq, Repr

inductive AccidentOutcome where
  | asAgreed | insurerFree | toPolicyholderOrHeirs
  deriving DecidableEq, Repr

/-- [L:1980:50 art. 102] «Si el asegurado provoca intencionadamente el accidente, el asegurador se libera del cumplimiento de su obligación. En
    el supuesto de que el beneficiario cause dolosamente el siniestro quedará nula la designación hecha a su favor. La indemnización
    corresponderá al tomador o, en su caso, a la de los herederos de éste.» -/
def accidentOutcome : CausedBy → AccidentOutcome
  | .nobodyWithIntent => .asAgreed
  | .insured => .insurerFree
  | .beneficiary => .toPolicyholderOrHeirs

/-- Several accident insurances: a silence about the others costs damages only, never a cut of the sum. [L:1980:50 art. 101] «El incumplimiento
    de este deber sólo puede dar lugar a una reclamación por los daños y perjuicios que originen, sin que el asegurador pueda deducir de la suma
    asegurada cantidad alguna por este concepto.» -/
def sumAfterUntoldInsurance (sumInsured : NatCents) : NatCents := sumInsured

/-- Medical costs of an accident. [L:1980:50 art. 103] «Los gastos de asistencia sanitaria serán por cuenta del asegurador, siempre que se haya
    establecido su cobertura expresamente en la póliza y que tal asistencia se haya efectuado en las condiciones previstas en el contrato. En
    todo caso, estas condiciones no podrán excluir las necesarias asistencias de carácter urgente.» Sickness insurance follows these rules too:
    [L:1980:50 art. 106] «quedarán sometidos a las normas contenidas en la sección anterior en cuanto sean compatibles con este tipo de seguros.» -/
def medicalCostsPaid (coverInPolicy byConditions urgentAndNecessary : Bool) : Bool := coverInPolicy && (byConditions || urgentAndNecessary)

/-- Care in an emergency is paid in any hospital, if medical care is insured at all. -/
theorem emergency_beats_conditions : medicalCostsPaid true false true = true ∧ medicalCostsPaid false true true = false := ⟨rfl, rfl⟩

/-! ## Funeral costs and dependency -/

/-- Sum that the insurer pays in money when somebody else held the funeral, and what is left when he held it.
    [L:1980:50 art. 106-bis] «El exceso de la suma asegurada sobre el coste del servicio prestado por el asegurador corresponderá al tomador o,
    en su defecto, a los herederos.» «En el supuesto de que el asegurador no hubiera podido proporcionar la prestación por causas ajenas a su
    voluntad, fuerza mayor o por haberse realizado el servicio a través de otros medios distintos a los ofrecidos por la aseguradora, el
    asegurador quedará obligado a satisfacer la suma asegurada a los herederos del asegurado fallecido» -/
def funeralMoney (sumInsured cost : NatCents) (serviceByInsurer : Bool) : NatCents := if serviceByInsurer then sumInsured - cost else sumInsured

/-- Two funeral policies: with one insurer the premiums of the one that is cancelled come back since the overlap, on request of the policyholder;
    with two insurers the one who could not serve pays the sum to the heirs.
    [L:1980:50 art. 106-bis] «En caso de concurrencia de seguros de decesos en una misma aseguradora, el asegurador estará obligado a devolver, a
    petición del tomador, las primas pagadas de la póliza que haya decidido anular desde que se produjo la concurrencia.» -/
def premiumsBack (sameInsurer requested : Bool) (premiumsSinceOverlap : NatCents) : NatCents := if sameInsurer && requested then premiumsSinceOverlap else 0

/-- Only the policyholder can end insurance of funeral costs and of dependency at the end of a period.
    [L:1980:50 art. 106-bis] «La oposición a la prórroga del contrato sólo podrá ser ejercida por el tomador.»
    [L:1980:50 art. 106-ter] «La oposición a la prórroga del contrato sólo podrá ser ejercida por el tomador.» -/
inductive HealthKind where
  | funeral | dependency | sickness
  deriving DecidableEq, Repr

def HealthKind.insurerMayRefuseRenewal : HealthKind → Bool
  | .funeral | .dependency => false
  | .sickness => true

/-- FINDING: sickness insurance has no such rule in this act. Where the policy provides for extensions, the insurer of funerals cannot oppose
    them; the one who insures medical care can by the general rule, with two months' notice, and the act names no exception for an insured who has
    become old or ill. Whether the ban on discrimination for health in contracting (da-5) reaches the refusal of an extension is not said. -/
theorem sickness_can_be_ended : HealthKind.sickness.insurerMayRefuseRenewal = true ∧ HealthKind.funeral.insurerMayRefuseRenewal = false := ⟨rfl, rfl⟩

/-- Free choice of the provider. [L:1980:50 art. 106-quater] «garantizarán a los asegurados la libertad de elección del prestador del servicio,
    dentro de los límites y condiciones establecidos en el contrato.» «salvo en aquellos contratos en los que expresamente se prevea un único
    prestador.» -/
def freeChoice (singleProviderExpresslyAgreed : Bool) : Bool := !singleProviderExpresslyAgreed

end SpanishLaw.Civil.LifeInsurance
