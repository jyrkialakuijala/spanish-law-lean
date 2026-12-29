import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Abortion, donation of gametes, surrogacy

Ley Orgánica 2/2010 on sexual and reproductive health and Ley 14/2006 on assisted reproduction. Filiation of the children is in `Family.Parenthood`; the punishment of abortion outside these cases is in the criminal code.

COVERS LO:2010:2 13, 13-bis, 14-17, 19-bis, 32-33
COVERS L:2006:14 3, 5-6, 9-11, 26-27
LEFT OUT LO:2010:2 13-bis: minors in the care of the administration
LEFT OUT LO:2010:2 17: further information that the woman may ask for
LEFT OUT L:2006:14 3: records
LEFT OUT L:2006:14 5: disclosure of the identity of donors
LEFT OUT L:2006:14 9: filiation, see the family modules
LEFT OUT L:2006:14 10: action of paternity, see the family modules
LEFT OUT L:2006:14 26: the greater part of the list
-/

namespace SpanishLaw.Public.Reproduction

open SpanishLaw.Core

/-! ## Abortion -/

inductive Ground where
  /-- Request of the woman, no reason needed. -/
  | request
  /-- Grave risk for her life or health; opinion of one specialist, other than the one who operates; none if her life is at stake at once. -/
  | graveRisk (opinion lifeAtStakeNow : Bool)
  /-- Risk of grave anomalies of the foetus; opinion of two specialists. -/
  | graveAnomalies (twoOpinions : Bool)
  /-- Anomalies that cannot be lived with; opinion of one specialist. -/
  | incompatibleWithLife (opinion : Bool)
  /-- Extremely grave and incurable illness, confirmed by a clinical committee. -/
  | incurableIllness (committeeConfirms : Bool)
  deriving DecidableEq, Repr

/-- Whether the ground reaches the age of the pregnancy, in completed days (twenty-two weeks are 154 days).
    Reading adopted: the day on which fourteen weeks are complete still belongs to the first fourteen, as the last day of a term does.
    [LO:2010:2 art. 14] «Podrá interrumpirse el embarazo dentro de las primeras catorce semanas de gestación a petición de la mujer embarazada.»
    [LO:2010:2 art. 15] «Que no se superen las veintidós semanas de gestación y siempre que exista grave riesgo para la vida o la salud de la embarazada y así conste en un dictamen emitido con anterioridad a la intervención por un médico o médica especialista distinto del que la practique o dirija. En caso de urgencia por riesgo vital para la gestante podrá prescindirse del dictamen.»
    «siempre que exista riesgo de graves anomalías en el feto y así conste en un dictamen emitido con anterioridad a la intervención por dos médicos especialistas distintos del que la practique o dirija» «Cuando se detecten anomalías fetales incompatibles con la vida» «cuando se detecte en el feto una enfermedad extremadamente grave e incurable en el momento del diagnóstico y así lo confirme un comité clínico» -/
def Ground.allows (days : Nat) : Ground → Bool
  | .request => decide (days ≤ 98)
  | .graveRisk o now => decide (days ≤ 154) && (o || now)
  | .graveAnomalies o => decide (days ≤ 154) && o
  | .incompatibleWithLife o => o
  | .incurableIllness c => c

/-- FINDING: after twenty-two weeks the act has a ground for illness of the foetus but none for the life of the woman, not even in an emergency: there only general law helps. -/
theorem no_ground_for_her_life_after_22_weeks (days : Nat) (o n : Bool) (h : 154 < days) : (Ground.graveRisk o n).allows days = false ∧ (Ground.incurableIllness true).allows days = true := by
  have : ¬ days ≤ 154 := by omega
  simp [Ground.allows, this]

/-- Who consents. [LO:2010:2 art. 13-bis] «Las mujeres podrán interrumpir voluntariamente su embarazo a partir de los 16 años, sin necesidad del consentimiento de sus representantes legales.» «En el caso de las menores de 16 años, será de aplicación el régimen previsto en el artículo 9.3.c) de la Ley 41/2002» «En caso de discrepancia entre la menor y los llamados a prestar el consentimiento por
    representación, los conflictos se resolverán conforme a lo dispuesto en la legislación civil por la autoridad judicial» Under sixteen the representative consents only if she cannot understand the act. -/
def needsRepresentative (age : Nat) (understands : Bool) : Bool := decide (age < 16) && !understands

/-- Common conditions. [LO:2010:2 art. 13] «Que se practique por un médico especialista, preferiblemente en obstetricia y ginecología o bajo su dirección.» «Que se lleve a cabo en centro sanitario público o en un centro privado acreditado.» «Que se realice con el consentimiento expreso informado y por escrito de la mujer embarazada o, en su caso, del representante legal» «Podrá prescindirse del consentimiento
    expreso en el supuesto previsto en el artículo 9.2.b) de la referida ley.» There is no waiting time between the information and the act. [LO:2010:2 art. 17] «con carácter previo a la prestación del consentimiento, se habrá de informar a la mujer embarazada»
    Information on aids and rights is given only if she asks: «nunca como requisito para acceder a la prestación del servicio» -/
def lawful (days : Nat) (g : Ground) (specialist accreditedCentre writtenConsent emergencyWithoutConsent : Bool) : Bool :=
  g.allows days && specialist && accreditedCentre && (writtenConsent || emergencyWithoutConsent)

theorem last_day_on_request : lawful 98 .request true true true false = true ∧ lawful 99 .request true true true false = false := by decide

/-- The committee. [LO:2010:2 art. 16] «Ninguno de los miembros del Comité podrá formar parte del Registro de objetores de la interrupción voluntaria del embarazo ni haber formado parte en los últimos tres años.» Objection is individual. [LO:2010:2 art. 19-bis] «es una decisión siempre individual del personal sanitario directamente implicado en la realización de la interrupción voluntaria del embarazo, que debe
    manifestarse con antelación y por escrito» -/
def objectionValid (individual directlyInvolved beforehand written : Bool) : Bool := individual && directlyInvolved && beforehand && written

/-! ## Surrogacy -/

/-- [L:2006:14 art. 10] «Será nulo de pleno derecho el contrato por el que se convenga la gestación, con o sin precio, a cargo de una mujer que renuncia a la filiación materna a favor del contratante o de un tercero.» «La filiación de los hijos nacidos por gestación de sustitución será determinada por el parto.»
    [LO:2010:2 art. 32] «es un contrato nulo de pleno derecho» Agencies: their advertising is unlawful. [LO:2010:2 art. 33] «instarán la acción judicial dirigida a la declaración de ilicitud de la publicidad que promueva las prácticas comerciales para la gestación por sustitución y a su cese» -/
def surrogacyContractValid (_free : Bool) : Bool := false

theorem altruism_does_not_save_it : surrogacyContractValid true = false ∧ surrogacyContractValid false = false := by decide

/-! ## Donation of gametes -/

/-- The contract between donor and centre. Reading adopted: older than eighteen is from the eighteenth birthday on, here and for the woman treated. [L:2006:14 art. 5] «es un contrato gratuito, formal y confidencial concertado entre el donante y el centro autorizado» «El contrato se formalizará por escrito entre los donantes y el centro autorizado.» «Los donantes deberán tener más de 18 años, buen estado de salud psicofísica y plena capacidad de obrar.»
    «El número máximo autorizado de hijos nacidos en España que hubieran sido generados con gametos de un mismo donante no deberá ser superior a seis.» -/
structure Donation where
  donorAge : Nat
  healthyAndCapable : Bool
  written : Bool
  informed : Bool
  /-- With the centre, not with the woman who receives. -/
  withAuthorisedCentre : Bool
  /-- Children already born in Spain from the same donor. -/
  childrenBorn : Nat
  /-- Paid in cents, and the part of it that makes good trouble, journeys and lost work. -/
  paid : Nat
  troubleAndExpenses : Nat
  anonymous : Bool
  deriving DecidableEq, Repr

/-- [L:2006:14 art. 5] «La compensación económica resarcitoria que se pueda fijar sólo podrá compensar estrictamente las molestias físicas y los gastos de desplazamiento y laborales que se puedan derivar de la donación y no podrá suponer incentivo económico para ésta.» «La donación será anónima» -/
def Donation.lawful (d : Donation) : Bool :=
  decide (18 ≤ d.donorAge) && d.healthyAndCapable && d.written && d.informed && d.withAuthorisedCentre && decide (d.childrenBorn < 6) && decide (d.paid ≤ d.troubleAndExpenses) && d.anonymous

/-- A private agreement with a known donor is outside the act. -/
theorem known_donor_not_lawful (d : Donation) (h : d.anonymous = false) : d.lawful = false := by simp [Donation.lawful, h]

/-- Taking the gift back. [L:2006:14 art. 5] «La donación sólo será revocable cuando el donante precisase para sí los gametos donados, siempre que en la fecha de la revocación aquéllos estén disponibles. A la revocación procederá la devolución por el donante de los gastos» -/
def donationRevocable (needsThemHimself stillAvailable : Bool) : Bool := needsThemHimself && stillAvailable

/-- Who can be treated. [L:2006:14 art. 6] «Toda mujer mayor de 18 años y con plena capacidad de obrar podrá ser receptora o usuaria» «con independencia de su estado civil y orientación sexual» «Si la mujer estuviera casada, se precisará, además, el consentimiento de su marido, a menos que estuvieran separados legalmente o de hecho» «En ningún caso podrá seleccionarse personalmente el donante a petición de la receptora.»
    `separated`: at law or in fact, and proved: «y así conste de manera fehaciente»
    [L:2006:14 art. 3] «sólo se autoriza la transferencia de un máximo de tres preembriones en cada mujer en cada ciclo reproductivo» «podrá pedir que se suspenda su aplicación en cualquier momento de su realización anterior a la transferencia embrionaria» -/
def treatable (age : Nat) (writtenConsent marriedToMan separated husbandConsents : Bool) (embryos : Nat) : Bool :=
  decide (18 ≤ age) && writtenConsent && (!marriedToMan || separated || husbandConsents) && decide (embryos ≤ 3)

/-- Use after the death of the man: within twelve months, with his consent in a public deed, a will or advance instructions, or in the treatment papers; for a husband the consent is presumed if embryos were waiting for transfer.
    Reading adopted: the unmarried man has the possibility to consent, but the presumption speaks of the spouse only. He can revoke while he lives.
    [L:2006:14 art. 9] «podrá ser revocado en cualquier momento anterior a la realización de aquéllas» «en escritura pública, en testamento o documento de instrucciones previas, para que su material reproductor pueda ser utilizado en los 12 meses siguientes a su fallecimiento para fecundar a su mujer» «Se presume otorgado el consentimiento a que se refiere el párrafo anterior cuando el cónyuge supérstite hubiera estado sometido a un proceso de reproducción asistida ya iniciado para la
    transferencia de preembriones constituidos con anterioridad al fallecimiento del marido.» «El varón no unido por vínculo matrimonial podrá hacer uso de la posibilidad prevista en el apartado anterior» -/
def useAfterDeath (death use : Date) (consentInDueForm married embryosMadeBefore revoked : Bool) : Bool :=
  (consentInDueForm || (married && embryosMadeBefore)) && !revoked && decide (use ≤ civilExpiry death (.months 12))

theorem a_year_and_a_day :
    useAfterDeath ⟨2025, 3, 10⟩ ⟨2026, 3, 10⟩ true true false false = true ∧ useAfterDeath ⟨2025, 3, 10⟩ ⟨2026, 3, 11⟩ true true false false = false := by decide

/-- Frozen embryos fall to the centre after two renewals in a row without answer; the renewal is asked at least every two years. The couple must have been told so before they consented; the act does not say what follows if they were not.
    [L:2006:14 art. 11] «cada dos años, como mínimo, se solicitará de la mujer o de la pareja progenitora la renovación o modificación del consentimiento firmado previamente» «Si durante dos renovaciones consecutivas fuera imposible obtener de la mujer o de la pareja progenitora la firma del consentimiento correspondiente, y se pudieran demostrar de manera fehaciente las actuaciones llevadas a cabo con el fin de obtener dicha
    renovación» «Con anterioridad a la prestación del consentimiento, se deberá informar a la pareja progenitora o a la mujer, en su caso, de lo previsto en los párrafos anteriores de este apartado.» -/
def embryosAtDisposalOfCentre (renewalsMissedInARow : Nat) (effortsProved : Bool) : Bool := decide (2 ≤ renewalsMissedInARow) && effortsProved

/-- One missed renewal changes nothing. -/
theorem one_missed_renewal (a : Bool) : embryosAtDisposalOfCentre 1 a = false := by simp [embryosAtDisposalOfCentre]

/-- Payment for gametes is a serious infringement. [L:2006:14 art. 26] «La retribución económica de la donación de gametos y preembriones o su compensación económica en contra de lo previsto en los artículos 5.3 y 11.6.»
    [L:2006:14 art. 27] «las graves, con multa desde 1.001 euros hasta 10.000 euros» «cuando la cuantía de la multa resulte inferior al beneficio obtenido por la comisión de la infracción, la sanción será aumentada hasta el doble del importe en que se haya beneficiado el infractor» -/
def highestFineForPaying (benefit : Nat) : Nat := if 1000000 < benefit then 2 * benefit else 1000000

theorem paying_never_pays (b : Nat) : b ≤ highestFineForPaying b := by unfold highestFineForPaying; split <;> omega

end SpanishLaw.Public.Reproduction
