import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Trade secrets

Ley 1/2019: what a trade secret (*secreto empresarial*) is, how it can be lawfully obtained, when obtaining, using or disclosing it is unlawful, contracts on it, remedies and limitation. Limits for workers.

COVERS L:2019:1 1-11, 13, 14
LEFT OUT L:2019:1 1: collective bargaining; inventions of employees, see `Patents.lean`
LEFT OUT L:2019:1 2: duties to give information to authorities
LEFT OUT L:2019:1 3: import, export and storage of infringing goods with the knowledge described here
LEFT OUT L:2019:1 4: European rules on agreements for the transfer of technology
LEFT OUT L:2019:1 5: division of what a claim brought by one co-owner brings in, on which the article is silent
LEFT OUT L:2019:1 9: seizure, destruction, publication, weighing of the measures, penalty for each day of delay
LEFT OUT L:2019:1 10: the act on patents for the settlement of damages
-/

namespace SpanishLaw.Business.TradeSecrets

open SpanishLaw.Core

/-- Information that somebody wants protected. -/
structure Information where
  /-- As a whole or in its precise composition not generally known to the people in the field, nor easy for them to get. -/
  secret : Finding
  /-- It has a real or possible business value because it is secret. -/
  valuableBecauseSecret : Finding
  /-- The holder took reasonable steps to keep it secret. -/
  reasonableSteps : Finding
  deriving DecidableEq, Repr

/-- [L:2019:1 art. 1] «cualquier información o conocimiento, incluido el tecnológico, científico, industrial, comercial, organizativo o financiero, que reúna las siguientes condiciones» «no es generalmente conocido por las personas pertenecientes a los círculos en que normalmente se utilice el tipo de información o conocimiento en cuestión, ni fácilmente accesible para ellas» «tener un valor empresarial, ya sea real o potencial, precisamente por ser secreto» «haber sido objeto de medidas razonables por parte de su titular para mantenerlo en
    secreto» -/
def Information.isTradeSecret (i : Information) : Option Bool :=
  if i.secret = .denied ∨ i.valuableBecauseSecret = .denied ∨ i.reasonableSteps = .denied then some false
  else if i.secret = .established ∧ i.valuableBecauseSecret = .established ∧ i.reasonableSteps = .established then some true else none

/-- A list of customers lying open to everybody in the office is no trade secret, however valuable. -/
theorem no_steps_no_secret (a b : Finding) : Information.isTradeSecret ⟨a, b, .denied⟩ = some false := by simp [Information.isTradeSecret]

/-- What a worker takes along lawfully: experience and skill honestly acquired, and information that is no trade secret. [L:2019:1 art. 1] «Tampoco podrá restringir la movilidad de los trabajadores; en particular, no podrá servir de base para justificar limitaciones del uso por parte de estos de experiencia y competencias adquiridas honestamente durante el normal transcurso de su carrera profesional o de información que no reúna todos los requisitos del secreto empresarial, ni para imponer en los contratos de trabajo restricciones no previstas legalmente.» -/
def workerMayUse (honestExperienceOrSkill tradeSecret : Bool) : Bool := honestExperienceOrSkill || !tradeSecret

/-! ## Obtaining, using, disclosing -/

inductive Means where
  | independentDiscovery
  /-- Study or dismantling of a product; `bound`: a valid duty forbids it. In that case, or if the product was not lawfully at hand, honest practice decides. -/
  | reverseEngineering (publicOrLawfullyHeld bound : Bool) (againstHonestPractice : Finding)
  | workersInformationRights
  | licenceOrTransfer
  /-- Access to, taking or copying of documents, objects or files without leave. -/
  | unauthorizedAccess
  /-- Another way; whether it is against honest practice is assessed. -/
  | other (againstHonestPractice : Finding)
  deriving DecidableEq, Repr

/-- Whether the information was lawfully obtained without the holder's consent. [L:2019:1 art. 2] «El descubrimiento o la creación independientes» «La observación, estudio, desmontaje o ensayo de un producto u objeto que se haya puesto a disposición del público o esté lícitamente en posesión de quien realiza estas actuaciones, sin estar sujeto a ninguna obligación que válidamente le impida obtener de este modo la información» [L:2019:1 art. 3] «El acceso, apropiación o copia no autorizadas de documentos» «Cualquier otra actuación que, en las circunstancias del caso, se considere
    contraria a las prácticas comerciales leales.» The two cases are joined by an *y* in the text; reading adopted: either is enough. -/
def Means.lawful : Means → Option Bool
  | .independentDiscovery | .workersInformationRights | .licenceOrTransfer => some true
  | .reverseEngineering ok bound f => if ok && !bound then some true else f.decide false true
  | .unauthorizedAccess => some false
  | .other f => f.decide false true

/-- Taking a competitor's product apart is lawful. If one has promised not to, the clear permission is gone and the case turns on honest practice; the text does not call it unlawful by itself. -/
theorem taking_apart (f : Finding) : (Means.reverseEngineering true false f).lawful = some true ∧ (Means.reverseEngineering true true .established).lawful = some false ∧ (Means.reverseEngineering true true .unassessed).lawful = none := by cases f <;> decide

/-- One who uses or discloses a secret without the holder's consent. -/
structure Use where
  obtainedUnlawfully : Bool
  breaksConfidentialityDuty : Bool
  breaksLimitOnUse : Bool
  /-- He had it from one who used or disclosed it unlawfully, and knew or should have known it then. -/
  knowinglyFromInfringer : Bool
  /-- Freedom of expression and information, disclosure of an irregularity in the general interest, workers to their representatives where needed, or another legitimate interest recognized by law. -/
  protectedPurpose : Bool
  deriving DecidableEq, Repr

/-- [L:2019:1 art. 3] «las realice quien haya obtenido el secreto empresarial de forma ilícita, quien haya incumplido un acuerdo de confidencialidad o cualquier otra obligación de no revelar el secreto empresarial, o quien haya incumplido una obligación contractual o de cualquier otra índole que limite la utilización del secreto empresarial» «sepa o, en las circunstancias del caso, debiera haber sabido que obtenía el secreto empresarial directa o indirectamente de quien lo utilizaba o revelaba de forma ilícita» [L:2019:1 art. 2] «En todo caso, no procederán las acciones y medidas
    previstas en esta ley cuando» «Con la finalidad de descubrir, en defensa del interés general, alguna falta, irregularidad o actividad ilegal que guarden relación directa con dicho secreto empresarial» -/
def Use.actionable (u : Use) : Bool := !u.protectedPurpose && (u.obtainedUnlawfully || u.breaksConfidentialityDuty || u.breaksLimitOnUse || u.knowinglyFromInfringer)

/-- A whistleblower is not liable under this act, even if he broke his promise. -/
theorem whistleblower (a b c d : Bool) : Use.actionable ⟨a, b, c, d, true⟩ = false := rfl

/-! ## Contracts -/

/-- Licence as it stands when the contract is silent. [L:2019:1 art. 6] «Salvo pacto en contrario, el titular de una licencia contractual tendrá derecho a realizar todos los actos que integran la utilización del secreto empresarial.» «Se presumirá que la licencia es no exclusiva y que el licenciante puede otorgar otras licencias o utilizar por sí mismo el secreto empresarial. La licencia exclusiva impide el otorgamiento de otras licencias y el licenciante sólo podrá utilizar el secreto empresarial si en el contrato se hubiera reservado expresamente ese derecho.» «no podrá cederla a terceros,
    ni conceder sublicencias, a no ser que se hubiere convenido lo contrario» -/
structure Licence where
  agreedExclusive : Bool
  licensorReservedUse : Bool
  sublicensingAgreed : Bool
  deriving DecidableEq, Repr

def Licence.licensorMayUse (l : Licence) : Bool := !l.agreedExclusive || l.licensorReservedUse
def Licence.licensorMayLicenseOthers (l : Licence) : Bool := !l.agreedExclusive
def Licence.mayPassOn (l : Licence) : Bool := l.sublicensingAgreed

/-- An exclusive licence shuts out the holder himself. -/
theorem exclusive_shuts_out_licensor : (Licence.mk true false false).licensorMayUse = false ∧ (Licence.mk false false false).licensorMayUse = true := by decide

/-- Whether one who transferred for a price, or licensed, without having the right answers for the damage; a gift is not named. [L:2019:1 art. 7] «Quien transmita a título oneroso un secreto empresarial u otorgue una licencia sobre el mismo responderá, salvo pacto en contrario, frente al adquirente de los daños que le cause» «Responderá siempre cuando hubiera actuado de mala fe.» The secret can be transferred: [L:2019:1 art. 4] «El secreto empresarial es transmisible.» -/
def answersForTitle (forPriceOrLicence lackedRight excludedByContract badFaith : Bool) : Bool := forPriceOrLicence && lackedRight && (badFaith || !excludedByContract)

theorem exclusion_useless_in_bad_faith (e : Bool) : answersForTitle true true e true = true := by cases e <;> rfl

/-- Co-owners who have agreed nothing. [L:2019:1 art. 5] «Explotar el secreto empresarial previa notificación a los demás cotitulares.» «La cesión del secreto empresarial o la concesión de licencia a un tercero para explotarlo deberá ser otorgada conjuntamente por todos los partícipes, a no ser que el órgano jurisdiccional por razones de equidad, dadas las circunstancias del caso, faculte a alguno de ellos» -/
def coOwnerMayExploit (notifiedOthers : Bool) : Bool := notifiedOthers
def coOwnerMayLicense (allAgree courtLeave : Bool) : Bool := allAgree || courtLeave

/-- What one co-owner must bear of the costs of a claim that another co-owner brought in defence of the secret. `agreed`: what the co-owners agreed for this case, which goes first.
    `joined`: he joined the claim. `useful`: the claim was useful to the community; a court assesses it. `own` of `total`: his share in the secret.
    [L:2019:1 art. 5] «La comunidad resultante se regirá por lo acordado entre las partes, en su defecto por lo dispuesto en los apartados siguientes y, en último término, por las normas de derecho común sobre la comunidad de bienes.» «Ejercitar las acciones civiles y criminales en defensa del secreto empresarial, pero deberá notificarlo a los demás comuneros, a fin de que éstos puedan sumarse a las mismas, contribuyendo en tal supuesto al pago de los gastos habidos. En todo caso, si la acción resultase útil a la comunidad, todos los partícipes deberán contribuir al pago de dichos gastos.»
    In what proportion the article does not say; the common law does: [CC art. 393] «El concurso de los partícipes, tanto en los beneficios como en las cargas, será proporcional a sus respectivas cuotas.» «Se presumirán iguales, mientras no se pruebe lo contrario, las porciones correspondientes a los partícipes en la comunidad.»
    Reading adopted: who joined pays by the ratio of his quota to those of all, as if all paid; `none` where he joined a claim that was not useful to all and some stayed out (`allJoined` false), because whether the quotas of those who stayed out fall on those who joined is not said. That the notice was left out does not free him from the costs of a useful claim, since these fall on all in every case. -/
def claimCostShare (agreed : Option NatCents) (joined allJoined : Bool) (useful : Finding) (costs own total : Nat) : Option NatCents :=
  match agreed with
  | some a => some a
  | none =>
    if useful = .established || (joined && allJoined) then some (costs * own / total)
    else if joined then none
    else useful.decide (costs * own / total) 0

/-- Three equal co-owners, one sues alone at a cost of 9 000 euros. Useful to all: 3 000 for each, also for whom stayed out. Useless: nothing for whom stayed out. Not yet assessed: open. -/
theorem useful_claim_is_paid_by_all :
    claimCostShare none false false .established (euros 9000) 1 3 = some (euros 3000) ∧ claimCostShare none false false .denied (euros 9000) 1 3 = some 0 ∧
    claimCostShare none false false .unassessed (euros 9000) 1 3 = none ∧ claimCostShare none true true .denied (euros 9000) 1 3 = some (euros 3000) := by decide

/-- Whether a licensee, exclusive or not, may sue in his own name on `claimed`. `licenceAllows`: the licence expressly authorises it; else he must first have asked the holder in authentic form on `asked`; `refusedOn`: the day of the holder's refusal.
    [L:2019:1 art. 13] «quienes acrediten haber obtenido una licencia exclusiva o no exclusiva para su explotación que les autorice expresamente dicho ejercicio» «Si el titular se negara o no ejercitara la oportuna acción dentro de un plazo de tres meses, podrá el licenciatario entablarla en su propio nombre, acompañando el requerimiento efectuado.» `holderSued`: the holder brought the claim in that time. The licensee who sues must tell the holder in authentic form: «deberá notificárselo fehacientemente al titular del secreto empresarial». -/
def licenseeMaySue (licenceAllows holderSued : Bool) (asked refusedOn : Option Date) (claimed : Date) : Bool :=
  licenceAllows || (!holderSued && match asked with
    | none => false
    | some a => decide (civilExpiry a (.months 3) < claimed) || match refusedOn with
      | some r => decide (a ≤ r) && decide (r ≤ claimed)
      | none => false)

/-- Asked on 10 March 2026 without an answer: from 11 June on, not on the last day of the three months. -/
theorem licensee_waits_three_months :
    licenseeMaySue false false (some ⟨2026, 3, 10⟩) none ⟨2026, 6, 10⟩ = false ∧ licenseeMaySue false false (some ⟨2026, 3, 10⟩) none ⟨2026, 6, 11⟩ = true ∧
    licenseeMaySue false false (some ⟨2026, 3, 10⟩) (some ⟨2026, 4, 1⟩) ⟨2026, 4, 2⟩ = true ∧ licenseeMaySue false false none none ⟨2026, 6, 11⟩ = false := by decide

/-- Whether a licensee without leave in the licence may ask for urgent interim measures before the three months are over: once he has made the request to the holder, which he must hand in, and shows that they are needed against important harm (`needShown`: a court assesses it).
    [L:2019:1 art. 13] «Con anterioridad al transcurso del plazo mencionado, el licenciatario podrá pedir al juez la adopción de medidas cautelares urgentes cuando justifique la necesidad de las mismas para evitar un daño importante, con presentación del referido requerimiento.» -/
def licenseeMayAskInterim (asked : Option Date) (needShown : Finding) (today : Date) : Option Bool :=
  match asked with
  | none => some false
  | some a => if a ≤ today then needShown.decide true false else some false

/-- A week after the request the claim must wait, but not the interim measures. -/
theorem interim_measures_do_not_wait :
    licenseeMaySue false false (some ⟨2026, 3, 10⟩) none ⟨2026, 3, 17⟩ = false ∧ licenseeMayAskInterim (some ⟨2026, 3, 10⟩) .established ⟨2026, 3, 17⟩ = some true ∧
    licenseeMayAskInterim none .established ⟨2026, 3, 17⟩ = some false := by decide

/-! ## Remedies -/

/-- Damages: only with fault. [L:2019:1 art. 9] «La indemnización de los daños y perjuicios, si ha intervenido dolo o culpa del infractor, que será adecuada respecto de la lesión realmente sufrida» [L:2019:1 art. 10] «Con carácter alternativo, se podrá fijar, según los casos, una cantidad a tanto alzado en concepto de indemnización de daños y perjuicios, atendiendo, al menos y entre otros aspectos, al importe que la parte demandada habría tenido que pagar al titular del secreto empresarial por la concesión de una licencia» -/
def damages (fault : Fault) (loss : NatCents) (lumpSumChosen : Option NatCents) : NatCents := if fault = .none then 0 else lumpSumChosen.getD loss

/-- A buyer in good faith can also be sued, but may pay instead of stopping, if this satisfies the claimant reasonably and stopping would harm him out of proportion.
    [L:2019:1 art. 8] «dichas acciones podrán dirigirse frente a los terceros adquirentes de buena fe» [L:2019:1 art. 9] «podrán sustituirse por el pago a favor de la parte demandante de una indemnización pecuniaria, siempre que ésta resulte razonablemente satisfactoria y la ejecución de aquellas medidas hubiera de causar a la parte demandada un perjuicio desproporcionado. La indemnización pecuniaria que sustituya a la cesación o prohibición no excederá del importe que habría habido que pagar al titular del secreto empresarial por la concesión de una licencia» -/
def mayPayInstead (goodFaithBuyer reasonablySatisfactory disproportionateHarm : Bool) : Bool := goodFaithBuyer && reasonablySatisfactory && disproportionateHarm
def paymentInstead (assessed licenceFee : NatCents) : NatCents := min assessed licenceFee

theorem payment_capped (a l : NatCents) : paymentInstead a l ≤ l := Nat.min_le_right _ _

/-- An injunction ends, at the request of a party, when the information is no longer secret, unless the infringer himself is the cause. [L:2019:1 art. 9] «cuando la información en cuestión deje de constituir un secreto empresarial por causas que no puedan atribuirse directa o indirectamente al infractor condenado» -/
def injunctionLasts (endAskedFor stillSecret lostThroughInfringer : Bool) : Bool := !endAskedFor || stillSecret || lostThroughInfringer

/-- Last day to sue. `knewInfringer`: day on which the holder learned who did it, `none` if he does not know. [L:2019:1 art. 11] «prescriben por el transcurso de tres años desde el momento en que el legitimado tuvo conocimiento de la persona que realizó la violación del secreto empresarial» -/
def claimUntil (knewInfringer : Option Date) : Option Date := knewInfringer.map (civilExpiry · (.years 3))

/-- FINDING: there is no outer limit. The act on unfair competition ends every action three years after the conduct; here a holder who does not know the infringer can wait for ever, and the violation of secrets, though called unfair competition, follows this act ([L:1991:3 art. 13] «se regirá por lo dispuesto en la legislación de secretos empresariales»). -/
theorem no_outer_limit : claimUntil none = none ∧ claimUntil (some ⟨2026, 5, 4⟩) = some ⟨2029, 5, 4⟩ := by decide

/-- The claimant chooses the court. [L:2019:1 art. 14] «el Juzgado de lo Mercantil correspondiente al domicilio del demandado o, a elección del demandante, el Juzgado de lo Mercantil de la provincia donde se hubiera realizado la infracción o se hubieran producido sus efectos» -/
def courts {α : Type} (defendantsDomicile infringement effects : α) : List α := [defendantsDomicile, infringement, effects]

end SpanishLaw.Business.TradeSecrets
