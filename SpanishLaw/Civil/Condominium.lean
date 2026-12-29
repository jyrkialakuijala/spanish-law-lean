import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Condominium (*propiedad horizontal*)

Meeting, votes and majorities, tourist use, works that need no vote, contributions, debts of former owners, reserve fund, forbidden activities,
challenge of resolutions. Ordinary co-ownership is in `Civil/CoOwnership.lean`. Catalonia and other regions with a civil law of their own on property
have other rules (`Core.CivilLaw`).

COVERS L:1960:49 1-24
LEFT OUT L:1960:49 1, 2, 3, 24: what falls under the law, premises, quotas, groups of buildings and associations of communities
LEFT OUT L:1960:49 9: priority of wages over the claims
LEFT OUT L:1960:49 10: permits for splitting flats and new floors, compensation of the owners touched, and arbitration on the kind of works
LEFT OUT L:1960:49 13: tasks of the officers
LEFT OUT L:1960:49 14, 20: tasks of the meeting and of the manager
LEFT OUT L:1960:49 17: price of later access to infrastructure for those who voted against, decision by a judge if no majority is reached
LEFT OUT L:1960:49 19: how long the papers of the meetings are kept
LEFT OUT L:1960:49 21: procedure of the court claim, costs of lawyers, seizure
LEFT OUT L:1960:49 da-1: rules of the regions; first years of the reserve fund
-/

namespace SpanishLaw.Civil.Condominium

open SpanishLaw.Core

/-! ## Votes -/

/-- Votes and quotas on one proposal. Quotas in one unit, for instance hundredths of a hundredth of the building. Owners without a vote because of
    debts are left out of all numbers.
    [L:1960:49 art. 15] «Los propietarios que en el momento de iniciarse la junta no se encontrasen al corriente en el pago de todas las deudas
    vencidas con la comunidad y no hubiesen impugnado judicialmente las mismas o procedido a la consignación judicial o notarial de la suma adeudada,
    podrán participar en sus deliberaciones si bien no tendrán derecho de voto.» «cuya persona y cuota de participación en la comunidad no será
    computada a efectos de alcanzar las mayorías exigidas en esta Ley» -/
structure Vote where
  owners : Nat
  quota : Nat
  present : Nat
  presentQuota : Nat
  inFavour : Nat
  favourQuota : Nat
  against : Nat
  againstQuota : Nat
  /-- Absent owners, duly called and told of the resolution, who have not objected in thirty days. -/
  silent : Nat
  silentQuota : Nat
  deriving DecidableEq, Repr

structure Vote.Valid (v : Vote) : Prop where
  some_owner : 0 < v.owners
  some_quota : 0 < v.quota
  owners_le : v.present + v.silent ≤ v.owners
  quota_le : v.presentQuota + v.silentQuota ≤ v.quota
  cast_le : v.inFavour + v.against ≤ v.present
  castQuota_le : v.favourQuota + v.againstQuota ≤ v.presentQuota

/-- Last day on which an absent owner can object, after being told.
    [L:1960:49 art. 17] «se computarán como votos favorables los de aquellos propietarios ausentes de la Junta, debidamente citados, quienes una vez
    informados del acuerdo adoptado por los presentes, conforme al procedimiento establecido en el artículo 9, no manifiesten su discrepancia mediante
    comunicación a quien ejerza las funciones de secretario de la comunidad en el plazo de 30 días naturales» -/
def silenceBindsAfter (told : Date) : Date := told.addDays 30

/-- What a vote must reach. -/
inductive Requirement where
  /-- No vote is needed. -/
  | none
  | third
  /-- More for than against, by heads and quotas, of the votes cast. -/
  | simple
  /-- More than half of all owners and quotas; on second call the easier rule. -/
  | ordinary
  /-- More than half of all owners and quotas, also on second call. -/
  | majority
  | threeFifths
  | unanimity
  deriving DecidableEq, Repr

/-- Whether the vote is enough. `secondCall`: the meeting sits on second call. `countSilent`: silence of absent owners counts.
    [L:1960:49 art. 17] «por un tercio de los integrantes de la comunidad que representen, a su vez, un tercio de las cuotas de participación»
    «requerirá el voto favorable de la mayoría de los propietarios, que, a su vez, representen la mayoría de las cuotas de participación» «requerirá
    el voto favorable de la mayoría simple de los propietarios, que, a su vez, representen la mayoría simple de las cuotas de participación» «el voto
    favorable de las tres quintas partes del total de los propietarios que, a su vez, representen las tres quintas partes de las cuotas de
    participación» «la unanimidad del total de los propietarios que, a su vez, representen el total de las cuotas de participación» «En segunda
    convocatoria serán válidos los acuerdos adoptados por la mayoría de los asistentes, siempre que ésta represente, a su vez, más de la mitad del
    valor de las cuotas de los presentes.» Readings adopted: *mayoría simple* is that of the votes cast; the easier rule of the second call is only
    for the resolutions without a rule of their own, where it stands. -/
def Requirement.reached (r : Requirement) (secondCall countSilent : Bool) (v : Vote) : Prop :=
  let f := v.inFavour + if countSilent then v.silent else 0
  let q := v.favourQuota + if countSilent then v.silentQuota else 0
  match r with
  | .none => True
  | .third => v.owners ≤ 3 * f ∧ v.quota ≤ 3 * q
  | .simple => v.against < f ∧ v.againstQuota < q
  | .ordinary => (v.owners < 2 * f ∧ v.quota < 2 * q) ∨
      (secondCall = true ∧ v.present < 2 * v.inFavour ∧ v.presentQuota < 2 * v.favourQuota)
  | .majority => v.owners < 2 * f ∧ v.quota < 2 * q
  | .threeFifths => 3 * v.owners ≤ 5 * f ∧ 3 * v.quota ≤ 5 * q
  | .unanimity => v.owners ≤ f ∧ v.quota ≤ q

instance (r : Requirement) (s c : Bool) (v : Vote) : Decidable (r.reached s c v) := by
  unfold Requirement.reached; cases r <;> dsimp only <;> infer_instance

/-- The requirements form a ladder: who reaches one reaches all below it. -/
theorem threeFifths_of_unanimity (s c : Bool) (v : Vote) (h : Requirement.unanimity.reached s c v) : Requirement.threeFifths.reached s c v := by
  simp only [Requirement.reached] at *; omega

theorem majority_of_threeFifths (s c : Bool) (v : Vote) (k : v.Valid) (h : Requirement.threeFifths.reached s c v) : Requirement.majority.reached s c v := by
  have := k.some_owner; have := k.some_quota
  simp only [Requirement.reached] at *; omega

theorem ordinary_of_majority (s c : Bool) (v : Vote) (h : Requirement.majority.reached s c v) : Requirement.ordinary.reached s c v := Or.inl h

theorem third_of_majority (s c : Bool) (v : Vote) (h : Requirement.majority.reached s c v) : Requirement.third.reached s c v := by
  simp only [Requirement.reached] at *; omega

/-! ## Which majority for what -/

/-- What the meeting decides on. -/
inductive Topic where
  /-- Upkeep, basic safety, habitability and access ordered by an authority or needed; accessibility for persons with a disability or over seventy
      within the limits of art. 10 (`accessibilityMandatory`). -/
  | mandatoryWorks
  /-- Charging point for an electric car in one's own parking place. -/
  | chargingPoint
  /-- Common telecommunications, renewable energy, common or private, collective supply of energy; asked by one owner. -/
  | telecomOrRenewables
  /-- Removal of barriers and any lift, beyond what is mandatory. -/
  | accessibilityOrLift
  /-- Works for energy efficiency, or renewable sources for common use, with the subsidies and loans for them. `affordable`: the yearly share after
      subsidies and loans is at most twelve ordinary monthly contributions. -/
  | energyWorks (affordable : Bool)
  /-- Start or end of a porter, guard or other common service of general interest. -/
  | commonService
  /-- Lease of a common part without a use of its own. -/
  | letCommonPart
  /-- Other equipment that saves energy or water; `privateUse`: it serves single owners. -/
  | savingEquipment (privateUse : Bool)
  /-- Improvements that upkeep does not require. -/
  | improvement
  /-- Split or join flats, new floors, change of structure, closing terraces, change of common parts. Those that an area of urban renewal makes possible or
      due need no vote (art. 10.1 d and e): they are `mandatoryWorks`. -/
  | alterBuilding
  /-- Approve, limit, condition or forbid tourist letting. -/
  | touristUse
  /-- Special contributions of a flat let to tourists, or a larger share; percentage of the increase. -/
  | touristSurcharge (percent : Nat)
  /-- Any other rule of the constitutive title or the statutes. -/
  | titleOrStatutes
  /-- Budget, accounts, officers, house rules, everything else. -/
  | other
  deriving DecidableEq, Repr

/-- The majority.
    [L:1960:49 art. 10] «Tendrán carácter obligatorio y no requerirán de acuerdo previo de la Junta de propietarios, impliquen o no modificación del
    título constitutivo o de los estatutos»
    [L:1960:49 art. 17] «sólo requerirá la comunicación previa a la comunidad» «podrá ser acordada, a petición de cualquier propietario, por un tercio
    de los integrantes de la comunidad» «Sin perjuicio de lo establecido en el artículo 10.1.b), la realización de obras o el establecimiento de
    nuevos servicios comunes que tengan por finalidad la supresión de barreras arquitectónicas» «siempre que su importe repercutido anualmente, una
    vez descontadas las subvenciones o ayudas públicas y aplicada en su caso la financiación, no supere la cuantía de doce mensualidades ordinarias de
    gastos comunes» «El establecimiento o supresión de los servicios de portería, conserjería, vigilancia u otros servicios comunes de interés
    general» «Idéntico régimen se aplicará al arrendamiento de elementos comunes que no tengan asignado un uso específico en el inmueble» «No
    obstante, si los equipos o sistemas tienen un aprovechamiento privativo, para la adopción del acuerdo bastará el voto favorable de un tercio» «Sin
    perjuicio de lo dispuesto en los apartados anteriores, estarán sujetas al voto favorable de las tres quintas partes del total de los propietarios»
    «El acuerdo expreso por el que se apruebe, limite, condicione o prohíba el ejercicio de la actividad» «siempre que estas modificaciones no
    supongan un incremento superior al 20 %» «Los acuerdos no regulados expresamente en este artículo, que impliquen la aprobación o modificación de
    las reglas contenidas en el título constitutivo de la propiedad horizontal o en los estatutos de la comunidad» «Para la validez de los demás
    acuerdos bastará el voto de la mayoría del total de los propietarios que, a su vez, representen la mayoría de las cuotas de participación.»
    Readings adopted: dearer energy works fall back on the three fifths of equipment that saves energy; a surcharge above twenty per cent changes the
    shares and needs all. -/
def Topic.requirement : Topic → Requirement
  | .mandatoryWorks | .chargingPoint => .none
  | .telecomOrRenewables => .third
  | .accessibilityOrLift => .majority
  | .energyWorks affordable => if affordable then .simple else .threeFifths
  | .commonService | .letCommonPart => .threeFifths
  | .savingEquipment privateUse => if privateUse then .third else .threeFifths
  | .improvement | .alterBuilding | .touristUse => .threeFifths
  | .touristSurcharge p => if p ≤ 20 then .threeFifths else .unanimity
  | .titleOrStatutes => .unanimity
  | .other => .ordinary

/-- Whether the silence of absent owners counts in favour.
    [L:1960:49 art. 17] «Salvo en los supuestos expresamente previstos en los que no se pueda repercutir el coste de los servicios a aquellos
    propietarios que no hubieren votado expresamente en la Junta a favor del acuerdo, o en los casos en los que la modificación o reforma se haga para
    aprovechamiento privativo» `privateBenefit`: the change serves one owner; whether leave for one tourist flat is such a change the text does not
    say. -/
def Topic.silenceCounts (privateBenefit : Bool) : Topic → Bool
  | .telecomOrRenewables | .savingEquipment true => false
  | _ => !privateBenefit

/-- Whether the resolution is validly passed. -/
def Topic.passes (t : Topic) (secondCall privateBenefit : Bool) (v : Vote) : Prop :=
  t.requirement.reached secondCall (t.silenceCounts privateBenefit) v

instance (t : Topic) (s p : Bool) (v : Vote) : Decidable (t.passes s p v) := by unfold Topic.passes; infer_instance

/-- A community of twenty owners with equal shares. Twelve came, eleven voted for and one against, five of the absent said nothing. -/
def exampleVote : Vote := ⟨20, 10000, 12, 6000, 11, 5500, 1, 500, 5, 2500⟩

/-- With the silent owners it is enough for a porter or for tourist use, not for the statutes; without their silence, only eleven of twenty, not. -/
theorem vote_examples :
    Topic.touristUse.passes false false exampleVote ∧ ¬ Topic.titleOrStatutes.passes false false exampleVote ∧
    ¬ Topic.touristUse.passes false false { exampleVote with silent := 0, silentQuota := 0 } ∧
    ¬ Topic.alterBuilding.passes false true exampleVote := by decide

/-- One absent owner who objects stops a change of the statutes, whatever the others say. -/
theorem one_objection_stops_the_statutes (s p : Bool) (v : Vote) (h : v.inFavour + v.silent < v.owners) : ¬ Topic.titleOrStatutes.passes s p v := by
  cases p <;> simp [Topic.passes, Topic.requirement, Requirement.reached, Topic.silenceCounts] <;> omega

/-- On second call three owners can decide on the budget of a house of a hundred, but not on a lift. -/
theorem second_call_example :
    let v : Vote := ⟨100, 10000, 5, 500, 3, 300, 2, 200, 0, 0⟩
    Topic.other.passes true false v ∧ ¬ Topic.other.passes false false v ∧ ¬ Topic.accessibilityOrLift.passes true false v := by decide

/-- FINDING: *mayoría simple* for energy works is not defined. By the votes cast, as read here, two against one are enough in a house of a hundred. If
    the words mean the majority of all owners, as in the paragraph before on lifts, the same vote fails. -/
theorem simple_majority_undefined :
    let v : Vote := ⟨100, 10000, 5, 500, 2, 200, 1, 100, 0, 0⟩
    (Topic.energyWorks true).passes false false v ∧ ¬ Requirement.majority.reached false true v := by decide

/-- One percentage point more of surcharge for tourist flats turns three fifths into unanimity, and the owner of the flat has a vote too. -/
theorem surcharge_cliff : (Topic.touristSurcharge 20).requirement = .threeFifths ∧ (Topic.touristSurcharge 21).requirement = .unanimity := by decide

/-- An innovation that makes a part of the building useless for an owner needs that owner's consent besides.
    [L:1960:49 art. 17] «No podrán realizarse innovaciones que hagan inservible alguna parte del edificio para el uso y disfrute de un propietario, si
    no consta su consentimiento expreso.» -/
def innovationAllowed (passed makesUseless ownerConsents : Bool) : Bool := passed && (!makesUseless || ownerConsents)

/-- Splitting or joining flats, new floors and other changes of the building need, besides the vote, a permit and the consent of the owners touched.
    [L:1960:49 art. 10] «Estarán sujetas al régimen de autorización administrativa que corresponda» «En estos supuestos deberá constar el consentimiento de
    los titulares afectados y corresponderá a la Junta de Propietarios, de común acuerdo con aquéllos, y según la mayoría de los propietarios que en cada
    caso proceda de acuerdo con esta Ley, la determinación de la indemnización por daños y perjuicios que corresponda.» -/
def alterationAllowed (passed ownersTouchedConsent permitOrNotNeeded : Bool) : Bool := passed && ownersTouchedConsent && permitOrNotNeeded

/-- Three fifths do not build over the head of one who says no. -/
theorem majority_does_not_replace_consent (p : Bool) : alterationAllowed true false p = false := rfl

/-- Whether an owner who did not vote for an improvement must pay for it.
    [L:1960:49 art. 17] «no exigibles y cuya cuota de instalación exceda del importe de tres mensualidades ordinarias de gastos comunes, el disidente
    no resultará obligado, ni se modificará su cuota, incluso en el caso de que no pueda privársele de la mejora o ventaja» «La comunidad no podrá
    repercutir el coste de la instalación o adaptación de dichas infraestructuras comunes, ni los derivados de su conservación y mantenimiento
    posterior, sobre aquellos propietarios que no hubieren votado expresamente en la Junta a favor del acuerdo.» «El propietario disidente no tendrá
    el derecho reconocido en el apartado 4 de este artículo» (energy works) «Los acuerdos válidamente adoptados con arreglo a lo dispuesto en este
    artículo obligan a todos los propietarios.» -/
def dissenterPays (t : Topic) (share monthlyContribution : NatCents) : Bool :=
  match t with
  | .improvement => decide (share ≤ 3 * monthlyContribution)
  | .telecomOrRenewables | .savingEquipment true | .chargingPoint => false
  | _ => true

/-! ## Tourist letting -/

/-- When an owner may let a flat to tourists, as far as the approval by the community goes. A ban in the statutes from before stands besides
    (`cessationActionReady`), and so do the rules of the region.
    [L:1960:49 art. 7] «El propietario de cada vivienda que quiera realizar el ejercicio de la actividad a que se refiere la letra e) del artículo 5
    de la Ley 29/1994, de 24 de noviembre, de Arrendamientos Urbanos, en los términos establecidos en la normativa sectorial turística, deberá obtener
    previamente la aprobación expresa de la comunidad de propietarios»
    [L:1960:49 art. da-2] «con anterioridad a la entrada en vigor de la Ley Orgánica de medidas en materia de eficiencia del Servicio Público de
    Justicia, que se haya acogido previamente a la normativa sectorial turística, podrá seguir ejerciendo la actividad con las condiciones y plazos
    establecidos en la misma» `since`: start of the lawful activity, if it runs already; the rule entered into force on 3 April 2025. -/
def touristLettingAllowed (approvedExpressly : Bool) (since : Option Date) : Bool :=
  approvedExpressly || (match since with | some d => decide (d < ⟨2025, 4, 3⟩) | none => false)

/-- A community that decides nothing has forbidden new tourist letting: no vote is needed for the ban, three fifths are for the permission. -/
theorem no_vote_is_a_ban (v : Vote) (h : ¬ Topic.touristUse.passes false false v) :
    touristLettingAllowed (decide (Topic.touristUse.passes false false v)) none = false := by simp [touristLettingAllowed, h]

/-- FINDING: the same three fifths are asked to forbid as to allow. In a house split in halves neither passes, and the result is still a ban, since
    only the approval counts for new flats, while the half that wants to stop a flat of before April 2025 cannot. -/
theorem half_and_half :
    let v : Vote := ⟨20, 10000, 20, 10000, 10, 5000, 10, 5000, 0, 0⟩
    ¬ Topic.touristUse.passes false false v ∧ touristLettingAllowed false none = false ∧ touristLettingAllowed false (some ⟨2024, 6, 1⟩) = true := by decide

/-- Whether a resolution on tourist use touches a flat already let when it was passed. [L:1960:49 art. 17] «Estos acuerdos no tendrán efectos
    retroactivos.» Reading adopted: a flat let before keeps its former position altogether, also as to later costs. -/
def touristResolutionBinds (startedLetting resolution : Date) : Prop := resolution ≤ startedLetting

/-! ## Works that need no vote -/

/-- Accessibility asked by an owner in whose flat a person with a disability or over seventy lives, works or volunteers; amounts are the owner's own.
    Text from 23 October 2026.
    [L:1960:49 art. 10] «siempre que el importe repercutido anualmente de las mismas, una vez descontadas las subvenciones o ayudas públicas, no
    exceda de doce mensualidades ordinarias de gastos comunes» «Cuando las ayudas y subvenciones efectivamente concedidas alcancen el setenta por
    ciento del importe de las obras y actuaciones instadas, será obligatoria su ejecución, sin que resulten de aplicación los límites económicos
    establecidos en los párrafos anteriores.» «No eliminará el carácter obligatorio de estas obras y actuaciones el hecho de que las ayudas concedidas
    no alcancen el setenta por ciento del coste de estas o cuando dicho coste supere el límite económico establecido, siempre que el exceso que haya
    que afrontar, en ambos casos, sea asumido por quienes las hayan requerido.» -/
structure AccessWorks where
  /-- Such a person lives, works or volunteers there; or the works are needed anyway for general accessibility, as reasonable adjustments. -/
  personEntitled : Bool
  cost : NatCents
  subsidies : NatCents
  /-- Share of one year after subsidies, spread over the years of the loan if there is one. -/
  yearlyShare : NatCents
  monthlyContribution : NatCents
  excessPaidByAsker : Bool
  deriving DecidableEq, Repr

def AccessWorks.mandatory (w : AccessWorks) : Prop :=
  w.personEntitled = true ∧
    (w.yearlyShare ≤ 12 * w.monthlyContribution ∨ 70 * w.cost ≤ 100 * w.subsidies ∨ w.excessPaidByAsker = true)

instance (w : AccessWorks) : Decidable w.mandatory := inferInstanceAs (Decidable (_ ∧ _))

/-- Whoever pays the excess can always have the works done, however dear they are. -/
theorem asker_can_buy_access (w : AccessWorks) (h : w.personEntitled = true) (k : w.excessPaidByAsker = true) : w.mandatory := ⟨h, Or.inr (Or.inr k)⟩

/-- A lift for 60000 euros, share of 900 euros a year, contribution of 60 a month: mandatory only from 42000 euros of subsidies on. -/
theorem lift_example :
    let w : AccessWorks := ⟨true, euros 60000, euros 42000, euros 900, euros 60, false⟩
    w.mandatory ∧ ¬ { w with subsidies := euros 41999 }.mandatory ∧ { w with yearlyShare := euros 720, subsidies := 0 }.mandatory := by decide

/-- FINDING: a dead reference. Among the works without a vote stand those of the land act of 2008 that no longer exists; paragraph 3 of the same
    article already names the act of 2015 that replaced it.
    [L:1960:49 art. 10] «tal y como prevé el artículo 17.4 del texto refundido de la Ley de Suelo, aprobado por el Real Decreto Legislativo 2/2008, de
    20 de junio» «el artículo 26.6 del texto refundido de la Ley de Suelo y Rehabilitación Urbana, aprobado por el Real Decreto Legislativo 7/2015, de
    30 de octubre» -/
def landActInForce (year : Nat) : Bool := year == 2015

theorem repealed_land_act_cited : landActInForce 2008 = false ∧ landActInForce 2015 = true := by decide

/-- What an owner may do in the flat without asking, after telling the president.
    [L:1960:49 art. 7] «El propietario de cada piso o local podrá modificar los elementos arquitectónicos, instalaciones o servicios de aquél cuando
    no menoscabe o altere la seguridad del edificio, su estructura general, su configuración o estado exteriores, o perjudique los derechos de otro
    propietario, debiendo dar cuenta de tales obras previamente a quien represente a la comunidad. En el resto del inmueble no podrá realizar
    alteración alguna» -/
def ownWorksAllowed (insideOwnFlat affectsSafetyStructureOrOutside harmsAnotherOwner toldBefore : Bool) : Bool :=
  insideOwnFlat && !affectsSafetyStructureOrOutside && !harmsAnotherOwner && toldBefore

/-! ## The meeting -/

/-- Who can have a meeting called. [L:1960:49 art. 16] «lo pidan la cuarta parte de los propietarios, o un número de éstos que representen al menos el
    25 por 100 de las cuotas de participación» -/
def mayDemandMeeting (owners quota asking askingQuota : Nat) : Prop := owners ≤ 4 * asking ∨ quota ≤ 4 * askingQuota

instance (a b c d : Nat) : Decidable (mayDemandMeeting a b c d) := inferInstanceAs (Decidable (_ ∨ _))

/-- Whether the call for the yearly meeting came in time.
    [L:1960:49 art. 16] «La citación para la Junta ordinaria anual se hará, cuando menos, con seis días de antelación, y para las extraordinarias, con
    la que sea posible para que pueda llegar a conocimiento de todos los interesados.» For extraordinary meetings whether the time was enough is
    assessed. -/
def calledInTime (ordinary : Bool) (called meeting : Date) (enoughForAll : Finding) : Option Bool :=
  if ordinary then some (decide (called.addDays 6 ≤ meeting)) else enoughForAll.decide true false

/-- A meeting without a call. [L:1960:49 art. 16] «La Junta podrá reunirse válidamente aun sin la convocatoria del presidente, siempre que concurran
    la totalidad de los propietarios y así lo decidan.» -/
def universalMeeting (allPresent allAgree : Bool) : Bool := allPresent && allAgree

/-- Whether the meeting can sit on first call. [L:1960:49 art. 16] «Si a la reunión de la Junta no concurriesen, en primera convocatoria, la mayoría
    de los propietarios que representen, a su vez, la mayoría de las cuotas de participación se procederá a una segunda convocatoria de la misma, esta
    vez sin sujeción a "quórum".» -/
def firstCallQuorum (v : Vote) : Prop := v.owners < 2 * v.present ∧ v.quota < 2 * v.presentQuota

instance (v : Vote) : Decidable (firstCallQuorum v) := inferInstanceAs (Decidable (_ ∧ _))

/-- Earliest start of the second call on the same day, in minutes after the first. [L:1960:49 art. 16] «pudiendo celebrarse el mismo día si hubiese
    transcurrido media hora desde la anterior» If the call named no second meeting, a new one within eight calendar days: «dentro de los ocho días
    naturales siguientes a la Junta no celebrada, cursándose en este caso las citaciones con una antelación mínima de tres días» -/
def secondCallAfterMinutes : Nat := 30

def newCallInTime (failed called meeting : Date) : Prop := meeting ≤ failed.addDays 8 ∧ called.addDays 3 ≤ meeting

instance (a b c : Date) : Decidable (newCallInTime a b c) := inferInstanceAs (Decidable (_ ∧ _))

/-- Who votes for a flat in usufruct. [L:1960:49 art. 15] «la asistencia y el voto corresponderá al nudo propietario, quien, salvo manifestación en
    contrario, se entenderá representado por el usufructuario, debiendo ser expresa la delegación cuando se trate de los acuerdos a que se refiere la
    regla primera del artículo 17 o de obras extraordinarias y de mejora» -/
-- The first rule of art. 17 is today that on telecommunications; when art. 15 was written it was that on unanimity.
def usufructuaryVotes (ownerObjects expressPower needsExpressPower : Bool) : Bool := !ownerObjects && (expressPower || !needsExpressPower)

/-- When a notice to an owner takes effect; `handedOver`: at the address given or, for want of one, to whoever is in the flat; `onTheBoard`: day on which it was
    put on the board because delivery there was impossible, with a signed note of the date and the reasons.
    [L:1960:49 art. 9] «En defecto de esta comunicación se tendrá por domicilio para citaciones y notificaciones el piso o local perteneciente a la
    comunidad, surtiendo plenos efectos jurídicos las entregadas al ocupante del mismo.» «se entenderá realizada mediante la colocación de la comunicación
    correspondiente en el tablón de anuncios de la comunidad» «La notificación practicada de esta forma producirá plenos efectos jurídicos en el plazo de
    tres días naturales.» -/
def noticeTakesEffect (handedOver onTheBoard : Option Date) (deliveryImpossible signedNote : Bool) : Option Date :=
  match handedOver, onTheBoard with
  | some d, _ => some d
  | none, some b => if deliveryImpossible && signedNote then some (b.addDays 3) else none
  | none, none => none

/-- The board helps only after a delivery that could not be made. -/
theorem board_alone_is_no_notice (b : Date) (s : Bool) : noticeTakesEffect none (some b) false s = none := rfl

/-- Term of the officers in months. [L:1960:49 art. 13] «Salvo que los estatutos de la comunidad dispongan lo contrario, el nombramiento de los
    órganos de gobierno se hará por el plazo de un año. Los designados podrán ser removidos de su cargo antes de la expiración del mandato por acuerdo
    de la Junta de propietarios, convocada en sesión extraordinaria.» -/
def officeMonths (statutes : Option Nat) : Nat := statutes.getD 12

/-- Whether the person can be president, and refuse. [L:1960:49 art. 13] «El presidente será nombrado, entre los propietarios, mediante elección o,
    subsidiariamente, mediante turno rotatorio o sorteo.» «si bien el propietario designado podrá solicitar su relevo al juez dentro del mes siguiente
    a su acceso al cargo» Secretary and manager are the president too, «salvo que los estatutos o la Junta de propietarios por acuerdo mayoritario,
    dispongan la provisión de dichos cargos separadamente de la presidencia». -/
def mayBePresident (isOwner : Bool) : Bool := isOwner

def reliefAskedInTime (tookOffice asked : Date) : Prop := asked ≤ tookOffice.addMonths 1

/-- Up to four owners can live under the simple rules of co-ownership. [L:1960:49 art. 13] «Cuando el número de propietarios de viviendas o locales en
    un edificio no exceda de cuatro podrán acogerse al régimen de administración del artículo 398 del Código Civil, si expresamente lo establecen los
    estatutos.» -/
def simpleRegime (owners : Nat) (statutesSaySo : Bool) : Bool := decide (owners ≤ 4) && statutesSaySo

/-- When the resolutions can be carried out. [L:1960:49 art. 19] «El acta deberá cerrarse con las firmas del presidente y del secretario al terminar
    la reunión o dentro de los diez días naturales siguientes. Desde su cierre los acuerdos serán ejecutivos, salvo que la Ley previere lo contrario.»
    -/
def minutesSignedInTime (meeting signed : Date) : Prop := meeting ≤ signed ∧ signed ≤ meeting.addDays 10

/-- What the minutes say.
    [L:1960:49 art. 19] «La fecha y el lugar de celebración.» «El autor de la convocatoria y, en su caso, los propietarios que la hubiesen promovido.» «Su carácter
    ordinario o extraordinario y la indicación sobre su celebración en primera o segunda convocatoria.» «Relación de todos los asistentes y sus respectivos
    cargos, así como de los propietarios representados, con indicación, en todo caso, de sus cuotas de participación.» «El orden del día de la reunión.» «Los
    acuerdos adoptados, con indicación, en caso de que ello fuera relevante para la validez del acuerdo, de los nombres de los propietarios que hubieren
    votado a favor y en contra de los mismos, así como de las cuotas de participación que respectivamente representen.» -/
structure Minutes where
  dateAndPlace : Bool
  whoCalled : Bool
  kindAndCall : Bool
  attendersWithQuotas : Bool
  agenda : Bool
  resolutions : Bool
  /-- Votes for and against with their quotas; names where they matter for the validity. -/
  votesWithQuotas : Bool
  signedByPresidentAndSecretary : Bool
  deriving DecidableEq, Repr

def Minutes.complete (m : Minutes) : Bool :=
  m.dateAndPlace && m.whoCalled && m.kindAndCall && m.attendersWithQuotas && m.agenda && m.resolutions && m.votesWithQuotas && m.signedByPresidentAndSecretary

/-- Whether faulty minutes can be mended, before the next meeting, which must ratify it.
    [L:1960:49 art. 19] «Serán subsanables los defectos o errores del acta siempre que la misma exprese inequívocamente la fecha y lugar de celebración, los
    propietarios asistentes, presentes o representados, y los acuerdos adoptados, con indicación de los votos a favor y en contra, así como las cuotas de
    participación que respectivamente suponga y se encuentre firmada por el presidente y el secretario. Dicha subsanación deberá efectuarse antes de la
    siguiente reunión de la Junta de propietarios, que deberá ratificar la subsanación.» What faulty minutes that cannot be mended do to the resolutions
    the article does not say. -/
def Minutes.mendable (m : Minutes) (mended nextMeeting : Date) : Bool :=
  m.dateAndPlace && m.attendersWithQuotas && m.resolutions && m.votesWithQuotas && m.signedByPresidentAndSecretary && decide (mended < nextMeeting)

/-- A missing agenda can be mended, a missing count of the votes cannot. -/
theorem minutes_examples :
    let m : Minutes := ⟨true, true, true, true, false, true, true, true⟩
    m.complete = false ∧ m.mendable ⟨2026, 11, 20⟩ ⟨2027, 3, 1⟩ = true ∧ m.mendable ⟨2027, 3, 1⟩ ⟨2027, 3, 1⟩ = false ∧
    { m with votesWithQuotas := false }.mendable ⟨2026, 11, 20⟩ ⟨2027, 3, 1⟩ = false := by decide

/-! ## Common parts -/

/-- What an owner does with a common part, or with a thing that serves the building inside the own flat. -/
inductive CommonUse where
  /-- Use as the part is meant for, without damage. -/
  | proper
  /-- Damage, or use for what it is not meant. -/
  | improper
  /-- Any change to it, without a resolution. -/
  | change
  deriving DecidableEq, Repr

/-- [L:1960:49 art. 9] «Respetar las instalaciones generales de la comunidad y demás elementos comunes, ya sean de uso general o privativo de cualquiera de los
    propietarios, estén o no incluidos en su piso o local, haciendo un uso adecuado de los mismos y evitando en todo momento que se causen daños o
    desperfectos.» A part that only one owner may use, such as a terrace, stays common: that owner may not change it either.
    [L:1960:49 art. 7] «En el resto del inmueble no podrá realizar alteración alguna» -/
def CommonUse.allowed : CommonUse → Bool
  | .proper => true
  | .improper | .change => false

/-- Why the community wants to enter a flat or burden it. -/
inductive EntryFor where
  | commonInstallations
  | repairForTheBuilding
  /-- Servitude without which works or a common service, decided or due under the act, cannot be made. -/
  | indispensableServitude
  | anythingElse
  deriving DecidableEq, Repr

/-- Whether the owner must let them in; the damage is made good by the community.
    [L:1960:49 art. 9] «Consentir en su vivienda o local las reparaciones que exija el servicio del inmueble y permitir en él las servidumbres imprescindibles
    requeridas para la realización de obras, actuaciones o la creación de servicios comunes llevadas a cabo o acordadas conforme a lo establecido en la
    presente Ley, teniendo derecho a que la comunidad le resarza de los daños y perjuicios ocasionados.» «Permitir la entrada en su piso o local a los efectos
    prevenidos en los tres apartados anteriores.» -/
def EntryFor.mustBeAllowed : EntryFor → Bool
  | .anythingElse => false
  | _ => true

/-! ## Statutes -/

/-- A change of the title is made like the title: [L:1960:49 art. 5] «En cualquier modificación del título, y a salvo lo que se dispone sobre validez de
    acuerdos, se observarán los mismos requisitos que para la constitución.» Whom a rule of the statutes binds: [L:1960:49 art. 5] «formando un estatuto
    privativo que no perjudicará a terceros si no ha sido inscrito en el Registro de la Propiedad» House rules bind every holder: [L:1960:49 art. 6]
    «normas de régimen interior que obligarán también a todo titular mientras no sean modificadas en la forma prevista para tomar acuerdos sobre la
    administración» -/
def statuteBinds (registered isThirdParty : Bool) : Bool := registered || !isThirdParty

/-- What stands of a clause against the act. [L:1960:49 art. dt-1] «cualquiera que sea el momento en que fueron creadas y el contenido de sus
    estatutos, que no podrán ser aplicados en contradicción con lo establecido en la misma»
    [CC art. 396] «Esta forma de propiedad se rige por las disposiciones legales especiales y, en lo que las mismas permitan, por la voluntad de los
    interesados.» -/
def statuteClauseStands (contradictsAct actAllows : Bool) : Bool := !contradictsAct || actAllows

/-- No right to buy first for the neighbours, and no division of the common parts.
    [CC art. 396] «En caso de enajenación de un piso o local, los dueños de los demás, por este solo título, no tendrán derecho de tanteo ni de
    retracto.» «Las partes en copropiedad no son en ningún caso susceptibles de división»
    [L:1960:49 art. 4] «La acción de división no procederá para hacer cesar la situación que regula esta ley.» Co-owners of one flat can divide it,
    «siempre que la proindivisión no haya sido establecida de intento para el servicio o utilidad común de todos los propietarios». -/
def divisionAction (ofOneFlatOnly heldForAllOwners : Bool) : Bool := ofOneFlatOnly && !heldForAllOwners

/-! ## Contributions and debts -/

/-- Share of an owner in the general costs. `special`: share fixed in the title or statutes.
    [L:1960:49 art. 9] «Contribuir, con arreglo a la cuota de participación fijada en el título o a lo especialmente establecido, a los gastos
    generales para el adecuado sostenimiento del inmueble, sus servicios, cargas y responsabilidades que no sean susceptibles de individualización.»
    «sin que la no utilización de un servicio exima del cumplimiento de las obligaciones correspondientes, sin perjuicio de lo establecido en el
    artículo 17.4» -/
def contribution (cost : NatCents) (quotaBps : BasisPoints) (special : Option BasisPoints) : NatCents := applyBpsFloor cost (special.getD quotaBps)

/-- Not using the lift or the pool changes nothing. -/
def exemptByNotUsing : Bool := false

/-- First day whose costs the buyer of a flat answers for with it, and against which the claims of the community come first.
    [L:1960:49 art. 9] «responde con el propio inmueble adquirido de las cantidades adeudadas a la comunidad de propietarios para el sostenimiento de
    los gastos generales por los anteriores titulares hasta el límite de los que resulten imputables a la parte vencida de la anualidad en la cual
    tenga lugar la adquisición y a los tres años naturales anteriores» «correspondientes a las cuotas imputables a la parte vencida de la anualidad en
    curso y los tres años anteriores tienen la condición de preferentes a efectos del artículo 1.923 del Código Civil y preceden, para su
    satisfacción, a los citados en los números 3.º, 4.º y 5.º de dicho precepto» Reading adopted: the running year is the calendar year, as the three
    before it; for the claims that come first the act says only *años*, not *años naturales*, and is read alike. -/
def buyerAnswersFrom (bought : Date) : Date := ⟨bought.year - 3, 1, 1⟩

/-- Costs of the former owners for which the buyer of the flat answers; each with the day on which it fell due. -/
def buyerAnswersFor (bought : Date) (debts : List (Date × NatCents)) : NatCents :=
  ((debts.filter fun d => decide (buyerAnswersFrom bought ≤ d.1) && decide (d.1 ≤ bought)).map (·.2)).sum

theorem buyer_example :
    buyerAnswersFor ⟨2026, 11, 20⟩ [(⟨2022, 12, 31⟩, euros 900), (⟨2023, 1, 5⟩, euros 100), (⟨2026, 3, 5⟩, euros 120), (⟨2026, 12, 5⟩, euros 80)] = euros 220 := by decide

/-- FINDING, on that reading of the running year: the same debt weighs more or less by the date of the sale. Bought on 31 December 2026 the flat answers
    for the costs of 2023, bought a day later it does not: the window jumps a whole year on 1 January. -/
theorem new_year_wipes_a_year :
    buyerAnswersFrom ⟨2026, 12, 31⟩ = ⟨2023, 1, 1⟩ ∧ buyerAnswersFrom ⟨2027, 1, 1⟩ = ⟨2024, 1, 1⟩ := by decide

/-- Whether the deed can be signed. [L:1960:49 art. 9] «El transmitente deberá aportar en este momento certificación sobre el estado de deudas con la
    comunidad coincidente con su declaración, sin la cual no podrá autorizarse el otorgamiento del documento público, salvo que fuese expresamente
    exonerado de esta obligación por el adquirente. La certificación será emitida en el plazo máximo de siete días naturales desde su solicitud» -/
def deedMayBeSigned (certificate waivedByBuyer : Bool) : Bool := certificate || waivedByBuyer

def certificateDue (asked : Date) : Date := asked.addDays 7

/-- The waiver of the certificate does not wipe the debts out: the flat still answers for them. A seller who does not tell the secretary of the sale
    stays liable for later debts.
    [L:1960:49 art. 9] «Quien incumpliere esta obligación seguirá respondiendo de las deudas con la comunidad devengadas con posterioridad a la
    transmisión de forma solidaria con el nuevo titular, sin perjuicio del derecho de aquél a repetir sobre éste.» «Lo dispuesto en el párrafo
    anterior no será de aplicación cuando cualquiera de los órganos de gobierno establecidos en el artículo 13 haya tenido conocimiento del cambio de
    titularidad» -/
def sellerLiableForLaterDebts (toldSecretary communityKnewOrNotorious : Bool) : Bool := !toldSecretary && !communityKnewOrNotorious

/-- Extraordinary payments for improvements. [L:1960:49 art. 17] «Las derramas para el pago de mejoras realizadas o por realizar en el inmueble serán
    a cargo de quien sea propietario en el momento de la exigibilidad de las cantidades afectas al pago de dichas mejoras.» Not of the owner on the
    day of the vote. -/
def owesImprovement (boughtOn dueOn : Date) (isBuyer : Bool) : Bool := if isBuyer then decide (boughtOn ≤ dueOn) else decide (dueOn < boughtOn)

/-- Exactly one of seller and buyer owes each instalment. -/
theorem one_of_two_owes (b d : Date) : owesImprovement b d true = !owesImprovement b d false := by
  have h : (b ≤ d) ↔ ¬ (d < b) := ⟨fun (a : b.toEpochDays ≤ d.toEpochDays) (c : d.toEpochDays < b.toEpochDays) => by omega,
    fun (c : ¬ d.toEpochDays < b.toEpochDays) => show b.toEpochDays ≤ d.toEpochDays by omega⟩
  by_cases k : d < b <;> simp [owesImprovement, h, k]

/-- Years after which a claim for contributions is time-barred; the act has no rule of its own.
    [CC art. 1966] «La de cualesquiera otros pagos que deben hacerse por años o en plazos más breves.» «Por el transcurso de cinco años»
    [CC art. 1964] «Las acciones personales que no tengan plazo especial prescriben a los cinco años desde que pueda exigirse el cumplimiento de la
    obligación.» Yearly budget or single payment, five years either way. -/
def feeClaimBarredAfter (due : Date) : Date := civilExpiry due (.years 5)

/-- A claim can outlive the liability of the flat: a contribution of March 2022 can still be claimed from the seller in November 2026, not from the
    buyer of that month. -/
theorem claim_outlives_the_charge :
    ¬ buyerAnswersFrom ⟨2026, 11, 20⟩ ≤ ⟨2022, 3, 1⟩ ∧ (⟨2026, 11, 20⟩ : Date) ≤ feeClaimBarredAfter ⟨2022, 3, 1⟩ := by decide

/-- Measures against owners in arrears.
    [L:1960:49 art. 21] «tales como el establecimiento de intereses superiores al interés legal o la privación temporal del uso de servicios o
    instalaciones, siempre que no puedan reputarse abusivas o desproporcionadas o que afecten a la habitabilidad de los inmuebles. Estas medidas no
    podrán tener en ningún caso carácter retroactivo» -/
def arrearsMeasureValid (disproportionate : Finding) (affectsHabitability retroactive : Bool) : Option Bool :=
  if affectsHabitability || retroactive then some false else disproportionate.decide false true

/-- What the court claim needs. [L:1960:49 art. 21] «habrá de acompañarse a la demanda un certificado del acuerdo de liquidación de la deuda emitido
    por quien haga las funciones de secretario de la comunidad con el visto bueno del presidente, salvo que el primero sea un secretario-administrador
    con cualificación profesional necesaria y legalmente reconocida que no vaya a intervenir profesionalmente en la reclamación judicial de la deuda»
    «el documento acreditativo en el que conste haberse notificado al deudor, pudiendo también hacerse de forma subsidiaria en el tablón de anuncios o lugar
    visible de la comunidad durante un plazo de, al menos, tres días» -/
def orderForPaymentReady (certificate presidentSigned professionalNotInvolved debtorNotified : Bool) : Bool :=
  certificate && (presidentSigned || professionalNotInvolved) && debtorNotified

/-- What a creditor of the community can ask from one owner: only what the community could not pay, by quota, and after asking.
    [L:1960:49 art. 22] «Subsidiariamente y previo requerimiento de pago al propietario respectivo, el acreedor podrá dirigirse contra cada
    propietario que hubiese sido parte en el correspondiente proceso por la cuota que le corresponda en el importe insatisfecho.» «Cualquier
    propietario podrá oponerse a la ejecución si acredita que se encuentra al corriente en el pago de la totalidad de las deudas vencidas con la
    comunidad» -/
def ownerOwesCreditor (unpaid : NatCents) (quotaBps : BasisPoints) (partyToSuit asked paidUp : Bool) : NatCents :=
  if partyToSuit && asked && !paidUp then applyBpsFloor unpaid quotaBps else 0

theorem owner_never_owes_more_than_all (u : NatCents) (q : BasisPoints) (h : q ≤ 10000) (a b c : Bool) : ownerOwesCreditor u q a b c ≤ u := by
  unfold ownerOwesCreditor; split
  · exact applyBpsFloor_le_self u h
  · exact Nat.zero_le _

/-! ## Reserve fund -/

/-- Least amount of the fund; `drawn`: taken in the running year for the works of art. 10.
    [L:1960:49 art. 9] «estará dotado con una cantidad que en ningún caso podrá ser inferior al 10 por ciento de su último presupuesto ordinario»
    [L:1960:49 art. da-1] «En el momento de su constitución el fondo estará dotado con una cantidad no inferior al 2,5 por 100 del presupuesto
    ordinario de la comunidad.» «Las cantidades detraídas del fondo durante el ejercicio presupuestario para atender los gastos de las obras o
    actuaciones incluidas en el artículo 10 se computarán como parte integrante del mismo a efectos del cálculo de su cuantía mínima.» -/
def reserveEnough (firstBudget : Bool) (ordinaryBudget balance drawn : NatCents) : Prop :=
  (if firstBudget then 250 else 1000) * ordinaryBudget ≤ 10000 * (balance + drawn)

instance (f : Bool) (a b c : NatCents) : Decidable (reserveEnough f a b c) := inferInstanceAs (Decidable (_ ≤ _))

theorem reserve_examples :
    reserveEnough false (euros 40000) (euros 4000) 0 ∧ ¬ reserveEnough false (euros 40000) (euros 3999) 0 ∧
    reserveEnough false (euros 40000) (euros 1000) (euros 3000) ∧ reserveEnough true (euros 40000) (euros 1000) 0 := by decide

/-! ## Forbidden activities -/

/-- Steps to an action against somebody who does what is forbidden in the building.
    [L:1960:49 art. 7] «Al propietario y al ocupante del piso o local no les está permitido desarrollar en él o en el resto del inmueble actividades
    prohibidas en los estatutos, que resulten dañosas para la finca o que contravengan las disposiciones generales sobre actividades molestas,
    insalubres, nocivas, peligrosas o ilícitas.» «Si el infractor persistiere en su conducta el Presidente, previa autorización de la Junta de
    propietarios, debidamente convocada al efecto, podrá entablar contra él acción de cesación» The same steps lead against tourist letting without the
    approval: «siendo de aplicación lo dispuesto en el apartado anterior». -/
def cessationActionReady (forbidden warnedByPresident persists meetingAuthorised : Bool) : Bool :=
  forbidden && warnedByPresident && persists && meetingAuthorised

/-- Longest loss of the use of the flat, in years. An occupant who is not the owner can lose every right to it.
    [L:1960:49 art. 7] «la privación del derecho al uso de la vivienda o local por tiempo no superior a tres años, en función de la gravedad de la
    infracción y de los perjuicios ocasionados a la comunidad. Si el infractor no fuese el propietario, la sentencia podrá declarar extinguidos
    definitivamente todos sus derechos relativos a la vivienda o local, así como su inmediato lanzamiento.» -/
def deprivationMaximumYears (infringerIsOwner : Bool) : Option Nat := if infringerIsOwner then some 3 else none

/-! ## Challenge of resolutions -/

/-- Grounds. [L:1960:49 art. 18] «Cuando sean contrarios a la ley o a los estatutos de la comunidad de propietarios.» «Cuando resulten gravemente
    lesivos para los intereses de la propia comunidad en beneficio de uno o varios propietarios.» «Cuando supongan un grave perjuicio para algún
    propietario que no tenga obligación jurídica de soportarlo o se hayan adoptado con abuso de derecho.» -/
inductive Ground where
  | againstLawOrStatutes
  | harmsCommunityForSome
  | graveHarmOrAbuse
  deriving DecidableEq, Repr

/-- [L:1960:49 art. 18] «La acción caducará a los tres meses de adoptarse el acuerdo por la Junta de propietarios, salvo que se trate de actos
    contrarios a la ley o a los estatutos, en cuyo caso la acción caducará al año.» -/
def Ground.months : Ground → Nat
  | .againstLawOrStatutes => 12
  | _ => 3

/-- How the owner stood in the meeting. -/
inductive Standing where
  /-- Present, voted against with the vote recorded (*salvado su voto*). -/
  | voteSaved
  | absent
  | wronglyDeprivedOfVote
  /-- Voted for it, or abstained without reservation. -/
  | none
  deriving DecidableEq, Repr

structure Challenge where
  ground : Ground
  standing : Standing
  adopted : Date
  /-- Day on which an absent owner was told. -/
  told : Date
  filed : Date
  /-- All debts due to the community paid or deposited in court. -/
  paidUp : Bool
  /-- The resolution fixes or changes the shares. -/
  onQuotas : Bool
  deriving DecidableEq, Repr

/-- Last day to sue. [L:1960:49 art. 18] «Para los propietarios ausentes dicho plazo se computará a partir de la comunicación del acuerdo conforme al
    procedimiento establecido en el artículo 9.» -/
def Challenge.lastDay (c : Challenge) : Date :=
  civilExpiry (if c.standing = .absent then c.told else c.adopted) (.months c.ground.months)

/-- [L:1960:49 art. 18] «Estarán legitimados para la impugnación de estos acuerdos los propietarios que hubiesen salvado su voto en la Junta, los
    ausentes por cualquier causa y los que indebidamente hubiesen sido privados de su derecho de voto. Para impugnar los acuerdos de la Junta el
    propietario deberá estar al corriente en el pago de la totalidad de las deudas vencidas con la comunidad o proceder previamente a la consignación
    judicial de las mismas. Esta regla no será de aplicación para la impugnación de los acuerdos de la Junta relativos al establecimiento o alteración
    de las cuotas de participación» The resolution can be carried out meanwhile: «La impugnación de los acuerdos de la Junta no suspenderá su
    ejecución, salvo que el juez así lo disponga con carácter cautelar». -/
def Challenge.admissible (c : Challenge) : Prop := c.standing ≠ .none ∧ (c.paidUp = true ∨ c.onQuotas = true) ∧ c.filed ≤ c.lastDay

instance (c : Challenge) : Decidable c.admissible := inferInstanceAs (Decidable (_ ∧ _))

/-- Breach of the law gives never less time than mere harm. -/
theorem illegality_lasts_longer (c : Challenge) (h : Real (if c.standing = .absent then c.told else c.adopted)) :
    ({ c with ground := .graveHarmOrAbuse } : Challenge).lastDay ≤ ({ c with ground := .againstLawOrStatutes } : Challenge).lastDay :=
  addMonths_mono _ h (show 3 ≤ 12 by decide)

/-- Who voted for a resolution cannot attack it, not even one against the law. -/
theorem supporter_cannot_sue (c : Challenge) (h : c.standing = .none) : ¬ c.admissible := fun k => k.1 h

theorem challenge_examples :
    let c : Challenge := ⟨.graveHarmOrAbuse, .voteSaved, ⟨2026, 9, 15⟩, ⟨2026, 10, 2⟩, ⟨2026, 12, 16⟩, true, false⟩
    ¬ c.admissible ∧ { c with standing := .absent }.admissible ∧ { c with ground := .againstLawOrStatutes }.admissible ∧
    ¬ { c with ground := .againstLawOrStatutes, paidUp := false }.admissible := by decide

/-! ## End -/

/-- Whether the condominium ends by destruction. It also ends [L:1960:49 art. 23] «Por conversión en propiedad o copropiedad ordinarias.»
    [L:1960:49 art. 23] «Por la destrucción del edificio, salvo pacto en contrario. Se estimará producida aquélla cuando el coste de la reconstrucción
    exceda del cincuenta por ciento del valor de la finca al tiempo de ocurrir el siniestro, a menos que el exceso de dicho coste esté cubierto por un
    seguro.» -/
def endsByDestruction (rebuildingCost valueBefore insured : NatCents) (agreedOtherwise : Bool) : Bool :=
  !agreedOtherwise && decide (valueBefore < 2 * rebuildingCost) && decide (valueBefore + 2 * insured < 2 * rebuildingCost)

theorem destruction_examples :
    endsByDestruction (euros 600000) (euros 1000000) 0 false = true ∧ endsByDestruction (euros 600000) (euros 1000000) (euros 100000) false = false ∧
    endsByDestruction (euros 500000) (euros 1000000) 0 false = false := by decide

end SpanishLaw.Civil.Condominium
