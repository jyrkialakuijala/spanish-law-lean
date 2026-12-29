import SpanishLaw.Core.Days
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Civil procedure: parties, lawyers, time, kind of proceedings

Who can sue, when a lawyer and a *procurador* are needed, how time is counted, and whether a claim goes to the ordinary (*juicio
ordinario*) or to the oral procedure (*juicio verbal*). The course of the two procedures is in `CivilTrial`, costs in
`LitigationCosts`, eviction in `Eviction`, the prior attempt at negotiation in `PreliminaryNegotiation`.

COVERS L:2000:1 5-11, 23, 31-35, 130-136, 248-255
LEFT OUT L:2000:1 5: list of the kinds of relief
LEFT OUT L:2000:1 7-bis: adjustments for persons with disabilities and older persons
LEFT OUT L:2000:1 8, 9: court defender and check of capacity by the court
LEFT OUT L:2000:1 11-bis, 11-ter, 11-quater: standing in equal treatment cases and of other associations
LEFT OUT L:2000:1 6: liability of the managers of irregular entities
LEFT OUT L:2000:1 19: waiver, settlement and other acts of disposal; only the stay is named
LEFT OUT L:2000:1 23, 31, 32: acts of the *procurador* and briefs that need no signature, apart from those modelled
LEFT OUT L:2000:1 33: appointment of professionals by the bar; the time limits are used
LEFT OUT L:2000:1 34, 35: course of the claim for fees beyond the first ten days
LEFT OUT L:2000:1 130, 131, 132: acts on days that the court opens, hours for electronic acts, disciplinary liability
LEFT OUT L:2000:1 135: failure of the electronic system; paper filings
LEFT OUT L:2000:1 251: rules 2 to 4, 6, 8 and 10 to 12, which refer to market or tax values
LEFT OUT L:2000:1 252: rules 3 and 5 to 8
LEFT OUT L:2000:1 253, 254, 255: relative statement of the value and its control
-/

namespace SpanishLaw.Public.CivilProcedure

open SpanishLaw.Core

/-! ## Parties -/

/-- Kinds of claimant that can protect a group of consumers. -/
inductive GroupClaimant where
  | association
  /-- Constituted under the law and with the defence of consumers as its object. -/
  | entityWithThatObject
  /-- `members` of `affected` persons have joined. -/
  | groupOfAffected (members affected : Nat)
  | publicProsecutor
  deriving DecidableEq, Repr

/-- Standing for damage suffered by a determined or easily determinable group. The individual action of each person stays open.
    [L:2000:1 art. 6] «Para demandar en juicio será necesario que el grupo se constituya con la mayoría de los afectados.»
    [L:2000:1 art. 11] «Sin perjuicio de la legitimación individual de los perjudicados»
    «la legitimación para pretender la tutela de esos intereses colectivos corresponde a las asociaciones de consumidores y usuarios, a las
    entidades legalmente constituidas que tengan por objeto la defensa o protección de éstos, así como a los propios grupos de afectados»
    «El Ministerio Fiscal estará legitimado para ejercitar cualquier acción en defensa de los intereses de los consumidores y usuarios.» -/
def standingCollective : GroupClaimant → Bool
  | .association | .entityWithThatObject | .publicProsecutor => true
  | .groupOfAffected members affected => decide (affected < 2 * members)

/-- Standing for damage to an undetermined number of consumers; `representative` as the law on consumers defines it. Injunctions have rules of
    their own (`InterimMeasures`).
    [L:2000:1 art. 11] «la legitimación para demandar en juicio la defensa de estos intereses difusos corresponderá exclusivamente a las
    asociaciones de consumidores y usuarios que, conforme a la Ley, sean representativas» «sin perjuicio de examinar si la finalidad de la misma
    y los intereses afectados legitiman el ejercicio de la acción» (entities of other Member States) -/
def standingDiffuse (representative : Bool) : GroupClaimant → Bool
  | .association => representative
  | .publicProsecutor => true
  | .entityWithThatObject | .groupOfAffected _ _ => false

/-- Who can sue for an undetermined number can also sue for a determined group; the reverse fails for the group itself. -/
theorem diffuse_narrower (r : Bool) (c : GroupClaimant) (h : standingDiffuse r c = true) : standingCollective c = true := by
  cases c <;> simp_all [standingDiffuse, standingCollective]

/-- Half of those affected is no majority. -/
theorem half_is_no_majority (n : Nat) : standingCollective (.groupOfAffected n (2 * n)) = false := by
  simp [standingCollective]

inductive Role where
  | claimant
  | defendant
  deriving DecidableEq, Repr

inductive Entity where
  | naturalPerson
  | legalPerson
  /-- Not duly constituted, but persons and assets serve a purpose. -/
  | irregularEntity
  deriving DecidableEq, Repr

/-- Entities that were not duly constituted can be sued; the article does not say that they can sue.
    [L:2000:1 art. 6] «podrán ser demandadas, en todo caso, las entidades que, no habiendo cumplido los requisitos legalmente establecidos
    para constituirse en personas jurídicas, estén formadas por una pluralidad de elementos personales y patrimoniales puestos al servicio de
    un fin determinado» -/
def canBeParty : Entity → Role → Bool
  | .irregularEntity, .claimant => false
  | _, _ => true

/-- Standing. [L:2000:1 art. 10] «Serán considerados partes legítimas quienes comparezcan y actúen en juicio como titulares de la relación
    jurídica u objeto litigioso.» «Se exceptúan los casos en que por ley se atribuya legitimación a persona distinta del titular.»
    [L:2000:1 art. 7] «Por las personas jurídicas comparecerán quienes legalmente las representen.» -/
def standing (holder byLaw : Bool) : Bool := holder || byLaw

/-! ## Ordinary or oral procedure -/

/-- Matter of a claim on a lease of land or buildings. -/
inductive LeaseClaim where
  | rentOwed
  | evictionForNonPayment
  | evictionAtEndOfTerm
  | other
  deriving DecidableEq, Repr

/-- Subject matter, as far as arts. 249 and 250 distinguish. -/
inductive Matter where
  | honorificRight
  | fundamentalRight
  | rectification
  | companyResolution
  /-- Unfair competition, competition law, industrial and intellectual property, advertising. -/
  | competitionOrIntellectualProperty (onlyMoney : Bool)
  | appealFromPatentOffice
  | collectiveGeneralTerms
  | individualGeneralTerms
  | consumerInjunction
  | lease (claim : LeaseClaim)
  /-- Right of redemption of any kind (*retracto*). -/
  | redemption
  | condominium (onlyMoney : Bool)
  /-- Property held on sufferance (*precario*). -/
  | precariousPossession
  | possessionOfInheritance
  /-- Summary protection of possession, including that of an occupied dwelling. -/
  | possession
  | newWork
  | ruin
  | registeredRight
  | maintenance
  /-- Summary claims on instalment sales, financial leases and leases of movables, registered and in the official form. -/
  | registeredInstalmentContract
  | contactWithRelatives
  | divisionOfCommonProperty
  | other
  deriving DecidableEq, Repr

inductive Track where
  | ordinary
  | oral
  deriving DecidableEq, Repr

/-- Greatest value of the oral procedure, for proceedings begun from 20 March 2024 on; before it was 6 000 euros.
    [L:2000:1@2024-03-19 art. 250] «Se decidirán también en el juicio verbal las demandas cuya cuantía no exceda de seis mil euros»
    [L:2000:1 art. 249] «Se decidirán también en el juicio ordinario las demandas cuya cuantía exceda de quince mil euros y aquéllas cuyo
    interés económico resulte imposible de calcular, ni siquiera de modo relativo.» -/
def oralLimit : NatCents := euros 15000

/-- Procedure by value; `none` is a value that cannot be calculated.
    [L:2000:1 art. 250] «Se decidirán también en el juicio verbal las demandas cuya cuantía no exceda de quince mil euros y no se refieran a
    ninguna de las materias previstas en el apartado 1 del artículo anterior.»
    [L:2000:1 art. 253] «Cuando el actor no pueda determinar la cuantía ni siquiera en forma relativa» «ésta se sustanciará conforme a los cauces
    del juicio ordinario» -/
def trackByValue : Option NatCents → Track
  | some v => if v ≤ oralLimit then .oral else .ordinary
  | none => .ordinary

/-- Procedure fixed by the matter; `none` if the matter leaves it to the value.
    [L:2000:1 art. 249] «Las que versen sobre cualesquiera asuntos relativos a arrendamientos urbanos o rústicos de bienes inmuebles, salvo que se
    trate de reclamaciones de rentas o cantidades debidas por el arrendatario o del desahucio por falta de pago o por extinción del plazo de
    la relación arrendaticia, o salvo que sea posible hacer una valoración de la cuantía del objeto del procedimiento» «siempre que no
    versen exclusivamente sobre reclamaciones de cantidad, en cuyo caso se tramitarán por el procedimiento que les corresponda en función de la
    cuantía que se reclame» «salvo las que se refieran al derecho de rectificación» «No obstante, se estará a lo dispuesto en el numeral 12.º
    del apartado 1 del artículo 250 de esta ley cuando se trate del ejercicio de la acción de cesación en defensa de los intereses colectivos y
    de los intereses difusos de los consumidores y usuarios en materia de publicidad.»
    «Las demandas sobre impugnación de acuerdos sociales» «Las que ejerciten una acción de retracto de cualquier tipo.»
    [L:2000:1 art. 250] «Se decidirán en juicio verbal, cualquiera que sea su cuantía, las demandas siguientes» «Las que versen sobre reclamación
    de cantidades por impago de rentas y cantidades debidas» «siempre que versen exclusivamente sobre reclamaciones de cantidad, sea cual
    fuere dicha cantidad» «Las demandas en que se ejerciten acciones individuales relativas a condiciones generales de contratación»
    «Aquéllas en las que se ejercite la acción de división de cosa común.» -/
def trackByMatter : Matter → Option Track
  | .honorificRight | .fundamentalRight | .companyResolution | .collectiveGeneralTerms | .redemption => some .ordinary
  | .competitionOrIntellectualProperty onlyMoney => if onlyMoney then none else some .ordinary
  | .condominium onlyMoney => some (if onlyMoney then .oral else .ordinary)
  | .lease .other | .other => none
  | .lease _ => some .oral
  | .rectification | .appealFromPatentOffice | .individualGeneralTerms | .consumerInjunction | .precariousPossession
  | .possessionOfInheritance | .possession | .newWork | .ruin | .registeredRight | .maintenance | .registeredInstalmentContract
  | .contactWithRelatives | .divisionOfCommonProperty => some .oral

/-- [L:2000:1 art. 248] «Las normas de determinación de la clase de juicio por razón de la cuantía sólo se aplicarán en defecto de norma por
    razón de la materia.» -/
def track (m : Matter) (value : Option NatCents) : Track := (trackByMatter m).getD (trackByValue value)

/-- A matter with a rule of its own is decided in the same procedure whatever its value. -/
theorem matter_before_value (m : Matter) (t : Track) (h : trackByMatter m = some t) (v w : Option NatCents) :
    track m v = track m w := by simp [track, h]

/-- A greater value never leads from the ordinary back to the oral procedure. -/
theorem ordinary_mono (m : Matter) {v w : NatCents} (h : v ≤ w) (o : track m (some v) = .ordinary) : track m (some w) = .ordinary := by
  unfold track at *
  cases hm : trackByMatter m with
  | some t => simpa [hm] using o
  | none =>
      simp only [hm, Option.getD_none, trackByValue] at *
      by_cases hw : w ≤ oralLimit
      · simp [Nat.le_trans h hw] at o
      · simp [hw]

/-- FINDING: the place of leases among the matters of the ordinary procedure is empty. Since other lease claims leave it when a value can be
    given to them, and claims without a value go to the ordinary procedure anyway, they are treated like any claim without a rule. Moreover
    the law itself gives them a value.
    [L:2000:1 art. 251] «En los juicios sobre arrendamientos de bienes, salvo cuando tengan por objeto reclamaciones de las rentas o cantidades
    debidas, la cuantía de la demanda será el importe de una anualidad de renta, cualquiera que sea la periodicidad con que ésta aparezca fijada
    en el contrato.» -/
theorem lease_rule_is_the_general_rule (v : Option NatCents) : track (.lease .other) v = track .other v := rfl

/-- Unpaid rent of forty thousand euros: oral. A dispute on repairs of a shop: ordinary with an annual rent of eighteen thousand, oral with
    fifteen thousand. -/
theorem lease_examples :
    track (.lease .rentOwed) (some (euros 40000)) = .oral ∧ track (.lease .other) (some (euros 18000)) = .ordinary ∧
    track (.lease .other) (some (euros 15000)) = .oral := by decide

/-! ### Value of the claim -/

/-- Rules of value that can be computed. `months` is the length of the periodic payment, `none` for life or without end.
    [L:2000:1 art. 251] «Si se reclama una cantidad de dinero determinada, la cuantía de la demanda estará representada por dicha cantidad»
    «se calculará el valor por el importe de una anualidad multiplicado por diez, salvo que el plazo de la prestación fuera inferior a un año, en
    que se estará al importe total de la misma»
    «se considerará como cuantía la vigésima parte del valor de los predios dominante y sirviente» (easements, if there is neither a price of
    the last five years nor a legal rule) -/
inductive Value where
  | money (amount : NatCents)
  | leaseDispute (annualRent : NatCents)
  | periodic (perMonth : NatCents) (months : Option Nat)
  | easementWithoutPrice (dominant servient : NatCents)
  deriving DecidableEq, Repr

def Value.amount : Value → NatCents
  | .money a => a
  | .leaseDispute r => r
  | .periodic m (some n) => if n < 12 then m * n else 10 * (12 * m)
  | .periodic m none => 10 * (12 * m)
  | .easementWithoutPrice d s => (d + s) / 20

/-- The value jumps at a year: monthly payments for eleven months count as eleven, for twelve months as a hundred and twenty. -/
theorem periodic_cliff (m : NatCents) :
    (Value.periodic m (some 11)).amount = 11 * m ∧ (Value.periodic m (some 12)).amount = 120 * m := by
  constructor
  · exact Nat.mul_comm m 11
  · show 10 * (12 * m) = 120 * m
    rw [← Nat.mul_assoc]

/-- Several claims in one action.
    [L:2000:1 art. 252] «Cuando en la demanda se acumulen varias acciones principales, que no provengan de un mismo título, la cuantía de la demanda
    vendrá determinada por la cuantía de la acción de mayor valor.» «Si las acciones acumuladas provienen del mismo título o con la acción
    principal se piden accesoriamente intereses, frutos, rentas o daños y perjuicios, la cuantía vendrá determinada por la suma del valor de todas
    las acciones acumuladas.» «Sin perjuicio de lo anterior, si las acciones acumuladas fueran la de desahucio por falta de pago o por
    expiración legal o contractual del plazo, y la de reclamación de rentas o cantidades debidas, la cuantía de la demanda vendrá determinada por
    la acción de mayor valor.» «Idéntico criterio se seguirá para el caso de que las acciones estén acumuladas de forma eventual.»
    «Cuando se reclamen varios plazos vencidos de una misma obligación se tomará en cuenta como cuantía la suma de los importes reclamados, salvo
    que se pida en la demanda declaración expresa sobre la validez o eficacia de la obligación, en que se estará al valor total de la misma.»
    Sums that are not certain are left out of the list: «Pero si el importe de cualquiera de las acciones no fuera cierto y líquido, sólo se
    tomará en cuenta el valor de las acciones cuyo importe sí lo fuera.» -/
inductive Joinder where
  | differentTitles
  | sameTitleOrAccessory
  | evictionAndRent
  /-- One claim is made only in case the other fails. -/
  | alternative
  /-- Several due instalments of one obligation; the value of the whole obligation if the claim also asks to declare it valid or effective. -/
  | dueInstalments (wholeIfDeclarationAsked : Option NatCents)
  deriving DecidableEq, Repr

def joinedValue : Joinder → List NatCents → NatCents
  | .sameTitleOrAccessory, vs | .dueInstalments none, vs => vs.sum
  | .dueInstalments (some whole), _ => whole
  | _, vs => vs.foldr max 0

private theorem max_le_sum (vs : List Nat) : vs.foldr max 0 ≤ vs.sum := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih => simp only [List.foldr_cons, List.sum_cons]; omega

/-- Joined claims are worth most when they come from one title, unless a declaration on the whole obligation is asked too. -/
theorem same_title_is_worth_most (j : Joinder) (vs : List NatCents) (h : ∀ w, j ≠ .dueInstalments (some w)) :
    joinedValue j vs ≤ joinedValue .sameTitleOrAccessory vs := by
  cases j with
  | dueInstalments o =>
      cases o with
      | none => simp [joinedValue]
      | some w => exact absurd rfl (h w)
  | _ => simp [joinedValue, max_le_sum]

/-- Three instalments of 1 000 euros of a debt of 60 000: oral as such, ordinary if the claimant also wants the contract declared valid. -/
theorem instalments_and_declaration :
    track .other (some (joinedValue (.dueInstalments none) (List.replicate 3 (euros 1000)))) = .oral ∧
    track .other (some (joinedValue (.dueInstalments (some (euros 60000))) (List.replicate 3 (euros 1000)))) = .ordinary := by decide

/-- Ten invoices of 2 000 euros from one contract need the ordinary procedure, from ten contracts they do not. -/
theorem ten_invoices :
    track .other (some (joinedValue .sameTitleOrAccessory (List.replicate 10 (euros 2000)))) = .ordinary ∧
    track .other (some (joinedValue .differentTitles (List.replicate 10 (euros 2000)))) = .oral := by decide

/-! ## Lawyer and *procurador* -/

/-- Greatest value of a claim that a party can bring or contest alone.
    [L:2000:1 art. 23, 31] «cuya determinación se haya efectuado por razón de la cuantía y ésta no exceda de 2.000 euros» -/
def selfRepresentationLimit : NatCents := euros 2000

inductive Act where
  | claim (m : Matter) (value : Option NatCents)
  /-- First petition for an order for payment (*monitorio*), of any amount. -/
  | paymentOrderPetition
  /-- Urgent measures before the proceedings. -/
  | urgentMeasuresBeforehand
  deriving DecidableEq, Repr

/-- Whether a party may act without lawyer and *procurador*.
    [L:2000:1 art. 23] «No obstante lo dispuesto en el apartado anterior, podrán los litigantes comparecer por sí mismos»
    «cuando se soliciten medidas urgentes con anterioridad al juicio»
    [L:2000:1 art. 31] «Los litigantes serán dirigidos por abogados habilitados para ejercer su profesión en el tribunal que conozca del asunto.»
    «la petición inicial de los procedimientos monitorios conforme a lo previsto en esta Ley» -/
def withoutLawyer : Act → Bool
  | .claim m value => match trackByMatter m, value with
      | none, some v => decide (v ≤ selfRepresentationLimit)
      | _, _ => false
  | .paymentOrderPetition | .urgentMeasuresBeforehand => true

/-- Only the oral procedure can be conducted without a lawyer. -/
theorem without_lawyer_is_oral (m : Matter) (v : Option NatCents) (h : withoutLawyer (.claim m v) = true) : track m v = .oral := by
  unfold withoutLawyer at h
  unfold track
  cases hm : trackByMatter m with
  | some t => simp [hm] at h
  | none =>
      cases v with
      | none => simp [hm] at h
      | some v =>
          simp only [hm, decide_eq_true_eq] at h
          have : v ≤ oralLimit := Nat.le_trans h (by decide)
          simp [trackByValue, this]

/-- FINDING: a landlord who claims 300 euros of rent, a condominium that claims 300 euros of charges and a consumer who claims 300 euros under a
    general term need a lawyer, while the same sum under any other contract needs none: the relief is for claims that are oral because of
    their value, and these are oral because of their matter. The petition for an order for payment stays free for all of them. -/
theorem small_claims_by_matter_need_a_lawyer :
    withoutLawyer (.claim (.lease .rentOwed) (some (euros 300))) = false ∧
    withoutLawyer (.claim (.condominium true) (some (euros 300))) = false ∧
    withoutLawyer (.claim .individualGeneralTerms (some (euros 300))) = false ∧
    withoutLawyer (.claim .other (some (euros 300))) = true ∧ withoutLawyer .paymentOrderPetition = true := by decide

/-- Facts on the costs of a lawyer and *procurador* who were not compulsory. -/
structure OptionalProfessionals where
  recklessOrAbusive : Finding
  winnerFromOtherDistrict : Bool
  consumerClaimantAfterOutOfCourtClaim : Bool
  deriving DecidableEq, Repr

/-- Whether the party condemned in costs pays them too. For a winner from another district the limit of art. 394.3 applies to the lawyer's fees, for
    the consumer it does not.
    [L:2000:1 art. 32] «se excluirán los derechos y honorarios devengados por los mismos, salvo que el Tribunal aprecie temeridad o abuso del
    servicio público de Justicia en la conducta del condenado en costas o que el domicilio de la parte representada y defendida esté en partido
    judicial distinto a aquel en que se ha tramitado el juicio» «el consumidor opte por valerse de estos profesionales para interponer demanda tras
    haber formulado una reclamación extrajudicial previa, en la tasación de costas se incluirá la cuenta del procurador y la minuta del abogado, en
    este último caso sin el límite establecido en el artículo 394.3» -/
def optionalFeesRecovered (o : OptionalProfessionals) : Option Bool :=
  if o.winnerFromOtherDistrict || o.consumerClaimantAfterOutOfCourtClaim then some true
  else o.recklessOrAbusive.decide true false

theorem consumer_recovers_fees (f : Finding) (d : Bool) : optionalFeesRecovered ⟨f, d, true⟩ = some true := by
  simp [optionalFeesRecovered]

/-- Court days after the notice of the claim in which the defendant says that he will use a lawyer, asks for one to be appointed or, in a lease
    claim for rent or eviction, asks for legal aid.
    [L:2000:1 art. 32] «lo comunicará al tribunal dentro de los tres días siguientes»
    [L:2000:1 art. 33] «deberá formularla en el plazo de los tres días siguientes a recibir la cédula de emplazamiento o citación»
    «dentro de los tres días siguientes al de la notificación de la demanda» «Si la solicitud se realizara en un momento posterior, la falta de
    designación de abogado y procurador por los colegios profesionales no suspenderá la celebración del juicio» -/
def lawyerNoticeDays : Nat := 3

/-- Court days of the client to pay or contest the bill of his *procurador* or lawyer.
    [L:2000:1 art. 34, 35] «en el plazo de diez días, bajo apercibimiento de apremio si no pagare ni formulare impugnación»
    In 2019 the Constitutional Court annulled the rule of arts. 34 and 35 that the clerk's decree on the bill had no appeal; the text of 2023 has it reviewed.
    A fee note accepted in writing beforehand excludes the review of the amount. [L:2000:1 art. 35] «salvo que el abogado o la abogada acredite la
    existencia de presupuesto previo en escrito aceptado por el impugnante» -/
def feeContestDays : Nat := 10

/-! ## Time -/

/-- Working hours; `h` stands for the time from `h` to `h + 1`.
    [L:2000:1 art. 130] «Se entiende por horas hábiles las que median desde las ocho de la mañana a las ocho de la tarde, salvo que la ley, para una
    actuación concreta, disponga otra cosa.» «Para los actos de comunicación y ejecución también se considerarán horas hábiles las que transcurren
    desde las ocho hasta las diez de la noche.» -/
def workingHour (serviceOrEnforcement : Bool) (h : Nat) : Bool :=
  decide (8 ≤ h) && decide (h < (if serviceOrEnforcement then 22 else 20))

/-- Whether a brief filed on `day`, in the hour `hour`, keeps a time limit that expires on `expiry`.
    [L:2000:1 art. 135] «podrá efectuarse hasta las quince horas del día hábil siguiente al del vencimiento del plazo»
    [L:2000:1 art. 136] «Transcurrido el plazo o pasado el término señalado para la realización de un acto procesal de parte se producirá la preclusión
    y se perderá la oportunidad de realizar el acto de que se trate.» -/
def filedInTime (p : Place) (urgent : Bool) (expiry day : Date) (hour : Nat) : Bool :=
  decide (day < graceDay p urgent expiry) ||
    (decide (day.toEpochDays = (graceDay p urgent expiry).toEpochDays) && decide (hour < 15))

/-- The hour matters on the day of grace only. -/
theorem hour_matters_only_on_grace_day (p : Place) (u : Bool) (e d : Date) (h₁ h₂ : Nat)
    (h : d.toEpochDays ≠ (graceDay p u e).toEpochDays) : filedInTime p u e d h₁ = filedInTime p u e d h₂ := by
  simp [filedInTime, h]

/-- Twenty days from a notice of Friday 3 July 2026 end on Friday 31 July; the brief can be filed until 15 h of Tuesday 1 September. -/
theorem summer_filing :
    courtDaysExpiry .plain false ⟨2026, 7, 3⟩ 20 = ⟨2026, 7, 31⟩ ∧
    graceDay .plain false ⟨2026, 7, 31⟩ = ⟨2026, 9, 1⟩ ∧
    filedInTime .plain false ⟨2026, 7, 31⟩ ⟨2026, 9, 1⟩ 14 = true ∧
    filedInTime .plain false ⟨2026, 7, 31⟩ ⟨2026, 9, 1⟩ 15 = false := by decide

/-- Grounds for stopping a time limit. -/
inductive Interruption where
  | agreementOfParties
  | forceMajeure (daysItLasted : Nat)
  /-- Birth, grave illness, death of a relative and the like on the side of the lawyer or *procurador*. -/
  | eventOfProfessional
  deriving DecidableEq, Repr

/-- Working days for which a time limit stands still. The parties cannot make it longer; what they can ask for is a stay
    of the whole proceedings. [L:2000:1 art. 19] «siempre que no perjudique al interés general o a tercero y que el plazo de la suspensión no supere
    los sesenta días»
    [L:2000:1 art. 134] «Los plazos establecidos en esta Ley son improrrogables.» «Podrán, no obstante, interrumpirse los plazos y demorarse los
    términos en caso de fuerza mayor que impida cumplirlos» «También podrán interrumpirse los plazos y demorarse los términos durante un plazo de tres
    días hábiles» -/
def daysStopped : Interruption → Nat
  | .agreementOfParties => 0
  | .forceMajeure n => n
  | .eventOfProfessional => 3

/-- Two time limits in a row need one notice only.
    [L:2000:1 art. 133] «Los plazos comenzarán a correr desde el día siguiente a aquel en que se hubiere efectuado el acto de comunicación»
    «No obstante, cuando la Ley señale un plazo que comience a correr desde la finalización de otro, aquél se computará, sin necesidad de nueva
    notificación, desde el día siguiente al del vencimiento de éste.» -/
def consecutive (p : Place) (notified : Date) (first second : Nat) : Date :=
  courtDaysExpiry p false (courtDaysExpiry p false notified first) second

end SpanishLaw.Public.CivilProcedure
