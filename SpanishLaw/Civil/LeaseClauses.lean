import SpanishLaw.Civil.DwellingRent

/-!
# Clauses in a lease of a dwelling: which ones the act strikes out, which it allows, on what it is silent

The usual clauses one by one, with animals in the home; the rules that apply to a sublease; how the extensions and the notices follow one another; works, and what becomes of them at the end; notices by
electronic mail. For leases signed from 8 October 2026 on (`DwellingLeases.wordingOn`); where older ones differ, the functions with the dates are in `Civil/DwellingLeases.lean` and `Civil/DwellingRent.lean`.

COVERS L:1994:29 4, 6, 8, 9-11, 17, 20-24, 36
COVERS CC 1563, 1564, 1573, 487
LEFT OUT L:1994:29 4: arbitration and mediation, which the parties may agree on
LEFT OUT L:1994:29 8, 9, 10, 11, 17, 20, 21, 22, 24, 36: exceptions and amounts, which are in `Civil/DwellingLeases.lean` and `Civil/DwellingRent.lean`
LEFT OUT L:1994:29 7, 9-bis, 21-bis: temporary dwellings, see `Civil/DwellingLeases.lean`; the table of clauses is for the habitual dwelling
LEFT OUT L:1994:29 23: that the landlord may also end the lease for works without consent, see `DwellingLeases.TenantBreach`
LEFT OUT L:1994:29 25: how the right to buy first is used, and its rank, see `Civil/DwellingRent.lean`
LEFT OUT CC 1124: rights of third persons who acquired in the meantime
LEFT OUT RDLEG:2007:1 80-91: the test of unfairness, if the landlord is a trader and the clauses were not negotiated
-/

namespace SpanishLaw.Civil.LeaseClauses

open SpanishLaw.Core
open SpanishLaw.Civil.DwellingLeases (Landlord)

/-! ## The clauses -/

inductive Verdict where
  /-- Struck out: the lease goes on without it. -/
  | void
  /-- The act itself lets the parties agree on it. -/
  | allowedByTheAct
  /-- The act has no rule on it: the agreement decides, within the limits of any contract. -/
  | leftToAgreement
  deriving DecidableEq, Repr

inductive Clause where
  /-- No animals, or none without permission. -/
  | noAnimals
  /-- The lease ends for good after a term below five (seven) years. -/
  | endsBeforeMinimum
  /-- The tenant stays in for a year at least before he can withdraw. -/
  | noWithdrawalInFirstYear
  /-- The tenant pays for withdrawing after six months. -/
  | payForWithdrawal
  /-- Two rents or more in advance. -/
  | rentInAdvance
  /-- The rent follows the index each year. -/
  | yearlyUpdate
  /-- The tenant pays for a policy against unpaid rent. -/
  | rentInsurance
  /-- The tenant pays the agent or the drafting of the contract. -/
  | agencyFee
  /-- The tenant pays for all repairs. -/
  | allRepairs
  /-- In writing, with the yearly amount, in a building under horizontal property: the tenant pays the costs of the community. -/
  | communityCosts
  /-- The same in a building that is not under horizontal property. -/
  | communityCostsWithoutHorizontalProperty
  /-- In a stressed market area: costs of the community, services or other charges that the lease before did not put on the tenant (`DwellingRent`). -/
  | newChargesInStressedArea
  /-- The tenant pays the tax on the property. -/
  | propertyTax
  /-- The tenant renounces the right to buy first. -/
  | noPreemption
  /-- No sublease at all. -/
  | noSublease
  /-- Works in place of rent for some time. -/
  | worksForRent
  /-- A guarantee of up to two rents besides the deposit. -/
  | furtherGuarantee
  /-- No deposit at all; the tenant is not one of the public bodies that art. 36.6 frees. -/
  | noDeposit
  /-- The tenant leaves the works in the home without pay. -/
  | worksStayWithoutPay
  deriving DecidableEq, Repr

/-- The rule for all: [L:1994:29 art. 6] «Son nulas, y se tendrán por no puestas, las estipulaciones que modifiquen en perjuicio del arrendatario o subarrendatario las normas del presente Título, salvo los casos en que la propia norma expresamente lo autorice.»
    [L:1994:29 art. 4] «los arrendamientos de vivienda previstos en el artículo 2 se regirán por los pactos, cláusulas y condiciones determinadas por la voluntad de las partes, en el marco de lo establecido en el título II de la presente ley y, supletoriamente, por lo dispuesto en el Código Civil»
    Limits of what is left to agreement: [CC art. 1255] «siempre que no sean contrarios a las leyes, a la moral ni al orden público»
    One by one: [L:1994:29 art. 9] «este se prorrogará obligatoriamente por plazos anuales» [L:1994:29 art. 11] «una vez que hayan transcurrido al menos seis meses» «no generará derecho de indemnización en favor del arrendador»
    [L:1994:29 art. 17] «En ningún caso podrá el arrendador exigir el pago anticipado de más de una mensualidad de renta.» «podrá acordarse libremente por las partes que, durante un plazo determinado, la obligación del pago de la renta pueda reemplazarse total o parcialmente por el compromiso del arrendatario de reformar o rehabilitar el inmueble»
    [L:1994:29 art. 18] «En defecto de pacto expreso, no se aplicará actualización de rentas a los contratos.» [L:1994:29 art. 36] «En ningún caso podrá exigirse al arrendatario la contratación de seguros de impago de renta u otras coberturas análogas.» «Las partes podrán pactar una garantía» «será obligatoria la exigencia y prestación de fianza»; the deposit is in title IV, which art. 6 does not name but [L:1994:29 art. 4] «se someterán de forma imperativa a lo dispuesto en los títulos I y IV de la misma»
    [L:1994:29 art. 17] «En ningún caso podrán fijarse nuevas condiciones contractuales que supongan la repercusión al arrendatario de cuotas, gastos generales, servicios, impuestos, tasas, cánones, contribuciones especiales u otros conceptos análogos que no estuviesen recogidas en el contrato anterior.» [L:1994:29 art. 20] «En edificios que no se encuentren en régimen de propiedad horizontal, no se podrán imputar los gastos de comunidad a la parte arrendataria.»
    A yearly update is allowed as such; how far it may go is in `Civil/DwellingRent.lean`.
    [L:1994:29 art. 20] «Los gastos de gestión inmobiliaria y de formalización del contrato no podrán ser repercutidos al arrendatario, ni directa ni indirectamente, bajo ningún concepto o denominación.» «Las partes podrán pactar que los gastos generales» «sean a cargo del arrendatario. En ningún caso podrán imponerse los tributos asociados a la vivienda a la parte arrendataria, excepto en los supuestos en los que dicha parte tenga la condición de obligado tributario.»
    [L:1994:29 art. 21] «El arrendador está obligado a realizar, sin derecho a elevar por ello la renta, todas las reparaciones» [L:1994:29 art. 25] «Las partes no podrán pactar la renuncia del arrendatario al derecho de adquisición preferente.»
    [L:1994:29 art. 8] «previo consentimiento escrito del arrendador»: a clause against subleases only refuses that consent beforehand. [L:1994:29 art. 23] «sin que éste pueda reclamar indemnización alguna» -/
def Clause.verdict : Clause → Verdict
  | .noAnimals => .leftToAgreement
  | .endsBeforeMinimum | .noWithdrawalInFirstYear | .payForWithdrawal | .rentInAdvance | .rentInsurance | .agencyFee | .allRepairs | .propertyTax | .noPreemption | .noDeposit
  | .communityCostsWithoutHorizontalProperty | .newChargesInStressedArea => .void
  | .yearlyUpdate | .communityCosts | .noSublease | .worksForRent | .furtherGuarantee | .worksStayWithoutPay => .allowedByTheAct

/-- Of the nineteen usual clauses the act has nothing to say on one only, that on animals. -/
theorem only_animals_unregulated (c : Clause) : c.verdict = .leftToAgreement ↔ c = .noAnimals := by cases c <;> decide

/-- What falls does not take the lease with it: every void clause leaves the contract as if it were not written. [L:1994:29 art. 6] «se tendrán por no puestas» -/
def inForce (agreed : List Clause) : List Clause := agreed.filter (·.verdict ≠ .void)

theorem usual_contract : inForce [.noAnimals, .rentInAdvance, .agencyFee, .yearlyUpdate, .payForWithdrawal, .furtherGuarantee] = [.noAnimals, .yearlyUpdate, .furtherGuarantee] := by decide

/-! ## Animals -/

/-- What the contract says on animals. -/
inductive OnAnimals where
  | silent | allowed | withPermission (granted : Bool) | forbidden
  deriving DecidableEq, Repr

/-- Whether the tenant may keep one as far as the lease goes. THE ACT IS SILENT. Reading adopted: so is the tenant's duty, and without a clause he may, as long as he uses the home with care:
    [CC art. 1555] «A usar de la cosa arrendada como un diligente padre de familia, destinándola al uso pactado» Statutes of the community of owners and municipal rules are apart. -/
def OnAnimals.mayKeep : OnAnimals → Bool
  | .silent | .allowed => true
  | .withPermission g => g
  | .forbidden => false

/-- Way open to the landlord on account of an animal. -/
inductive Way where
  | none
  /-- Performance, or the end of the lease decided by the court under art. 1124 of the Civil Code. -/
  | generalRule
  /-- End outright, under art. 27.2 e). -/
  | outright
  deriving DecidableEq, Repr

/-- An animal against the clause is a breach like any other: [L:1994:29 art. 27] «El incumplimiento por cualquiera de las partes de las obligaciones resultantes del contrato dará derecho a la parte que hubiere cumplido las suyas a exigir el cumplimiento de la obligación o a promover la resolución del contrato de acuerdo con lo dispuesto en el artículo 1.124 del Código Civil.»
    The court may give time instead: [CC art. 1124] «a no haber causas justificadas que le autoricen para señalar plazo» Whatever the clause: [L:1994:29 art. 27] «Cuando en la vivienda tengan lugar actividades molestas, insalubres, nocivas, peligrosas o ilícitas.» `nuisance`: the court finds that. -/
def OnAnimals.way (o : OnAnimals) (keepsOne : Bool) (nuisance : Finding) : Option Way :=
  if !keepsOne then some .none else nuisance.decide .outright (if o.mayKeep then .none else .generalRule)

/-- The clause is worth less than it seems: a quiet dog kept against it is no ground to end the lease outright, a dog that is a nuisance is one even where the contract allows dogs. -/
theorem clause_does_not_decide : OnAnimals.forbidden.way true .denied = some .generalRule ∧ OnAnimals.allowed.way true .established = some .outright ∧ OnAnimals.silent.way true .denied = some .none := by decide

/-- Damage by the animal is damage by the tenant: reading adopted, the act names only the persons of his house. [CC art. 1563] «El arrendatario es responsable del deterioro o pérdida que tuviere la cosa arrendada, a no ser que pruebe haberse ocasionado sin culpa suya.» Permission to keep it changes nothing.
    [CC art. 1564] «El arrendatario es responsable del deterioro causado por las personas de su casa.» -/
def tenantPaysDamage (provesNoFault _animalAllowed : Bool) : Bool := !provesNoFault

/-! ## Sublease and assignment -/

/-- Law of a sublease, by the use to which the subtenant puts his part. -/
inductive SubleaseLaw where
  /-- Title II: minimum duration, withdrawal, void clauses, for the subtenant too. -/
  | dwellingTitle
  | agreement
  deriving DecidableEq, Repr

/-- [L:1994:29 art. 8] «El subarriendo se regirá por lo dispuesto en el presente Título para el arrendamiento cuando la parte de la finca subarrendada se destine por el subarrendatario a la finalidad indicada en el artículo 2.1. De no darse esta condición, se regirá por lo pactado entre las partes.» -/
def subleaseLaw : DwellingLeases.Purpose → SubleaseLaw
  | .habitualDwelling => .dwellingTitle
  | _ => .agreement

/-- FINDING: the reform of 2026 put the lease for a temporary dwelling under title II, but left art. 8 pointing at art. 2.1, the habitual dwelling, only. A room let by the owner to a student away from home is under the new rules, the same room sublet to him by the tenant is under what they agree. -/
theorem temporary_sublease_outside (d : Date) (h : DwellingLeases.wordingOn d = .of2026) (s : ¬ d < DwellingLeases.reform2026) :
    DwellingLeases.regime none ⟨.temporaryDwelling, false, none, d, 270, false, true, .established, .denied, 1⟩ = some .temporary ∧ subleaseLaw .temporaryDwelling = .agreement := by
  refine ⟨?_, rfl⟩
  simp [DwellingLeases.regime, h, s, DwellingLeases.staysTemporary]

/-- The subtenant with a dwelling title of his own still falls with the lease above him: his five years are worth what is left of it. [L:1994:29 art. 8] «El derecho del subarrendatario se extinguirá, en todo caso, cuando lo haga el del arrendatario que subarrendó.» -/
theorem sublease_never_outlives (lease sub : Date) : DwellingLeases.subleaseEnds lease sub ≤ lease := by
  unfold DwellingLeases.subleaseEnds; exact Date.min_le_left _ _

/-- After an assignment with written consent the new tenant alone is in the lease, with the time already run. [L:1994:29 art. 8] «En caso de cesión, el cesionario se subrogará en la posición del cedente frente al arrendador.» Without it, `DwellingLeases.TenantBreach`. -/
def tenantAfterAssignment {α : Type} (writtenConsent : Bool) (old new : α) : α := if writtenConsent then new else old

/-! ## Extensions and notices one after the other -/

/-- A lease of a habitual dwelling at the end of its minimum duration. -/
structure Course where
  start : Date
  landlord : Landlord
  agreedMonths : Option Nat
  /-- Day on which the notice of not renewing reached the other. -/
  landlordNotice : Option Date
  tenantNotice : Option Date
  deriving DecidableEq, Repr

/-- End of what the landlord must bear, unless he comes to need the home himself after the first year and the contract said so (`DwellingLeases.Need.mayRecover`). -/
def Course.minimumEnds (c : Course) : Date := c.start.addMonths (DwellingLeases.securedMonths c.landlord c.agreedMonths)

/-- End of the lease if nobody does more: the end of the minimum if one of them gave notice in time, else three years later. The tenant can leave earlier (`DwellingLeases.mayWithdraw`, `tenantLeavesExtension`), and can ask for the extraordinary extensions (`DwellingLeases.Ending.extension`).
    [L:1994:29 art. 10] «al menos con cuatro meses de antelación a aquella fecha en el caso del arrendador y al menos con dos meses de antelación en el caso del arrendatario, su voluntad de no renovarlo, el contrato se prorrogará obligatoriamente por plazos anuales hasta un máximo de tres años más» -/
def Course.ends (c : Course) : Date :=
  let e := c.minimumEnds
  let stops (p : DwellingLeases.Party) (n : Option Date) : Bool := match n with | some d => decide (DwellingLeases.stopsRenewal p d e) | none => false
  if stops .landlord c.landlordNotice || stops .tenant c.tenantNotice then e else e.addYears 3

/-- A lease of 1 November 2026 for one year from a private landlord: five years. Notice of the landlord on 1 July 2031 ends it on 1 November 2031, notice a day later does nothing, and it can last until 2034. A notice after the first year does not end it then. -/
theorem course_examples :
    let c : Course := ⟨⟨2026, 11, 1⟩, .naturalPerson, some 12, none, none⟩
    c.minimumEnds = ⟨2031, 11, 1⟩ ∧ c.ends = ⟨2034, 11, 1⟩ ∧ { c with landlordNotice := some ⟨2031, 7, 1⟩ }.ends = ⟨2031, 11, 1⟩ ∧ { c with landlordNotice := some ⟨2031, 7, 2⟩ }.ends = ⟨2034, 11, 1⟩ ∧
    { c with landlordNotice := some ⟨2027, 6, 1⟩ }.ends = ⟨2031, 11, 1⟩ := by decide

/-- Electronic address for notices, if the contract names one. [L:1994:29 art. 4] «Las partes podrán señalar una dirección electrónica a los efectos de realizar las notificaciones previstas en esta ley, siempre que se garantice la autenticidad de la comunicación y de su contenido y quede constancia fehaciente de la remisión y recepción íntegras y del momento en que se hicieron.» -/
def electronicNoticeWorks (addressAgreed authentic provenSentAndReceived timeProven : Bool) : Bool := addressAgreed && authentic && provenSentAndReceived && timeProven

/-! ## Works and what becomes of them -/

/-- Works that the tenant has done. -/
inductive Works where
  /-- With the written consent that art. 23 wants. -/
  | consented
  | notConsented
  /-- They weaken the building or make the home less safe. -/
  | dangerous
  /-- Inside the home, told in writing, for a person with a disability or over seventy, and without touching the common parts or the stability and safety of the building. -/
  | forDisabilityOrAge
  deriving DecidableEq, Repr

/-- What the landlord can demand. -/
inductive Demand where
  | nothing
  /-- At the end: restore, or keep the works without paying; his choice. -/
  | restoreOrKeepAtEnd
  | restoreAtEnd
  | restoreAtOnce
  deriving DecidableEq, Repr

/-- [L:1994:29 art. 23] «podrá exigir, al concluir el contrato, que el arrendatario reponga las cosas al estado anterior o conservar la modificación efectuada, sin que éste pueda reclamar indemnización alguna» «el arrendador podrá exigir de inmediato del arrendatario la reposición de las cosas al estado anterior»
    [L:1994:29 art. 24] «El arrendatario estará obligado, al término del contrato, a reponer la vivienda al estado anterior, si así lo exige el arrendador.»
    For works with consent the act says nothing; the consent may set terms. Reading adopted: without terms nothing need be undone. -/
def Works.demand : Works → Demand
  | .consented => .nothing
  | .notConsented => .restoreOrKeepAtEnd
  | .dangerous => .restoreAtOnce
  | .forDisabilityOrAge => .restoreAtEnd

/-- Compensation of the tenant for useful improvements: none, not even with consent, if the contract does not promise it; what can be taken away without damage he may take. [CC art. 1573] «El arrendatario tendrá, respecto de las mejoras útiles y voluntarias, el mismo derecho que se concede al usufructuario.» [CC art. 487] «no tendrá por ello derecho a indemnización. Podrá, no obstante, retirar dichas mejoras, si fuere posible hacerlo sin detrimento de los bienes» -/
def improvementPaid (promised : Option NatCents) : NatCents := promised.getD 0
def mayTakeAway (separableWithoutDamage : Bool) : Bool := separableWithoutDamage

/-- Works of the landlord that the tenant must bear. -/
inductive LandlordWorks where | conservation | improvement
  deriving DecidableEq, Repr

/-- What the landlord owes for the part of the home lost. `rent`: the rent for the days of the works, not for the month (reading adopted: the reduction lasts as long as the loss). For improvements also the costs that the works force on the tenant. [L:1994:29 art. 21] «Si la obra durase más de veinte días, habrá de disminuirse la renta en proporción a la parte de la vivienda de la que el arrendatario se vea privado.» [L:1994:29 art. 22] «tendrá derecho a una reducción de la renta en proporción a la parte de la vivienda de la que se vea privado por causa de aquéllas, así como a la indemnización de los gastos que las obras le obliguen a efectuar» -/
def LandlordWorks.owedToTenant (w : LandlordWorks) (days : Nat) (rent : NatCents) (share : BasisPoints) (costs : NatCents) : NatCents :=
  match w with
  | .conservation => DwellingRent.rentReduction days rent share
  | .improvement => applyBpsFloor rent share + costs

/-- FINDING: a tenant who loses half of the home for twenty days, the rent for which is 700 euros, gets nothing if the works are repairs, and half of that rent and his costs if they are improvements. -/
theorem repairs_come_cheaper : LandlordWorks.conservation.owedToTenant 20 (euros 700) 5000 (euros 200) = 0 ∧ LandlordWorks.improvement.owedToTenant 20 (euros 700) 5000 (euros 200) = euros 550 := by decide

/-- For the same works improvements never cost the landlord less. -/
theorem improvement_owes_at_least (d : Nat) (r : NatCents) (s : BasisPoints) (c : NatCents) : LandlordWorks.conservation.owedToTenant d r s c ≤ LandlordWorks.improvement.owedToTenant d r s c := by
  simp only [LandlordWorks.owedToTenant, DwellingRent.rentReduction]
  split
  · exact Nat.le_add_right _ _
  · exact Nat.zero_le _

end SpanishLaw.Civil.LeaseClauses
