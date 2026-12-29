import SpanishLaw.Civil.Repurchase
import SpanishLaw.Core.Sources

/-!
# Co-ownership (*comunidad de bienes*)

Shares, use, costs, administration, changes, and the ways out: division, sale of the whole, giving up the share. The right of co-owners and neighbours
to take a sale over is
in `Civil/Repurchase.lean`; here only the further right of neighbours with a priority farm.
Buildings divided into flats are in `Civil/Condominium.lean`.

COVERS CC 392-395
COVERS CC 397-406
COVERS L:1995:19 23-27
LEFT OUT CC 402: arbitrators who divide form parts in proportion
LEFT OUT L:1995:19 23, 26: what a minimum farming unit is and who fixes it; statements in the register
LEFT OUT L:1995:19 25: conditions on the building licence for land taken out of farming
-/

namespace SpanishLaw.Civil.CoOwnership

open SpanishLaw.Core
open SpanishLaw.Civil (Repurchase.inTime Repurchase.preferred)

/-- Rules of the title give way to the contract and to special rules, and regional civil law may answer instead.
    [CC art. 392] «Hay comunidad cuando la propiedad de una cosa o un derecho pertenece pro indiviso a varias personas. A falta de contratos, o de
    disposiciones especiales, se regirá la comunidad por las prescripciones de este título.» -/
def codeAnswer {α : Type} (l : CivilLaw) (contract : Option α) (code : α) : Option α := if contract.isSome then contract else l.answer code

/-! ## Shares, use, costs -/

/-- Share of one co-owner in fruits and costs, in ten-thousandths. [CC art. 393] «El concurso de los partícipes, tanto en los beneficios como en las
    cargas, será proporcional a sus respectivas cuotas. Se presumirán iguales, mientras no se pruebe lo contrario, las porciones correspondientes a
    los partícipes en la comunidad.» -/
def shareBps (owners : Nat) (proved : Option BasisPoints) : BasisPoints := proved.getD (10000 / owners)

/-- That share of an amount, rounded down to a cent. Equal shares are divided out exactly, not by way of ten-thousandths. -/
def partOf (amount : NatCents) (owners : Nat) (proved : Option BasisPoints) : NatCents :=
  match proved with
  | some b => applyBpsFloor amount b
  | none => amount / owners

/-- Use by one co-owner. [CC art. 394] «Cada partícipe podrá servirse de las cosas comunes, siempre que disponga de ellas conforme a su destino y de
    manera que no perjudique el interés de la comunidad, ni impida a los copartícipes utilizarlas según su derecho.» -/
def useAllowed (asIntended harmsCommunity keepsOthersOut : Bool) : Bool := asIntended && !harmsCommunity && !keepsOthersOut

/-- What a co-owner owes for keeping the thing; giving up the share frees from it.
    [CC art. 395] «Todo copropietario tendrá derecho para obligar a los partícipes a contribuir a los gastos de conservación de la cosa o derecho
    común. Sólo podrá eximirse de esta obligación el que renuncie a la parte que le pertenece en el dominio.» -/
def conservationShare (cost : NatCents) (owners : Nat) (proved : Option BasisPoints) (renounced : Bool) : NatCents := if renounced then 0 else partOf cost owners proved

/-- Not using the thing does not free from its costs; only giving up the share does. -/
theorem three_equal_owners : conservationShare (euros 3000) 3 none false = euros 1000 ∧ conservationShare (euros 3000) 3 none true = 0 := by decide

/-! ## Decisions -/

/-- What the co-owners decide on, and who must agree. -/
inductive Act where
  /-- Day-to-day administration and better enjoyment. -/
  | administration
  /-- Alteration of the thing, however useful. -/
  | alteration
  /-- Servitude on the common land. -/
  | servitude
  /-- Sale, gift or mortgage of one's own share. -/
  | ownShare
  deriving DecidableEq, Repr

/-- Whether the act binds. Shares in ten-thousandths; `favour`: shares in favour, the actor included. For a share in personal rights it may be
    otherwise.
    [CC art. 398] «Para la administración y mejor disfrute de la cosa común serán obligatorios los acuerdos de la mayoría de los partícipes. No habrá
    mayoría sino cuando el acuerdo esté tomado por los partícipes que representen la mayor cantidad de los intereses que constituyan el objeto de la
    comunidad.»
    [CC art. 397] «Ninguno de los condueños podrá, sin consentimiento de los demás, hacer alteraciones en la cosa común, aunque de ellas pudieran
    resultar ventajas para todos.»
    [CC art. 597] «Para imponer una servidumbre sobre un fundo indiviso se necesita el consentimiento de todos los copropietarios. La concesión hecha
    solamente por algunos quedará en suspenso hasta tanto que la otorgue el último de todos los partícipes o comuneros. Pero la concesión hecha por
    uno de los copropietarios separadamente de los otros obliga al concedente y a sus sucesores, aunque lo sean a título particular, a no impedir el
    ejercicio del derecho concedido.»
    [CC art. 399] «Todo condueño tendrá la plena propiedad de su parte y la de los frutos y utilidades que le correspondan, pudiendo en su
    consecuencia enajenarla, cederla o hipotecarla, y aun sustituir otro en su aprovechamiento, salvo si se tratare de derechos personales.» -/
def Act.binds (a : Act) (favour : BasisPoints) : Bool :=
  match a with
  | .administration => decide (10000 < 2 * favour)
  | .alteration | .servitude => decide (10000 ≤ favour)
  | .ownShare => true

/-- The majority is counted by shares, not by heads: one owner with 51 per cent decides alone, and with two halves nobody does. Then the judge
    decides:
    [CC art. 398] «Si no resultare mayoría, o el acuerdo de ésta fuere gravemente perjudicial a los interesados en la cosa común, el Juez proveerá, a
    instancia de parte, lo que corresponda, incluso nombrar un administrador.» -/
theorem majority_by_shares : Act.administration.binds 5100 = true ∧ Act.administration.binds 5000 = false ∧ Act.alteration.binds 9999 = false := by decide

/-- Whether the judge can be asked. -/
def judgeMayDecide (favour : BasisPoints) (gravelyHarmful : Finding) : Option Bool :=
  if Act.administration.binds favour then gravelyHarmful.decide true false else some true

/-- What a buyer or mortgagee of one share holds after the division; `parts`: what each co-owner got.
    [CC art. 399] «Pero el efecto de la enajenación o de la hipoteca con relación a los condueños estará limitado a la porción que se adjudique en la
    división al cesar la comunidad.» -/
def mortgageCovers (parts : List NatCents) (debtor : Nat) : NatCents := parts.getD debtor 0

/-! ## Way out -/

/-- Pact not to divide. [CC art. 400] «Esto no obstante, será válido el pacto de conservar la cosa indivisa por tiempo determinado, que no exceda de diez años. Este
    plazo podrá prorrogarse por nueva convención.» For a longer pact the article does not say whether it is void as a whole or good for ten years. -/
def pactUntil (signed : Date) (years : Nat) : Option Date := if years ≤ 10 then some (signed.addYears years) else none

theorem no_pact_beyond_ten_years (d e : Date) (h : Real d) (n : Nat) (k : pactUntil d n = some e) : e ≤ d.addYears 10 := by
  unfold pactUntil at k
  split at k
  · injection k with k; subst k; exact addMonths_mono d h (by omega)
  · cases k

/-- What the thing is, as far as division goes. -/
inductive Thing where
  | divisible
  /-- Division would make it useless for its purpose. -/
  | uselessIfDivided
  /-- A building that can be divided into flats with common parts. -/
  | buildingForFlats
  | essentiallyIndivisible
  | companionAnimal
  /-- Farm land; `partsBigEnough`: no part is below the minimum farming unit, or an exception applies. -/
  | farmLand (partsBigEnough : Bool)
  deriving DecidableEq, Repr

/-- What a co-owner who wants to leave can get against the will of the others. -/
inductive Outcome where
  | mustWait
  | parts
  | flats
  | saleAndPriceShared
  | judgeDecidesOnAnimal
  deriving DecidableEq, Repr

/-- [CC art. 400] «Ningún copropietario estará obligado a permanecer en la comunidad. Cada uno de ellos podrá pedir en cualquier tiempo que se divida
    la cosa común.»
    [CC art. 401] «los copropietarios no podrán exigir la división de la cosa común cuando de hacerla resulte inservible para el uso a que se destina.
    Si se tratare de un edificio cuyas características lo permitan, a solicitud de cualquiera de los comuneros, la división podrá realizarse mediante
    la adjudicación de pisos o locales independientes, con sus elementos comunes anejos»
    [CC art. 404] «Cuando la cosa fuere esencialmente indivisible, y los condueños no convinieren en que se adjudique a uno de ellos indemnizando a
    los demás, se venderá y repartirá su precio. En caso de animales de compañía, la división no podrá realizarse mediante su venta, salvo acuerdo
    unánime de todos los condueños. A falta de acuerdo unánime entre los condueños, la autoridad judicial decidirá el destino del animal, teniendo en
    cuenta el interés de los condueños y el bienestar del animal»
    [CC art. 1062] «Pero bastará que uno solo de los herederos pida su venta en pública subasta, y con admisión de licitadores extraños, para que así
    se haga.»
    [CC art. 406] «Serán aplicables a la división entre los partícipes en la comunidad las reglas concernientes a la división de la herencia.»
    [L:1995:19 art. 24] «La división o segregación de una finca rústica sólo será válida cuando no dé lugar a parcelas de extensión inferior a la
    unidad mínima de cultivo.» «aplicando las reglas contenidas en el Código Civil sobre las cosas indivisibles por naturaleza o por ley» Reading
    adopted: a thing that division would make useless is treated as indivisible, and sold. -/
def outcome (t : Thing) (pactRunning : Bool) : Outcome :=
  if pactRunning then .mustWait else match t with
  | .divisible | .farmLand true => .parts
  | .buildingForFlats => .flats
  | .uselessIfDivided | .essentiallyIndivisible | .farmLand false => .saleAndPriceShared
  | .companionAnimal => .judgeDecidesOnAnimal

/-- Without a pact nobody is held in the community, on that reading. -/
theorem nobody_is_held (t : Thing) : outcome t false ≠ .mustWait := by cases t with
  | farmLand b => cases b <;> decide
  | _ => decide

/-- FINDING: by the letter a co-owner can be held for ever. Art. 401 denies the division of a thing that it would make useless, and the sale of art.
    404 is only for what is *essentially indivisible*. A thing that can be cut but would be useless afterwards falls between the two: neither division
    nor sale, against art. 400, which holds nobody in the community. -/
def literalOutcome (t : Thing) : Outcome := if t = .uselessIfDivided then .mustWait else outcome t false

theorem letter_holds_the_co_owner : literalOutcome .uselessIfDivided = .mustWait ∧ outcome .uselessIfDivided false = .saleAndPriceShared := by decide

/-- The claim to divide never lapses. [CC art. 1965] «No prescribe entre coherederos, condueños o propietarios de fincas colindantes la acción para
    pedir la partición de la herencia, la división de la cosa común o el deslinde de las propiedades contiguas.» -/
def divisionClaimBarredAfter : Option Date := none

/-- A division of land that is too small binds nobody, not even the parties. [L:1995:19 art. 24] «Serán nulos y no producirán efecto entre las partes
    ni con relación a tercero, los actos o negocios jurídicos, sean o no de origen voluntario, por cuya virtud se produzca la división de dichas
    fincas»
    [L:1995:19 art. 25] «No obstante lo dispuesto en el artículo anterior, se permite la división o segregación en los siguientes supuestos: a) Si se
    trata de cualquier clase de disposición en favor de propietarios de fincas colindantes, siempre que como consecuencia de la división o
    segregación, tanto la finca que se divide o segrega como la colindante, no resulte de extensión inferior a la unidad mínima de cultivo. b) Si la
    porción segregada se destina de modo efectivo, dentro del año siguiente a cualquier tipo de edificación o construcción permanente, a fines
    industriales o a otros de carácter no agrario» «c) Si es consecuencia del ejercicio del derecho de acceso a la propiedad establecido en la
    legislación especial de arrendamientos rústicos. d) Si se produce por causa de expropiación forzosa» Areas in square metres; `unit` is fixed by
    the region. -/
structure FarmDivision where
  parts : List Nat
  unit : Nat
  toNeighbourAndBothBigEnough : Bool
  builtWithinAYearUnderLicence : Bool
  accessOfTenantOrExpropriation : Bool
  deriving DecidableEq, Repr

def FarmDivision.valid (d : FarmDivision) : Bool :=
  d.parts.all (fun a => decide (d.unit ≤ a)) || d.toNeighbourAndBothBigEnough || d.builtWithinAYearUnderLicence || d.accessOfTenantOrExpropriation

theorem farm_division_examples :
    (⟨[30000, 25000], 25000, false, false, false⟩ : FarmDivision).valid = true ∧ (⟨[30000, 24999], 25000, false, false, false⟩ : FarmDivision).valid = false := by decide

/-! ## Third parties -/

/-- When a creditor or buyer of a share can attack the division. [CC art. 403] «Los acreedores o cesionarios de los partícipes podrán concurrir a la
    división de la cosa común y oponerse a la que se verifique sin su concurso. Pero no podrán impugnar la división consumada, excepto en caso de
    fraude, o en el de haberse verificado no obstante la oposición formalmente interpuesta para impedirla, y salvo siempre los derechos del deudor o
    del cedente para sostener su validez.» -/
def creditorMayAttack (done fraud opposedInForm : Bool) : Bool := !done || fraud || opposedInForm

/-- The creditor who kept silent has lost: only fraud helps him. -/
theorem silent_creditor : creditorMayAttack true false false = false := rfl

/-- Rights of third parties survive the division whole. [CC art. 405] «La división de una cosa común no perjudicará a tercero, el cual conservará los
    derechos de hipoteca, servidumbre u otros derechos reales que le pertenecieren antes de hacer la partición. Conservarán igualmente su fuerza, no
    obstante la división, los derechos personales que pertenezcan a un tercero contra la comunidad.» -/
def thirdPartyRightSurvives (createdBeforeDivision : Bool) : Bool := createdBeforeDivision

/-! ## Neighbours with a priority farm -/

/-- The further right to take over the sale of a small farm. [L:1995:19 art. 27] «Tendrán el derecho de retracto los propietarios de fincas
    colindantes que sean titulares de explotaciones prioritarias, cuando se trate de la venta de una finca rústica de superficie inferior al doble de
    la unidad mínima de cultivo.» -/
def priorityFarmMayClaim (ownerOfPriorityFarm : Bool) (soldArea unit : Nat) : Bool := ownerOfPriorityFarm && decide (soldArea < 2 * unit)

/-- Last day to claim. [L:1995:19 art. 27] «El plazo para ejercitar este derecho de retracto será el de un año contado desde la inscripción en el
    Registro de la Propiedad, salvo que antes se notifique fehacientemente a los propietarios de las fincas colindantes la venta de la finca, en cuyo
    caso el plazo será de sesenta días contados desde la notificación.» `notified` counts only within the year. -/
def priorityClaimEnds (registered notified : Option Date) : Option Date :=
  match registered, notified with
  | some r, some n => if n ≤ civilExpiry r (.years 1) then some (civilExpiry n (.days 60)) else some (civilExpiry r (.years 1))
  | some r, none => some (civilExpiry r (.years 1))
  | none, some n => some (civilExpiry n (.days 60))
  | none, none => none

/-- The two rights of a neighbour differ widely: nine days under the code, a year under the act on farms. On the hundredth day after registration only
    the priority farm is in time. -/
theorem nine_days_or_a_year :
    Repurchase.inTime (some ⟨2026, 1, 10⟩) none ⟨2026, 4, 20⟩ = false ∧ priorityClaimEnds (some ⟨2026, 1, 10⟩) none = some ⟨2027, 1, 10⟩ := by decide

/-- FINDING: a late notice lengthens the time that it should shorten. Told on the last day of the year after registration, the neighbour has sixty days
    more. It rests on reading *antes* as before the end of the year. -/
theorem late_notice_lengthens : priorityClaimEnds (some ⟨2026, 1, 10⟩) (some ⟨2027, 1, 9⟩) = some ⟨2027, 3, 10⟩ := by decide

/-- A neighbour who claims: own area and the area of the farm sold. -/
def reachesUnit (own sold unit : Nat) : Bool := decide (unit ≤ own + sold)

/-- Which of two neighbours is preferred. [L:1995:19 art. 27] «será preferido el dueño de la finca que con la adquisición iguale o supere la extensión
    de la unidad mínima de cultivo. Si más de un colindante cumple esta condición tendrá preferencia el dueño de la finca de menor extensión.» «Cuando
    ninguna de las fincas colindantes iguale o supere, como consecuencia de la adquisición, la unidad mínima de cultivo, será preferido el dueño de la
    finca de mayor extensión.» -/
def priorityPreferred (a b sold unit : Nat) : Bool :=
  match reachesUnit a sold unit, reachesUnit b sold unit with
  | true, false => true
  | false, true => false
  | true, true => decide (a < b)
  | false, false => decide (b < a)

/-- Of two different farms exactly one is preferred. -/
theorem one_is_preferred (a b s u : Nat) (h : a ≠ b) : priorityPreferred a b s u = !priorityPreferred b a s u := by
  unfold priorityPreferred
  have x : decide (a < b) = !decide (b < a) := by by_cases k : a < b <;> simp [k] <;> omega
  have y : decide (b < a) = !decide (a < b) := by rw [x, Bool.not_not]
  cases reachesUnit a s u <;> cases reachesUnit b s u <;> simp only [Bool.not_true, Bool.not_false] <;> assumption

/-- The code and the act on farms can choose different neighbours for the same sale: the smaller plot under the code, the larger under the act if
    neither reaches the unit. -/
theorem code_and_act_choose_differently :
    Repurchase.preferred ⟨3000, 1⟩ ⟨9000, 2⟩ ∧ priorityPreferred 3000 9000 5000 25000 = false := by decide

/-- No sale for six years after. [L:1995:19 art. 27] «no podrá enajenar la finca retraída durante el plazo de seis años, a contar desde su
    adquisición» -/
def resaleFrom (acquired : Date) : Date := acquired.addYears 6

end SpanishLaw.Civil.CoOwnership
