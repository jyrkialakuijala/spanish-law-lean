import SpanishLaw.Family.ForcedHeirship
import SpanishLaw.Family.WillProvisions

/-!
# Gifts

What a gift is and which rules govern it, form for movables and land, acceptance, what cannot be given, debts, return of the goods,
revocation for children, breach and ingratitude with their time limits, reduction, and gifts by reason of marriage.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 618-656, 1323, 1336-1343
LEFT OUT CC 625, 627, 631: who can accept, also for the unborn, and the duty of a representative to notify the acceptance
LEFT OUT CC 653: a claim against the heir of the donee when it was already pending
LEFT OUT CC 1337: the ordinary rules hold where the following articles do not change them
-/

namespace SpanishLaw.Family.Gifts

open SpanishLaw.Core
open SpanishLaw.Family.ForcedHeirship (cut nonneg)

/-! ## What governs a gift -/

/-- Why somebody gives.
    [CC art. 618] «La donación es un acto de liberalidad por el cual una persona dispone gratuitamente de una cosa en favor de otra, que la acepta.»
    [CC art. 619] «Es también donación la que se hace a una persona por sus méritos o por los servicios prestados al donante, siempre que no constituyan deudas
    exigibles, o aquella en que se impone al donatario un gravamen inferior al valor de lo donado.» -/
inductive Motive where
  | pure
  /-- For merits, or services that are no debt that could be claimed. -/
  | remuneratory
  /-- With a charge on the donee. -/
  | charged (charge : Nat)
  /-- To have effect by the death of the donor. -/
  | uponDeath
  deriving DecidableEq, Repr

inductive Rules where
  | gifts | wills | contracts
  deriving DecidableEq, Repr

/-- The rules for the liberality in an act of the value `value`. An act whose charge reaches the value is no gift.
    [CC art. 620] «Las donaciones que hayan de producir sus efectos por muerte del donante participan de la naturaleza de las disposiciones de última voluntad, y se
    regirán por las reglas establecidas en el capítulo de la sucesión testamentaria.»
    [CC art. 621] «Las donaciones que hayan de producir sus efectos entre vivos se regirán por las disposiciones generales de los contratos y obligaciones en todo lo que
    no se halle determinado en este título.» -/
def governedBy (m : Motive) (value : Nat) : Rules :=
  match m with
  | .pure | .remuneratory => .gifts
  | .charged c => if c < value then .gifts else .contracts
  | .uponDeath => .wills

/-- The part of the value that falls under the title on gifts.
    [CC art. 622] «Las donaciones con causa onerosa se regirán por las reglas de los contratos y las remuneratorias por las disposiciones del presente título en la parte
    que excedan del valor del gravamen impuesto.» Reading adopted: the last words are for the charged gifts too, of which alone art. 619 says that they have a
    charge. The letter leads elsewhere (`underGiftRulesByLetter`); `underGiftRulesIfClear` answers only where the two agree. -/
def underGiftRules (m : Motive) (value : Nat) : Nat :=
  match m with
  | .pure | .remuneratory => value
  | .charged c => value - c
  | .uponDeath => 0

/-- What art. 622 says by its letter: the gift with a charge goes wholly to the rules on contracts, and the remuneratory one is split by a charge that it does
    not have by art. 619. -/
def underGiftRulesByLetter (m : Motive) (value : Nat) : Nat :=
  match m with
  | .charged _ | .uponDeath => 0
  | .pure | .remuneratory => value

/-- FINDING: artt. 619 and 622 do not fit. Art. 619 makes a gift of what is given with a charge lower than its value; by the letter of art. 622 no part of it follows the
    rules on gifts, and the words on the excess over the charge stand beside the remuneratory gift, which has no charge. A flat worth 200 000 given with a charge
    of 20 000 is a gift of 180 000 in one reading and none in the other, form included. -/
theorem charged_gift_two_readings :
    governedBy (.charged 20000) 200000 = .gifts ∧ underGiftRules (.charged 20000) 200000 = 180000 ∧ underGiftRulesByLetter (.charged 20000) 200000 = 0 := by
  decide

/-- The part of the value under the title on gifts where both readings of art. 622 agree; `none` where they part, which is so for every gift with a charge below its value.
    [CC art. 622] «Las donaciones con causa onerosa se regirán por las reglas de los contratos» -/
def underGiftRulesIfClear (m : Motive) (value : Nat) : Option Nat :=
  if underGiftRules m value = underGiftRulesByLetter m value then some (underGiftRules m value) else none

/-- Exactly the gifts of art. 619 with a charge lower than the value are left open. -/
theorem open_exactly_for_charged_gifts (m : Motive) (value : Nat) :
    underGiftRulesIfClear m value = none ↔ ∃ c, m = .charged c ∧ c < value := by
  cases m with
  | charged c =>
    simp only [underGiftRulesIfClear, underGiftRules, underGiftRulesByLetter, Motive.charged.injEq, exists_eq_left']
    by_cases h : value - c = 0 <;> simp [h] <;> omega
  | _ => simp [underGiftRulesIfClear, underGiftRules, underGiftRulesByLetter]

/-- A flat of 200 000 with a charge of 20 000 is open; with a charge of 200 000 nothing of it is a gift in any reading; without a charge all of it is. -/
theorem clear_and_open_gifts :
    underGiftRulesIfClear (.charged 20000) 200000 = none ∧ underGiftRulesIfClear (.charged 200000) 200000 = some 0 ∧ underGiftRulesIfClear .pure 200000 = some 200000 := by decide

/-! ## Form and acceptance -/

/-- A gift of a movable.
    [CC art. 632] «La donación de cosa mueble podrá hacerse verbalmente o por escrito. La verbal requiere la entrega simultánea de la cosa donada. Faltando este requisito, no
    surtirá efecto si no se hace por escrito y consta en la misma forma la aceptación.» -/
def movableFormMet (deliveredAtOnce giftInWriting acceptanceInWriting : Bool) : Bool := deliveredAtOnce || (giftInWriting && acceptanceInWriting)

/-- A promise by word to give a thing tomorrow has no effect, nor has a written gift accepted by word. -/
theorem promise_of_a_movable : movableFormMet false false false = false ∧ movableFormMet false true false = false := by decide

/-- A gift of land. -/
structure LandGift where
  publicDeed : Bool
  /-- The deed names each of the goods and the value of the charges that the donee must meet. -/
  goodsAndChargesStated : Bool
  /-- The day of the acceptance, in the same deed or in another public deed. -/
  acceptedOn : Option Date
  acceptanceInDeed : Bool
  sameDeed : Bool
  /-- For a separate deed: notified to the donor in authentic form, and noted in both deeds. -/
  notifiedAndNoted : Bool
  donorDied : Option Date
  deriving DecidableEq, Repr

/-- [CC art. 633] «Para que sea válida la donación de cosa inmueble, ha de hacerse en escritura pública, expresándose en ella individualmente los bienes donados y el valor de
    las cargas que deba satisfacer el donatario. La aceptación podrá hacerse en la misma escritura de donación o en otra separada; pero no surtirá efecto si no se
    hiciese en vida del donante. Hecha en escritura separada, deberá notificarse la aceptación en forma auténtica al donante, y se anotará esta diligencia en
    ambas escrituras.» An acceptance on the day of the death is taken to have been made in life; hours are not modelled. -/
def LandGift.valid (g : LandGift) : Bool :=
  g.publicDeed && g.goodsAndChargesStated && g.acceptanceInDeed && (g.sameDeed || g.notifiedAndNoted) &&
  match g.acceptedOn, g.donorDied with
  | none, _ => false
  | some _, none => true
  | some a, some d => decide (a ≤ d)

/-- Land given in a private writing stays the donor's, whatever else was done. -/
theorem private_writing_gives_no_land (g : LandGift) (h : g.publicDeed = false) : g.valid = false := by simp [LandGift.valid, h]

/-- Acceptance the day after the donor's death comes too late. -/
theorem acceptance_in_life :
    (LandGift.mk true true (some ⟨2026, 9, 2⟩) true false true (some ⟨2026, 9, 1⟩)).valid = false ∧
    (LandGift.mk true true (some ⟨2026, 9, 1⟩) true false true (some ⟨2026, 9, 1⟩)).valid = true := by decide

/-- Who accepts for the donee. [CC art. 630] «El donatario debe, so pena de nulidad, aceptar la donación por sí o por medio de persona autorizada con poder especial para el
    caso, o con poder general y bastante.» -/
def acceptedByRightPerson (doneeInPerson sufficientPower : Bool) : Bool := doneeInPerson || sufficientPower

/-- The day on which the gift is perfected, and the day from which it binds and works.
    [CC art. 623] «La donación se perfecciona desde que el donante conoce la aceptación del donatario.»
    [CC art. 629] «La donación no obliga al donante, ni produce efecto, sino desde la aceptación.» -/
def perfectedOn (_accepted knownToDonor : Date) : Date := knownToDonor
def bindsFrom (accepted _knownToDonor : Date) : Date := accepted

/-- FINDING: between the acceptance and the day on which the donor learns of it the gift binds by art. 629 and is not perfected by art. 623. A donor who revokes in those
    days is bound by the one and free by the other. The two agree only if the donor learns at once. -/
theorem acceptance_not_yet_known (a k : Date) : perfectedOn a k = bindsFrom a k ↔ k = a := Iff.rfl

/-! ## Who and what -/

/-- [CC art. 624] «Podrán hacer donación todos los que puedan contratar y disponer de sus bienes.» -/
def mayGive (canContract canDispose : Bool) : Bool := canContract && canDispose

/-- [CC art. 626] «Las personas que no pueden contratar no podrán aceptar donaciones condicionales u onerosas sin la intervención de sus legítimos representantes.» So
    a child can accept a simple gift alone. -/
def mayAcceptAlone (canContract conditionalOrOnerous : Bool) : Bool := canContract || !conditionalOrOnerous

/-- A gift to somebody who may not receive is void, also through another or under the look of a sale.
    [CC art. 628] «Las donaciones hechas a personas inhábiles son nulas, aunque lo hayan sido simuladamente, bajo apariencia de otro contrato, por persona interpuesta.»
    Who supports a person with a disability is such a one:
    [CC art. 251] «Recibir liberalidades de la persona que precisa el apoyo o de sus causahabientes, mientras que no se haya aprobado definitivamente su gestión, salvo que se
    trate de regalos de costumbre o bienes de escaso valor.» «En las medidas de apoyo voluntarias estas prohibiciones no resultarán de aplicación cuando el
    otorgante las haya excluido expresamente en el documento de constitución de dichas medidas.» -/
def supporterMayReceive (managementApproved customaryOrSmall excludedInVoluntaryMeasure : Bool) : Bool :=
  managementApproved || customaryOrSmall || excludedInVoluntaryMeasure

/-- [CC art. 1323] «Los cónyuges podrán transmitirse por cualquier título bienes y derechos y celebrar entre sí toda clase de contratos.» So spouses may give to each
    other. -/
def spousesMayGiveEachOther : Bool := true

/-- What a gift covers. -/
structure Extent where
  /-- Goods of which the donor cannot dispose at the time of the gift. -/
  futureGoods : Bool
  /-- The donor kept, in ownership or usufruct, enough to live according to his or her circumstances. -/
  keptEnoughToLive : Bool
  /-- Between future spouses, in marriage settlements before the marriage, for the case of death only (art. 1341). -/
  settlementForDeath : Bool
  deriving DecidableEq, Repr

/-- [CC art. 634] «La donación podrá comprender todos los bienes presentes del donante, o parte de ellos, con tal que éste se reserve, en plena propiedad o en usufructo, lo
    necesario para vivir en un estado correspondiente a sus circunstancias.»
    [CC art. 635] «La donación no podrá comprender los bienes futuros. Por bienes futuros se entienden aquellos de que el donante no puede disponer al tiempo de la
    donación.»
    [CC art. 1341] «Por razón de matrimonio los futuros esposos podrán donarse bienes presentes. Igualmente podrán donarse antes del matrimonio en capitulaciones bienes
    futuros, sólo para el caso de muerte, y en la medida marcada por las disposiciones referentes a la sucesión testada.» Reading adopted: a gift
    for the case of death takes nothing from the donor in life, so nothing need be kept back. -/
def Extent.allowed (e : Extent) : Bool := e.settlementForDeath || (!e.futureGoods && e.keptEnoughToLive)

/-- Only future spouses can give what they do not have yet. -/
theorem future_goods (e : Extent) (h : e.futureGoods = true) (k : e.allowed = true) : e.settlementForDeath = true := by
  obtain ⟨f, m, s⟩ := e; cases s <;> simp_all [Extent.allowed]

/-- Shares of several donees of one gift, and what becomes of a part that fails.
    [CC art. 637] «Cuando la donación hubiere sido hecha a varias personas conjuntamente, se entenderá por partes iguales; y no se dará entre ellas el derecho de acrecer, si
    el donante no hubiese dispuesto otra cosa. Se exceptúan de esta disposición las donaciones hechas conjuntamente a ambos cónyuges, entre los cuales tendrá lugar
    aquel derecho, si el donante no hubiese dispuesto lo contrario.» -/
def accretes (bothSpouses : Bool) (donorsWord : Option Bool) : Bool := donorsWord.getD bothSpouses

/-- [CC art. 638] «El donatario se subroga en todos los derechos y acciones que en caso de evicción corresponderían al donante. Éste, en cambio, no queda obligado al
    saneamiento de las cosas donadas, salvo si la donación fuere onerosa, en cuyo caso responderá el donante de la evicción hasta la concurrencia del gravamen.»
    [CC art. 1340] «El que diere o prometiere por razón de matrimonio sólo estará obligado a saneamiento por evicción o vicios ocultos si hubiere actuado con mala fe.» -/
def warrantyUpTo (loss charge : Nat) (byReasonOfMarriage badFaith : Bool) : Nat :=
  if byReasonOfMarriage then (if badFaith then loss else 0) else min loss charge

/-- A simple gift carries no warranty. -/
theorem simple_gift_no_warranty (l : Nat) (b : Bool) : warrantyUpTo l 0 false b = 0 := by simp [warrantyUpTo]

/-! ## Reserved powers, return, debts -/

/-- [CC art. 639] «Podrá reservarse el donante la facultad de disponer de algunos de los bienes donados, o de alguna cantidad con cargo a ellos; pero, si muriere sin haber
    hecho uso de este derecho, pertenecerán al donatario los bienes o la cantidad que se hubiese reservado.» -/
def reservedGoodsGoToDonee (donorDiedWithoutUsingIt : Bool) : Bool := donorDiedWithoutUsingIt

/-- To whom the goods are to return. -/
inductive ReturnTo where
  | donor
  | others (calls : Nat) (allAlive : Bool)
  deriving DecidableEq, Repr

/-- [CC art. 641] «Podrá establecerse válidamente la reversión en favor de sólo el donador para cualquier caso y circunstancias, pero no en favor de otras personas sino en
    los mismos casos y con iguales limitaciones que determina este Código para las sustituciones testamentarias. La reversión estipulada por el donante en favor de
    tercero contra lo dispuesto en el párrafo anterior es nula; pero no producirá la nulidad de la donación.»
    [CC art. 640] «También se podrá donar la propiedad a una persona y el usufructo a otra u otras, con la limitación establecida en el artículo 781 de este Código.» -/
def ReturnTo.valid : ReturnTo → Bool
  | .donor => true
  | .others calls alive => (WillProvisions.Chain.mk true calls alive).withinLimit

/-- The limit of trusts in wills cannot be passed by a gift. -/
theorem return_like_a_trust (n : Nat) (a : Bool) :
    (ReturnTo.others n a).valid = (WillProvisions.Chain.mk true n a).valid := by simp [ReturnTo.valid, WillProvisions.Chain.valid]

/-- Which debts of the donor the donee owes.
    [CC art. 642] «Si la donación se hubiere hecho imponiendo al donatario la obligación de pagar las deudas del donante, como la cláusula no contenga otra declaración, sólo se
    entenderá aquél obligado a pagar las que apareciesen contraídas antes.»
    [CC art. 643] «No mediando estipulación respecto al pago de deudas, sólo responderá de ellas el donatario cuando la donación se haya hecho en fraude de los
    acreedores. Se presumirá siempre hecha la donación en fraude de los acreedores cuando al hacerla no se haya reservado el donante bienes bastantes para pagar las
    deudas anteriores a ella.» -/
def fraudPresumed (goodsKept earlierDebts : Nat) : Bool := decide (goodsKept < earlierDebts)

def doneeOwesDebt (clause : Bool) (clauseCoversLater debtEarlier fraud : Bool) : Bool :=
  if clause then debtEarlier || clauseCoversLater else fraud

/-- A clause that says only that the donee pays the debts does not reach those of tomorrow. -/
theorem bare_clause_stops_at_the_gift (f : Bool) : doneeOwesDebt true false false f = false := rfl

/-! ## Revocation for children -/

/-- A gift among the living, seen from the children of the donor. -/
structure ChildCase where
  /-- The donor had children or descendants when giving. A child believed dead does not count. -/
  hadDescendants : Bool
  byReasonOfMarriage : Bool
  /-- The days on which the birth of each later child became known. -/
  birthsKnown : List Date
  /-- The day on which a child believed dead was known to live. -/
  foundAlive : Option Date
  deriving DecidableEq, Repr

def latest : List Date → Option Date
  | [] => none
  | d :: ds => match latest ds with
    | none => some d
    | some e => some (Date.max d e)

/-- Last day of the action, `none` if there is none.
    [CC art. 644] «Toda donación entre vivos, hecha por persona que no tenga hijos ni descendientes, será revocable por el mero hecho de ocurrir cualquiera de los casos
    siguientes: 1.° Que el donante tenga, después de la donación, hijos, aunque sean póstumos. 2.° Que resulte vivo el hijo del donante que éste reputaba muerto
    cuando hizo la donación.»
    [CC art. 646] «La acción de revocación por superveniencia o supervivencia de hijos prescribe por el transcurso de cinco años, contados desde que se tuvo noticia del
    nacimiento del último hijo o de la existencia del que se creía muerto.»
    [CC art. 1343] «Estas donaciones serán revocables por las causas comunes, excepto la supervivencia o superveniencia de hijos.» -/
def ChildCase.until (c : ChildCase) : Option Date :=
  if c.hadDescendants || c.byReasonOfMarriage then none
  else (latest (c.birthsKnown ++ c.foundAlive.toList)).map fun d => civilExpiry d (.years 5)

/-- The first child opens the action, a further child of a donor who had one when giving does not. -/
theorem second_child_does_not_revoke (m : Bool) (bs : List Date) (a : Option Date) : (ChildCase.mk true m bs a).until = none := by
  simp [ChildCase.until]

/-- The five years count from the news of the birth of the last child, so that each birth opens again an action that had run out. A gift of 2010, a child in 2012:
    barred from 2017 on; with a second child in 2024 the same gift can be revoked until 2029. -/
theorem barred_action_opens_again :
    (ChildCase.mk false false [⟨2012, 5, 1⟩] none).until = some ⟨2017, 5, 1⟩ ∧
    (ChildCase.mk false false [⟨2012, 5, 1⟩, ⟨2024, 5, 1⟩] none).until = some ⟨2029, 5, 1⟩ := by decide

/-! ## Revocation for breach and ingratitude -/

inductive Ingratitude where
  /-- A crime against the person, the honour or the goods of the donor. -/
  | crimeAgainstDonor
  /-- The donee charged the donor with a crime that is prosecuted of the office's own motion or by public accusation, even if proved; not one against the
      donee, the donee's spouse or children under his or her authority. -/
  | accusedDonor (crimeAgainstDoneeOrFamily : Bool)
  | refusedMaintenance (unduly : Bool)
  /-- Only for gifts between future spouses: a cause of art. 855, or fault for the separation or divorce by the judgment. -/
  | marriageFault
  deriving DecidableEq, Repr

/-- [CC art. 648] «1.º Si el donatario cometiere algún delito contra la persona, el honor o los bienes del donante. 2.º Si el donatario imputare al donante alguno de los delitos
    que dan lugar a procedimientos de oficio o acusación pública, aunque lo pruebe; a menos que el delito se hubiese cometido contra el mismo donatario, su cónyuge o
    los hijos constituidos bajo su autoridad. 3.º Si le niega indebidamente los alimentos.»
    [CC art. 1343] «Se estimará ingratitud además de los supuestos legales, el que el donatario incurra en causa de desheredación del artículo 855 o le sea imputable, según la
    sentencia, la causa de separación o divorcio.»
    This last sentence belongs to the gifts between the future spouses: it stands in the third paragraph of the article, which opens with
    «En las otorgadas por los contrayentes», while the gifts of third persons have the second paragraph to themselves. -/
def Ingratitude.counts (betweenFutureSpouses : Bool) : Ingratitude → Bool
  | .crimeAgainstDonor => true
  | .accusedDonor own => !own
  | .refusedMaintenance unduly => unduly
  | .marriageFault => betweenFutureSpouses

/-- A true accusation costs the gift as well as a false one: the proof does not matter. -/
theorem truth_is_no_defence : (Ingratitude.accusedDonor false).counts false = true := rfl

/-- Last day of the action for ingratitude.
    [CC art. 652] «La acción concedida al donante por causa de ingratitud no podrá renunciarse anticipadamente. Esta acción prescribe en el término de un año, contado desde
    que el donante tuvo conocimiento del hecho y posibilidad de ejercitar la acción.» -/
def ingratitudeUntil (knownOn couldActFrom : Date) : Date := civilExpiry (Date.max knownOn couldActFrom) (.years 1)

/-- The year waits until the donor both knows and can act. -/
theorem year_waits_for_both : ingratitudeUntil ⟨2026, 1, 15⟩ ⟨2026, 4, 1⟩ = ⟨2027, 4, 1⟩ := by decide

inductive Ground where
  | children | breach | ingratitude
  deriving DecidableEq, Repr

/-- Whether the donor can give up the action beforehand. For breach the articles say nothing.
    [CC art. 646] «Esta acción es irrenunciable y se transmite, por muerte del donante, a los hijos y sus descendientes.» -/
def waivableInAdvance : Ground → Option Bool
  | .children | .ingratitude => some false
  | .breach => none

/-- Whether the action passes to the heirs of the donor. [CC art. 653] «No se transmitirá esta acción a los herederos del donante, si éste, pudiendo, no la hubiese
    ejercitado.» For breach the articles say nothing. -/
def passesToHeirs (g : Ground) (donorCouldHaveSued sued : Bool) : Option Bool :=
  match g with
  /- To the children and their descendants only. -/
  | .children => some true
  | .ingratitude => some (sued || !donorCouldHaveSued)
  | .breach => none

/-- From when the donee gives back the fruits.
    [CC art. 651] «Cuando se revocare la donación por alguna de las causas expresadas en el artículo 644, o por ingratitud, y cuando se redujere por inoficiosa, el
    donatario no devolverá los frutos sino desde la interposición de la demanda. Si la revocación se fundare en haber dejado de cumplirse alguna de las condiciones
    impuestas en la donación, el donatario devolverá, además de los bienes, los frutos que hubiese percibido después de dejar de cumplir la condición.» -/
def fruitsFrom (g : Ground) (claim breach : Date) : Date :=
  match g with
  | .breach => breach
  | _ => claim

/-- What becomes of what the donee sold or mortgaged before.
    [CC art. 647] «La donación será revocada a instancia del donante, cuando el donatario haya dejado de cumplir alguna de las condiciones que aquél le impuso. En este caso, los
    bienes donados volverán al donante, quedando nulas las enajenaciones que el donatario hubiese hecho y las hipotecas que sobre ellos hubiese impuesto, con la
    limitación establecida, en cuanto a terceros, por la Ley Hipotecaria.»
    [CC art. 649] «Revocada la donación por causa de ingratitud, quedarán, sin embargo, subsistentes las enajenaciones e hipotecas anteriores a la anotación de la demanda de
    revocación en el Registro de la Propiedad. Las posteriores serán nulas.» For children the articles give only the value (art. 645).
    `none`: the mortgage act, or no rule, decides. -/
def earlierSaleStands (g : Ground) (beforeEntryOfClaim thirdProtectedByRegister : Bool) : Option Bool :=
  match g with
  | .breach => some thirdProtectedByRegister
  | .ingratitude => some beforeEntryOfClaim
  | .children => none

/-- What the donee gives back when children came. Reading adopted: the time of the gift, which the last sentence names for goods that cannot be
    returned, governs also the value of goods sold.
    [CC art. 645] «Rescindida la donación por la superveniencia de hijos, se restituirán al donante los bienes donados, o su valor si el donatario los hubiese vendido.
    Si se hallaren hipotecados, podrá el donante liberar la hipoteca, pagando la cantidad que garantice, con derecho a reclamarla del donatario. Cuando los
    bienes no pudieren ser restituidos, se apreciarán por lo que valían al tiempo de hacer la donación.» -/
inductive GivenBack where
  | goods
  | goodsAndMortgageSum (sum : Nat)
  | value (sum : Nat)
  deriving DecidableEq, Repr

def givenBackForChildren (soldOrLost : Bool) (mortgagePaidByDonor : Option Nat) (valueWhenGiven _valueNow : Nat) : GivenBack :=
  if soldOrLost then .value valueWhenGiven
  else match mortgagePaidByDonor with
    | some m => .goodsAndMortgageSum m
    | none => .goods

/-- What the ungrateful donee owes for a sale or mortgage that stands (art. 649).
    [CC art. 650] «tendrá derecho el donante para exigir del donatario el valor de los bienes enajenados que no pueda reclamar de los terceros, o la cantidad en que
    hubiesen sido hipotecados. Se atenderá al tiempo de la donación para regular el valor de dichos bienes.» -/
def owedForStandingSale (soldValueWhenGiven mortgageSum : Nat) : Nat := soldValueWhenGiven + mortgageSum

/-- A rise in value after the gift stays with the donee who sold, on either ground: worth 200 when given and sold for 300, the thing costs 200. -/
theorem rise_stays_with_the_donee (now : Nat) :
    givenBackForChildren true none 200 now = .value 200 ∧ owedForStandingSale 200 0 = 200 := ⟨rfl, rfl⟩

/-! ## Reduction -/

/-- [CC art. 636] «No obstante lo dispuesto en el artículo 634, ninguno podrá dar ni recibir, por vía de donación, más de lo que pueda dar o recibir por testamento. La
    donación será inoficiosa en todo lo que exceda de esta medida.»
    [CC art. 654] «Las donaciones que, con arreglo a lo dispuesto en el artículo 636, sean inoficiosas computado el valor líquido de los bienes del donante al tiempo de su
    muerte, deberán ser reducidas en cuanto al exceso; pero esta reducción no obstará para que tengan efecto durante la vida del donante y para que el donatario haga
    suyos los frutos.» The donor's life is never the time to complain; the measure is taken at the death. -/
def excess (gifts disposableAtDeath : Rat) : Rat := nonneg (gifts - disposableAtDeath)

/-- What each gift loses, the latest first.
    [CC art. 656] «Si, siendo dos o más las donaciones, no cupieren todas en la parte disponible, se suprimirán o reducirán en cuanto al exceso las de fecha más
    reciente.» -/
def reduceGifts (latestFirst : List Rat) (disposable : Rat) : List Rat := cut (excess latestFirst.sum disposable) latestFirst

/-- After the reduction the gifts fit in the free part exactly, if they did not before. -/
theorem reduced_gifts_fit (gs : List Rat) (d : Rat) (hd : 0 ≤ d) (hg : ∀ g ∈ gs, 0 ≤ g) (h : d ≤ gs.sum) :
    gs.sum - (reduceGifts gs d).sum = d := by
  have hs := ForcedHeirship.sum_nonneg gs hg
  have he : excess gs.sum d = gs.sum - d := by unfold excess nonneg; split <;> grind
  unfold reduceGifts
  rw [he, ForcedHeirship.cut_sum _ _ (by grind) hg]
  split <;> grind

/-- Gifts of 50, 40 and 30, the last first, and a free part of 60: the last is gone and the second loses 10. -/
theorem latest_gift_falls_first : reduceGifts [50, 40, 30] 60 = [50, 10, 0] := by decide +kernel

inductive Claimant where
  | forcedHeir | heirOrLegateeOfAShare | theirHeirOrAssign | donee | legateeOfAThing | creditorOfDeceased
  deriving DecidableEq, Repr

/-- [CC art. 655] «Sólo podrán pedir reducción de las donaciones aquellos que tengan derecho a legítima o a una parte alícuota de la herencia y sus herederos o causahabientes.»
    «Los donatarios, los legatarios que no lo sean de parte alícuota y los acreedores del difunto, no podrán pedir la reducción ni aprovecharse de ella.» -/
def Claimant.mayAskReduction : Claimant → Bool
  | .forcedHeir | .heirOrLegateeOfAShare | .theirHeirOrAssign => true
  | _ => false

/-- The letter gives the action also to an heir of a share who has no forced portion, a brother for instance. -/
theorem heir_without_portion_may_ask :
    Claimant.heirOrLegateeOfAShare.mayAskReduction = true ∧ ForcedHeirship.reserved ⟨0, false, false⟩ = 0 := by decide +kernel

/-! ## Gifts by reason of marriage -/

/-- [CC art. 1336] «Son donaciones por razón de matrimonio las que cualquier persona hace, antes de celebrarse, en consideración al mismo y en favor de uno o de los dos
    esposos.» A wedding present given after the wedding is an ordinary gift; on
    the day itself the hour decides, which is not modelled. -/
def byReasonOfMarriage (madeOn : Date) (wedding : Option Date) (inViewOfIt toSpouse : Bool) : Bool :=
  inViewOfIt && toSpouse && match wedding with
    | none => true
    | some w => decide (madeOn < w)

/-- Whether such a gift is still alive on day `today`.
    [CC art. 1342] «Quedarán sin efecto las donaciones por razón de matrimonio si no llegara a contraerse en el plazo de un año.» Reading adopted: a year from the gift. -/
def marriageGiftAlive (madeOn : Date) (wedding : Option Date) (today : Date) : Bool :=
  decide (wedding.getD today ≤ civilExpiry madeOn (.years 1))

/-- A wedding a day after the year comes too late for the gift. -/
theorem late_wedding :
    marriageGiftAlive ⟨2026, 3, 1⟩ (some ⟨2027, 3, 1⟩) ⟨2027, 6, 1⟩ = true ∧ marriageGiftAlive ⟨2026, 3, 1⟩ (some ⟨2027, 3, 2⟩) ⟨2027, 6, 1⟩ = false := by decide

/-- [CC art. 1339] «Los bienes donados conjuntamente a los esposos pertenecerán a ambos en pro indiviso ordinario y por partes iguales, salvo que el donante haya dispuesto
    otra cosa.» -/
def shareOfEachSpouse (donorsWord : Option Rat) : Rat := donorsWord.getD (1 / 2)

inductive Donor where
  | third | futureSpouse
  deriving DecidableEq, Repr

/-- How the marriage ended or failed. -/
inductive MarriageEnd where
  | annulled (doneeInBadFaith : Bool)
  | separatedOrDivorced (doneeAtFaultByJudgment : Bool)
  deriving DecidableEq, Repr

/-- Whether the end of the marriage counts as breach of the charges of the gift.
    [CC art. 1343] «En las otorgadas por terceros, se reputará incumplimiento de cargas, además de cualesquiera otras específicas a que pudiera haberse subordinado la
    donación, la anulación del matrimonio por cualquier causa, la separación y el divorcio si al cónyuge donatario le fueren imputables, según la sentencia, los
    hechos que los causaron. En las otorgadas por los contrayentes, se reputará incumplimiento de cargas, además de las específicas, la anulación del matrimonio si el
    donatario hubiere obrado de mala fe.» -/
def countsAsBreach : Donor → MarriageEnd → Bool
  | .third, .annulled _ => true
  | .third, .separatedOrDivorced fault => fault
  | .futureSpouse, .annulled badFaith => badFaith
  | .futureSpouse, .separatedOrDivorced _ => false

/-- What counts as breach against a spouse who gave counts as breach against a third who gave. -/
theorem third_is_better_placed (e : MarriageEnd) (h : countsAsBreach .futureSpouse e = true) : countsAsBreach .third e = true := by
  cases e <;> simp_all [countsAsBreach]

/-- Who can marry by age. [CC art. 46] «No pueden contraer matrimonio: 1.° Los menores de edad no emancipados.» -/
def mayMarry (age : Nat) (emancipated : Bool) : Bool := decide (18 ≤ age) || emancipated

/-- The minors for whom the article on marriage gifts was written.
    [CC art. 1338] «El menor no emancipado que con arreglo a la Ley pueda casarse, también puede en capitulaciones matrimoniales o fuera de ellas hacer donaciones por razón de su
    matrimonio, con la autorización de sus padres o del tutor.» -/
def minorOfArt1338 (age : Nat) (emancipated : Bool) : Bool := decide (age < 18) && !emancipated && mayMarry age emancipated

/-- FINDING: art. 1338 speaks to nobody. It rules on the minor who is not emancipated and may marry by the law, and art. 46 forbids marriage to exactly these minors;
    art. 48 lets the court lift other bars and not that one. -/
theorem nobody_under_art_1338 (age : Nat) (e : Bool) : minorOfArt1338 age e = false := by
  cases e <;> simp [minorOfArt1338, mayMarry]

end SpanishLaw.Family.Gifts
