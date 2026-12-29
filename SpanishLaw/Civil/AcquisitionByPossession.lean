import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Core.Months

/-!
# Acquisition by possession (*usucapión*)

After how many years a possessor becomes owner of a movable or an immovable, which possession counts, what interrupts it, and how the register of property stands
against it.

COVERS CC 1940-1960, 464
COVERS LH 35, 36
COVERS L:2015:15 143
LEFT OUT CC 464: pawn banks, and purchases at an exchange, fair or shop, for which it refers to the Code of Commerce
LEFT OUT CC 1955: the same purchases
LEFT OUT LH 36: easements, and rights without enjoyment of the thing
Limitation of actions is in `Limitation`; which easements can be acquired by time, in `Servitudes`.
-/

namespace SpanishLaw.Civil.AcquisitionByPossession

open SpanishLaw.Core

/-! ## The possession -/

structure Possession where
  /-- As owner, not as tenant, borrower or keeper. -/
  asOwner : Bool
  isPublic : Bool
  peaceful : Bool
  uninterrupted : Bool
  /-- Only by leave of the owner or because he put up with it. -/
  byLeaveOrTolerance : Bool
  deriving DecidableEq, Repr

/-- [CC art. 1941] «La posesión ha de ser en concepto de dueño, pública, pacífica y no interrumpida.»
    [CC art. 1942] «No aprovechan para la posesión los actos de carácter posesorio ejecutados en virtud de licencia o por mera tolerancia del dueño.» -/
def Possession.counts (p : Possession) : Bool := p.asOwner && p.isPublic && p.peaceful && p.uninterrupted && !p.byLeaveOrTolerance

/-- Good faith and title for the short terms.
    [CC art. 1950] «La buena fe del poseedor consiste en la creencia de que la persona de quien recibió la cosa era dueño de ella, y podía transmitir su dominio.»
    [CC art. 1951] «Las condiciones de la buena fe exigidas para la posesión en los artículos 433, 434, 435 y 436 de este Código, son igualmente necesarias para la determinación de aquel requisito en la prescripción del dominio y demás derechos reales.» So good faith is presumed: [CC art. 434] «al que afirma la mala fe de un poseedor corresponde la prueba»
    [CC art. 1952] «Entiéndese por justo título el que legalmente baste para transferir el dominio o derecho real de cuya prescripción se trate.» [CC art. 1953] «El título para la prescripción ha de ser verdadero y válido.» [CC art. 1954] «El justo título debe probarse; no se presume nunca.» -/
structure Basis where
  badFaithProved : Bool
  /-- Proved, true, valid, and of a kind that transfers ownership. -/
  title : Bool
  deriving DecidableEq, Repr

def Basis.ordinary (b : Basis) : Bool := !b.badFaithProved && b.title

/-- For the holder in the register: [LH art. 35] «será justo título la inscripción, y se presumirá que aquél ha poseído pública, pacífica, ininterrumpidamente y de buena fe durante el tiempo de vigencia del asiento y de los de sus antecesores de quienes traiga causa» -/
def registeredHolderBasis (badFaithProved : Bool) : Basis := ⟨badFaithProved, true⟩

/-! ## Immovables -/

/-- Time in months: with the owner in the country, and each stay abroad. -/
structure Months where
  present : Nat
  /-- Length of each unbroken stay abroad (or overseas). -/
  absences : List Nat
  deriving DecidableEq, Repr

/-- Only a whole unbroken year is an absence; a shorter one counts as presence. -/
def Months.away (m : Months) : Nat := (m.absences.filter (12 ≤ ·)).sum
def Months.here (m : Months) : Nat := m.present + (m.absences.filter (· < 12)).sum
def Months.all (m : Months) : Nat := m.here + m.away

/-- Whether the time for an immovable is complete.
    [CC art. 1940] «Para la prescripción ordinaria del dominio y demás derechos reales se necesita poseer las cosas con buena fe y justo título por el tiempo determinado en la ley.»
    [CC art. 1957] «El dominio y demás derechos reales sobre bienes inmuebles se prescriben por la posesión durante diez años entre presentes y veinte entre ausentes, con buena fe y justo título.»
    [CC art. 1958] «Para los efectos de la prescripción se considera ausente al que reside en el extranjero o en ultramar. Si parte del tiempo estuvo presente y parte ausente, cada dos años de ausencia se reputarán como uno para completar los diez de presente. La ausencia que no fuere de un año entero y continuo no se tomará en cuenta para el cómputo.»
    [CC art. 1959] «Se prescriben también el dominio y demás derechos reales sobre los bienes inmuebles por su posesión no interrumpida durante treinta años, sin necesidad de título ni de buena fe, y sin distinción entre presentes y ausentes, salvo la excepción determinada en el artículo 539.» Reading adopted: absence not taken into account is time of presence, and absence is that of
    the owner against whom the time runs. `onlyByTitle`: an easement of art. 539, which no lapse of time gives. -/
def immovableAcquired (p : Possession) (b : Basis) (m : Months) (onlyByTitle : Bool) : Bool :=
  p.counts && !onlyByTitle && (decide (360 ≤ m.all) || (b.ordinary && decide (240 ≤ 2 * m.here + m.away)))

/-- Ten years with the owner present, twenty with the owner abroad, exactly. -/
theorem present_and_absent (n : Nat) (h : 12 ≤ n) :
    (240 ≤ 2 * (Months.mk n []).here + (Months.mk n []).away ↔ 120 ≤ n) ∧
    (240 ≤ 2 * (Months.mk 0 [n]).here + (Months.mk 0 [n]).away ↔ 240 ≤ n) := by
  have h' : ¬ n < 12 := by omega
  constructor <;> simp [Months.here, Months.away, h, h'] <;> omega

/-- After thirty years neither title nor good faith matters. -/
theorem thirty_years_heal_all (p : Possession) (b : Basis) (m : Months) (hp : p.counts = true) (h : 360 ≤ m.all) : immovableAcquired p b m false = true := by
  simp [immovableAcquired, hp, h]

/-- A tenant never becomes owner, in thirty years or three hundred. -/
theorem tenant_never (p : Possession) (b : Basis) (m : Months) (e : Bool) (h : p.asOwner = false) : immovableAcquired p b m e = false := by
  simp [immovableAcquired, Possession.counts, h]

/-- FINDING: stays abroad of eleven months do not count as absence, however many there are. Against an owner who came home one month in each year the possessor needs ten years; against one who never came, twenty. It rests on reading [CC art. 1958] «no se tomará en cuenta» so that such a stay is time of presence, not time that is left out of both counts. -/
theorem short_absences_do_not_help_the_owner :
    immovableAcquired ⟨true, true, true, true, false⟩ ⟨false, true⟩ ⟨10, List.replicate 10 11⟩ false = true ∧
    immovableAcquired ⟨true, true, true, true, false⟩ ⟨false, true⟩ ⟨0, [120]⟩ false = false := by decide

/-! ### The register of property -/

/-- Against a registered title the short terms need a registered title too, and run from its registration. It protects third persons; between the possessor and the owner himself the civil rules above stay.
    [CC art. 1949] «Contra un título inscrito en el Registro de la Propiedad no tendrá lugar la prescripción ordinaria del dominio o derechos reales en perjuicio de tercero, sino en virtud de otro título igualmente inscrito, debiendo empezar a correr el tiempo desde la inscripción del segundo.»
    [LH art. 36] «En cuanto al que prescribe y al dueño del inmueble o derecho real que se esté prescribiendo y a sus sucesores que no tengan la consideración de terceros, se calificará el título y se contará el tiempo con arreglo a la legislación civil.» -/
def ordinaryStart (againstRegisteredTitleOfThird : Bool) (possessionSince : Date) (ownTitleRegistered : Option Date) : Option Date :=
  if againstRegisteredTitleOfThird then ownTitleRegistered.map (Date.max possessionSince) else some possessionSince

/-- Someone who bought in good faith and for value from the registered owner, and registered. -/
structure RegisteredBuyer where
  /-- The time was complete at the purchase or can be completed in the year after it. -/
  completeWithinYear : Bool
  /-- Knew, or had reasonable means to know, that somebody else possessed the land as owner. -/
  couldKnow : Finding
  /-- Consented, expressly or tacitly, to that possession during the whole year after the purchase. -/
  consentedForYear : Finding
  deriving DecidableEq, Repr

/-- Whether the possessor prevails over that buyer.
    [LH art. 36] «Frente a titulares inscritos que tengan la condición de terceros con arreglo al artículo treinta y cuatro, sólo prevalecerá la prescripción adquisitiva consumada o la que pueda consumarse dentro del año siguiente a su adquisición, en los dos supuestos siguientes: a) Cuando se demuestre que el adquirente conoció o tuvo medios racionales y motivos suficientes para conocer, antes de
    perfeccionar su adquisición, que la finca o derecho estaba poseída de hecho y a título de dueño por persona distinta de su transmitente. b) Siempre que, no habiendo conocido ni podido conocer, según las normas anteriores, tal posesión de hecho al tiempo de la adquisición, el adquirente inscrito la consienta, expresa o tácitamente, durante todo el año siguiente a la adquisición.»
    Time only begun: [LH art. 36] «La prescripción comenzada perjudicará igualmente al titular inscrito, si éste no la interrumpiere en la forma y plazo antes indicados, y sin perjuicio de que pueda también interrumpirla antes de su consumación total.» That case is not answered here: `none`. -/
def prevailsOverBuyer (b : RegisteredBuyer) : Option Bool :=
  if !b.completeWithinYear then none
  else match b.couldKnow with
    | .established => some true
    | .denied => b.consentedForYear.decide true false
    | .unassessed => if b.consentedForYear = .established then some true else none

/-- Thirty years of possession fall in a moment before a buyer who could not know of it and objects within the year. -/
theorem complete_time_can_still_be_lost : prevailsOverBuyer ⟨true, .denied, .denied⟩ = some false ∧ prevailsOverBuyer ⟨true, .established, .denied⟩ = some true := by decide

/-! ## Movables -/

inductive Origin where
  /-- Neither lost nor taken unlawfully: for example handed on by somebody to whom the owner had lent it. -/
  | ordinary
  /-- Lost by the owner, or taken from him unlawfully, and now with somebody who had no part in it. -/
  | lostOrTaken
  /-- The possessor stole it, or is an accomplice or receiver. `crimeOver`: the offence or its penalty is time-barred, and so is the action for civil liability from it. -/
  | possessorTookPart (crimeOver : Bool)
  deriving DecidableEq, Repr

/-- Whether the time for a movable is complete, in months; `none` for lost or stolen things in other hands, whose fate the article leaves to art. 464 (`ownerRecovers`) without saying if the years run.
    [CC art. 1955] «El dominio de los bienes muebles se prescribe por la posesión no interrumpida de tres años con buena fe. También se prescribe el dominio de las cosas muebles por la posesión no interrumpida de seis años, sin necesidad de ninguna otra condición.»
    [CC art. 1955] «En cuanto al derecho del dueño para reivindicar la cosa mueble perdida o de que hubiese sido privado ilegalmente, así como respecto a las adquiridas en venta pública, en bolsa, feria o mercado, o de comerciante legalmente establecido y dedicado habitualmente al tráfico de objetos análogos, se estará a lo dispuesto en el artículo 464 de este Código.»
    [CC art. 1956] «Las cosas muebles hurtadas o robadas no podrán ser prescritas por los que las hurtaron o robaron, ni por los cómplices o encubridores, a no haber prescrito el delito o falta, o su pena, y la acción para exigir la responsabilidad civil, nacida del delito o falta.»
    Reading adopted: possession must be as owner and the rest of art. 1941 here too, since that article speaks of possession in general. -/
def movableAcquired (p : Possession) (badFaithProved : Bool) (o : Origin) (months : Nat) : Option Bool :=
  let time := decide (72 ≤ months) || (!badFaithProved && decide (36 ≤ months))
  match o with
  | .ordinary => some (p.counts && time)
  | .lostOrTaken => if p.counts && time then none else some false
  | .possessorTookPart over => some (p.counts && over && time)

/-- For good faith three years, without it six. -/
theorem three_or_six (p : Possession) (h : p.counts = true) (n : Nat) :
    (movableAcquired p false .ordinary n = some true ↔ 36 ≤ n) ∧ (movableAcquired p true .ordinary n = some true ↔ 72 ≤ n) := by
  constructor <;> simp [movableAcquired, h] <;> omega

/-- The thief gains nothing by time while his crime can be punished. -/
theorem thief_waits (p : Possession) (b : Bool) (n : Nat) : movableAcquired p b (.possessorTookPart false) n = some false := by simp [movableAcquired]

/-- FINDING: once the crime and the civil action from it are time-barred, the text lets the thief himself become owner after six years, by [CC art. 1955] «sin necesidad de ninguna otra condición». An honest buyer of the same thing has no such clear answer, since for him the article only refers to the owner's right to claim. It rests on reading the third paragraph of art. 1955 as an exception to the first two. -/
theorem thief_and_honest_buyer (p : Possession) (h : p.counts = true) :
    movableAcquired p true (.possessorTookPart true) 72 = some true ∧ movableAcquired p false .lostOrTaken 72 = none := by
  constructor <;> simp [movableAcquired, h]

/-- What the owner of a movable must pay to have it back from a possessor in good faith; `none`: he cannot have it.
    [CC art. 464] «La posesión de los bienes muebles, adquirida de buena fe, equivale al título. Sin embargo, el que hubiese perdido una cosa mueble o hubiese sido privado de ella ilegalmente podrá reivindicarla de quien la posea. Si el poseedor de la cosa mueble perdida o sustraída la hubiese adquirido de buena fe en venta pública, no podrá el propietario obtener la restitución sin
    reembolsar el precio dado por ella.» Reading adopted: against a possessor in good faith of a thing neither lost nor taken unlawfully, the words "is equal to the title" shut the owner out; they can also be read as no more than the title that the three years need. -/
def ownerRecovers (lostOrTaken boughtAtPublicSale : Bool) (price : Nat) : Option Nat :=
  if lostOrTaken then some (if boughtAtPublicSale then price else 0) else none

theorem stolen_bicycle : ownerRecovers true false 30000 = some 0 ∧ ownerRecovers true true 30000 = some 30000 ∧ ownerRecovers false false 30000 = none := by decide

/-! ## Counting and interruption -/

/-- First day on which the time is complete. The first day counts as a whole one and the last must have passed, so it is the same date `n` years on.
    [CC art. 1960] «3.ª El día en que comienza a contarse el tiempo se tiene por entero; pero el último debe cumplirse en su totalidad.» -/
def completeOn (since : Date) (years : Nat) : Date := since.addYears years

theorem more_years_end_later (d : Date) (h : Real d) (a b : Nat) (hab : a ≤ b) : completeOn d a ≤ completeOn d b :=
  addMonths_mono d h (Nat.mul_le_mul_left 12 hab)

theorem counting_example : completeOn ⟨2016, 3, 1⟩ 10 = ⟨2026, 3, 1⟩ := by decide

/-- Months of the possessor with those of the one from whom he has the thing. [CC art. 1960] «1.ª El poseedor actual puede completar el tiempo necesario para la prescripción, uniendo al suyo el de su causante. 2.ª Se presume que el poseedor actual, que lo hubiera sido en época anterior, ha continuado siéndolo durante el tiempo intermedio, salvo prueba en contrario.» -/
def joined (own predecessors : Nat) : Nat := own + predecessors

inductive Event where
  /-- Ceased to possess, for whatever reason; `overOneYear`: for more than a year. -/
  | ceased (overOneYear : Bool)
  /-- Served on the possessor, even by order of a court without competence. `void`: null for lack of the legal formalities; `droppedOrLost`: the plaintiff withdrew, let the proceedings lapse, or the possessor was acquitted. -/
  | courtSummons (void droppedOrLost : Bool)
  /-- `suedOn`: day of the lawsuit on possession or ownership that followed; `applicationAdmitted`: the application was admitted under the Act on voluntary jurisdiction, in force since 23 July 2015. -/
  | conciliation (held : Date) (suedOn : Option Date) (applicationAdmitted : Bool)
  /-- Express or tacit, of the owner's right. -/
  | acknowledgement
  /-- A letter or other demand out of court. -/
  | letter
  deriving DecidableEq, Repr

/-- Whether the event interrupts possession; `none` where two provisions pull apart. [CC art. 1943] «La posesión se interrumpe, para los efectos de la prescripción, natural o civilmente.»
    [CC art. 1944] «Se interrumpe naturalmente la posesión cuando por cualquier causa se cesa en ella por más de un año.»
    [CC art. 1945] «La interrupción civil se produce por la citación judicial hecha al poseedor, aunque sea por mandato de Juez incompetente.»
    [CC art. 1946] «Se considerará no hecha y dejará de producir interrupción la citación judicial: 1.º Si fuere nula por falta de solemnidades legales. 2.º Si el actor desistiere de la demanda o dejare caducar la instancia. 3.º Si el poseedor fuere absuelto de la demanda.»
    [CC art. 1947] «También se produce interrupción civil por el acto de conciliación, siempre que dentro de dos meses de celebrado se presente ante el Juez la demanda sobre posesión o dominio de la cosa cuestionada.»
    [CC art. 1948] «Cualquier reconocimiento expreso o tácito que el poseedor hiciere del derecho del dueño interrumpe asimismo la posesión.»
    [L:2015:15 art. 143] «La presentación con ulterior admisión de la solicitud de conciliación interrumpirá la prescripción, tanto adquisitiva como extintiva, en los términos y con los efectos establecidos en la ley, desde el momento de su presentación.» Whether the later act still sends to the two months of art. 1947 by these terms of the law, or
    does without them, it does not say: an admitted application without a lawsuit in time is `none`. -/
def interruptsPossession : Event → Option Bool
  | .ceased over => some over
  | .courtSummons void lost => some (!void && !lost)
  | .conciliation held sued admitted =>
      if (match sued with
          | some s => decide (s ≤ civilExpiry held (.months 2))
          | none => false) then some true
      else if admitted then none else some false
  | .acknowledgement => some true
  | .letter => some false

/-- The owner of land who only writes letters loses it, while the creditor of a sum of money keeps his claim by them (`Limitation.interrupts`): the articles on possession do not name the demand out of court. -/
theorem letters_do_not_stop_possession : interruptsPossession .letter = some false ∧ interruptsPossession .acknowledgement = some true := ⟨rfl, rfl⟩

theorem conciliation_example :
    interruptsPossession (.conciliation ⟨2025, 12, 31⟩ (some ⟨2026, 2, 28⟩) true) = some true ∧ interruptsPossession (.conciliation ⟨2025, 12, 31⟩ (some ⟨2026, 3, 1⟩) true) = none ∧
    interruptsPossession (.conciliation ⟨1995, 12, 31⟩ none false) = some false := by decide

end SpanishLaw.Civil.AcquisitionByPossession
