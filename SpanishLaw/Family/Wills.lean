import SpanishLaw.Core.Terms
import SpanishLaw.Core.Sources
import SpanishLaw.Core.OpenTexture

/-!
# Wills: capacity, forms, time limits, revocation

Who can make a will, in which form it is valid, how long wills made without a notary last, and what revokes a will.
The rules are those of the Civil Code; where a regional civil law governs (`Core.CivilLaw.regional`) they do not answer.

COVERS CC 662-743
COVERS BOE-A-1862-4073 57-65
LEFT OUT CC 664: a later mental disorder does not touch the will; it follows from `capacityJudgedAt`
LEFT OUT CC 667, 668, 676-680: definitions of will, legacy and kinds of will
LEFT OUT CC 674: loss of the inheritance for preventing a will, in `Family/Incapacity`
LEFT OUT CC 684, 686: interpreter, and the proof of identity if the notary could not establish it
LEFT OUT CC 691-693, 714: procedure of authentication before the notary
LEFT OUT CC 696, 698, 702, 705: statements of the notary, further persons present, writing down, liability of the notary
LEFT OUT CC 709: the closed will of those who cannot speak
LEFT OUT CC 710, 711: custody of the closed will
LEFT OUT CC 717, 718, 721, 723-729, 735, 736: closed military will and dispatch of wills made in war, at sea and abroad
LEFT OUT BOE-A-1862-4073 57-60, 62-65: which notary is competent, notices and hearing of witnesses
-/

namespace SpanishLaw.Family.Wills

open SpanishLaw.Core

/-! ## Capacity and the personal nature of the will -/

inductive Form where
  | holograph
  | openWill       -- abierto, before a notary
  | closed
  deriving DecidableEq, Repr

/-- The testator at the time of the act. -/
structure Testator where
  age : Nat
  /-- Able to form or express a will then, if need be with means or support. -/
  canExpressWill : Bool
  /-- Able to read, by mechanical or technical means too if the person has a visual disability. -/
  canRead : Bool
  deriving DecidableEq, Repr

/-- [CC art. 662] «Pueden testar todos aquellos a quienes la ley no lo prohíbe expresamente.»
    [CC art. 663] «No pueden testar: 1.º La persona menor de catorce años. 2.º La persona que en el momento de testar no pueda conformar o
    expresar su voluntad ni aun con ayuda de medios o apoyos para ello.» -/
def Testator.capable (t : Testator) : Bool := decide (14 ≤ t.age) && t.canExpressWill

/-- [CC art. 688] «El testamento ológrafo solo podrá otorgarse por personas mayores de edad.»
    [CC art. 708] «No pueden hacer testamento cerrado las personas que no sepan o no puedan leer. Las personas con discapacidad visual podrán
    otorgarlo, utilizando medios mecánicos o tecnológicos que les permitan escribirlo y leerlo, siempre que se observen los restantes requisitos
    de validez establecidos en este Código.» -/
def Testator.mayUse (t : Testator) : Form → Bool
  | .holograph => t.capable && decide (18 ≤ t.age)
  | .openWill => t.capable
  | .closed => t.capable && t.canRead

/-- Which moment counts. [CC art. 666] «Para apreciar la capacidad del testador se atenderá únicamente al estado en que se halle al tiempo de
    otorgar el testamento.» -/
def capacityJudgedAt (act _death : Testator) (f : Form) : Bool := act.mayUse f

/-- A disability is no bar before a notary. [CC art. 665] «La persona con discapacidad podrá otorgar testamento cuando, a juicio del Notario, pueda
    comprender y manifestar el alcance de sus disposiciones.»
    [CC art. 685] «También deberá el Notario asegurarse de que, a su juicio, tiene el testador la capacidad legal necesaria para testar.» -/
def openWillWithDisability (notarySatisfied : Finding) : Bool := notarySatisfied.isEstablished

/-- The open will is the widest door: who may use another form may use it, and from fourteen to seventeen the holograph is shut. -/
theorem open_will_is_widest (t : Testator) (f : Form) (h : t.mayUse f = true) : t.mayUse .openWill = true := by
  cases f <;> simp_all [Testator.mayUse]

theorem no_holograph_before_eighteen (t : Testator) (h : t.age < 18) : t.mayUse .holograph = false := by
  simp [Testator.mayUse]; omega

/-- A will made by several persons in one instrument is void, in favour of each other or not, also if made abroad under a law that allows it.
    [CC art. 669] «No podrán testar dos o más personas mancomunadamente, o en un mismo instrumento, ya lo hagan en provecho recíproco, ya en
    beneficio de un tercero.»
    [CC art. 733] «No será válido en España el testamento mancomunado, prohibido por el artículo 669, que los españoles otorguen en país
    extranjero, aunque lo autoricen las leyes de la nación donde se hubiese otorgado.»
    Under a regional civil law the answer is `none`: it may allow joint wills. -/
def jointWillValid (law : CivilLaw) (testators : Nat) (_abroad : Bool) : Option Bool := law.answer (decide (testators ≤ 1))

theorem spouses_cannot_share_a_will (abroad : Bool) : jointWillValid .common 2 abroad = some false := rfl

/-- What a testator may want to leave to the decision of somebody else. -/
inductive Delegated where
  | makingTheWill
  | whetherNamedHeirsStay
  | sharesOfNamedHeirs
  | distributionAmongAClass
  | choiceWithinAClass
  deriving DecidableEq, Repr

/-- [CC art. 670] «El testamento es un acto personalísimo: no podrá dejarse su formación, en todo ni en parte, al arbitrio de un tercero, ni hacerse
    por medio de comisario o mandatario. Tampoco podrá dejarse al arbitrio de un tercero la subsistencia del nombramiento de herederos o
    legatarios, ni la designación de las porciones en que hayan de suceder cuando sean instituidos nominalmente.»
    [CC art. 671] «Podrá el testador encomendar a un tercero la distribución de las cantidades que deje en general a clases determinadas, como a los
    parientes, a los pobres o a los establecimientos de beneficencia, así como la elección de las personas o establecimientos a quienes aquéllas
    deban aplicarse.»
    The powers given to the spouse under art. 831 are in `Family/SuccessionAgreements`. -/
def mayDelegate : Delegated → Bool
  | .distributionAmongAClass | .choiceWithinAClass => true
  | _ => false

/-- What spoils the will as an act.
    [CC art. 673] «Será nulo el testamento otorgado con violencia, dolo o fraude.» -/
def voidForPressure (violence deceit fraud : Finding) : Bool :=
  violence.isEstablished || deceit.isEstablished || fraud.isEstablished

/-- Which sense governs a disposition. [CC art. 675] «Toda disposición testamentaria deberá entenderse en el sentido literal de sus palabras, a no
    ser que aparezca claramente que fue otra la voluntad del testador.» -/
def literalSenseGoverns (otherWillClear : Finding) : Bool := !otherWillClear.isEstablished

/-- A clause that forbids to contest the will.
    [CC art. 675] «El testador no puede prohibir que se impugne el testamento en los casos en que haya nulidad declarada por la ley.» For other grounds
    of attack the article says nothing. -/
def noContestClauseBinds (groundIsNullityByLaw : Bool) : Option Bool := if groundIsNullityByLaw then some false else none

/-! ## Witnesses -/

/-- How a person is attached to another. -/
inductive Tie where
  | none
  | spouse
  | blood (degree : Nat)
  | marriage (degree : Nat)
  deriving DecidableEq, Repr

/-- The circle of artt. 681 and 682: spouse, blood to the fourth degree, affinity to the second. -/
def Tie.close : Tie → Bool
  | .none => false
  | .spouse => true
  | .blood d => decide (d ≤ 4)
  | .marriage d => decide (d ≤ 2)

structure Witness where
  age : Nat
  understandsLanguage : Bool
  discernment : Bool
  tieToNotary : Tie
  worksForNotary : Bool
  /-- Named heir or legatee in the will. -/
  benefits : Bool
  /-- Closest tie to an heir or legatee of the will. -/
  tieToBeneficiary : Tie
  /-- The benefit is a legacy of a movable or a sum of little importance against the estate, and nothing else. -/
  smallLegacyOnly : Bool
  deriving DecidableEq, Repr

/-- Bars for every will. Without a notary (`epidemic`) sixteen years are enough and there is no notary to be related to.
    [CC art. 681] «No podrán ser testigos en los testamentos: Primero. Los menores de edad, salvo lo dispuesto en el artículo 701.» «Tercero. Los que no
    entiendan el idioma del testador. Cuarto. Los que no presenten el discernimiento necesario para desarrollar la labor testifical. Quinto. El
    cónyuge o los parientes dentro del cuarto grado de consanguinidad o segundo de afinidad del Notario autorizante y quienes tengan con éste
    relación de trabajo.»
    [CC art. 701] «ante tres testigos mayores de dieciséis años»
    [CC art. 683] «Para que un testigo sea declarado inhábil es necesario que la causa de su incapacidad exista al tiempo de otorgarse el
    testamento.» So the facts are those of that time. -/
def Witness.suitable (w : Witness) (epidemic : Bool) : Bool :=
  decide ((if epidemic then 16 else 18) ≤ w.age) && w.understandsLanguage && w.discernment && !w.tieToNotary.close && !w.worksForNotary

/-- Further bars for the open will.
    [CC art. 682] «En el testamento abierto tampoco podrán ser testigos los herederos y legatarios en él instituidos, sus cónyuges, ni los parientes de
    aquéllos, dentro del cuarto grado de consanguinidad o segundo de afinidad. No están comprendidos en esta prohibición los legatarios ni sus
    cónyuges o parientes cuando el legado sea de algún objeto mueble o cantidad de poca importancia con relación al caudal hereditario.» -/
def Witness.suitableForOpen (w : Witness) (epidemic : Bool) : Bool :=
  w.suitable epidemic && (w.smallLegacyOnly || (!w.benefits && !w.tieToBeneficiary.close))

/-- A cousin of the heir may not witness an open will, a cousin of the heir's spouse may: blood counts to the fourth degree, affinity to the
    second. -/
theorem cousin_of_the_heir :
    let w (t : Tie) : Witness := ⟨40, true, true, .none, false, false, t, false⟩
    (w (.blood 4)).suitableForOpen false = false ∧ (w (.marriage 4)).suitableForOpen false = true := by decide

/-! ## The holograph will -/

structure Holograph where
  whollyHandwritten : Bool
  signed : Bool
  /-- Year, month and day are stated. -/
  dated : Bool
  /-- Words struck out, corrected or between the lines that the testator did not approve under the signature. -/
  unapprovedCorrections : Bool
  deriving DecidableEq, Repr

inductive Validity where
  | valid
  | void
  /-- The text does not settle it; a court must. -/
  | open
  deriving DecidableEq, Repr

/-- Reading adopted: written by the testator means by hand; art. 706 says so in words for the closed will and art. 688 does not.
    [CC art. 688] «Para que sea válido este testamento deberá estar escrito todo él y firmado por el testador, con expresión del año, mes y día en que
    se otorgue. Si contuviese palabras tachadas, enmendadas o entre renglones, las salvará el testador bajo su firma. Los extranjeros podrán otorgar
    testamento ológrafo en su propio idioma.»
    [CC art. 687] «Será nulo el testamento en cuyo otorgamiento no se hayan observado las formalidades respectivamente establecidas en este
    capítulo.»
    The code answers `open` for corrections that were not approved: art. 687 taken by the letter voids the will, but art. 688 does not
    count the approval among the conditions of validity, and may mean that only those words fall. -/
def Holograph.validity (h : Holograph) (t : Testator) : Validity :=
  if !(t.mayUse .holograph && h.whollyHandwritten && h.signed && h.dated) then .void
  else if h.unapprovedCorrections then .open else .valid

/-- Papers to which a will refers need the same form. [CC art. 672] «Toda disposición que sobre institución de heredero, mandas o legados haga el
    testador, refiriéndose a cédulas o papeles privados que después de su muerte aparezcan en su domicilio o fuera de él, será nula si en las
    cédulas o papeles no concurren los requisitos prevenidos para el testamento ológrafo.» -/
def privatePaperCounts (h : Holograph) (t : Testator) : Validity := h.validity t

/-- A typed will signed and dated by hand is void as a holograph. -/
theorem typed_is_void (t : Testator) (s d u : Bool) : (Holograph.mk false s d u).validity t = .void := by
  simp [Holograph.validity]

/-- Last day to bring a holograph will to a notary.
    [CC art. 689] «El testamento ológrafo deberá protocolizarse, presentándolo, en los cinco años siguientes al fallecimiento del testador, ante
    Notario.»
    [BOE-A-1862-4073 art. 61] «No se admitirán las solicitudes que se presenten después de transcurridos cinco años desde el fallecimiento del
    testador.» -/
def holographUntil (death : Date) : Date := civilExpiry death (.years 5)

/-- Last day on which the holder of a holograph or closed will must present it without becoming liable for the damage.
    [CC art. 690] «La persona que tenga en su poder un testamento ológrafo deberá presentarlo ante Notario competente en los diez días siguientes a
    aquel en que tenga conocimiento del fallecimiento del testador. El incumplimiento de este deber le hará responsable de los daños y perjuicios que
    haya causado.»
    [CC art. 712] «La persona que tenga en su poder un testamento cerrado deberá presentarlo ante Notario competente en los diez días siguientes a
    aquel en que tenga conocimiento del fallecimiento del testador.» -/
def holderPresentsUntil (learnt : Date) : Date := civilExpiry learnt (.days 10)

/-- How the holder of a closed will kept it back, and what it costs.
    [CC art. 713] «El que con dolo deje de presentar el testamento cerrado que obre en su poder dentro del plazo fijado en el artículo anterior, además
    de la responsabilidad que en él se determina, perderá todo derecho a la herencia, si lo tuviere como heredero abintestato o como heredero o
    legatario por testamento.» «el que lo oculte, rompa o inutilice de otro modo, sin perjuicio de la responsabilidad criminal que proceda» -/
inductive Withheld where
  | presentedOn (learnt presented : Date)
  | notYetPresented (learnt today : Date)
  /-- Taken from the home or the keeper, hidden, broken or made useless; no time matters. -/
  | takenHiddenOrDestroyed
  deriving DecidableEq, Repr

/-- Reading adopted: deceit is asked for every act; for hiding and breaking the article does not repeat the word. -/
def holderLosesInheritance (closedWill : Bool) (deceit : Finding) (h : Withheld) : Bool :=
  closedWill && deceit.isEstablished && match h with
    | .presentedOn learnt day | .notYetPresented learnt day => decide (holderPresentsUntil learnt < day)
    | .takenHiddenOrDestroyed => true

/-- Who hides the closed will loses the inheritance even while the ten days run. -/
theorem hiding_needs_no_delay :
    holderLosesInheritance true .established .takenHiddenOrDestroyed = true ∧
    holderLosesInheritance true .established (.notYetPresented ⟨2026, 5, 1⟩ ⟨2026, 5, 11⟩) = false ∧
    holderLosesInheritance true .established (.notYetPresented ⟨2026, 5, 1⟩ ⟨2026, 5, 12⟩) = true := by decide

/-- The loss of the inheritance under art. 713 strikes who withholds a closed will. For the holograph art. 690 gives only damages; the
    holder is unworthy only if the acts of art. 756, no. 6, are found (`Family/Incapacity`). -/
theorem withheld_holograph (d : Finding) (h : Withheld) : holderLosesInheritance false d h = false := rfl

theorem holograph_deadlines :
    holographUntil ⟨2024, 2, 29⟩ = ⟨2029, 2, 28⟩ ∧ holderPresentsUntil ⟨2026, 12, 28⟩ = ⟨2027, 1, 7⟩ := by decide

/-! ## The open will before a notary -/

structure OpenWill where
  notaryMayActThere : Bool
  /-- Place, year, month, day and hour. -/
  placeDateHour : Bool
  readAloudAndApproved : Bool
  /-- The testator has no difficulty to read or hear the will, or the notary made sure by suitable means that it was understood. -/
  understood : Bool
  /-- Signed by the testator, or by a witness for one who declared that he or she cannot sign. -/
  signedByTestator : Bool
  signedByWitnessForTestator : Bool
  uninterrupted : Bool
  witnessesAsked : Bool
  suitableWitnesses : Nat
  deriving DecidableEq, Repr

/-- Witnesses needed. The testator who signs needs none, unless somebody asks.
    [CC art. 697] «Al acto de otorgamiento deberán concurrir dos testigos idóneos: 1.° Cuando el testador declare que no sabe o no puede firmar el
    testamento. 2.° Cuando el testador o el Notario lo soliciten.» -/
def OpenWill.witnessesNeeded (w : OpenWill) : Nat := if w.witnessesAsked || !w.signedByTestator then 2 else 0

/-- [CC art. 694] «El testamento abierto deberá ser otorgado ante Notario hábil para actuar en el lugar del otorgamiento. Sólo se exceptuarán de esta
    regla los casos expresamente determinados en esta misma Sección»
    [CC art. 695] «Redactado por este el testamento con arreglo a ella y con expresión del lugar, año, mes, día y hora de su otorgamiento y advertido
    el testador del derecho que tiene a leerlo por sí, lo leerá el Notario en alta voz para que el testador manifieste si está conforme con su
    voluntad. Si lo estuviere, será firmado en el acto por el testador que pueda hacerlo y, en su caso, por los testigos y demás personas que deban
    concurrir. Si el testador declara que no sabe o no puede firmar, lo hará por él y a su ruego uno de los testigos. Cuando el testador tenga
    dificultad o imposibilidad para leer el testamento o para oír la lectura de su contenido, el Notario se asegurará, utilizando los medios
    técnicos, materiales o humanos adecuados, de que el testador ha entendido la información y explicaciones necesarias y de que conoce que el
    testamento recoge fielmente su voluntad.»
    [CC art. 699] «Todas las formalidades expresadas en esta Sección se practicarán en un solo acto que comenzará con la lectura del testamento, sin
    que sea lícita ninguna interrupción, salvo la que pueda ser motivada por algún accidente pasajero.» A passing accident is no interruption
    for `uninterrupted`. -/
def OpenWill.valid (w : OpenWill) (t : Testator) : Bool :=
  t.mayUse .openWill && w.notaryMayActThere && w.placeDateHour && w.readAloudAndApproved && w.understood && w.uninterrupted &&
    (w.signedByTestator || w.signedByWitnessForTestator) && decide (w.witnessesNeeded ≤ w.suitableWitnesses)

/-- The testator who cannot sign needs two witnesses; one is not enough. -/
theorem cannot_sign_needs_two (w : OpenWill) (t : Testator) (h : w.signedByTestator = false) (hv : w.valid t = true) :
    2 ≤ w.suitableWitnesses := by
  simp only [OpenWill.valid, OpenWill.witnessesNeeded, h, Bool.and_eq_true, decide_eq_true_eq] at hv
  simpa using hv.2

/-! ## Wills without a notary in an emergency -/

inductive Emergency where
  | imminentDeath
  | epidemic
  deriving DecidableEq, Repr

/-- [CC art. 700] «Si el testador se hallare en peligro inminente de muerte, puede otorgarse el testamento ante cinco testigos idóneos, sin necesidad de
    Notario.»
    [CC art. 701] «En caso de epidemia puede igualmente otorgarse el testamento sin intervención de Notario ante tres testigos mayores de dieciséis
    años.» -/
def Emergency.witnessesNeeded : Emergency → Nat
  | .imminentDeath => 5
  | .epidemic => 3

structure EmergencyWill where
  kind : Emergency
  suitableWitnesses : Nat
  /-- The day on which the testator left the danger of death, or the epidemic ended; none if it had not. -/
  dangerOver : Option Date
  death : Date
  /-- The day on which somebody turned to the notary to have the will raised to a public deed. -/
  broughtToNotary : Option Date
  /-- The notary then raised it to a public deed and put it in the records. -/
  raisedToDeed : Bool
  deriving DecidableEq, Repr

/-- Last day on which the will still helps a testator who survived the danger.
    [CC art. 703] «quedará ineficaz si pasaren dos meses desde que el testador haya salido del peligro de muerte, o cesado la epidemia» -/
def lapsesAfter (dangerOver : Date) : Date := civilExpiry dangerOver (.months 2)

/-- Last day to turn to the notary. [CC art. 703] «Cuando el testador falleciere en dicho plazo, también quedará ineficaz el testamento si dentro de los
    tres meses siguientes al fallecimiento no se acude al Notario competente para que lo eleve a escritura pública, ya se haya otorgado por escrito,
    ya verbalmente.»
    [CC art. 704] «Los testamentos otorgados sin autorización del Notario serán ineficaces si no se elevan a escritura pública y se protocolizan en la
    forma prevenida en la legislación notarial.» -/
def emergencyNotaryUntil (death : Date) : Date := civilExpiry death (.months 3)

/-- The capacity of the testator (`Testator.mayUse .openWill`) is asked apart; here the witnesses see to it (art. 685). -/
def EmergencyWill.effective (w : EmergencyWill) : Bool :=
  w.raisedToDeed && decide (w.kind.witnessesNeeded ≤ w.suitableWitnesses) &&
  (match w.dangerOver with
    | none => true
    | some d => decide (w.death ≤ lapsesAfter d)) &&
  (match w.broughtToNotary with
    | none => false
    | some d => decide (d ≤ emergencyNotaryUntil w.death))

/-- Danger over on 31 December 2026: the will lasts until 28 February 2027. Death on that day keeps it alive until 28 May. -/
theorem emergency_example :
    let w (death brought : Date) : EmergencyWill := ⟨.imminentDeath, 5, some ⟨2026, 12, 31⟩, death, some brought, true⟩
    (w ⟨2027, 2, 28⟩ ⟨2027, 5, 28⟩).effective = true ∧ (w ⟨2027, 2, 28⟩ ⟨2027, 5, 29⟩).effective = false ∧
    (w ⟨2027, 3, 1⟩ ⟨2027, 3, 2⟩).effective = false := by decide

/-- A will before witnesses that nobody takes to a notary is worth nothing. -/
theorem emergency_needs_a_notary_in_the_end (w : EmergencyWill) (h : w.broughtToNotary = none) : w.effective = false := by
  simp [EmergencyWill.effective, h]

/-! ## The closed will -/

structure ClosedWill where
  handwrittenByTestator : Bool
  signedAtEnd : Bool
  /-- By the testator's own hand; if not, by another at the request of a testator who cannot sign, with the cause stated. -/
  signedByOwnHand : Bool
  /-- Signed on every sheet too. -/
  signedOnAllSheets : Bool
  electronic : Bool
  /-- The recognised electronic signature. -/
  electronicSignature : Bool
  /-- In a cover closed and sealed so that it cannot be taken out without breaking the cover. -/
  sealedCover : Bool
  /-- The testator appeared and declared that the envelope holds the will and how it is written and signed. -/
  declaredBeforeNotary : Bool
  /-- The record on the cover with all its statements, read and signed. -/
  recordOnCover : Bool
  testatorSignsRecord : Bool
  witnessesAsked : Bool
  suitableWitnesses : Nat
  deriving DecidableEq, Repr

/-- [CC art. 706] «El testamento cerrado habrá de ser escrito. Si lo escribiese por su puño y letra el testador pondrá al final su firma. Si estuviese
    escrito por cualquier medio técnico o por otra persona a ruego del testador, este pondrá su firma en todas sus hojas y al pie del testamento. Si el
    testamento se ha redactado en soporte electrónico, deberá firmarse con una firma electrónica reconocida. Cuando el testador no sepa o no
    pueda firmar, lo hará a su ruego al pie y en todas las hojas otra persona, expresando la causa de la imposibilidad.»
    Not modelled: corrections, which must be approved before the signature. -/
def ClosedWill.signedAsNeeded (w : ClosedWill) : Bool :=
  if w.electronic then w.electronicSignature
  else w.signedAtEnd && ((w.handwrittenByTestator && w.signedByOwnHand) || w.signedOnAllSheets)

/-- [CC art. 707] «El papel que contenga el testamento se pondrá dentro de una cubierta, cerrada y sellada de suerte que no pueda extraerse aquél sin
    romper ésta.» «Sobre la cubierta del testamento extenderá el Notario la correspondiente acta de su otorgamiento» «Si el testador declara que no
    sabe o no puede firmar, lo hará por él y a su ruego uno de los dos testigos idóneos que en este caso deben concurrir.» «Concurrirán al acto de
    otorgamiento dos testigos idóneos, si así lo solicitan el testador o el Notario.»
    [CC art. 715] «Es nulo el testamento cerrado en cuyo otorgamiento no se hayan observado las formalidades establecidas en esta sección» -/
def ClosedWill.validAsClosed (w : ClosedWill) (t : Testator) : Bool :=
  t.mayUse .closed && w.signedAsNeeded && w.sealedCover && w.declaredBeforeNotary && w.recordOnCover &&
    decide ((if w.witnessesAsked || !w.testatorSignsRecord then 2 else 0) ≤ w.suitableWitnesses)

/-- [CC art. 715] «Será válido, sin embargo, como testamento ológrafo, si todo él estuviere escrito y firmado por el testador y tuviere las demás
    condiciones propias de este testamento.» -/
def ClosedWill.validity (w : ClosedWill) (t : Testator) (dated unapproved : Bool) : Validity :=
  if w.validAsClosed t then .valid
  else (Holograph.mk (w.handwrittenByTestator && !w.electronic) (w.signedAtEnd && w.signedByOwnHand) dated unapproved).validity t

/-- A failed closed will is saved if it is a good holograph, and never for a testator under eighteen, whose closed will is otherwise as good as
    anybody's. -/
theorem failed_closed_will_of_a_minor (w : ClosedWill) (t : Testator) (d u : Bool) (h : w.validAsClosed t = false) (ha : t.age < 18) :
    w.validity t d u = .void := by
  have := no_holograph_before_eighteen t ha
  simp [ClosedWill.validity, h, Holograph.validity, this]

/-- A closed will that another person signed for the testator is never saved as a holograph. -/
theorem signed_by_another_is_no_holograph (w : ClosedWill) (t : Testator) (d u : Bool) (h : w.validAsClosed t = false)
    (hs : w.signedByOwnHand = false) : w.validity t d u = .void := by
  simp [ClosedWill.validity, h, Holograph.validity, hs]

/-- State in which a closed will is found. -/
structure FoundClosed where
  atTestatorsHome : Bool
  coverOrSealsBroken : Bool
  signaturesErased : Bool
  /-- Damage proved to be without the will or knowledge of the testator, or done under a grave disorder of mental health. -/
  damageNotWilled : Bool
  authenticityProved : Bool
  /-- Proved that the testator handed it over in that state. -/
  handedOverSo : Bool
  deriving DecidableEq, Repr

/-- [CC art. 742] «Se presume revocado el testamento cerrado que aparezca en el domicilio del testador con las cubiertas rotas o los sellos
    quebrantados, o borradas, raspadas o enmendadas las firmas que lo autoricen. El testamento será, sin embargo, válido cuando se probare haber
    ocurrido el desperfecto sin voluntad ni conocimiento del testador o hallándose este afectado por alteraciones graves en su salud mental; pero si
    apareciere rota la cubierta o quebrantados los sellos, será necesario probar además la autenticidad del testamento para su validez. Si el
    testamento se encontrare en poder de otra persona, se entenderá que el vicio procede de ella y no será aquél válido como no se pruebe su
    autenticidad, si estuvieren rota la cubierta o quebrantados los sellos; y si una y otros se hallaren íntegros, pero con las firmas borradas,
    raspadas o enmendadas, será válido el testamento, como no se justifique haber sido entregado el pliego en esta forma por el mismo testador.» -/
def FoundClosed.stands (f : FoundClosed) : Bool :=
  if !f.coverOrSealsBroken && !f.signaturesErased then true
  else if f.atTestatorsHome then f.damageNotWilled && (!f.coverOrSealsBroken || f.authenticityProved)
  else if f.coverOrSealsBroken then f.authenticityProved
  else !f.handedOverSo

/-- The same damage, with nothing proved: at home the will is presumed revoked, with another person erased signatures do not harm it. -/
theorem place_where_it_is_found :
    (FoundClosed.mk true false true false false false).stands = false ∧ (FoundClosed.mk false false true false false false).stands = true := by
  decide

/-! ## Special wills -/

/-- Wills in war and at sea, and the persons before whom they are made. -/
inductive Special where
  /-- On campaign, before an officer of at least the rank of captain; the sick before the chaplain or doctor, a detachment before its commander. -/
  | military
  /-- By word in battle or near danger of war; also in danger of shipwreck. -/
  | oralInAction
  /-- On a voyage at sea. -/
  | maritime
  deriving DecidableEq, Repr

/-- Two witnesses always.
    [CC art. 716] «En todos los casos de este artículo será siempre necesaria la presencia de dos testigos idóneos.»
    [CC art. 720] «podrá otorgarse testamento militar de palabra ante dos testigos»
    [CC art. 722] «con asistencia de dos testigos idóneos» «uno de ellos, por lo menos, ha de poder firmar» -/
def Special.witnessesNeeded : Special → Nat := fun _ => 2

/-- What ends the special situation: the testator left the campaign, or landed where an ordinary will can be made, or was saved from the
    danger. -/
structure SpecialWill where
  kind : Special
  suitableWitnesses : Nat
  situationEnded : Option Date
  death : Date
  /-- The oral will was put in form by the witnesses before the judicial officer with the army. -/
  formalised : Bool
  deriving DecidableEq, Repr

/-- Last day of the will after the end of the situation.
    [CC art. 719] «Los testamentos mencionados en el artículo 716 caducarán cuatro meses después que el testador haya dejado de estar en campaña.»
    [CC art. 730] «caducarán pasados cuatro meses, contados desde que el testador desembarque en un punto donde pueda testar en la forma
    ordinaria» -/
def specialLapsesAfter (ended : Date) : Date := civilExpiry ended (.months 4)

/-- [CC art. 720] «Pero este testamento quedará ineficaz si el testador se salva del peligro en cuya consideración testó. Aunque no se salvare, será
    ineficaz el testamento si no se formaliza por los testigos ante el Auditor de guerra o funcionario de justicia que siga al ejército»
    [CC art. 731] «Si hubiera peligro de naufragio, será aplicable a las tripulaciones y pasajeros de los buques de guerra o mercantes lo dispuesto en
    el artículo 720.» -/
def SpecialWill.effective (w : SpecialWill) : Bool :=
  decide (w.kind.witnessesNeeded ≤ w.suitableWitnesses) &&
  match w.kind with
  | .oralInAction => w.situationEnded.isNone && w.formalised
  | _ => match w.situationEnded with
    | none => true
    | some d => decide (w.death ≤ specialLapsesAfter d)

/-- The oral will of the battle dies with the danger; the written one of the campaign lasts four months more. -/
theorem after_the_war :
    let w (k : Special) : SpecialWill := ⟨k, 2, some ⟨2026, 5, 31⟩, ⟨2026, 9, 30⟩, true⟩
    (w .military).effective = true ∧ (w .oralInAction).effective = false := by decide

/-- Danger of shipwreck and danger of death part ways. Art. 731 sends those at sea to art. 720, whose oral will falls as soon as the
    testator is saved, while the will before five witnesses in imminent danger of death still holds for two months after it. -/
theorem saved_from_shipwreck :
    (SpecialWill.mk .oralInAction 5 (some ⟨2026, 5, 1⟩) ⟨2026, 5, 2⟩ true).effective = false ∧
    (EmergencyWill.mk .imminentDeath 5 (some ⟨2026, 5, 1⟩) ⟨2026, 5, 2⟩ (some ⟨2026, 5, 10⟩) true).effective = true := by decide

/-- Forms open to a Spaniard outside Spain. -/
inductive Abroad where
  | formOfTheCountry
  | formOfTheFlagAtSea
  | holograph
  | consular
  deriving DecidableEq, Repr

/-- `localLawKnowsHolograph` does not matter.
    [CC art. 732] «Los españoles podrán testar fuera del territorio nacional sujetándose a las formas establecidas por las leyes del país en que se
    hallen.» «Podrán asimismo hacer testamento ológrafo, con arreglo al art. 688, aun en los países cuyas leyes no admitan dicho testamento.»
    [CC art. 734] «También podrán los españoles que se encuentren en país extranjero otorgar su testamento, abierto o cerrado, ante el funcionario
    diplomático o consular de España que ejerza funciones notariales en el lugar del otorgamiento.» -/
def formAbroadOpen (f : Abroad) (compliesWithItsRules _localLawKnowsHolograph : Bool) (testators : Nat) : Bool :=
  (match f with
    | .formOfTheCountry | .formOfTheFlagAtSea | .holograph | .consular => compliesWithItsRules) && decide (testators ≤ 1)

/-- No form of any country saves a joint will. -/
theorem no_joint_will_abroad (f : Abroad) (c l : Bool) : formAbroadOpen f c l 2 = false := by cases f <;> cases c <;> rfl

/-! ## Revocation -/

/-- A clause by which the testator tries to bind the future.
    [CC art. 737] «Todas las disposiciones testamentarias son esencialmente revocables, aunque el testador exprese en el testamento su voluntad o
    resolución de no revocarlas. Se tendrán por no puestas las cláusulas derogatorias de las disposiciones futuras, y aquellas en que ordene el
    testador que no valga la revocación del testamento si no la hiciere con ciertas palabras o señales.» -/
inductive SelfBinding where
  | promiseNotToRevoke
  | futureDispositionsVoid
  | onlyWithCertainWords
  deriving DecidableEq, Repr

/-- What a testator does after a first will. -/
inductive Later where
  /-- A new will. `perfect`: valid in its form. `keepsEarlier`: it says that the earlier ones stand. -/
  | will (id : Nat) (perfect keepsEarlier : Bool)
  /-- A revocation in the form of a will, which may expressly bring an earlier will back. -/
  | revocation (inFormOfWill : Bool) (bringsBack : Option Nat)
  deriving DecidableEq, Repr

/-- The wills in force after one more act. Clauses of the earlier wills do not matter (art. 737).
    [CC art. 738] «El testamento no puede ser revocado en todo ni en parte sino con las solemnidades necesarias para testar.»
    [CC art. 739] «El testamento anterior queda revocado de derecho por el posterior perfecto, si el testador no expresa en éste su voluntad de que
    aquél subsista en todo o en parte. Sin embargo, el testamento anterior recobra su fuerza si el testador revoca después el posterior y declara
    expresamente ser su voluntad que valga el primero.»
    [CC art. 740] «La revocación producirá su efecto aunque el segundo testamento caduque por incapacidad del heredero o de los legatarios en él
    nombrados, o por renuncia de aquél o de éstos.» So whether the new heirs take is not asked.
    Not modelled: a will revoked or kept in part only; a revocation is taken to strike all wills in force. -/
def step (_clauses : List SelfBinding) (inForce : List Nat) : Later → List Nat
  | .will id perfect keeps => if !perfect then inForce else if keeps then inForce ++ [id] else [id]
  | .revocation form back => if form then back.toList else inForce

def inForce (clauses : List SelfBinding) : List Later → List Nat := List.foldl (step clauses) []

/-- Whatever the testator promised, the last perfect will that keeps nothing stands alone. -/
theorem last_will_stands_alone (cs : List SelfBinding) (acts : List Later) (id : Nat) :
    inForce cs (acts ++ [.will id true false]) = [id] := by
  simp [inForce, List.foldl_append, step]

/-- An act without the form of a will changes nothing. -/
theorem informal_act_changes_nothing (cs : List SelfBinding) (acts : List Later) (id : Nat) (k : Bool) (b : Option Nat) :
    inForce cs (acts ++ [.will id false k]) = inForce cs acts ∧ inForce cs (acts ++ [.revocation false b]) = inForce cs acts := by
  simp [inForce, List.foldl_append, step]

/-- To revoke the second will does not bring the first back by itself; an express word does. -/
theorem first_will_does_not_revive :
    inForce [] [.will 1 true false, .will 2 true false, .revocation true none] = [] ∧
    inForce [] [.will 1 true false, .will 2 true false, .revocation true (some 1)] = [1] := by decide

/-- [CC art. 741] «El reconocimiento de un hijo no pierde su fuerza legal aunque se revoque el testamento en que se hizo o éste no contenga otras
    disposiciones, o sean nulas las demás que contuviere.» -/
def recognitionStands (madeInValidForm _willRevoked : Bool) : Bool := madeInValidForm

/-- Whether a ground makes a will lapse. [CC art. 743] «Caducarán los testamentos, o serán ineficaces en todo o en parte las disposiciones
    testamentarias, sólo en los casos expresamente prevenidos en este Código.» So a will never lapses by mere age where the
    Code names no term, as it does in artt. 689, 703, 719 and 730. -/
def lapses (groundInCode : Bool) : Bool := groundInCode

end SpanishLaw.Family.Wills
