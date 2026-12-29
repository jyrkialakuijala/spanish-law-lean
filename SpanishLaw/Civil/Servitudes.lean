import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Sources

/-!
# Servitudes and distances between neighbours (*servidumbres*)

Kinds, how they arise and end, water, passage for enclosed land, party walls, windows and views, roofs, trees. Local orders often fix other distances;
regional civil law may answer instead.
Water law and roads for cattle are public law. Distances are in centimetres.

COVERS CC 530-604
LEFT OUT CC 536, 542, 598: servitudes by law and by will, what goes with the use, which rules fill the title
LEFT OUT CC 551: local orders on town and country, and agreements that change the servitudes of this title
LEFT OUT CC 547, 548, 549, 550: manner of use lost by time, common ownership of the dominant land, public servitudes
LEFT OUT CC 553, 554, 555, 556, 562, 563: river banks, dams, drawing water
LEFT OUT CC 560, 561: building over a water channel
LEFT OUT CC 571, 576, 578: local customs on party walls, demolition, buying in
LEFT OUT CC 588, 589: drains from an enclosed court; fortresses
LEFT OUT CC 595, 596: servitudes on land in usufruct or emphyteusis
LEFT OUT CC 600, 601, 602, 604: common pasture and wood
-/

namespace SpanishLaw.Civil.Servitudes

open SpanishLaw.Core

/-- What the code answers where the common civil law applies. -/
def commonLaw {α : Type} (l : CivilLaw) (a : α) : Option α := l.answer a

/-! ## Kinds -/

/-- [CC art. 530] «La servidumbre es un gravamen impuesto sobre un inmueble en beneficio de otro perteneciente a distinto dueño.» It can also be for
    persons: [CC art. 531] «en provecho de una o más personas, o de una comunidad, a quienes no pertenezca la finca gravada».
    [CC art. 532] «Continuas son aquellas cuyo uso es o puede ser incesante, sin la intervención de ningún hecho del hombre. Discontinuas son las que
    se usan a intervalos más o menos largos y dependen de actos del hombre. Aparentes, las que se anuncian y están continuamente a la vista por signos
    exteriores» -/
structure Kind where
  continuous : Bool
  apparent : Bool
  negative : Bool
  deriving DecidableEq, Repr

/-- A way used on foot, with visible tracks. -/
def way : Kind := ⟨false, true, false⟩

/-- A water channel. [CC art. 561] «la servidumbre de acueducto será considerada como continua y aparente, aun cuando no sea constante el paso del
    agua» -/
def waterChannel : Kind := ⟨true, true, false⟩

/-- A window with a view over the neighbour's land, in one's own wall. The code does not say of what kind it is. Reading adopted: negative, since it
    only forbids the neighbour to build in front. [CC art. 533] «negativa la que prohíbe al dueño del predio sirviente hacer algo que le sería lícito
    sin la servidumbre» -/
def viewFromOwnWall : Kind := ⟨true, true, true⟩

/-! ## How they arise -/

/-- By time only what is continuous and apparent. [CC art. 537] «Las servidumbres continuas y aparentes se adquieren en virtud de título o por
    prescripción de veinte años.»
    [CC art. 539] «Las servidumbres continuas no aparentes y las discontinuas, sean o no aparentes, sólo podrán adquirirse en virtud de título.» -/
def Kind.byPrescription (k : Kind) : Bool := k.continuous && k.apparent

/-- Day on which the servitude is acquired by time. `firstUse`: first day of the use over the land; `formalProhibition`: day of the formal act by
    which the neighbour was forbidden to do what he could lawfully do.
    [CC art. 538] «en las positivas, desde el día en que el dueño del predio dominante, o el que haya aprovechado la servidumbre, hubiera empezado a
    ejercerla sobre el predio sirviente; y en las negativas, desde el día en que el dueño del predio dominante hubiera prohibido, por un acto formal,
    al del sirviente la ejecución del hecho que sería lícito sin la servidumbre» -/
def Kind.acquiredOn (k : Kind) (firstUse : Date) (formalProhibition : Option Date) : Option Date :=
  if !k.byPrescription then none
  else if k.negative then formalProhibition.map (·.addYears 20)
  else some (firstUse.addYears 20)

/-- Nobody gets a way by walking it, however long: not in twenty years and not in a hundred. -/
theorem no_way_by_time (d : Date) (p : Option Date) : way.acquiredOn d p = none := rfl

/-- A window alone gives nothing by time either: without a formal prohibition the twenty years never start.
    It rests on the reading that a window in one's own wall is a negative servitude. -/
theorem window_alone_gives_nothing (d : Date) : viewFromOwnWall.acquiredOn d none = none := rfl

theorem prescription_examples :
    waterChannel.acquiredOn ⟨2006, 5, 1⟩ none = some ⟨2026, 5, 1⟩ ∧ viewFromOwnWall.acquiredOn ⟨1980, 1, 1⟩ (some ⟨2010, 3, 1⟩) = some ⟨2030, 3, 1⟩ := by decide

/-- What stands in for the title. `acquiredByTime`: by `Kind.acquiredOn`, so never for a way. [CC art. 540] «La falta de título constitutivo de las
    servidumbres que no pueden adquirirse por prescripción únicamente se puede suplir por la escritura de reconocimiento del dueño del predio sirviente,
    o por una sentencia firme.»
    [CC art. 541] «La existencia de un signo aparente de servidumbre entre dos fincas, establecido por el propietario de ambas, se considerará, si se
    enajenare una, como título para que la servidumbre continúe activa y pasivamente, a no ser que, al tiempo de separarse la propiedad de las dos
    fincas, se exprese lo contrario en el título de enajenación de cualquiera de ellas, o se haga desaparecer aquel signo antes del otorgamiento de la
    escritura.»
    [CC art. 594] «Todo propietario de una finca puede establecer en ella las servidumbres que tenga por conveniente, y en el modo y forma que bien le
    pareciere, siempre que no contravenga a las leyes ni al orden público.» -/
structure Grounds where
  title : Bool
  deedOfRecognition : Bool
  finalJudgment : Bool
  /-- One owner had both plots and left a visible sign. -/
  signLeftByCommonOwner : Bool
  /-- The deed of sale says the contrary, or the sign was removed before it. -/
  contraryInDeedOrSignRemoved : Bool
  deriving DecidableEq, Repr

def Grounds.exists (g : Grounds) (acquiredByTime : Bool) : Bool :=
  g.title || g.deedOfRecognition || g.finalJudgment || (g.signLeftByCommonOwner && !g.contraryInDeedOrSignRemoved) || acquiredByTime

/-- A way can exist without any deed: two plots of one owner, a visible path, sale of one of them in silence. -/
theorem silent_sale_creates_a_way : (⟨false, false, false, true, false⟩ : Grounds).exists false = true ∧
    (⟨false, false, false, true, true⟩ : Grounds).exists false = false := by decide

/-- On land of several owners all must agree. [CC art. 597] «La concesión hecha solamente por algunos quedará en suspenso hasta tanto que la otorgue
    el último de todos los partícipes o comuneros. Pero la concesión hecha por uno de los copropietarios separadamente de los otros obliga al
    concedente y a sus sucesores, aunque lo sean a título particular, a no impedir el ejercicio del derecho concedido.» -/
inductive Grant where
  | binding
  | suspended
  deriving DecidableEq, Repr

def grant (owners agreeing : Nat) : Grant := if owners ≤ agreeing then .binding else .suspended

/-! ## Use -/

/-- The servitude goes with the land and is not divided. [CC art. 534] «Las servidumbres son inseparables de la finca a la que activa o pasivamente
    pertenecen.»
    [CC art. 535] «Si el predio sirviente se divide entre dos o más, la servidumbre no se modifica y cada uno de ellos tiene que tolerarla en la parte
    que le corresponda.» -/
def passesToBuyer : Bool := true

/-- Works for the use are paid by the dominant land; several owners pay by the benefit of each. [CC art. 543] «El dueño del predio dominante podrá
    hacer, a su costa, en el predio sirviente las obras necesarias para el uso y conservación de la servidumbre, pero sin alterarla ni hacerla más
    gravosa.»
    [CC art. 544] «Si el dueño del predio sirviente se utilizare en algún modo de la servidumbre, estará obligado a contribuir a los gastos en la
    proporción antes expresada, salvo pacto en contrario.» That proportion is the benefit of each. The owner of the burdened land who promised to pay
    can free himself by giving the land up:
    [CC art. 599] «podrá librarse de esta carga abandonando su predio al dueño del dominante». -/
def servientOwnerPays (usesItToo agreedNotTo promised abandoned : Bool) : Bool := (usesItToo && !agreedNotTo) || (promised && !abandoned)

/-- Moving the servitude at the cost of the burdened land. [CC art. 545] «Sin embargo, si por razón del lugar asignado primitivamente, o de la forma
    establecida para el uso de la servidumbre, llegara ésta a ser muy incómoda al dueño del predio sirviente, o le privase de hacer en él obras,
    reparos o mejoras importantes, podrá variarse a su costa, siempre que ofrezca otro lugar o forma igualmente cómodos, y de suerte que no resulte
    perjuicio alguno al dueño del predio dominante» -/
def mayBeMoved (veryInconvenientOrBlocksWorks equallyConvenient harmsDominant : Bool) : Bool := veryInconvenientOrBlocksWorks && equallyConvenient && !harmsDominant

/-! ## How they end -/

/-- Day on which it ends by not being used. `lastUse`: for a discontinuous one; `contraryAct`: first act against a continuous one, for instance the
    window walled up.
    [CC art. 546] «Por el no uso durante veinte años. Este término principiará a contarse desde el día en que hubiera dejado de usarse la servidumbre
    respecto a las discontinuas; y desde el día en que haya tenido lugar un acto contrario a la servidumbre respecto a las continuas.» -/
def Kind.lostOn (k : Kind) (lastUse : Date) (contraryAct : Option Date) : Option Date :=
  if k.continuous then contraryAct.map (·.addYears 20) else some (lastUse.addYears 20)

/-- A water channel left dry is not lost while nobody acts against it; a way left unused is. -/
theorem disuse_differs (d : Date) : waterChannel.lostOn d none = none ∧ way.lostOn d none = some (d.addYears 20) := ⟨rfl, rfl⟩

/-- Other ends. [CC art. 546] «Por reunirse en una misma persona la propiedad del predio dominante y la del sirviente.» «Cuando los predios vengan a
    tal estado que no pueda usarse de la servidumbre; pero ésta revivirá si después el estado de los predios permitiera usar de ella, a no ser que
    cuando sea posible el uso, haya transcurrido el tiempo suficiente para la prescripción» «Por llegar el día o realizarse la condición, si la
    servidumbre fuera temporal o condicional.» «Por la renuncia del dueño del predio dominante.» «Por la redención convenida entre el dueño del predio
    dominante y el del sirviente.» -/
def revives (impossibleSince usableAgain : Date) : Prop := usableAgain < impossibleSince.addYears 20

instance (a b : Date) : Decidable (revives a b) := inferInstanceAs (Decidable (_ < _))

/-! ## Passage for enclosed land -/

/-- Why the land has no way out. -/
inductive Enclosure where
  /-- It is enclosed by the land of others. -/
  | byOthers
  /-- It became enclosed by a sale, exchange or partition, among the plots of the seller, exchanger or co-owner. -/
  | byTransfer
  deriving DecidableEq, Repr

/-- What the neighbour gets, in cents. [CC art. 564] «El propietario de una finca o heredad, enclavada entre otras ajenas y sin salida a camino
    público, tiene derecho a exigir paso por las heredades vecinas, previa la correspondiente indemnización. Si esta servidumbre se constituye de
    manera que pueda ser continuo su uso para todas las necesidades del predio dominante estableciendo una vía permanente, la indemnización consistirá
    en el valor del terreno que se ocupe y en el importe de los perjuicios que se causen en el predio sirviente. Cuando se limite al paso necesario
    para el cultivo de la finca enclavada entre otras y para la extracción de sus cosechas a través del predio sirviente sin vía permanente, la
    indemnización consistirá en el abono del perjuicio que ocasione este gravamen.»
    [CC art. 567] «Si adquirida una finca por venta, permuta o partición, quedare enclavada entre otras del vendedor, permutante o copartícipe, éstos
    están obligados a dar paso sin indemnización, salvo pacto en contrario.» -/
def passageCompensation (e : Enclosure) (agreedPrice : Option NatCents) (permanentWay : Bool) (landValue damage : NatCents) : NatCents :=
  match e with
  | .byTransfer => agreedPrice.getD 0
  | .byOthers => if permanentWay then landValue + damage else damage

/-- A buyer left without a way pays nothing to the seller, unless they agreed otherwise. -/
theorem seller_gives_way_for_free (p : Bool) (v d : NatCents) : passageCompensation .byTransfer none p v d = 0 := rfl

theorem passage_examples :
    passageCompensation .byOthers none true (euros 4000) (euros 500) = euros 4500 ∧
    passageCompensation .byOthers none false (euros 4000) (euros 500) = euros 500 := by decide

/-- One possible line of passage: damage to the burdened land, and length to the road. -/
structure Line where
  damage : NatCents
  lengthCm : Nat
  deriving DecidableEq, Repr

/-- Where the way runs: least damage first, then the shortest.
    [CC art. 565] «La servidumbre de paso debe darse por el punto menos perjudicial al predio sirviente y, en cuanto fuere conciliable con esta regla,
    por donde sea menor la distancia del predio dominante al camino público.» Its width: [CC art. 566] «La anchura de la servidumbre de paso será la
    que baste a las necesidades del predio dominante.» -/
def Line.better (a b : Line) : Prop := a.damage < b.damage ∨ (a.damage = b.damage ∧ a.lengthCm ≤ b.lengthCm)

instance (a b : Line) : Decidable (a.better b) := inferInstanceAs (Decidable (_ ∨ _))

/-- The shorter way does not win against the less harmful one. -/
theorem less_damage_beats_shorter : (⟨100, 90000⟩ : Line).better ⟨101, 100⟩ ∧ ¬ (⟨101, 100⟩ : Line).better ⟨100, 90000⟩ := by decide

/-- End of the forced passage, on demand and with the money given back.
    [CC art. 568] «Si el paso concedido a una finca enclavada deja de ser necesario por haberla reunido su dueño a otra que esté contigua al camino
    público, el dueño del predio sirviente podrá pedir que se extinga la servidumbre, devolviendo lo que hubiera recibido por indemnización. Lo mismo
    se entenderá en el caso de abrirse un nuevo camino que dé acceso a la finca enclavada.» -/
def passageMayBeEnded (forcedByEnclosure joinedToLandOnRoadOrNewRoad compensationReturned : Bool) : Bool := forcedByEnclosure &&
    joinedToLandOnRoadOrNewRoad && compensationReturned

/-- A way by contract stays although it is no longer needed. -/
theorem agreed_way_stays (a b : Bool) : passageMayBeEnded false a b = false := rfl

/-- Passing materials or a scaffold over the neighbour's land. [CC art. 569] «Si fuere indispensable para construir o reparar algún edificio pasar
    materiales por predio ajeno, o colocar en él andamios u otros objetos para la obra, el dueño de este predio está obligado a consentirlo,
    recibiendo la indemnización correspondiente al perjuicio que se le irrogue.» -/
def scaffoldMustBeTolerated (indispensable : Bool) : Bool := indispensable

/-- Widest cattle ways, in centimetres. [CC art. 570] «Sin perjuicio de los derechos legítimamente adquiridos, la cañada no podrá exceder en todo caso
    de la anchura de 75 metros, el cordel de 37 metros 50 centímetros, y la vereda de 20 metros.» A new forced one: «En este caso la anchura no podrá
    exceder de 10 metros.» -/
def cattleWayMaxCm : List (String × Nat) := [("cañada", 7500), ("cordel", 3750), ("vereda", 2000), ("new", 1000)]

/-! ## Water -/

/-- Water that runs down by nature must be taken. [CC art. 552] «Los predios inferiores están sujetos a recibir las aguas que, naturalmente y sin obra
    del hombre, descienden de los predios superiores, así como la tierra o piedra que arrastran en su curso. Ni el dueño del predio inferior puede
    hacer obras que impidan esta servidumbre, ni el del superior obras que la graven.» Roofs: [CC art. 586] «El propietario de un edificio está
    obligado a construir sus tejados o cubiertas de manera que las aguas pluviales caigan sobre su propio suelo o sobre la calle o sitio público, y no
    sobre el suelo del vecino.» A roof that already may drip on the neighbour does not stop him from building: [CC art. 587] «podrá edificar
    recibiendo las aguas sobre su propio tejado o dándoles otra salida». -/
def mustTakeWater (byNature workMakesItWorse : Bool) : Bool := byNature && !workMakesItWorse

/-- Leading water across the land between; the neighbours below on whom water seeps or falls are compensated too. [CC art. 557] «Todo el que quiera
    servirse del agua de que puede disponer para una finca suya, tiene derecho a hacerla pasar por los predios intermedios, con obligación de indemnizar
    a sus dueños»
    [CC art. 558] «A justificar que puede disponer del agua y que ésta es suficiente para el uso a que la destina.» «A demostrar que el paso que
    solicita es el más conveniente y menos oneroso para tercero.»
    [CC art. 559] «No puede imponerse la servidumbre de acueducto para objeto de interés privado sobre edificios, ni sus patios o dependencias, ni sobre
    jardines o huertas ya existentes.» -/
def channelMayBeForced (waterAvailableAndEnough bestAndLeastBurdensomeLine compensated overBuildingYardOrGarden privateInterest : Bool) : Bool :=
  waterAvailableAndEnough && bestAndLeastBurdensomeLine && compensated && !(overBuildingYardOrGarden && privateInterest)

/-! ## Party walls -/

/-- Where a wall between two plots stands. -/
inductive Wall where
  /-- Between adjoining buildings, up to the common height. -/
  | betweenBuildings
  /-- Between gardens or yards. -/
  | betweenGardens
  /-- Fence, hedge or ditch between farm plots. -/
  | fenceOrDitch
  /-- Above the common height of the buildings. -/
  | aboveCommonHeight
  deriving DecidableEq, Repr

/-- Whether it is presumed a party wall (*medianería*).
    [CC art. 572] «Se presume la servidumbre de medianería mientras no haya un título o signo exterior o prueba en contrario: 1.º En las paredes
    divisorias de los edificios contiguos hasta el punto común de elevación. 2.º En las paredes divisorias de los jardines o corrales sitos en poblado
    o en el campo. 3.º En las cercas, vallados y setos vivos que dividen los predios rústicos.»
    [CC art. 573] «Cuando en las paredes divisorias de los edificios haya ventanas o huecos abiertos.» «Cuando resulte construida toda la pared sobre
    el terreno de una de las fincas» «Cuando sufra las cargas de carreras, pisos y armaduras de una de las fincas, y no de la contigua.» «En todos
    estos casos, la propiedad de las paredes, vallados o setos se entenderá que pertenece exclusivamente al dueño de la finca o heredad que tenga a su
    favor la presunción»
    [CC art. 574] «Las zanjas o acequias abiertas entre las heredades se presumen también medianeras, si no hay título o signo que demuestre lo
    contrario.» -/
def presumedCommon (w : Wall) (titleSignOrProofAgainst : Bool) : Bool := decide (w ≠ .aboveCommonHeight) && !titleSignOrProofAgainst

/-- Costs by share, unless the share is given up, which is not possible for a wall that carries one's own building.
    [CC art. 575] «se costeará por todos los dueños de las fincas que tengan a su favor la medianería, en proporción al derecho de cada uno. Sin
    embargo, todo propietario puede dispensarse de contribuir a esta carga renunciando a la medianería, salvo el caso en que la pared medianera
    sostenga un edificio suyo.» -/
def wallCost (cost : NatCents) (shareBps : BasisPoints) (renounced carriesOwnBuilding : Bool) : NatCents := if renounced && !carriesOwnBuilding then
    0 else applyBpsFloor cost shareBps

/-- Raising the wall needs no consent, building against it does.
    [CC art. 577] «Todo propietario puede alzar la pared medianera, haciéndolo a sus expensas e indemnizando los perjuicios que se ocasionen con la
    obra, aunque sean temporales.» «Si la pared medianera no pudiese resistir la mayor elevación, el propietario que quiera levantarla tendrá obligación de
    reconstruirla a su costa»
    [CC art. 579] «Para usar el medianero de este derecho ha de obtener previamente el consentimiento de los demás interesados en la medianería; y si
    no lo obtuviere, se fijarán por peritos las condiciones necesarias para que la nueva obra no perjudique a los derechos de aquéllos.»
    [CC art. 580] «Ningún medianero puede sin consentimiento del otro abrir en pared medianera ventana ni hueco alguno.» -/
inductive WallUse where
  | raise
  | leanOrInsertBeams
  | openWindow
  deriving DecidableEq, Repr

/-- `expertsFixedConditions` replaces a refused consent for beams, never for a window. -/
def WallUse.allowed (u : WallUse) (consent expertsFixedConditions : Bool) : Bool :=
  match u with
  | .raise => true
  | .leanOrInsertBeams => consent || expertsFixedConditions
  | .openWindow => consent

theorem window_in_party_wall (e : Bool) : WallUse.openWindow.allowed false e = false := rfl

/-! ## Windows and views -/

/-- An opening in one's own wall. -/
inductive Opening where
  /-- For light only, without a view: at the height of the ceiling beams or next to the ceiling, with an iron grate let into the wall and a wire net; width
      and height. -/
  | light (widthCm heightCm : Nat) (nearCeiling grateAndNet : Bool)
  /-- Window with a straight view, balcony or other projection. -/
  | straight
  /-- View to the side. -/
  | oblique
  deriving DecidableEq, Repr

/-- Whether it is lawful at a distance from the boundary. The limits of art. 581 (size, height, grate) are for a wall that adjoins the land of another,
    those of art. 582 for openings with a view. So the code says nothing of an opening for light only that does not keep art. 581, in a wall that stands
    back less than two metres: `none`. Readings adopted: in an adjoining wall what art. 581 does not permit is forbidden; and from two metres on, or
    across a public way, where even a window with a view is free, an opening for light is free too, whatever its size, height or grate. Straight views
    are measured from the outer face of the wall, or from the edge of the balcony; oblique ones from the boundary line. `acrossPublicWay`: a public road
    or street lies between.
    [CC art. 581] «El dueño de una pared no medianera, contigua a finca ajena, puede abrir en ella ventanas o huecos para recibir luces a la altura de
    las carreras, o inmediatos a los techos, y de las dimensiones de 30 centímetros en cuadro, y, en todo caso, con reja de hierro remetida en la pared
    y con red de alambre.»
    [CC art. 582] «No se puede abrir ventanas con vistas rectas, ni balcones u otros voladizos semejantes, sobre la finca del vecino, si no hay dos
    metros de distancia entre la pared en que se construyan y dicha propiedad. Tampoco pueden tenerse vistas de costado u oblicuas sobre la misma
    propiedad, si no hay 60 centímetros de distancia.»
    [CC art. 583] «se contarán en las vistas rectas desde la línea exterior de la pared en los huecos en que no haya voladizos, desde la línea de éstos
    donde los haya, y para las oblicuas desde la línea de separación de las dos propiedades»
    [CC art. 584] «Lo dispuesto en el artículo 582 no es aplicable a los edificios separados por una vía pública.» -/
def Opening.lawful (o : Opening) (distanceCm : Nat) (acrossPublicWay rightAcquired : Bool) : Option Bool :=
  if acrossPublicWay || rightAcquired then some true
  else match o with
  | .light w h near net =>
    if (w ≤ 30 ∧ h ≤ 30 ∧ near = true ∧ net = true) ∨ 200 ≤ distanceCm then some true
    else if distanceCm = 0 then some false else none
  | .straight => some (decide (200 ≤ distanceCm))
  | .oblique => some (decide (60 ≤ distanceCm))

/-- What is lawful near is lawful farther away. -/
theorem farther_is_no_worse (o : Opening) (a b : Nat) (h : a ≤ b) (p r : Bool) (k : o.lawful a p r = some true) : o.lawful b p r = some true := by
  unfold Opening.lawful at *
  by_cases pub : (p || r) = true
  · simp [pub]
  · simp only [pub] at k ⊢
    cases o with
    | light w g near net =>
      by_cases c : (w ≤ 30 ∧ g ≤ 30 ∧ near = true ∧ net = true) ∨ 200 ≤ a
      · have c' : (w ≤ 30 ∧ g ≤ 30 ∧ near = true ∧ net = true) ∨ 200 ≤ b := c.imp id fun x => Nat.le_trans x h
        simp [c']
      · by_cases z : a = 0 <;> simp [c, z] at k
        all_goals simp_all
    | straight => simp at k ⊢; omega
    | oblique => simp at k ⊢; omega

theorem opening_examples :
    Opening.straight.lawful 200 false false = some true ∧ Opening.straight.lawful 199 false false = some false ∧
    Opening.straight.lawful 50 true false = some true ∧ Opening.oblique.lawful 60 false false = some true := by decide

/-- A light of 30 by 30 centimetres is lawful in the wall on the boundary, one of 40 is not. A metre back the code is silent on the larger one, two metres
    back it is free. -/
theorem light_examples :
    (Opening.light 30 30 true true).lawful 0 false false = some true ∧ (Opening.light 40 30 true true).lawful 0 false false = some false ∧
    (Opening.light 40 30 true true).lawful 100 false false = none ∧ (Opening.light 40 30 true true).lawful 200 false false = some true := by decide

/-- A small window for light is only tolerated: the neighbour can cover it.
    [CC art. 581] «Sin embargo, el dueño de la finca o propiedad contigua a la pared en que estuvieren abiertos los huecos podrá cerrarlos si adquiere
    la medianería y no se hubiera pactado lo contrario. También podrá cubrirlos edificando en su terreno o levantando pared contigua a la que tenga
    dicho hueco o ventana.» -/
def neighbourMayCover (servitudeAcquired : Bool) : Bool := !servitudeAcquired

/-- Closest distance at which the neighbour may build when a right to views was acquired. [CC art. 585] «Cuando por cualquier título se hubiere
    adquirido derecho a tener vistas directas, balcones o miradores sobre la propiedad colindante, el dueño del predio sirviente no podrá edificar a
    menos de tres metros de distancia, tomándose la medida de la manera indicada en el artículo 583» Without such a right the code gives no distance. -/
def buildingDistanceCm (rightToViews : Bool) : Nat := if rightToViews then 300 else 0

/-! ## Trees and dangerous works -/

/-- Least distance of a tree from the boundary; `local`: what orders or local custom say.
    [CC art. 591] «No se podrá plantar árboles cerca de una heredad ajena sino a la distancia autorizada por las ordenanzas o la costumbre del lugar,
    y, en su defecto, a la de dos metros de la línea divisoria de las heredades si la plantación se hace de árboles altos, y a la de 50 centímetros si
    la plantación es de arbustos o árboles bajos. Todo propietario tiene derecho a pedir que se arranquen los árboles que en adelante se plantaren a
    menor distancia de su heredad.» -/
def treeDistanceCm (localRule : Option Nat) (tall : Bool) : Nat := localRule.getD (if tall then 200 else 50)

/-- Whether the neighbour can have the tree torn out. -/
def mayDemandRemoval (localRule : Option Nat) (tall : Bool) (distanceCm : Nat) : Bool := decide (distanceCm < treeDistanceCm localRule tall)

theorem tree_examples :
    mayDemandRemoval none true 199 = true ∧ mayDemandRemoval none true 200 = false ∧ mayDemandRemoval none false 50 = false ∧
    mayDemandRemoval (some 300) true 250 = true := by decide

/-- Branches and roots that cross over. [CC art. 592] «Si las ramas de algunos árboles se extendieren sobre una heredad, jardines o patios vecinos,
    tendrá el dueño de éstos derecho a reclamar que se corten en cuanto se extiendan sobre su propiedad, y si fueren las raíces de los árboles vecinos
    las que se extendiesen en suelo de otro, el dueño del suelo en que se introduzcan podrá cortarlas por sí mismo dentro de su heredad.» -/
inductive Remedy where
  | demandThatOwnerCuts
  | cutOneself
  deriving DecidableEq, Repr

def crossing (isRoot : Bool) : Remedy := if isRoot then .cutOneself else .demandThatOwnerCuts

/-- Branches may not be cut by one's own hand, roots may, whatever the distance of the tree. -/
theorem branches_and_roots : crossing false = .demandThatOwnerCuts ∧ crossing true = .cutOneself := ⟨rfl, rfl⟩

/-- Trees in a common hedge. [CC art. 593] «cualquiera de los dueños tiene derecho a exigir su derribo. Exceptúanse los árboles que sirvan de mojones,
    los cuales no podrán arrancarse sino de común acuerdo entre los colindantes.» -/
def hedgeTreeMayBeFelled (boundaryMark bothAgree : Bool) : Bool := !boundaryMark || bothAgree

/-- Wells, furnaces, stables, dangerous plants near a wall. [CC art. 590] «sin guardar las distancias prescritas por los reglamentos y usos del lugar,
    y sin ejecutar las obras de resguardo necesarias» «A falta de reglamento se tomarán las precauciones que se juzguen necesarias, previo dictamen
    pericial, a fin de evitar todo daño a las heredades o edificios vecinos.» The code gives no distance: `none` without a local rule. -/
def dangerousWorkDistanceCm (localRule : Option Nat) : Option Nat := localRule

/-- A tree that threatens to fall. [CC art. 390] «Cuando algún árbol corpulento amenazare caerse de modo que pueda causar perjuicios a una finca ajena
    o a los transeúntes por una vía pública o particular, el dueño del árbol está obligado a arrancarlo y retirarlo; y si no lo verificare, se hará a
    su costa por mandato de la Autoridad.» -/
def dangerousTreeMustGo (threatensToFall mayHarm : Bool) : Bool := threatensToFall && mayHarm

/-! ## Pasture -/

/-- Capital to buy off a servitude of pasture. [CC art. 603] «A falta de convenio, se fijará el capital para la redención sobre la base del 4 por 100
    del valor anual de los pastos, regulado por tasación pericial.» `literal`: four per cent *of the yearly value*; otherwise the capital of which the yearly
    value is four per cent, twenty-five years of pasture. -/
def redemption (literal : Bool) (yearlyValue : NatCents) : NatCents := if literal then yearlyValue * 4 / 100 else yearlyValue * 100 / 4

/-- FINDING: by the letter the price to buy off a pasture is a trifle, two weeks of its yearly value. Meant is presumably the capital that yields that value at
    four per cent. The two readings differ by a factor of 625, and the words of the article fit the first. -/
theorem redemption_readings : redemption true (euros 1000) = euros 40 ∧ redemption false (euros 1000) = euros 25000 := by decide

end SpanishLaw.Civil.Servitudes
