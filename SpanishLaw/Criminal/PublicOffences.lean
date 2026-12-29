import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.Extinction

/-!
# Offences against workers, planning, environment, customs and public administration

COVERS LO:1995:10 311-317, 318, 318-bis, 319, 325, 326-327, 331, 404, 419-424, 426, 428-430, 432, 432-bis, 436, 438-bis, 439
COVERS LO:1995:12 2, 3
LEFT OUT LO:1995:10 318-ter, 320, 326-bis, 328-330: not modelled
LEFT OUT LO:1995:10 131: the rules of limitation, in Criminal/Extinction
LEFT OUT LECRIM 17: joint trial of connected offences, and the other cases of connection
LEFT OUT LO:1995:10 433, 434, 435: other uses of public money, the reduction for repair or cooperation, and who else is bound
LEFT OUT LO:1995:10 311, 311-bis, 312, 313, 318-bis, 319, 325, 326, 428, 429, 430, 432, 436, 439: qualified forms, demolition, publicity and other paragraphs beyond the words quoted
LEFT OUT LO:1995:12 2: the list of customs operations; lit. e) of the first list and its exception
LEFT OUT LO:1995:12 3: which half of the penalty applies, and the company penalties
-/

namespace SpanishLaw.Criminal.PublicOffences

open SpanishLaw.Core SpanishLaw.Criminal.Punishment SpanishLaw.Criminal.Extinction

abbrev Penalties := List (Kind × Range)

private def p (a b : Nat) : Kind × Range := (.prison, .ofMonths a b)
private def f (a b : Nat) : Kind × Range := (.fine, .ofMonths a b)
private def dis (a b : Nat) : Kind × Range := (.specialDisqualification, .ofYears a b)

/-! ## Workers -/

/-- Workers employed at once without registration in social security, or without the work permit they need.
    [LO:1995:10 art. 311] «Los que den ocupación simultáneamente a una pluralidad de trabajadores sin comunicar su alta en el régimen de la Seguridad Social que corresponda o, en su caso, sin haber obtenido la correspondiente autorización de trabajo, siempre que el número de trabajadores afectados sea al menos de: a) el veinticinco por ciento, en las empresas o centros de trabajo que ocupen a
    más de cien trabajadores, b) el cincuenta por ciento, en las empresas o centros de trabajo que ocupen a más de diez trabajadores y no más de cien, o c) la totalidad de los mismos, en las empresas o centros de trabajo que ocupen a más de cinco y no más de diez trabajadores.» -/
def unregisteredWorkers (affected all : Nat) : Prop :=
  2 ≤ affected ∧ affected ≤ all ∧
  ((100 < all ∧ all ≤ 4 * affected) ∨ (10 < all ∧ all ≤ 100 ∧ all ≤ 2 * affected) ∨ (5 < all ∧ all ≤ 10 ∧ affected = all))
instance (a b : Nat) : Decidable (unregisteredWorkers a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- FINDING: a business of five or fewer cannot commit this offence of number 3, not even with every worker undeclared. With ten workers all ten are needed, with eleven only six; with a hundred, fifty; with a hundred and one, twenty-six. -/
theorem unregistered_steps :
    ¬ unregisteredWorkers 5 5 ∧ unregisteredWorkers 6 6 ∧ ¬ unregisteredWorkers 9 10 ∧ unregisteredWorkers 10 10 ∧ unregisteredWorkers 6 11
    ∧ ¬ unregisteredWorkers 49 100 ∧ unregisteredWorkers 26 101 := by decide

theorem small_business_never (a n : Nat) (h : n ≤ 5) : ¬ unregisteredWorkers a n := by simp only [unregisteredWorkers]; omega

/-- The conducts of art. 311. -/
structure Employment where
  /-- Terms that harm, suppress or restrict rights given by law, collective agreement or contract. -/
  restrictsRights : Finding
  deceitOrNeed : Finding
  /-- Workers under contracts that are not contracts of employment. -/
  falseSelfEmployment : Bool
  illegalTerms : Finding
  keptAfterOrderOrSanction : Bool
  affected : Nat
  all : Nat
  violence : Bool
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 311] «Los que, mediante engaño o abuso de situación de necesidad, impongan a los trabajadores a su servicio condiciones laborales o de Seguridad Social que perjudiquen, supriman o restrinjan los derechos que tengan reconocidos por disposiciones legales, convenios colectivos o contrato individual. 2.º Los que impongan condiciones ilegales a sus trabajadores mediante su
    contratación bajo fórmulas ajenas al contrato de trabajo, o las mantengan en contra de requerimiento o sanción administrativa.» -/
def Employment.criminal (e : Employment) : Prop :=
  (e.restrictsRights.isEstablished = true ∧ e.deceitOrNeed.isEstablished = true)
  ∨ (e.illegalTerms.isEstablished = true ∧ (e.falseSelfEmployment = true ∨ e.keptAfterOrderOrSanction = true))
  ∨ unregisteredWorkers e.affected e.all
instance (e : Employment) : Decidable e.criminal := inferInstanceAs (Decidable (_ ∨ _))

/-- [LO:1995:10 art. 311] «Serán castigados con las penas de prisión de seis meses a seis años y multa de seis a doce meses» «con violencia o intimidación se impondrán las penas superiores en grado» -/
def Employment.penalties (e : Employment) : Penalties :=
  if ¬ e.criminal then []
  else if e.violence then [(.prison, higher .prison (.ofMonths 6 72)), (.fine, higher .fine (.ofMonths 6 12))] else [p 6 72, f 6 12]

/-- Imposing terms below the collective agreement is not by itself a crime: deceit or abuse of need is asked for. The clause is void in labour law all the same. -/
theorem bad_terms_alone (e : Employment) (h : e.deceitOrNeed.isEstablished = false) (h' : e.illegalTerms.isEstablished = false) (n : e.all ≤ 5) : ¬ e.criminal := by
  rintro (k | k | k)
  · simp_all
  · simp_all
  · exact small_business_never _ _ n k

inductive WorkOffence where
  /-- [LO:1995:10 art. 311-bis] «Será castigado con la pena de prisión de tres a dieciocho meses o multa de doce a treinta meses, salvo que los hechos estén castigados con una pena más grave en otro precepto de este Código, quien: a) De forma reiterada, emplee o dé ocupación a ciudadanos extranjeros que carezcan de permiso de trabajo, o b) emplee o dé ocupación a un menor de edad que carezca de permiso de trabajo.» -/
  | foreignersOrMinorWithoutPermit
  /-- [LO:1995:10 art. 312] «Serán castigados con las penas de prisión de dos a cinco años y multa de seis a doce meses, los que trafiquen de manera ilegal con mano de obra.»
      [LO:1995:10 art. 313] «El que determinare o favoreciere la emigración de alguna persona a otro país simulando contrato o colocación, o usando de otro engaño semejante, será castigado con la pena prevista en el artículo anterior.» -/
  | illegalLabourTrafficOrDeceitfulEmigration
  /-- [LO:1995:10 art. 314] «Quienes produzcan una grave discriminación en el empleo, público o privado» «y no restablezcan la situación de igualdad ante la ley tras requerimiento o sanción administrativa, reparando los daños económicos que se hayan derivado, serán castigados con la pena de prisión de seis meses a dos años o multa de doce a veinticuatro meses» -/
  | discrimination
  /-- [LO:1995:10 art. 315] «Serán castigados con las penas de prisión de seis meses a dos años o multa de seis a doce meses los que, mediante engaño o abuso de situación de necesidad, impidieren o limitaren el ejercicio de la libertad sindical o el derecho de huelga. 2. Si las conductas reseñadas en el apartado anterior se llevaren a cabo con coacciones serán castigadas con la pena de prisión de un año y nueve meses hasta tres años o con la
      pena de multa de dieciocho meses a veinticuatro meses.» -/
  | againstUnionOrStrike (withCoercion : Bool)
  /-- [LO:1995:10 art. 316] «Los que con infracción de las normas de prevención de riesgos laborales y estando legalmente obligados, no faciliten los medios necesarios para que los trabajadores desempeñen su actividad con las medidas de seguridad e higiene adecuadas, de forma que pongan así en peligro grave su vida, salud o integridad física, serán castigados con las penas de prisión de seis meses a tres años y multa de seis a doce meses.»
      [LO:1995:10 art. 317] «Cuando el delito a que se refiere el artículo anterior se cometa por imprudencia grave, será castigado con la pena inferior en grado.» -/
  | unsafeWork (byGraveNegligence : Bool)
  /-- [LO:1995:10 art. 318-bis] «El que intencionadamente ayude a una persona que no sea nacional de un Estado miembro de la Unión Europea a entrar en territorio español o a transitar a través del mismo de un modo que vulnere la legislación sobre entrada o tránsito de extranjeros, será castigado con una pena de multa de tres a doce meses o prisión de tres meses a un año. Los hechos no serán punibles cuando el objetivo perseguido por el autor fuere
      únicamente prestar ayuda humanitaria a la persona de que se trate.» -/
  | helpingIllegalEntry
  deriving DecidableEq, Repr

def WorkOffence.penalties : WorkOffence → Penalties
  | .foreignersOrMinorWithoutPermit => [p 3 18, f 12 30] | .illegalLabourTrafficOrDeceitfulEmigration => [p 24 60, f 6 12]
  | .discrimination => [p 6 24, f 12 24] | .againstUnionOrStrike false => [p 6 24, f 6 12] | .againstUnionOrStrike true => [p 21 36, f 18 24]
  | .unsafeWork false => [p 6 36, f 6 12] | .unsafeWork true => [(.prison, lower (.ofMonths 6 36)), (.fine, lower (.ofMonths 6 12))]
  | .helpingIllegalEntry => [f 3 12, p 3 12]

/-- Discrimination becomes a crime only if it stays after the administration has acted; before that it is a matter of labour law. -/
def discriminationCriminal (grave : Finding) (orderedOrSanctioned equalityRestored damageRepaired : Bool) : Bool :=
  grave.isEstablished && orderedOrSanctioned && !(equalityRestored && damageRepaired)

/-- All work offences are at least less grave: none is time-barred before five years. -/
theorem work_offences_five_years (o : WorkOffence) : limitationYears o.penalties .ordinary = some 5 := by
  cases o <;> (try rename_i b; cases b) <;> decide

/-- Who answers in a company, which itself does not for most of these. [LO:1995:10 art. 318] «se impondrá la pena señalada a los administradores o encargados del servicio que hayan sido responsables de los mismos y a quienes, conociéndolos y pudiendo remediarlo, no hubieran adoptado medidas para ello» -/
def answersInCompany (administratorResponsible knew couldRemedy tookMeasures : Bool) : Bool := administratorResponsible || (knew && couldRemedy && !tookMeasures)

/-! ## Planning and environment -/

/-- [LO:1995:10 art. 319] «prisión de un año y seis meses a cuatro años, multa de doce a veinticuatro meses, salvo que el beneficio obtenido por el delito fuese superior a la cantidad resultante en cuyo caso la multa será del tanto al triplo del montante de dicho beneficio» «a los promotores, constructores o técnicos directores que lleven a cabo obras de urbanización, construcción o edificación no autorizables en suelos destinados a viales, zonas verdes,
    bienes de dominio público» «Se impondrá la pena de prisión de uno a tres años» «en el suelo no urbanizable» -/
inductive Land where | protected_ | notForBuilding | other
  deriving DecidableEq, Repr
def illegalBuilding (l : Land) (promoterBuilderOrDirector couldBeAuthorised : Bool) : Penalties :=
  if !promoterBuilderOrDirector || couldBeAuthorised then []
  else match l with | .protected_ => [p 18 48, f 12 24, dis 1 4] | .notForBuilding => [p 12 36, f 12 24, dis 1 4] | .other => []

/-- Work without a licence that could have been given is no crime; nor on building land. -/
theorem missing_licence_is_no_crime (l : Land) (b : Bool) : illegalBuilding l b true = [] ∧ illegalBuilding .other b false = [] := by cases b <;> cases l <;> decide

/-- [LO:1995:10 art. 325] «con las penas de prisión de seis meses a dos años, multa de diez a catorce meses e inhabilitación especial para profesión u oficio por tiempo de uno a dos años el que, contraviniendo las leyes u otras disposiciones de carácter general protectoras del medio ambiente, provoque o realice directa o indirectamente emisiones, vertidos» «cause o pueda causar daños sustanciales a la calidad del aire, del suelo o de las aguas, o a animales o plantas. 2. Si las
    anteriores conductas, por sí mismas o conjuntamente con otras, pudieran perjudicar gravemente el equilibrio de los sistemas naturales, se impondrá una pena de prisión de dos a cinco años, multa de ocho a veinticuatro meses e inhabilitación especial para profesión u oficio por tiempo de uno a tres años.»
    [LO:1995:10 art. 326] «Serán castigados con las penas previstas en el artículo anterior, en sus respectivos supuestos, quienes, contraviniendo las leyes u otras disposiciones de carácter general, recojan, transporten, valoricen, transformen, eliminen o aprovechen residuos»
    [LO:1995:10 art. 331] «Los hechos previstos en este capítulo serán sancionados, en su caso, con la pena inferior en grado, en sus respectivos supuestos, cuando se hayan cometido por imprudencia grave.» -/
def pollution (againstRules : Bool) (substantialHarmPossible graveHarmToSystems : Finding) (graveNegligence : Bool) : Penalties :=
  let base := if graveHarmToSystems.isEstablished then [p 24 60, f 8 24, dis 1 3] else if substantialHarmPossible.isEstablished then [p 6 24, f 10 14, dis 1 2] else []
  if !againstRules then [] else if graveNegligence then base.map (fun q => (q.1, lower q.2)) else base

/-- Articles 325, 326 and 326 bis, and which of them the qualifying circumstances reach under each of the two phrases of art. 327. -/
inductive EnvironmentalAct where | pollution325 | waste326 | installation326bis
  deriving DecidableEq, Repr
def reachedByFirstPhrase : EnvironmentalAct → Bool := fun _ => true
def reachedBySecondPhrase : EnvironmentalAct → Bool | .installation326bis => true | _ => false

/-- FINDING: the higher penalty of art. 327 (no permit, orders disobeyed, information hidden, inspection obstructed) is announced for the three preceding articles and given only where the conduct is one of the immediately preceding article, that is of dangerous installations. Read literally, a clandestine factory that pollutes a river is not aggravated.
    [LO:1995:10 art. 327] «Los hechos a los que se refieren los tres artículos anteriores serán castigados con la pena superior en grado, sin perjuicio de las que puedan corresponder con arreglo a otros preceptos de este Código, cuando en la comisión de cualquiera de los hechos descritos en el artículo anterior concurra alguna de las circunstancias siguientes: a) Que la industria o actividad funcione clandestinamente» -/
theorem aggravation_contradicts_itself : ∃ a, reachedByFirstPhrase a = true ∧ reachedBySecondPhrase a = false := ⟨.pollution325, rfl, rfl⟩

/-! ## Contraband -/

/-- The three lists of goods and their values. -/
inductive Goods where | ordinary | heritageStateMonopolyOrControlled | tobacco | drugsArmsOrUnlawful
  deriving DecidableEq, Repr

/-- Value from which contraband is a crime; several acts in one plan are added up.
    [LO:1995:12 art. 2] «Cometen delito de contrabando, siempre que el valor de los bienes, mercancías, géneros o efectos sea igual o superior a 150.000 euros» «sea igual o superior a 50.000 euros» «con independencia del valor de los bienes, mercancías o géneros. b) Cuando se trate de labores de tabaco cuyo valor sea igual o superior a 15.000 euros. 4. También comete delito de contrabando quien, en ejecución de un plan preconcebido o aprovechando idéntica ocasión, realizare
    una pluralidad de acciones u omisiones previstas en los apartados 1 y 2 de este artículo en las que el valor de los bienes, mercancías, géneros o efectos aisladamente considerados no alcance los límites cuantitativos» «pero cuyo valor acumulado sea igual o superior a dichos importes» -/
def Goods.threshold : Goods → NatCents
  | .ordinary => euros 150000 | .heritageStateMonopolyOrControlled => euros 50000 | .tobacco => euros 15000 | .drugsArmsOrUnlawful => 0
def contraband (g : Goods) (values : List NatCents) (onePlan throughOrganisation : Bool) : Prop :=
  throughOrganisation = true ∨ (∃ v ∈ values, g.threshold ≤ v) ∨ (onePlan = true ∧ g.threshold ≤ values.foldr (· + ·) 0)
instance (g : Goods) (v : List NatCents) (a b : Bool) : Decidable (contraband g v a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- Unlike the thresholds of theft and tax fraud, the exact value is already a crime here. [LO:1995:12 art. 3] «con las penas de prisión de uno a cinco años y multa del tanto al séxtuplo del valor de los bienes, mercancías, géneros o efectos» -/
theorem contraband_at_the_mark :
    contraband .tobacco [euros 15000] false false ∧ ¬ contraband .tobacco [euros 14000, euros 14000] false false ∧ contraband .tobacco [euros 14000, euros 14000] true false := by decide

/-! ## Public office -/

inductive OfficeOffence where
  /-- [LO:1995:10 art. 404] «A la autoridad o funcionario público que, a sabiendas de su injusticia, dictare una resolución arbitraria en un asunto administrativo se le castigará con la pena de inhabilitación especial para empleo o cargo público y para el ejercicio del derecho de sufragio pasivo por tiempo de nueve a quince años.» -/
  | arbitraryDecision
  /-- [LO:1995:10 art. 419] «para realizar en el ejercicio de su cargo un acto contrario a los deberes inherentes al mismo o para no realizar o retrasar injustificadamente el que debiera practicar, incurrirá en la pena de prisión de tres a seis años, multa de doce a veinticuatro meses, e inhabilitación especial para empleo o cargo público y para el ejercicio del derecho de sufragio pasivo por tiempo de nueve a doce años, sin perjuicio de la pena correspondiente al acto realizado, omitido o retrasado» -/
  | bribeForUnlawfulAct
  /-- [LO:1995:10 art. 420] «para realizar un acto propio de su cargo, incurrirá en la pena de prisión de dos a cuatro años, multa de doce a veinticuatro meses e inhabilitación especial para empleo o cargo público y para el ejercicio del derecho de sufragio pasivo por tiempo de cinco a nueve años» -/
  | bribeForLawfulAct
  /-- [LO:1995:10 art. 422] «dádiva o regalo que le fueren ofrecidos en consideración a su cargo o función, incurrirá en la pena de prisión de seis meses a un año y suspensión de empleo y cargo público de uno a tres años» -/
  | giftForOffice
  /-- [LO:1995:10 art. 428] «incurrirá en las penas de prisión de seis meses a dos años, multa del tanto al duplo del beneficio perseguido u obtenido e inhabilitación especial para empleo o cargo público y para el ejercicio del derecho de sufragio pasivo por tiempo de cinco a nueve años» -/
  | influenceByOfficial
  /-- [LO:1995:10 art. 429] «El particular que influyere en un funcionario público o autoridad prevaliéndose de cualquier situación derivada de su relación personal con éste o con otro funcionario público o autoridad para conseguir una resolución que le pueda generar directa o indirectamente un beneficio económico para sí o para un tercero, será castigado con las penas de prisión de seis meses a dos años» -/
  | influenceByPrivate
  /-- [LO:1995:10 art. 430] «Los que, ofreciéndose a realizar las conductas descritas en los dos artículos anteriores, solicitaren de terceros dádivas, presentes o cualquier otra remuneración, o aceptaren ofrecimiento o promesa, serán castigados con la pena de prisión de seis meses a un año.» -/
  | offerOfInfluence
  /-- [LO:1995:10 art. 432-bis] «sin ánimo de apropiárselo, destinare a usos privados el patrimonio público puesto a su cargo» «incurrirá en la pena de prisión de seis meses a tres años, y suspensión de empleo o cargo público de uno a cuatro años. Si el culpable no reintegrara los mismos elementos del patrimonio público distraídos dentro de los diez días siguientes al de la incoación del proceso, se le impondrán las penas del artículo anterior.» -/
  | privateUseOfPublicGoods
  /-- [LO:1995:10 art. 436] «se concertara con los interesados o usase de cualquier otro artificio para defraudar a cualquier ente público, incurrirá en las penas de prisión de dos a seis años e inhabilitación especial para empleo o cargo público y para el ejercicio del derecho de sufragio pasivo por tiempo de seis a diez años» -/
  | fraudInPublicContract
  /-- [LO:1995:10 art. 438-bis] «un incremento patrimonial o una cancelación de obligaciones o deudas por un valor superior a 250.000 euros respecto a sus ingresos acreditados, y se negara abiertamente a dar el debido cumplimiento a los requerimientos» «será castigada con las penas de prisión de seis meses a tres años» «por tiempo de dos a siete años» -/
  | unexplainedEnrichment
  /-- [LO:1995:10 art. 439] «se aproveche de tal circunstancia para forzar o facilitarse cualquier forma de participación, directa o por persona interpuesta, en tales negocios o actuaciones, incurrirá en la pena de prisión de seis meses a dos años, multa de doce a veinticuatro meses e inhabilitación especial para empleo o cargo público y para el ejercicio del derecho de sufragio pasivo por tiempo de dos a siete años» -/
  | forbiddenParticipation
  deriving DecidableEq, Repr

def OfficeOffence.penalties : OfficeOffence → Penalties
  | .arbitraryDecision => [dis 9 15] | .bribeForUnlawfulAct => [p 36 72, f 12 24, dis 9 12] | .bribeForLawfulAct => [p 24 48, f 12 24, dis 5 9]
  | .giftForOffice => [p 6 12, (.suspension, .ofYears 1 3)] | .influenceByOfficial => [p 6 24, dis 5 9] | .influenceByPrivate => [p 6 24]
  | .offerOfInfluence => [p 6 12] | .privateUseOfPublicGoods => [p 6 36, (.suspension, .ofYears 1 4)] | .fraudInPublicContract => [p 24 72, dis 6 10]
  | .unexplainedEnrichment => [p 6 36, dis 2 7] | .forbiddenParticipation => [p 6 24, f 12 24, dis 2 7]

/-- Embezzlement by value. [LO:1995:10 art. 432] «será castigado con una pena de prisión de dos a seis años, inhabilitación especial para cargo o empleo público y para el ejercicio del derecho de sufragio pasivo por tiempo de seis a diez años» «Se impondrán las penas de prisión de cuatro a ocho años e inhabilitación absoluta por tiempo de diez a veinte años» «el valor del perjuicio causado o del patrimonio público apropiado excediere de 50.000 euros» «Si el valor del
    perjuicio causado o del patrimonio público apropiado excediere de 250.000 euros, se impondrá la pena de prisión en su mitad superior, pudiéndose llegar hasta la superior en grado.» «con una pena de prisión de uno a dos años y multa de tres meses y un día a doce meses, y en todo caso inhabilitación especial para cargo o empleo público y derecho de sufragio pasivo por tiempo de uno a cinco años, cuando el perjuicio causado o el valor del patrimonio
    público sea inferior a 4.000 euros»
    Reading adopted: the lowest value prevails over the other aggravating circumstances only if these are absent. -/
def embezzlement (value : NatCents) (otherAggravation : Bool) : Penalties :=
  if euros 250000 < value then [(.prison, ⟨(upperHalf (.ofYears 4 8)).lo, (higher .prison (.ofYears 4 8)).hi⟩), (.absoluteDisqualification, .ofYears 10 20)]
  else if euros 50000 < value ∨ otherAggravation = true then [p 48 96, (.absoluteDisqualification, .ofYears 10 20)]
  else if value < euros 4000 then [p 12 24, (.fine, ⟨months 3 + 1, months 12⟩), dis 1 5] else [p 24 72, dis 6 10]

/-- Embezzled euros weigh more than stolen ones: under 4,000 euros still a year of prison at least, and even then not a light offence. -/
theorem embezzlement_steps (v : NatCents) (a : Bool) : (limitationYears (embezzlement v a) .ordinary).isSome ∧ offenceClassOf (embezzlement (euros 1) false) = some .lessGrave
    ∧ limitationYears (embezzlement (euros 3999) false) .ordinary = some 5 ∧ limitationYears (embezzlement (euros 4000) false) .ordinary = some 10
    ∧ limitationYears (embezzlement (euros 50001) false) .ordinary = some 15 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  simp only [embezzlement]; repeat' split
  all_goals decide

/-- What the giver gets: the same prison and fine as the official, for every purpose, also when the official asked; and a disqualification only around public contracts, subsidies and auctions (`tenderOrSubsidy`).
    [LO:1995:10 art. 424] «El particular que ofreciere o entregare dádiva o retribución de cualquier otra clase a una autoridad, funcionario público o persona que participe en el ejercicio de la función pública» «o en consideración a su cargo o función, será castigado en sus respectivos casos, con las mismas penas de prisión y multa que la autoridad, funcionario o persona corrompida. 2. Cuando un particular entregare la dádiva o retribución atendiendo la solicitud» «se le impondrán
    las mismas penas de prisión y multa que a ellos les correspondan»
    [LO:1995:10 art. 424] «tuviere relación con un procedimiento de contratación, de subvenciones o de subastas convocados por las Administraciones o entes públicos, se impondrá al particular y, en su caso, a la sociedad, asociación u organización a que representare la pena de inhabilitación para obtener subvenciones y ayudas públicas» «por un tiempo de cinco a diez años»
    [LO:1995:10 art. 421] «como recompensa por la conducta descrita en dichos artículos» [LO:1995:10 art. 423] «será igualmente aplicable a los jurados y árbitros, nacionales o internacionales, así como a mediadores, peritos, administradores o interventores designados judicialmente, administradores concursales» -/
def giver (o : OfficeOffence) (tenderOrSubsidy : Bool) : Penalties :=
  if o = .bribeForUnlawfulAct ∨ o = .bribeForLawfulAct ∨ o = .giftForOffice then
    o.penalties.filter (fun q => q.1 = .prison || q.1 = .fine) ++ (if tenderOrSubsidy then [dis 5 10] else [])
  else []

/-- By its own penalty the offence of the giver is over sooner than that of the official he bribed: ten years against fifteen for an unlawful act, five against ten for a lawful one, but ten and ten if it was about a public contract.
    The difference disappears if the two are connected offences, as those of persons who acted by agreement are, [LECRIM art. 17] «Los cometidos por dos o más personas en distintos lugares o tiempos si hubiera precedido concierto para ello.» [LO:1995:10 art. 131] «En los supuestos de concurso de infracciones o de infracciones conexas, el plazo de prescripción será el que corresponda al delito más grave.» -/
theorem giver_barred_before_taker :
    limitationYears (giver .bribeForUnlawfulAct false) .ordinary = some 10 ∧ limitationYears OfficeOffence.bribeForUnlawfulAct.penalties .ordinary = some 15
    ∧ limitationYears (giver .bribeForLawfulAct false) .ordinary = some 5 ∧ limitationYears (giver .bribeForLawfulAct true) .ordinary = some 10 ∧ limitationYears OfficeOffence.bribeForLawfulAct.penalties .ordinary = some 10 := by decide

/-- The private person who yields to a request and reports it goes free. [LO:1995:10 art. 426] «Quedará exento de pena por el delito de cohecho el particular que, habiendo accedido ocasionalmente a la solicitud de dádiva u otra retribución realizada por autoridad o funcionario público, denunciare el hecho a la autoridad que tenga el deber de proceder a su averiguación antes de la apertura del procedimiento, siempre que no haya transcurrido más de dos meses desde la fecha de los
    hechos.» -/
def reporterExempt (officialAsked occasional : Bool) (paid reported : Date) (proceedingsOpened : Option Date) : Prop :=
  officialAsked = true ∧ occasional = true ∧ reported ≤ civilExpiry paid (.months 2) ∧ (match proceedingsOpened with | some o => reported < o | none => True)
instance (a b : Bool) (c d : Date) (o : Option Date) : Decidable (reporterExempt a b c d o) := by unfold reporterExempt; cases o <;> infer_instance

/-- Two months to the day; whoever offered first never goes free by this rule. -/
theorem reporting_a_bribe :
    reporterExempt true true ⟨2025, 1, 10⟩ ⟨2025, 3, 10⟩ none ∧ ¬ reporterExempt true true ⟨2025, 1, 10⟩ ⟨2025, 3, 11⟩ none ∧ ¬ reporterExempt false true ⟨2025, 1, 10⟩ ⟨2025, 1, 11⟩ none := by decide

/-- An arbitrary decision carries no prison at all and yet is grave, open for fifteen years. -/
theorem arbitrary_decision : offenceClassOf OfficeOffence.arbitraryDecision.penalties = some .grave ∧ limitationYears OfficeOffence.arbitraryDecision.penalties .ordinary = some 15 := by decide

end SpanishLaw.Criminal.PublicOffences
