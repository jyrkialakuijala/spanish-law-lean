import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Criminal.Extinction

/-!
# Drug offences

COVERS LO:1995:10 368-378
LEFT OUT LO:1995:10 369-bis: company fines, in Criminal/CorporateLiability
LEFT OUT LO:1995:10 371: the treaty tables of substances, and the disqualification of three to six years added for organisations
LEFT OUT LO:1995:10 374: destruction of samples and the general rules on confiscation
-/

namespace SpanishLaw.Criminal.Drugs

open SpanishLaw.Core SpanishLaw.Criminal.Punishment SpanishLaw.Criminal.Extinction

/-! ## The basic offence -/

/-- [LO:1995:10 art. 368] «Los que ejecuten actos de cultivo, elaboración o tráfico, o de otro modo promuevan, favorezcan o faciliten el consumo ilegal de drogas tóxicas, estupefacientes o sustancias psicotrópicas, o las posean con aquellos fines» -/
inductive Conduct where | cultivation | making | trafficking | otherHelpToConsumption | possession (forThosePurposes : Finding)
  deriving DecidableEq, Repr

/-- Possession for own use is not in the words of the offence. -/
def Conduct.criminal : Conduct → Bool
  | .possession purpose => purpose.isEstablished
  | _ => true

theorem own_use_is_no_offence : (Conduct.possession .denied).criminal = false ∧ (Conduct.possession .established).criminal = true := by decide

/-- Circumstances of art. 369.1.
    [LO:1995:10 art. 369] «El culpable fuere autoridad, funcionario público, facultativo, trabajador social, docente o educador y obrase en el ejercicio de su cargo, profesión u oficio. 2.ª El culpable participare en otras actividades organizadas o cuya ejecución se vea facilitada por la comisión del delito. 3.ª Los hechos fueren realizados en establecimientos abiertos al público por los responsables o empleados de los mismos. 4.ª Las sustancias a que se refiere el artículo anterior se
    faciliten a menores de 18 años, a disminuidos psíquicos o a personas sometidas a tratamiento de deshabituación o rehabilitación. 5.ª Fuere de notoria importancia la cantidad de las citadas sustancias» «6.ª Las referidas sustancias se adulteren, manipulen o mezclen entre sí o con otras, incrementando el posible daño a la salud.» «8.ª El culpable empleare violencia o exhibiere o hiciese uso de armas para cometer el hecho.» -/
inductive Aggravation where
  | officeOrProfession | otherOrganisedActivities | openPremises | toMinorsOrVulnerable | notoriousQuantity | adulterated | schoolsPrisonsBarracks | violenceOrArms
  deriving DecidableEq, Repr

inductive Role where | outsider | member | head
  deriving DecidableEq, Repr

structure Act where
  graveHarmToHealth : Finding
  aggravations : List Aggravation
  role : Role
  usesMinors : Bool
  /-- Quantity far above the notorious one, ships or aircraft, sham international trade, international networks. -/
  extremeGravity : Finding
  /-- Small importance of the act and personal circumstances. -/
  smallCase : Finding
  deriving DecidableEq, Repr

def Act.grave (a : Act) : Bool := a.graveHarmToHealth.isEstablished

/-- Frame of prison of the basic offence. [LO:1995:10 art. 368] «con las penas de prisión de tres a seis años y multa del tanto al triplo del valor de la droga objeto del delito si se tratare de sustancias o productos que causen grave daño a la salud, y de prisión de uno a tres años y multa del tanto al duplo en los demás casos» -/
def basic (grave : Bool) : Range := if grave then .ofYears 3 6 else .ofYears 1 3

/-- [LO:1995:10 art. 370] «Se consideran de extrema gravedad los casos en que la cantidad de las sustancias a que se refiere el artículo 368 excediere notablemente de la considerada como de notoria importancia, o se hayan utilizado buques, embarcaciones o aeronaves como medio de transporte específico, o se hayan llevado a cabo las conductas indicadas simulando operaciones de comercio internacional entre empresas, o se trate de redes internacionales dedicadas a este tipo de actividades, o cuando
    concurrieren tres o más de las circunstancias previstas en el artículo 369.1.» -/
def Act.extreme (a : Act) : Bool := a.extremeGravity.isEstablished || decide (3 ≤ a.aggravations.eraseDups.length)

/-- One or two degrees more. [LO:1995:10 art. 370] «Se impondrá la pena superior en uno o dos grados a la señalada en el artículo 368 cuando: 1.º Se utilice a menores de 18 años o a disminuidos psíquicos para cometer estos delitos. 2.º Se trate de los jefes, administradores o encargados de las organizaciones a que se refiere la circunstancia 2.ª del apartado 1 del artículo 369. 3.º Las conductas descritas en el artículo 368 fuesen de extrema gravedad.»
    The second case speaks of organisations under a circumstance that now names only other organised activities; heads are taken with art. 369 bis below, without the further fine of this article. -/
def Act.under370 (a : Act) : Bool := a.usesMinors || a.extreme

/-- Frames open to the court.
    [LO:1995:10 art. 369] «Se impondrán las penas superiores en grado a las señaladas en el artículo anterior y multa del tanto al cuádruplo cuando concurran alguna de las siguientes circunstancias»
    [LO:1995:10 art. 369-bis] «se impondrán las penas de prisión de nueve a doce años y multa del tanto al cuádruplo del valor de la droga si se tratara de sustancias y productos que causen grave daño a la salud y de prisión de cuatro años y seis meses a diez años y la misma multa en los demás casos. A los jefes, encargados o administradores de la organización se les impondrán las penas superiores en grado a las señaladas en el párrafo primero.»
    [LO:1995:10 art. 368] «No obstante lo dispuesto en el párrafo anterior, los tribunales podrán imponer la pena inferior en grado a las señaladas en atención a la escasa entidad del hecho y a las circunstancias personales del culpable. No se podrá hacer uso de esta facultad si concurriere alguna de las circunstancias a que se hace referencia en los artículos 369 bis y 370.»
    Reading adopted: with several rules at once, the organisation goes first, then art. 370, then art. 369; the reduction starts from the frame of art. 368. -/
def Act.prison (a : Act) : List Range :=
  let organised := if a.grave then Range.ofYears 9 12 else Range.ofMonths 54 120
  match a.role with
  | .head => [higher .prison organised]
  | .member => [organised]
  | .outsider =>
    if a.under370 then [higher .prison (basic a.grave), higher .prison (higher .prison (basic a.grave))]
    else
      let r := if a.aggravations = [] then basic a.grave else higher .prison (basic a.grave)
      if a.smallCase.isEstablished then [r, lower (basic a.grave)] else [r]

def plain (grave : Finding) : Act := ⟨grave, [], .outsider, false, .denied, .denied⟩

/-- The frames in days of the penal year of 360: 3 to 6 years, 6 to 9, 9 to 13 and a half, and for lighter drugs 1 to 3 and 3 to 4 and a half. -/
theorem frames_of_the_chapter :
    (plain .established).prison = [.ofYears 3 6] ∧ ({ plain .established with aggravations := [.openPremises] } : Act).prison = [⟨years 6 + 1, years 9⟩]
    ∧ ({ plain .established with extremeGravity := .established } : Act).prison = [⟨years 6 + 1, years 9⟩, ⟨years 9 + 1, months 162⟩]
    ∧ (plain .denied).prison = [.ofYears 1 3] ∧ ({ plain .established with smallCase := .established } : Act).prison = [.ofYears 3 6, ⟨months 18, years 3 - 1⟩] := by decide

/-- A small dealer of hard drugs can come down to two years or less, and so to a suspended sentence; with one use of a minor he cannot. -/
theorem small_case_opens_suspension :
    (∃ r ∈ ({ plain .established with smallCase := .established } : Act).prison, r.lo ≤ years 2)
    ∧ ¬ ∃ r ∈ ({ plain .established with smallCase := .established, usesMinors := true } : Act).prison, r.lo ≤ years 2 := by decide

/-- Three circumstances count as extreme gravity, two do not; the same one named twice counts once. -/
theorem three_make_extreme :
    ({ plain .denied with aggravations := [.openPremises, .toMinorsOrVulnerable, .adulterated] } : Act).extreme = true
    ∧ ({ plain .denied with aggravations := [.openPremises, .openPremises, .adulterated] } : Act).extreme = false := by decide

/-- FINDING: for lighter drugs the plain member of an organisation gets four and a half to ten years, and the dealer outside it whose act is of extreme gravity between three and six years and nine months. With hard drugs extreme gravity can reach thirteen and a half years, above the twelve of the member. -/
theorem organisation_outweighs_extreme_gravity :
    ({ plain .denied with role := .member } : Act).prison = [⟨months 54, months 120⟩]
    ∧ ({ plain .denied with extremeGravity := .established } : Act).prison = [⟨years 3 + 1, months 54⟩, ⟨months 54 + 1, months 81⟩] := by decide

/-! ## Fine -/

/-- Highest multiple of the value; the lowest is one. Only the multiples written in the Chapter are counted: raising or lowering a proportional fine by degrees is not. [LO:1995:10 art. 370] «En los supuestos de los anteriores números 2.º y 3.º se impondrá a los culpables, además, una multa del tanto al triplo del valor de la droga objeto del delito.» -/
def Act.fineMultiple (a : Act) : Nat :=
  let base := if a.role ≠ .outsider ∨ a.aggravations ≠ [] then 4 else if a.grave then 3 else 2
  if a.role = .outsider ∧ a.extreme = true then base + 3 else base

/-- [LO:1995:10 art. 377] «el valor de la droga objeto del delito o de los géneros o efectos intervenidos será el precio final del producto o, en su caso, la recompensa o ganancia obtenida por el reo, o que hubiera podido obtener» -/
def highestFine (a : Act) (value : NatCents) : NatCents := a.fineMultiple * value

theorem fine_grows_with_aggravation (a : Act) (g : Aggravation) (v : NatCents) (h : a.aggravations = []) (h' : a.extreme = false) :
    highestFine a v ≤ highestFine { a with aggravations := [g] } v := by
  apply Nat.mul_le_mul_right
  have : ({ a with aggravations := [g] } : Act).extreme = a.extremeGravity.isEstablished := by simp [Act.extreme, List.eraseDups_cons]
  have h2 : a.extremeGravity.isEstablished = false := by
    simp only [Act.extreme, Bool.or_eq_false_iff] at h'; exact h'.1
  simp only [Act.fineMultiple, this, h, h', h2]
  by_cases r : a.role = .outsider <;> simp [r] <;> (repeat' split) <;> omega

/-! ## Precursors, professionals, preparation -/

/-- Equipment and substances for making drugs, known to be for that. [LO:1995:10 art. 371] «a sabiendas de que van a utilizarse en el cultivo, la producción o la fabricación ilícitas de drogas tóxicas, estupefacientes o sustancias psicotrópicas, o para estos fines, será castigado con la pena de prisión de tres a seis años y multa del tanto al triplo del valor de los géneros o efectos. 2. Se impondrá la pena señalada en su mitad superior cuando las personas que realicen los hechos
    descritos en el apartado anterior pertenezcan a una organización dedicada a los fines en él señalados, y la pena superior en grado cuando se trate de los jefes, administradores o encargados» -/
def precursors (knew : Bool) (r : Role) : Option Range :=
  if !knew then none else some (match r with | .outsider => .ofYears 3 6 | .member => upperHalf (.ofYears 3 6) | .head => higher .prison (.ofYears 3 6))

/-- Paragraphs of art. 369 as it stands: one numbered paragraph. -/
def paragraphsOf369 : List Nat := [1]

/-- FINDING: for organisations that deal in precursors art. 371.2 still adds the measures of art. 369.2, a paragraph that art. 369 no longer has. [LO:1995:10 art. 371] «las demás medidas previstas en el artículo 369.2» -/
theorem measures_without_text : 2 ∉ paragraphsOf369 := by decide

/-- FINDING: equipment for making even a light drug is punished with three to six years, where making and selling the drug itself costs one to three. -/
theorem tools_worse_than_product : precursors true .outsider = some (.ofYears 3 6) ∧ (plain .denied).prison = [.ofYears 1 3] := by decide

/-- Added disqualification in years. [LO:1995:10 art. 372] «Si los hechos previstos en este capítulo fueran realizados por empresario, intermediario en el sector financiero, facultativo, funcionario público, trabajador social, docente o educador, en el ejercicio de su cargo, profesión u oficio, se le impondrá, además de la pena correspondiente, la de inhabilitación especial para empleo o cargo público, profesión u oficio, industria o comercio, de tres a diez años. Se impondrá la pena de inhabilitación
    absoluta de diez a veinte años cuando los referidos hechos fueren realizados por autoridad o agente de la misma, en el ejercicio de su cargo.» -/
inductive Position where | none | businessOrProfession | authorityOrAgent
  deriving DecidableEq, Repr
def Position.adds : Position → List (Kind × Range)
  | .none => [] | .businessOrProfession => [(.specialDisqualification, .ofYears 3 10)] | .authorityOrAgent => [(.absoluteDisqualification, .ofYears 10 20)]

/-- Light drugs: five years to limitation, ten if the dealer acted in a profession, fifteen if in authority. -/
theorem position_and_limitation :
    let ps := [(Kind.prison, Range.ofYears 1 3)]
    limitationYears ps .ordinary = some 5 ∧ limitationYears (ps ++ Position.businessOrProfession.adds) .ordinary = some 10 ∧ limitationYears (ps ++ Position.authorityOrAgent.adds) .ordinary = some 15 := by decide

/-- An agreement to deal, a proposal or a public call are punished one or two degrees lower. [LO:1995:10 art. 373] «La provocación, la conspiración y la proposición para cometer los delitos previstos en los artículos 368 al 372, se castigarán con la pena inferior en uno a dos grados» -/
def preparation (r : Range) : List Range := [lower r, lowerBy 2 r]

/-- [LO:1995:10 art. 375] «Las condenas de jueces o tribunales extranjeros por delitos de la misma naturaleza que los previstos en los artículos 361 al 372 de este Capítulo producirán los efectos de reincidencia, salvo que el antecedente penal haya sido cancelado o pueda serlo con arreglo al Derecho español.» -/
def foreignConvictionCounts (sameNature cancelledOrCancellable : Bool) : Bool := sameNature && !cancelledOrCancellable

/-! ## Reductions, confiscation, payments -/

/-- [LO:1995:10 art. 376] «podrán imponer la pena inferior en uno o dos grados a la señalada por la ley para el delito de que se trate, siempre que el sujeto haya abandonado voluntariamente sus actividades delictivas y haya colaborado activamente con las autoridades» «al reo que, siendo drogodependiente en el momento de comisión de los hechos, acredite suficientemente que ha finalizado con éxito un tratamiento de deshabituación, siempre que la cantidad de drogas tóxicas, estupefacientes o sustancias
    psicotrópicas no fuese de notoria importancia o de extrema gravedad» -/
structure Turn where
  leftVoluntarily : Bool
  collaborated : Finding
  addictAtTheTime : Bool
  curedByTreatment : Finding
  notoriousOrExtremeQuantity : Bool
  deriving DecidableEq, Repr
def Turn.reductionPossible (t : Turn) : Bool :=
  (t.leftVoluntarily && t.collaborated.isEstablished) || (t.addictAtTheTime && t.curedByTreatment.isEstablished && !t.notoriousOrExtremeQuantity)

/-- The quantity closes the way of the cured addict and not that of the informer. -/
theorem quantity_and_reduction (c : Finding) : (⟨false, .denied, true, c, true⟩ : Turn).reductionPossible = false ∧ (⟨true, .established, false, .denied, true⟩ : Turn).reductionPossible = true := by
  cases c <;> decide

/-- Order in which what the convict pays is used. [LO:1995:10 art. 378] «1.º A la reparación del daño causado e indemnización de perjuicios. 2.º A la indemnización del Estado por el importe de los gastos que se hayan hecho por su cuenta en la causa. 3.º A la multa. 4.º A las costas del acusador particular o privado cuando se imponga en la sentencia su pago. 5.º A las demás costas procesales» -/
def allocate : NatCents → List NatCents → List NatCents
  | _, [] => []
  | m, d :: ds => min m d :: allocate (m - d) ds

/-- Nothing is lost and nothing is paid twice. -/
theorem allocation_conserves (m : NatCents) (ds : List NatCents) : (allocate m ds).foldr (· + ·) 0 = min m (ds.foldr (· + ·) 0) := by
  induction ds generalizing m with
  | nil => simp [allocate]
  | cons d ds ih => simp only [allocate, List.foldr_cons, ih]; dsimp only [NatCents] at *; omega

/-- The proceeds go to the State whole, never to the victims or the costs.
    [LO:1995:10 art. 374] «Los bienes, medios, instrumentos y ganancias definitivamente decomisados por sentencia, que no podrán ser aplicados a la satisfacción de las responsabilidades civiles derivadas del delito ni de las costas procesales, serán adjudicados íntegramente al Estado.» -/
def fromConfiscation (confiscated : NatCents) : NatCents × NatCents := (confiscated, 0)

end SpanishLaw.Criminal.Drugs
