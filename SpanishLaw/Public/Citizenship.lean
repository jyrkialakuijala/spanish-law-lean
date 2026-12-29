import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Spanish citizenship

Artt. 17-28 of the Civil Code: who is Spanish by origin, option, residence, loss, recovery. The rules hold in the whole country, also where a region has a
civil law of its own. Treaties on dual citizenship are not modelled.

COVERS CC 17-28
LEFT OUT CC 19: a foreign adoption in which the minor keeps the other citizenship
LEFT OUT CC 20: disputes between the parents and applicants with a disability
LEFT OUT CC 21: who files for minors and persons with a disability
LEFT OUT CC 22: action before the administrative courts
LEFT OUT CC 24: war
LEFT OUT L:2022:20 da-8: option of the descendants of exiles and emigrants, which had to be used within two years (one more if the Government extended it)
LEFT OUT CC 27: treaties and special laws on civil rights of foreigners
-/

namespace SpanishLaw.Public.Citizenship

open SpanishLaw.Core

/-! ## By origin -/

/-- Facts of a birth; the person and the parents as they were at that time. -/
structure Birth where
  spanishParent : Bool
  bornInSpain : Bool
  parentBornInSpain : Bool
  /-- A parent is a diplomatic or consular officer accredited in Spain. -/
  diplomatParent : Bool
  /-- Both parents are stateless, or the law of neither gives the child a citizenship. -/
  wouldBeStateless : Bool
  parentsUnknown : Bool
  /-- Parentage or birth in Spain was established only after the eighteenth birthday. -/
  establishedAfter18 : Bool
  deriving DecidableEq, Repr

inductive Title where
  | spanishByOrigin
  /-- Two years to opt for citizenship by origin. -/
  | mayOptWithinTwoYears
  | noTitle
  deriving DecidableEq, Repr

/-- [CC art. 17] «Los nacidos de padre o madre españoles.» «Los nacidos en España de padres extranjeros si, al menos, uno de ellos hubiera nacido también en España. Se exceptúan los hijos de
    funcionario diplomático o consular acreditado en España.» «si ambos carecieren de nacionalidad o si la legislación de ninguno de ellos atribuye al hijo una nacionalidad» «Los nacidos en
    España cuya filiación no resulte determinada.» -/
def Birth.fitsArticle17 (b : Birth) : Bool :=
  b.spanishParent || (b.bornInSpain && ((b.parentBornInSpain && !b.diplomatParent) || b.wouldBeStateless || b.parentsUnknown))

/-- [CC art. 17] «La filiación o el nacimiento en España, cuya determinación se produzca después de los dieciocho años de edad, no son por sí solos causa de adquisición de la nacionalidad española.
    El interesado tiene entonces derecho a optar por la nacionalidad española de origen en el plazo de dos años a contar desde aquella determinación.» -/
def Birth.title (b : Birth) : Title :=
  if !b.fitsArticle17 then .noTitle else if b.establishedAfter18 then .mayOptWithinTwoYears else .spanishByOrigin

/-- Birth in Spain alone makes nobody Spanish; it shortens the residence to one year (`yearsNeeded`). -/
theorem birth_in_spain_alone (d late : Bool) : (Birth.mk false true false d false false late).title = .noTitle := by cases d <;> cases late <;> decide

/-- The child of a diplomat keeps the title of a Spanish parent. -/
theorem diplomat_and_spanish_parent (b : Birth) (h : b.spanishParent = true) (k : b.establishedAfter18 = false) : b.title = .spanishByOrigin := by
  simp [Birth.title, Birth.fitsArticle17, h, k]

/-- Adoption by a Spaniard. [CC art. 19] «El extranjero menor de dieciocho años adoptado por un español adquiere, desde la adopción, la nacionalidad española de origen.» «Si el adoptado es mayor de dieciocho
    años, podrá optar por la nacionalidad española de origen en el plazo de dos años a partir de la constitución de la adopción.» -/
def byAdoption (birth adopted : Date) : Title := if completedAgeYears birth adopted < 18 then .spanishByOrigin else .mayOptWithinTwoYears

/-- [CC art. 18] «La posesión y utilización continuada de la nacionalidad española durante diez años, con buena fe y basada en un título inscrito en el Registro Civil, es causa de consolidación de la
    nacionalidad, aunque se anule el título que la originó.» -/
def consolidated (years : Nat) (goodFaith registeredTitle : Bool) : Bool := decide (10 ≤ years) && goodFaith && registeredTitle

/-! ## By option -/

/-- Why somebody can opt. [CC art. 20] «Las personas que estén o hayan estado sujetas a la patria potestad de un español.» «Aquellas cuyo padre o madre hubiera sido originariamente español y nacido en España.» «Las que
    se hallen comprendidas en el segundo apartado de los artículos 17 y 19.» -/
inductive OptionGround where
  | parentalAuthorityOfSpaniard
  | parentSpanishByOriginAndBornInSpain
  | lateParentageOrAdultAdoption (established : Date)
  deriving DecidableEq, Repr

/-- Last day to opt. `emancipatedAt18`: the person was of full capacity at eighteen by the own law; else the day of emancipation.
    [CC art. 20] «La opción caducará a los veinte años de edad, pero si el optante no estuviera emancipado según su ley personal al llegar a los dieciocho años, el plazo para optar se prolongará hasta que
    transcurran dos años desde la emancipación.» «No obstante lo dispuesto en el apartado anterior, el ejercicio del derecho de opción previsto en el apartado 1.b) de este artículo no estará sujeto a límite alguno
    de edad.» Readings adopted: for the third ground the two years of artt. 17 and 19 govern; the twentieth birthday itself is still in time, as it is the last of two years from the
    eighteenth. The outer `none`: no limit. -/
def optUntil (g : OptionGround) (birth : Date) (emancipatedLater : Option Date) : Option Date :=
  match g with
  | .parentSpanishByOriginAndBornInSpain => none
  | .lateParentageOrAdultAdoption d => some (civilExpiry d (.years 2))
  | .parentalAuthorityOfSpaniard => some (match emancipatedLater with
      | none => birth.addYears 20
      | some e => civilExpiry e (.years 2))

theorem child_of_born_spaniard_never_late (b : Date) (e : Option Date) : optUntil .parentSpanishByOriginAndBornInSpain b e = none := rfl

/-- Who declares. [CC art. 20] «Por el representante legal del optante menor de catorce años.» «Por el propio interesado, asistido por su representante legal, cuando aquél sea mayor de catorce años.» «Por el
    interesado, por sí solo, si está emancipado o es mayor de dieciocho años.» -/
inductive Declares where
  | representative | assisted | alone
  deriving DecidableEq, Repr

def declares (age : Nat) (emancipated : Bool) : Declares := if 18 ≤ age || emancipated then .alone else if 14 ≤ age then .assisted else .representative

/-! ## By residence -/

/-- What shortens the ten years. -/
inductive Shortening where
  | refugee
  /-- Citizen by origin of an Ibero-American country, Andorra, the Philippines, Equatorial Guinea or Portugal, or Sephardi. -/
  | iberoAmericanOrSephardi
  | bornInSpain
  | missedOption
  /-- Two years of guardianship, foster care or full representation by a Spanish citizen or institution. -/
  | guardianshipTwoYears
  /-- Married for a year to a Spaniard and not separated, in law or in fact. -/
  | marriedOneYear
  | widowNotSeparated
  /-- Born abroad to a parent or grandparent who was Spanish by origin. -/
  | parentOrGrandparentByOrigin
  deriving DecidableEq, Repr

/-- [CC art. 22] «Serán suficientes cinco años para los que hayan obtenido la condición de refugiado y dos años cuando se trate de nacionales de origen de países iberoamericanos, Andorra, Filipinas, Guinea Ecuatorial o
    Portugal o de sefardíes.» «Bastará el tiempo de residencia de un año para» «El que haya nacido en territorio español.» «El que no haya ejercitado oportunamente la facultad de optar.» «El que al tiempo de la
    solicitud llevare un año casado con español o española y no estuviere separado legalmente o de hecho.» «El viudo o viuda de española o español, si a la muerte del cónyuge no existiera separación legal o de
    hecho.» «El nacido fuera de España de padre o madre, abuelo o abuela, que originariamente hubieran sido españoles.» -/
def Shortening.years : Shortening → Nat
  | .refugee => 5
  | .iberoAmericanOrSephardi => 2
  | _ => 1

/-- Years of residence needed. [CC art. 22] «Para la concesión de la nacionalidad por residencia se requiere que ésta haya durado diez años.» -/
def yearsNeeded (grounds : List Shortening) : Nat := grounds.foldl (fun n g => min n g.years) 10

/-- A further ground never lengthens the residence. -/
theorem more_grounds_never_longer (g : Shortening) (l : List Shortening) : yearsNeeded (l ++ [g]) ≤ yearsNeeded l := by
  simp only [yearsNeeded, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact Nat.min_le_left _ _

/-- Whether the residence is enough on the day of the application. [CC art. 22] «En todos los casos, la residencia habrá de ser legal, continuada e inmediatamente anterior a la petición.» Time in stay, as for studies, is no
    residence by the law of foreigners.
    One year of marriage: «se entenderá que tiene residencia legal en España el cónyuge que conviva con funcionario diplomático o consular español acreditado en el extranjero» -/
def residenceEnough (grounds : List Shortening) (legalContinuousSince applied : Date) : Bool := decide (legalContinuousSince.addYears (yearsNeeded grounds) ≤ applied)

/-- Marriage of a year with residence of a year: both have to be complete at the application, and may run together. -/
theorem married_to_a_spaniard :
    residenceEnough [.marriedOneYear] ⟨2025, 11, 3⟩ ⟨2026, 11, 3⟩ = true ∧ residenceEnough [.marriedOneYear] ⟨2025, 11, 3⟩ ⟨2026, 11, 2⟩ = false := by decide

/-- Conduct and integration are assessed, and the Minister can still refuse. [CC art. 22] «buena conducta cívica y suficiente grado de integración en la sociedad española»
    [CC art. 21] «que podrá denegarla por motivos razonados de orden público o interés nacional» -/
def mayBeGranted (enough : Bool) (goodConduct integration publicOrderReason : Finding) : Option Bool :=
  if !enough then some false
  else match goodConduct, integration, publicOrderReason with
    | .denied, _, _ | _, .denied, _ | _, _, .established => some false
    | .established, .established, .denied => some true
    | _, _, _ => none

/-- Day on which the grant lapses. [CC art. 21] «caducan a los ciento ochenta días siguientes a su notificación, si en este plazo no comparece el interesado ante funcionario competente para cumplir los requisitos del
    artículo 23» Reading adopted: days of the calendar, by art. 5 of the Code. -/
def takeOathBy (notified : Date) : Date := civilExpiry notified (.days 180)

/-- What makes the acquisition valid. [CC art. 23] «Que el mayor de catorce años y capaz para prestar una declaración por sí jure o prometa fidelidad al Rey y obediencia a la Constitución y a las leyes.» «Que la misma
    persona declare que renuncia a su anterior nacionalidad. Quedan a salvo de este requisito los naturales de países mencionados en el apartado 1 del artículo 24 y los sefardíes originarios de España.» «Que la
    adquisición se inscriba en el Registro Civil español.» -/
def acquisitionValid (age : Nat) (oath renounced fromArticle24OrSephardi registered : Bool) : Bool :=
  registered && (decide (age < 14) || (oath && (renounced || fromArticle24OrSephardi)))

theorem no_citizenship_without_register (a : Nat) (o r f : Bool) : acquisitionValid a o r f false = false := by simp [acquisitionValid]

/-! ## Loss and recovery -/

/-- A Spaniard who acquires another citizenship of one's own will, or uses only the foreign one. -/
structure Emigrant where
  emancipated : Bool
  livesAbroad : Bool
  spanishByOrigin : Bool
  /-- The new citizenship is of an Ibero-American country, Andorra, the Philippines, Equatorial Guinea or Portugal. -/
  privilegedCountry : Bool
  /-- By acquisition; false: exclusive use of a foreign citizenship held before emancipation. -/
  byAcquisition : Bool
  /-- The day of acquisition, or of emancipation. -/
  since : Date
  declaredToKeep : Option Date
  deriving DecidableEq, Repr

/-- Whether Spanish citizenship has been lost by day `today`.
    [CC art. 24] «Pierden la nacionalidad española los emancipados que, residiendo habitualmente en el extranjero, adquieran voluntariamente otra nacionalidad o utilicen exclusivamente la nacionalidad extranjera que
    tuvieran atribuida antes de la emancipación. La pérdida se producirá una vez que transcurran tres años, a contar, respectivamente, desde la adquisición de la nacionalidad extranjera o desde la emancipación. No
    obstante, los interesados podrán evitar la pérdida si dentro del plazo indicado declaran su voluntad de conservar la nacionalidad española al encargado del Registro Civil. La adquisición de la nacionalidad de países
    iberoamericanos, Andorra, Filipinas, Guinea Ecuatorial o Portugal no es bastante para producir, conforme a este apartado, la pérdida de la nacionalidad española de origen.» -/
def Emigrant.lost (e : Emigrant) (today : Date) : Bool :=
  let limit := civilExpiry e.since (.years 3)
  e.emancipated && e.livesAbroad && !(e.byAcquisition && e.privilegedCountry && e.spanishByOrigin) && decide (limit < today) &&
    !((e.declaredToKeep.map fun d => decide (d ≤ limit)).getD false)

/-- Who goes on living in Spain loses nothing by art. 24 for a second passport; a naturalised citizen can by art. 25. -/
theorem residents_keep_citizenship (e : Emigrant) (t : Date) (h : e.livesAbroad = false) : e.lost t = false := by simp [Emigrant.lost, h]

/-- The privilege for the Ibero-American countries protects only Spaniards by origin. A naturalised Spaniard who later acquires the citizenship of Mexico and lives there loses the Spanish one after three
    years, though art. 23 lets a Mexican become Spanish without renouncing. -/
theorem naturalised_not_protected :
    (Emigrant.mk true true false true true ⟨2020, 1, 1⟩ none).lost ⟨2026, 1, 1⟩ = true ∧
    (Emigrant.mk true true true true true ⟨2020, 1, 1⟩ none).lost ⟨2026, 1, 1⟩ = false ∧ acquisitionValid 30 true false true true = true := by decide

/-- Second generation born abroad. [CC art. 24] «perderán, en todo caso, la nacionalidad española si no declaran su voluntad de conservarla ante el encargado del Registro Civil en el plazo de tres años, a contar desde su
    mayoría de edad o emancipación» for those who are born and live abroad, as their Spanish parent was born there, and have the citizenship of the country. -/
def keepDeclarationBy (majorityOrEmancipation : Date) : Date := civilExpiry majorityOrEmancipation (.years 3)

/-- [CC art. 24] «En todo caso, pierden la nacionalidad española los españoles emancipados que renuncien expresamente a ella, si tienen otra nacionalidad y residen habitualmente en el extranjero.» -/
def renunciationWorks (emancipated otherCitizenship livesAbroad : Bool) : Bool := emancipated && otherCitizenship && livesAbroad

/-- Nobody becomes stateless by renouncing. -/
theorem no_renunciation_into_statelessness (e a : Bool) : renunciationWorks e false a = false := by simp [renunciationWorks]

/-- Further grounds only for those who are not Spanish by origin. [CC art. 25] «Cuando durante un período de tres años utilicen exclusivamente la nacionalidad a la que hubieran declarado renunciar al adquirir la
    nacionalidad española.» «Cuando entren voluntariamente al servicio de las armas o ejerzan cargo político en un Estado extranjero contra la prohibición expresa del Gobierno.» -/
def lostAsPunishment (byOrigin : Bool) (yearsUsingRenounced : Nat) (forbiddenForeignService : Bool) : Bool :=
  !byOrigin && (decide (3 ≤ yearsUsingRenounced) || forbiddenForeignService)

theorem origin_cannot_be_taken (y : Nat) (s : Bool) : lostAsPunishment true y s = false := by simp [lostAsPunishment]

/-- Last day of the action to annul a citizenship got by fraud. [CC art. 25] «La sentencia firme que declare que el interesado ha incurrido en falsedad, ocultación o fraude en la adquisición de la nacionalidad española
    produce la nulidad de tal adquisición» «dentro del plazo de quince años» Reading adopted: from the acquisition; the article does not name the first day. -/
def annulBy (acquired : Date) : Date := civilExpiry acquired (.years 15)

/-- Art. 18 makes a citizenship held for ten years safe although its title is annulled, and art. 25 lets it be annulled for fifteen. Between the two only good faith decides, since fraud excludes art. 18. -/
theorem ten_years_do_not_heal_fraud : consolidated 12 false true = false ∧ consolidated 12 true true = true := by decide

/-- Recovery. [CC art. 26] «Ser residente legal en España. Este requisito no será de aplicación a los emigrantes ni a los hijos de emigrantes. En los demás casos podrá ser dispensado por el Ministro de Justicia cuando concurran
    circunstancias excepcionales.» «Declarar ante el encargado del Registro Civil su voluntad de recuperar la nacionalidad española.» «Inscribir la recuperación en el Registro Civil.» «sin previa habilitación concedida
    discrecionalmente por el Gobierno, los que se encuentren incursos en cualquiera de los supuestos previstos en el artículo anterior» -/
def mayRecover (resident emigrantOrChild dispensed declared registered article25 enabledByGovernment : Bool) : Bool :=
  (resident || emigrantOrChild || dispensed) && declared && registered && (!article25 || enabledByGovernment)

/-! ## Legal persons, rights of foreigners -/

/-- [CC art. 28] «Las corporaciones, fundaciones y asociaciones, reconocidas por la ley y domiciliadas en España, gozarán de la nacionalidad española» Companies have their own rule in the act on companies. -/
def bodyIsSpanish (recognised seatInSpain legalPerson : Bool) : Bool := recognised && seatInSpain && legalPerson

/-- [CC art. 27] «Los extranjeros gozan en España de los mismos derechos civiles que los españoles, salvo lo dispuesto en las Leyes especiales y en los Tratados.» -/
def civilRightHeld (_spanish : Bool) (specialLawExcludesForeigners : Bool) : Bool := _spanish || !specialLawExcludesForeigners

end SpanishLaw.Public.Citizenship
