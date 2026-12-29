import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Food waste: order of uses, plans, donation agreements, left-overs, sanctions

Ley 1/2025. The duties of article 6 apply since 2 April 2026; regional acts may add to them.

COVERS L:2025:1 2-3, 5-9, 20-23, df-20
COVERS L:2022:7 55
LEFT OUT L:2022:7 55: targets of reduction, when a container counts as single-use plastic, other plastics
LEFT OUT L:2025:1 2: crop withdrawals under market measures of the European Union, to which the act does not apply
LEFT OUT L:2025:1 3: definitions of loss, waste and gleaning
LEFT OUT L:2025:1 5: rules on by-products and waste, economic incentives
LEFT OUT L:2025:1 8: training programmes of canteens
LEFT OUT L:2025:1 9: hygiene, cold chain, information for the final recipient, projects of insertion into work
LEFT OUT L:2025:1 20: other liabilities and sanctioning regimes that can apply beside this one
LEFT OUT L:2025:1 21: higher limits and additional sanctions under regional acts
-/

namespace SpanishLaw.Public.FoodWaste

open SpanishLaw.Core

/-! ## Who is bound -/

/-- Links of the food chain. [L:2025:1 art. 3] «operadores pertenecientes al sector primario, incluyendo cooperativas y demás entidades asociativas, entidades o empresas de elaboración, fabricación o distribución de alimentos, comercios al por menor, empresas del sector de la hostelería o la restauración y otros proveedores de servicios alimentarios, entidades del Tercer Sector de acción social, de iniciativa social y otras organizaciones sin ánimo de lucro que prestan servicios de distribución de alimentos donados, y las administraciones públicas»
    `otherCatering`: «centros sanitarios, centros educativos, centros penitenciarios, centros de internamiento de extranjeros, residencias de servicios sociales, y en general todos los establecimientos permanentes que ofrezcan catering o servicio de comedor» -/
inductive Activity where
  | primaryProduction | processing | retail | distribution | hospitality | otherCatering | donationEntity | administration
  deriving DecidableEq, Repr

structure Operator where
  activity : Activity
  persons : Nat
  turnover : NatCents
  balance : NatCents
  /-- Small farm within the European recommendation that the act cites: an assessment made outside this module. -/
  smallFarm : Bool
  sellsToPublic : Bool
  /-- For each establishment under the same tax number, in square metres: useful area of display and sale if the firm sells to the public, the whole establishment if not. -/
  areas : List Nat
  deriving DecidableEq, Repr

/-- [L:2025:1 art. 3] «las empresas que ocupan menos de diez personas y tienen un volumen de negocios anual o un balance general anual no superior a dos millones de euros» -/
def Operator.micro (o : Operator) : Bool :=
  decide (o.persons < 10) && (decide (o.turnover ≤ euros 2000000) || decide (o.balance ≤ euros 2000000))

/-- Total area of the establishments under one tax number. -/
def Operator.area (o : Operator) : Nat := o.areas.sum

/-- The duties of the act. -/
inductive Duty where
  | orderOfUses | plan | promoteDonationAgreements | keepFoodFit
  /-- Letting guests take away what they did not eat (article 8). -/
  | leftovers
  deriving DecidableEq, Repr

/-- The size exemption names certain activities only: farms, canteens of hospitals and schools, donation entities and administrations are not among them, whatever their area. What counts is the sum of the establishments of one tax number.
    [L:2025:1 art. 6] «Quedan exceptuadas de las obligaciones del presente apartado cuatro las actividades de transformación, comercio minorista, distribución alimentaria, hostelería o restauración desarrolladas en establecimientos iguales o inferiores a 1.300 m2 en el caso de empresas que no dispongan de venta al público, o con una superficie útil de exposición y venta al público inferior o igual a 1.300 m2 en el caso de empresas de venta al público. En todo caso, con independencia de su superficie, quedarán obligados los establecimientos que operen bajo un mismo código de identificación fiscal y que, en su conjunto, superen los 1.300 m2 de superficie teniendo en cuenta los criterios anteriores.» -/
def Operator.exemptBySize (o : Operator) : Bool :=
  match o.activity with
  | .processing | .retail | .distribution | .hospitality => decide (o.area ≤ 1300)
  | _ => false

/-- The plan and the agreements fall away by size; all of article 6 for micro-enterprises; everything for small farms. The left-overs bind also the smallest bar.
    [L:2025:1 art. 6] «Todos los agentes de la cadena alimentaria tienen la obligación de aplicar a las pérdidas y el desperdicio alimentario la jerarquía de prioridades» «Disponer de un plan de aplicación para la prevención de las pérdidas y desperdicio alimentario que contemple la forma en que aplicará la jerarquía de prioridades establecida en el artículo 5.» «Todos los agentes de la cadena alimentaria tienen la obligación de evitar actuaciones orientadas a dejar los alimentos en condiciones no aptas para su consumo o valorización.» «Las microempresas quedan excluidas de las obligaciones a las que se refieren los apartados anteriores del presente artículo.» «quedan excluidas de las obligaciones de esta ley»
    Readings adopted: a micro-enterprise is free of the order of uses, since article 6.1 orders it and article 6.6 lifts that, although article 5 lays the order down without naming anybody; and the duty is dated from article 6, although article 5 is in force since 2 January 2025.
    The waste act goes on applying beside: «sin perjuicio de las disposiciones de la Ley 7/2022, de 8 de abril, y otra normativa de residuos que les sean de aplicación» [L:2025:1 art. 2] «sin perjuicio de las disposiciones de la Ley 7/2022, de 8 de abril, de residuos y suelos contaminados para una economía circular, y otra normativa de residuos o sanitaria que le sea de aplicación» -/
def bound (o : Operator) (d : Duty) : Bool :=
  !o.smallFarm && match d with
    | .orderOfUses | .keepFoodFit => !o.micro
    | .plan | .promoteDonationAgreements => !o.micro && !o.exemptBySize
    | .leftovers => match o.activity with
        | .hospitality | .otherCatering => true
        | _ => false

/-- First day of the duties of article 6; the rest of the act is in force since 2 January 2025. The act was published on 2 April 2025.
    [L:2025:1 art. df-20] «La presente ley entrará en vigor el 2 de enero de 2025.» «No obstante, la disposición adicional sexta, la disposición derogatoria y las disposiciones finales primera, segunda y séptima a décima, entrarán en vigor el día siguiente al de la publicación de esta ley» «Las medidas obligatorias contenidas en el artículo 6 de esta ley serán aplicadas transcurrido el plazo de un año desde la publicación» -/
def firstDay : Duty → Date
  | .leftovers => ⟨2025, 1, 2⟩
  | _ => ⟨2026, 4, 2⟩

def boundOn (o : Operator) (d : Duty) (day : Date) : Bool := bound o d && decide (firstDay d ≤ day)

/-- FINDING: article 6 was given a year from publication, but the rest of the act entered into force on 2 January 2025, three months before the act was published (the act bears the date of 1 April 2025). -/
theorem in_force_before_it_was_signed : firstDay .leftovers < (⟨2025, 4, 1⟩ : Date) := by decide

private theorem le_sum_of_mem : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.sum
  | [], _, h => by cases h
  | b :: t, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | m
    · omega
    · have := le_sum_of_mem t a m; omega

/-- A chain cannot avoid the plan by keeping each shop small: one shop above the limit binds, and so do small shops that together pass it. -/
theorem sum_decides (o : Operator) (a : Nat) (h : a ∈ o.areas) (ha : 1300 < a) : o.exemptBySize = false := by
  have : a ≤ o.areas.sum := le_sum_of_mem _ a h
  unfold Operator.exemptBySize Operator.area
  split <;> simp <;> omega

/-- Whoever owes a plan owes the order of uses; the converse fails for shops up to 1 300 m². -/
theorem plan_implies_order (o : Operator) (h : bound o .plan = true) : bound o .orderOfUses = true := by
  simp only [bound, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1⟩

/-- Three shops of 500 m² under one tax number owe a plan, two do not but must still follow the order of uses; the small bar owes only the left-overs; a school canteen of 200 m² owes a plan. -/
theorem size_examples :
    bound ⟨.retail, 60, euros 9000000, euros 4000000, false, true, [500, 500, 500]⟩ .plan = true ∧
    bound ⟨.retail, 40, euros 9000000, euros 4000000, false, true, [500, 500]⟩ .plan = false ∧
    bound ⟨.retail, 40, euros 9000000, euros 4000000, false, true, [500, 500]⟩ .orderOfUses = true ∧
    bound ⟨.hospitality, 9, euros 2000000, euros 3000000, false, true, [80]⟩ .orderOfUses = false ∧
    bound ⟨.hospitality, 9, euros 2000000, euros 3000000, false, true, [80]⟩ .leftovers = true ∧
    bound ⟨.otherCatering, 30, euros 5000000, euros 3000000, false, false, [200]⟩ .plan = true := by decide

/-! ## Order of uses -/

inductive FoodUse where
  | prevention | donation | animalFeed | byProduct | recycling | energy
  deriving DecidableEq, Repr

/-- [L:2025:1 art. 5] «En primer lugar, se atenderá a la prevención de las pérdidas y el desperdicio alimentario, incorporando la transformación de los productos agrarios o alimentos que no se han vendido, pero que siguen siendo aptos para el consumo humano, en otros productos alternativos para consumo humano.» «Se procederá a la donación de alimentos y otros tipos de redistribución para consumo humano.» «En su defecto, los alimentos se dedicarán a la alimentación animal y a la fabricación de piensos» «En defecto de todas las anteriores, se emplearán como subproductos en otra industria.» «Y en última instancia, ya como residuos, al reciclado» «cuando no sea posible lo anterior, para la valorización energética mediante la obtención de biogás o de combustibles» -/
def FoodUse.rank : FoodUse → Nat
  | .prevention => 0 | .donation => 1 | .animalFeed => 2 | .byProduct => 3 | .recycling => 4 | .energy => 5

/-- A lower use is lawful when every higher one was impossible, or when the departure is justified. Throwing food away is no use of the list.
    [L:2025:1 art. 5] «no obstante, puede existir la posibilidad de adaptar las actuaciones de los agentes de la cadena alimentaria conforme a las características propias de su actividad o específicas del sector, o si se obtuviera un mejor resultado en la reducción del desperdicio alimentario, en cuyo caso se deberán justificar los motivos, ya sea por razones de factibilidad técnica, seguridad alimentaria, viabilidad económica o protección del medio ambiente, o mayor eficiencia en la gestión por eslabones anteriores, entre otros» -/
def useLawful (chosen : FoodUse) (possible : List FoodUse) (departureJustified : Bool) : Bool :=
  departureJustified || possible.all (fun u => decide (chosen.rank ≤ u.rank))

/-- The order has no ties. -/
theorem rank_injective (a b : FoodUse) (h : a.rank = b.rank) : a = b := by cases a <;> cases b <;> simp_all [FoodUse.rank]

/-- Without a justification exactly one use of the possible ones is lawful. -/
theorem lawful_use_unique (possible : List FoodUse) (a b : FoodUse) (ha : a ∈ possible) (hb : b ∈ possible)
    (la : useLawful a possible false = true) (lb : useLawful b possible false = true) : a = b := by
  simp only [useLawful, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at la lb
  exact rank_injective a b (Nat.le_antisymm (la b hb) (lb a ha))

theorem compost_instead_of_donation :
    useLawful .recycling [.donation, .recycling] false = false ∧ useLawful .recycling [.donation, .recycling] true = true := by decide

/-! ## Donation: clauses and agreements -/

inductive Clause where
  /-- Forbids the donation of food in so many words. -/
  | forbidsDonation
  /-- Makes donation dearer or harder without forbidding it. -/
  | hampersDonation
  | silent
  deriving DecidableEq, Repr

/-- The clause is void whoever agreed on it. Reading adopted: nullity is not one of the "obligations" from which article 6.6 exempts micro-enterprises. The text speaks of clauses that prevent donation expressly; on one that only hampers it, it is silent. As part of article 6 the rule applies since 2 April 2026.
    [L:2025:1 art. 6] «Ninguna estipulación contractual podrá impedir expresamente la donación de alimentos, siendo nula de pleno derecho.» -/
def Clause.void (day : Date) : Clause → Option Bool
  | .forbidsDonation => some (decide (⟨2026, 4, 2⟩ ≤ day))
  | .hampersDonation => none
  | .silent => some false

structure DonationAgreement where
  collectionTransportStorage : Bool
  commitmentsOfTheChain : Bool
  donorSelectsFood : Bool
  recipientMayReject : Bool
  rejectionMustBeJustified : Bool
  deriving DecidableEq, Repr

/-- Least content of the agreement. A clause by which the recipient picks the food, or must take whatever comes, falls short of it.
    [L:2025:1 art. 7] «Las condiciones de la recogida, transporte y almacenamiento de los productos.» «Los compromisos de los agentes de la cadena.» «La selección de los alimentos a donar la hará el agente donante.» «La posibilidad de que la organización receptora rechace la donación, debiendo quedar debidamente justificado.» -/
def DonationAgreement.complete (a : DonationAgreement) : Bool :=
  a.collectionTransportStorage && a.commitmentsOfTheChain && a.donorSelectsFood && a.recipientMayReject && a.rejectionMustBeJustified

/-- After a justified rejection the donor settles how the goods come back and applies the order of uses again; donation to this recipient has dropped out.
    [L:2025:1 art. 7] «El agente donante deberá aplicar la jerarquía de prioridades contemplada en el apartado 1 del artículo 5 para la gestión de la donación rechazada. El agente donante decidirá las condiciones de devolución (recogida y transporte), conforme al convenio formalizado.» -/
def afterRejection (stillPossible : List FoodUse) (chosen : FoodUse) (justified : Bool) : Bool := useLawful chosen stillPossible justified

/-- No duty to seek agreements where they are not viable and this is justified. [L:2025:1 art. 6] «Promover acuerdos o convenios para donar sus excedentes de alimentos a entidades de iniciativa social y otras organizaciones sin ánimo de lucro o bancos de alimentos, excepto en los casos en que resulte inviable y quede debidamente justificado conforme al artículo 5.2.» -/
def mustSeekAgreement (o : Operator) (day : Date) (notViable justified : Bool) : Bool :=
  boundOn o .promoteDonationAgreements day && !(notViable && justified)

/-- Can the entity that hands out donated food sell it? Only a social enterprise within article 5.4 of the act on the social economy.
    [L:2025:1 art. 9] «Destinar la donación de los productos recibidos a personas en situación de vulnerabilidad, quedando expresamente prohibida la comercialización de los mismos. Esta prohibición no será de aplicación a las entidades comprendidas en el artículo 5.4 de la Ley 5/2011, de 29 de marzo, de Economía Social.» -/
def saleOfDonatedFoodLawful (socialEnterprise : Bool) : Bool := socialEnterprise

/-- Register of what comes in and goes out. [L:2025:1 art. 9] «Garantizar la trazabilidad de los productos donados mediante un sistema de registro de entradas y salidas de los alimentos recibidos y entregados. Quedan excluidos de las obligaciones relativas a la trazabilidad los particulares que provean alimentos sobre una base ad hoc en eventos comunitarios u otros actos benéficos, así como las organizaciones solidarias, de carácter social o de fines humanitarios que ocasionalmente reciban alimentos procedentes de donantes privados.» -/
def registerNeeded (privatePersonAdHoc charityReceivingOccasionally : Bool) : Bool := !privatePersonAdHoc && !charityReceivingOccasionally

/-- Handing out donated food by any personal condition is forbidden. [L:2025:1 art. 9] «Realizar la donación y distribución de alimentos sin discriminación por razón de discapacidad, edad, sexo, salud, orientación sexual, identidad de género, expresión de género, características sexuales, nacionalidad, situación administrativa del extranjero, origen racial o étnico, religión o creencias, territorio o cualquier otra condición o circunstancia personal o social» -/
def distributionLawful (byPersonalCondition toVulnerablePersons : Bool) : Bool := !byPersonalCondition && toVulnerablePersons

/-! ## Left-overs in restaurants -/

inductive Container where
  | singleUsePlastic
  /-- Fit for food, and reusable or easily recycled. -/
  | other
  deriving DecidableEq, Repr

structure LeftoverPolicy where
  buffetOrSimilar : Bool
  allowed : Bool
  shownClearlyInTheHouse : Bool
  container : Container
  /-- Extra price asked from the guest. -/
  charge : NatCents
  deriving DecidableEq, Repr

/-- Take-away of what was not eaten: free of charge save the price of a single-use plastic container, which the waste act orders to charge: such a box for nothing is no more lawful than a charge for another one. The menu is only the preferred place of the notice.
    [L:2025:1 art. 8] «tendrán la obligación de facilitar al consumidor que pueda llevarse, sin coste adicional alguno distinto, en su caso, del mencionado en el párrafo siguiente, los alimentos que no haya consumido, salvo en los formatos de servicio de bufé libre o similares, donde la disponibilidad de comida no está limitada, así como informar de esta posibilidad de forma clara y visible en el propio establecimiento, preferentemente en la carta o el menú» «envases aptos para el uso alimentario, reutilizables, o fácilmente reciclables» «a la obligación de su cobro» [L:2022:7 art. 55] «a partir del 1 de enero de 2023, se deberá cobrar un precio por cada uno de los productos de plástico incluidos en la parte A del anexo IV que se entregue al consumidor, diferenciándolo en el ticket de venta» -/
def LeftoverPolicy.lawful (p : LeftoverPolicy) : Bool :=
  p.buffetOrSimilar || (p.allowed && p.shownClearlyInTheHouse && (match p.container with
    | .singleUsePlastic => decide (0 < p.charge)
    | .other => decide (p.charge = 0)))

/-- One euro for a paper box is not allowed; neither is a right about which the house tells nothing. -/
theorem leftover_examples :
    LeftoverPolicy.lawful ⟨false, true, true, .other, 100⟩ = false ∧
    LeftoverPolicy.lawful ⟨false, true, false, .other, 0⟩ = false ∧
    LeftoverPolicy.lawful ⟨false, true, true, .singleUsePlastic, 20⟩ = true ∧
    LeftoverPolicy.lawful ⟨false, true, true, .singleUsePlastic, 0⟩ = false ∧
    LeftoverPolicy.lawful ⟨true, false, false, .other, 0⟩ = true := by decide

/-! ## Infringements and fines -/

inductive Grade where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

inductive Infringement where
  | orderOfUsesIgnored | agreedDonationNotMade | sectorGuideBroken | clauseAgainstDonation | donatedFoodNotHandedOut | noHelpWithFigures
  | noPlan | discriminationInDistribution | intentionalDestruction
  deriving DecidableEq, Repr

/-- The list is addressed to the communities that regulate the matter; the act does not say who applies it where a community has no act of its own.
    [L:2025:1 art. 20] «Las comunidades autónomas, en caso de regular a nivel autonómico la prevención de las pérdidas y el desperdicio alimentario, contemplarán las infracciones siguientes» «No aplicar a los alimentos la jerarquía de prioridades en la gestión del desperdicio o no justificar debidamente su falta de aplicación» «En el caso de estar obligadas, según lo indicado en el artículo 6» «siempre y cuando dispusieran de medios suficientes para ello y el motivo no estuviera contemplado en su plan de prevención» «Incumplir los compromisos contenidos en la guía sectorial de buenas prácticas» «Impedir expresamente mediante estipulación contractual la donación de alimentos.» «no entregar los excedentes alimentarios a las personas desfavorecidas, a menos que esos alimentos no se encuentren en condiciones aptas para el consumo humano por causa justificada y ajena a la entidad» «No colaborar con las administraciones públicas para la cuantificación de los residuos alimentarios.» «No contar con un plan empresarial de prevención y reducción del desperdicio y los residuos alimentarios, en caso de estar obligado a ello.» «Discriminar en el acceso al reparto de los alimentos procedentes de donación por cualquier motivo, causa, circunstancia o condición.» «Destrucción intencionada o la alteración de alimentos que reúnen condiciones adecuadas para su consumo.» -/
def Infringement.grade : Infringement → Grade
  | .noPlan | .discriminationInDistribution | .intentionalDestruction => .serious
  | _ => .minor

/-- Final sanction for an earlier infringement of the same grade. -/
def repeated (earlierFinal : Option Date) (committed : Date) : Bool :=
  match earlierFinal with
  | some f => decide (f ≤ committed) && decide (committed ≤ f.addYears 2)
  | none => false

/-- Repetition within two years of the final sanction lifts the grade by one step, once only: a minor infringement made serious by repetition never becomes very serious, and, as earlier infringement for the very serious grade, does not count either: `earlierSameGradeFinal` is the final sanction for one that was of this grade by itself.
    [L:2025:1 art. 20] «La segunda o ulterior infracción leve que suponga reiteración con cualquier otra infracción leve cometida en el plazo de dos años, contados desde la sanción por resolución firme en vía administrativa de la primera de ellas.» «Se considera infracción muy grave la segunda o ulterior infracción grave que suponga reiteración con cualquier otra infracción grave cometida en el plazo de dos años, contados desde la sanción por resolución firme en vía administrativa de la primera de ellas, salvo la prevista en el apartado b) 3º.» -/
def gradeWithHistory (i : Infringement) (earlierSameGradeFinal : Option Date) (committed : Date) : Grade :=
  match i.grade, repeated earlierSameGradeFinal committed with
  | .minor, true => .serious
  | .serious, true => .verySerious
  | g, _ => g

/-- Least and highest fine; for a minor infringement a warning can take its place.
    [L:2025:1 art. 21] «Las infracciones leves serán sancionadas con apercibimiento o multa de hasta 2.000 euros.» «Las infracciones graves serán sancionadas con multa entre 2.001 y 60.000 euros.» «Las infracciones muy graves serán sancionadas con multa entre 60.001 y 500.000 euros.» «No obstante, las comunidades autónomas podrán incrementar dichos umbrales» «sin perjuicio de lo que disponga otra normativa sectorial de aplicación» -/
def Grade.fine : Grade → NatCents × NatCents
  | .minor => (0, euros 2000)
  | .serious => (euros 2001, euros 60000)
  | .verySerious => (euros 60001, euros 500000)

/-- A time to put things right can be granted for minor infringements only. [L:2025:1 art. 22] «que puedan dar lugar a la comisión de una infracción de carácter leve conforme a esta norma, se podrá conceder al interesado un plazo adecuado y suficiente para proceder a su subsanación» -/
def Grade.mayBeGrantedTimeToCorrect (g : Grade) : Bool := decide (g = .minor)

/-- Limitation of the infringement, from the day it was committed, or from the end of a lasting one. The act has no term for the sanction itself.
    [L:2025:1 art. 23] «Infracciones leves: seis meses.» «Infracciones graves: un año.» «Infracciones muy graves: dos años.» «El plazo de prescripción de las infracciones se computará desde el día en que se hubieran cometido.» «el plazo de prescripción se computará a partir de la fecha de cese de la actividad» A proceeding known to the person stops it: «reanudándose el plazo de prescripción si el procedimiento estuviera paralizado más de un mes por causa no imputable al presunto responsable». -/
def Grade.limitation : Grade → Span
  | .minor => .months 6 | .serious => .years 1 | .verySerious => .years 2

theorem minor_never_very_serious (i : Infringement) (h : i.grade = .minor) (e : Option Date) (c : Date) :
    gradeWithHistory i e c ≠ .verySerious := by
  unfold gradeWithHistory
  rw [h]
  cases repeated e c <;> simp

/-- The ranges of the fines follow each other without a gap or an overlap (in whole euros). -/
theorem fines_adjoin :
    Grade.minor.fine.2 + euros 1 = Grade.serious.fine.1 ∧ Grade.serious.fine.2 + euros 1 = Grade.verySerious.fine.1 := by decide

/-- A shop that has no plan and was finally fined for it on 1 June 2026: on 1 June 2028 still a very serious infringement, a day later a serious one. -/
theorem repetition_example :
    gradeWithHistory .noPlan (some ⟨2026, 6, 1⟩) ⟨2028, 6, 1⟩ = .verySerious ∧
    gradeWithHistory .noPlan (some ⟨2026, 6, 1⟩) ⟨2028, 6, 2⟩ = .serious := by decide

/-- FINDING: a micro-enterprise is exempt from the duty to keep food fit for eating (article 6.6 covers 6.5), but the serious infringement of destroying good food names no exemption, unlike those of the missing plan and the agreed donation. [L:2025:1 art. 20] «en caso de estar obligado a ello» -/
theorem micro_free_of_duty_but_punishable (o : Operator) (h : o.micro = true) :
    bound o .keepFoodFit = false ∧ Infringement.intentionalDestruction.grade = .serious := by
  simp [bound, h, Infringement.grade]

/-- Infringement of the list of article 20 that answers to the breach of a duty, if there is one. -/
def Duty.infringement : Duty → Option Infringement
  | .orderOfUses => some .orderOfUsesIgnored
  | .plan => some .noPlan
  | .promoteDonationAgreements => none
  | .keepFoodFit => some .intentionalDestruction
  | .leftovers => none

/-- FINDING: the act has no infringement for the restaurant that does not let its guests take the left-overs home, nor for the firm that never seeks an agreement (only for breaking one that exists). Other regimes, such as consumer law, stay open. -/
theorem duties_without_sanction (d : Duty) : d.infringement = none ↔ d = .leftovers ∨ d = .promoteDonationAgreements := by
  cases d <;> decide

end SpanishLaw.Public.FoodWaste
