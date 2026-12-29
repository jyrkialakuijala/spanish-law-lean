import SpanishLaw.Business.CooperativeFinance

/-!
# Classes of cooperatives: housing, consumers, farm and food, land, services, sea, transport, mixed, second degree

What the state act says of each class beside the general rules (`Business/Cooperatives`, `Business/CooperativeFinance`). It governs only cooperatives that do not work mainly in one autonomous community; for the others the act of that community (`Cooperatives.stateActGoverns`). Worker cooperatives are in `Business/WorkerCooperatives`.

COVERS L:1999:27 4, 6, 77-79, 88-107
LEFT OUT L:1999:27 101, 104: cooperatives of insurance and of credit follow acts of their own first
LEFT OUT L:1999:27 78: contents of the instructions of the head of a group
LEFT OUT L:1999:27 79: benefits of concentration
-/

namespace SpanishLaw.Business.CooperativeClasses

open SpanishLaw.Core

/-! ## Classes, and business with third persons -/

/-- [L:1999:27 art. 6] «Cooperativas de trabajo asociado. – Cooperativas de consumidores y usuarios. – Cooperativas de viviendas. – Cooperativas agroalimentarias. – Cooperativas de explotación comunitaria de la tierra. – Cooperativas de servicios. – Cooperativas del mar. – Cooperativas de transportistas. – Cooperativas de seguros. – Cooperativas sanitarias. – Cooperativas de enseñanza. – Cooperativas de crédito.» -/
inductive Class where
  | work
  | consumers
  | housing
  | farmAndFood
  | commonLand
  | services
  | sea
  | transport
  | insurance
  | health
  | teaching
  | credit
  deriving DecidableEq, Repr

/-- Limit on business with third persons. -/
inductive OutsideLimit where
  /-- Part of all business, in basis points. -/
  | ofAll (bp : BasisPoints)
  /-- Part of the business done with members. -/
  | ofMembers (bp : BasisPoints)
  /-- The class rule sets no figure. -/
  | noFigure
  /-- Only where another rule allows it. -/
  | onlyBySpecialRule
  /-- The rule is found elsewhere: work is done for third persons by nature, housing has rules on what may be sold, the rest follow other law. -/
  | elsewhere
  deriving DecidableEq, Repr

/-- [L:1999:27 art. 93] «Las cooperativas agroalimentarias podrán realizar un volumen de operaciones con terceros no socios que no sobrepase el 50 por ciento del total de las de la cooperativa.»
    [L:1999:27 art. 94] «No obstante lo establecido en el número anterior, las cooperativas de explotación comunitaria de la tierra podrán realizar operaciones con terceros no socios con los límites que se establecen en el artículo 93.4 de la presente Ley»
    [L:1999:27 art. 99] «No obstante lo establecido en los números anteriores de este artículo, será de aplicación a las cooperativas del mar lo previsto sobre operaciones con terceros en el artículo 93, si bien referido a productos de la pesca»
    [L:1999:27 art. 98] «No obstante lo establecido en los apartados anteriores de este artículo, las cooperativas de servicios, podrán realizar actividades y servicios cooperativizados con terceros no socios, hasta un cincuenta por ciento del volumen total de la actividad cooperativizada realizada con sus socios.»
    [L:1999:27 art. 88] «Las cooperativas de consumidores y usuarios podrán realizar operaciones cooperativizadas con terceros no socios, dentro de su ámbito territorial, si así lo prevén sus Estatutos.»
    [L:1999:27 art. 100] «Las cooperativas de transportistas podrán desarrollar operaciones con terceros no socios siempre que una norma específica así lo autorice.» -/
def Class.outsideLimit : Class → OutsideLimit
  | .farmAndFood | .commonLand | .sea => .ofAll 5000
  | .services => .ofMembers 5000
  | .consumers => .noFigure
  | .transport => .onlyBySpecialRule
  | .work | .housing | .insurance | .health | .teaching | .credit => .elsewhere

/-- Whether business with third persons is allowed; `none` where the rule is elsewhere. [L:1999:27 art. 4] «Las sociedades cooperativas podrán realizar actividades y servicios cooperativizados con terceros no socios sólo cuando lo prevean los Estatutos, en las condiciones y con las limitaciones que establece la presente Ley, así como otras Leyes de carácter sectorial que les sean de aplicación.»
    A cooperative in danger can get leave for more: «No obstante, toda sociedad cooperativa, cualquiera que sea su clase, cuando, por circunstancias excepcionales no imputables a la misma, el operar exclusivamente con sus socios y, en su caso, con terceros dentro de los límites establecidos por esta Ley en atención a la clase de cooperativa de que se trate, suponga una disminución de actividad que ponga en peligro su viabilidad económica, podrá ser autorizada», [L:1999:27 art. 4] «por el plazo y hasta la cuantía que fije la autorización»; `authorised`: the business stays within both. -/
def outsideBusinessAllowed (c : Class) (inStatutes specialRule authorised : Bool) (withMembers withOthers : NatCents) : Option Bool :=
  if withOthers = 0 || authorised then some true
  else if c.outsideLimit = .elsewhere then none
  else if !inStatutes then some false
  else match c.outsideLimit with
    | .ofAll bp => some (decide (10000 * withOthers ≤ bp * (withMembers + withOthers)))
    | .ofMembers bp => some (decide (10000 * withOthers ≤ bp * withMembers))
    | .noFigure => some true
    | .onlyBySpecialRule => some specialRule
    | .elsewhere => none

/-- A worker cooperative sells what its members make: for that no clause in its statutes is asked under the limits of other classes. -/
theorem worker_cooperative_not_judged_here (s r : Bool) : outsideBusinessAllowed .work s r false 0 (euros 1000) = none := by cases s <;> cases r <;> decide

/-- The same words, fifty per cent, mean one half of the whole in a farm cooperative and one third in a cooperative of services, since the bases differ. -/
theorem fifty_per_cent_twice (m t : NatCents) (h : 0 < t) :
    (outsideBusinessAllowed .farmAndFood true false false m t = some true ↔ t ≤ m) ∧ (outsideBusinessAllowed .services true false false m t = some true ↔ 3 * t ≤ m + t) := by
  have : t ≠ 0 := Nat.ne_of_gt h
  constructor <;> simp [outsideBusinessAllowed, Class.outsideLimit, this] <;> unfold NatCents at * <;> omega

/-- Farm and food cooperatives may also serve daily needs of members and neighbours. [L:1999:27 art. 93] «En todo caso, el volumen de operaciones de la Cooperativa por las actividades recogidas en el párrafo anterior no podrá exceder el veinticinco por ciento del volumen total de sus operaciones.» -/
def ruralServicesAllowed (ruralServices all : NatCents) : Bool := decide (4 * ruralServices ≤ all)

/-- Agreements between cooperatives: the business counts as done with members, and at least one half of the result goes to the compulsory reserve. [L:1999:27 art. 79] «teniendo tales hechos la misma consideración que las operaciones cooperativizadas con las propias personas socias» «Los resultados de estas operaciones se imputarán al menos en un cincuenta por ciento al fondo de reserva obligatorio y de acuerdo con lo que se establezca en los estatutos.» -/
def toReserveFromAgreements (result : NatCents) : NatCents := (result + 1) / 2

/-- The rules on worker or on consumer cooperatives rule two mixed classes. [L:1999:27 art. 102] «A las cooperativas sanitarias les serán de aplicación las normas establecidas en la presente Ley para las de trabajo asociado o para las de servicios, según proceda, cuando los socios sean profesionales de la medicina; cuando los socios sean los destinatarios de la asistencia sanitaria se aplicarán a la sociedad las normas sobre cooperativas de consumidores y usuarios»
    [L:1999:27 art. 103] «A las cooperativas de enseñanza les serán de aplicación las normas establecidas en la presente Ley para las cooperativas de consumidores y usuarios, cuando asocien a los padres de los alumnos, a sus representantes legales o a los propios alumnos.» «Cuando la cooperativa de enseñanza asocie a profesores y a personal no docente y de servicios, le serán de aplicación las normas de la presente Ley reguladoras de las cooperativas de trabajo asociado.» With both kinds of members in a health cooperative the rules on cooperatives for several purposes come in, see `organsRepresentAll`: [L:1999:27 art. 102] «cuando se den las condiciones previstas en el artículo 105 se aplicará la normativa sobre cooperativas integrales» -/
inductive Membership where
  | providersWhoWorkInIt
  | providersInPracticeOfTheirOwn
  | recipients
  deriving DecidableEq, Repr

def rulesOf (c : Class) (m : Membership) : Class :=
  match c, m with
  | .health, .providersWhoWorkInIt | .teaching, .providersWhoWorkInIt => .work
  | .health, .providersInPracticeOfTheirOwn => .services
  | .health, .recipients | .teaching, .recipients => .consumers
  | c, _ => c

/-- A cooperative for several purposes keeps the rules of each and has each in its organs. [L:1999:27 art. 105] «con observancia de lo regulado para cada una de dichas actividades» «En los órganos sociales de las cooperativas integrales deberá haber siempre representación de las actividades integradas en la cooperativa.» -/
def organsRepresentAll (activities represented : List Class) : Bool := activities.all represented.contains

/-- [L:1999:27 art. 106] «Serán calificadas como de iniciativa social aquellas cooperativas que, sin ánimo de lucro y con independencia de su clase, tienen por objeto social, bien la prestación de servicios asistenciales mediante la realización de actividades sanitarias, educativas, culturales u otras de naturaleza social, o bien el desarrollo de cualquier actividad económica que tenga por finalidad la integración laboral de personas que sufran cualquier clase de exclusión social y, en general, la satisfacción de necesidades sociales no atendidas por el mercado.» They keep the rules of their class. -/
def socialInitiative (nonProfit socialServices integrationByWorkOrUnmetNeeds : Bool) : Bool := nonProfit && (socialServices || integrationByWorkOrUnmetNeeds)

/-! ## Housing -/

/-- Who can be a member. [L:1999:27 art. 89] «Las cooperativas de viviendas asocian a personas físicas que precisen alojamiento y/o locales para sí y las personas que con ellas convivan. También podrán ser socios los entes públicos y las entidades sin ánimo de lucro, que precisen alojamiento para aquellas personas que dependientes de ellos tengan que residir, por razón de su trabajo o función, en el entorno de una promoción cooperativa o que precisen locales para desarrollar sus actividades.»
    Where the only purpose is common buildings, upkeep and services «podrán ser socios cualquier tipo de personas». -/
inductive HousingMember where
  | individual
  | publicOrNonProfit
  | otherEntity
  deriving DecidableEq, Repr

def mayJoinHousing (m : HousingMember) (needsRooms onlyCommonServices : Bool) : Bool := onlyCommonServices || (needsRooms && decide (m ≠ .otherEntity))

/-- What the cooperative can sell or let to outsiders. [L:1999:27 art. 89] «Las cooperativas de viviendas podrán enajenar o arrendar a terceros, no socios, los locales comerciales y las instalaciones y edificaciones complementarias de su propiedad. La Asamblea General acordará el destino del importe obtenido» Of dwellings the text says nothing here: `none`. -/
inductive Premises where
  | dwelling
  | shop
  | annex
  deriving DecidableEq, Repr

def saleToOutsiders : Premises → Option Bool
  | .shop | .annex => some true
  | .dwelling => none

/-- Greatest deduction, in basis points, from the sums that a member paid for his dwelling when he leaves. [L:1999:27 art. 89] «Los Estatutos podrán prever en qué casos la baja de un socio es justificada y para los restantes, la aplicación, en la devolución de las cantidades entregadas por el mismo para financiar el pago de las viviendas y locales, de las deducciones a que se refiere el apartado 3 del artículo 51, hasta un máximo del 50 por 100 de los porcentajes que en el mismo se establecen.»
    Art. 51.3 allows the statutes up to thirty per cent. Without a clause nothing is deducted. -/
def housingDeduction (inStatutes : Option BasisPoints) (justified : Bool) : BasisPoints :=
  if justified then 0 else match inStatutes with | none => 0 | some b => min b 1500

/-- Sums paid for the dwelling, less the deduction. -/
def housingRefund (paid : NatCents) (inStatutes : Option BasisPoints) (justified : Bool) : NatCents := paid - paid * housingDeduction inStatutes justified / 10000

/-- Whatever the statutes say, at least 85 per cent of the money for the dwelling comes back. -/
theorem most_comes_back (p : NatCents) (s : Option BasisPoints) (j : Bool) : 85 * p ≤ 100 * housingRefund p s j := by
  have h : housingDeduction s j ≤ 1500 := by
    unfold housingDeduction; split
    · decide
    · split
      · decide
      · exact Nat.min_le_right _ _
  have h2 : p * housingDeduction s j / 10000 ≤ p * 1500 / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  unfold housingRefund NatCents BasisPoints at *
  omega

/-- When it comes back. [L:1999:27 art. 89] «Las cantidades a que se refiere el párrafo anterior, así como las aportaciones del socio al capital social, deberán reembolsarse a éste en el momento en que sea sustituido en sus derechos y obligaciones por otro socio.» Reading adopted: if nobody takes his place, the five years of art. 51 are the end for the contributions to the capital; for the sums paid for the dwelling the text has no last day. -/
def housingRefundDue (left : Date) (replaced : Option Date) (contributionToCapital : Bool) : Option Date :=
  match replaced, contributionToCapital with
  | some r, true => some (Date.min r (civilExpiry left (.years 5)))
  | some r, false => some r
  | none, true => some (civilExpiry left (.years 5))
  | none, false => none

/-- FINDING: a member who leaves before the houses are built and is not replaced has a last day for his small contribution to the capital, but none for the large sums that he paid towards the dwelling: art. 89.5 ties their return to a new member alone. -/
theorem no_last_day_for_the_large_sum (d : Date) : housingRefundDue d none false = none ∧ (housingRefundDue d none true).isSome = true := ⟨rfl, rfl⟩

/-- [L:1999:27 art. 89] «Ninguna persona podrá desempeñar simultáneamente el cargo de miembro del Consejo Rector en más de una cooperativa de viviendas. Los miembros del Consejo Rector en ningún caso podrán percibir remuneraciones o compensaciones por el desempeño del cargo, sin perjuicio de su derecho a ser resarcidos por los gastos que se les origine.» -/
def housingCouncillorAllowed (otherHousingCouncils : Nat) (pay : NatCents) : Bool := decide (otherHousingCouncils = 0) && decide (pay = 0)
def payableToHousingCouncillor (expenses _agreedPay : NatCents) : NatCents := expenses

/-- Phases are kept apart. [L:1999:27 art. 90] «estará obligada a dotar a cada una de ellas de autonomía de gestión y patrimonial, para lo que deberá llevar una contabilidad independiente con relación a cada una, sin perjuicio de la general de la cooperativa» «Deberán constituirse por cada fase o promoción Juntas especiales de socios, cuya regulación deberán de contener los Estatutos»
    «Los bienes que integre el patrimonio debidamente contabilizado de una promoción o fase no responderán de las deudas de las restantes.» Whether a creditor of phase `debtOf` can turn to the goods of phase `goodsOf`. -/
def goodsAnswer (debtOf goodsOf : Nat) (separateAccountsKept : Bool) : Bool := decide (debtOf = goodsOf) || !separateAccountsKept

theorem separation_needs_accounts (a b : Nat) (h : a ≠ b) : goodsAnswer a b true = false ∧ goodsAnswer a b false = true := by simp [goodsAnswer, h]

/-- Audit before the accounts go to the assembly. [L:1999:27 art. 91] «a) Que la cooperativa tenga en promoción, entre viviendas y locales, un número superior a cincuenta. b) Cualquiera que sea el número de viviendas y locales en promoción, cuando correspondan a distintas fases, o cuando se construyan en distintos bloques que constituyan, a efectos económicos, promociones diferentes. c) Que la cooperativa haya otorgado poderes relativos a la gestión empresarial a personas físicas o jurídicas, distintas de los miembros del Consejo Rector. d) Cuando lo prevean los Estatutos o lo acuerde la Asamblea General.»
    The general rules on audit hold besides: «No obstante lo establecido en el apartado anterior, será de aplicación, en cualquier caso, a este precepto lo recogido en la presente Ley sobre esta materia.» -/
def housingAuditNeeded (unitsInPromotion : Nat) (severalPhasesOrBlocks managerWithPowers statutesOrAssembly generalRule : Bool) : Bool :=
  decide (50 < unitsInPromotion) || severalPhasesOrBlocks || managerWithPowers || statutesOrAssembly || generalRule

/-- A cooperative that leaves the work to a management firm is audited however small it is. -/
theorem manager_means_audit (n : Nat) (a b c : Bool) : housingAuditNeeded n a true b c = true := by simp [housingAuditNeeded]

/-- Last day on which a member must offer his dwelling to the cooperative before he sells it. [L:1999:27 art. 92] «el socio que pretendiera transmitir «inter vivos» sus derechos sobre la vivienda o local, antes de haber transcurrido cinco años u otro plazo superior fijado por los Estatutos, que no podrá ser superior a diez desde la fecha de concesión de la licencia de primera ocupación de la vivienda o local, o del documento que legalmente le sustituya, y de no existir, desde la entrega de la posesión de la vivienda o local, deberá ponerlos a disposición de la cooperativa, la cual los ofrecerá a los solicitantes de admisión como socios por orden de antigüedad» -/
def offerYears (inStatutes : Option Nat) : Nat := max 5 (min 10 (inStatutes.getD 5))
def mustOfferUntil (occupationLicence : Option Date) (possession : Date) (inStatutes : Option Nat) : Date := civilExpiry (occupationLicence.getD possession) (.years (offerYears inStatutes))

theorem between_five_and_ten (s : Option Nat) : 5 ≤ offerYears s ∧ offerYears s ≤ 10 := by unfold offerYears; omega

/-- To whom he gives it. [L:1999:27 art. 92] «Las limitaciones establecidas en los números anteriores de este artículo no serán de aplicación cuando el socio transmita sus derechos sobre la vivienda o local a sus ascendientes o descendientes, así como en las transmisiones entre cónyuges decretadas o aprobadas judicialmente en los casos de separación o divorcio.» -/
inductive Acquirer where
  | ascendantOrDescendant
  | spouseByJudgmentOnDivorce
  /-- Also a spouse in any other case, and a brother or sister. -/
  | anyoneElse
  deriving DecidableEq, Repr

/-- State of the offer. -/
structure HousingSale where
  acquirer : Acquirer
  mustOfferUntil : Date
  offered : Option Date
  /-- An applicant for membership has used the preference in time. -/
  taken : Bool
  sold : Date

/-- Whether he may sell freely on that day. [L:1999:27 art. 92] «Transcurridos tres meses desde que el socio puso en conocimiento del Consejo Rector el propósito de transmitir sus derechos sobre la vivienda o local, sin que ningún solicitante de admisión como socio por orden de antigüedad haga uso del derecho de preferencia para la adquisición de los mismos, el socio queda autorizado para transmitirlos, «inter vivos», a terceros no socios.» «No obstante, transcurrido un año desde que se comunicó la intención de transmitir sin haber llevado a cabo la transmisión, deberá repetirse el ofrecimiento a que se refiere el párrafo primero.» -/
def HousingSale.free (s : HousingSale) : Bool :=
  decide (s.acquirer ≠ .anyoneElse) || decide (s.mustOfferUntil < s.sold) ||
    match s.offered with
    | none => false
    | some o => !s.taken && decide (civilExpiry o (.months 3) < s.sold) && decide (s.sold ≤ civilExpiry o (.years 1))

theorem window_of_nine_months :
    let s : HousingSale := ⟨.anyoneElse, ⟨2030, 1, 1⟩, some ⟨2026, 1, 10⟩, false, ⟨2026, 4, 10⟩⟩
    s.free = false ∧ ({ s with sold := ⟨2026, 4, 11⟩ } : HousingSale).free = true ∧ ({ s with sold := ⟨2027, 1, 10⟩ } : HousingSale).free = true ∧ ({ s with sold := ⟨2027, 1, 11⟩ } : HousingSale).free = false := by decide

/-- One payment and the price index (times 1000) on its day. -/
structure Payment where
  sum : NatCents
  index : Nat

/-- Price for the preference: what he paid, brought up to date from each payment to the notice. [L:1999:27 art. 92] «El precio de tanteo será igual a la cantidad desembolsada por el socio que transmite sus derechos sobre la vivienda o local, incrementada con la revalorización que haya experimentado, conforme al índice de precios al consumo, durante el período comprendido entre las fechas de los distintos desembolsos parciales y la fecha de la comunicación de la intención de transmisión» The market price plays no part. A fall of prices is not foreseen: «incrementada». -/
def preferencePrice (payments : List Payment) (indexNow : Nat) : NatCents := (payments.map fun p => p.sum * max indexNow p.index / p.index).sum

/-- Never less than he paid. -/
theorem price_at_least_paid (l : List Payment) (now : Nat) (h : ∀ p ∈ l, 0 < p.index) : (l.map Payment.sum).sum ≤ preferencePrice l now := by
  unfold preferencePrice
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : 0 < a.index := h a (List.mem_cons_self ..)
    refine Nat.add_le_add ?_ (ih fun p hp => h p (List.mem_cons_of_mem _ hp))
    exact (Nat.le_div_iff_mul_le ha).mpr (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

/-- Whether the cooperative can take the dwelling back from a buyer after a sale without the offer. [L:1999:27 art. 92] «la cooperativa, si quisiera adquirirlos algún solicitante de admisión como socio, ejercerá el derecho de retracto, debiendo reembolsar al comprador el precio que señala el número anterior de este artículo, incrementado con los gastos a que se refiere el número 2 del artículo 1.518 del Código Civil. Los gastos contemplados por el número 1 del referido artículo del Código Civil serán a cargo del socio que incumplió»
    «El derecho de retracto podrá ejercitarse, durante un año, desde la inscripción de la transmisión en el Registro de la Propiedad, o, en su defecto, durante tres meses, desde que el retrayente tuviese conocimiento de dicha transmisión.» -/
def takeBackUntil (registered known : Option Date) : Option Date :=
  match registered, known with
  | some r, _ => some (civilExpiry r (.years 1))
  | none, some k => some (civilExpiry k (.months 3))
  | none, none => none

/-- The buyer gets the capped price, not what he paid. -/
def buyerGets (cappedPrice necessaryAndUsefulExpenses _pricePaid : NatCents) : NatCents := cappedPrice + necessaryAndUsefulExpenses

theorem buyer_loses_the_difference (c e p : NatCents) (h : c + e < p) : buyerGets c e p < p := h

/-! ## Farm and food; common working of land -/

/-- Longest time that a member of a farm and food cooperative can be bound: by the statutes ten years; by a special commitment of the assembly five more. [L:1999:27 art. 93] «Los estatutos establecerán el tiempo mínimo de permanencia de personas socias en la cooperativa, que no podrá ser superior a diez años. Cuando concurran circunstancias empresariales debidamente justificadas que impliquen la necesidad de asegurar la permanencia o la participación de las personas socias en la actividad cooperativizada en plazos nuevos o superiores a los exigidos en la ley o en los estatutos con carácter general, la Asamblea General podrá acordar compromisos de permanencia específicos y adicionales, determinando la duración de estos, que no podrán ser superiores a cinco años.» In force since 10 April 2026. -/
def farmStayClauseAllowed (years : Nat) : Bool := decide (years ≤ 10)
def additionalCommitmentAllowed (businessNeed : Finding) (years : Nat) : Option Bool := if years ≤ 5 then businessNeed.decide true false else some false

/-- [L:1999:27 art. 93] «La persona socia disconforme con dichos acuerdos podrá darse de baja de la cooperativa, que será calificada como justificada, siguiendo el procedimiento previsto en el artículo 17.4.» So nobody is bound to the longer time against his will. -/
def leavingOverNewCommitmentJustified (disagrees : Bool) : Bool := disagrees

/-- Twice as long as in other classes, where five years are the limit (`Cooperatives.stayClauseAllowed`). -/
theorem farm_members_bound_longer : Cooperatives.stayClauseAllowed 61 false = some false ∧ farmStayClauseAllowed 10 = true ∧ farmStayClauseAllowed 11 = false := by decide

/-- Clauses on the stay of those who bring land. [L:1999:27 art. 96] «no podrá ser superior a quince años» «podrán establecerse nuevos períodos sucesivos de permanencia obligatoria, por plazos no superiores a cinco años» -/
def landStayClauseAllowed (firstYears laterYears : Nat) : Bool := decide (firstYears ≤ 15) && decide (laterYears ≤ 5)

/-- Whether a new period begins. [L:1999:27 art. 96] «Estos plazos se aplicarán automáticamente, salvo que el socio comunique su decisión de causar baja, con una anticipación mínima de seis meses a la finalización del respectivo plazo de permanencia obligatoria.» Only if the statutes foresee new periods. -/
def landStayRenewed (statutesForesee : Bool) (periodEnds : Date) (notice : Option Date) : Bool :=
  statutesForesee && match notice with | none => true | some n => !decide (civilExpiry n (.months 6) ≤ periodEnds)

theorem land_notice_example : landStayRenewed true ⟨2026, 12, 31⟩ (some ⟨2026, 6, 30⟩) = false ∧ landStayRenewed true ⟨2026, 12, 31⟩ (some ⟨2026, 7, 1⟩) = true := by decide

/-- What the cooperative pays if it keeps the land of one who left until his period ends. [L:1999:27 art. 96] «la cooperativa podrá conservar los derechos de uso y aprovechamiento que fueron cedidos por el socio, por el tiempo que falte para terminar el período de permanencia obligatoria de éste en la cooperativa, la cual, si hace uso de dicha facultad, en compensación, abonará al socio cesante la renta media de la zona de los referidos bienes» -/
def landKeptUntil (left periodEnds : Date) : Date := Date.max left periodEnds

/-- Largest part that one member may bring. [L:1999:27 art. 96] «Ningún socio podrá ceder a la cooperativa el usufructo de tierras u otros bienes inmuebles que excedan del tercio del valor total de los integrados en la explotación, salvo que se tratase de entes públicos o sociedades en cuyo capital social los entes públicos participen mayoritariamente.» -/
def landShareAllowed (value all : NatCents) (publicEntity : Bool) : Bool := publicEntity || decide (3 * value ≤ all)

/-- Two private members alone cannot reach this limit, three can only with equal parts. -/
theorem at_least_three_landowners (a b : NatCents) (h : 0 < a + b) : landShareAllowed a (a + b) false = false ∨ landShareAllowed b (a + b) false = false := by
  simp only [landShareAllowed, Bool.false_or, decide_eq_false_iff_not]; unfold NatCents at *; omega

/-- A tenant may bring the land for as long as his own contract runs. [L:1999:27 art. 96] «El arrendatario y demás titulares de un derecho de goce, podrán ceder el uso y aprovechamiento de los bienes por el plazo máximo de duración de su contrato o título jurídico, sin que ello sea causa de desahucio o resolución del mismo.» -/
def tenantMayBringUntil (leaseEnds : Date) : Date := leaseEnds
def bringingLandEndsLease : Bool := false

/-- Works, improvements and servitudes need the ordinary majority and the owners of one half of the land brought. [L:1999:27 art. 96] «será necesario que la mayoría prevista en el número 1 del artículo 28 comprenda el voto favorable de socios que representen, al menos, el 50 por ciento de la totalidad de los bienes cuyo uso y disfrute haya sido cedido a la cooperativa» -/
def landWorksAdopted (ordinaryMajority : Bool) (landInFavour allLand : NatCents) : Bool := ordinaryMajority && decide (allLand ≤ 2 * landInFavour)

/-- Floor for the pay of working members in a year of losses on the land brought by members. [L:1999:27 art. 97] «No obstante, si la explotación de los bienes cuyo goce ha sido cedido por los socios diera lugar a pérdidas, las que correspondan a la actividad cooperativizada de prestación de trabajo sobre dichos bienes, se imputarán en su totalidad a los fondos de reserva y, en su defecto, a los socios en su condición de cedentes del goce de bienes» «una compensación mínima igual al 70 por 100 de las retribuciones satisfechas en la zona por igual trabajo y, en todo caso, no inferior al importe del salario mínimo interprofesional» -/
def workersFloor (usualPay minimumWage : NatCents) : NatCents := max ((7 * usualPay + 9) / 10) minimumWage

/-- What a member gets for land: [L:1999:27 art. 97] «la renta usual en la zona para fincas análogas» for work: advances as in a worker cooperative. Returns are shared by the two measures, the usual rent of the land and the wage of the collective agreement for the post, but only the surplus that comes from the land brought by members: [L:1999:27 art. 97] «Los excedentes disponibles que tengan su origen en los bienes cuyo goce ha sido cedido por los socios a la cooperativa, se imputarán a los socios en proporción a su respectiva actividad cooperativa» For the rest see `sharesInSurplus`. -/
def landReturn (surplus rentOfMember wageOfMember allRentAndWages : NatCents) : NatCents := surplus * (rentOfMember + wageOfMember) / allRentAndWages

/-- Who takes part in a surplus. What the cooperative earns on land that it holds under another title goes to those who work alone. [L:1999:27 art. 97] «Los excedentes disponibles que tengan su origen en los bienes incluidos en la explotación por títulos distintos a la cesión a la cooperativa del goce de los mismos por los socios, se imputarán a quienes tengan la condición de socios trabajadores, de acuerdo con las normas establecidas para las cooperativas de trabajo asociado.» -/
def sharesInSurplus (fromLandBroughtByMembers worksInIt : Bool) : Bool := fromLandBroughtByMembers || worksInIt

/-- Who only brought land gets nothing of what bought or rented land yields. -/
theorem landowner_without_work : sharesInSurplus false false = false ∧ sharesInSurplus true false = true := ⟨rfl, rfl⟩

/-- The limit on hired work of `WorkerCooperatives.withinHiredLimit` holds here too, and in health and teaching cooperatives of those who work in them (`rulesOf`). [L:1999:27 art. 95] «El número de horas/año realizadas por trabajadores con contrato de trabajo por cuenta ajena no podrá superar los límites establecidos en el artículo 80.7 de la presente Ley.» «Será de aplicación a los socios trabajadores de las cooperativas de explotación comunitaria de la tierra, sean o no simultáneamente cedentes del goce de bienes a la cooperativa, las normas establecidas en esta Ley para los socios trabajadores de las cooperativas de trabajo asociado, con las excepciones contenidas en esta sección.» -/
def hiredLimitHolds (c : Class) (m : Membership) : Bool := decide (rulesOf c m = .work) || decide (c = .commonLand)

theorem teachers_have_the_limit : hiredLimitHolds .teaching .providersWhoWorkInIt = true ∧ hiredLimitHolds .teaching .recipients = false ∧ hiredLimitHolds .commonLand .recipients = true := by decide

/-! ## Mixed cooperatives -/

/-- Votes in a mixed cooperative: of ordinary members, of shares with a vote, of supporters. [L:1999:27 art. 107] «a) Al menos el 51 por 100 de los votos se atribuirá, en la proporción que definan los Estatutos, a socios cuyo derecho de voto viene determinado en el artículo 26 de esta Ley. b) Una cuota máxima, a determinar estatutariamente, del 49 por 100 de los votos se distribuirá entre uno o varios socios titulares de partes sociales con voto»
    «c) En ningún caso la suma total de los votos asignados a las partes sociales con voto y a los socios colaboradores podrá superar el 49 por 100 del total de votos sociales de la cooperativa.» -/
def mixedVotesAllowed (ordinary shares supporters : Nat) : Bool :=
  let all := ordinary + shares + supporters
  decide (51 * all ≤ 100 * ordinary) && decide (100 * (shares + supporters) ≤ 49 * all)

/-- The two limits are one: each says the same as the other. -/
theorem one_limit_said_twice (o s c : Nat) : mixedVotesAllowed o s c = decide (51 * (o + s + c) ≤ 100 * o) := by
  unfold mixedVotesAllowed
  by_cases h : 51 * (o + s + c) ≤ 100 * o
  · have : 100 * (s + c) ≤ 49 * (o + s + c) := by omega
    simp [h, this]
  · simp [h]

/-- Money alone never rules a mixed cooperative. -/
theorem capital_never_rules (o s c : Nat) (h : mixedVotesAllowed o s c = true) (p : 0 < o + s + c) : s + c < o := by
  rw [one_limit_said_twice, decide_eq_true_eq] at h; omega

/-- [L:1999:27 art. 107] «La participación de cada uno de los dos grupos de socios en los excedentes anuales a distribuir, sean positivos o negativos, se determinará en proporción al porcentaje de votos que cada uno de los dos colectivos ostente» -/
def groupSurplus (surplus votesOfGroup allVotes : Nat) : Nat := surplus * votesOfGroup / allVotes

/-- [L:1999:27 art. 107] «La validez de cualquier modificación autorreguladora que afecte a los derechos y obligaciones de alguno de los colectivos de socios, requerirá el consentimiento mayoritario del grupo correspondiente» -/
def mixedAmendmentValid (byAssembly touchesGroup majorityOfGroup : Bool) : Bool := byAssembly && (!touchesGroup || majorityOfGroup)

/-! ## Second degree and groups -/

/-- Who can be in a cooperative of the second degree. [L:1999:27 art. 77] «Las cooperativas de segundo grado se constituyen por, al menos, dos cooperativas. También pueden integrarse en calidad de socios otras personas jurídicas, públicas o privadas y empresarios individuales, hasta un máximo del cuarenta y cinco por ciento del total de los socios, así como los socios de trabajo.» Reading adopted: working members count in the total and not in the 45 per cent. -/
def secondDegreeAllowed (cooperatives others workingMembers : Nat) : Bool := decide (2 ≤ cooperatives) && decide (100 * others ≤ 45 * (cooperatives + others + workingMembers))

/-- [L:1999:27 art. 77] «Salvo en el caso de sociedades conjuntas de estructura paritaria, ningún socio de estas cooperativas podrá tener más del 30 por 100 del capital social de la misma.» -/
def secondDegreeShareAllowed (share capital : NatCents) (jointAndEqual : Bool) : Bool := jointAndEqual || decide (10 * share ≤ 3 * capital)

/-- FINDING: two cooperatives, or three, are enough to found one of the second degree, but thirty per cent for each at most cannot add up to the capital with fewer than four. Unless it is a joint company with equal parts, the lowest number of the act is out of reach. -/
theorem three_cannot_hold_the_capital (a b c : NatCents) (h : 0 < a + b + c) :
    ¬ (secondDegreeShareAllowed a (a + b + c) false = true ∧ secondDegreeShareAllowed b (a + b + c) false = true ∧ secondDegreeShareAllowed c (a + b + c) false = true) := by
  simp only [secondDegreeShareAllowed, Bool.false_or, decide_eq_true_eq]; unfold NatCents at *; omega

/-- Councillors, auditors and liquidators are members or belong to one; outsiders with expertise only by the statutes. [L:1999:27 art. 77] «No obstante, los Estatutos podrán prever que formen parte del Consejo Rector e interventores personas cualificadas y expertas que no sean socios, ni miembros de entidades socias, hasta un tercio del total» -/
def outsideCouncillorsAllowed (outside all : Nat) (inStatutes qualified : Bool) : Bool := decide (outside = 0) || (inStatutes && qualified && decide (3 * outside ≤ all))

/-- Whether a person who represents a member in the council may vote for it in the assembly. [L:1999:27 art. 77] «no podrán representarlas en la Asamblea General de la cooperativa de segundo grado, pero deberán asistir a la misma con voz pero sin voto excepto cuando en su composición las entidades socios estén representadas por varios miembros» -/
def councillorVotesInAssembly (membersHaveSeveralDelegates : Bool) : Bool := membersHaveSeveralDelegates

/-- What each member cooperative gets at the end, the compulsory reserve included: by the business of the last five years, or since the start. [L:1999:27 art. 77] «distribuyéndose todo ello entre las cooperativas socios en proporción al volumen de la actividad cooperativizada desarrollada por cada una de ellas en la cooperativa de segundo grado durante los últimos cinco años o, en su defecto, desde su constitución» -/
def secondDegreeRemainder (remainder businessOfMember allBusiness : NatCents) : NatCents := remainder * businessOfMember / allBusiness

/-- Who disagrees with the transformation into one of the first degree leaves within a month. [L:1999:27 art. 77] «podrán separarse mediante escrito dirigido al Consejo Rector de las cooperativas de segundo grado o primer grado, según proceda, en el plazo de un mes contado a partir de la fecha de publicación del anuncio de transformación y absorción» -/
def separationUntil (announced : Date) : Date := civilExpiry announced (.months 1)

/-- Commitments to a group. [L:1999:27 art. 78] «La aprobación de la incorporación al grupo cooperativo precisará el acuerdo inicial de cada una de las entidades de base» «Los compromisos generales asumidos ante el grupo deberán formalizarse por escrito, sea en los Estatutos de la entidad cabeza de grupo, si es sociedad cooperativa, o mediante otro documento contractual que necesariamente deberá incluir la duración del mismo, caso de ser limitada, el procedimiento para su modificación, el procedimiento para la separación de una sociedad cooperativa y las facultades cuyo ejercicio se acuerda atribuir a la entidad cabeza de grupo.»
    «El documento contractual deberá elevarse a escritura pública.» -/
structure GroupContract where
  eachMemberAgreed : Bool
  inStatutesOfHeadCooperative : Bool
  /-- Another written contract with way of change, way out and powers of the head. -/
  contractComplete : Bool
  publicDeed : Bool

def GroupContract.inOrder (g : GroupContract) : Bool := g.eachMemberAgreed && (g.inStatutesOfHeadCooperative || (g.contractComplete && g.publicDeed))

/-- [L:1999:27 art. 78] «La responsabilidad derivada de las operaciones que realicen directamente con terceros las sociedades cooperativas integradas en un grupo, no alcanzará al mismo, ni a las demás sociedades cooperativas que lo integran.» -/
def groupLiableForMember : Bool := false

end SpanishLaw.Business.CooperativeClasses
