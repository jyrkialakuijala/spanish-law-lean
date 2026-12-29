import SpanishLaw.Business.Cooperatives

/-!
# Cooperatives: contributions, refund, funds, surplus, losses, merger, dissolution

For cooperatives under the state act (`Cooperatives.stateActGoverns`); where the territory is open use `Cooperatives.answer`.

COVERS L:1999:27 45-76
LEFT OUT L:1999:27 47, 49, 53, 54: voluntary contributions, revaluation, special participations, bonds
LEFT OUT L:1999:27 57, 60, 61, 62: accounting, books and audit
LEFT OUT L:1999:27 63, 64, 67, 68, 69: documents of the merger, special merger, split and transformation
LEFT OUT L:1999:27 71, 72, 73, 74, 76: liquidators, final balance and deed
-/

namespace SpanishLaw.Business.CooperativeFinance

open SpanishLaw.Core

/-! ## Contributions -/

/-- [L:1999:27 art. 45] «En las cooperativas de primer grado el importe total de las aportaciones de cada socio no podrá exceder de un tercio del capital social excepto cuando se trate de sociedades cooperativas, entidades sin ánimo de lucro o sociedades participadas mayoritariamente por cooperativas.» State act only. -/
def shareAllowed (contribution capital : NatCents) (exceptedMember : Bool) : Bool := exceptedMember || decide (3 * contribution ≤ capital)

/-- [L:1999:27 art. 46] «Las aportaciones obligatorias deberán desembolsarse, al menos, en un 25 por 100 en el momento de la suscripción» Statutes may let the council put off the payment for reasons of age, gender or other vulnerability; not modelled.
    [L:1999:27 art. 45] «Los Estatutos fijarán el capital social mínimo con que puede constituirse y funcionar la cooperativa, que deberá estar totalmente desembolsado desde su constitución.» The act sets no sum. State act only. -/
def firstPayment (compulsory : NatCents) : NatCents := (compulsory + 3) / 4

/-- [L:1999:27 art. 52] «El importe de las cuotas de ingreso de los nuevos socios, no podrá ser superior al 25 por 100 del importe de la aportación obligatoria al capital social que se le exija para su ingreso» It is never given back. State act only. -/
def entryFeeAllowed (fee compulsory : NatCents) : Bool := decide (4 * fee ≤ compulsory)

/-- Interest on contributions. [L:1999:27 art. 48] «estará condicionada a la existencia en el ejercicio económico de resultados positivos previos a su reparto, limitándose el importe máximo de las retribuciones al citado resultado positivo y, en ningún caso, excederá en más de seis puntos del interés legal del dinero» State act only. -/
def greatestRate (legalInterest : BasisPoints) : BasisPoints := legalInterest + 600
/-- State act only. -/
def interestAllowed (rate legalInterest : BasisPoints) (allInterest result : NatCents) : Bool := decide (rate ≤ greatestRate legalInterest) && decide (allInterest ≤ result)

/-- Transfer of a contribution between the living. [L:1999:27 art. 50] «únicamente a otros socios de la cooperativa y a quienes adquieran tal cualidad dentro de los tres meses siguientes a la transmisión» After a death to heirs who are or become members; else they get its value. [L:1999:27 art. 50] «En todo caso habrá de respetarse el límite impuesto en el artículo 45.6 de esta Ley.» (`shareAllowed`) State act only. -/
def transferEffective (transferred : Date) (acquirerMemberSince : Option Date) : Bool := match acquirerMemberSince with | none => false | some d => decide (d ≤ civilExpiry transferred (.months 3))

/-! ## Refund -/

/-- Kind of contribution. [L:1999:27 art. 45] «a) aportaciones con derecho de reembolso en caso de baja. b) aportaciones cuyo reembolso en caso de baja pueda ser rehusado incondicionalmente por el Consejo Rector» -/
inductive Contribution where
  | refundable
  | refusable
  deriving DecidableEq, Repr

/-- What a leaving member gets back. `losses`: those of the year and of earlier years that fall on him; `penaltyBp`: deduction in the statutes. [L:1999:27 art. 51] «En el caso de baja no justificada por incumplimiento del período de permanencia mínimo» «se podrá establecer una deducción sobre el importe resultante de la liquidación de las aportaciones obligatorias, una vez efectuados los ajustes señalados en el punto anterior. Los estatutos fijarán el porcentaje a deducir, sin que éste pueda superar el treinta por ciento.»
    «sin que se puedan efectuar deducciones, salvo las señaladas en los puntos 2 y 3 de este artículo»
    Reading adopted: a clause of more than thirty per cent counts as thirty. Simplification: the losses are taken from the compulsory part first. State act only. -/
def refund (compulsory voluntary losses : NatCents) (brokeLeastStay justified : Bool) (penaltyBp : BasisPoints) : NatCents :=
  let kept := compulsory - losses
  let penalty := if brokeLeastStay && !justified then kept * min penaltyBp 3000 / 10000 else 0
  kept - penalty + (voluntary - (losses - compulsory))

theorem penalty_at_most_thirty (c l : Nat) (bp : BasisPoints) : 7 * (c - l) ≤ 10 * refund c 0 l true false bp := by
  have h : (c - l) * min bp 3000 / 10000 ≤ (c - l) * 3000 / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
  unfold refund NatCents BasisPoints at *
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
  omega

theorem refund_example :
    refund (euros 1000) 0 (euros 200) true false 3000 = euros 560 ∧ refund (euros 1000) 0 (euros 200) true true 3000 = euros 800 ∧ refund (euros 1000) 0 (euros 200) true false 5000 = euros 560 := by decide

/-- Last day for the whole of it. [L:1999:27 art. 51] «El plazo para hacer efectivo el reembolso no podrá exceder de cinco años a partir de la fecha de la baja. En caso de fallecimiento del socio, el plazo de reembolso a los causahabientes no podrá ser superior a un año desde que el hecho causante se ponga en conocimiento de la cooperativa.» For contributions whose refund can be refused both count from the consent of the council, `none` while it is missing. The statutes can also make refunds above a yearly part of the capital depend on the council (art. 45.1); not modelled. In the mean time «el interés legal del dinero, que deberá abonarse anualmente junto con, al menos, una quinta parte de la cantidad a reembolsar». State act only. -/
def refundBy (k : Contribution) (left : Date) (deathTold councilAgreed : Option Date) : Option Date :=
  match k, deathTold with
  | .refundable, none => some (civilExpiry left (.years 5))
  | .refundable, some d => some (civilExpiry d (.years 1))
  | .refusable, none => councilAgreed.map (fun d => civilExpiry d (.years 5))
  | .refusable, some _ => councilAgreed.map (fun d => civilExpiry d (.years 1))

/-- State act only. -/
def yearlyInstalment (whole : NatCents) : NatCents := (whole + 4) / 5

theorem five_instalments_are_enough (w : Nat) : w ≤ 5 * yearlyInstalment w := by unfold yearlyInstalment NatCents; omega

/-- The member who leaves may wait five years for his money, and for exactly those five years he answers with the money already paid back for the older debts (`Cooperatives.formerMemberOwes`): the last instalment can reach him on the day on which that liability ends. -/
theorem refund_and_liability_end_together (left : Date) (d : NatCents) (r : NatCents) (h : Real left) :
    refundBy .refundable left none none = some (civilExpiry left (.years 5)) ∧ (∀ s, s < left → Cooperatives.formerMemberOwes r d s left (civilExpiry left (.years 5)) true = min r d) := by
  constructor
  · rfl
  · intro s hs
    have : civilExpiry left (.years 5) ≤ civilExpiry left (.years 5) := addMonths_mono left h (Nat.le_refl _)
    simp only [Cooperatives.formerMemberOwes, hs, this, and_self, ↓reduceIte]

/-! ## Surplus -/

/-- Result of a year, after the losses of earlier years and before the tax. -/
structure Result where
  /-- From business with members. -/
  cooperative : NatCents
  /-- From business with others and extraordinary. -/
  other : NatCents
  deriving DecidableEq, Repr

/-- Least sums for the compulsory reserve and the fund for education and promotion. [L:1999:27 art. 58] «se destinará, al menos, el 20 por 100 al fondo de reserva obligatorio y el 5 por 100 al fondo de educación y promoción» «De los beneficios extracooperativos y extraordinarios, una vez deducidas las pérdidas de cualquier naturaleza de ejercicios anteriores y antes de la consideración del Impuesto de Sociedades, se destinará al menos un 50 por 100 al fondo de reserva obligatorio.» If the statutes choose not to separate the results the text gives no other rule. State act only. -/
def Result.toReserve (r : Result) : NatCents := (20 * r.cooperative + 50 * r.other + 99) / 100
/-- State act only. -/
def Result.toEducation (r : Result) : NatCents := (5 * r.cooperative + 99) / 100

/-- What is left for return to members, free reserves or more for the funds, before tax. State act only. -/
def Result.available (r : Result) : NatCents := r.cooperative + r.other - r.toReserve - r.toEducation

/-- Members can never share more than three quarters of what they earned among themselves and half of the rest; there is no end to the duty, while the legal reserve of a company stops at a fifth of its capital. -/
theorem most_that_can_be_shared (r : Result) : 100 * r.available ≤ 75 * r.cooperative + 50 * r.other := by
  unfold Result.available Result.toReserve Result.toEducation NatCents at *; omega

theorem surplus_example : (Result.mk (euros 100000) (euros 20000)).toReserve = euros 30000 ∧ (Result.mk (euros 100000) (euros 20000)).toEducation = euros 5000 ∧ (Result.mk (euros 100000) (euros 20000)).available = euros 85000 := by decide

/-- Return to a member: by the business he did, not by the capital he holds. [L:1999:27 art. 58] «El retorno cooperativo se acreditará a los socios en proporción a las actividades cooperativizadas realizadas por cada socio con la cooperativa.» Paid workers may have a yearly part too, «salvo que fuese inferior a dicho complemento» of labour law. State act only. -/
def memberReturn (returned hisBusiness allBusiness : Nat) : Nat := returned * hisBusiness / allBusiness

/-- [L:1999:27 art. 55] «es irrepartible entre los socios»
    [L:1999:27 art. 56] «El fondo de educación y promoción es inembargable e irrepartible entre los socios, incluso en el caso de liquidación de la cooperativa» State act only. -/
def Fund.divisible (compulsory : Bool) : Bool := !compulsory

/-! ## Losses -/

/-- Division of a loss that puts as little as the act allows on the members; the reserves *may* take their part, they need not. `averageBp`: mean part of the results put in the compulsory reserve in the last five years. [L:1999:27 art. 59] «A los fondos de reserva voluntarios, si existiesen, podrá imputarse la totalidad de las pérdidas.» «como máximo, dependiendo del origen de las pérdidas, los porcentajes medios de los excedentes cooperativos o beneficios extracooperativos y extraordinarios que se hayan destinado a dicho fondo en los últimos cinco años» «La cuantía no compensada con los fondos obligatorios y voluntarios se imputará a los socios en
    proporción a las operaciones, servicios o actividades realizadas por cada uno de ellos con la cooperativa.» -/
structure LossPlan where
  voluntaryReserve : NatCents
  compulsoryReserve : NatCents
  members : NatCents
  deriving DecidableEq, Repr

/-- State act only. -/
def lossPlan (loss voluntary compulsory : NatCents) (averageBp : BasisPoints) : LossPlan :=
  let v := min loss voluntary
  let c := min (min (loss * averageBp / 10000) compulsory) (loss - v)
  ⟨v, c, loss - v - c⟩

theorem loss_is_wholly_placed (l v c : Nat) (bp : BasisPoints) : (lossPlan l v c bp).voluntaryReserve + (lossPlan l v c bp).compulsoryReserve + (lossPlan l v c bp).members = l := by
  unfold lossPlan NatCents at *; simp only; omega

/-- However great the compulsory reserve is, a cooperative that puts the least of 20 per cent in it must put four fifths of a loss on its members when it has no voluntary reserve, unless it carries the loss to a special account, to be paid off from later profits within seven years (art. 59.1). -/
theorem members_bear_four_fifths : lossPlan (euros 100000) 0 (euros 900000) 2000 = ⟨0, euros 20000, euros 80000⟩ := by decide

/-- Ways to pay. [L:1999:27 art. 59] «Con cargo a los retornos que puedan corresponder al socio en los siete años siguientes, si así lo acuerda la Asamblea General.» «en el plazo máximo de un mes a partir del requerimiento expreso» what then remains. State act only. -/
def lossMayWaitUntil (yearEnd : Date) (assemblyAgrees : Bool) : Date := civilExpiry yearEnd (.years (if assemblyAgrees then 7 else 1))

/-! ## Reduction of the capital, merger, dissolution -/

/-- [L:1999:27 art. 45] «la cooperativa deberá disolverse a menos que en el plazo de un año se reintegre o se reduzca el importe de su capital social mínimo en cuantía suficiente» «sin que transcurra un plazo de tres meses, a contar desde la fecha que se haya notificado a los acreedores» «No obstante, si lo prevén los Estatutos o lo acordase la Asamblea General, también podrán consistir en bienes y derechos» for contributions in kind, valued by the council after a report of an expert. «No obstante, si los Estatutos lo establecieran, la valoración realizada por el Consejo Rector deberá ser aprobada por la Asamblea General.» State act only. -/
def creditorsWaitUntil (told : Date) : Date := civilExpiry told (.months 3)

/-- Merger: member who may leave and creditor who may object. [L:1999:27 art. 65] «no hubieran votado a favor tendrán derecho a separarse de su cooperativa, mediante escrito dirigido al Presidente del Consejo Rector, en el plazo de cuarenta días desde la publicación del anuncio del acuerdo»
    [L:1999:27 art. 66] «La fusión no podrá realizarse antes de que transcurran dos meses desde la publicación del anuncio del acuerdo de fusión.» «en cuyo caso ésta no podrá llevarse a efecto si sus créditos no son enteramente satisfechos o suficientemente garantizados» In a company neither right exists any more for an ordinary merger (`StructuralChanges.no_exit_from_ordinary_merger`, `creditorBlocks`). State act only. -/
def mergerExit (votedInFavour : Bool) (published exercised : Date) : Bool := !votedInFavour && decide (exercised ≤ civilExpiry published (.days 40))
/-- State act only. -/
def mergerNotBefore (published : Date) : Date := civilExpiry published (.months 2)
/-- State act only. -/
def mergerBlocked (objectionInTime claimSecuredOrPaid : Bool) : Bool := objectionInTime && !claimSecuredOrPaid

/-- Causes of dissolution. [L:1999:27 art. 70] «Por la paralización de los órganos sociales o de la actividad cooperativizada durante dos años, sin causa justificada, de tal modo que imposibilite su funcionamiento. d) Por la reducción del número de socios por debajo de los mínimos establecidos en la presente Ley o del capital social por debajo del mínimo establecido estatutariamente, sin que se restablezcan en el plazo de un año. e) Por la realización del objeto social o la imposibilidad de su cumplimiento.»
    «Transcurrido el término de duración de la sociedad, ésta se disolverá de pleno derecho, a no ser que con anterioridad hubiese sido expresamente prorrogada e inscrita la prórroga» -/
inductive Cause where
  | termOver (extensionRegisteredBefore : Bool)
  | assembly (twoThirds : Bool)
  | paralysed (since : Date) (justified preventsWorking : Bool)
  | belowMinimum (since : Date) (restored : Option Date)
  | purposeEnded
  /-- [L:1999:27 art. 70] «Por cualquier otra causa establecida en la Ley o en los Estatutos.» -/
  | statutory
  deriving DecidableEq, Repr

/-- State act only. -/
def Cause.present (c : Cause) (today : Date) : Bool :=
  match c with
  | .termOver ext => !ext
  | .assembly m => m
  | .paralysed since j prevents => !j && prevents && decide (civilExpiry since (.years 2) ≤ today)
  | .belowMinimum since restored => decide (civilExpiry since (.years 1) < today) && (match restored with | none => true | some r => decide (civilExpiry since (.years 1) < r))
  | .purposeEnded | .statutory => true

/-- Resolution to dissolve without cause, counted as art. 70 says. [L:1999:27 art. 70] «Por acuerdo de la Asamblea General, adoptado por mayoría de los dos tercios de los socios presentes y representados.» State act only. -/
def dissolvedByHeads (membersInFavour membersPresent : Nat) : Bool := decide (2 * membersPresent ≤ 3 * membersInFavour)

/-- FINDING: art. 70 counts members, art. 28 of the same act the votes present (`Cooperatives.adopted`), also for a dissolution. Where statutes give plural votes the two can differ, for instance in a cooperative of 40: 9 members present, 3 of them with 5 votes each and 6 with one, 21 votes in all; the 3 and one more have 16 votes, enough under art. 28, but are 4 of 9 members. -/
theorem heads_or_votes : Cooperatives.adopted .structural 16 5 21 = true ∧ dissolvedByHeads 4 9 = false := by decide

/-- [L:1999:27 art. 70] «en el plazo de un mes desde que haya constatado su existencia, para la adopción del acuerdo de disolución» «Para la adopción del acuerdo será suficiente la mayoría simple de votos salvo que los Estatutos exigieran otra mayor.» The two months of a company count from the cause itself, this month from its finding. State act only. -/
def callBy (found : Date) : Date := civilExpiry found (.months 1)

/-- With three members the leaving of one starts the year. -/
theorem third_member_leaves :
    (Cause.belowMinimum ⟨2026, 3, 1⟩ none).present ⟨2027, 3, 1⟩ = false ∧ (Cause.belowMinimum ⟨2026, 3, 1⟩ none).present ⟨2027, 3, 2⟩ = true ∧ (Cause.belowMinimum ⟨2026, 3, 1⟩ (some ⟨2027, 2, 1⟩)).present ⟨2027, 6, 1⟩ = false := by decide

/-- Division after all debts are paid or secured. [L:1999:27 art. 75] «No se podrá adjudicar ni repartir el haber social hasta que no se hayan satisfecho íntegramente las deudas sociales» «sin perjuicio de lo pactado en la financiación subordinada» «El importe del fondo de educación y promoción se pondrá a disposición de la entidad federativa a la que esté asociada la cooperativa.» «Se reintegrará a los socios el importe de las aportaciones al capital social que tuvieran acreditadas» «Se reintegrará a los socios su participación en los fondos
    de reserva voluntarios que tengan carácter repartible» «El haber líquido sobrante, si lo hubiere, se pondrá a disposición de la sociedad cooperativa o entidad federativa» -/
structure Division where
  toFederationForEducation : NatCents
  contributions : NatCents
  divisibleReserves : NatCents
  /-- Goes to another cooperative or a federation, never to the members. -/
  rest : NatCents
  deriving DecidableEq, Repr

/-- State act only. -/
def divide (assets education contributions divisible : NatCents) : Division :=
  let e := min assets education
  let c := min (assets - e) contributions
  let d := min (assets - e - c) divisible
  ⟨e, c, d, assets - e - c - d⟩

/-- Whatever the assets are, members never get more than what they put in and the reserves that were theirs. -/
theorem members_get_no_more (a e c d : Nat) : (divide a e c d).contributions + (divide a e c d).divisibleReserves ≤ c + d := by
  unfold divide NatCents at *; simp only; omega

theorem division_example : divide (euros 500000) (euros 20000) (euros 90000) (euros 40000) = ⟨euros 20000, euros 90000, euros 40000, euros 350000⟩ := by decide

end SpanishLaw.Business.CooperativeFinance
