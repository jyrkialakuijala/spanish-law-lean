import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Members who leave: withdrawal, lack of dividends, exclusion, value and payment

COVERS RDLEG:2010:1 346-359
LEFT OUT RDLEG:2010:1 349, 354, 358, 359: declarations in the deeds, work of the expert, deed of reduction or acquisition
LEFT OUT RDLEG:2010:1 355: pay of the expert, borne by the company, in an exclusion in part by the member
-/

namespace SpanishLaw.Business.Withdrawal

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Withdrawal by law or statutes -/

/-- Resolution that a member may answer by leaving. -/
inductive Cause where
  | substantialChangeOfPurpose
  | extensionOfTerm
  | reactivation
  | ancillaryDuties
  /-- S.L.: change of the rules on the transfer of participations. -/
  | transferRules
  /-- A ground in the statutes. -/
  | statutory
  /-- Merger, split, transformation: `Business/StructuralChanges`. -/
  | structuralChange
  | anyOther
  deriving DecidableEq, Repr

/-- Whether a member may leave after a resolution. [RDLEG:2010:1 art. 346] «Los socios que no hubieran votado a favor del correspondiente acuerdo, incluidos los socios sin voto, tendrán derecho a separarse de la sociedad de capital en los casos siguientes: a) Sustitución o modificación sustancial del objeto social. b) Prórroga de la sociedad. c)
    Reactivación de la sociedad. d) Creación modificación o extinción anticipada de la obligación de realizar prestaciones accesorias, salvo disposición contraria de los estatutos.» «En las sociedades de responsabilidad limitada tendrán, además, derecho a separarse de la sociedad los socios que no hubieran votado a favor del acuerdo de modificación
    del régimen de transmisión de las participaciones sociales.»
    [RDLEG:2010:1 art. 347] «Los estatutos podrán establecer otras causas de separación distintas a las previstas en presente ley.» Result `none`: another law governs. -/
def mayWithdraw (k : Kind) (c : Cause) (votedInFavour statutesExcludeForDuties statutoryCaseMet : Bool) : Option Bool :=
  match c with
  | .substantialChangeOfPurpose | .extensionOfTerm | .reactivation => some (!votedInFavour)
  | .ancillaryDuties => some (!votedInFavour && !statutesExcludeForDuties)
  | .transferRules => some (decide (k = .limited) && !votedInFavour)
  | .statutory => some statutoryCaseMet
  | .structuralChange => none
  | .anyOther => some false

/-- Staying away, abstaining and voting against are all the same: only the vote in favour closes the way out. -/
theorem only_yes_closes (k : Kind) : mayWithdraw k .substantialChangeOfPurpose false false false = some true ∧ mayWithdraw k .substantialChangeOfPurpose true false false = some false := ⟨rfl, rfl⟩

/-- [RDLEG:2010:1 art. 347] «En este caso determinarán el modo en que deberá acreditarse la existencia de la causa, la forma de ejercitar el derecho de separación y el plazo de su ejercicio.» «Para la incorporación a los estatutos, la modificación o la supresión de estas causas de separación será necesario el consentimiento de todos los socios.» -/
def statutoryCauseValid (proofSettled formSettled termSettled allConsented : Bool) : Bool := proofSettled && formSettled && termSettled && allConsented

/-- Last day for leaving on a ground of the law; for a ground of the statutes these fix form and term (art. 347). [RDLEG:2010:1 art. 348] «El derecho de separación habrá de ejercitarse por escrito en el plazo de un mes a contar desde la publicación del acuerdo o desde la recepción de la comunicación.» Here the receipt counts, while for the call of a meeting and for pre-emption the sending does. -/
def withdrawalUntil (publishedOrReceived : Date) : Date := civilExpiry publishedOrReceived (.months 1)

def withdrawalInOrder (inWriting : Bool) (publishedOrReceived exercised : Date) : Bool := inWriting && decide (exercised ≤ withdrawalUntil publishedOrReceived)

/-! ## Lack of dividends -/

/-- Companies to which the rule does not apply; nor does it to the worker members of a *sociedad laboral* (`WorkerCompanies.dividendExitAvailable`). [RDLEG:2010:1 art. 348-bis] «Lo dispuesto en este artículo no será de aplicación en los siguientes supuestos» «Cuando se trate de sociedades cotizadas o sociedades cuyas acciones estén admitidas a negociación en un sistema multilateral de negociación.» «Cuando la sociedad se encuentre en concurso.» «Cuando la sociedad haya alcanzado un acuerdo de refinanciación que satisfaga las condiciones de
    irrescindibilidad fijadas en la legislación concursal.» «Cuando se trate de Sociedades Anónimas Deportivas.»
    [RDLEG:2010:1 art. da-11] «No resultará de aplicación lo dispuesto en el artículo 348 bis de esta ley a las siguientes entidades: a) Las entidades de crédito» -/
inductive Exempt where
  | listedOrMultilateral
  | insolvent
  /-- [RDLEG:2010:1 art. 348-bis] «la sociedad haya puesto en conocimiento del juzgado competente para la declaración de su concurso la iniciación de negociaciones para alcanzar un acuerdo de refinanciación o para obtener adhesiones a una propuesta anticipada de convenio, o cuando se haya comunicado a dicho juzgado la apertura de negociaciones para alcanzar un acuerdo extrajudicial de pagos» -/
  | negotiatingWithCreditors
  | refinanced
  | sportsCompany
  | bankOrFinancialInstitution
  deriving DecidableEq, Repr

/-- Profits and dividends of a company seen from the ordinary meeting. Five years at most, the last one first. -/
structure Year where
  profit : NatCents
  /-- Part of it that the law allows to distribute. -/
  distributable : NatCents
  dividend : NatCents
  deriving DecidableEq, Repr

/-- Whether a member may leave because too little was distributed. `yearsSinceRegistration`: financial years ended since the registration. `years`: the last financial years, the latest first; the dividend of each year is the one distributed in it, that of the head the one now resolved from its profit.
    [RDLEG:2010:1 art. 348-bis] «Sin perjuicio de lo dispuesto en la disposición adicional undécima, salvo disposición contraria de los estatutos, transcurrido el quinto ejercicio contado desde la inscripción en el Registro Mercantil de la sociedad, el socio o socia que hubiera hecho constar en el acta su protesta por la insuficiencia de los dividendos reconocidos tendrá derecho de
    separación en el caso de que la junta general no acordara la distribución como dividendo de, al menos, el veinticinco por ciento de los beneficios obtenidos durante el ejercicio anterior que sean legalmente distribuibles siempre que se hayan obtenido beneficios durante los tres ejercicios anteriores. Sin embargo, aun cuando se produzca la anterior circunstancia, el derecho de separación no
    surgirá si el total de los dividendos distribuidos durante los últimos cinco años equivale, por lo menos, al veinticinco por ciento de los beneficios legalmente distribuibles registrados en dicho periodo. Lo dispuesto en el párrafo anterior se entenderá sin perjuicio del ejercicio de las acciones de impugnación de acuerdos sociales y de responsabilidad que pudieran corresponder.»
    For groups see `mayWithdrawForConsolidated`. -/
def mayWithdrawForDividends (exempt : Option Exempt) (excludedByStatutes : Bool) (yearsSinceRegistration : Nat) (protestInMinutes : Bool) (years : List Year) : Bool :=
  exempt.isNone && !excludedByStatutes && decide (5 ≤ yearsSinceRegistration) && protestInMinutes &&
  (match years with
    | last :: _ => decide (4 * last.dividend < last.distributable)
    | [] => false) &&
  decide (3 ≤ years.length) && (years.take 3).all (fun y => decide (0 < y.profit)) &&
  decide (4 * ((years.take 5).map Year.dividend).sum < ((years.take 5).map Year.distributable).sum)

/-- A company with 100 000 a year that has given nothing for five years; one good dividend two years ago; one year with a loss; a vote against without protest in the minutes. -/
theorem dividends_example :
    let y : Year := ⟨euros 100000, euros 100000, 0⟩
    mayWithdrawForDividends none false 6 true [y, y, y, y, y] = true ∧
    mayWithdrawForDividends none false 6 true [y, y, { y with dividend := euros 125000 }, y, y] = false ∧
    mayWithdrawForDividends none false 6 true [y, ⟨0, 0, 0⟩, y, y, y] = false ∧
    mayWithdrawForDividends none false 6 false [y, y, y, y, y] = false ∧ mayWithdrawForDividends none false 4 true [y, y, y, y] = false ∧
    mayWithdrawForDividends (some .insolvent) false 6 true [y, y, y, y, y] = false := by decide

/-- A quarter of the distributable profit of last year is enough, whatever was paid before. -/
theorem quarter_is_enough (e : Option Exempt) (x : Bool) (n : Nat) (p : Bool) (l : Year) (ys : List Year) (h : l.distributable ≤ 4 * l.dividend) :
    mayWithdrawForDividends e x n p (l :: ys) = false := by
  have : ¬ 4 * l.dividend < l.distributable := Nat.not_lt.mpr h
  simp [mayWithdrawForDividends, this]

/-- Whether a member of a dominant company that must draw up consolidated accounts may leave. `results`: positive consolidated results attributed to the dominant company, the latest year first, 0 for a loss; `distributable`: what of the last one the law allows to distribute.
    [RDLEG:2010:1 art. 348-bis] «Cuando la sociedad estuviere obligada a formular cuentas consolidadas, deberá reconocerse, salvo disposición contraria en los estatutos, el mismo derecho de separación al socio o socia de la dominante, aunque no se diere el requisito establecido en el apartado primero, si la junta general de la citada sociedad no acordara la distribución como dividendo de al menos el veinticinco por
    ciento de los resultados positivos consolidados atribuidos a la sociedad dominante del ejercicio anterior, siempre que sean legalmente distribuibles y, además, se hubieran obtenido resultados positivos consolidados atribuidos a la sociedad dominante durante los tres ejercicios anteriores.»
    The text does not say which conditions of the first paragraph remain. `firstParagraphMet`: five years since the registration, protest in the minutes and too little over five years; where one of these is missing the answer is `none`. -/
def mayWithdrawForConsolidated (exempt : Option Exempt) (excludedByStatutes mustConsolidate : Bool) (dividend distributable : NatCents) (results : List NatCents) (firstParagraphMet : Bool) : Option Bool :=
  if exempt.isSome || excludedByStatutes || !mustConsolidate || decide (distributable ≤ 4 * dividend) || decide (results.length < 3) || (results.take 3).any (fun r => decide (r = 0)) then some false
  else if firstParagraphMet then some true else none

/-- A holding that pays a quarter of its own small profit, but not of that of the group: the first paragraph gives nothing, the fourth does. -/
theorem group_profit_counts :
    let own : Year := ⟨euros 10000, euros 10000, euros 2500⟩
    mayWithdrawForDividends none false 6 true [own, own, own, own, own] = false ∧
    mayWithdrawForConsolidated none false true (euros 2500) (euros 100000) [euros 100000, euros 90000, euros 80000] true = some true ∧
    mayWithdrawForConsolidated none false true (euros 2500) (euros 100000) [euros 100000, 0, euros 80000] true = some false ∧
    mayWithdrawForConsolidated none false true (euros 2500) (euros 100000) [euros 100000, euros 90000, euros 80000] false = none := by decide

/-- [RDLEG:2010:1 art. 348-bis] «Para la supresión o modificación de la causa de separación a que se refiere el apartado anterior, será necesario el consentimiento de todos los socios, salvo que se reconozca el derecho a separarse de la sociedad al socio que no hubiera votado a favor de tal acuerdo.» -/
def suppressionValid (allConsent withdrawalForDissenters : Bool) : Bool := allConsent || withdrawalForDissenters

/-- [RDLEG:2010:1 art. 348-bis] «El plazo para el ejercicio del derecho de separación será de un mes a contar desde la fecha en que se hubiera celebrado la junta general ordinaria de socios.» No publication or letter is awaited, unlike art. 348. -/
def dividendWithdrawalUntil (ordinaryMeeting : Date) : Date := civilExpiry ordinaryMeeting (.months 1)

/-! ## Exclusion -/

inductive ExclusionGround where
  /-- Voluntary failure to perform ancillary duties. -/
  | ancillaryDutiesUnperformed (voluntarily : Bool)
  /-- A member who is director competes with the company. -/
  | competitionAsDirector
  /-- A member who is director was condemned by a final judgment to pay damages to the company. -/
  | directorCondemned
  | statutory (determinateCause allConsentedToClause : Bool)
  | lossOfTrust
  deriving DecidableEq, Repr

/-- [RDLEG:2010:1 art. 350] «La sociedad de responsabilidad limitada podrá excluir al socio que incumpla voluntariamente la obligación de realizar prestaciones accesorias, así como al socio administrador que infrinja la prohibición de competencia o hubiera sido condenado por sentencia firme a indemnizar a la sociedad los daños y perjuicios causados por actos contrarios a esta ley o a los estatutos o realizados
    sin la debida diligencia.»
    [RDLEG:2010:1 art. 351] «En las sociedades de capital, con el consentimiento de todos los socios, podrán incorporarse a los estatutos causas determinadas de exclusión o modificarse o suprimirse las que figurasen en ellos con anterioridad.» -/
def ExclusionGround.good (g : ExclusionGround) (k : Kind) : Bool :=
  match g with
  | .ancillaryDutiesUnperformed v => decide (k = .limited) && v
  | .competitionAsDirector | .directorCondemned => decide (k = .limited)
  | .statutory det all => det && all
  | .lossOfTrust => false

/-- In an S.A. a member goes only on a ground of the statutes; a clause "for just cause" without naming it is no determinate cause. -/
theorem stock_exclusion_by_statutes_only (g : ExclusionGround) (h : g.good .stock = true) : ∃ d a, g = .statutory d a := by
  cases g with
  | statutory d a => exact ⟨d, a, rfl⟩
  | _ => simp [ExclusionGround.good] at h

/-- When the exclusion takes hold. [RDLEG:2010:1 art. 352] «La exclusión requerirá acuerdo de la junta general.» «Salvo en el caso de condena del socio administrador a indemnizar a la sociedad, la exclusión de un socio con participación igual o superior al veinticinco por ciento en el capital social requerirá, además del acuerdo de la junta general, resolución judicial firme, siempre que el socio no se conforme con la
    exclusión acordada.» The resolution in the S.L. needs two thirds of all votes, those of the member left out (`Business/Resolutions`). -/
def judgmentNeeded (g : ExclusionGround) (share capital : NatCents) (memberAccepts : Bool) : Bool := decide (g ≠ .directorCondemned) && decide (capital ≤ 4 * share) && !memberAccepts

def excluded (g : ExclusionGround) (k : Kind) (resolved : Bool) (share capital : NatCents) (memberAccepts finalJudgment : Bool) : Bool :=
  g.good k && resolved && (!judgmentNeeded g share capital memberAccepts || finalJudgment)

theorem quarter_needs_a_judge :
    excluded .competitionAsDirector .limited true (euros 750) (euros 3000) false false = false ∧ excluded .competitionAsDirector .limited true (euros 749) (euros 3000) false false = true ∧
    excluded .directorCondemned .limited true (euros 2000) (euros 3000) false false = true ∧ excluded .lossOfTrust .limited true (euros 10) (euros 3000) false false = false := by decide

/-- From which day a member who voted for the exclusion may bring the action himself. [RDLEG:2010:1 art. 352] «cuando ésta no lo hubiera hecho en el plazo de un mes a contar desde la fecha de adopción del acuerdo de exclusión» -/
def memberMaySue (votedForExclusion companySued : Bool) (resolved today : Date) : Bool := votedForExclusion && !companySued && decide (civilExpiry resolved (.months 1) < today)

/-! ## Value and payment -/

/-- How the value is fixed. [RDLEG:2010:1 art. 353] «A falta de acuerdo entre la sociedad y el socio sobre el valor razonable de las participaciones sociales o de las acciones, o sobre la persona o personas que hayan de valorarlas y el procedimiento a seguir para su valoración, serán valoradas por un experto independiente, designado por el registrador mercantil del domicilio social» «Si las acciones cotizasen en un mercado
    secundario oficial, el valor de reembolso será el del precio medio de cotización del último trimestre.» -/
inductive Valuation where
  | agreement
  | expertOfRegistrar
  | averagePriceOfLastQuarter
  deriving DecidableEq, Repr

def valuation (listed agreed : Bool) : Valuation := if listed then .averagePriceOfLastQuarter else if agreed then .agreement else .expertOfRegistrar

/-- Last day for payment and, after it, deposit with a bank. [RDLEG:2010:1 art. 356] «Dentro de los dos meses siguientes a la recepción del informe de valoración» «Transcurrido dicho plazo, los administradores consignarán en entidad de crédito del término municipal en que radique el domicilio social» -/
def paymentDue (reportReceived : Date) : Date := civilExpiry reportReceived (.months 2)

/-- Day that must have passed before payment where creditors may object; counted from the notice to each of them or from the publication. [RDLEG:2010:1 art. 356] «Por excepción a lo establecido en los apartados anteriores, en todos aquellos casos en los que los acreedores de la sociedad de capital tuvieran derecho de oposición, el reembolso a los socios sólo podrá producirse transcurrido el plazo de tres meses contados desde la fecha de notificación personal a los acreedores» «y siempre que los acreedores
    ordinarios no hubiesen ejercido el derecho de oposición» -/
def paymentNotBefore (creditorsTold : Option Date) : Option Date := creditorsTold.map (fun d => civilExpiry d (.months 3))

/-- FINDING: the two terms can collide. The member must be paid within two months of the report, but where creditors may object not before three months after their notice. If the notice goes out with the report, the payment is late by a month before it is allowed. The article calls the second rule an exception, so the member waits. -/
theorem payment_terms_collide (r : Date) (hr : Real r) (n : Date) (h : paymentNotBefore (some r) = some n) : paymentDue r ≤ n := by
  simp only [paymentNotBefore, Option.map_some, Option.some.injEq] at h
  subst h; exact addMonths_mono r hr (by decide)

/-- [RDLEG:2010:1 art. 357] «Los socios de las sociedades de responsabilidad limitada a quienes se hubiere reembolsado el valor de las participaciones amortizadas estarán sujetos al régimen de responsabilidad por las deudas sociales establecido para el caso de reducción de capital por restitución de aportaciones.» See `CapitalChanges.memberOwes`. -/
def stillLiableForOldDebts (k : Kind) (cancelledNotBought : Bool) : Bool := decide (k = .limited) && cancelledNotBought

theorem dates_example : withdrawalUntil ⟨2026, 7, 31⟩ = ⟨2026, 8, 31⟩ ∧ dividendWithdrawalUntil ⟨2026, 6, 30⟩ = ⟨2026, 7, 30⟩ ∧ paymentDue ⟨2026, 12, 31⟩ = ⟨2027, 2, 28⟩ := by decide

end SpanishLaw.Business.Withdrawal
