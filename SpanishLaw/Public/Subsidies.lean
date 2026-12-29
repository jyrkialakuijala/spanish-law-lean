import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Subsidies: scope, grant, validity, beneficiaries, payment, eligible costs, subcontracting, publicity, refund, limitation, penalties

Emergency social aid is outside the act since 23 October 2026 (article 2.4.j, added by Act 4/2026).
Not all of the act is basic law: outside articles 2-9, 11-15, 18-20, 28-31, 34-37, 45-46, 52-59, 65, 67-69 and parts of 16, 17 and 40 it binds only the State and local government (final provision 1), so regional law may differ on procedure, limitation of the refund, default interest and fines.
COVERS L:2003:38 2-4, 9, 13-14, 18-19, 22-25, 28-31, 34, 36-40, 42, 54, 56-59, 61-63, 65, 67
COVERS RD:2006:887 31-34, 42-43, 46, 65, 67-68, 70-71, 83, 88, 91-94
LEFT OUT L:2003:38 1, 5-8, 10-12, 15-17, 20-21, 26-27, 32-33, 35, 41, 43-53, 55, 60, 64, 66, 68-69: planning, data base, collaborating bodies, control, conduct of proceedings
LEFT OUT L:2003:38 9: notice of State aid to the Commission, prior audit and approval of the expense
LEFT OUT L:2003:38 37: refund by a decision of the Union; further grounds in the rules of the subsidy
LEFT OUT RD:2006:887 83: fraction of indirect costs; valuation when the three offers are missing
LEFT OUT RD:2006:887 91: change between items of the budget, forbidden unless the rules or the grant allow it
LEFT OUT RD:2006:887 88, 94: file of the payment; content of the decision
LEFT OUT L:2003:38 2: aid for victims of particular illnesses, loans, special pensions
LEFT OUT L:2003:38 13: proof of the payment times of article 13.3 bis; duration of the prohibition of letter c
LEFT OUT L:2003:38 14: accounting duties
LEFT OUT L:2003:38 23, 24: content of the call and conduct of the instruction
LEFT OUT L:2003:38 31: depreciation, taxes and indirect costs
LEFT OUT L:2003:38 34: approval of the expense
LEFT OUT L:2003:38 56, 61: list of accounting infringements and their fine
LEFT OUT L:2003:38 40: heirs of the debtor
LEFT OUT RD:2006:887 33: declaration of an earlier incompatible subsidy in the application
LEFT OUT L:2017:9 118: treated in `Procurement`
LEFT OUT RD:2006:887 42, 43: exempt public bodies; guarantees of collaborating bodies
LEFT OUT RD:2006:887 67: file of the royal decree for exceptional subsidies
-/

namespace SpanishLaw.Public.Subsidies

open SpanishLaw.Core

/-! ## Scope and grant -/

/-- [L:2003:38 art. 2] «Que la entrega se realice sin contraprestación directa de los beneficiarios.» «Que la entrega esté sujeta al cumplimiento de un determinado objetivo» «el fomento de una actividad de utilidad pública o interés social o de promoción de una finalidad pública»
    [L:2003:38 art. 3] «Las subvenciones otorgadas por las Administraciones públicas se ajustarán a las prescripciones de esta ley.» -/
structure Payment where
  byAdministration : Bool
  directCounterpart : Bool
  tiedToAimOrSituation : Bool
  publicPurpose : Bool
  deriving DecidableEq, Repr

/-- Payments that are no subsidy or outside the act. [L:2003:38 art. 2] «No tienen carácter de subvenciones los siguientes supuestos: a) Las prestaciones contributivas y no contributivas del Sistema de la Seguridad Social.» «Los beneficios fiscales y beneficios en la cotización a la Seguridad Social.» «Las ayudas económicas de emergencia o urgencia social gestionadas por las administraciones competentes
    a través de los servicios sociales, destinadas a cubrir necesidades básicas de la ciudadanía.» «para financiar globalmente la actividad de la Administración a la que vayan destinadas»
    [L:2003:38 art. 4] «Los premios que se otorguen sin la previa solicitud del beneficiario.» «Las subvenciones reguladas en la Ley Orgánica 3/1987, de 2 de julio, de Financiación de los Partidos Políticos.» -/
inductive Outside where
  | socialSecurityBenefit | taxRelief
  /-- Since 23 October 2026. -/
  | emergencySocialAid
  | globalFundingOfAdministration | prizeWithoutApplication | electionsPartiesOrGroups
  deriving DecidableEq, Repr

def Outside.applies (granted : Date) : Outside → Bool
  | .emergencySocialAid => decide (⟨2026, 10, 23⟩ ≤ granted)
  | _ => true

def isSubsidy (p : Payment) (o : Option Outside) (granted : Date) : Bool :=
  p.byAdministration && !p.directCounterpart && p.tiedToAimOrSituation && p.publicPurpose && !(match o with | some x => x.applies granted | none => false)

/-- The same emergency aid of the social services was under the act on 22 October 2026 and no longer on the next day. -/
theorem emergency_aid_leaves_the_act :
    isSubsidy ⟨true, false, true, true⟩ (some .emergencySocialAid) ⟨2026, 10, 22⟩ = true ∧ isSubsidy ⟨true, false, true, true⟩ (some .emergencySocialAid) ⟨2026, 10, 23⟩ = false := by decide

/-- Grounds of a grant without competition. [L:2003:38 art. 22] «El procedimiento ordinario de concesión de subvenciones se tramitará en régimen de concurrencia competitiva.» «Las previstas nominativamente en los Presupuestos Generales del Estado, de las Comunidades Autónomas o de las Entidades Locales» «Aquellas cuyo otorgamiento o cuantía venga impuesto a la Administración por una norma de rango legal»
    «Con carácter excepcional, aquellas otras subvenciones en que se acrediten razones de interés público, social, económico o humanitario, u otras debidamente justificadas que dificulten su convocatoria pública.» -/
inductive DirectGround where
  /-- [RD:2006:887 art. 65] «aquellas cuyo objeto, dotación presupuestaria y beneficiario aparecen determinados expresamente en el estado de gastos del presupuesto»
      In the budget of the State the purpose may be left to the agreement, by the later wording of the act: [L:2003:38 art. 22] «al menos su dotación presupuestaria y beneficiario aparezcan determinados en los estados de gasto del Presupuesto. El objeto de estas subvenciones deberá quedar determinado expresamente en el correspondiente convenio de colaboración o resolución de concesión» -/
  | namedInBudget (stateBudget purpose sum beneficiary : Bool)
  | imposedByStatute
  | exceptional (publicReasons callDifficult : Finding)
  deriving DecidableEq, Repr

/-- Named, imposed and exceptional subsidies still follow the act [RD:2006:887 art. 65] «salvo en lo que en una y otro afecte a la aplicación de los principios de publicidad y concurrencia».
    [L:2003:38 art. 28] «sin perjuicio de lo que a este respecto establezca su normativa reguladora» «salvo en lo que afecte a la aplicación de los principios de publicidad y concurrencia» [RD:2006:887 art. 67] «Podrán concederse directamente, con carácter excepcional» -/
def DirectGround.holds : DirectGround → Option Bool
  | .namedInBudget st p s b => some ((st || p) && s && b)
  | .imposedByStatute => some true
  | .exceptional .denied _ | .exceptional _ .denied => some false
  | .exceptional .established .established => some true
  | .exceptional _ _ => none

/-- A budget line without the name of the beneficiary allows no direct grant on that ground. -/
theorem name_needed (st p s : Bool) : (DirectGround.namedInBudget st p s false).holds = some false := by cases st <;> cases p <;> cases s <;> rfl

/-- What a grant may cost at most. [L:2003:38 art. 22] «No podrán otorgarse subvenciones por cuantía superior a la que se determine en la convocatoria.» The proposal comes from a collegiate body, «sin perjuicio de las especialidades que pudieran derivarse de la capacidad de autoorganización de las Administraciones públicas». -/
def withinCall (granted callMaximum : NatCents) : Bool := decide (granted ≤ callMaximum)

/-- Whether a grant is valid. Without published rules, or against another rule of the act, it can be annulled; without money it is null. [L:2003:38 art. 9] «Con carácter previo al otorgamiento de las subvenciones, deberán aprobarse las normas que establezcan las bases reguladoras de concesión»
    [L:2003:38 art. 36] «La carencia o insuficiencia de crédito» «Son causas de anulabilidad de la resolución de concesión las demás infracciones del ordenamiento jurídico, y, en especial, de las reglas contenidas en esta ley» «No procederá la revisión de oficio del acto de concesión cuando concurra alguna de las causas de reintegro» -/
inductive GrantValidity where
  | valid | annullable | null
  deriving DecidableEq, Repr

/-- `generalNullity`: a ground of nullity of every administrative act (article 47.1 of Act 39/2015). -/
def grantValidity (generalNullity enoughCredit otherInfringement : Bool) : GrantValidity :=
  if generalNullity || !enoughCredit then .null else if otherInfringement then .annullable else .valid

/-- End of the time to decide, after which the application counts as refused. `ownMonths`: the time that the call sets, at most six months; `statuteMonths`: a longer time in a statute or in the law of the Union. It runs from the publication of the call.
    [L:2003:38 art. 25] «no podrá exceder de seis meses, salvo que una norma con rango de ley establezca un plazo mayor o así venga previsto en la normativa de la Unión Europea. El plazo se computará a partir de la publicación de la correspondiente convocatoria, salvo que la misma posponga sus efectos a una fecha posterior.» «legitima a los interesados para entender desestimada por silencio administrativo la solicitud»
    [L:2003:38 art. 23] «se inicia siempre de oficio» -/
def refusedOn (p : Place) (callEffective : Date) (ownMonths statuteMonths : Option Nat) : Date :=
  let cap := max 6 (statuteMonths.getD 6)
  adminExpiry p callEffective (.months (min cap (ownMonths.getD cap)))

/-- A call that gives itself nine months without a statute has six; one that sets three has three. -/
example : refusedOn .plain ⟨2026, 3, 2⟩ (some 9) none = ⟨2026, 9, 2⟩ ∧ refusedOn .plain ⟨2026, 3, 2⟩ (some 3) none = ⟨2026, 6, 2⟩ := by decide

/-- Rights of the proposed beneficiary. [L:2003:38 art. 24] «Las propuestas de resolución provisional y definitiva no crean derecho alguno a favor del beneficiario propuesto, frente a la Administración, mientras no se le haya notificado la resolución de concesión.» -/
def rightAcquired (proposed grantNotified : Bool) : Bool := proposed && grantNotified

/-! ## Beneficiaries -/

/-- Judgment 152/2014 of the Constitutional Court annulled the wording that Act 39/2010 had given to paragraphs 2 and 4 of article 13, within the limits of its ground 6.e.
    Prohibitions. [L:2003:38 art. 13] «salvo que por la naturaleza de la subvención se exceptúe por su normativa reguladora: a) Haber sido condenadas mediante sentencia firme a la pena de pérdida de la posibilidad de obtener subvenciones» «hallarse declarados en concurso, salvo que en éste haya adquirido la eficacia un convenio» «a la resolución firme de cualquier contrato celebrado con la Administración»
    «No hallarse al corriente en el cumplimiento de las obligaciones tributarias o frente a la Seguridad Social» «paraíso fiscal» «No hallarse al corriente de pago de obligaciones por reintegro de subvenciones» «Haber sido sancionado mediante resolución firme con la pérdida de la posibilidad de obtener subvenciones» «cuando concurra alguna de las prohibiciones anteriores en cualquiera de sus miembros» «pueda presumirse que son continuación o que derivan, por transformación, fusión o sucesión, de otras empresas en las que hubiesen concurrido aquéllas»
    Insolvency starts with the own petition: «Haber solicitado la declaración de concurso voluntario». -/
inductive Bar where
  | convicted
  | insolvent (agreementEffective : Bool)
  | guiltyContractTermination | conflictOfInterest
  | taxOrSocialSecurityDebt | taxHaven | refundUnpaid | sanctioned | memberOfGroupBarred | successorOfBarredFirm
  /-- [L:2003:38 art. 13] «Para subvenciones de importe superior a 30.000 euros» a firm for profit must prove that it pays its suppliers in time. -/
  | latePayer (forProfit : Bool) (grant : NatCents)
  | unlawfulAssociation
  deriving DecidableEq, Repr

/-- `exempted`: the rules of the subsidy make an exception, for the nature of it. Not for associations [L:2003:38 art. 13] «En ningún caso podrán obtener la condición de beneficiario». Reading adopted: nor for the late payer, whose paragraph has no such exception. -/
def Bar.excludes (exempted : Bool) : Bar → Bool
  | .unlawfulAssociation => true
  | .latePayer profit g => profit && decide (euros 30000 < g)
  | .insolvent a => !a && !exempted
  | _ => !exempted

theorem small_grants_ask_no_payment_record : Bar.excludes false (.latePayer true (euros 30000)) = false ∧ Bar.excludes false (.latePayer true (euros 30000 + 1)) = true := by decide

/-- Payment needs clean accounts too. [L:2003:38 art. 34] «No podrá realizarse el pago de la subvención en tanto el beneficiario no se halle al corriente en el cumplimiento de sus obligaciones tributarias y frente a la Seguridad Social o sea deudor por resolución de procedencia de reintegro.» «previa justificación, por el beneficiario»
    `advance`: a payment before the account. «La realización de pagos a cuenta o pagos anticipados, así como el régimen de garantías, deberán preverse expresamente en la normativa reguladora de la subvención.» `insolvent`: «En ningún caso podrán realizarse pagos anticipados a beneficiarios cuando se haya solicitado la declaración de concurso voluntario, haber sido declarados insolventes en cualquier procedimiento, hallarse declarado en concurso, salvo que en éste haya adquirido la eficacia un convenio»
    `socialNonProfitOrNoFunds`: the advance is the general rule, unless the rules say otherwise. [RD:2006:887 art. 88] «Con carácter general, salvo que las bases reguladoras establezcan lo contrario y en función de las disponibilidades presupuestarias, se realizarán pagos anticipados» «siempre que no dispongan de recursos suficientes para financiar transitoriamente la ejecución de la actividad subvencionada» -/
def payable (justified taxAndSocialClean owesRefund : Bool) : Bool := justified && taxAndSocialClean && !owesRefund

/-- `rulesOnAdvance`: what the rules say about advances, `none` if nothing. Reading adopted: for the beneficiaries of article 88.2 the regulation itself provides for them; for others silence forbids them. -/
def advancePayable (rulesOnAdvance : Option Bool) (socialNonProfitOrNoFunds insolvent taxAndSocialClean owesRefund : Bool) : Bool :=
  rulesOnAdvance.getD socialNonProfitOrNoFunds && !insolvent && taxAndSocialClean && !owesRefund

/-- No clause of the rules can grant an advance to a beneficiary in insolvency proceedings. -/
theorem no_advance_in_insolvency (r : Option Bool) (s c o : Bool) : advancePayable r s true c o = false := by
  simp [advancePayable]

/-! ## Limits and eligible costs -/

/-- Excess over the cost of the activity. [L:2003:38 art. 19] «El importe de las subvenciones en ningún caso podrá ser de tal cuantía que, aisladamente o en concurrencia con otras subvenciones, ayudas, ingresos o recursos, supere el coste de la actividad subvencionada.» «sin perjuicio de lo dispuesto en el apartado siguiente» «salvo que, por razones debidamente motivadas, se disponga lo contrario» (interest earned on the money belongs to the subsidy; «Este apartado no será de aplicación en los supuestos en que el beneficiario sea una Administración pública»)
    [L:2003:38 art. 37] «procederá el reintegro del exceso obtenido sobre el coste» -/
def excess (cost own others : Nat) : Nat := own + others - cost

/-- What one granting body claims back when it finds the excess itself: up to its whole grant, not only its share. `others`: compatible subsidies of other public bodies; for private income the text gives no division. [RD:2006:887 art. 34] «El reintegro del exceso se hará a favor de las Entidades concedentes en proporción a las subvenciones concedidas por cada una de ellas. No obstante, cuando sea la Administración la que advierta el exceso de financiación, exigirá el reintegro por el importe total del exceso, hasta el límite de
    la subvención otorgada por ella.» -/
def refundOfExcess (foundByAdministration : Bool) (cost own others : Nat) : Nat :=
  if foundByAdministration then min own (excess cost own others) else excess cost own others * own / (own + others)

/-- Silence costs the beneficiary: of 20,000 € in excess, a body that gave 60,000 € of 120,000 € gets 10,000 € if he reports it and 20,000 € if it finds it. -/
theorem reporting_pays : refundOfExcess false (euros 100000) (euros 60000) (euros 60000) = euros 10000 ∧ refundOfExcess true (euros 100000) (euros 60000) (euros 60000) = euros 20000 := by decide

/-- Never more than the grant is refunded. -/
theorem refund_within_grant (f : Bool) (c o t : Nat) : refundOfExcess f c o t ≤ o := by
  cases f
  · simp only [refundOfExcess, excess, Bool.false_eq_true, ite_false]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right o (Nat.sub_le _ _))
  · exact Nat.min_le_left _ _

/-- Final grant when the activity costs less than planned. `share`: the grant is a share of the final cost (the rule when nothing else is said); otherwise a fixed sum that is cut only at the whole cost.
    [RD:2006:887 art. 32] «Salvo que las bases reguladoras establezcan otra cosa, el presupuesto de la actividad presentado por el solicitante, o sus modificaciones posteriores, servirán de referencia para la determinación final del importe de la subvención, calculándose éste como un porcentaje del coste final de la actividad.» «debiendo ser reintegrada en tal caso la financiación pública únicamente por el importe
    que rebasara el coste total de dicha actividad» -/
def finalGrant (share : Bool) (granted planned real : Nat) : Nat :=
  if share then min granted (granted * real / planned) else min granted real

theorem cheaper_than_planned : finalGrant true (euros 50000) (euros 100000) (euros 80000) = euros 40000 ∧ finalGrant false (euros 50000) (euros 100000) (euros 80000) = euros 50000 := by decide

/-- A cost. [L:2003:38 art. 31] «aquellos que de manera indubitada respondan a la naturaleza de la actividad subvencionada, resulten estrictamente necesarios y se realicen en el plazo establecido» «Cuando no se haya establecido un plazo concreto, los gastos deberán realizarse antes de que finalice el año natural en que se haya concedido la subvención.» «En ningún caso el coste de adquisición de los gastos subvencionables
    podrá ser superior al valor de mercado.» «Salvo disposición expresa en contrario en las bases reguladoras de las subvenciones, se considerará gasto realizado el que ha sido efectivamente pagado con anterioridad a la finalización del período de justificación» «Cuando el beneficiario de la subvención sea una empresa, los gastos subvencionables en los que haya incurrido en sus operaciones comerciales deberán haber sido
    abonados en los plazos de pago» -/
structure Cost where
  belongsAndNecessary : Bool
  aboveMarketValue : Bool
  incurred : Date
  paid : Option Date
  /-- Paid to the supplier within the legal time; counts for firms only. -/
  paidInLegalTime : Bool
  /-- [L:2003:38 art. 31] «En ningún caso serán gastos subvencionables: a) Los intereses deudores de las cuentas bancarias. b) Intereses, recargos y sanciones administrativas y penales. c) Los gastos de procedimientos judiciales.» -/
  interestFineOrLitigation : Bool
  deriving DecidableEq, Repr

/-- End of the time to spend: that of the rules, or the end of the year of the grant. -/
def spendUntil (ownTerm : Option Date) (granted : Date) : Date := ownTerm.getD ⟨granted.year, 12, 31⟩

/-- `ownStart`: first day of the time that the rules set; `unpaidAdmitted`: the rules expressly admit costs not yet paid. A claim ceded to the creditor counts as payment: [RD:2006:887 art. 83] «Se considerará efectivamente pagado el gasto, a efectos de su consideración como subvencionable, con la cesión del derecho de cobro de la subvención a favor de los acreedores» -/
def Cost.eligible (c : Cost) (ownStart ownTerm : Option Date) (granted justificationEnds : Date) (firm unpaidAdmitted : Bool) : Bool :=
  c.belongsAndNecessary && !c.aboveMarketValue && !c.interestFineOrLitigation && (match ownStart with | some s => decide (s ≤ c.incurred) | none => true) &&
    decide (c.incurred ≤ spendUntil ownTerm granted) && (match c.paid with | some d => decide (d ≤ justificationEnds) && (!firm || c.paidInLegalTime) | none => unpaidAdmitted)

/-- Whether three offers are needed before a commitment: `works` or else supply or service. The act names the sums of the minor contract in Act 30/2007; reading adopted: those of the act now in force, 40,000 € and 15,000 €.
    [L:2003:38 art. 31] «el beneficiario deberá solicitar como mínimo tres ofertas de diferentes proveedores, con carácter previo a la contracción del compromiso para la obra, la prestación del servicio o la entrega del bien, salvo que por sus especiales características no exista en el mercado suficiente número de entidades que los realicen, presten o suministren, o salvo que el gasto se hubiere realizado con anterioridad a la
    subvención»
    [L:2017:9 art. 118] «valor estimado inferior a 40.000 euros, cuando se trate de contratos de obras, o a 15.000 euros, cuando se trate de contratos de suministro o de servicios» -/
def threeOffers (works : Bool) (cost : NatCents) (tooFewSuppliers spentBefore : Bool) : Bool :=
  decide ((if works then euros 40000 else euros 15000) < cost) && !tooFewSuppliers && !spentBefore

/-- FINDING: the sums come from Act 30/2007, an act that is no longer in force, and (read with the present sums) the two rules do not meet: a minor contract is *below* 15,000 €, three offers are asked *above* it. A service of exactly 15,000 € cannot be given directly by the administration, yet its beneficiary may buy it without a second offer.
    [L:2003:38 art. 31] «Cuando el importe del gasto subvencionable supere las cuantías establecidas en la Ley 30/2007, de 30 de octubre, de Contratos del Sector público para el contrato menor» -/
theorem exactly_the_threshold : threeOffers false (euros 15000) false false = false ∧ threeOffers false (euros 15000 + 1) false false = true ∧ threeOffers true (euros 40000) false false = false := by decide

/-- Years for which bought goods must serve the purpose; a shorter time in the rules counts for nothing. [L:2003:38 art. 31] «que no podrá ser inferior a cinco años en caso de bienes inscribibles en un registro público, ni a dos años para el resto de bienes» «que se producirá en todo caso con la enajenación o el gravamen del bien, será causa de reintegro» «salvo que resulte ser un tercero protegido por la fe pública registral»
    With authorisation there is no breach, for goods of a register «el cambio de destino, enajenación o gravamen sea autorizado por la Administración concedente» (the buyer takes over the duty), for other goods only when they «fueran sustituidos por otros que sirvan en condiciones análogas al fin para el que se concedió la subvención». -/
def purposeYears (registrable : Bool) (ownYears : Nat) : Nat := max ownYears (if registrable then 5 else 2)

/-- `disposed`: the day of the sale, charge or change of use. Reading adopted: the years run from the acquisition; the act does not say from when. -/
def purposeKept (registrable : Bool) (ownYears : Nat) (acquired disposed : Date) (authorised replaced : Bool) : Bool :=
  (authorised && (registrable || replaced)) || decide (acquired.addYears (purposeYears registrable ownYears) ≤ disposed)

/-- A clause that binds a building for three years binds it for five; the mortgage of the fourth year without leave is a breach. An authorised sale of a machine that is not replaced is one too. -/
example : purposeYears true 3 = 5 ∧ purposeKept true 3 ⟨2022, 5, 10⟩ ⟨2026, 4, 1⟩ false false = false ∧ purposeKept false 2 ⟨2025, 5, 10⟩ ⟨2026, 4, 1⟩ true false = false := by decide

/-! ## Subcontracting -/

/-- `ruleShare`: `none` if the rules forbid or do not mention subcontracting; `some none`: allowed without a limit; `some (some b)`: up to `b` basis points of the activity.
    [L:2003:38 art. 29] «El beneficiario únicamente podrá subcontratar, total o parcialmente, la actividad cuando la normativa reguladora de la subvención así lo prevea.» «hasta un porcentaje que no exceda del 50 por ciento del importe de la actividad subvencionada»
    [RD:2006:887 art. 68] «el beneficiario no podrá subcontratar más del 50 por 100 del importe de la actividad subvencionada, sumando los precios de todos los subcontratos»
    No subcontracting is what he buys to carry out the activity himself: [L:2003:38 art. 29] «Queda fuera de este concepto la contratación de aquellos gastos en que tenga que incurrir el beneficiario para la realización por sí mismo de la actividad subvencionada.» `addsValue`: «En ningún caso podrán subcontratarse actividades que, aumentando el coste de la actividad subvencionada, no aporten valor añadido al contenido de la misma.» -/
def subcontractingAllowed (ruleShare : Option (Option BasisPoints)) (activity allSubcontracts : Nat) (addsValue : Bool) : Bool :=
  addsValue &&
  match ruleShare with
  | none => false
  | some limit => decide (10000 * allSubcontracts ≤ activity * limit.getD 5000)

/-- Written form and prior authorisation. [L:2003:38 art. 29] «Cuando la actividad concertada con terceros exceda del 20 por ciento del importe de la subvención y dicho importe sea superior a 60.000 euros» «Que el contrato se celebre por escrito.» «Que la celebración del mismo se autorice previamente por la entidad concedente» The sum compared with 60,000 € is that of the subsidy.
    `contracted`: everything agreed with third parties; «No podrá fraccionarse un contrato con el objeto de disminuir la cuantía del mismo y eludir el cumplimiento de los requisitos». -/
def writtenAndAuthorised (contracted grant : Nat) : Bool := decide (grant < 5 * contracted) && decide (euros 60000 < grant)

/-- The two measures have different bases: with a subsidy of 60,000 € no contract needs authorisation, with one cent more every contract above a fifth of the subsidy does. -/
example : writtenAndAuthorised (euros 60000) (euros 60000) = false ∧ writtenAndAuthorised (euros 12001) (euros 60000 + 1) = true := by decide

/-- Persons who may not be subcontractors. [L:2003:38 art. 29] «Personas o entidades incursas en alguna de las prohibiciones del artículo 13 de esta ley.» «Personas o entidades que hayan percibido otras subvenciones para la realización de la actividad objeto de contratación.» «a menos que dicho pago esté justificado con referencia al valor de mercado del trabajo realizado» «Personas o entidades vinculadas con el beneficiario, salvo que
    concurran las siguientes circunstancias: 1.ª Que se obtenga la previa autorización expresa del órgano concedente. 2.ª Que el importe subvencionable no exceda del coste incurrido por la entidad vinculada.» «Personas o entidades solicitantes de ayuda o subvención en la misma convocatoria y programa, que no hayan obtenido subvención» -/
inductive Partner where
  | barred | subsidisedForTheSame | failedApplicant
  | intermediaryOnPercentage (marketValueShown : Bool)
  | linked (authorised withinRealCost : Bool)
  | other
  deriving DecidableEq, Repr

def Partner.allowed : Partner → Bool
  | .barred | .subsidisedForTheSame | .failedApplicant => false
  | .intermediaryOnPercentage m => m
  | .linked a c => a && c
  | .other => true

/-- Whether two persons are linked. [RD:2006:887 art. 68] «parentesco de consanguinidad hasta el cuarto grado o de afinidad hasta el segundo» «relación laboral retribuida mediante pagos periódicos» «Una sociedad y sus socios mayoritarios o sus consejeros o administradores, así como los cónyuges o personas ligadas con análoga relación de afectividad y familiares hasta el cuarto grado de consanguinidad o de afinidad hasta el segundo.» «reúnan las circunstancias requeridas para formar parte del mismo grupo» «sus representantes legales, patronos o quienes ejerzan su administración» «en más de un 50 por ciento en el beneficio» -/
structure Link where
  /-- Spouse or similar partner. -/
  spouse : Bool
  bloodDegree : Option Nat
  affinityDegree : Option Nat
  employee : Bool
  /-- One is majority shareholder, director, legal representative or trustee of the other, or the spouse or relative (to the same degrees) of such a person. -/
  runsOrOwns : Bool
  sameGroup : Bool
  /-- Member of the beneficiary (association of members, or entity without personality). -/
  member : Bool
  profitShare : BasisPoints
  deriving DecidableEq, Repr

def Link.linked (l : Link) : Bool :=
  l.spouse || (match l.bloodDegree with | some n => decide (n ≤ 4) | none => false) || (match l.affinityDegree with | some n => decide (n ≤ 2) | none => false) ||
    l.employee || l.runsOrOwns || l.sameGroup || l.member || decide (5000 < l.profitShare)

/-! ## Publicity -/

/-- The beneficiary must show that the money is public. [L:2003:38 art. 18] «Los beneficiarios deberán dar la adecuada publicidad del carácter público de la financiación» Refund for want of publicity only after a demand:
    [RD:2006:887 art. 31] «el órgano concedente deberá requerir al beneficiario para que adopte las medidas de difusión establecidas en un plazo no superior a 15 días» «No podrá adoptarse ninguna decisión de revocación o reintegro sin que el órgano concedente hubiera dado cumplimiento a dicho trámite.» «sin perjuicio de las responsabilidades en que, por aplicación del régimen previsto en el Título IV de la Ley pudieran corresponder»
    [RD:2006:887 art. 93] «cuando el beneficiario no adopte las medidas establecidas en las bases reguladoras ni las medidas alternativas propuestas por la Administración» -/
def refundForNoPublicity (measuresTaken demanded alternativeTaken : Bool) : Bool := !measuresTaken && demanded && !alternativeTaken

/-! ## Account and refund -/

/-- Last day to account for the use when the rules are silent. [L:2003:38 art. 30] «A falta de previsión de las bases reguladoras» «como máximo, en el plazo de tres meses desde la finalización del plazo para la realización de la actividad» Subsidies for a situation need no other proof than that of the situation, «sin perjuicio de los controles que pudieran establecerse para verificar su existencia». -/
def accountBy (p : Place) (activityEnds : Date) (ownTerm : Option Date) : Date := ownTerm.getD (adminExpiry p activityEnds (.months 3))

/-- Longest extension of a time of `n` days or months that the granting body may give. [RD:2006:887 art. 70] «salvo precepto en contra contenido en las bases reguladoras, una ampliación del plazo establecido para la presentación de la justificación, que no exceda de la mitad de mismo y siempre que con ello no se perjudiquen derechos de tercero» -/
def extensionAllowed (forbiddenByRules harmsThird : Bool) (term extension : Nat) : Bool := !forbiddenByRules && !harmsThird && decide (2 * extension ≤ term)

/-- Whether a late account still saves the subsidy. After the time the administration must demand it. [RD:2006:887 art. 70] «éste requerirá al beneficiario para que en el plazo improrrogable de quince días sea presentada» «La falta de presentación de la justificación en el plazo establecido en este apartado llevará consigo la exigencia del reintegro» «no eximirá al beneficiario de las sanciones» [RD:2006:887 art. 92] «previo requerimiento establecido en el apartado 3 del artículo 70 de este Reglamento» [RD:2006:887 art. 71] Defects can be mended: «concediéndole un plazo de diez días para su corrección». -/
def lateAccountSaves (p : Place) (demandNotified : Option Date) (filed : Date) : Bool :=
  match demandNotified with
  | none => true
  | some d => decide (filed ≤ adminDaysExpiry p d 15)

/-- Grounds of refund. [L:2003:38 art. 37] «Obtención de la subvención falseando las condiciones requeridas para ello u ocultando aquéllas que lo hubieran impedido.» «Incumplimiento total o parcial del objetivo» «Incumplimiento de la obligación de justificación o la justificación insuficiente» «Incumplimiento de la obligación de adoptar las medidas de difusión» «Resistencia, excusa, obstrucción o negativa a las actuaciones de comprobación»
    [L:2003:38 art. 36] «La declaración judicial o administrativa de nulidad o anulación llevará consigo la obligación de devolver las cantidades percibidas.» -/
inductive RefundGround where
  | falseData | aimMissed | notAccounted | noPublicity | obstruction | otherDuty | annulled
  deriving DecidableEq, Repr

/-- Share of the grant that goes back. `criteria`: basis points that the criteria of the rules of the subsidy give for this failure, `none` if the rules have none. They serve for every partial failure: [RD:2006:887 art. 91] «En otro caso procederá el reintegro total o parcial, atendiendo a los criterios establecidos en las bases reguladoras de la subvención.»
    and must be used when performance came close to complete performance and the beneficiary clearly tried. Reading adopted: a subsidy obtained by falsehood goes back whole. [L:2003:38 art. 37] «Cuando el cumplimiento por el beneficiario o, en su caso, entidad colaboradora se aproxime de modo significativo al cumplimiento total y se acredite por éstos una actuación inequívocamente tendente a la satisfacción de sus compromisos, la cantidad a
    reintegrar vendrá determinada por la aplicación de los criterios» -/
def refundShare (g : RefundGround) (closeToComplete clearlyTried : Finding) (criteria : Option BasisPoints) : Option BasisPoints :=
  match g, criteria with
  | .falseData, _ | .annulled, _ => some 10000
  | _, some c => some (min 10000 c)
  | _, none => match closeToComplete, clearlyTried with
    | .denied, _ | _, .denied => some 10000
    | _, _ => none

/-- Wrong items in an account that was filed cost only the subsidy for these items. Reading adopted: in proportion to the accounted cost.
    [RD:2006:887 art. 92] «sin perjuicio de las responsabilidades que pudieran corresponder, procederá el reintegro de la subvención correspondiente a cada uno de los gastos anteriores cuya justificación indebida hubiera detectado la Administración» -/
def refundOfWrongItems (grant accounted wrong : Nat) : Nat := grant * min wrong accounted / accounted

example : refundOfWrongItems (euros 40000) (euros 80000) (euros 10000) = euros 5000 := by decide

/-- One subsidy excludes the other: the first is claimed back unless it was given up. [RD:2006:887 art. 33] «Procederá exigir el reintegro de la subvención cuando la Administración tenga conocimiento de que un beneficiario ha percibido otra u otras subvenciones incompatibles con la otorgada sin haber efectuado la correspondiente renuncia.» -/
def refundForIncompatible (declaredIncompatible renounced : Bool) : Bool := declaredIncompatible && !renounced

/-- Default interest: legal interest and a quarter more, from the payment of the subsidy to the decision or an earlier refund; days of a year of 365.
    [L:2003:38 art. 38] «el interés legal del dinero incrementado en un 25 por ciento, salvo que la Ley de Presupuestos Generales del Estado establezca otro diferente» [L:2003:38 art. 37] «desde el momento del pago de la subvención hasta la fecha en que se acuerde la procedencia del reintegro, o la fecha en que el deudor ingrese el reintegro si es anterior a ésta» -/
def refundInterest (sum : NatCents) (legalRate : BasisPoints) (days : Nat) : NatCents := sum * legalRate * 125 * days / (10000 * 100 * 365)

/-- 10,000 € held for two years at a legal rate of 3.25 % cost 812.50 € of interest. -/
theorem interest_example : refundInterest (euros 10000) 325 730 = 81250 := by decide

/-- When the right to claim back is lost. [L:2003:38 art. 39] «Prescribirá a los cuatro años el derecho de la Administración a reconocer o liquidar el reintegro.» «Desde el momento en que venció el plazo para presentar la justificación» «Desde el momento de la concesión, en el supuesto previsto en el apartado 7 del artículo 30.» «durante un período determinado de tiempo, desde el momento en que venció dicho plazo» -/
inductive RefundStart where
  | accountDue (d : Date) | grantForSituation (d : Date) | dutyOverTimeEnded (d : Date)
  deriving DecidableEq, Repr

/-- A step known to the beneficiary starts the four years anew: [L:2003:38 art. 39] «El cómputo del plazo de prescripción se interrumpirá». Once they are over, no step revives the claim. Give the last interruption that came in time after the earlier ones. -/
def refundLostAfter (s : RefundStart) (lastInterruption : Option Date) : Date :=
  let start := match s with | .accountDue d | .grantForSituation d | .dutyOverTimeEnded d => d
  match lastInterruption with
  | some i => if i ≤ start.addYears 4 then (Date.max start i).addYears 4 else start.addYears 4
  | none => start.addYears 4

/-- Whether proceedings still live. [L:2003:38 art. 42] «El plazo máximo para resolver y notificar la resolución del procedimiento de reintegro será de 12 meses desde la fecha del acuerdo de iniciación.» «se producirá la caducidad del procedimiento, sin perjuicio de continuar las actuaciones hasta su terminación y sin que se considere interrumpida la prescripción por las actuaciones realizadas hasta la finalización del citado plazo» «sin perjuicio de las especialidades»
    The beneficiary is heard first: [RD:2006:887 art. 94] «concediéndole un plazo de quince días para que alegue o presente los documentos que estime pertinentes» -/
def refundDecisionInTime (p : Place) (begun notified : Date) (suspendedDays : Nat) : Bool :=
  decide (notified ≤ rollForward p.adminDay searchDays ((begun.addMonths 12).addDays suspendedDays))

/-- Account due on 31 March 2022; proceedings begun on 1 February 2026 lapse on 1 February 2027 and have not interrupted: since 31 March 2026 the claim is lost. -/
theorem lapsed_proceedings_do_not_interrupt :
    refundDecisionInTime .plain ⟨2026, 2, 1⟩ ⟨2027, 2, 2⟩ 0 = false ∧ refundLostAfter (.accountDue ⟨2022, 3, 31⟩) none = ⟨2026, 3, 31⟩ ∧ refundLostAfter (.accountDue ⟨2022, 3, 31⟩) (some ⟨2026, 2, 1⟩) = ⟨2030, 2, 1⟩ := by decide

/-- Who answers beside the beneficiary. [L:2003:38 art. 40] «Responderán subsidiariamente de la obligación de reintegro los administradores de las sociedades mercantiles» «que no realizasen los actos necesarios que fueran de su incumbencia» «Responderán solidariamente» «sin perjuicio de lo dispuesto en el párrafo b) del apartado 5 del artículo 31» -/
inductive Liable where
  | no | subsidiary | joint
  deriving DecidableEq, Repr

def directorLiability (neglectedDuties companyCeased : Bool) : Liable := if neglectedDuties || companyCeased then .subsidiary else .no

/-! ## Penalties -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Conduct of the beneficiary. [L:2003:38 art. 56] «La presentación fuera de plazo de las cuentas justificativas de la aplicación dada a los fondos percibidos.» «La presentación de cuentas justificativas inexactas o incompletas.» [L:2003:38 art. 57] «El incumplimiento de la obligación de comunicar al órgano concedente o a la entidad colaboradora la obtención de subvenciones» «El incumplimiento de las condiciones establecidas alterando sustancialmente los
    fines» «La falta de justificación del empleo dado a los fondos recibidos una vez transcurrido el plazo» [L:2003:38 art. 58] «La obtención de una subvención falseando las condiciones requeridas para su concesión u ocultando las que la hubiesen impedido o limitado.» «La no aplicación, en todo o en parte, de las cantidades recibidas a los fines para los que la subvención fue concedida.» -/
inductive Conduct where
  | lateAccount | inexactAccount | otherSubsidyHidden | purposeAltered | noAccount | obtainedByFalsehood | spentElsewhere | obstructionMakingControlImpossible
  deriving DecidableEq, Repr

def Conduct.gravity : Conduct → Gravity
  | .lateAccount | .inexactAccount => .minor
  | .otherSubsidyHidden | .purposeAltered | .noAccount => .serious
  | .obtainedByFalsehood | .spentElsewhere | .obstructionMakingControlImpossible => .verySerious

/-- Lowest and highest fine; `sum`: what was wrongly obtained, used or not accounted for.
    The repeated coercive fines of article 62.3 cannot be imposed on regions (Judgment 33/2018 of the Constitutional Court); they are not modelled.
    [L:2003:38 art. 61] «Cada infracción leve será sancionada con multa de 75 a 900 euros, salvo lo dispuesto en el apartado siguiente.» [L:2003:38 art. 62] «multa pecuniaria proporcional del tanto al doble de la cantidad indebidamente obtenida» [L:2003:38 art. 63] «multa pecuniaria proporcional del doble al triple de la cantidad indebidamente obtenida» [L:2003:38 art. 59] «La multa pecuniaria será independiente de la obligación de
    reintegro» -/
def Gravity.fine (g : Gravity) (sum : NatCents) : NatCents × NatCents :=
  match g with
  | .minor => (euros 75, euros 900)
  | .serious => (sum, 2 * sum)
  | .verySerious => (2 * sum, 3 * sum)

/-- Whether the conduct escapes punishment by a spontaneous refund. [L:2003:38 art. 63] «No obstante, no se sancionarán las infracciones recogidas en los párrafos b) y d) del artículo 58 cuando los infractores hubieran reintegrado las cantidades y los correspondientes intereses de demora sin previo requerimiento.» -/
def Conduct.punished (c : Conduct) (refundedWithInterestBeforeDemand : Bool) : Bool := !(c == .spentElsewhere && refundedWithInterestBeforeDemand)

/-- FINDING: early repair helps the worse deed only. Who spent the money elsewhere and pays it back unasked goes free; who in the same way pays back a subsidy for which he gave no account is still punished with a fine of at least the whole sum, although his infringement is the lighter one.
    [L:2003:38 art. 63] «No obstante, no se sancionarán las infracciones recogidas en los párrafos b) y d) del artículo 58» -/
theorem repair_helps_only_the_worse : Conduct.punished .spentElsewhere true = false ∧ Conduct.punished .noAccount true = true ∧
    Conduct.gravity .spentElsewhere = .verySerious ∧ Conduct.gravity .noAccount = .serious := ⟨rfl, rfl, rfl, rfl⟩

/-- Years without subsidies or public contracts that can be added. `aggravated`: one of the circumstances b and c of article 60.1, resistance to control or fraudulent means. [L:2003:38 art. 62] «represente más del 50 por ciento de la subvención concedida o de las cantidades recibidas por las entidades colaboradoras, y excediera de 30.000 euros» «Pérdida, durante un plazo de hasta tres años» [L:2003:38 art. 63] «exceda de 30.000 euros» «Pérdida, durante un plazo de hasta cinco
    años» -/
def Gravity.exclusionYears (g : Gravity) (aggravated : Bool) (harm grant : Nat) : Nat :=
  match g with
  | .minor => 0
  | .serious => if aggravated && decide (grant < 2 * harm) && decide (euros 30000 < harm) then 3 else 0
  | .verySerious => if aggravated && decide (euros 30000 < harm) then 5 else 0

/-- [L:2003:38 art. 65] «Las infracciones prescribirán en el plazo de cuatro años a contar desde el día en que la infracción se hubiera cometido.» All kinds alike, minor ones too. «La prescripción se aplicará de oficio, sin perjuicio de que pueda ser solicitada su declaración por el interesado.» The hearing before the sanction is needed always: [L:2003:38 art. 67] «en todo caso, se dará audiencia al interesado antes de dictarse el acuerdo correspondiente». No liability [L:2003:38 art. 54] «Cuando concurra fuerza mayor.» -/
def infringementLostAfter (committed : Date) : Date := committed.addYears 4

/-! ## Guarantees -/

/-- Whether a guarantee is due. `rulesAskEvenExempt`: the rules expressly ask it of the exempt too; `rulesFreeForeign`: they free persons abroad without a permanent establishment here, who otherwise owe one also when the rules are silent: [RD:2006:887 art. 42] «Salvo que las bases reguladoras establezcan lo contrario, estarán obligados a constituir garantía las personas o entidades cuyo domicilio se encuentre radicado fuera del territorio nacional y carezcan de establecimiento permanente»
    [RD:2006:887 art. 42] «Procederá la constitución de garantías en los supuestos en los que las bases reguladoras así lo impongan» «Los beneficiarios de subvenciones concedidas por importe inferior a 3.000 euros, salvo en los supuestos establecidos en el apartado 3 de este artículo.» «Las entidades no lucrativas» «que desarrollen proyectos o programas de acción social y cooperación internacional» -/
def guaranteeNeeded (rulesAsk rulesAskEvenExempt nonProfitSocialProject foreignWithoutBranch rulesFreeForeign : Bool) (grant : NatCents) : Bool :=
  rulesAskEvenExempt || (foreignWithoutBranch && !rulesFreeForeign) || (rulesAsk && !nonProfitSocialProject && decide (euros 3000 ≤ grant))

/-- Guarantee for a payment before the account: the sum paid and at most a fifth more. [RD:2006:887 art. 43] «Cuando se prevea la posibilidad de realizar pagos a cuenta o anticipados.»
    [RD:2006:887 art. 46] «por un importe igual a la cantidad del pago a cuenta o anticipado, incrementada en el porcentaje que se establezca en las bases reguladoras y que no podrá superar el 20 por ciento de dicha cantidad» -/
def advanceGuaranteeLawful (advance guarantee : NatCents) : Bool := decide (advance ≤ guarantee) && decide (10 * guarantee ≤ 12 * advance)

example : advanceGuaranteeLawful (euros 10000) (euros 12000) = true ∧ advanceGuaranteeLawful (euros 10000) (euros 12500) = false ∧ advanceGuaranteeLawful (euros 10000) (euros 5000) = false := by decide

end SpanishLaw.Public.Subsidies
