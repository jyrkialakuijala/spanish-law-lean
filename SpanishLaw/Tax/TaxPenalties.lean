import SpanishLaw.Tax.GeneralTax
import SpanishLaw.Core.OpenTexture

/-!
# Tax infringements and penalties

Classes, percentages, reductions, formal infringements, and the time limits of the penalty procedure. The offences of the Criminal Code
are in `TaxOffences`, invoicing software in `Invoicing`, foreign assets in `FinancialReporting`. All amounts are the fine without interest or surcharges.

COVERS L:2003:58 178-181, 183-212
LEFT OUT L:2003:58 178, 183: principles, and smuggling, which has an act of its own
LEFT OUT L:2003:58 180: par. 3, interest and surcharges come on top of penalties
LEFT OUT L:2003:58 181: list of possible offenders; who pays with them is in `TaxLiability`
LEFT OUT L:2003:58 185: fines are fixed or proportional; nothing to compute
LEFT OUT L:2003:58 186: par. 3, suspension of notaries, registrars and officials
LEFT OUT L:2003:58 188: par. 4, no separate appeal against the loss of a reduction
LEFT OUT L:2003:58 190: payment and lapse of a penalty already imposed, which follow the rules on debts in `GeneralTax`
LEFT OUT L:2003:58 192, 193: worded as art. 191, whose text is quoted; the differences are in `Omission`
LEFT OUT L:2003:58 198, 199: customs papers, and conditions of customs permits
LEFT OUT L:2003:58 198: par. 3, that this fine and that of art. 203 add up
LEFT OUT L:2003:58 201-bis: see `Invoicing`
LEFT OUT L:2003:58 203: par. 7, foreign officials, for whom the same holds
LEFT OUT L:2003:58 207, 208, 210: rules that apply, rights and conduct of the procedure
LEFT OUT L:2003:58 211: par. 3 content and par. 5 organs
-/

namespace SpanishLaw.Tax.TaxPenalties

open SpanishLaw.Core

/-! ## Without fault no penalty -/

/-- [L:2003:58 art. 183] «Son infracciones tributarias las acciones u omisiones dolosas o culposas con cualquier grado de negligencia que estén tipificadas y
    sancionadas como tales en esta u otra ley.» So slight fault is enough. -/
def punishableFault (f : Fault) : Bool := decide (Fault.slight ≤ f)

/-- Grounds on which nobody is punished.
    [L:2003:58 art. 179] «a) Cuando se realicen por quienes carezcan de capacidad de obrar en el orden tributario. b) Cuando concurra fuerza mayor. c) Cuando deriven de
    una decisión colectiva, para quienes hubieran salvado su voto o no hubieran asistido a la reunión en que se adoptó la misma. d) Cuando se haya puesto la
    diligencia necesaria en el cumplimiento de las obligaciones tributarias.» «e) Cuando sean imputables a una deficiencia técnica de los programas
    informáticos de asistencia facilitados por la Administración Tributaria» «se entenderá que se ha puesto la diligencia necesaria cuando el obligado haya
    actuado amparándose en una interpretación razonable de la norma o cuando el obligado tributario haya ajustado su actuación a los criterios
    manifestados por la Administración Tributaria competente en las publicaciones y comunicaciones escritas a las que se refieren los artículos 86 y 87 de
    esta Ley. Tampoco se exigirá esta responsabilidad si el obligado tributario ajusta su actuación a los criterios manifestados por la
    Administración en la contestación a una consulta formulada por otro obligado, siempre que entre sus circunstancias y las mencionadas en la contestación a
    la consulta exista una igualdad sustancial» -/
inductive Ground where
  | noCapacity | forceMajeure | votedAgainstOrAbsent | necessaryDiligence
  | reasonableInterpretation | followedPublishedCriteria | followedAnswerInEqualCase
  | faultOfOfficialSoftware
  deriving DecidableEq, Repr

/-- Whether a ground frees. In the abuse cases of art. 206 bis diligence and reasonable interpretation do not, unless the contrary is proved.
    [L:2003:58 art. 179] «no podrá considerarse, salvo prueba en contrario, que existe concurrencia ni de la diligencia debida en el cumplimiento de las obligaciones
    tributarias ni de la interpretación razonable de la norma» -/
def Ground.frees (g : Ground) (publishedAbuseCase provedAgainstPresumption : Bool) : Bool :=
  match g with
  | .necessaryDiligence | .reasonableInterpretation => !publishedAbuseCase || provedAgainstPresumption
  | _ => true

/-- A taxpayer who corrects a wrong return of his own accord is not punished for it; what is late or wrong in the new one stays.
    [L:2003:58 art. 179] «Los obligados tributarios que voluntariamente regularicen su situación tributaria o subsanen las declaraciones, autoliquidaciones, comunicaciones
    de datos o solicitudes presentadas con anterioridad de forma incorrecta no incurrirán en responsabilidad por las infracciones tributarias cometidas
    con ocasión de la presentación de aquéllas. Lo dispuesto en el párrafo anterior se entenderá sin perjuicio de lo previsto en el artículo 27 de esta ley
    y de las posibles infracciones que puedan cometerse como consecuencia de la presentación tardía o incorrecta de las nuevas declaraciones» -/
def punishedForOldReturn (correctedVoluntarily : Bool) : Bool := !correctedVoluntarily

/-- A new law on penalties or surcharges works back when it is milder, on acts not yet final.
    [L:2003:58 art. 10] «No obstante, las normas que regulen el régimen de infracciones y sanciones tributarias y el de los recargos tendrán efectos retroactivos respecto
    de los actos que no sean firmes cuando su aplicación resulte más favorable para el interesado.» The general rule:
    «Salvo que se disponga lo contrario, las normas tributarias no tendrán efecto retroactivo» They last
    «por plazo indefinido, salvo que se fije un plazo determinado». -/
def penaltyAfterChange (oldLaw newLaw : NatCents) (final : Bool) : NatCents := if final then oldLaw else min oldLaw newLaw

/-! ## Unpaid tax, incomplete declarations, undue refunds -/

inductive Omission where
  /-- Tax of a self-assessment not paid, art. 191. -/
  | unpaidSelfAssessment
  /-- Incomplete declaration for a tax that the administration assesses, art. 192. -/
  | declarationForAssessment
  /-- Refund obtained without right, art. 193. -/
  | undueRefund
  deriving DecidableEq, Repr

structure Conduct where
  omission : Omission
  /-- *base de la sanción*: what was not paid, not assessed, or unduly refunded. -/
  base : NatCents
  /-- Part of the base that comes from things not declared or falsely declared. -/
  concealed : NatCents
  /-- False or falsified invoices or other documents, and the part of the base due to them. -/
  falseDocuments : Bool
  dueToFalseDocuments : NatCents
  /-- Part of the base due to books kept wrongly. -/
  dueToWrongBooks : NatCents
  noBooksAtAll : Bool
  doubleBooks : Bool
  /-- Another person was put forward to hide the offender. -/
  interposedPerson : Bool
  /-- Withholdings or payments on account were not paid in; `withheld`: those actually withheld. -/
  withholdings : Bool
  withheld : NatCents
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 184] «se entenderá que existe ocultación de datos a la Administración tributaria cuando no se presenten declaraciones o se presenten declaraciones en las
    que se incluyan hechos u operaciones inexistentes o con importes falsos, o en las que se omitan total o parcialmente operaciones, ingresos, rentas,
    productos, bienes o cualquier otro dato que incida en la determinación de la deuda tributaria, siempre que la incidencia de la deuda derivada de la
    ocultación en relación con la base de la sanción sea superior al 10 por ciento» -/
def Conduct.concealment (c : Conduct) : Bool := decide (c.base < 10 * c.concealed)

/-- [L:2003:58 art. 184] «1.º El incumplimiento absoluto de la obligación de llevanza de la contabilidad o de los libros o registros establecidos por la normativa
    tributaria. 2.º La llevanza de contabilidades distintas que, referidas a una misma actividad y ejercicio económico, no permitan conocer la verdadera
    situación de la empresa.» «La apreciación de esta circunstancia requerirá que la incidencia de la llevanza incorrecta de los libros o registros represente un
    porcentaje superior al 50 por ciento del importe de la base de la sanción. b) El empleo de facturas, justificantes u otros documentos falsos o falseados,
    siempre que la incidencia de los documentos o soportes falsos o falseados represente un porcentaje superior al 10 por ciento de la base de la sanción. c)
    La utilización de personas o entidades interpuestas» -/
def Conduct.fraudulentMeans (c : Conduct) : Bool :=
  c.noBooksAtAll || c.doubleBooks || decide (c.base < 2 * c.dueToWrongBooks) ||
    (c.falseDocuments && decide (c.base < 10 * c.dueToFalseDocuments)) || c.interposedPerson

inductive Gravity where
  | light | grave | veryGrave
  deriving DecidableEq, Repr

def Gravity.rank : Gravity → Nat
  | .light => 0
  | .grave => 1
  | .veryGrave => 2

/-- [L:2003:58 art. 191] «La infracción tributaria será leve cuando la base de la sanción sea inferior o igual a 3.000 euros o, siendo superior, no exista ocultación. La
    infracción no será leve, cualquiera que sea la cuantía de la base de la sanción, en los siguientes supuestos: a) Cuando se hayan utilizado facturas,
    justificantes o documentos falsos o falseados, aunque ello no sea constitutivo de medio fraudulento. b) Cuando la incidencia de la llevanza incorrecta de los
    libros o registros represente un porcentaje superior al 10 por ciento de la base de la sanción. c) Cuando se hayan dejado de ingresar cantidades retenidas o
    que se hubieran debido retener o ingresos a cuenta.» «La infracción será grave cuando la base de la sanción sea superior a 3.000 euros y exista
    ocultación.» «La utilización de medios fraudulentos determinará que la infracción sea calificada en todo caso como muy grave.» «La infracción también será
    muy grave, aunque no se hubieran utilizado medios fraudulentos, cuando se hubieran dejado de ingresar cantidades retenidas o que se hubieran debido retener o
    ingresos a cuenta, siempre que las retenciones practicadas y no ingresadas, y los ingresos a cuenta repercutidos y no ingresados, representen un
    porcentaje superior al 50 por ciento del importe de la base de la sanción.» Arts. 192 and 193 have no case of withholdings. -/
def Conduct.gravity (c : Conduct) : Gravity :=
  let wh := c.withholdings && c.omission == .unpaidSelfAssessment
  if c.fraudulentMeans || (wh && decide (c.base < 2 * c.withheld)) then .veryGrave
  else if wh || c.falseDocuments || decide (c.base < 10 * c.dueToWrongBooks) || (decide (euros 3000 < c.base) && c.concealment) then .grave
  else .light

/-- An earlier penalty for an infringement of the same kind, final within the four years before. Arts. 191, 192 and 193 count as one kind.
    [L:2003:58 art. 187] «cuando el sujeto infractor hubiera sido sancionado por una infracción de la misma naturaleza, ya sea leve, grave o muy grave, en virtud de
    resolución firme en vía administrativa dentro de los cuatro años anteriores a la comisión de la infracción» «No obstante, las infracciones previstas en los
    artículos 191, 192 y 193 de esta ley se considerarán todas ellas de la misma naturaleza. Cuando concurra esta circunstancia, la sanción mínima se
    incrementará en los siguientes porcentajes, salvo que se establezca expresamente otra cosa: Cuando el sujeto infractor hubiera sido sancionado por una
    infracción leve, el incremento será de cinco puntos porcentuales. Cuando el sujeto infractor hubiera sido sancionado por una infracción grave, el
    incremento será de 15 puntos porcentuales. Cuando el sujeto infractor hubiera sido sancionado por una infracción muy grave, el incremento será de 25
    puntos porcentuales.» -/
def repeatPoints : Option Gravity → Nat
  | none => 0
  | some .light => 5
  | some .grave => 15
  | some .veryGrave => 25

/-- Points for the damage to the Treasury: the base as a part of what ought to have been paid.
    [L:2003:58 art. 187] «Cuando el perjuicio económico sea superior al 10 por ciento e inferior o igual al 25 por ciento, el incremento será de 10 puntos porcentuales. Cuando
    el perjuicio económico sea superior al 25 por ciento e inferior o igual al 50 por ciento, el incremento será de 15 puntos porcentuales. Cuando el
    perjuicio económico sea superior al 50 por ciento e inferior o igual al 75 por ciento, el incremento será de 20 puntos porcentuales. Cuando el perjuicio
    económico sea superior al 75 por ciento, el incremento será de 25 puntos porcentuales.» -/
def damagePoints (base ought : NatCents) : Nat :=
  if 100 * base ≤ 10 * ought then 0
  else if 100 * base ≤ 25 * ought then 10
  else if 100 * base ≤ 50 * ought then 15
  else if 100 * base ≤ 75 * ought then 20
  else 25

/-- Percentage of the fine. Only grave and very grave infringements are graded.
    [L:2003:58 art. 191] «La sanción por infracción leve consistirá en multa pecuniaria proporcional del 50 por ciento.» «La sanción por infracción grave consistirá en multa
    pecuniaria proporcional del 50 al 100 por ciento y se graduará incrementando el porcentaje mínimo conforme a los criterios de comisión repetida de
    infracciones tributarias y de perjuicio económico para la Hacienda Pública» «La sanción por infracción muy grave consistirá en multa pecuniaria
    proporcional del 100 al 150 por ciento» -/
def percent (g : Gravity) (earlier : Option Gravity) (base ought : NatCents) : Nat :=
  match g with
  | .light => 50
  | .grave => 50 + repeatPoints earlier + damagePoints base ought
  | .veryGrave => 100 + repeatPoints earlier + damagePoints base ought

theorem damagePoints_le (b o : NatCents) : damagePoints b o ≤ 25 := by
  unfold damagePoints; repeat (first | split | omega)

theorem repeatPoints_le (e : Option Gravity) : repeatPoints e ≤ 25 := by
  rcases e with _ | g
  · decide
  · cases g <;> decide

/-- The two criteria together fill the ranges of the article exactly: 50 to 100 for grave, 100 to 150 for very grave infringements. -/
theorem ranges_are_kept (g : Gravity) (e : Option Gravity) (b o : NatCents) :
    (g = .light → percent g e b o = 50) ∧ (g = .grave → 50 ≤ percent g e b o ∧ percent g e b o ≤ 100) ∧
    (g = .veryGrave → 100 ≤ percent g e b o ∧ percent g e b o ≤ 150) := by
  have := damagePoints_le b o
  have := repeatPoints_le e
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp only [percent] <;> omega

theorem upper_ends_are_reached :
    percent .grave (some .veryGrave) 100 100 = 100 ∧ percent .veryGrave (some .veryGrave) 100 100 = 150 := by decide

/-- A graver class is never punished with a lower percentage. -/
theorem graver_never_cheaper (g h : Gravity) (e : Option Gravity) (b o : NatCents) (hr : g.rank ≤ h.rank) :
    percent g e b o ≤ percent h e b o := by
  cases g <;> cases h <;> simp_all [Gravity.rank, percent] <;> omega

/-- When tax was not paid and a refund was obtained as well, the two sums make one base and the damage is a hundred per cent.
    [L:2003:58 art. 191] «se entenderá que la cuantía no ingresada es el resultado de adicionar al importe de la devolución obtenida indebidamente la cuantía total que
    hubiera debido ingresarse en la autoliquidación y que el perjuicio económico es del 100 por ciento» -/
def refundInsteadOfTax (refunded ought : NatCents) : NatCents := refunded + ought

def fine (c : Conduct) (earlier : Option Gravity) (ought : NatCents) : NatCents :=
  c.base * percent c.gravity earlier c.base ought / 100

/-- When the tax was paid late in a return that did not name its period, the infringement is always light, unless a request came first; no
    infringement if art. 27 applies, or if the return was filed without payment.
    [L:2003:58 art. 191] «salvo que se regularice con arreglo al artículo 27 o proceda la aplicación del párrafo b) del apartado 1 del artículo 161, ambos de esta ley» «No
    obstante lo dispuesto en los apartados anteriores, siempre constituirá infracción leve la falta de ingreso en plazo de tributos o pagos a cuenta que
    hubieran sido incluidos o regularizados por el mismo obligado tributario en una autoliquidación presentada con posterioridad sin cumplir los requisitos
    establecidos en el apartado 4 del artículo 27 de esta ley» «Lo previsto en este apartado no será aplicable cuando la autoliquidación presentada
    incluya ingresos correspondientes a conceptos y períodos impositivos respecto a los que se hubiera notificado previamente un requerimiento de la
    Administración tributaria.» [L:2003:58 art. 184] The base of the fine is then only that part: «salvo en el supuesto del apartado 6 del artículo 191 de esta ley». -/
def hiddenLatePayment (r : GeneralTax.LateReturn) : Option Gravity :=
  if !r.priorRequest && !r.namesPeriod then some .light else none

/-- FINDING: the taxpayer who slips a forgotten amount into the return of the next quarter pays 50 per cent, although he paid late of his own accord;
    the one who files a return for the right period owes 15 per cent at most, however late. The hidden way costs more than
    three times as much, before reductions on either side and interest on the surcharge after a year. -/
theorem slipping_in_costs_more (deadline filed : Date) :
    GeneralTax.lateFilingBps deadline filed ≤ 1500 ∧ hiddenLatePayment ⟨false, false, false⟩ = some .light ∧
    3 * GeneralTax.lateFilingBps deadline filed < 100 * percent .light none 1 1 := by
  have h := (GeneralTax.later_never_cheaper deadline filed filed (Date.le_refl _)).2
  refine ⟨h, by decide, ?_⟩
  simp only [percent]; omega

/-- Filing without paying: the enforcement surcharge, but no fine. Concealing 3000 euros is light, a cent more is grave, and the lowest percentage
    stays the same: what changes is that it can be raised. -/
theorem threshold_of_concealment :
    let c (b : NatCents) : Conduct := ⟨.unpaidSelfAssessment, b, b, false, 0, 0, false, false, false, false, 0⟩
    (c (euros 3000)).gravity = .light ∧ (c (euros 3000 + 1)).gravity = .grave ∧
    fine (c (euros 3000)) none (euros 3000) = euros 1500 ∧ fine (c (euros 3001)) none (euros 3001) = 225075 := by decide

/-- One false invoice makes the infringement at least grave, whatever the sum. -/
theorem false_invoice_never_light (c : Conduct) (h : c.falseDocuments = true) : c.gravity ≠ .light := by
  unfold Conduct.gravity
  simp only [h, Bool.or_true, Bool.true_or]
  split <;> simp

/-! ## Reductions -/

inductive Agreement where
  | none
  /-- *acta con acuerdo* -/
  | negotiated
  /-- *conformidad*. [L:2003:58 art. 187] «En los procedimientos de verificación de datos y comprobación limitada, salvo que se requiera la conformidad expresa, se
      entenderá producida la conformidad siempre que la liquidación resultante no sea objeto de recurso o reclamación económico-administrativa.» -/
  | accepted
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 188] «La cuantía de las sanciones pecuniarias impuestas según los artículos 191 a 197 de esta Ley se reducirá en los siguientes porcentajes: a) Un 65 por
    ciento en los supuestos de actas con acuerdo previstos en el artículo 155 de esta Ley. b) Un 30 por ciento en los supuestos de conformidad.» -/
def Agreement.reduction : Agreement → Nat
  | .none => 0
  | .negotiated => 65
  | .accepted => 30

/-- What becomes of the penalty afterwards. -/
structure Aftermath where
  /-- The rest is paid in the voluntary period, or on the days of a deferral with a bank guarantee or surety insurance asked for in it. -/
  paidInTime : Bool
  appealsAssessment : Bool
  appealsPenalty : Bool
  deriving DecidableEq, Repr

/-- The fine that remains, with whole percentages of what is left. `substantive`: the fine is one of arts. 191 to 197, or of art. 206 bis.
    [L:2003:58 art. 188] «El importe de la sanción que deba ingresarse por la comisión de cualquier infracción, una vez aplicada, en su caso, la reducción por conformidad a la que
    se refiere la letra b) del apartado 1 de este artículo, se reducirá en el 40 por ciento si concurren las siguientes circunstancias: a) Que se realice el
    ingreso total del importe restante de dicha sanción en el plazo del apartado 2 del artículo 62 de esta Ley» «b) Que no se interponga recurso o reclamación
    contra la liquidación o sanción.» «La reducción prevista en este apartado no será aplicable a las sanciones que procedan en los supuestos de actas con
    acuerdo.» The first reductions are lost: «En los supuestos de conformidad, cuando se haya interpuesto recurso o reclamación contra la regularización.»
    «cuando se haya interpuesto contra la regularización o la sanción el correspondiente recurso contencioso-administrativo»
    [L:2003:58 art. 212] «Se podrá recurrir la sanción sin perder la reducción por conformidad prevista en el párrafo b) del apartado 1 del artículo 188 de esta ley siempre
    que no se impugne la regularización. Las sanciones que deriven de actas con acuerdo no podrán ser impugnadas en vía administrativa.»
    [L:2003:58 art. 206-bis] «En los supuestos regulados en este artículo resultará de aplicación lo dispuesto en el artículo 188 de esta Ley.» -/
def toPay (fine : NatCents) (substantive : Bool) (a : Agreement) (x : Aftermath) : NatCents :=
  let kept := substantive && (match a with
    | .none => false
    | .accepted => !x.appealsAssessment
    | .negotiated => !x.appealsAssessment && !x.appealsPenalty)
  let first := if kept then fine * (100 - a.reduction) / 100 else fine
  if a != .negotiated && x.paidInTime && !x.appealsAssessment && !x.appealsPenalty then first * 60 / 100 else first

/-- On a fine of 1000 euros: 350 with a negotiated record, 420 with acceptance and prompt payment, 600 with prompt payment alone. An appeal against
    the penalty alone keeps the 30 per cent and loses the 40. -/
theorem worked_reductions :
    toPay (euros 1000) true .negotiated ⟨true, false, false⟩ = euros 350 ∧
    toPay (euros 1000) true .accepted ⟨true, false, false⟩ = euros 420 ∧
    toPay (euros 1000) true .none ⟨true, false, false⟩ = euros 600 ∧
    toPay (euros 1000) true .accepted ⟨true, false, true⟩ = euros 700 ∧
    toPay (euros 1000) true .accepted ⟨true, true, false⟩ = euros 1000 ∧
    toPay (euros 1000) false .accepted ⟨true, false, false⟩ = euros 600 := by decide

/-- No path leads above the fine itself. -/
theorem never_above_the_fine (f : NatCents) (s : Bool) (a : Agreement) (x : Aftermath) : toPay f s a x ≤ f := by
  have h (k : Nat) (hk : k ≤ 100) (n : Nat) : n * k / 100 ≤ n :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hk)
  have h1 (b : Bool) : (if b = true then f * (100 - a.reduction) / 100 else f) ≤ f := by
    split
    · exact h _ (Nat.sub_le _ _) f
    · exact Nat.le_refl _
  unfold toPay
  dsimp only
  split
  · exact Nat.le_trans (h 60 (by decide) _) (h1 _)
  · exact h1 _

/-! ## Other infringements measured on an amount -/

inductive Proportional where
  /-- Refund asked for with omitted or false data, not obtained, art. 194.1. -/
  | refundRequested
  /-- Loss or credit to be carried forward wrongly declared: against the base, or against the tax, art. 195. -/
  | creditAgainstBase
  | creditAgainstTax
  /-- Entities whose income is attributed to their members, arts. 196 and 197. -/
  | wrongAttribution
  | wrongAttributionOfDeductions
  /-- Wrong data to the payer of income, art. 205; the recipient has to file a return, or has not. -/
  | wrongDataToPayer (hasToFile : Bool)
  /-- Abuse of the rules (*conflicto en la aplicación de la norma*) equal to a published case, art. 206 bis. -/
  | abuseUnpaidOrRefunded
  | abuseRefundRequested
  | abuseCreditAgainstBase
  | abuseCreditAgainstTax
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 194] «La infracción tributaria prevista en este apartado será grave. La base de la sanción será la cantidad indebidamente solicitada. La sanción consistirá en
    multa pecuniaria proporcional del 15 por ciento.»
    [L:2003:58 art. 195] «La sanción consistirá en multa pecuniaria proporcional del 15 por ciento si se trata de partidas a compensar o deducir en la base imponible, o del 50
    por ciento si se trata de partidas a deducir en la cuota o de créditos tributarios aparentes.»
    [L:2003:58 art. 196] «La sanción consistirá en multa pecuniaria proporcional del 40 por ciento.»
    [L:2003:58 art. 197] «La sanción consistirá en multa pecuniaria proporcional del 75 por ciento.»
    [L:2003:58 art. 205] «La infracción será leve cuando el obligado tributario tenga obligación de presentar autoliquidación que incluya las rentas sujetas a retención o ingreso a
    cuenta.» «La sanción consistirá en multa pecuniaria proporcional del 35 por ciento.» «La sanción consistirá en multa pecuniaria proporcional del 150 por
    ciento.» [L:2003:58 art. 206-bis] «a) Multa pecuniaria proporcional del 50 % de la cuantía no ingresada en el supuesto del apartado 1.a). b) Multa pecuniaria
    proporcional del 50 % la cantidad devuelta indebidamente en el supuesto del apartado 1.b). c) Multa pecuniaria proporcional del 15 % de la cantidad
    indebidamente solicitada en el supuesto del apartado 1.c). d) Multa pecuniaria proporcional del 15 % del importe de las cantidades indebidamente
    determinadas o acreditadas, si se trata de partidas a compensar o deducir en la base imponible, o del 50 % si se trata de partidas a deducir en la
    cuota o de créditos tributarios aparentes» -/
def Proportional.percent : Proportional → Nat
  | .refundRequested | .creditAgainstBase | .abuseRefundRequested | .abuseCreditAgainstBase => 15
  | .creditAgainstTax | .abuseUnpaidOrRefunded | .abuseCreditAgainstTax => 50
  | .wrongAttribution => 40
  | .wrongAttributionOfDeductions => 75
  | .wrongDataToPayer true => 35
  | .wrongDataToPayer false => 150

/-- Abuse is punished only if an equal case had been published before the period for filing began, and not on top of arts. 191, 193, 194 and 195.
    [L:2003:58 art. 206-bis] «constituirá infracción tributaria exclusivamente cuando se acredite la existencia de igualdad sustancial entre el caso objeto de regularización y
    aquel o aquellos otros supuestos en los que se hubiera establecido criterio administrativo y éste hubiese sido hecho público para general conocimiento
    antes del inicio del plazo para la presentación de la correspondiente declaración o autoliquidación» «Las infracciones y sanciones reguladas en este
    artículo serán incompatibles con las que corresponderían por las reguladas en los artículos 191, 193, 194 y 195 de esta Ley.» -/
def abusePunishable (equalCasePublished : Option Date) (filingBegins : Date) : Bool :=
  match equalCasePublished with
  | none => false
  | some d => decide (d < filingBegins)

/-- A fine for a credit is deducted from the later one for using it, up to the amount of that one.
    [L:2003:58 art. 195] «Las sanciones impuestas conforme a lo previsto en este artículo serán deducibles en la parte proporcional correspondiente de las que pudieran proceder
    por las infracciones cometidas ulteriormente por el mismo sujeto infractor como consecuencia de la compensación o deducción de los conceptos aludidos,
    sin que el importe a deducir pueda exceder de la sanción correspondiente a dichas infracciones.» -/
def fineForUseOfCredit (laterFine earlierFinePart : NatCents) : NatCents := laterFine - min laterFine earlierFinePart

/-- Tax benefits asked for with omitted or false data: a fixed sum, and only if none of the infringements measured on an amount is punished for the same conduct.
    [L:2003:58 art. 194] «constituye infracción tributaria solicitar indebidamente beneficios o incentivos fiscales mediante la omisión de datos relevantes o la inclusión de
    datos falsos siempre que, como consecuencia de dicha conducta, no proceda imponer al mismo sujeto sanción por alguna de las infracciones previstas en los artículos
    191, 192 ó 195 de esta ley, o en el primer apartado de este artículo. La infracción tributaria prevista en este apartado será grave y se sancionará con multa
    pecuniaria fija de 300 euros.» -/
def undueBenefitFine (punishedOnAnAmount : Bool) : NatCents := if punishedOnAnAmount then 0 else euros 300

/-! ## Returns filed late or wrong without damage -/

inductive LateFiling where
  | ordinary
  /-- Census declaration, or designation of a representative. -/
  | census
  /-- Information about others (arts. 93 and 94), with the number of persons or sets of data. -/
  | information (items : Nat)
  deriving DecidableEq, Repr

/-- Half of a fine and of its limits when the return came late but before any request. The class is light.
    [L:2003:58 art. 198] «La sanción consistirá en multa pecuniaria fija de 200 euros o, si se trata de declaraciones censales o la relativa a la comunicación de la designación del
    representante de personas o entidades cuando así lo establezca la normativa, de 400 euros. Si se trata de declaraciones exigidas con carácter general en
    cumplimiento de la obligación de suministro de información recogida en los artículos 93 y 94 de esta ley, la sanción consistirá en multa pecuniaria fija de
    20 euros por cada dato o conjunto de datos referidos a una misma persona o entidad que hubiera debido incluirse en la declaración con un mínimo de 300
    euros y un máximo de 20.000 euros.» «No obstante lo dispuesto en el apartado anterior, si las autoliquidaciones o declaraciones se presentan fuera de plazo
    sin requerimiento previo de la Administración tributaria, la sanción y los límites mínimo y máximo serán la mitad de los previstos en el apartado
    anterior.» It supposes that there is no damage: «siempre que no se haya producido o no se pueda producir perjuicio económico a la Hacienda Pública».
    A wrong return in time that is corrected late but unasked falls here and not under arts. 194 or 199: «no se producirá la infracción a que se refiere el artículo 194 ó
    199 de esta ley en relación con las autoliquidaciones o declaraciones presentadas en plazo y se impondrá la sanción que resulte de la aplicación de este
    apartado respecto de lo declarado fuera de plazo.» -/
def LateFiling.fine (l : LateFiling) (withoutRequest : Bool) : NatCents :=
  let full := match l with
    | .ordinary => euros 200
    | .census => euros 400
    | .information n => max (euros 300) (min (euros 20000) (euros 20 * n))
  if withoutRequest then full / 2 else full

/-- However many persons were left out, the fine for lateness lies between 150 and 20 000 euros. -/
theorem late_information_bounds (n : Nat) (w : Bool) :
    euros 150 ≤ (LateFiling.information n).fine w ∧ (LateFiling.information n).fine w ≤ euros 20000 := by
  dsimp only [LateFiling.fine, euros, NatCents]
  cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Not telling the tax domicile or its change, for persons without a business. [L:2003:58 art. 198] «La sanción consistirá en multa pecuniaria fija de 100 euros.» -/
def noDomicileFine : NatCents := euros 100

/-- A fine that the text gives as one amount, as a ceiling, or not at all. -/
inductive Sum where
  | exactly (a : NatCents)
  /-- From `least` up to `most`, to be graded. -/
  | upTo (least most : NatCents)
  deriving DecidableEq, Repr

inductive WrongFiling where
  /-- Self-assessment or declaration incomplete, wrong or false. -/
  | ordinary
  | census
  /-- Not by electronic means although that is a duty. -/
  | wrongChannel
  /-- Information about others or answer to a request, not in money: number of wrong items. -/
  | informationItems (wrong : Nat)
  /-- The same in money: amount of the wrong or missing operations and of all that had to be declared. -/
  | informationAmounts (wrong total : NatCents)
  /-- Information that should have come electronically: number of items, or amount declared. -/
  | informationItemsWrongChannel (items : Nat)
  | informationAmountsWrongChannel (declared : NatCents)
  deriving DecidableEq, Repr

/-- The class is grave. Repetition doubles the fines on information.
    [L:2003:58 art. 199] «la sanción consistirá en multa pecuniaria fija de 150 euros» «por medios distintos a los electrónicos, informáticos y telemáticos cuando exista obligación de
    hacerlo por dichos medios, la sanción consistirá en multa pecuniaria fija de 250 euros» «Si se presentan declaraciones censales incompletas, inexactas o con
    datos falsos, la sanción consistirá en multa pecuniaria fija de 250 euros.» «la sanción consistirá en multa pecuniaria fija de 200 euros por cada dato o conjunto
    de datos referidos a una misma persona o entidad omitido, inexacto o falso» «la sanción consistirá en multa pecuniaria proporcional de hasta el 2 por
    ciento del importe de las operaciones no declaradas o declaradas incorrectamente, con un mínimo de 500 euros. Si el importe de las operaciones no declaradas
    o declaradas incorrectamente representa un porcentaje superior al 10, 25, 50 o 75 por ciento del importe de las operaciones que debieron declararse, la
    sanción consistirá en multa pecuniaria proporcional del 0,5, 1, 1,5 o 2 por ciento del importe de las operaciones no declaradas o declaradas
    incorrectamente, respectivamente. En caso de que el porcentaje sea inferior al 10 por ciento, se impondrá multa pecuniaria fija de 500 euros.» For information by the wrong channel:
    «La sanción será de 100 euros por cada dato o conjunto de datos referidos a una misma persona o entidad cuando la declaración haya sido presentada por medios distintos a
    los electrónicos, informáticos y telemáticos y exista obligación de hacerlo por dichos medios, con un mínimo de 250 euros.» «La sanción será del 1 por ciento del importe
    de las operaciones declaradas por medios distintos a los electrónicos, informáticos y telemáticos cuando exista obligación de hacerlo por dichos medios, con un mínimo de
    250 euros.» «La sanción
    a la que se refieren los apartados 4 y 5 de este artículo se graduará incrementando la cuantía resultante en un 100 por ciento en el caso de comisión
    repetida de infracciones tributarias.» The minimum is applied to each step; amounts are rounded down. -/
def WrongFiling.fine (w : WrongFiling) (repeated : Bool) : Sum :=
  let twice := if repeated then 2 else 1
  match w with
  | .ordinary => .exactly (euros 150)
  | .census | .wrongChannel => .exactly (euros 250)
  | .informationItems n => .exactly (twice * (euros 200 * n))
  | .informationItemsWrongChannel n => .exactly (twice * max (euros 250) (euros 100 * n))
  | .informationAmountsWrongChannel a => .exactly (twice * max (euros 250) (applyBpsFloor a 100))
  | .informationAmounts wrong total =>
      let step (bps : Nat) := Sum.exactly (twice * max (euros 500) (applyBpsFloor wrong bps))
      if 75 * total < 100 * wrong then step 200
      else if 50 * total < 100 * wrong then step 150
      else if 25 * total < 100 * wrong then step 100
      else if 10 * total < 100 * wrong then step 50
      else if 100 * wrong < 10 * total then .exactly (twice * euros 500)
      else .upTo (twice * euros 500) (twice * max (euros 500) (applyBpsFloor wrong 200))

/-- FINDING: when exactly ten per cent of the operations is missing, the statute has no fine of its own: the steps begin above ten, the fixed sum of
    500 euros is for less than ten. Only the general "up to two per cent" is left, so that 100 000 of 1 000 000 euros can cost up to 2000 euros, while ten
    euros more cost 500. -/
theorem gap_at_ten_per_cent :
    (WrongFiling.informationAmounts (euros 100000) (euros 1000000)).fine false = .upTo (euros 500) (euros 2000) ∧
    (WrongFiling.informationAmounts (euros 100010) (euros 1000000)).fine false = .exactly 50005 ∧
    (WrongFiling.informationAmounts (euros 99999) (euros 1000000)).fine false = .exactly (euros 500) := by decide

/-- FINDING: a wrong item in time costs ten times the item that is late: 200 euros without a ceiling against 20 with one. A bank that leaves a
    thousand clients out of a return in time risks 200 000 euros; if it files nothing at all, 20 000, as long as nobody asks for it. The figures are
    those for data that are not sums of money. -/
theorem silence_cheaper_than_error :
    (WrongFiling.informationItems 1000).fine false = .exactly (euros 200000) ∧ (LateFiling.information 1000).fine false = euros 20000 := by decide

/-! ## Books, invoices, tax numbers, secrecy, certificates -/

inductive Formal where
  /-- Operations left out of the books or entered wrongly: their amount. -/
  | wrongEntries (amount : NatCents)
  /-- No books, or not kept: the turnover of the year. -/
  | noBooks (turnover : NatCents)
  | doubleBooks (years : Nat)
  /-- Books more than four months behind. -/
  | lateBooks
  /-- VAT books on the server of the tax agency, behind time: invoices of a quarter entered late. -/
  | lateOnlineBooks (invoicesOfQuarter : NatCents)
  | booksWithoutStamp
  | otherBookDuty
  /-- Invoices: requirements not met; not issued or not kept; false. The amount of the operations. -/
  | invoiceDefect (amount : NatCents)
  | invoiceMissing (amount : NatCents)
  /-- As before, amount unknown: number of operations. -/
  | invoiceMissingUnknown (operations : Nat)
  | falseInvoice (amount : NatCents)
  /-- Tax number not used or stated. -/
  | taxNumber
  /-- Bank: account, operation or bearer cheque without tax number. -/
  | taxNumberByBank (amount : NatCents)
  | falseDataForTaxNumber
  /-- Data learnt as an employer or payer passed on: number of persons, and whether the infringement was repeated. -/
  | secrecy (persons : Nat) (repeated : Bool)
  | noWithholdingCertificate
  deriving DecidableEq, Repr

/-- Fine before a doubling.
    [L:2003:58 art. 200] «La sanción consistirá en multa pecuniaria fija de 150 euros, salvo que sea de aplicación lo dispuesto en los párrafos siguientes.» «multa pecuniaria
    proporcional del uno por ciento de los cargos, abonos o anotaciones omitidos, inexactos, falseados o recogidos en cuentas con significado distinto del que
    les corresponda, con un mínimo de 150 y un máximo de 6.000 euros» «multa pecuniaria proporcional del uno por ciento de la cifra de negocios del sujeto
    infractor en el ejercicio al que se refiere la infracción, con un mínimo de 600 euros» «multa pecuniaria fija de 600 euros por cada uno de los ejercicios
    económicos a los que alcance dicha llevanza» «El retraso en más de cuatro meses en la llevanza de la contabilidad o libros y registros exigidos por las
    normas tributarias se sancionará con multa pecuniaria fija de 300 euros.» «multa pecuniaria proporcional de un 0,5 por ciento del importe de la factura objeto
    del registro, con un mínimo trimestral de 300 euros y un máximo de 6.000 euros» Reading adopted: the maximum too is for a quarter.
    [L:2003:58 art. 201] «a) Cuando se incumplan los requisitos exigidos por la normativa reguladora de la obligación de facturación, salvo lo dispuesto en la letra siguiente de
    este apartado y en el apartado 3 de este artículo.» «multa pecuniaria proporcional del uno por ciento del importe del conjunto de las operaciones que hayan
    originado la infracción» «multa pecuniaria proporcional del dos por ciento del importe del conjunto de las operaciones que hayan originado la infracción.
    Cuando no sea posible conocer el importe de las operaciones a que se refiere la infracción, la sanción será de 300 euros por cada operación respecto de la que
    no se haya emitido o conservado la correspondiente factura o documento.» «multa pecuniaria proporcional del 75 por ciento del importe del conjunto de las
    operaciones que hayan originado la infracción» Not modelled: transport documents of excise duties, 150 euros each, «salvo que constituya infracción
    tipificada en la ley reguladora de dichos impuestos».
    [L:2003:58 art. 202] «La infracción prevista en este apartado será leve, salvo que constituya infracción grave de acuerdo con lo dispuesto en el apartado siguiente. La
    sanción consistirá en multa pecuniaria fija de 150 euros.» «multa pecuniaria proporcional del cinco por ciento de las cantidades indebidamente abonadas o
    cargadas, o del importe de la operación o depósito que debería haberse cancelado, con un mínimo de 1.000 euros» «multa pecuniaria fija de 30.000 euros»
    [L:2003:58 art. 204] «multa pecuniaria fija de 300 euros por cada dato o conjunto de datos referidos a una misma persona o entidad que hubiera sido comunicado
    indebidamente» «La sanción se graduará incrementando la cuantía anterior en el 100 por ciento si existe comisión repetida de la infracción.» [L:2003:58 art. 206] «La sanción consistirá en multa pecuniaria fija de 150 euros.» -/
def Formal.fine : Formal → NatCents
  | .wrongEntries a => max (euros 150) (min (euros 6000) (a / 100))
  | .noBooks t => max (euros 600) (t / 100)
  | .doubleBooks years => euros 600 * years
  | .lateBooks | .booksWithoutStamp => euros 300
  | .lateOnlineBooks a => max (euros 300) (min (euros 6000) (a * 5 / 1000))
  | .otherBookDuty => euros 150
  | .invoiceDefect a => a / 100
  | .invoiceMissing a => a * 2 / 100
  | .invoiceMissingUnknown n => euros 300 * n
  | .falseInvoice a => a * 75 / 100
  | .taxNumber => euros 150
  | .taxNumberByBank a => max (euros 1000) (a * 5 / 100)
  | .falseDataForTaxNumber => euros 30000
  | .secrecy n repeated => (if repeated then 2 else 1) * (euros 300 * n)
  | .noWithholdingCertificate => euros 150

/-- Fine of a breach of the invoicing duties, doubled if it is substantial; other breaches keep their fine.
    [L:2003:58 art. 201] «se graduarán incrementando la cuantía resultante en un 100 por ciento si se produce el incumplimiento sustancial de las obligaciones anteriores»
    [L:2003:58 art. 187] «cuando dicho incumplimiento afecte a más del 20 por ciento del importe de las operaciones sujetas al deber de facturación en relación con el tributo u
    obligación tributaria y período objeto de la comprobación o investigación o cuando, como consecuencia de dicho incumplimiento, la Administración
    tributaria no pueda conocer el importe de las operaciones sujetas al deber de facturación» -/
def invoiceFine (f : Formal) (affected allOperations : NatCents) (amountUnknowable : Bool) : NatCents :=
  match f with
  | .invoiceDefect _ | .invoiceMissing _ | .invoiceMissingUnknown _ | .falseInvoice _ =>
      if amountUnknowable || decide (allOperations < 5 * affected) then 2 * f.fine else f.fine
  | _ => f.fine

/-- A false invoice costs its issuer 75 per cent of its amount, and 150 when false invoices are more than a fifth of the operations. -/
theorem false_invoice_can_cost_more_than_itself :
    invoiceFine (.falseInvoice (euros 10000)) (euros 10000) (euros 100000) false = euros 7500 ∧
    invoiceFine (.falseInvoice (euros 10000)) (euros 10000) (euros 40000) false = euros 15000 := by decide

/-- FINDING: a trader who writes nothing down pays more by turnover, but one who leaves the same sums out of books that exist never pays more than 6000
    euros for it, whatever they are. -/
theorem ceiling_only_for_wrong_entries (a : NatCents) :
    (Formal.wrongEntries a).fine ≤ euros 6000 ∧ (euros 600001 ≤ a → (Formal.wrongEntries a).fine < (Formal.noBooks a).fine) := by
  dsimp only [Formal.fine, euros, NatCents] at *
  constructor
  · omega
  · intro h; omega

/-! ## Not answering the administration -/

/-- Step of a share: 0 up to 10 per cent, then 1 above 10, 2 above 25, 3 above 50, 4 above 75. -/
def shareStep (part whole : NatCents) : Nat :=
  if 75 * whole < 100 * part then 4 else if 50 * whole < 100 * part then 3 else if 25 * whole < 100 * part then 2 else if 10 * whole < 100 * part then 1 else 0

private def within (least most a : NatCents) : NatCents := max least (min most a)

/-- Fine for not heeding a request, outside an inspection. `business`: about books, invoices and documents, or by somebody with a business who does not
    appear, let officials in or hand over data; else the smaller steps. `amounts`: of the operations asked about, and of those that had to be declared; `none`: unknown, or not a matter of money. Up to
    ten per cent the fine of the third request is only capped. Reading adopted: the minimum and the maximum hold for the four steps too.
    [L:2003:58 art. 203] «La sanción consistirá en multa pecuniaria fija de 150 euros salvo que sea de aplicación lo dispuesto en los apartados siguientes de este artículo.» «a) 150
    euros, si se ha incumplido por primera vez un requerimiento. b) 300 euros, si se ha incumplido por segunda vez el requerimiento. c) 600 euros, si se ha
    incumplido por tercera vez el requerimiento.» «a) Multa pecuniaria fija de 300 euros, si no se comparece o no se facilita la actuación administrativa o la
    información exigida en el plazo concedido en el primer requerimiento notificado al efecto. b) Multa pecuniaria fija de 1.500 euros» «c) Multa pecuniaria
    proporcional de hasta el dos por ciento de la cifra de negocios del sujeto infractor en el año natural anterior a aquél en que se produjo la infracción, con
    un mínimo de 10.000 euros y un máximo de 400.000 euros, cuando no se haya comparecido o no se haya facilitado la actuación administrativa o la información
    exigida en el plazo concedido en el tercer requerimiento notificado al efecto. Si el importe de las operaciones a que se refiere el requerimiento no atendido
    representa un porcentaje superior al 10, 25, 50 ó 75 por ciento del importe de las operaciones que debieron declararse, la sanción consistirá en multa
    pecuniaria proporcional del 0,5, uno, 1,5 y dos por ciento del importe de la cifra de negocios, respectivamente.» «En caso de que no se conozca el importe de las
    operaciones o el requerimiento no se refiera a magnitudes monetarias, se impondrá el mínimo establecido en los párrafos anteriores.» «No obstante, cuando con anterioridad a la terminación del procedimiento
    sancionador se diese total cumplimiento al requerimiento administrativo, la sanción será de 6.000 euros.» -/
def refusalFine (business : Bool) (request : Nat) (turnover : NatCents) (amounts : Option (NatCents × NatCents)) (compliedMeanwhile : Bool) : Sum :=
  if !business then .exactly (if request ≤ 1 then euros 150 else if request = 2 then euros 300 else euros 600)
  else if request ≤ 1 then .exactly (euros 300)
  else if request = 2 then .exactly (euros 1500)
  else if compliedMeanwhile then .exactly (euros 6000)
  else match amounts with
    | none => .exactly (euros 10000)
    | some (asked, due) =>
        let part := within (euros 10000) (euros 400000)
        if shareStep asked due = 0 then .upTo (euros 10000) (part (applyBpsFloor turnover 200))
        else .exactly (part (applyBpsFloor turnover (50 * shareStep asked due)))

/-- Turnover of ten million, third request in vain: the share of what is hidden fixes the sum; only a small share leaves room. -/
theorem third_request :
    refusalFine true 3 (euros 10000000) (some (euros 80, euros 100)) false = .exactly (euros 200000) ∧
    refusalFine true 3 (euros 10000000) (some (euros 30, euros 100)) false = .exactly (euros 100000) ∧
    refusalFine true 3 (euros 10000000) (some (euros 10, euros 100)) false = .upTo (euros 10000) (euros 200000) ∧
    refusalFine true 3 (euros 10000000) none false = .exactly (euros 10000) ∧
    refusalFine true 3 (euros 10000000) (some (euros 80, euros 100)) true = .exactly (euros 6000) := by decide

/-- The same for the yearly information about others, third request: more, but without knowing the amounts the least sum is imposed.
    [L:2003:58 art. 203] «multa pecuniaria proporcional de hasta el tres por ciento de la cifra de negocios del sujeto infractor en el año natural a aquél en el que se produjo la
    infracción, con un mínimo de 15.000 euros y un máximo de 600.000 euros» «multa pecuniaria proporcional del uno, 1,5, dos, y tres por ciento del importe de la
    cifra de negocios, respectivamente» «En caso de que no se conozca el importe de las operaciones o el requerimiento no se
    refiera a magnitudes monetarias, se impondrá el mínimo establecido en los párrafos anteriores.» -/
def refusalOfInformationFine (turnover : NatCents) (amounts : Option (NatCents × NatCents)) (compliedMeanwhile : Bool) : Sum :=
  if compliedMeanwhile then .exactly (euros 6000)
  else match amounts with
    | none => .exactly (euros 15000)
    | some (asked, due) =>
        let part := within (euros 15000) (euros 600000)
        match shareStep asked due with
        | 0 => .upTo (euros 15000) (part (applyBpsFloor turnover 300))
        | 1 => .exactly (part (applyBpsFloor turnover 100))
        | 2 => .exactly (part (applyBpsFloor turnover 150))
        | 3 => .exactly (part (applyBpsFloor turnover 200))
        | _ => .exactly (part (applyBpsFloor turnover 300))

/-- Refusal by somebody under inspection: papers not shown, requests not heeded, not appearing, no entry (letters a) to d) of par. 1). `known`: amount of the operations asked about and not
    answered, `none` if unknown or not a matter of money. Turnover and base are those of the last year whose period for filing had ended. -/
inductive InspectionRefusal where
  /-- No economic activity; `incomeBase`: whole base of the personal income tax. -/
  | withoutBusiness (request : Nat) (known : Option NatCents) (incomeBase : NatCents)
  /-- Economic activity: books, registers, files, programs, entry to premises. One refusal is enough. -/
  | booksOrEntry (turnover : NatCents)
  /-- Economic activity: particular data, documents, invoices. -/
  | data (request : Nat) (known : Option NatCents) (turnover : NatCents)
  deriving DecidableEq, Repr

/-- `compliedInTime`: everything handed over before the penalty procedure ended or, if earlier, the hearing of the inspection; then half.
    [L:2003:58 art. 203] «esté siendo objeto de un procedimiento de inspección, se le sancionará de la siguiente forma» «1.º Multa pecuniaria fija de 1.000 euros» «2.º Multa pecuniaria fija de 5.000
    euros» «en multa pecuniaria proporcional de la mitad del importe de las operaciones requeridas y no contestadas, con un mínimo de 10.000 euros y un máximo de 100.000
    euros» «en multa pecuniaria proporcional del 0,5 por ciento del importe total de la base imponible del impuesto personal que grava la renta del sujeto infractor»
    «consistirá en multa pecuniaria proporcional del 2 por ciento de la cifra de negocios correspondiente al último ejercicio cuyo plazo de declaración hubiese finalizado en
    el momento de comisión de la infracción, con un mínimo de 20.000 euros y un máximo de 600.000 euros» «a) Multa pecuniaria fija de 3.000 euros» «b) Multa pecuniaria
    fija de 15.000 euros» «en multa pecuniaria proporcional de la mitad del importe de las operaciones requeridas y no contestadas, con un mínimo de 20.000 euros y un máximo
    de 600.000 euros» «la sanción será del 1 por ciento de la cifra de negocios» «si el obligado tributario diese total cumplimiento al requerimiento administrativo antes de la
    finalización del procedimiento sancionador o, si es anterior, de la finalización del trámite de audiencia del procedimiento de inspección, el importe de la sanción
    será de la mitad de las cuantías anteriormente señaladas» -/
def InspectionRefusal.fine (r : InspectionRefusal) (compliedInTime : Bool) : NatCents :=
  let full := match r with
    | .withoutBusiness request known base =>
        if request ≤ 1 then euros 1000 else if request = 2 then euros 5000
        else within (euros 10000) (euros 100000) (match known with | some a => a / 2 | none => applyBpsFloor base 50)
    | .booksOrEntry turnover => within (euros 20000) (euros 600000) (applyBpsFloor turnover 200)
    | .data request known turnover =>
        if request ≤ 1 then euros 3000 else if request = 2 then euros 15000
        else within (euros 20000) (euros 600000) (match known with | some a => a / 2 | none => applyBpsFloor turnover 100)
  if compliedInTime then full / 2 else full

/-- A small shop that does not let the inspectors see its books risks 20 000 euros at the first refusal; for one invoice not shown it is 3000. -/
theorem books_or_one_invoice :
    (InspectionRefusal.booksOrEntry (euros 90000)).fine false = euros 20000 ∧ (InspectionRefusal.booksOrEntry (euros 90000)).fine true = euros 10000 ∧
    (InspectionRefusal.data 1 none (euros 90000)).fine false = euros 3000 ∧
    (InspectionRefusal.data 3 (some (euros 50000)) (euros 90000)).fine false = euros 25000 := by decide

/-- Breaking interim measures, such as seals. [L:2003:58 art. 203] «multa pecuniaria proporcional del dos por ciento de la cifra de negocios del sujeto infractor en el año natural anterior a aquel en el
    que se produjo la infracción, con un mínimo de 3.000 euros» -/
def brokenMeasuresFine (turnoverYearBefore : NatCents) : NatCents := max (euros 3000) (applyBpsFloor turnoverYearBefore 200)

/-! ## Additional sanctions -/

/-- Years without public aid, tax benefits on request and public contracts, which can be added to a fine graded for repetition.
    [L:2003:58 art. 186] «Cuando la multa pecuniaria impuesta por infracción grave o muy grave sea de importe igual o superior a 30.000 euros y se hubiera utilizado el criterio de
    graduación de comisión repetida de infracciones tributarias, se podrán imponer, además, las siguientes sanciones accesorias» «durante un plazo de un año si la
    infracción cometida hubiera sido grave o de dos años si hubiera sido muy grave» «Cuando la multa pecuniaria impuesta por infracción muy grave sea de
    importe igual o superior a 60.000 euros» «durante un plazo de tres, cuatro o cinco años, cuando el importe de la sanción impuesta hubiera sido igual o
    superior a 60.000, 150.000 ó 300.000 euros, respectivamente» Without repetition only after a fine for false data to obtain a tax number (`falseNumberData`):
    «Cuando se imponga la sanción prevista en el artículo 202.3 de esta Ley se podrán imponer, además, las sanciones accesorias previstas en el apartado 1 de este
    artículo.» -/
def exclusionYears (g : Gravity) (fine : NatCents) (repetitionUsed falseNumberData : Bool) : Nat :=
  if !repetitionUsed then (if !falseNumberData || g == .light then 0 else if g == .grave then 1 else 2)
  else if g == .light || decide (fine < euros 30000) then 0
  else if g == .grave then 1
  else if fine < euros 60000 then 2
  else if fine < euros 150000 then 3
  else if fine < euros 300000 then 4
  else 5

theorem no_exclusion_for_first_offenders (g : Gravity) (f : NatCents) : exclusionYears g f false false = 0 := by simp [exclusionYears]

/-- But for a tax number got with false data a first offence is enough. -/
theorem except_for_false_tax_numbers : exclusionYears .veryGrave Formal.falseDataForTaxNumber.fine false true = 2 := by decide

/-! ## Several infringements -/

/-- What served to make an infringement graver cannot be punished again as one of its own; other conducts add up.
    [L:2003:58 art. 180] «Una misma acción u omisión que deba aplicarse como criterio de graduación de una infracción o como circunstancia que determine la calificación de una
    infracción como grave o muy grave no podrá ser sancionada como infracción independiente.» «La realización de varias acciones u omisiones constitutivas de
    varias infracciones posibilitará la imposición de las sanciones que procedan por todas ellas.» -/
def totalFine (main other : NatCents) (otherAggravatesMain : Bool) : NatCents := if otherAggravatesMain then main else main + other

/-! ## Time limits of the penalty procedure -/

/-- Last day on which a penalty can be imposed. [L:2003:58 art. 189] «El plazo de prescripción para imponer sanciones tributarias será de cuatro años y comenzará a contarse
    desde el momento en que se cometieron las correspondientes infracciones.» «Las acciones administrativas conducentes a la regularización de la situación
    tributaria del obligado interrumpirán el plazo de prescripción para imponer las sanciones tributarias que puedan derivarse de dicha regularización.»
    «La responsabilidad derivada de las infracciones tributarias se extinguirá por el fallecimiento del sujeto infractor» -/
def penaltyLapses (committed : Date) : Date := civilExpiry committed (.years 4)

/-- Last day to open the procedure after a check of the same person; and, once opened, to notify its end. `extraMonths`: extension of the
    inspection for papers handed in late (`TaxProcedures.lateDocuments`); `excluded`: days not counted.
    [L:2003:58 art. 209] «no podrán iniciarse respecto a la persona o entidad que hubiera sido objeto del procedimiento una vez transcurrido el plazo de seis meses desde que se
    hubiese notificado o se entendiese notificada la correspondiente liquidación o resolución»
    [L:2003:58 art. 211] «El procedimiento sancionador en materia tributaria deberá concluir en el plazo máximo de seis meses contados desde la notificación de la comunicación
    de inicio del procedimiento.» «el plazo para concluir el procedimiento sancionador se extenderá por el mismo periodo que resulte procedente de acuerdo con
    lo dispuesto en dicho apartado» -/
def openUntil (p : Place) (assessmentNotified : Date) : Date := adminExpiry p assessmentNotified (.months 6)
def finishUntil (p : Place) (opened : Date) (extraMonths excluded : Nat) : Date :=
  rollForward p.adminDay searchDays ((opened.addMonths (6 + extraMonths)).addDays excluded)

/-- [L:2003:58 art. 211] «El vencimiento del plazo establecido en el apartado 2 de este artículo sin que se haya notificado resolución expresa producirá la caducidad del
    procedimiento.» «Dicha caducidad impedirá la iniciación de un nuevo procedimiento sancionador.» A tax check that lapsed can be begun again
    (`TaxProcedures.Procedure.silence`), a penalty procedure cannot. If the offender accepted the proposal after an inspection, silence for a month makes it a decision:
    «se entenderá dictada y notificada la resolución por el órgano competente para imponer la sanción, de acuerdo con dicha propuesta, por el transcurso del
    plazo de un mes a contar desde la fecha en que dicha conformidad se manifestó, sin necesidad de nueva notificación expresa al efecto, salvo que en dicho
    plazo el órgano competente para imponer la sanción notifique al interesado acuerdo» -/
def penaltyPossible (p : Place) (assessmentNotified opened finished : Date) (extraMonths excluded : Nat) : Bool :=
  decide (opened ≤ openUntil p assessmentNotified) && decide (finished ≤ finishUntil p opened extraMonths excluded)

/-- Assessment notified on 10 February 2026: the procedure can open until 10 August, and if it opens then must end by 10 February 2027. -/
theorem two_half_years :
    openUntil .plain ⟨2026, 2, 10⟩ = ⟨2026, 8, 10⟩ ∧ finishUntil .plain ⟨2026, 8, 10⟩ 0 0 = ⟨2027, 2, 10⟩ ∧
    penaltyPossible .plain ⟨2026, 2, 10⟩ ⟨2026, 8, 11⟩ ⟨2026, 9, 1⟩ 0 0 = false ∧
    penaltyPossible .plain ⟨2026, 2, 10⟩ ⟨2026, 8, 10⟩ ⟨2027, 2, 11⟩ 0 0 = false := by decide

/-- An administrative appeal suspends a penalty without security, and stops interest until the period of payment after the decision has passed.
    [L:2003:58 art. 212] «a) La ejecución de las sanciones quedará automáticamente suspendida en periodo voluntario sin necesidad de aportar garantías hasta que sean firmes en
    vía administrativa. b) No se exigirán intereses de demora por el tiempo que transcurra hasta la finalización del plazo de pago en periodo voluntario abierto
    por la notificación de la resolución que ponga fin a la vía administrativa, exigiéndose intereses de demora a partir del día siguiente a la finalización de
    dicho plazo.» Not for the liability of art. 42.2: «Tampoco se suspenderán con arreglo a este precepto las responsabilidades por el pago de deudas
    previstas en el artículo 42.2 de esta Ley.» -/
def penaltyInterestFrom (p : Place) (appealedInTime liableUnder42_2 : Bool) (finalDecisionNotified firstDeadline : Date) : Date :=
  if appealedInTime && !liableUnder42_2 then (GeneralTax.voluntaryDeadline p finalDecisionNotified).addDays 1 else firstDeadline.addDays 1

end SpanishLaw.Tax.TaxPenalties
