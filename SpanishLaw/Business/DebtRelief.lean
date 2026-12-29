import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Discharge of the unpaid debts of a natural person

*Exoneración del pasivo insatisfecho*: who is a debtor in good faith, which debts stay, the caps for taxes and social security, the payment plan and its length, revocation, and how soon it can be asked for again.

COVERS RDLEG:2020:1 486-502, da-1
LEFT OUT RDLEG:2020:1 486: which ends of the proceedings open the way with liquidation
LEFT OUT RDLEG:2020:1 487: suspension of the decision while a classification is not final
LEFT OUT RDLEG:2020:1 492-bis: new schedule of the instalments of a secured debt
LEFT OUT RDLEG:2020:1 493-bis, 498, 498-ter: procedure and effects in time of the provisional decision
LEFT OUT RDLEG:2020:1 494, 499, 502: recourse of a third person who paid, forum, procedure
LEFT OUT RDLEG:2020:1 496, 496-bis: contents of the plan, interest in the plan
-/

namespace SpanishLaw.Business.DebtRelief

open SpanishLaw.Core

/-! ## Who -/

/-- Something that bars the discharge if it happened within ten years, unless what is owed for it is paid. -/
structure Stain where
  on : Date
  /-- What was owed for it (and in a criminal case also the criminal liability) was extinguished by the day of the application. -/
  settled : Bool

def Stain.bars (s : Stain) (asked : Date) : Bool := decide (asked ≤ (Span.years 10).lastDay s.on) && !s.settled

/-- How the insolvency was classified. -/
inductive Classification where
  | notCulpable
  /-- Culpable only because the debtor asked for it too late. -/
  | culpableOnlyForDelay
  | culpable
  deriving DecidableEq, Repr

structure Applicant where
  naturalPerson : Bool
  /-- Final prison sentence for a crime against property, the economic order, for forgery, against the treasury, social security or workers, if the crime can be punished with three years or more. -/
  conviction : Option Stain
  /-- Final sanction for a very serious tax, social security or labour infringement, or final decision that makes him liable for the tax debt of another. -/
  verySerious : Option Stain
  /-- Amount of sanctions for serious infringements that is not paid in full. -/
  seriousUnpaid : NatCents
  classification : Classification
  /-- Found liable in the culpable insolvency of another. -/
  affectedInAnother : Option Stain
  cooperated : Bool
  /-- False or misleading information, or reckless or negligent behaviour when he took on debts or in paying them. -/
  recklessOrFalse : Finding

/-- The cap for tax debts, from which art. 487 takes the limit for sanctions. -/
def taxCap : NatCents := euros 10000

/-- Whether the debtor can have the discharge; `none`: the judge must still assess something.
    [RDLEG:2020:1 art. 486] «El deudor persona natural, sea o no empresario, podrá solicitar la exoneración del pasivo insatisfecho en los términos y condiciones establecidos en esta ley, siempre que sea deudor de buena fe»
    [RDLEG:2020:1 art. 487] «Cuando, en los diez años anteriores a la solicitud de la exoneración, hubiera sido condenado en sentencia firme a penas privativas de libertad, aun suspendidas o sustituidas, por delitos contra el patrimonio y contra el orden socioeconómico, de falsedad documental, contra
    la Hacienda Pública y la Seguridad Social o contra los derechos de los trabajadores, todos ellos siempre que la pena máxima señalada al delito sea igual o superior a tres años, salvo que en la fecha de presentación de la solicitud de exoneración se hubiera extinguido la responsabilidad criminal y se
    hubiesen satisfecho las responsabilidades pecuniarias derivadas del delito.» «sancionado por resolución administrativa firme por infracciones tributarias muy graves, de seguridad social o del orden social, o cuando en el mismo plazo se hubiera dictado acuerdo firme de derivación de responsabilidad,
    salvo que en la fecha de presentación de la solicitud de exoneración hubiera satisfecho íntegramente su responsabilidad.» «sancionados por un importe que exceda del cincuenta por ciento de la cuantía susceptible de exoneración por la Agencia Estatal de Administración Tributaria a la que se refiere
    el artículo 489.1.5.º, salvo que en la fecha de presentación de la solicitud de exoneración hubieran satisfecho íntegramente su responsabilidad.» «Cuando el concurso haya sido declarado culpable. No obstante, si el concurso hubiera sido declarado culpable exclusivamente por haber incumplido el deudor el
    deber de solicitar oportunamente la declaración de concurso, el juez podrá atender a las circunstancias en que se hubiera producido el retraso.» «haya sido declarado persona afectada en la sentencia de calificación del concurso de un tercero calificado como culpable, salvo que en la fecha de presentación
    de la solicitud de exoneración hubiera satisfecho íntegramente su responsabilidad.» «Cuando haya incumplido los deberes de colaboración y de información» «Cuando haya proporcionado información falsa o engañosa o se haya comportado de forma temeraria o negligente al tiempo de contraer endeudamiento o de
    evacuar sus obligaciones»
    Reading adopted: the limit for serious infringements is half of the general cap of 10 000 euros. -/
def Applicant.entitled (a : Applicant) (asked : Date) (delayExcused : Finding) : Option Bool :=
  let hit (s : Option Stain) : Bool := match s with | none => false | some x => x.bars asked
  if !a.naturalPerson || hit a.conviction || hit a.verySerious || hit a.affectedInAnother || decide (taxCap / 2 < a.seriousUnpaid) ||
      !a.cooperated || a.classification == .culpable || a.recklessOrFalse == .established then some false
  else if a.classification == .culpableOnlyForDelay && delayExcused != .established then delayExcused.decide true false
  else a.recklessOrFalse.decide false true

/-- Companies never get it. -/
theorem no_discharge_for_companies (a : Applicant) (d : Date) (f : Finding) (h : a.naturalPerson = false) : a.entitled d f = some false := by
  simp [Applicant.entitled, h]

/-! ## Again -/

inductive Earlier where
  /-- Day of the definitive discharge after a payment plan. -/
  | byPlan (definitive : Date)
  /-- Day of the decision after liquidation. -/
  | byLiquidation (decided : Date)
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 488] «tras una exoneración mediante plan de pagos será preciso que hayan transcurrido, al menos, dos años desde la exoneración definitiva.» «tras una exoneración con liquidación de la masa activa será preciso que hayan transcurrido, al menos, cinco años desde la resolución que hubiera
    concedido la exoneración.» «Las nuevas solicitudes de exoneración del pasivo insatisfecho no alcanzarán en ningún caso al crédito público.» -/
def mayAskAgain (e : Earlier) (asked : Date) : Bool :=
  match e with
  | .byPlan d => decide ((Span.years 2).lastDay d < asked)
  | .byLiquidation d => decide ((Span.years 5).lastDay d < asked)

/-- A plan of three years and the wait of two come to the same five years as a liquidation decided on the day on which the plan began; a plan of five years to seven. -/
theorem waits_compared :
    mayAskAgain (.byPlan ⟨2029, 3, 10⟩) ⟨2031, 3, 11⟩ = true ∧ mayAskAgain (.byLiquidation ⟨2026, 3, 10⟩) ⟨2031, 3, 11⟩ = true ∧
    mayAskAgain (.byLiquidation ⟨2026, 3, 10⟩) ⟨2031, 3, 10⟩ = false ∧ mayAskAgain (.byPlan ⟨2031, 3, 10⟩) ⟨2033, 3, 10⟩ = false := by decide

/-! ## Which debts -/

inductive Debt where
  /-- Damages outside contract for death or injury, accidents at work and occupational diseases. -/
  | personalInjury
  | fromCrime
  | maintenance
  /-- Wages: the part for the last sixty days worked before the declaration, up to three times the minimum wage, or accrued in the proceedings; not paid by the wage guarantee fund. -/
  | protectedWages
  /-- Public-law debt collected by the national tax agency (or a tax office of the Basque Country or Navarre). -/
  | nationalTax
  | socialSecurity
  /-- Any other public-law debt: municipality, region, other bodies. -/
  | otherPublic
  /-- Fines in criminal proceedings. -/
  | criminalFine
  /-- Administrative sanctions for very serious infringements, whoever collects them, also the tax agency or social security. -/
  | verySeriousSanction
  /-- Costs of the application for the discharge. -/
  | costsOfDischarge
  /-- The part covered by a security *in rem*, within the limit of the special privilege (`CreditorsRanking.ceiling`). -/
  | secured
  /-- Loans, credit cards, suppliers, rent, sureties, the unsecured rest of a mortgage. -/
  | ordinary
  deriving DecidableEq, Repr

/-- What a public debt of this kind loses. [RDLEG:2020:1 art. 489] «Las deudas por créditos de Derecho público. No obstante, las deudas para cuya gestión recaudatoria resulte competente la Agencia Estatal de Administración Tributaria podrán exonerarse hasta el importe máximo de diez mil euros por deudor; para
    los primeros cinco mil euros de deuda la exoneración será integra, y a partir de esta cifra la exoneración alcanzará el cincuenta por ciento de la deuda hasta el máximo indicado. Asimismo, las deudas por créditos en seguridad social podrán exonerarse por el mismo importe y en las mismas condiciones.»
    «únicamente en la primera exoneración del pasivo insatisfecho, no siendo exonerable importe alguno en las sucesivas exoneraciones que pudiera obtener el mismo deudor.» Among several debts of the kind: «se aplicará en orden inverso al de prelación legalmente establecido en esta ley y, dentro de cada clase, en función de su antigüedad.»
    [RDLEG:2020:1 art. da-1] The debts with the national and the regional tax offices share one cap: «será común para todas las deudas por créditos de derecho público que un deudor mantenga en el mismo procedimiento con las Haciendas referidas en el párrafo anterior.» -/
def publicRelief (debt : NatCents) (first : Bool) : NatCents :=
  if !first then 0
  else if debt ≤ euros 5000 then debt
  else min taxCap (euros 5000 + (debt - euros 5000) / 2)

/-- What is discharged of a debt. [RDLEG:2020:1 art. 489] «La exoneración del pasivo insatisfecho se extenderá a la totalidad de las deudas insatisfechas, salvo las siguientes: 1.º Las deudas por responsabilidad civil extracontractual, por muerte o daños personales, así como por indemnizaciones derivadas de
    accidente de trabajo y enfermedad profesional, cualquiera que sea la fecha de la resolución que los declare. 2.º Las deudas por responsabilidad civil derivada de delito. 3.º Las deudas por alimentos. 4.º Las deudas por salarios correspondientes a los últimos sesenta días de trabajo efectivo realizado
    antes de la declaración de concurso en cuantía que no supere el triple del salario mínimo interprofesional, así como los que se hubieran devengado durante el procedimiento, siempre que su pago no hubiera sido asumido por el Fondo de Garantía Salarial.» «Las deudas por multas a que hubiera sido condenado
    el deudor en procesos penales y por sanciones administrativas muy graves. 7.º Las deudas por costas y gastos judiciales derivados de la tramitación de la solicitud de exoneración. 8.º Las deudas con garantía real, sean por principal, intereses o cualquier otro concepto debido, dentro del límite del
    privilegio especial, calculado conforme a lo establecido en esta ley.»
    The judge can keep an ordinary debt alive «cuando sea necesario para evitar la insolvencia del acreedor afectado»: `creditorWouldFail` means that he so decided for the whole of it. Amounts for taxes and for social security are the sum of the debts of that kind. -/
def Debt.discharged (d : Debt) (amount : NatCents) (first creditorWouldFail : Bool) : NatCents :=
  match d with
  | .nationalTax | .socialSecurity => publicRelief amount first
  | .ordinary => if creditorWouldFail then 0 else amount
  | _ => 0

theorem never_more_than_owed (d : Debt) (x : NatCents) (f c : Bool) : d.discharged x f c ≤ x := by
  have h : publicRelief x f ≤ x := by
    unfold publicRelief euros taxCap euros NatCents at *
    split
    · omega
    · split <;> omega
  cases d <;> simp only [Debt.discharged] <;> first | exact h | (split <;> simp) | exact Nat.zero_le _

/-- The full cap of 10 000 euros is reached with a debt of 15 000 euros; a higher debt gains nothing more. -/
theorem cap_reached_at_15000 (x : NatCents) (h : euros 15000 ≤ x) : publicRelief x true = euros 10000 := by
  unfold publicRelief taxCap euros NatCents at *
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> omega

theorem publicRelief_mono (x y : NatCents) (h : x ≤ y) : publicRelief x true ≤ publicRelief y true := by
  unfold publicRelief taxCap euros NatCents at *
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> split <;> omega

/-- 8 000 euros of taxes lose 6 500; 30 000 lose 10 000, and the same again for social security. -/
example : Debt.discharged .nationalTax (euros 8000) true false = euros 6500 ∧ Debt.discharged .nationalTax (euros 30000) true false = euros 10000 ∧
    Debt.discharged .socialSecurity (euros 30000) true false = euros 10000 ∧ Debt.discharged .nationalTax (euros 8000) false false = 0 := by decide

/-- FINDING: number 6 keeps only the *very serious* administrative sanctions alive, as if lesser ones could be discharged; but number 5 keeps every public-law debt alive that is not collected by the tax agency or social security. A fine of the municipality for illegal parking therefore stays in full, while a tax
    debt of 5 000 euros is wiped out. This rests on reading such a fine as a debt of public law. -/
theorem small_municipal_fine_stays :
    Debt.discharged .otherPublic (euros 200) true false = 0 ∧ Debt.discharged .nationalTax (euros 5000) true false = euros 5000 := by decide

/-- A very serious sanction does not shrink because the tax agency collects it: 3 000 euros of tax go, a sanction of 3 000 euros stays. -/
theorem sanction_stays : Debt.discharged .verySeriousSanction (euros 3000) true false = 0 ∧ Debt.discharged .nationalTax (euros 3000) true false = euros 3000 := by decide

/-! ## Effects on others -/

inductive Liable where
  /-- Joint debtor, surety, guarantor, insurer, owner of a thing mortgaged for the debt. -/
  | coLiable
  /-- Spouse, for debts of a matrimonial community not yet liquidated that he or both spouses contracted. For community debts that the insolvent spouse contracted alone art. 491 says nothing. -/
  | spouse
  | debtor
  deriving DecidableEq, Repr

/-- Whether a creditor can still claim a discharged debt from this person. [RDLEG:2020:1 art. 490] «no podrán ejercer ningún tipo de acción frente el deudor para su cobro, salvo la de solicitar la revocación de la exoneración.»
    [RDLEG:2020:1 art. 491] «no se extenderá a aquel, en tanto no haya obtenido él mismo el beneficio de la exoneración del pasivo insatisfecho.»
    [RDLEG:2020:1 art. 492] «La exoneración no afectará a los derechos de los acreedores frente a los obligados solidariamente con el deudor y frente a sus fiadores, avalistas, aseguradores, hipotecante no deudor o quienes, por disposición legal o contractual, tengan obligación de satisfacer todo o parte de la
    deuda exonerada, quienes no podrán invocar la exoneración del pasivo insatisfecho obtenido por el deudor.» «Los créditos por acciones de repetición o regreso quedarán afectados por la exoneración» -/
def stillLiable (l : Liable) (ownDischarge : Bool) : Bool :=
  match l with
  | .debtor => false
  | .coLiable => true
  | .spouse => !ownDischarge

/-- What revives by itself when a security is sold. [RDLEG:2020:1 art. 492-bis] «Cuando se haya ejecutado la garantía real antes de la aprobación provisional del plan o antes de la exoneración en caso de liquidación, solo se exonerará la deuda remanente.» «quedará revocada por ministerio de la ley si, ejecutada la
    garantía, el producto de la ejecución fuese suficiente para satisfacer, en todo o en parte, deuda provisional o definitivamente exonerada.» -/
def revivedBySale (proceeds securedPart dischargedPart : NatCents) : NatCents := min dischargedPart (proceeds - securedPart)

/-- [RDLEG:2020:1 art. 492-ter] «para que comuniquen la exoneración a los sistemas de información crediticia a los que previamente hubieran informado del impago o mora de deuda exonerada para la debida actualización de sus registros.» -/
def creditorMustUpdateBureau (reportedBefore dischargeDefinitive : Bool) : Bool := reportedBefore && dischargeDefinitive

/-! ## The payment plan -/

/-- Length of the plan in years, from the approval by the court. [RDLEG:2020:1 art. 497] «La duración del plan de pagos será, con carácter general, de tres años.» «La duración del plan de pagos será de cinco años en los siguientes casos: 1.º Cuando no se realice la vivienda habitual del deudor y, cuando corresponda, de su
    familia. 2.º Cuando el importe de los pagos dependa exclusiva o fundamentalmente de la evolución de la renta y recursos disponibles del deudor.» «comenzará a correr desde la fecha de la aprobación judicial.» -/
def planYears (homeKept paymentsFollowIncome : Bool) : Nat := if homeKept || paymentsFollowIncome then 5 else 3

/-- Whether the application for a plan is in time. [RDLEG:2020:1 art. 495] «podrá presentarse en cualquier momento antes de que el juez acuerde la liquidación de la masa activa.» The debtor must accept the entry in the public register and add three years of income tax returns, also of the persons of his family unit. -/
def planAskedInTime (asked : Date) (liquidationOrdered : Option Date) : Bool :=
  match liquidationOrdered with
  | none => true
  | some l => decide (asked < l)

/-- Without assets: `timeRunsFrom` is the end of the creditors' time to ask for an administrator, or the day of the report of the administrator whom they had appointed, if he sees no reason to go on.
    After a liquidation, or if the assets run out later, the application must come in the time for opposing the end of the insolvency instead. [RDLEG:2020:1 art. 501] «dentro de los diez días siguientes a contar bien desde el vencimiento del plazo para que los acreedores legitimados puedan solicitar el nombramiento de administrador concursal sin que lo hubieran hecho, bien desde la emisión del informe por el administrador concursal nombrado» «dentro del plazo de audiencia concedido a las partes para formular oposición a la solicitud de conclusión del concurso.» Working days of the court. -/
def askAfterEmptyInsolvencyBy (p : Place) (timeRunsFrom : Date) : Date := courtDaysExpiry p false timeRunsFrom 10

/-- A proposed plan as the court sees it when a creditor challenges it. -/
structure Challenge where
  /-- What this creditor gets by the plan and would get in a liquidation. -/
  byPlan : NatCents
  inLiquidation : NatCents
  /-- All assets that are needed neither for the business nor as a home are sold for the debts. -/
  sellsUnneededAssets : Bool
  /-- Claims of the creditors who challenge, claims of those who oppose the plan, and all claims that can be discharged. -/
  challengers : NatCents
  opposed : NatCents
  dischargeable : NatCents
  /-- The judge imposes the plan in view of the circumstances. -/
  imposed : Bool
  /-- All foreseeable income above the part free from attachment, the new obligations and the debts that stay goes to the creditors. -/
  givesAllIncome : Bool
  requirementsMet : Bool

/-- [RDLEG:2020:1 art. 498-bis] «Dentro de los diez días siguientes, cualquier acreedor afectado por la exoneración podrá impugnarla, y el juez no la concederá, en cualquiera de siguientes casos: 1.º Cuando el plan de pagos no le garantizara al menos el pago de la parte de sus créditos que habría de satisfacerse en la
    liquidación concursal.» «siempre que los acreedores impugnantes representen al menos el cuarenta por ciento del pasivo total de carácter exonerable.» «Cuando se constatara la oposición al plan de pagos por parte de acreedores que representen más del ochenta por ciento de la deuda exonerable afectada por el
    plan de pagos, salvo que el juez, atendiendo a las particulares circunstancias del caso, lo imponga.» «Cuando el plan no destinara a la satisfacción de la deuda exonerable la totalidad de las rentas y recursos previsibles del deudor que excedan del mínimo legalmente inembargable» «Cuando no concurran los
    presupuestos y requisitos legales para la exoneración.» -/
def Challenge.succeeds (c : Challenge) : Bool :=
  decide (c.byPlan < c.inLiquidation) || (!c.sellsUnneededAssets && decide (2 * c.dischargeable ≤ 5 * c.challengers)) ||
    (decide (4 * c.dischargeable < 5 * c.opposed) && !c.imposed) || !c.givesAllIncome || !c.requirementsMet

/-- The creditors have no vote: a plan can stand with up to four fifths of the debt against it, and with more if the judge imposes it. -/
theorem majority_cannot_stop_plan :
    (Challenge.mk 100 100 true 100 79 100 false true true).succeeds = false ∧ (Challenge.mk 100 100 true 100 81 100 false true true).succeeds = true ∧
    (Challenge.mk 100 100 true 100 100 100 true true true).succeeds = false := by decide

/-- The plan can be changed once, at the request of the debtor or of a creditor concerned. [RDLEG:2020:1 art. 499-bis] «No podrá aprobarse más de una modificación del plan de pagos conforme a lo previsto en este artículo.» -/
def mayModify (changesSoFar : Nat) (significantChange : Bool) : Bool := significantChange && decide (changesSoFar = 0)

/-- Definitive discharge at the end. [RDLEG:2020:1 art. 500] «Transcurrido el plazo fijado para el cumplimiento del plan de pagos sin que se haya revocado la exoneración, el juez del concurso dictará auto concediendo la exoneración definitiva del pasivo insatisfecho.» «cuando el incumplimiento del plan de pagos resultara de
    accidente o enfermedad, u otros acontecimientos graves e imprevisibles, que afecten al deudor o a quienes con él convivan, siempre que el deudor hubiera en todo caso cumplido las limitaciones o prohibiciones a las facultades de disposición o administración, así como las medidas de cesión en pago»
    [RDLEG:2020:1 art. 500-bis] Otherwise he can turn to the other way: «el deudor podrá igualmente solicitar la exoneración del pasivo insatisfecho con liquidación de la masa activa.» -/
def definitive (termOver revoked fulfilled misfortune restrictionsKept judgeGrants : Bool) : Bool :=
  termOver && !revoked && (fulfilled || (misfortune && restrictionsKept && judgeGrants))

/-! ## Revocation -/

inductive Ground where
  /-- Assets, rights or income were hidden. -/
  | concealment
  /-- An inheritance, legacy, gift or win in a game of chance within three years, with which he can pay something. `canPay` is how much of the discharged claims. -/
  | windfall (canPay : NatCents)
  /-- Criminal or administrative proceedings pending at the application ended against him within three years. -/
  | conviction
  /-- He did not fulfil the payment plan; or, if its payments follow his income, it shows at the end of the term that he did not give all the income and means above what he needed. -/
  | planBroken
  deriving DecidableEq, Repr

/-- What revives, asked on `asked`, for a discharge (or provisional discharge) of `since`. `planPending`: there is a payment plan and the discharge is still provisional.
    [RDLEG:2020:1 art. 493] «Si se acreditara que el deudor ha ocultado la existencia de bienes, derechos o ingresos.» «mejorase sustancialmente la situación económica del deudor por causa de herencia, legado o donación, o por juego de suerte, envite o azar, de manera que pudiera pagar la totalidad o al menos una parte de los
    créditos exonerados. En caso de que la posibilidad de pago fuera parcial, la revocación de la exoneración solo afectará a esa parte.» «La revocación no podrá ser solicitada una vez transcurridos tres años a contar desde la exoneración con liquidación de la masa activa, o desde la exoneración provisional en caso de plan de
    pagos.»
    [RDLEG:2020:1 art. 493-ter] In the first and third case the insolvency is reopened; in the second «Los acreedores recuperarán sus acciones frente al deudor»
    [RDLEG:2020:1 art. 499-ter] «la revocación de la concesión provisional de la exoneración del pasivo insatisfecho si el deudor incumpliere el plan de pagos.» «No obstante, los actos realizados en ejecución del plan de pagos producirán plenos efectos, salvo que se probare la existencia de fraude» «si, al término del plazo del plan de pagos, se evidenciase que el deudor no hubiera destinado a la satisfacción de la deuda exonerable la totalidad de las rentas y recursos efectivos»
    Wages and business profits are no windfall. -/
def revived (g : Ground) (since asked : Date) (planPending : Bool) (dischargedSum : NatCents) : NatCents :=
  let inThreeYears := decide (asked ≤ (Span.years 3).lastDay since)
  match g with
  | .concealment | .conviction => if inThreeYears then dischargedSum else 0
  | .windfall p => if inThreeYears then min p dischargedSum else 0
  | .planBroken => if planPending then dischargedSum else 0

theorem windfall_takes_no_more (p s : NatCents) (a b : Date) (e : Bool) : revived (.windfall p) a b e s ≤ p := by
  simp only [revived, NatCents] at *; split <;> omega

/-- FINDING: the three years for a revocation run from the *provisional* discharge also when the plan lasts five. Hidden assets that come to light in the fourth year are no ground for revocation any more, though the discharge is not yet definitive; only a breach of the plan itself still is. -/
theorem concealment_time_ends_before_plan :
    planYears true false = 5 ∧ revived .concealment ⟨2026, 2, 1⟩ ⟨2029, 2, 2⟩ true (euros 50000) = 0 ∧
    revived .planBroken ⟨2026, 2, 1⟩ ⟨2029, 2, 2⟩ true (euros 50000) = euros 50000 := by decide

end SpanishLaw.Business.DebtRelief
