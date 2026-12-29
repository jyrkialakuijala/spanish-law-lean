import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Annual accounts, auditor, legal reserve, dividends, deposit

COVERS RDLEG:2010:1 253-284
LEFT OUT RDLEG:2010:1 254, 255, 256, 259, 260, 261: documents and contents of the accounts and of the *memoria*
LEFT OUT RDLEG:2010:1 262: contents of the management report and statement of non-financial information
LEFT OUT RDLEG:2010:1 266, 267, 268, 269, 271: procedure of revocation, pay, object, report and liability of the auditor
LEFT OUT RDLEG:2010:1 280, 281, 284: control by the registrar, publicity, publication
-/

namespace SpanishLaw.Business.AnnualAccounts

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Calendar -/

/-- Last day for drawing up the accounts. [RDLEG:2010:1 art. 253] «Los administradores de la sociedad están obligados a formular, en el plazo máximo de tres meses contados a partir del cierre del ejercicio social, las cuentas anuales, el informe de gestión» «deberán ser firmados por todos los administradores. Si faltare la firma de alguno de ellos se señalará en cada uno de los documentos en que
    falte, con expresa indicación de la causa.» -/
def drawUpBy (yearEnd : Date) : Date := civilExpiry yearEnd (.months 3)

/-- [RDLEG:2010:1 art. 270] «El auditor de cuentas dispondrá como mínimo de un plazo de un mes, a partir del momento en que le fueren entregadas las cuentas firmadas por los administradores, para presentar su informe.» -/
def auditorHasUntil (accountsReceived : Date) : Date := civilExpiry accountsReceived (.months 1)

/-- [RDLEG:2010:1 art. 279] «Dentro del mes siguiente a la aprobación de las cuentas anuales, los administradores de la sociedad presentarán, para su depósito en el Registro Mercantil del domicilio social» -/
def depositBy (approved : Date) : Date := civilExpiry approved (.months 1)

/-- For the year 2025: accounts by 31 March, meeting by 30 June, deposit by 30 July 2026. -/
theorem calendar_example : drawUpBy ⟨2025, 12, 31⟩ = ⟨2026, 3, 31⟩ ∧ depositBy ⟨2026, 6, 30⟩ = ⟨2026, 7, 30⟩ := by decide

/-- [RDLEG:2010:1 art. 272] «Las cuentas anuales se aprobarán por la junta general.» «A partir de la convocatoria de la junta general, cualquier socio podrá obtener de la sociedad, de forma inmediata y gratuita, los documentos que han de ser sometidos a la aprobación de la misma» «Salvo disposición contraria de los estatutos, durante ese mismo plazo, el socio o socios de la sociedad de responsabilidad
    limitada que representen al menos el cinco por ciento del capital podrán examinar en el domicilio social, por sí o en unión de experto contable, los documentos que sirvan de soporte y de antecedente de las cuentas anuales.» -/
def mayGetDocuments (meetingCalled : Bool) : Bool := meetingCalled
def mayExamineVouchers (k : Kind) (held capital : NatCents) (statutesExclude meetingCalled : Bool) : Bool :=
  decide (k = .limited) && decide (capital ≤ 20 * held) && !statutesExclude && meetingCalled

/-! ## Size: abbreviated accounts and audit -/

/-- Size of a company in a financial year. -/
structure Size where
  assets : NatCents
  turnover : NatCents
  /-- Average number of workers. -/
  workers : Nat
  deriving DecidableEq, Repr

/-- Greatest size for a privilege. -/
structure Limits where
  assets : NatCents
  turnover : NatCents
  workers : Nat

/-- [RDLEG:2010:1 art. 257] «a) Que el total de las partidas del activo no supere los cuatro millones de euros. b) Que el importe neto de su cifra anual de negocios no supere los ocho millones de euros. c) Que el número medio de trabajadores empleados durante el ejercicio no sea superior a cincuenta.» -/
def abbreviatedBalance : Limits := ⟨euros 4000000, euros 8000000, 50⟩
/-- [RDLEG:2010:1 art. 258] «a) Que el total de las partidas de activo no supere los once millones cuatrocientos mil euros. b) Que el importe neto de su cifra anual de negocios no supere los veintidós millones ochocientos mil euros. c) Que el número medio de trabajadores empleados durante el ejercicio no sea superior a doscientos cincuenta.» -/
def abbreviatedProfitAndLoss : Limits := ⟨euros 11400000, euros 22800000, 250⟩
/-- [RDLEG:2010:1 art. 263] «Las cuentas anuales y, en su caso, el informe de gestión deberán ser revisados por auditor de cuentas.» «Se exceptúa de esta obligación a las sociedades que durante dos ejercicios consecutivos reúnan, a la fecha de cierre de cada uno de ellos, al menos dos de las circunstancias siguientes: a) Que el total de las partidas del activo no supere los dos millones ochocientos cincuenta
    mil euros. b) Que el importe neto de su cifra anual de negocios no supere los cinco millones setecientos mil euros. c) Que el número medio de trabajadores empleados durante el ejercicio no sea superior a cincuenta.» Other laws may ask for an audit whatever the size; not modelled. -/
def noAudit : Limits := ⟨euros 2850000, euros 5700000, 50⟩

/-- At least two of the three circumstances. -/
def Size.within (s : Size) (l : Limits) : Bool :=
  let a := decide (s.assets ≤ l.assets)
  let b := decide (s.turnover ≤ l.turnover)
  let c := decide (s.workers ≤ l.workers)
  (a && b) || (a && c) || (b && c)

theorem within_mono (s : Size) (l m : Limits) (ha : l.assets ≤ m.assets) (hb : l.turnover ≤ m.turnover) (hc : l.workers ≤ m.workers) (h : s.within l = true) :
    s.within m = true := by
  unfold Size.within NatCents at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Without audit there is always an abbreviated balance, and with it an abbreviated profit and loss account; not the other way round. -/
theorem privileges_nested (s : Size) :
    (s.within noAudit = true → s.within abbreviatedBalance = true) ∧ (s.within abbreviatedBalance = true → s.within abbreviatedProfitAndLoss = true) :=
  ⟨within_mono s _ _ (by decide) (by decide) (by decide), within_mono s _ _ (by decide) (by decide) (by decide)⟩

theorem audited_with_abbreviated_balance :
    (Size.mk (euros 3000000) (euros 6000000) 20).within abbreviatedBalance = true ∧ (Size.mk (euros 3000000) (euros 6000000) 20).within noAudit = false := by decide

/-- Whether the privilege is there after the years given: all since the formation, the oldest first. [RDLEG:2010:1 art. 263] «durante dos ejercicios consecutivos reúnan, a la fecha de cierre de cada uno de ellos, al menos dos de las circunstancias siguientes» «Las sociedades perderán esta facultad si dejan de reunir, durante dos ejercicios consecutivos, dos de las circunstancias a que se refiere el párrafo anterior.» «En el primer ejercicio
    social desde su constitución, transformación o fusión, las sociedades quedan exceptuadas de la obligación de auditarse si reúnen, al cierre de dicho ejercicio, al menos dos de las tres circunstancias» The rules of arts. 257 and 258 are the same. -/
def privilegeFrom (l : Limits) : Bool → Bool → List Size → Bool
  | right, _, [] => right
  | right, lastOk, y :: ys =>
      let ok := y.within l
      privilegeFrom l (if ok && lastOk then true else if !ok && !lastOk then false else right) ok ys

def privilege (l : Limits) (years : List Size) : Bool :=
  match years with
  | [] => false
  | y :: ys => privilegeFrom l (y.within l) (y.within l) ys

/-- A year in which the size is left does not count unless the next is like it. -/
theorem one_year_changes_nothing (l : Limits) (a b : Size) (ha : a.within l = true) (hb : b.within l = false) :
    privilege l [a, b] = true ∧ privilege l [a, b, a] = true ∧ privilege l [a, b, b] = false ∧ privilege l [b, a] = false ∧ privilege l [b, a, a] = true := by
  simp [privilege, privilegeFrom, ha, hb]

/-! ## Auditor -/

/-- Whether the meeting appointed in time and for an allowed term, in years. [RDLEG:2010:1 art. 264] «será nombrada por la junta general antes de que finalice el ejercicio a auditar, por un período de tiempo inicial, que no podrá ser inferior a tres años ni superior a nueve, a contar desde la fecha en que se inicie el primer ejercicio a auditar, sin perjuicio de lo dispuesto en la normativa reguladora de la actividad de
    auditoría de cuentas respecto a la posibilidad de prórroga» -/
def appointmentValid (resolved yearEnd : Date) (years : Nat) : Bool := decide (resolved ≤ yearEnd) && decide (3 ≤ years) && decide (years ≤ 9)

/-- [RDLEG:2010:1 art. 264] «La junta general no podrá revocar al auditor antes de que finalice el periodo inicial para el que fue nombrado, o antes de que finalice cada uno de los trabajos para los que fue contratado una vez finalizado el periodo inicial, a no ser que medie justa causa.» «Cualquier cláusula contractual que limite el nombramiento de determinadas categorías o listas de auditores legales o sociedades de
    auditoría, será nula de pleno derecho.» -/
def mayRevoke (withinPeriodOrWork : Bool) (justCause : Finding) : Option Bool := if withinPeriodOrWork then justCause.decide true false else some true
def clauseLimitingChoiceValid : Bool := false

/-- Who asks the registrar for an auditor. -/
inductive AuditorApplicant where
  | director
  | member (held : NatCents)
  /-- S.A. only. [RDLEG:2010:1 art. 265] «En las sociedades anónimas, la solicitud podrá ser realizada también por el comisario del sindicato de obligacionistas.» -/
  | bondholdersCommissioner
  deriving DecidableEq, Repr

/-- Whether he may ask. `noAuditor`: none was appointed before the end of the year, or the one appointed does not accept or cannot act. [RDLEG:2010:1 art. 265] «los administradores y cualquier socio podrán solicitar del registrador mercantil del domicilio social la designación» «En las sociedades que no estén obligadas a someter las cuentas anuales a verificación por un auditor, los socios que representen, al menos, el cinco por ciento del capital social podrán solicitar del registrador mercantil del domicilio social
    que, con cargo a la sociedad, nombre un auditor de cuentas para que efectúe la revisión de las cuentas anuales de un determinado ejercicio siempre que no hubieran transcurrido tres meses a contar desde la fecha de cierre de dicho ejercicio.» -/
def mayAskForAuditor (k : Kind) (auditDuty noAuditor : Bool) (a : AuditorApplicant) (capital : NatCents) (yearEnd asked : Date) : Bool :=
  match a with
  | .director => auditDuty && noAuditor
  | .bondholdersCommissioner => decide (k = .stock) && auditDuty && noAuditor
  | .member held => if auditDuty then noAuditor && decide (0 < held) else decide (capital ≤ 20 * held) && decide (asked ≤ civilExpiry yearEnd (.months 3))

/-- The three months of the minority end on the same day as those of the directors for drawing the accounts up, so it may have to ask before there are any. -/
theorem minority_asks_blind (y : Date) (h c : NatCents) (hc : c ≤ 20 * h) (a : Date) (k : Kind) : mayAskForAuditor k false false (.member h) c y a = true ↔ a ≤ drawUpBy y := by
  simp [mayAskForAuditor, hc, drawUpBy]

/-! ## Legal reserve -/

/-- What goes to the legal reserve from the profit of the year. [RDLEG:2010:1 art. 274] «En todo caso, una cifra igual al diez por ciento del beneficio del ejercicio se destinará a la reserva legal hasta que esta alcance, al menos, el veinte por ciento del capital social.» -/
def toLegalReserve (capital reserve profit : NatCents) : NatCents := min ((profit + 9) / 10) ((capital + 4) / 5 - reserve)

/-- Both rules for an S.L. below 3 000 euros of capital: the greater sum satisfies both. -/
def toReserveOfLimited (capital reserve profit : NatCents) : NatCents := max (toLegalReserve capital reserve profit) (smallCapitalReserve capital reserve profit)

/-- FINDING: art. 4 and art. 274 give one reserve two different ends, and neither refers to the other. Below 2 500 euros of capital art. 4 asks for more in the end, above it art. 274 does: with one euro of capital art. 274 is satisfied by twenty cents, art. 4 only by 2 999 euros; with 2 900 euros art. 4 stops at 100 euros, art. 274 at 580. -/
theorem two_ends (c : Nat) (h : 5 ∣ c) (hc : c < smallCapital) : (smallCapital - c ≤ c / 5 ↔ euros 2500 ≤ c) := by
  obtain ⟨k, rfl⟩ := h
  have e1 : smallCapital = 300000 := rfl
  have e2 : euros 2500 = 250000 := rfl
  unfold NatCents at *
  rw [e1] at *; rw [e2]; omega

theorem reserve_examples :
    toReserveOfLimited (euros 1) 0 (euros 10000) = euros 2000 ∧ toReserveOfLimited (euros 1) (euros 2999) (euros 10000) = 0 ∧
    toReserveOfLimited (euros 2900) (euros 100) (euros 1000) = euros 100 ∧ toReserveOfLimited (euros 3000) 0 (euros 10000) = euros 600 := by decide

theorem reserve_never_above_a_fifth (c r p : Nat) (h : r ≤ (c + 4) / 5) : r + toLegalReserve c r p ≤ (c + 4) / 5 := by
  unfold toLegalReserve NatCents at *; omega

/-- [RDLEG:2010:1 art. 274] «La reserva legal, mientras no supere el límite indicado, solo podrá destinarse a la compensación de pérdidas en el caso de que no existan otras reservas disponibles suficientes para este fin.» -/
def reserveMayCoverLosses (otherReserves losses : NatCents) : Bool := decide (otherReserves < losses)

/-! ## Dividends -/

/-- Balance figures on the day of the resolution. -/
structure Books where
  capital : NatCents
  /-- Net assets without profits booked directly to them. -/
  netAssets : Int
  profitOfYear : NatCents
  freeReserves : NatCents
  /-- What law or statutes put into reserves from this profit. -/
  toReserves : NatCents
  /-- Research and development costs among the assets. -/
  research : NatCents

/-- Whether a dividend may be resolved. [RDLEG:2010:1 art. 273] «Una vez cubiertas las atenciones previstas por la ley o los estatutos, sólo podrán repartirse dividendos con cargo al beneficio del ejercicio, o a reservas de libre disposición, si el valor del patrimonio neto no es o, a consecuencia del reparto, no resulta ser inferior al capital social. A estos efectos, los beneficios imputados directamente al patrimonio
    neto no podrán ser objeto de distribución, directa ni indirecta. Si existieran pérdidas de ejercicios anteriores que hicieran que ese valor del patrimonio neto de la sociedad fuera inferior a la cifra del capital social, el beneficio se destinará a la compensación de estas pérdidas.» «Se prohíbe igualmente toda distribución de beneficios a menos que el importe de las reservas disponibles sea, como mínimo, igual al
    importe de los gastos de investigación y desarrollo que figuren en el activo del balance.» Losses of earlier years act through the net assets: a profit can be paid out only so far as the capital stays covered. Reading adopted: the free reserves are measured after the distribution, and what is kept of the profit counts among them. -/
def dividendAllowed (b : Books) (dividend : NatCents) : Bool :=
  decide (dividend = 0) ||
  (decide (dividend ≤ b.profitOfYear - b.toReserves + b.freeReserves) &&
    decide ((b.capital : Int) ≤ b.netAssets - dividend) &&
    decide (b.research ≤ b.profitOfYear - b.toReserves + b.freeReserves - dividend))

/-- A dividend never eats the capital. -/
theorem dividend_keeps_capital (b : Books) (d : NatCents) (h : dividendAllowed b d = true) (p : 0 < d) : (b.capital : Int) ≤ b.netAssets - d := by
  simp only [dividendAllowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · unfold NatCents at *; omega
  · exact h.1.2

theorem dividend_mono (b : Books) (d e : NatCents) (h : dividendAllowed b d = true) (l : e ≤ d) : dividendAllowed b e = true := by
  simp only [dividendAllowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  unfold NatCents at *; omega

/-- A profit of 20 000 after losses of 50 000: nothing can be paid while the net assets are below the capital. -/
theorem losses_first :
    dividendAllowed ⟨euros 60000, euros 30000, euros 20000, 0, 0, 0⟩ (euros 1) = false ∧
    dividendAllowed ⟨euros 60000, euros 82000, euros 20000, euros 2000, euros 2000, 0⟩ (euros 20000) = true ∧
    dividendAllowed ⟨euros 60000, euros 82000, euros 20000, euros 2000, euros 2000, euros 5000⟩ (euros 20000) = false := by decide

/-- Basis of the share of each member: the nominal value held in an S.L., what is paid up in an S.A. [RDLEG:2010:1 art. 275] «En la sociedad de responsabilidad limitada, salvo disposición contraria de los estatutos, la distribución de dividendos a los socios se realizará en proporción a su participación en el capital social.» «En la sociedad anónima la distribución de dividendos a las acciones ordinarias se realizará en
    proporción al capital que hubieran desembolsado.» -/
def dividendShare (dividend memberBasis allBasis : Nat) : Nat := dividend * memberBasis / allBasis

/-- Two equal holdings in an S.A., one paid in full, one to a quarter: four fifths and one fifth. -/
theorem unpaid_share_gets_less : dividendShare (euros 10000) 50000 62500 = euros 8000 ∧ dividendShare (euros 10000) 12500 62500 = euros 2000 := by decide

/-- First and last day of payment. [RDLEG:2010:1 art. 276] «A falta de determinación sobre esos particulares, el dividendo será pagadero en el domicilio social a partir del día siguiente al del acuerdo.» «El plazo máximo para el abono completo de los dividendos será de doce meses a partir de la fecha del acuerdo de la junta general para su distribución.» -/
def payableFrom (resolved : Date) (setByMeeting : Option Date) : Date := setByMeeting.getD (resolved.addDays 1)
def paidInFullBy (resolved : Date) : Date := civilExpiry resolved (.months 12)
def termOfPaymentAllowed (resolved last : Date) : Bool := decide (last ≤ paidInFullBy resolved)

/-- Payment on account. [RDLEG:2010:1 art. 277] «sólo podrá acordarse por la junta general o por los administradores bajo las siguientes condiciones: a) Los administradores formularán un estado contable en el que se ponga de manifiesto que existe liquidez suficiente para la distribución.» «La cantidad a distribuir no podrá exceder de la cuantía de los resultados obtenidos desde el fin del último ejercicio, deducidas las
    pérdidas procedentes de ejercicios anteriores y las cantidades con las que deban dotarse las reservas obligatorias por ley o por disposición estatutaria, así como la estimación del impuesto a pagar sobre dichos resultados.» -/
def interimLimit (resultSoFar earlierLosses toReserves tax : NatCents) : NatCents := resultSoFar - (earlierLosses + toReserves + tax)
def interimAllowed (amount resultSoFar earlierLosses toReserves tax : NatCents) (statementShowsLiquidity : Bool) : Bool :=
  statementShowsLiquidity && decide (amount ≤ interimLimit resultSoFar earlierLosses toReserves tax)

theorem interim_example : interimLimit (euros 100000) (euros 20000) (euros 10000) (euros 25000) = euros 45000 := by decide

/-- Whether an illegal dividend must be given back, with legal interest. [RDLEG:2010:1 art. 278] «deberá ser restituida por los socios que los hubieren percibido, con el interés legal correspondiente, cuando la sociedad pruebe que los perceptores conocían la irregularidad de la distribución o que, habida cuenta de las circunstancias, no podían ignorarla» -/
def mustReturn (illegal : Bool) (knewOrCouldNotIgnore : Finding) : Bool := illegal && knewOrCouldNotIgnore.isEstablished

/-! ## Deposit and its sanctions -/

inductive Entry where
  /-- Any other entry about the company, the appointment of a director included. -/
  | ordinary
  | departureOfDirectorOrManager
  | revocationOfPower
  | dissolutionAndLiquidators
  | orderedByAuthority
  deriving DecidableEq, Repr

/-- Whether an entry can be made while the accounts are not deposited in time. [RDLEG:2010:1 art. 282] «dará lugar a que no se inscriba en el Registro Mercantil documento alguno referido a la sociedad mientras el incumplimiento persista» «Se exceptúan los títulos relativos al cese o dimisión de administradores, gerentes, directores generales o liquidadores, y a la revocación o renuncia de poderes, así como a la disolución de la
    sociedad y nombramiento de liquidadores y a los asientos ordenados por la autoridad judicial o administrativa.» -/
def entryPossible (e : Entry) (accountsOverdue : Bool) : Bool := !accountsOverdue || decide (e ≠ .ordinary)

/-- With the register closed a director can be seen to leave, but his successor cannot be entered. -/
theorem leaves_but_not_replaced : entryPossible .departureOfDirectorOrManager true = true ∧ entryPossible .ordinary true = false := by decide

/-- Range of the fine for each year of delay. [RDLEG:2010:1 art. 283] «una multa por importe de 1.200 a 60.000 euros por el Instituto de Contabilidad y Auditoría de Cuentas» «Cuando la sociedad o, en su caso, el grupo de sociedades tenga un volumen de facturación anual superior a 6.000.000 euros el límite de la multa para cada año de retraso se elevará a 300.000 euros.» «En el supuesto de que los documentos a que se refiere este
    capítulo hubiesen sido depositados con anterioridad a la iniciación del procedimiento sancionador, la sanción se impondrá en su grado mínimo y reducida en un cincuenta por ciento.» «Las infracciones a que se refiere este artículo prescribirán a los tres años.» -/
def smallestFine : NatCents := euros 1200
def greatestFine (turnover : NatCents) : NatCents := if euros 6000000 < turnover then euros 300000 else euros 60000
def limitationOfFine (infringement : Date) : Date := civilExpiry infringement (.years 3)

theorem fine_jumps : greatestFine (euros 6000000) = euros 60000 ∧ greatestFine (euros 6000000 + 1) = 5 * greatestFine (euros 6000000) := by decide

end SpanishLaw.Business.AnnualAccounts
