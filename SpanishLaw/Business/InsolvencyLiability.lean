import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Blame for the insolvency

*Calificación*: when an insolvency is culpable, who is affected and who is an accomplice, and what follows: disqualification, loss of claims, damages and payment of the deficit.
The liability of directors for the debts of a company that they did not dissolve is a matter of company law and not here.

COVERS RDLEG:2020:1 441-445, 449, 455-456, 458-459, 461
COVERS RDLEG:2020:1 445-bis
LEFT OUT RDLEG:2020:1 446-448, 450-454, 457, 460, 462-464: procedure, publicity, appeal, effect on other courts, entities wound up by an authority
LEFT OUT RDLEG:2020:1 455: costs, permission to go on managing during a composition, creditors with rights of control
-/

namespace SpanishLaw.Business.InsolvencyLiability

open SpanishLaw.Core

/-! ## Culpable or fortuitous -/

/-- Facts with which the insolvency is always culpable. -/
inductive Absolute where
  /-- The debtor made off with assets, or did something that delays, hinders or prevents an attachment. -/
  | abscondedOrBlockedAttachment
  /-- Assets left the estate by fraud in the two years before the declaration. -/
  | fraudulentExit (on : Date)
  /-- An act before the declaration to feign a fictitious financial situation. -/
  | simulatedSituation
  /-- Serious inaccuracy in, or falsity of, papers of the proceedings. -/
  | falsePapers
  /-- Accounts not kept in substance, kept twice, or with an irregularity that matters for the understanding of the situation. For a debtor who must keep them. -/
  | accounts
  /-- Liquidation opened by the court because the debtor broke the composition through his own fault. -/
  | brokeComposition
  deriving DecidableEq, Repr

/-- Facts with which it is presumed culpable unless the contrary is proved. -/
inductive Presumed where
  /-- The duty to file for insolvency was broken (`Insolvency.mustFileBy`). -/
  | filedTooLate
  /-- No cooperation, no information, or absence from the meeting of creditors when that decided the composition. -/
  | noCooperation
  /-- In one of the last three financial years the accounts were not drawn up, not audited though they had to be, or not deposited. -/
  | annualAccounts
  deriving DecidableEq, Repr

/-- Whether an absolute fact counts. [RDLEG:2020:1 art. 443] «En todo caso, el concurso se calificará como culpable en los siguientes supuestos: 1.º Cuando el deudor se hubiera alzado con la totalidad o parte de sus bienes en perjuicio de sus acreedores o hubiera realizado cualquier acto que retrase, dificulte o impida la eficacia de un embargo en cualquier clase de ejecución iniciada o
    de previsible iniciación. 2.º Cuando durante los dos años anteriores a la fecha de la declaración de concurso hubieran salido fraudulentamente del patrimonio del deudor bienes o derechos. 3.º Cuando antes de la fecha de declaración del concurso el deudor hubiese realizado cualquier acto jurídico dirigido a simular una situación patrimonial ficticia. 4.º Cuando el deudor hubiera cometido
    inexactitud grave en cualquiera de los documentos acompañados a la solicitud de declaración de concurso o presentados durante la tramitación del procedimiento, o hubiera acompañado o presentado documentos falsos. 5.º Cuando el deudor legalmente obligado a la llevanza de contabilidad hubiera incumplido sustancialmente esta obligación, llevara doble contabilidad o hubiera cometido en la que
    llevara irregularidad relevante para la comprensión de su situación patrimonial o financiera. 6.º Cuando la apertura de la liquidación haya sido acordada de oficio por incumplimiento del convenio debido a causa imputable al concursado.» -/
def Absolute.counts (a : Absolute) (declared : Date) : Bool :=
  match a with
  | .fraudulentExit d => decide (declared ≤ (Span.years 2).lastDay d)
  | _ => true

/-- Whether the insolvency is culpable or fortuitous ([RDLEG:2020:1 art. 441] «El concurso se calificará como fortuito o como culpable.»); `none`: not yet assessed. `grossFault`: intent or gross negligence of the debtor, his representatives, directors, liquidators, general managers (also of the last two years) in causing or aggravating it.
    [RDLEG:2020:1 art. 442] «El concurso se calificará como culpable cuando en la generación o agravación del estado de insolvencia hubiera mediado dolo o culpa grave del deudor o, si los tuviere, de sus representantes legales y, en caso de persona jurídica, de sus administradores o liquidadores, de derecho o de hecho, directores generales, y de quienes, dentro de los dos años anteriores a la
    fecha de declaración del concurso, hubieren tenido cualquiera de estas condiciones.»
    [RDLEG:2020:1 art. 444] «El concurso se presume culpable, salvo prueba en contrario, cuando el deudor o, en su caso, sus representantes legales, administradores o liquidadores: 1.º Hubieran incumplido el deber de solicitar la declaración del concurso.» «siempre que su participación hubiera sido determinante para la adopción del convenio. 3.º Si, en alguno de los tres últimos ejercicios
    anteriores a la declaración de concurso, el deudor obligado legalmente a la llevanza de contabilidad no hubiera formulado las cuentas anuales, no las hubiera sometido a auditoría, debiendo hacerlo, o, una vez aprobadas, no las hubiera depositado en el Registro mercantil o en el registro correspondiente.» Under a presumption a fault that is not assessed is taken as given. -/
def culpable (absolute : List Absolute) (presumed : List Presumed) (declared : Date) (grossFault : Finding) : Option Bool :=
  if absolute.any (·.counts declared) then some true
  else if presumed.isEmpty then grossFault.decide true false
  else some (grossFault != .denied)

/-- Proof of the contrary helps against a presumption but never against an absolute fact. -/
theorem absolute_facts_beat_proof (a : Absolute) (d : Date) (ps : List Presumed) (f : Finding) (h : a.counts d = true) :
    culpable [a] ps d f = some true := by simp [culpable, h]

theorem presumption_can_be_rebutted (p : Presumed) (d : Date) : culpable [] [p] d .denied = some false ∧ culpable [] [p] d .unassessed = some true := by
  simp [culpable]

/-- A composition broken by fault: [RDLEG:2020:1 art. 445-bis] «El incumplimiento del convenio se calificará como culpable cuando hubiera mediado dolo o culpa grave del deudor» «En todo caso, el incumplimiento se calificará como culpable en los siguientes supuestos: 1.º Si durante el periodo de cumplimiento del convenio hubieran salido fraudulentamente del patrimonio del deudor bienes o
    derechos. 2.º Si el deudor hubiera realizado cualquier acto jurídico dirigido a simular una situación patrimonial ficticia. 3. El incumplimiento del convenio se presume culpable, salvo prueba en contrario, cuando el deudor o, en su caso, sus representantes legales, administradores o liquidadores: 1.º Si durante el cumplimiento del convenio el deudor no hubiera reclamado el cumplimiento de las
    obligaciones exigibles. 2.º Si el deudor hubiera incumplido el deber de solicitar la liquidación de la masa activa. 3.º Si el deudor obligado legalmente a la llevanza de contabilidad, no hubiera formulado en tiempo y forma las cuentas anuales» `accountsMissing`: not drawn up in time, not audited though they had to be, or not deposited, in one of the last three years. -/
def compositionBreachCulpable (fraudulentExitOrSimulation claimsNotCollected liquidationNotAsked accountsMissing : Bool) (grossFault : Finding) : Option Bool :=
  if fraudulentExitOrSimulation then some true
  else if claimsNotCollected || liquidationNotAsked || accountsMissing then some (grossFault != .denied)
  else grossFault.decide true false

/-! ## Who -/

inductive Role where
  /-- The debtor himself, a natural person. -/
  | debtor
  /-- Director or liquidator, appointed or in fact. -/
  | director
  | generalManager
  /-- Held one of these offices until the day given. -/
  | former (until_ : Date)
  /-- Cooperated with intent or gross negligence in an act on which the classification rests. -/
  | accomplice
  | other
  deriving DecidableEq, Repr

/-- Persons that the judgment can name as affected. [RDLEG:2020:1 art. 455] «En caso de persona jurídica, podrán ser consideradas personas afectadas por la calificación los administradores o liquidadores, de derecho o de hecho, los directores generales y quienes, dentro de los dos años anteriores a la fecha de la declaración de concurso, hubieren tenido cualquiera de estas condiciones.» -/
def Role.mayBeAffected (r : Role) (declared : Date) : Bool :=
  match r with
  | .debtor | .director | .generalManager => true
  | .former d => decide (declared ≤ (Span.years 2).lastDay d)
  | .accomplice | .other => false

/-- [RDLEG:2020:1 art. 445] «Se consideran cómplices las personas que, con dolo o culpa grave, hubieran cooperado con el deudor o, si los tuviere, con sus representantes legales y, en caso de persona jurídica, con sus administradores o liquidadores, tanto de derecho como de hecho, o con sus directores generales, a la realización de cualquier acto que haya fundado la calificación del concurso como culpable.» -/
def isAccomplice (cooperated intentOrGrossFault actFoundsClassification : Bool) : Bool := cooperated && intentOrGrossFault && actFoundsClassification

/-- Creditors who can present their own report: they made allegations before, and [RDLEG:2020:1 art. 449] «siempre que representen, al menos, el cinco por ciento del pasivo o sean titulares de créditos por importe superior a un millón de euros según la lista provisional presentada por la administración concursal.» -/
def mayReport (allegedBefore : Bool) (claims all : NatCents) : Bool :=
  allegedBefore && (decide (all ≤ 20 * claims) || decide (euros 1000000 < claims))

/-! ## What follows -/

inductive Consequence where
  /-- Cannot administer the property of others or represent anyone. -/
  | disqualification
  /-- Loses all rights as creditor in the insolvency or of the estate. -/
  | lossOfClaims
  /-- Gives back what he got unduly. -/
  | restitution
  | damages
  /-- Pays the deficit in whole or in part. -/
  | deficit
  deriving DecidableEq, Repr

/-- What a judgment of culpable insolvency can order against whom. [RDLEG:2020:1 art. 455] «La inhabilitación de las personas naturales afectadas por la calificación para administrar los bienes ajenos durante un período de dos a quince años, así como para representar a cualquier persona durante el mismo período.» «La pérdida de cualquier derecho que las personas afectadas por la calificación o declaradas
    cómplices tuvieran como acreedores concursales o de la masa.» «La condena a las personas afectadas por la calificación o declaradas cómplices a devolver los bienes o derechos que indebidamente hubieran obtenido del patrimonio del deudor o recibido de la masa activa.» «a indemnizar, con o sin solidaridad, los daños y perjuicios causados.»
    [RDLEG:2020:1 art. 456] «Cuando la sección de calificación hubiera sido formada o reabierta como consecuencia de la apertura de la fase de liquidación, el juez, en la sentencia de calificación, podrá condenar, con o sin solidaridad, a la cobertura, total o parcial, del déficit a todos o a algunos de los administradores, liquidadores, de derecho o de hecho, o directores generales de la persona jurídica
    concursada que hubieran sido declarados personas afectadas por la calificación» Former officers can be affected, but art. 456 does not name them; whether they count is the input `formerCountsForDeficit`. `companyInLiquidation`: the debtor is a legal person and the section was formed or reopened because the liquidation was opened. -/
def mayOrder (r : Role) (affected naturalPerson companyInLiquidation formerCountsForDeficit : Bool) (c : Consequence) : Bool :=
  match c with
  | .disqualification => affected && naturalPerson && r != .accomplice
  | .lossOfClaims | .restitution | .damages => affected || r == .accomplice
  | .deficit => affected && companyInLiquidation &&
      match r with
      | .director | .generalManager => true
      | .former _ => formerCountsForDeficit
      | _ => false

/-- An accomplice is neither disqualified nor made to pay the deficit; he loses his claims and pays damages. -/
theorem accomplice_consequences (n l f : Bool) :
    mayOrder .accomplice false n l f .disqualification = false ∧ mayOrder .accomplice false n l f .deficit = false ∧
    mayOrder .accomplice false n l f .lossOfClaims = true ∧ mayOrder .accomplice false n l f .damages = true := by
  cases n <;> cases l <;> cases f <;> decide

/-- FINDING: art. 455 lets persons who left office within the two years before the declaration be affected by the classification, but art. 456 lets only directors, liquidators and general managers pay the deficit and does not repeat those of the last two years. Whether one who resigned shortly before pays the deficit is therefore left to the reading of the words. -/
theorem former_director_depends_on_reading (d : Date) :
    mayOrder (.former d) true true true true .deficit = true ∧ mayOrder (.former d) true true true false .deficit = false := by
  constructor <;> rfl

/-- Length of a disqualification in years: between two and fifteen, by gravity, damage and earlier judgments. -/
def disqualificationAllowed (years : Nat) : Bool := decide (2 ≤ years) && decide (years ≤ 15)

/-- [RDLEG:2020:1 art. 458] «En el caso de que una misma persona fuera inhabilitada en dos o más concursos, el período de inhabilitación será la suma de cada uno de ellos.» -/
def totalDisqualification (years : List Nat) : Nat := years.sum

/-- Together they can go beyond fifteen years. -/
theorem sum_beyond_maximum : [10, 12].all disqualificationAllowed = true ∧ disqualificationAllowed (totalDisqualification [10, 12]) = false := by decide

/-- [RDLEG:2020:1 art. 456] «Se considera que existe déficit cuando el valor de los bienes y derechos de la masa activa según el inventario de la administración concursal sea inferior a la suma de los importes de los créditos reconocidos en la lista de acreedores.» -/
def deficit (assets claims : NatCents) : NatCents := claims - assets

/-- The most a person can be ordered to pay of the deficit. [RDLEG:2020:1 art. 456] Only «en la medida que la conducta de estas personas que haya determinado la calificación del concurso como culpable hubiera generado o agravado la insolvencia». `causedByConduct` is that part. With several persons the judgment names the sum of each «de acuerdo con la participación en los hechos». -/
def deficitOrder (assets claims causedByConduct : NatCents) : NatCents := min (deficit assets claims) causedByConduct

theorem no_cause_no_payment (a c : NatCents) : deficitOrder a c 0 = 0 := Nat.min_zero _

theorem never_above_deficit (a c x : NatCents) : deficitOrder a c x ≤ deficit a c := Nat.min_le_left _ _

theorem no_deficit_no_payment (a c x : NatCents) (h : c ≤ a) : deficitOrder a c x = 0 := by
  have : c - a = 0 := Nat.sub_eq_zero_of_le h
  simp [deficitOrder, deficit, this]

/-- Office ends without more: [RDLEG:2020:1 art. 459] «La firmeza de la sentencia de calificación producirá el cese automático de los administradores y liquidadores de la persona jurídica concursada que hubieran sido inhabilitados.» -/
def officeEnds (disqualified judgmentFinal : Bool) : Bool := disqualified && judgmentFinal

/-- Whether a creditor can have the judgment enforced: [RDLEG:2020:1 art. 461] «Los acreedores que hayan instado por escrito de la administración concursal la solicitud de la ejecución estarán legitimados para solicitarla si la administración concursal no lo hiciere dentro del mes siguiente al requerimiento.» What comes in goes to the estate and not to him. -/
def creditorMayEnforce (requested today : Date) (administratorActed : Bool) : Bool :=
  !administratorActed && decide (civilExpiry requested (.months 1) < today)

end SpanishLaw.Business.InsolvencyLiability
