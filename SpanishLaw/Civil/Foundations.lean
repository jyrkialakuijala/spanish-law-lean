import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Foundations

Ley 50/2002: aims and beneficiaries, endowment, birth by registration, the board (*patronato*) and its liability, acts that need the supervising authority
(*protectorado*), use of income, end.

COVERS L:2002:50 1-33
COVERS L:2002:50 df-1
LEFT OUT L:2002:50 df-1: rank and grounds of competence of the general articles
LEFT OUT L:2002:50 1: object of the act
LEFT OUT L:2002:50 2, 14: definition, and that the board governs by majority under the statutes
LEFT OUT L:2002:50 3: foundations for the historical heritage, which may favour the family of the founder
LEFT OUT L:2002:50 5-7, 10: name, seat, foreign foundations and contents of the deed
LEFT OUT L:2002:50 8: associations and public bodies as founders
LEFT OUT L:2002:50 9: who makes the deed when the will only states the wish
LEFT OUT L:2002:50 11: contents of the statutes; a clause against the law falls
LEFT OUT L:2002:50 15: substitutes and representatives of members of the board
LEFT OUT L:2002:50 16: other organs and powers of attorney
LEFT OUT L:2002:50 18: how members of the board are replaced
LEFT OUT L:2002:50 19, 20, 23, 26: patrimony, registration of goods, principles of conduct
LEFT OUT L:2002:50 25: contents of the accounts
LEFT OUT L:2002:50 32-bis: steps before the authority goes to court for the end
LEFT OUT LO:2002:1 11: cited for comparison; see `Associations`
LEFT OUT L:2002:50 31, 33: procedure of the liquidation
-/

namespace SpanishLaw.Civil.Foundations

open SpanishLaw.Core

/-! ## Reach of the act -/

/-- Articles of the act used below, by where they hold. -/
inductive Rule where
  /-- Aims, birth, endowment, liability of the board, inheritances, change, merger and end. -/
  | wholeState
  /-- Board and its pay (15), delegation (16), acts under supervision (21), business (24), accounts (25), income (27), contracts with the board
      (28), the three months of the authority (29.4, 30.2), liquidation (33). -/
  | stateFoundationsOnly
  deriving DecidableEq, Repr

/-- Whether a rule governs a foundation; one under the competence of a region follows the act of that region for the second kind.
    [L:2002:50 art. df-1] «Los restantes preceptos de la Ley serán de aplicación a las fundaciones de competencia estatal.» -/
def Rule.governs (r : Rule) (underStateCompetence : Bool) : Bool := r == .wholeState || underStateCompetence

/-! ## Birth -/

/-- Whom a foundation is mainly meant to serve. -/
inductive Beneficiaries where
  | publicAtLarge
  /-- Employees of one or more companies and their families. -/
  | staffOfCompanies
  /-- Founder, board, spouses or partners, relatives to the fourth degree. -/
  | founderOrBoardAndFamily
  /-- A single legal person. -/
  | singleEntity (withAimOfGeneralInterest : Bool)
  deriving DecidableEq, Repr

/-- [L:2002:50 art. 3] «La finalidad fundacional debe beneficiar a colectividades genéricas de personas. Tendrán esta consideración los
    colectivos de trabajadores de una o varias empresas y sus familiares. 3. En ningún caso podrán constituirse fundaciones con la finalidad
    principal de destinar sus prestaciones al fundador o a los patronos, a sus cónyuges o personas ligadas con análoga relación de afectividad, o
    a sus parientes hasta el cuarto grado inclusive, así como a personas jurídicas singularizadas que no persigan fines de interés general.» -/
def Beneficiaries.allowed : Beneficiaries → Bool
  | .publicAtLarge | .staffOfCompanies => true
  | .founderOrBoardAndFamily => false
  | .singleEntity g => g

/-- Whether the endowment is enough. `programmeShowsViability`: programme of action and economic study, as the authority accepts them.
    [L:2002:50 art. 12] «Se presumirá suficiente la dotación cuyo valor económico alcance los 30.000 euros. Cuando la dotación sea de inferior
    valor, el fundador deberá justificar su adecuación y suficiencia a los fines fundacionales mediante la presentación del primer programa de
    actuación, junto con un estudio económico que acredite su viabilidad utilizando exclusivamente dichos recursos.» «En ningún caso se
    considerará dotación el mero propósito de recaudar donativos.» -/
def endowmentEnough (value : NatCents) (programmeShowsViability : Bool) : Bool := decide (euros 30000 ≤ value) || programmeShowsViability

/-- 30,000 euros are no minimum: less is possible with a study. -/
theorem less_can_do : endowmentEnough (euros 10000) true = true ∧ endowmentEnough (euros 10000) false = false := by decide

/-- Whether an endowment in money paid in parts is in order on day `today`.
    [L:2002:50 art. 12] «Si la aportación es dineraria, podrá efectuarse en forma sucesiva. En tal caso, el desembolso inicial será, al menos,
    del 25 por 100, y el resto se deberá hacer efectivo en un plazo no superior a cinco años, contados desde el otorgamiento de la escritura
    pública de constitución de la fundación.» Other contributions need «tasación realizada por un experto independiente.» -/
def paymentsInOrder (promised paidAtStart paidSoFar : NatCents) (deed today : Date) : Bool :=
  decide (promised ≤ paidAtStart * 4) && (decide (today ≤ civilExpiry deed (.years 5)) || decide (promised ≤ paidSoFar))

theorem payments_example :
    paymentsInOrder (euros 30000) (euros 7500) (euros 7500) ⟨2026, 1, 1⟩ ⟨2030, 6, 1⟩ = true ∧ paymentsInOrder (euros 30000) (euros 7499) (euros 7499) ⟨2026, 1, 1⟩ ⟨2026, 6, 1⟩ = false := by decide

/-- A legal person from the registration of the deed, not before. [L:2002:50 art. 4] «Las fundaciones tendrán personalidad jurídica desde la
    inscripción de la escritura pública de su constitución en el correspondiente Registro de Fundaciones.» Deed or will: [L:2002:50 art. 9] «La
    constitución de la fundación por acto “inter vivos” se realizará mediante escritura pública» «La constitución de la fundación por acto
    “mortis causa” se realizará testamentariamente» The founder needs [L:2002:50 art. 8] «capacidad para disponer gratuitamente, inter vivos o
    mortis causa, de los bienes y derechos en que consista la dotación.» -/
def isLegalPerson (publicDeed registered : Bool) : Bool := publicDeed && registered

/-- What the board may do before the registration. [L:2002:50 art. 13] «además de los actos necesarios para la inscripción, únicamente aquellos
    otros que resulten indispensables para la conservación de su patrimonio y los que no admitan demora sin perjuicio para la fundación, los
    cuales se entenderán automáticamente asumidos por ésta cuando obtenga personalidad jurídica.» -/
inductive EarlyAct where
  | forRegistration | toPreserve | cannotWait | ordinaryActivity
  deriving DecidableEq, Repr

def EarlyAct.allowed : EarlyAct → Bool
  | .ordinaryActivity => false
  | _ => true

/-- Board that let six months pass without asking for the registration: removed, and all its members answer.
    [L:2002:50 art. 13] «Transcurridos seis meses desde el otorgamiento de la escritura pública fundacional sin que los patronos hubiesen instado
    la inscripción en el correspondiente Registro de Fundaciones, el Protectorado procederá a cesar a los patronos, quienes responderán
    solidariamente de las obligaciones contraídas en nombre de la fundación y por los perjuicios que ocasione la falta de inscripción.» -/
def boardRemovedForDelay (deed : Date) (askedForRegistration : Option Date) (today : Date) : Bool :=
  let last := civilExpiry deed (.months 6)
  match askedForRegistration with
  | none => decide (last < today)
  | some a => decide (last < a)

/-! ## Board -/

/-- [L:2002:50 art. 15] «El Patronato estará constituido por un mínimo de tres miembros» «Podrán ser miembros del Patronato las personas físicas
    que tengan plena capacidad de obrar y no estén inhabilitadas para el ejercicio de cargos públicos. Las personas jurídicas podrán formar parte
    del Patronato» -/
def boardComplete (members : Nat) : Bool := decide (3 ≤ members)

/-- How a member of the board accepted the office. -/
inductive Acceptance where
  | publicDocument
  /-- `signatureCertified`: a notary certified the signature. -/
  | privateDocument (signatureCertified : Bool)
  | beforeRegistry
  /-- Before the board, shown by a certificate of the secretary. -/
  | beforeBoard (signatureOfSecretaryCertified : Bool)
  | tacit
  deriving DecidableEq, Repr

/-- Whether he may begin to act. [L:2002:50 art. 15] «Los patronos entrarán a ejercer sus funciones después de haber aceptado expresamente el
    cargo en documento público, en documento privado con firma legitimada por notario o mediante comparecencia realizada al efecto en el Registro
    de Fundaciones. Asimismo, la aceptación se podrá llevar a cabo ante el Patronato, acreditándose a través de certificación expedida por el
    Secretario, con firma legitimada notarialmente.» -/
def Acceptance.valid : Acceptance → Bool
  | .publicDocument | .beforeRegistry => true
  | .privateDocument c | .beforeBoard c => c
  | .tacit => false

/-- Pay: none for the office, only costs. For other services with the leave of the authority, unless the founder forbade it.
    [L:2002:50 art. 15] «Los patronos ejercerán su cargo gratuitamente sin perjuicio del derecho a ser reembolsados de los gastos debidamente
    justificados que el cargo les ocasione en el ejercicio de su función.» «salvo que el fundador hubiese dispuesto lo contrario, el Patronato
    podrá fijar una retribución adecuada a aquellos patronos que presten a la fundación servicios distintos de los que implica el desempeño de
    las funciones que les corresponden como miembros del Patronato, previa autorización del Protectorado.» -/
def mayBePaid (forOtherServices founderForbade authorised : Bool) : Bool := forOtherServices && !founderForbade && authorised

/-- FINDING: in a foundation under the competence of the state no clause of the founder can give the board a wage for its office. The text lets him forbid the pay for other services and not allow
    the pay for the office, which in an association is open if the statutes say so. [L:2002:50 art. 15] «Los patronos ejercerán su cargo
    gratuitamente» [LO:2002:1 art. 11] «deberán constar en los Estatutos y en las cuentas anuales aprobadas en asamblea.» -/
theorem office_is_unpaid (f a : Bool) : mayBePaid false f a = false := rfl

/-- What a member did about a harmful resolution. -/
inductive Conduct where
  | votedFor
  | votedAgainst
  /-- He had no part in it and did not know of it. -/
  | absentAndUnaware
  /-- He had no part, knew of it, and did all that was fit to avoid the harm or at least opposed it expressly. -/
  | knewAndOpposed
  | knewAndKeptSilent
  /-- He abstained. -/
  | abstained
  deriving DecidableEq, Repr

/-- Whether he answers to the foundation, together with the others. `wrong`: the act was against the law or the statutes, or without the care of
    a loyal representative.
    [L:2002:50 art. 17] «Los patronos deberán desempeñar el cargo con la diligencia de un representante leal. 2. Los patronos responderán
    solidariamente frente a la fundación de los daños y perjuicios que causen por actos contrarios a la Ley o a los Estatutos, o por los
    realizados sin la diligencia con la que deben desempeñar el cargo. Quedarán exentos de responsabilidad quienes hayan votado en contra del
    acuerdo, y quienes prueben que, no habiendo intervenido en su adopción y ejecución, desconocían su existencia o, conociéndola, hicieron todo
    lo conveniente para evitar el daño o, al menos, se opusieron expresamente a aquél.» -/
def Conduct.answers (c : Conduct) (wrong : Bool) : Bool :=
  wrong && match c with
    | .votedAgainst | .absentAndUnaware | .knewAndOpposed => false
    | .votedFor | .knewAndKeptSilent | .abstained => true

/-- An abstention does not free. -/
theorem abstention_answers : Conduct.abstained.answers true = true := rfl

/-- What the board cannot leave to one of its members. [L:2002:50 art. 16] «No son delegables la aprobación de las cuentas y del plan de
    actuación, la modificación de los Estatutos, la fusión y la liquidación de la fundación ni aquellos actos que requieran la autorización del
    Protectorado.» -/
inductive Task where
  | accounts | planOfAction | changeOfStatutes | merger | liquidation | actThatNeedsAuthorisation | other
  deriving DecidableEq, Repr

def Task.delegable (t : Task) (statutesForbid : Bool) : Bool := t == .other && !statutesForbid

/-! ## Acts under supervision -/

inductive Asset where
  /-- Part of the endowment, or tied to the aims by an express declaration. -/
  | endowmentOrTied
  /-- Land, business or cultural goods outside the endowment. -/
  | landBusinessOrCulturalGoods
  | other
  deriving DecidableEq, Repr

inductive Need where
  | authorisationBefore
  /-- Notice within thirty working days after the act. -/
  | noticeAfter
  | nothing
  deriving DecidableEq, Repr

/-- What a sale or another disposal (`charge` false) or a charge (`charge` true) needs. `total`: assets in the last approved balance.
    [L:2002:50 art. 21] «La enajenación, onerosa o gratuita, así como el gravamen de los bienes y derechos que formen parte de la dotación, o
    estén directamente vinculados al cumplimiento de los fines fundacionales, requerirán la previa autorización del Protectorado, que se
    concederá si existe justa causa debidamente acreditada.» «Los restantes actos de disposición de aquellos bienes y derechos fundacionales
    distintos de los que forman parte de la dotación o estén vinculados directamente al cumplimiento de los fines fundacionales, incluida la
    transacción o compromiso, y de gravamen de bienes inmuebles, establecimientos mercantiles o industriales, bienes de interés cultural, así
    como aquéllos cuyo importe, con independencia de su objeto, sea superior al 20 por 100 del activo de la fundación que resulte del último
    balance aprobado, deberán ser comunicados por el Patronato al Protectorado en el plazo máximo de treinta días hábiles siguientes a su
    realización.»
    The sentence has two readings: that every disposal is to be told and only charges are limited to land, businesses, cultural goods and sums
    above a fifth; or that disposals too are limited in this way. They part only for the disposal of other goods up to a fifth: `none`. -/
def Asset.need (a : Asset) (charge : Bool) (amount total : NatCents) : Option Need := match a with
  | .endowmentOrTied => some .authorisationBefore
  | .landBusinessOrCulturalGoods => some .noticeAfter
  | .other => if total < amount * 5 then some .noticeAfter else if charge then some .nothing else none

/-- Assets of 100,000 euros: the sale of a van for 21,000 is to be told, that of one for 20,000 depends on the reading, its pledge is free. -/
theorem need_example :
    Asset.other.need false (euros 21000) (euros 100000) = some .noticeAfter ∧ Asset.other.need false (euros 20000) (euros 100000) = none ∧
    Asset.other.need true (euros 20000) (euros 100000) = some .nothing := by decide

def noticeBy (p : Place) (done : Date) : Date := adminDaysExpiry p done 30

/-- Inheritance: always with the benefit of inventory; if it is lost by the acts named in the Civil Code, the board answers to the foundation.
    Burdened legacies and refused gifts: notice in ten working days.
    [L:2002:50 art. 22] «La aceptación de herencias por las fundaciones se entenderá hecha siempre a beneficio de inventario.» «será comunicada
    por el Patronato al Protectorado en el plazo máximo de los diez días hábiles siguientes» -/
def debtsOfInheritanceBorne (debts estate : NatCents) (benefitLost : Bool) : NatCents := if benefitLost then debts else min debts estate
def giftNoticeBy (p : Place) (done : Date) : Date := adminDaysExpiry p done 10

/-- Contracts of a member of the board with the foundation, also through a representative. [L:2002:50 art. 28] «Los patronos podrán contratar con
    la fundación, ya sea en nombre propio o de un tercero, previa autorización del Protectorado» -/
def selfDealingAllowed (authorisedBefore : Bool) : Bool := authorisedBefore

/-- Business: shares in companies without personal liability; a share with personal liability is to be sold unless the company changes its form
    within a year.
    [L:2002:50 art. 24] «Las fundaciones podrán participar en sociedades mercantiles en las que no se responda personalmente de las deudas
    sociales.» «deberá enajenar dicha participación salvo que, en el plazo máximo de un año, se produzca la transformación de tales sociedades en
    otras en las que quede limitada la responsabilidad de la fundación.» -/
def mustSellShare (personalLiability : Bool) (received : Date) (transformed : Option Date) (today : Date) : Bool :=
  personalLiability && match transformed with
    | some t => decide (civilExpiry received (.years 1) < t)
    | none => decide (civilExpiry received (.years 1) < today)

/-! ## Income and accounts -/

/-- Least part of the net income that must go to the aims, rounded up, and the last day: four years after the close of the year in which it was
    earned.
    [L:2002:50 art. 27] «A la realización de los fines fundacionales deberá ser destinado, al menos, el 70 por 100 de los resultados de las
    explotaciones económicas que se desarrollen y de los ingresos que se obtengan por cualquier otro concepto, deducidos los gastos realizados,
    para la obtención de tales resultados o ingresos, debiendo destinar el resto a incrementar bien la dotación o bien las reservas según acuerdo
    del Patronato.» «los cuatro años siguientes al cierre de dicho ejercicio.» Contributions to the endowment do not count as income: «En el
    cálculo de los ingresos no se incluirán las aportaciones o donaciones recibidas en concepto de dotación patrimonial» nor, if reinvested, the
    price of buildings used for the aims, «siempre que el importe de la citada transmisión se reinvierta en bienes inmuebles en los que concurra
    dicha circunstancia.» -/
def dueToAims (income costsOfIncome endowmentGifts reinvestedPrice : NatCents) : NatCents :=
  ((income - endowmentGifts - reinvestedPrice - costsOfIncome) * 70 + 99) / 100

def spendBy (yearClose : Date) : Date := civilExpiry yearClose (.years 4)

theorem income_example : dueToAims (euros 100000) (euros 20000) 0 0 = euros 56000 ∧ spendBy ⟨2025, 12, 31⟩ = ⟨2029, 12, 31⟩ := by decide

structure Size where
  assets : NatCents
  income : NatCents
  /-- Mean number of employees in the year. -/
  employees : Nat
  deriving DecidableEq, Repr

/-- Two of three marks for the external audit, and for simplified accounts. [L:2002:50 art. 25] «concurran al menos dos de las circunstancias
    siguientes: a) Que el total de las partidas del activo supere 2.400.000 euros. b) Que el importe neto de su volumen anual de ingresos por la
    actividad propia más, en su caso, el de la cifra de negocios de su actividad mercantil sea superior a 2.400.000 euros. c) Que el número medio
    de trabajadores empleados durante el ejercicio sea superior a 50.» «se cumplan al menos dos de las siguientes circunstancias: a) Que el total
    de las partidas del activo no supere 150.000 euros.» «sea inferior a 150.000 euros. c) Que el número medio de trabajadores empleados durante
    el ejercicio no sea superior a 5.» -/
def Size.large (s : Size) : Bool :=
  decide (2 ≤ (decide (euros 2400000 < s.assets)).toNat + (decide (euros 2400000 < s.income)).toNat + (decide (50 < s.employees)).toNat)

def Size.small (s : Size) : Bool :=
  decide (2 ≤ (decide (s.assets ≤ euros 150000)).toNat + (decide (s.income < euros 150000)).toNat + (decide (s.employees ≤ 5)).toNat)

/-- Whether the marks bind for a year: a change counts only when two years running show it. `bound`: the state before; the first year decides
    alone. `past`, `now`: marks at the close of the year before and of this one.
    [L:2002:50 art. 25] «tal situación únicamente producirá efectos en cuanto a lo señalado si se repite durante dos ejercicios consecutivos.»
    «En el primer ejercicio económico desde su constitución o fusión, las fundaciones cumplirán lo dispuesto en los apartados anteriormente
    mencionados si reúnen, al cierre de dicho ejercicio, al menos dos de las tres circunstancias que se señalan.» -/
def bindsThisYear (firstYear bound past now : Bool) : Bool :=
  if firstYear then now else if past == now then now else bound

/-- One big year does not bring the audit. -/
theorem one_big_year :
    bindsThisYear false false (Size.mk (euros 1000000) (euros 500000) 10).large (Size.mk (euros 3000000) (euros 3000000) 10).large = false := by decide

/-- Accounts are approved in six months. [L:2002:50 art. 25] «que deberán ser aprobadas en el plazo máximo de seis meses desde el cierre del
    ejercicio por el Patronato de la fundación.» -/
def accountsBy (yearClose : Date) : Date := civilExpiry yearClose (.months 6)

/-- They go to the authority. [L:2002:50 art. 25] «dentro de los diez días hábiles siguientes a su aprobación.» -/
def accountsFiledBy (p : Place) (approved : Date) : Date := adminDaysExpiry p approved 10

/-! ## Change and end -/

/-- Change of the statutes by the board. `circumstancesChanged`: the foundation can no longer act well under its statutes; then the board must
    change them, unless the founder wanted the end for this case.
    [L:2002:50 art. 29] «El Patronato podrá acordar la modificación de los Estatutos de la fundación siempre que resulte conveniente en interés
    de la misma, salvo que el fundador lo haya prohibido.» «el Patronato deberá acordar la modificación de los mismos, salvo que para este
    supuesto el fundador haya previsto la extinción de la fundación.» -/
inductive ChangeRule where
  | may | must | mustNot
  deriving DecidableEq, Repr

def changeOfStatutes (circumstancesChanged founderForbade founderWantedEnd inItsInterest : Bool) : ChangeRule :=
  if circumstancesChanged then (if founderWantedEnd then .mustNot else .must)
  else if founderForbade || !inItsInterest then .mustNot else .may

/-- The ban of the founder yields when the foundation cannot work any more; only his wish that it should end then holds. -/
theorem ban_yields (i : Bool) : changeOfStatutes true true false i = .must := rfl

/-- Last day for the authority to oppose a change of the statutes or a merger, on grounds of law only. [L:2002:50 art. 29] «sólo podrá oponerse
    por razones de legalidad y mediante acuerdo motivado, en el plazo máximo de tres meses a contar desde la notificación al mismo del
    correspondiente acuerdo del Patronato.»
    [L:2002:50 art. 30] «El Protectorado podrá oponerse a la fusión por razones de legalidad y mediante acuerdo motivado, en el plazo máximo de
    tres meses» A merger is open «siempre que no lo haya prohibido el fundador» -/
def oppositionBy (p : Place) (notified : Date) : Date := adminExpiry p notified (.months 3)

inductive End where
  | termExpired | aimFulfilled | aimImpossible | merger | causeInStatutes | causeInLaw
  deriving DecidableEq, Repr

inductive Step where
  | none
  /-- Resolution of the board ratified by the authority; without them a judgment. -/
  | boardAndAuthorityOrCourt
  | court
  /-- The deed of the merger. -/
  | mergerDeed
  deriving DecidableEq, Repr

/-- What has to happen for the foundation to end.
    [L:2002:50 art. 31] «a) Cuando expire el plazo por el que fue constituida. b) Cuando se hubiese realizado íntegramente el fin fundacional. c)
    Cuando sea imposible la realización del fin fundacional, sin perjuicio de lo dispuesto en los artículos 29 y 30 de la presente Ley. d) Cuando
    así resulte de la fusión»
    [L:2002:50 art. 32] «En el supuesto del párrafo a) del artículo anterior la fundación se extinguirá de pleno derecho. 2. En los supuestos
    contemplados en los párrafos b), c) y e) del artículo anterior, la extinción de la fundación requerirá acuerdo del Patronato ratificado por
    el Protectorado. Si no hubiese acuerdo del Patronato, o éste no fuese ratificado por el Protectorado, la extinción de la fundación requerirá
    resolución judicial motivada» «En el supuesto del párrafo f) del artículo anterior se requerirá resolución judicial motivada.» -/
def End.step : End → Step
  | .termExpired => .none
  | .aimFulfilled | .aimImpossible | .causeInStatutes => .boardAndAuthorityOrCourt
  | .merger => .mergerDeed
  | .causeInLaw => .court

inductive Heir where
  | founderOrFamily | otherFoundationOrLikeEntity
  /-- Public body with aims of general interest, not a foundation. -/
  | publicBody
  deriving DecidableEq, Repr

/-- Who can receive what is left. [L:2002:50 art. 33] «se destinarán a las fundaciones o a las entidades no lucrativas privadas que persigan
    fines de interés general y que tengan afectados sus bienes, incluso para el supuesto de su disolución, a la consecución de aquellos, y que
    hayan sido designados en el negocio fundacional o en los Estatutos de la fundación extinguida.» «las fundaciones podrán prever en sus
    Estatutos o cláusulas fundacionales que los bienes y derechos resultantes de la liquidación sean destinados a entidades públicas, de
    naturaleza no fundacional, que persigan fines de interés general.» -/
def Heir.mayReceive (h : Heir) (namedInStatutes : Bool) : Bool := match h with
  | .founderOrFamily => false
  | .otherFoundationOrLikeEntity => true
  | .publicBody => namedInStatutes

/-- What was once given never returns to the family of the founder. -/
theorem nothing_returns (n : Bool) : Heir.founderOrFamily.mayReceive n = false := rfl

end SpanishLaw.Civil.Foundations
