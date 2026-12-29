import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Public contracts II: award, signature, special appeal, invalidity, duration, performance, changes, payment, termination

Article 211.1.j and the corresponding part of article 212 are in force from 19 November 2026 (Royal Decree-law 39/2026). That decree-law is not among the sources: whether it reaches contracts already made is not decided here.
COVERS L:2017:9 29, 36-44, 48-51, 53, 57-59, 98, 103, 110-111, 150-153, 192-196, 198, 203-216, 243-246
COVERS L:2017:9 270, 279, 290, 294, 306-307, 313, da-12, da-15, da-51
LEFT OUT L:2017:9 29: contracts complementary to another one, stoppages of concessions
LEFT OUT L:2017:9 39: null clauses on data protection and judgments of the Court of Justice of the Union
LEFT OUT L:2017:9 41: who reviews contracts ex officio
LEFT OUT L:2017:9 44: contracts of bodies that are no administration, subsidised contracts
LEFT OUT L:2017:9 49, 51, 58: conduct of interim measures and of the appeal
LEFT OUT L:2017:9 98: division of companies
LEFT OUT L:2017:9 103: official formulas and indices
LEFT OUT L:2017:9 150: reports on collusion
LEFT OUT L:2017:9 151, 153, 154: content of the notice of award, publication of the signature
LEFT OUT L:2017:9 207, 212: consultations before a change or a termination
LEFT OUT L:2017:9 214: transfer in a concession to creditors
LEFT OUT L:2017:9 216: retention of the guarantee for unpaid subcontractors, self-billing
LEFT OUT L:2017:9 215: secret contracts and critical tasks
LEFT OUT L:2017:9 243, 246: second time to mend defects found at the reception, continued works
LEFT OUT L:2017:9 270, 290: concessions too onerous through general rules or technical progress
LEFT OUT L:2017:9 279, 294: mortgage enforcement and forced administration of the concession
LEFT OUT L:2017:9 da-15: technical means of electronic communication
LEFT OUT L:2017:9 45-47, 52, 54-56, 60, 154, 197, 199-202, 217, 229-242, 247-269, 271-278, 280-289, 291-293, 295-305, 308-312, 314-315: not modelled
-/

namespace SpanishLaw.Public.ProcurementPerformance

open SpanishLaw.Core

/-! ## Award and signature -/

/-- Last day of a time in calendar days. [L:2017:9 art. da-12] «se entenderán referidos a días naturales, salvo que en la misma se indique expresamente que solo deben computarse los días hábiles. No obstante, si el último día del plazo fuera inhábil, este se entenderá prorrogado al primer día hábil siguiente» -/
def calendarExpiry (p : Place) (start : Date) (n : Nat) : Date := rollForward p.adminDay searchDays (start.addDays n)

/-- Last day for the best bidder to hand in papers and guarantee. [L:2017:9 art. 150] «dentro del plazo de diez días hábiles, a contar desde el siguiente a aquel en que hubiera recibido el requerimiento» -/
def papersBy (p : Place) (asked : Date) : Date := adminDaysExpiry p asked 10

/-- Then the contract is awarded. [L:2017:9 art. 150] «dentro de los cinco días hábiles siguientes a la recepción de la documentación» -/
def awardAfterPapersBy (p : Place) (received : Date) : Date := adminDaysExpiry p received 5

/-- What the bidder pays who does not hand in the papers, or does not sign by his fault. [L:2017:9 art. 150] «se entenderá que el licitador ha retirado su oferta, procediéndose a exigirle el importe del 3 por ciento del presupuesto base de licitación, IVA excluido, en concepto de penalidad»
    [L:2017:9 art. 153] «Cuando por causas imputables al adjudicatario no se hubiese formalizado el contrato dentro del plazo indicado se le exigirá el importe del 3 por ciento del presupuesto base de licitación, IVA excluido» -/
def withdrawalPenalty (budgetNet : NatCents) : NatCents := applyBpsHalfUp budgetNet 300

/-- Whether a tender may be declared void. [L:2017:9 art. 150] «No podrá declararse desierta una licitación cuando exista alguna oferta o proposición que sea admisible de acuerdo con los criterios que figuren en el pliego.» -/
def mayDeclareVoid (admissibleOffers : Nat) : Bool := admissibleOffers == 0

/-- How the administration may step back before the signature. [L:2017:9 art. 152] «Solo podrá adoptarse la decisión de no adjudicar o celebrar el contrato por razones de interés público debidamente justificadas en el expediente. En este caso, no podrá promoverse una nueva licitación de su objeto en tanto subsistan las razones alegadas» «El desistimiento del
    procedimiento deberá estar fundado en una infracción no subsanable» «El desistimiento no impedirá la iniciación inmediata de un procedimiento de licitación.» In both cases «se compensará a los candidatos aptos para participar en la licitación o licitadores por los gastos en que hubiesen incurrido». -/
inductive StepBack where
  | publicInterest | incurableDefect
  deriving DecidableEq, Repr

def StepBack.lawful (_ : StepBack) (signed justifiedInFile : Bool) : Bool := !signed && justifiedInFile

def StepBack.newTenderAtOnce : StepBack → Bool
  | .publicInterest => false
  | .incurableDefect => true

/-- First day on which a contract open to the special appeal may be signed: fifteen working days must have passed since the notice was *sent*. `region`: a longer term of a region, not above a month.
    [L:2017:9 art. 153] «la formalización no podrá efectuarse antes de que transcurran quince días hábiles desde que se remita la notificación de la adjudicación a los licitadores y candidatos. Las Comunidades Autónomas podrán incrementar este plazo, sin que exceda de un mes.» -/
def signNotBefore (p : Place) (sent : Date) (region : Option Date) : Date :=
  let own := adminDaysExpiry p sent 15
  (match region with | some r => Date.max own (Date.min r (sent.addMonths 1)) | none => own).addDays 1

/-- Last day to sign otherwise. [L:2017:9 art. 153] «En los restantes casos, la formalización del contrato deberá efectuarse no más tarde de los quince días hábiles siguientes a aquel en que se realice la notificación de la adjudicación» -/
def signBy (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 15

/-- Last day to sign after the demand, for a contract open to the special appeal, once the time of `signNotBefore` has passed or the suspension was lifted.
    [L:2017:9 art. 153] «requerirán al adjudicatario para que formalice el contrato en plazo no superior a cinco días a contar desde el siguiente a aquel en que hubiera recibido el requerimiento» -/
def signAfterDemandBy (p : Place) (demandReceived : Date) : Date := calendarExpiry p demandReceived 5

/-- Day from which the time runs that begins with a notice. [L:2017:9 art. da-15] «Los plazos a contar desde la notificación se computarán desde la fecha de envío de la misma o del aviso de notificación, si fuera mediante comparecencia electrónica, siempre que el acto objeto de notificación se haya publicado el mismo día en el Perfil de contratante del órgano
    de contratación. En caso contrario los plazos se computarán desde la recepción de la notificación por el interesado.» -/
def noticeCounts (sent received : Date) (publishedSameDay : Bool) : Date := if publishedSameDay then sent else received

/-- Last day of the special appeal against the award. [L:2017:9 art. 50] «deberá presentarse en el plazo de quince días hábiles» «el cómputo se iniciará a partir del día siguiente a aquel en que se haya notificado esta de conformidad con lo dispuesto en la disposición adicional decimoquinta» -/
def appealBy (p : Place) (sent received : Date) (publishedSameDay : Bool) : Date := adminDaysExpiry p (noticeCounts sent received publishedSameDay) 15

/-- FINDING: the ban on signing runs from the sending of the award, the appeal from its receipt when the award was not published on the same day. Sent on 1 June 2026 and received on 8 June, the contract may be signed on 23 June while the appeal is open until 29 June: the automatic suspension of article 53 comes too late.
    Reading adopted: the ban counts, by its words, from the sending, and is not itself one of the times counted from the notice in da-15, which would move it to the receipt and close the gap. A signature on 23 June keeps the time of article 153, so it is not the ground of nullity of article 39.2.d. The gap does not arise when the award
    is published on the day of sending; article 151 allows fifteen days for it.
    [L:2017:9 art. 153] «desde que se remita la notificación de la adjudicación» [L:2017:9 art. da-15] «Los plazos a contar desde la notificación» [L:2017:9 art. 151] «debiendo ser publicada en el perfil de contratante en el plazo de 15 días»
    [L:2017:9 art. 53] «Una vez interpuesto el recurso quedará en suspenso la tramitación del procedimiento cuando el acto recurrido sea el de adjudicación, salvo en el supuesto de contratos basados en un acuerdo marco o de contratos específicos en el marco de un sistema dinámico de adquisición, sin perjuicio de las medidas cautelares» -/
theorem signature_before_end_of_appeal :
    signNotBefore .plain ⟨2026, 6, 1⟩ none = ⟨2026, 6, 23⟩ ∧ appealBy .plain ⟨2026, 6, 1⟩ ⟨2026, 6, 8⟩ false = ⟨2026, 6, 29⟩ := by decide

/-- With publication on the day of sending the two times fit: signature is possible only after the last day of the appeal. -/
theorem published_same_day_is_safe (p : Place) (sent received : Date) :
    signNotBefore p sent none = (appealBy p sent received true).addDays 1 := rfl

/-- When the contract is made. [L:2017:9 art. 36] «Los contratos que celebren los poderes adjudicadores, a excepción de los contratos menores y de los contratos basados en un acuerdo marco y los contratos específicos en el marco de un sistema dinámico de adquisición a los que se refiere el apartado 3 de este artículo, se perfeccionan con su formalización.» «se perfeccionan con su
    adjudicación» [L:2017:9 art. 153] «no podrá procederse a la ejecución del contrato con carácter previo a su formalización»
    [L:2017:9 art. 37] «Las entidades del sector público no podrán contratar verbalmente, salvo que el contrato tenga, conforme a lo señalado en el artículo 120.1, carácter de emergencia.» Form follows article 153, «sin perjuicio de lo señalado para los contratos menores en el artículo 118». Place: [L:2017:9 art. 36] «Salvo que se indique otra cosa en su clausulado, los contratos del sector público se entenderán celebrados en el lugar donde se encuentre la sede del órgano de contratación.» -/
def bound (basedOnFramework minorOrEmergency awarded signed : Bool) : Bool := if basedOnFramework || minorOrEmergency then awarded else signed

/-! ## Special appeal -/

/-- Contract that is attacked; value estimated, without value added tax. -/
inductive Appealed where
  | works (v : Nat) | supplyOrService (v : Nat) | concession (v : Nat)
  /-- Special administrative contract; `none`: no tender price can be fixed. -/
  | specialAdministrative (v : Option Nat)
  /-- Order to an own instrument, whole duration with extensions; `none`: value cannot be fixed. -/
  | inHouseOrder (v : Option Nat)
  deriving DecidableEq, Repr

/-- [L:2017:9 art. 44] «Contratos de obras cuyo valor estimado sea superior a tres millones de euros, y de suministro y servicios, que tenga un valor estimado superior a cien mil euros.» «Concesiones de obras o de servicios cuyo valor estimado supere los tres millones de euros.» «sea igual o superior a lo establecido para los contratos de servicios» «Serán igualmente recurribles los contratos administrativos especiales, cuando, por sus características no sea posible fijar su precio de licitación o, en otro caso, cuando su valor estimado sea superior a lo establecido para los contratos de servicios.»
    A framework agreement and a dynamic system follow the kind and value of their contracts, «así como los contratos basados en cualquiera de ellos». «No se dará este recurso en
    relación con los procedimientos de adjudicación que se sigan por el trámite de emergencia.» -/
def specialAppealOpen (c : Appealed) (emergency : Bool) : Bool :=
  !emergency && match c with
    | .works v | .concession v => decide (euros 3000000 < v)
    | .supplyOrService v => decide (euros 100000 < v)
    | .specialAdministrative v => match v with
      | none => true
      | some x => decide (euros 100000 < x)
    | .inHouseOrder v => match v with
      | none => true
      | some x => decide (euros 100000 ≤ x)

/-- A service of exactly 100,000 € has no special appeal, an order to an own instrument of the same sum has it. -/
theorem same_sum_two_ways : specialAppealOpen (.supplyOrService (euros 100000)) false = false ∧ specialAppealOpen (.inHouseOrder (some (euros 100000))) false = true := by decide

/-- Acts open to the appeal. [L:2017:9 art. 44] «Los anuncios de licitación, los pliegos y los documentos contractuales» «siempre que estos decidan directa o indirectamente sobre la adjudicación, determinen la imposibilidad de continuar el procedimiento o produzcan indefensión o perjuicio irreparable» «Los acuerdos de adjudicación.» «la admisión o exclusión de ofertas»
    «Las modificaciones basadas en el incumplimiento de lo establecido en los artículos 204 y 205» «Los acuerdos de rescate de concesiones.» Other defects are pleaded «sin perjuicio de que las irregularidades que les afecten puedan ser alegadas por los interesados al recurrir el acto de adjudicación». The appeal is optional and free: «tendrá carácter potestativo y será gratuito para los
    recurrentes». [L:2017:9 art. 48] «cualquier persona física o jurídica cuyos derechos o intereses legítimos, individuales o colectivos, se hayan visto perjudicados o puedan resultar afectados» -/
inductive AppealAct where
  | noticeOrClauses (bidBeforeAppeal nullityPleaded : Bool)
  | preparatory (qualified : Bool)
  | admissionOrExclusion | award | unlawfulChange | inHouseSigned | buyBack
  /-- Termination, payment, penalties and the like. -/
  | performance
  deriving DecidableEq, Repr

/-- [L:2017:9 art. 50] «Con carácter general no se admitirá el recurso contra los pliegos y documentos contractuales que hayan de regir una contratación si el recurrente, con carácter previo a su interposición, hubiera presentado oferta o solicitud de participación en la licitación correspondiente, sin perjuicio de lo previsto para los supuestos de nulidad de pleno derecho.» -/
def AppealAct.open : AppealAct → Bool
  | .noticeOrClauses bid nullity => !bid || nullity
  | .preparatory q => q
  | .performance => false
  | _ => true

/-- Who bids first and complains later about the clauses is not heard, save for nullity. -/
theorem bid_closes_attack_on_clauses : (AppealAct.noticeOrClauses true false).open = false ∧ (AppealAct.noticeOrClauses true true).open = true := ⟨rfl, rfl⟩

/-- `publishedWithReasons`: the signature was published with the reasons for the missing call, or the rejected bidder was notified of the reasons of the rejection and the decisive features of the winning offer.
    Longer time for the gravest defects: no publication, no standstill, broken suspension, wrong award under a framework. [L:2017:9 art. 50] «Treinta días a contar desde la publicación de la formalización del contrato en la forma prevista en esta Ley, incluyendo las razones justificativas por las que no se ha publicado en forma legal la convocatoria» «No obstante lo dispuesto en el párrafo anterior, cuando el recurso se funde en alguna de las causas de nulidad» «En los restantes casos, antes de
    que transcurran seis meses a contar desde la formalización del contrato.» -/
def nullityAppealBy (p : Place) (publishedWithReasons : Option Date) (signed : Date) : Date :=
  match publishedWithReasons with
  | some d => calendarExpiry p d 30
  | none => signed.addMonths 6

/-- End of the wait for a decision. [L:2017:9 art. 57] «Transcurridos dos meses contados desde el siguiente a la interposición del recurso sin que se haya notificado su resolución, el interesado podrá considerarlo desestimado a los efectos de interponer recurso contencioso-administrativo.»
    [L:2017:9 art. 59] «Contra la resolución dictada en este procedimiento solo cabrá la interposición de recurso contencioso-administrativo» «Sin perjuicio de lo dispuesto en el apartado anterior, la resolución será directamente ejecutiva.» -/
def refusedBySilence (p : Place) (lodged : Date) : Date := adminExpiry p lodged (.months 2)

/-- Fine for an appeal in bad faith. [L:2017:9 art. 58] «El importe de la multa será de entre 1.000 y 30.000 euros» -/
def badFaithFine (assessed : Nat) : Nat := max (euros 1000) (min assessed (euros 30000))

/-! ## Invalidity -/

/-- Defects of the contract. [L:2017:9 art. 39] «La falta de capacidad de obrar o de solvencia económica, financiera, técnica o profesional» «el estar este incurso en alguna de las prohibiciones para contratar» «La carencia o insuficiencia de crédito, de conformidad con lo establecido en la Ley 47/2003, de 26 de noviembre, General Presupuestaria, o en las normas presupuestarias de las
    restantes Administraciones Públicas sujetas a esta Ley, salvo los supuestos de emergencia.» «La falta de publicación del anuncio de licitación» «Haber llevado a efecto la formalización del contrato, en los casos en que se hubiese interpuesto el recurso especial» «sin respetar la suspensión automática»
    «siempre que dicho incumplimiento hubiera determinado la adjudicación del contrato de que se trate a otro licitador»
    [L:2017:9 art. 40] «El incumplimiento de las circunstancias y requisitos exigidos para la modificación de los contratos en los artículos 204 y 205.» «ventajas a las empresas que hayan contratado previamente con cualquier Administración» -/
inductive Defect where
  | contractorUnfitOrBarred
  | noBudget (emergency : Bool)
  | noticeNotPublished
  /-- Signed too early; `lostAppeal`: the bidder could not appeal for that reason; `otherBreach`: a breach of the award rules kept him from winning. -/
  | signedTooEarly (lostAppeal otherBreach : Bool)
  | suspensionBroken
  /-- Breach of the rules for awarding a contract under a framework with several firms, or in a dynamic system. `wrongWinner`: the contract went to another bidder for that reason. -/
  | frameworkRules (wrongWinner : Bool)
  /-- Ground of nullity of article 47 of Act 39/2015. -/
  | generalNullity
  | unlawfulChange
  | advantageForFormerContractors
  | unlawfulInHouseOrder
  | otherBreachOfLaw
  deriving DecidableEq, Repr

inductive Invalidity where
  | null | voidable
  deriving DecidableEq, Repr

/-- [L:2017:9 art. 39] «Que por esta causa el licitador se hubiese visto privado de la posibilidad de interponer recurso contra alguno de los actos del procedimiento de adjudicación y» «Que, además, concurra alguna infracción de los preceptos que regulan el procedimiento de adjudicación de los contratos que le hubiera impedido obtener esta.»
    [L:2017:9 art. 40] «Son causas de anulabilidad de derecho administrativo las demás infracciones del ordenamiento jurídico» [L:2017:9 art. 38] «Cuando concurra en ellos alguna de las causas que los invalidan de conformidad con las disposiciones del derecho civil.» [L:2017:9 art. 43] «se sujetará a los requisitos y plazos de ejercicio de las acciones establecidos en el
    ordenamiento civil» `none`: no defect. -/
def Defect.effect : Defect → Option Invalidity
  | .contractorUnfitOrBarred | .noticeNotPublished | .suspensionBroken | .generalNullity => some .null
  | .noBudget e => if e then none else some .null
  | .signedTooEarly a b => some (if a && b then .null else .voidable)
  | .frameworkRules w => some (if w then .null else .voidable)
  | .unlawfulChange | .advantageForFormerContractors | .unlawfulInHouseOrder | .otherBreachOfLaw => some .voidable

/-- Leaving out the notice kills the contract; an enlargement far beyond the limits, which has the same effect on competitors, only makes it voidable. -/
theorem secret_award_and_secret_enlargement : Defect.effect .noticeNotPublished = some .null ∧ Defect.effect .unlawfulChange = some .voidable := ⟨rfl, rfl⟩

/-- What follows when the preparatory acts or the award are null. [L:2017:9 art. 42] «llevará en todo caso consigo la del mismo contrato, que entrará en fase de liquidación, debiendo restituirse las partes recíprocamente las cosas que hubiesen recibido en virtud del mismo y si esto no fuese posible se devolverá su valor. La parte que resulte culpable deberá indemnizar» «Si la declaración
    administrativa de nulidad de un contrato produjese un grave trastorno al servicio público, podrá disponerse en el mismo acuerdo la continuación de los efectos» [L:2017:9 art. 41] «se efectuará de conformidad con lo establecido en el Capítulo I del Título V de la Ley 39/2015» -/
inductive AfterNullity where
  | settledAndReturned | mayContinueForAWhile | contractStands
  deriving DecidableEq, Repr

def afterNullity (preparationOrAward graveDisturbance : Bool) : AfterNullity :=
  if !preparationOrAward then .contractStands else if graveDisturbance then .mayContinueForAWhile else .settledAndReturned

/-! ## Duration -/

inductive Lasting where
  /-- Supplies or services of successive performance; `investment`: recovery of investments that cannot be used elsewhere needs longer; `reasons`: maintenance contracted together with the purchase of a thing that only the seller can maintain (then its useful life), or continuity of
      treatment in services to persons. -/
  | successive (investment reasons : Bool)
  | leaseOfMovables
  /-- Without the services complementary to a minor works contract, which may last thirty months. -/
  | minorContract
  | worksConcession
  | serviceConcession (withWorks health : Bool)
  deriving DecidableEq, Repr

/-- Longest duration in years, extensions included; `none`: fixed by the need. Concessions above five years are also limited to the time needed to recover the investment.
    [L:2017:9 art. 29] «Los contratos de suministros y de servicios de prestación sucesiva tendrán un plazo máximo de duración de cinco años, incluyendo las posibles prórrogas» «cuando lo exija el período de recuperación de las inversiones directamente relacionadas con el contrato» «no podrá exceder, incluyendo las posibles prórrogas que en aplicación del apartado segundo de este artículo
    acuerde el órgano de contratación, de cinco años» «Cuarenta años para los contratos de concesión de obras, y de concesión de servicios que comprendan la ejecución de obras y la explotación de servicio.» «Veinticinco años en los contratos de concesión de servicios» «Diez años en los contratos de concesión de servicios» «no podrán tener una duración superior a un año ni ser objeto de
    prórroga» -/
def Lasting.maxYears : Lasting → Option Nat
  | .successive i r => if i || r then none else some 5
  | .leaseOfMovables => some 5
  | .minorContract => some 1
  | .worksConcession => some 40
  | .serviceConcession w h => some (if w then 40 else if h then 10 else 25)

/-- Whether the contractor must go on when the administration extends. [L:2017:9 art. 29] «El contrato podrá prever una o varias prórrogas siempre que sus características permanezcan inalterables durante el período de duración de estas, sin perjuicio de las modificaciones que se puedan introducir» «será obligatoria para el empresario, siempre que su preaviso se produzca al menos con dos meses
    de antelación a la finalización del plazo de duración del contrato, salvo que en el pliego que rija el contrato se establezca uno mayor. Quedan exceptuados de la obligación de preaviso los contratos cuya duración fuera inferior a dos meses.» «no será obligatoria para el contratista en los casos en que en el contrato se dé la causa de resolución establecida en el artículo 198.6»
    `noticeMonths`: months of the clauses, two if they say nothing. -/
def extensionBinds (foreseen shorterThanTwoMonths paymentLateSixMonths : Bool) (noticeMonths : Nat) (notified ends : Date) : Bool :=
  foreseen && !paymentLateSixMonths && (shorterThanTwoMonths || decide (notified.addMonths (max 2 noticeMonths) ≤ ends))

/-- [L:2017:9 art. 29] «En ningún caso podrá producirse la prórroga por el consentimiento tácito de las partes.» Working on after the end renews nothing. -/
def tacitExtension : Bool := false

theorem notice_example : extensionBinds true false false 0 ⟨2026, 10, 31⟩ ⟨2026, 12, 31⟩ = true ∧ extensionBinds true false false 0 ⟨2026, 11, 2⟩ ⟨2026, 12, 31⟩ = false ∧
    extensionBinds true false false 3 ⟨2026, 10, 31⟩ ⟨2026, 12, 31⟩ = false := by decide

/-- Bridge until the next contract. [L:2017:9 art. 29] «No obstante lo establecido en los apartados anteriores, cuando al vencimiento de un contrato no se hubiera formalizado el nuevo contrato» «se podrá prorrogar el contrato originario hasta que comience la ejecución del nuevo contrato y en todo caso por un periodo máximo de nueve meses» «siempre que el anuncio de licitación del nuevo contrato se
    haya publicado con una antelación mínima de tres meses respecto de la fecha de finalización del contrato originario» «o, tratándose de un contrato basado en un acuerdo marco o un contrato específico en el marco un sistema dinámico de adquisición, se
    hayan enviado las invitaciones a presentar oferta del nuevo contrato basado o específico al menos quince días antes de la finalización del contrato originario» `underFramework`: such a contract, and `newNotice` is the day of the invitations. `newStarts`: the performance of the new contract begins. The result is the last day at the latest. -/
def bridgeUntil (unforeseeable publicInterest underFramework : Bool) (newNotice ends : Date) (newStarts : Option Date) : Option Date :=
  if unforeseeable && publicInterest && decide ((if underFramework then newNotice.addDays 15 else newNotice.addMonths 3) ≤ ends) then
    some (match newStarts with
      | some s => Date.min s (ends.addMonths 9)
      | none => ends.addMonths 9)
  else none

theorem bridge_example : bridgeUntil true true false ⟨2026, 9, 30⟩ ⟨2026, 12, 31⟩ none = some ⟨2027, 9, 30⟩ ∧ bridgeUntil true true false ⟨2026, 10, 1⟩ ⟨2026, 12, 31⟩ none = none ∧
    bridgeUntil true true true ⟨2026, 12, 16⟩ ⟨2026, 12, 31⟩ (some ⟨2027, 3, 1⟩) = some ⟨2027, 3, 1⟩ := by decide

/-! ## Delay and penalties -/

/-- Penalty for delay without other clauses: cents, on the price without value added tax. [L:2017:9 art. 193] «la imposición de las penalidades diarias en la proporción de 0,60 euros por cada 1.000 euros del precio del contrato, IVA excluido» «La constitución en mora del contratista no precisará intimación previa» Reading adopted: also for parts of a thousand. -/
def delayPenalty (price : NatCents) (days : Nat) : NatCents := price * 6 * days / 10000

/-- Whether the administration may end the contract for the sum of the penalties. [L:2017:9 art. 193] «Cada vez que las penalidades por demora alcancen un múltiplo del 5 por 100 del precio del contrato, IVA excluido, el órgano de contratación estará facultado para proceder a la resolución del mismo o acordar la continuidad» -/
def penaltiesReachStep (price : NatCents) (days : Nat) : Bool := decide (0 < price ∧ price ≤ 20 * delayPenalty price days)

/-- For a contract of 100,000 € the step of 5 % is reached on day 84. -/
theorem step_on_day_84 : delayPenalty (euros 100000) 1 = euros 60 ∧ penaltiesReachStep (euros 100000) 83 = false ∧ penaltiesReachStep (euros 100000) 84 = true := by decide

/-- Other penalties of the clauses: one of at most a tenth, all together at most half the price. [L:2017:9 art. 192] «las cuantías de cada una de ellas no podrán ser superiores al 10 por ciento del precio del contrato, IVA excluido, ni el total de las mismas superar el 50 por cien del precio del contrato»
    [L:2017:9 art. 194] «no esté prevista penalidad o en que estándolo la misma no cubriera los daños causados a la Administración, esta exigirá al contratista la indemnización por daños y perjuicios» -/
def penaltyAllowed (price already new : Nat) : Nat := min (min new (price / 10)) (price / 2 - already)

theorem penalties_never_above_half (price already new : Nat) (h : already ≤ price / 2) : already + penaltyAllowed price already new ≤ price / 2 := by
  unfold penaltyAllowed; omega

/-- More time for a delay without fault. [L:2017:9 art. 195] «por lo menos, igual al tiempo perdido, a no ser que el contratista pidiese otro menor» -/
def moreTime (fault offered : Bool) (lost asked : Nat) : Nat := if fault || !offered then 0 else min lost asked

/-- Who answers for harm to third persons. [L:2017:9 art. 196] «Será obligación del contratista indemnizar todos los daños y perjuicios que se causen a terceros» «Cuando tales daños y perjuicios hayan sido ocasionados como consecuencia inmediata y directa de una orden de la Administración, será esta responsable» «como consecuencia de los vicios del proyecto en el contrato de obras, sin perjuicio de la
    posibilidad de repetir contra el redactor del proyecto» -/
inductive Debtor where
  | contractor | administration
  deriving DecidableEq, Repr

def thirdPartyHarm (directOrder projectDefect : Bool) : Debtor := if directOrder || projectDefect then .administration else .contractor

/-! ## Payment -/

/-- Last day to pay, calendar days from the approval. [L:2017:9 art. 198] «La Administración tendrá la obligación de abonar el precio dentro de los treinta días siguientes a la fecha de aprobación de las certificaciones de obra o de los documentos que acrediten la conformidad con lo dispuesto en el contrato de los bienes entregados o servicios prestados, sin perjuicio de lo establecido en el apartado 4 del artículo 210» Payments on account can be seized only for wages and for subcontractors, «Sin perjuicio de lo establecido en las normas tributarias y de la Seguridad Social». -/
def payBy (p : Place) (approved : Date) : Date := calendarExpiry p approved 30

/-- Last day before interest for delay begins; the thirty days do not begin before the invoice is filed. The final certificate of works follows article 243 and is not computed here. Approval itself is due within thirty days of the delivery; if the invoice comes later than thirty days after the delivery, thirty days run from its correct filing.
    [L:2017:9 art. 198] «si se demorase, deberá abonar al contratista, a partir del cumplimiento de dicho plazo de treinta días los intereses de demora y la indemnización por los costes de cobro» «Sin perjuicio de lo establecido en el apartado 4 del artículo 210 y en el apartado 1 del artículo 243, la Administración deberá aprobar las certificaciones de obra o los documentos que acrediten la conformidad con lo dispuesto en el contrato de los bienes entregados o servicios prestados dentro de los treinta
    días siguientes a la entrega efectiva» «Para que haya lugar al inicio del cómputo de plazo para el devengo de intereses, el contratista deberá haber cumplido la obligación de presentar la factura» «el devengo de intereses no se iniciará hasta transcurridos treinta días desde la fecha de la correcta presentación de la factura» `none`: no invoice yet. -/
def noInterestUntil (p : Place) (delivered : Date) (invoice approved : Option Date) : Option Date :=
  invoice.map fun i =>
    let approvalDue := calendarExpiry p delivered 30
    if approvalDue < i then calendarExpiry p i 30
    else payBy p (Date.max i (match approved with | some a => Date.min a approvalDue | none => approvalDue))

/-- Delivery on 2 March 2026 with invoice, never approved: approval was due on 1 April, payment on 4 May (1 May is a holiday, then a weekend). -/
theorem silence_of_the_administration_does_not_help : noInterestUntil .plain ⟨2026, 3, 2⟩ (some ⟨2026, 3, 5⟩) none = some ⟨2026, 5, 4⟩ := by decide

/-- Approved on 3 March and invoiced only on 30 March, still in time: the thirty days run from the invoice, to 29 April. -/
theorem invoice_after_approval : noInterestUntil .plain ⟨2026, 3, 2⟩ (some ⟨2026, 3, 30⟩) (some ⟨2026, 3, 3⟩) = some ⟨2026, 4, 29⟩ := by decide

/-- Stages of late payment; regions may shorten the times. [L:2017:9 art. 198] «Si la demora en el pago fuese superior a cuatro meses, el contratista podrá proceder, en su caso, a la suspensión del cumplimiento del contrato, debiendo comunicar a la Administración, con un mes de antelación» «Si la demora de la Administración fuese superior a seis meses, el contratista tendrá derecho, asimismo, a
    resolver el contrato y al resarcimiento de los perjuicios» «Las Comunidades Autónomas podrán reducir los plazos» -/
def maySuspend (due noticeGiven today : Date) : Bool := decide (due.addMonths 4 < today) && decide (noticeGiven.addMonths 1 ≤ today)
def mayTerminateForLatePayment (due today : Date) : Bool := decide (due.addMonths 6 < today)

/-- When periodic revision of prices is possible. `recoveryYears`: time to recover the investment. `materialsShare`: raw materials, intermediate goods and energy, basis points of the budget; then only that part is revised.
    [L:2017:9 art. 103] «la revisión periódica y predeterminada de precios sólo se podrá llevar a cabo en los contratos de obra, en los contratos de suministros de fabricación de armamento y equipamiento de las Administraciones Públicas, en los contratos de suministro de energía y en aquellos otros contratos en los que el período de recuperación de la inversión sea igual o superior a cinco años» «supere el 20
    por ciento de dicho presupuesto» -/
def revisionPossible (inClauses worksArmsOrEnergy : Bool) (recoveryYears : Nat) (materialsShare : BasisPoints) : Bool :=
  inClauses && (worksArmsOrEnergy || decide (5 ≤ recoveryYears) || decide (2000 < materialsShare))

/-- Whether revision has begun. [L:2017:9 art. 103] «Salvo en los contratos de suministro de energía, cuando proceda, la revisión periódica y predeterminada de precios en los contratos del sector público tendrá lugar en los términos establecidos en este capítulo, cuando el contrato se hubiese ejecutado, al menos, en el 20 por ciento de su importe y hubiese transcurrido un año desde su formalización.» -/
def revisionBegun (energy serviceConcession : Bool) (price performed : NatCents) (signed today : Date) : Bool :=
  energy || ((serviceConcession || decide (price ≤ 5 * performed)) && decide (signed.addYears 1 ≤ today))

/-! ## Changes -/

/-- Ground of a change; amounts are in absolute value and without value added tax. For a foreseen change the sum is that of the foreseen changes, for the others that of all changes made under article 205, whatever their ground. -/
inductive Change where
  /-- Foreseen clearly in the clauses, with scope, limits, conditions and procedure and without new unit prices. -/
  | foreseen (clear newUnitPrices : Bool)
  /-- Additional works, supplies or services when another contractor is not possible for economic or technical reasons and would also bring significant inconvenience or much higher costs; a new tender is no such inconvenience. -/
  | additional (otherContractorImpossible : Bool)
  | unforeseeable (diligentCouldNotForesee : Bool)
  /-- No condition of a substantial change; `reasons`: why they were not in the first contract. `conditionsForOtherBidders`: also when another classification would be needed; `balanceForContractor`: also when new units of work pass half of the first budget;
      `withinOtherContract`: the object belongs to another contract, present or future, whose file has been opened. -/
  | notSubstantial (conditionsForOtherBidders balanceForContractor withinOtherContract reasons : Bool)
  deriving DecidableEq, Repr

/-- [L:2017:9 art. 204] «podrán modificarse durante su vigencia hasta un máximo del veinte por ciento del precio inicial cuando en los pliegos de cláusulas administrativas particulares se hubiere advertido expresamente de esta posibilidad» «la modificación no podrá suponer el establecimiento de nuevos precios unitarios no previstos en el contrato» «En ningún caso los órganos de contratación podrán prever en el
    pliego de cláusulas administrativas particulares modificaciones que puedan alterar la naturaleza global del contrato inicial.»
    [L:2017:9 art. 205] «Que se limite a introducir las variaciones estrictamente indispensables» «Que la modificación no altere la naturaleza global del contrato.», a condition written for unforeseeable circumstances and not for additional services: for those `altersNature` is not used. «se hallen dentro del ámbito de otro contrato, actual o futuro» «del 50 por ciento de su precio inicial, IVA excluido» «del 15 por ciento del precio inicial del mismo, IVA excluido, si se trata del contrato de obras o de un 10 por ciento, IVA excluido, cuando se refiera a los demás contratos, o bien que supere el umbral que en función del tipo de contrato resulte de aplicación de
    entre los señalados en los artículos 20 a 23» [L:2017:9 art. 203] «Sin perjuicio de los supuestos previstos en esta Ley respecto a la sucesión en la persona del contratista, cesión del contrato, revisión de precios y ampliación del plazo de ejecución, los contratos administrativos solo podrán ser modificados por razones de interés público» «En cualesquiera otros supuestos, si fuese necesario que un contrato en vigor se ejecutase en forma distinta a la pactada, deberá procederse a su resolución» «sin perjuicio de lo dispuesto en el apartado 6 del artículo 213»
    `threshold`: value from which the kind of contract is harmonised. -/
def changeAllowed (c : Change) (works altersNature indispensable : Bool) (initialPrice sumOfChanges threshold : Nat) : Bool :=
  match c with
    | .foreseen clear newPrices => !altersNature && clear && !newPrices && decide (5 * sumOfChanges ≤ initialPrice)
    | .additional a => indispensable && a && decide (2 * sumOfChanges ≤ initialPrice)
    | .unforeseeable a => !altersNature && indispensable && a && decide (2 * sumOfChanges ≤ initialPrice)
    | .notSubstantial o b w r => !altersNature && indispensable && r && !o && !b && !w && decide (100 * sumOfChanges ≤ (if works then 15 else 10) * initialPrice) && decide (sumOfChanges ≤ threshold)

/-- No ground allows more than half of the initial price. -/
theorem never_more_than_half (c : Change) (w a i : Bool) (p s t : Nat) (h : changeAllowed c w a i p s t = true) : 2 * s ≤ p := by
  cases c <;> cases w <;> simp [changeAllowed] at h <;> omega

/-- Last day to publish the notice of a change, whatever its ground. [L:2017:9 art. 207] «deberán publicar en todo caso un anuncio de modificación en el perfil de contratante del órgano de contratación en el plazo de 5 días desde la aprobación de la misma» -/
def changeNoticeBy (p : Place) (approved : Date) : Date := calendarExpiry p approved 5

/-- Whether the contractor must accept a change under article 205; one foreseen in the clauses binds by the contract itself. [L:2017:9 art. 206] «serán obligatorias para los contratistas cuando impliquen, aislada o conjuntamente, una alteración en su cuantía que no exceda del 20 por ciento del precio inicial del contrato, IVA excluido» «previa conformidad por escrito del mismo, resolviéndose el contrato, en caso contrario» -/
def contractorBound (initialPrice sumOfChanges : NatCents) : Bool := decide (5 * sumOfChanges ≤ initialPrice)

/-- Between 20 % and 50 % an unforeseen change is allowed but needs the written consent of the contractor. -/
theorem consent_zone : changeAllowed (.unforeseeable true) true false true (euros 100000) (euros 35000) (euros 5404000) = true ∧ contractorBound (euros 100000) (euros 35000) = false := by decide

/-- What the contractor gets for a stop ordered by the administration; the claim is lost after a year. [L:2017:9 art. 208] «la Administración abonará al contratista los daños y perjuicios efectivamente sufridos por este» «Solo se indemnizarán los períodos de suspensión que estuvieran documentados en la correspondiente acta.» «se entenderá, salvo prueba en contrario, que se ha iniciado la suspensión en la fecha
    señalada por el contratista en su solicitud» «Salvo que el pliego que rija el contrato establezca otra cosa, dicho abono solo comprenderá» «El derecho a reclamar prescribe en un año contado desde que el contratista reciba la orden de reanudar la ejecución del contrato.» -/
def stopClaimBy (resumeOrder : Date) : Date := resumeOrder.addYears 1

/-! ## Transfer and subcontracting -/

/-- [L:2017:9 art. 214] «Que el órgano de contratación autorice, de forma previa y expresa, la cesión.» «Que el cedente tenga ejecutado al menos un 20 por 100 del importe del contrato» «No será de aplicación este requisito si la cesión se produce encontrándose el contratista en concurso» «Que el cesionario tenga capacidad para contratar con la Administración y la solvencia que resulte exigible» «Que la cesión se formalice, entre el
    adjudicatario y el cesionario, en escritura pública.» «cuando obedezca a una opción inequívoca de los pliegos» `foreseen`: the clauses open the transfer and it does not restrict competition. `insolvent`: also a contractor who told the court of negotiations with creditors. `doneShare`: part performed, or for a concession part of its duration, in basis points. -/
def transferValid (foreseen authorised insolvent transfereeFit publicDeed personalQualitiesDecisive : Bool) (doneShare : BasisPoints) : Bool :=
  foreseen && authorised && (insolvent || decide (2000 ≤ doneShare)) && transfereeFit && publicDeed && !personalQualitiesDecisive

/-- Silence grants the transfer. [L:2017:9 art. 214] «El plazo para la notificación de la resolución sobre la solicitud de autorización será de dos meses, trascurrido el cual deberá entenderse otorgada por silencio administrativo.» After a merger the contract goes on by itself: [L:2017:9 art. 98] «continuará el contrato vigente con la entidad absorbente o con la resultante de la fusión». -/
def transferGrantedOn (p : Place) (asked : Date) : Date := adminExpiry p asked (.months 2)

/-- Whether a subcontract is regular. [L:2017:9 art. 215] «El contratista podrá concertar con terceros la realización parcial de la prestación con sujeción a lo que dispongan los pliegos, salvo que» «el contratista deberá comunicar por escrito, tras la adjudicación del contrato y, a más tardar, cuando inicie la ejecución de este» «no podrán celebrarse hasta que transcurran veinte días desde que se hubiese cursado la
    notificación» «siempre que la Administración no hubiese notificado dentro de este plazo su oposición a los mismos» «En ningún caso podrá concertarse por el contratista la ejecución parcial del contrato con personas inhabilitadas para contratar» The act sets no share of the price above which subcontracting is forbidden. -/
def subcontractRegular (communicated barredSubcontractor criticalTask differsFromOffer urgentOrAuthorised opposed : Bool) (daysSinceNotice : Nat) : Bool :=
  communicated && !barredSubcontractor && !criticalTask && (!differsFromOffer || urgentOrAuthorised || (!opposed && decide (20 ≤ daysSinceNotice)))

/-- Highest penalty for an irregular subcontract, if the clauses say so. [L:2017:9 art. 215] «una penalidad de hasta un 50 por 100 del importe del subcontrato» -/
def subcontractPenaltyMax (subcontract : NatCents) : NatCents := subcontract / 2

/-- Whether the subcontractor may ask the administration for payment. [L:2017:9 art. 215] «Sin perjuicio de lo establecido en la disposición adicional quincuagésima primera los subcontratistas no tendrán acción directa frente a la Administración contratante» [L:2017:9 art. da-51] «Sin perjuicio de lo previsto en los artículos 216 y 217 y siempre que se cumplan las condiciones establecidas en el artículo 215, el órgano de contratación podrá prever en los pliegos de cláusulas administrativas, se realicen pagos directos a los subcontratistas» -/
def subcontractorMayAskAdministration (directPaymentInClauses : Bool) : Bool := directPaymentInClauses

/-- Last day on which the contractor may refuse what the subcontractor delivered; silence accepts. [L:2017:9 art. 216] «La aceptación deberá efectuarse en un plazo máximo de treinta días desde la entrega de los bienes o la prestación del servicio.» «En el caso de que no se realizase en dicho plazo, se entenderá que se han aceptado los bienes» -/
def subcontractorAcceptedBy (p : Place) (delivered : Date) : Date := calendarExpiry p delivered 30

/-! ## End of the contract -/

/-- Reception. [L:2017:9 art. 210] «un acto formal y positivo de recepción o conformidad dentro del mes siguiente a la entrega o realización del objeto del contrato, o en el plazo que se determine en el pliego»
    The guarantee time ends the liability «salvo los supuestos en que se establezca otro plazo en esta Ley o en otras normas»; «Se exceptúan del plazo de garantía aquellos contratos en que por su naturaleza o características no resulte necesario». The balance is paid within thirty days of the reception, «Excepto en los contratos de obras, que se regirán por lo dispuesto en el artículo 243»; «No obstante, si la Administración Pública recibe la factura con posterioridad a la fecha en que tiene lugar dicha recepción», from the filing of the invoice.
    [L:2017:9 art. 209] «Los contratos se extinguirán por su cumplimiento o por resolución» -/
def receptionBy (p : Place) (delivered : Date) (own : Option Date) : Date := own.getD (adminExpiry p delivered (.months 1))

/-- Return of the guarantee: two months after the end of the guarantee time; interest follows. `small`: small or medium firm, or a value under 1,000,000 € for works or 100,000 € for others.
    [L:2017:9 art. 111] «El acuerdo de devolución deberá adoptarse y notificarse al interesado en el plazo de dos meses desde la finalización del plazo de garantía.» «Transcurrido un año desde la fecha de terminación del contrato, y vencido el plazo de garantía, sin que la recepción formal y la liquidación hubiesen tenido lugar por causas no imputables al contratista» «el plazo se reducirá a seis meses»
    [L:2017:9 art. 110] «La garantía definitiva únicamente responderá de los siguientes conceptos» -/
def guaranteeBackBy (p : Place) (guaranteeEnds : Date) : Date := adminExpiry p guaranteeEnds (.months 2)
def guaranteeBackWithoutReception (small : Bool) (contractEnded guaranteeEnds : Date) : Date := Date.max guaranteeEnds (contractEnded.addMonths (if small then 6 else 12))

/-- Day on which the guarantee time of works begins: with the record of the reception, or before it when the works are in fact occupied or opened to the public because the contracting body so decided for exceptional reasons of public interest (`occupied`: that day). `none`: neither has happened, or the works were not in a state to be received.
    Of a part that is handed over by itself, the day of its own reception; but its share of the guarantee is given back early only where the clauses say so: [L:2017:9 art. 111] «cuando así se autorice expresamente en el pliego de cláusulas administrativas particulares»
    [L:2017:9 art. 243] «las dará por recibidas, levantándose la correspondiente acta y comenzando entonces el plazo de garantía» «Siempre que por razones excepcionales de interés público debidamente motivadas en el expediente el órgano de contratación acuerde la ocupación efectiva de las obras o su puesta en servicio para el uso público, aun sin el cumplimiento del acto formal de recepción, desde que concurran dichas circunstancias se producirán los efectos y consecuencias propios del acto de recepción de las obras» «Podrán ser objeto de recepción parcial aquellas partes de obra susceptibles de ser ejecutadas por fases que puedan ser entregadas al uso público» -/
def worksGuaranteeStarts (received occupied : Option Date) : Option Date :=
  match received, occupied with
  | some r, some o => some (Date.min r o)
  | some r, none => some r
  | none, o => o

/-- Whether the clauses may set a guarantee time of `months` for works. `noLastingUse`: soundings without result, dredging and the like. `specialCase`: which cases are special the article does not say.
    [L:2017:9 art. 243] «El plazo de garantía se establecerá en el pliego de cláusulas administrativas particulares atendiendo a la naturaleza y complejidad de la obra y no podrá ser inferior a un año salvo casos especiales.» «en aquellas obras cuya perduración no tenga finalidad práctica como las de sondeos y prospecciones que hayan resultado infructuosas o que por su naturaleza exijan trabajos que excedan el concepto de mera conservación como los de dragados no se exigirá plazo de garantía» -/
def worksGuaranteeAllowed (noLastingUse : Bool) (specialCase : Finding) (months : Nat) : Option Bool :=
  if noLastingUse || 12 ≤ months then some true else specialCase.decide true false

/-- Last day of the guarantee time. Reading adopted: it is a time of the contract, counted from date to date, and no term of a procedure that a holiday would lengthen. -/
def worksGuaranteeEnds (starts : Date) (months : Nat) : Date := civilExpiry starts (.months months)

/-- The report of the director of the works belongs to the fifteen days before the end. [L:2017:9 art. 243] «Dentro del plazo de quince días anteriores al cumplimiento del plazo de garantía, el director facultativo de la obra, de oficio o a instancia del contratista, redactará un informe sobre el estado de las obras.» -/
def directorsReportInTime (ends report : Date) : Bool := decide (ends.addDays (-15) ≤ report) && decide (report ≤ ends)

inductive AfterReport where
  /-- Free of liability save for hidden defects (`hiddenDefectClaim`); guarantee returned, contract settled, what is owed paid in sixty days. -/
  | released
  /-- The contractor mends the works in the time that he is given and goes on looking after them, unpaid. -/
  | mendsUnpaid
  deriving DecidableEq, Repr

/-- What follows from the report. [L:2017:9 art. 243] «Si este fuera favorable, el contratista quedará exonerado de toda responsabilidad, salvo lo dispuesto en el artículo siguiente, procediéndose a la devolución o cancelación de la garantía, a la liquidación del contrato y, en su caso, al pago de las obligaciones pendientes que deberá efectuarse en el plazo de sesenta días.» «los defectos observados se debiesen a deficiencias en la ejecución de la obra y no al uso de lo construido»
    «concediéndole un plazo para ello durante el cual continuará encargado de la conservación de las obras, sin derecho a percibir cantidad alguna por ampliación del plazo de garantía»
    `none`: a report that is not favourable because of the use made of the works; for it the article names no consequence. -/
def afterReport (favourable defectsFromExecution : Bool) : Option AfterReport :=
  if favourable then some .released else if defectsFromExecution then some .mendsUnpaid else none

/-- Last day to approve the final certificate of the works. `complexMonths`: the longer time that the clauses give because settling and measuring are especially complex.
    [L:2017:9 art. 243] «Dentro del plazo de tres meses contados a partir de la recepción, el órgano de contratación deberá aprobar la certificación final de las obras ejecutadas» «obras cuyo valor estimado supere los doce millones de euros en las que las operaciones de liquidación y medición fueran especialmente complejas» «siempre que no supere en ningún caso los cinco meses» -/
def finalCertificateBy (p : Place) (received : Date) (estimatedValue : NatCents) (complexMonths : Option Nat) : Date :=
  adminExpiry p received (.months (match complexMonths with
    | some m => if euros 12000000 < estimatedValue then max 3 (min 5 m) else 3
    | none => 3))

/-- FINDING: a report that is not favourable because of wear by the users, and not of bad work, leads nowhere: the contractor is neither freed nor told to mend. -/
theorem worn_by_use_is_not_foreseen : afterReport false false = none ∧ afterReport false true = some .mendsUnpaid ∧ afterReport true false = some .released := by decide

/-- A school opened to the pupils on 7 September 2026 and formally received on 2 November: a guarantee of a year ends on 7 September 2027, and the report is due from 23 August. Six months are allowed only in a special case. -/
theorem works_guarantee_example :
    (worksGuaranteeStarts (some ⟨2026, 11, 2⟩) (some ⟨2026, 9, 7⟩)).map (worksGuaranteeEnds · 12) = some ⟨2027, 9, 7⟩ ∧ directorsReportInTime ⟨2027, 9, 7⟩ ⟨2027, 8, 23⟩ = true ∧
    directorsReportInTime ⟨2027, 9, 7⟩ ⟨2027, 8, 22⟩ = false ∧ worksGuaranteeAllowed false .denied 6 = some false ∧ worksGuaranteeAllowed false .established 6 = some true ∧
    worksGuaranteeAllowed true .denied 0 = some true ∧ finalCertificateBy .plain ⟨2026, 11, 2⟩ (euros 5000000) (some 5) = ⟨2027, 2, 2⟩ := by decide

/-- Works: guarantee time of a year at least, fifteen years for hidden defects, action within two years of the damage. [L:2017:9 art. 243] «no podrá ser inferior a un año salvo casos especiales» «No obstante, en aquellas obras cuya perduración no tenga finalidad práctica» «no se exigirá plazo de garantía» «salvo lo dispuesto en el artículo siguiente»
    [L:2017:9 art. 244] «debido a incumplimiento del contrato por parte del contratista, responderá este de los daños y perjuicios que se produzcan o se manifiesten durante un plazo de quince años a contar desde la recepción» «prescribirán en el plazo de dos años a contar desde que se produzcan o se manifiesten dichos daños, sin perjuicio de las acciones que puedan subsistir» `structural`: material damage by defects of foundation, supports, beams, load-bearing walls and the like, for which the article asks no breach: «que comprometan directamente la resistencia mecánica y la estabilidad de la
    construcción». For the first kind the time of guarantee must have passed and the work be ruined or gravely damaged. -/
def hiddenDefectClaim (breach structural : Bool) (received appeared claimed : Date) : Bool := (breach || structural) && decide (appeared ≤ received.addYears 15) && decide (claimed ≤ appeared.addYears 2)

/-- A crack that shows in the last month of the fifteen years can be claimed in the seventeenth year. -/
theorem claim_after_fifteen_years : hiddenDefectClaim true false ⟨2011, 6, 1⟩ ⟨2026, 5, 15⟩ ⟨2028, 5, 10⟩ = true ∧ hiddenDefectClaim false true ⟨2011, 6, 1⟩ ⟨2026, 5, 15⟩ ⟨2028, 5, 10⟩ = true ∧
    hiddenDefectClaim true false ⟨2011, 6, 1⟩ ⟨2026, 6, 2⟩ ⟨2026, 6, 3⟩ = false := by decide

/-- Grounds of termination of [L:2017:9 art. 211] «La muerte o incapacidad sobrevenida del contratista individual o la extinción de la personalidad jurídica de la sociedad contratista, sin perjuicio de lo previsto en el artículo 98» «La declaración de concurso o la declaración de insolvencia en cualquier otro procedimiento.» «El mutuo acuerdo entre la Administración y el contratista.» «La demora en el cumplimiento de los plazos por
    parte del contratista.» «El incumplimiento de la obligación principal del contrato.» «El impago, durante la ejecución del contrato, de los salarios» «El incumplimiento grave de las obligaciones relacionadas con el principio de igualdad de retribución entre mujeres y hombres» and of [L:2017:9 art. 245] «El desistimiento.» -/
inductive End where
  | deathOrExtinction | insolvency | mutual | contractorDelay | latePayment | breachByContractor | impossibleOrChangeRefused | wagesUnpaid
  /-- From 19 November 2026. -/
  | unequalPay
  /-- Works only: the check of the layout on the ground is put off without reason. -/
  | layoutCheckDelayed
  /-- The administration gives up, or stops the start for more than four months. -/
  | withdrawnBeforeStart
  /-- The administration gives up after the start, or stops the contract for more than eight months. -/
  | withdrawnAfterStart
  deriving DecidableEq, Repr

/-- Who may bring it about; [L:2017:9 art. 212] «En los restantes casos, la resolución podrá instarse por aquella parte a la que no le sea imputable la circunstancia que diera lugar a la misma.» «solo se acordará, con carácter general, a instancia de los representantes de los trabajadores en la empresa contratista» «podrá iniciarse de oficio por el órgano de contratación o a instancia de la representación legal de las personas
    trabajadoras» «La resolución por mutuo acuerdo solo podrá tener lugar cuando no concurra otra causa de resolución que sea imputable al contratista» In an insolvency «la Administración potestativamente continuará el contrato si razones de interés público así lo aconsejan». -/
inductive Mover where
  | administration | contractor
  /-- Only the two together. -/
  | both
  /-- Each of the two: here either the administration gives up, or the contractor asks for the end after the long stop; and nobody is at fault when the performance has become impossible. -/
  | either
  | workersRepresentatives | administrationOrWorkers
  deriving DecidableEq, Repr

def End.mover : End → Mover
  | .latePayment | .layoutCheckDelayed => .contractor
  | .mutual => .both
  | .withdrawnBeforeStart | .withdrawnAfterStart | .impossibleOrChangeRefused => .either
  | .wagesUnpaid => .workersRepresentatives
  | .unequalPay => .administrationOrWorkers
  | _ => .administration

/-- When the administration may act by itself for unpaid wages. `transferable`: the workers are of those whom a new contractor must take over.
    [L:2017:9 art. 212] «excepto cuando los trabajadores afectados por el impago de salarios sean trabajadores en los que procediera la subrogación de conformidad con el artículo 130 y el importe de los salarios adeudados por la empresa contratista supere el 5 por ciento del precio de adjudicación del contrato» -/
def wagesEndExOfficio (transferable : Bool) (owed awardPrice : NatCents) : Bool := transferable && decide (awardPrice < 20 * owed)

/-- A delay that ends the contract in any case, in days. [L:2017:9 art. 211] «En todo caso el retraso injustificado sobre el plan de trabajos establecido en el pliego o en el contrato, en cualquier actividad, por un plazo superior a un tercio del plazo de duración inicial del contrato, incluidas las posibles prórrogas.» -/
def delayBeyondAThird (delay initialWithExtensions : Nat) : Bool := decide (initialWithExtensions < 3 * delay)

theorem ends_example : wagesEndExOfficio true (euros 5000) (euros 100000) = false ∧ wagesEndExOfficio true (euros 5001) (euros 100000) = true ∧
    delayBeyondAThird 100 300 = false ∧ delayBeyondAThird 101 300 = true := by decide

/-- Whether unequal pay is a ground: only from the day on which letter j is in force. `finalDecision`: discrimination of workers on the contract found by a final decision; `repeated`: repeated breach of pay transparency after a demand. -/
def unequalPayGround (today : Date) (finalDecision repeated : Bool) : Bool := decide (⟨2026, 11, 19⟩ ≤ today) && (finalDecision || repeated)

/-- Compensation of the contractor, a flat share: `price` award price, `undone` value of the part not performed, both without value added tax; `none`: no flat rate, damages by general rules or nothing.
    [L:2017:9 art. 213] «el contratista tendrá derecho a una indemnización del 3 por ciento del importe de la prestación dejada de realizar, salvo que la causa sea imputable al contratista o este rechace la modificación contractual propuesta por la Administración al amparo del artículo 205»
    [L:2017:9 art. 246] «una indemnización equivalente al 2 por cien del precio de la adjudicación, IVA excluido» «una indemnización del 3 por cien del precio de adjudicación, IVA excluido» «al 6 por cien del precio de adjudicación del contrato de las obras dejadas de realizar en concepto de beneficio industrial, IVA excluido»
    [L:2017:9 art. 307] «una indemnización del 3 por ciento del precio de la adjudicación del contrato» «el 6 por ciento del precio de adjudicación del contrato de los suministros dejados de realizar» [L:2017:9 art. 313] «una indemnización del 3 por ciento del precio de adjudicación del contrato, IVA excluido» «el 6 por ciento del precio de adjudicación del contrato de los servicios dejados de prestar»
    [L:2017:9 art. 306] «por plazo superior a cuatro meses a partir de la fecha señalada en el contrato para la entrega salvo que en el pliego se señale otro menor» «por un plazo superior a ocho meses acordada por la Administración, salvo que en el pliego se señale otro menor» [L:2017:9 art. 313] «La resolución del contrato dará derecho al contratista, en todo caso, a percibir el precio» «por plazo superior a cuatro meses a partir de la fecha
    señalada en el mismo para su comienzo, salvo que en el pliego se señale otro menor» «por plazo superior a ocho meses acordada por el órgano de contratación, salvo que en el pliego se señale otro menor» -/
def End.flatCompensation (e : End) (contractorRefusedOrAtFault : Bool) (price undone : NatCents) : Option NatCents :=
  match e with
  | .layoutCheckDelayed => some (applyBpsHalfUp price 200)
  | .withdrawnBeforeStart => some (applyBpsHalfUp price 300)
  | .withdrawnAfterStart => some (applyBpsHalfUp undone 600)
  | .impossibleOrChangeRefused => if contractorRefusedOrAtFault then none else some (applyBpsHalfUp undone 300)
  | _ => none

/-- For a contract of 200,000 € the administration can withdraw the day before the start for 6,000 €; when more than half is done, withdrawal is cheaper still. -/
theorem price_of_withdrawal :
    End.flatCompensation .withdrawnBeforeStart false (euros 200000) (euros 200000) = some (euros 6000) ∧
    End.flatCompensation .withdrawnAfterStart false (euros 200000) (euros 200000) = some (euros 12000) ∧
    End.flatCompensation .withdrawnAfterStart false (euros 200000) (euros 90000) = some (euros 5400) := by decide

/-- What the contractor owes who is to blame: the guarantee is seized and the rest of the damage paid. [L:2017:9 art. 213] «le será incautada la garantía y deberá, además, indemnizar a la Administración los daños y perjuicios ocasionados en lo que excedan del importe de la garantía incautada» Hence the administration keeps the whole guarantee also when the damage is smaller. -/
def contractorPays (guarantee damage : NatCents) : NatCents := max guarantee damage

/-- Whether several grounds are weighed: the first in time decides. [L:2017:9 art. 211] «deberá atenderse a la que haya aparecido con prioridad en el tiempo» -/
def decisiveGround (first _second : End) : End := first

/-! ## Concessions -/

/-- Whether the economic balance must be restored. [L:2017:9 art. 270] «Cuando la Administración realice una modificación» «Cuando actuaciones de la Administración Pública concedente, por su carácter obligatorio para el concesionario determinaran de forma directa la ruptura sustancial de la economía del contrato.» «únicamente procederá el restablecimiento del equilibrio económico del contrato cuando causas de fuerza mayor» «no existirá derecho al
    restablecimiento del equilibrio económico financiero por incumplimiento de las previsiones de la demanda» [L:2017:9 art. 290] «Cuando la Administración realice una modificación de las señaladas en el apartado 1 del presente artículo» -/
inductive Shock where
  | change | actOfGrantor | forceMajeure | lowDemand | otherAuthority
  deriving DecidableEq, Repr

def Shock.restored (s : Shock) (breaksEconomySubstantially : Bool) : Bool :=
  match s with
  | .change => true
  | .actOfGrantor | .forceMajeure => breaksEconomySubstantially
  | .lowDemand | .otherAuthority => false

/-- However ruinous, low demand is the risk of the concessionaire. -/
theorem demand_is_own_risk (b : Bool) : Shock.lowDemand.restored b = false := rfl

/-- Longest duration in months after a restoring extension. [L:2017:9 art. 270] «podrá prorrogarse el plazo de la concesión por un período que no exceda de un 15 por ciento de su duración inicial» only «siempre que la retribución del concesionario proviniere en más de un 50 por ciento de tarifas abonadas por los usuarios».
    [L:2017:9 art. 290] «podrá ampliarse el plazo del contrato por un período que no exceda de un 15 por ciento de su duración inicial, respetando los límites máximos de duración previstos legalmente» The limit of the general maximum is written only for service concessions. Reading adopted: a works concession may pass it, although article 29.6 counts extensions into the forty years. After a change ordered by the administration itself the term is not
    extended, only the money is. `mostlyFromUsers`: tariffs of the users give more than half of the income, asked only in works concessions. -/
def extendedConcession (works : Bool) (shock : Shock) (mostlyFromUsers : Bool) (initialMonths maximumMonths : Nat) : Nat :=
  let longest := initialMonths + initialMonths * 15 / 100
  if !(shock == .actOfGrantor || shock == .forceMajeure) || (works && !mostlyFromUsers) then initialMonths
  else if works then longest else max initialMonths (min longest maximumMonths)

/-- A works concession of forty years may reach forty-six; a service concession of twenty-five stays at twenty-five. -/
theorem works_beyond_the_maximum : extendedConcession true .forceMajeure true 480 480 = 552 ∧ extendedConcession false .forceMajeure true 300 300 = 300 ∧
    extendedConcession true .change true 480 480 = 480 ∧ extendedConcession true .forceMajeure false 480 480 = 480 := by decide

/-- FINDING: the rules on the longer term name the wrong paragraph. They allow it in the case of letter b) and in that of the last subparagraph of the paragraph before; but that last subparagraph is the one that denies any restoration for low demand, while force majeure stands in the one before it. Reading adopted: force majeure is meant.
    [L:2017:9 art. 270] «en los casos previstos en la letra b) y en el último párrafo del apartado 2 anterior» «En todo caso, no existirá derecho al restablecimiento del equilibrio económico financiero por incumplimiento de las previsiones de la demanda»
    [L:2017:9 art. 290] «en los casos previstos en la letra b) y en el último párrafo del apartado anterior» -/
theorem last_subparagraph_grants_nothing (b w u : Bool) (i m : Nat) : Shock.lowDemand.restored b = false ∧ extendedConcession w .lowDemand u i m = i := ⟨rfl, rfl⟩

/-- Buy-back needs more than public interest. [L:2017:9 art. 279] «El rescate de la concesión requerirá además la acreditación de que dicha gestión directa es más eficaz y eficiente que la concesional.» [L:2017:9 art. 294] «El rescate del servicio por la Administración para su gestión directa por razones de interés público.» In a concession delay of the contractor and late payment are no general grounds: [L:2017:9 art. 279] «con la excepción de las contempladas en
    sus letras d) y e)». -/
def buyBackLawful (publicInterest directlyManaged moreEfficient : Finding) : Option Bool :=
  match publicInterest.decide true false, directlyManaged.decide true false, moreEfficient.decide true false with
  | some a, some b, some c => some (a && b && c)
  | some false, _, _ | _, some false, _ | _, _, some false => some false
  | _, _, _ => none

end SpanishLaw.Public.ProcurementPerformance
