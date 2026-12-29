import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Infringements and penalties in the investment services law

Gravity of the breaches that touch clients, the highest fines, managers, limitation, criminal proceedings, those who report infringements, and the breaches and fines on crypto-assets.
Market abuse has its own scale in `MarketAbuse`.

COVERS L:2023:6 268, 271, 273-277, 289-290, 293, 307, 310-314, 323, 326-327, 329, 331, 334-336
LEFT OUT L:2023:6 268: list of the rules that count as discipline of the market
LEFT OUT L:2023:6 273-277: contents and handling of reports, data protection, pardon of fines beyond what is modelled
LEFT OUT L:2023:6 289, 290: breaches that do not touch clients or organisation of firms
LEFT OUT L:2023:6 310: small breaches of EU regulations on rating, derivatives and indices
LEFT OUT L:2023:6 312, 313: suspension, withdrawal of the authorisation and other penalties beside the fine
LEFT OUT L:2023:6 314: group turnover
LEFT OUT L:2023:6 327: special amounts under the EU rules on capital and depositories
LEFT OUT L:2023:6 329: the weighing of the amount within the limits, left to the authority
LEFT OUT L:2023:6 334, 336: delay or anonymity of a publication, publication of the opening of proceedings
LEFT OUT L:2023:6 291: prudential breaches but for papers not sent
LEFT OUT L:2023:6 307: the articles of the EU regulation one by one, by draft numbers
LEFT OUT L:2023:6 323: other measures beside the fine
LEFT OUT L:2023:6 279-288, 292, 294-296, 298-306, 308, 309, 315-322, 324, 325, 328, 330, 332, 333, 337: other markets and EU regulations
-/

namespace SpanishLaw.Business.InvestmentSanctions

open SpanishLaw.Core

inductive Gravity where
  | light
  | grave
  | veryGrave
  deriving DecidableEq, Repr

/-- Rank, to compare. -/
def Gravity.rank : Gravity → Nat
  | .light => 0
  | .grave => 1
  | .veryGrave => 2

/-! ## Infringements -/

inductive Breach where
  /-- Investment services without authorisation. [L:2023:6 art. 289] «El incumplimiento de la reserva de actividad prevista en los artículos 129 y 183.» -/
  | unauthorisedServices
  /-- [L:2023:6 art. 289] «de actividades sin autorización o, en general, ajenas a su objeto social» by an investment firm. -/
  | outsideOwnAuthorisation
  /-- [L:2023:6 art. 289] «por medio de declaraciones falsas» -/
  | authorisationByFalsehood
  /-- [L:2023:6 art. 289] «El uso indebido de las denominaciones a las que se refiere el artículo 129.2.» -/
  | reservedNameMisused
  /-- [L:2023:6 art. 293] «las obligaciones previstas en los artículos 197 y 200 a 208 sobre determinadas normas de conducta» or no register of contracts. -/
  | conductRules
  /-- [L:2023:6 art. 293] «La ausencia de un departamento o servicio de atención a la clientela.» -/
  | noCustomerService
  /-- [L:2023:6 art. 290] «El mal funcionamiento del departamento o servicio de atención a la clientela.» -/
  | badCustomerService
  /-- [L:2023:6 art. 293] «La falta de políticas de gestión y ejecución de órdenes de clientes, así como su inaplicación, o su aplicación sin haber obtenido el consentimiento previo de clientes.» -/
  | executionPolicy
  /-- [L:2023:6 art. 293] «obtener la confirmación expresa de que la empresa, que cumple con lo dispuesto en el artículo 196.2, accede a ser tratada como una contraparte elegible» -/
  | eligibleCounterparties
  /-- [L:2023:6 art. 293] «obligaciones establecidas en el artículo 209» (subordinated instruments to retail clients). -/
  | subordinatedToRetail
  /-- [L:2023:6 art. 293] «obligaciones establecidas en los artículos 214 a 217» (independent advice, linked sales, incentives and portfolio management). -/
  | adviceIncentivesPortfolio
  /-- [L:2023:6 art. 290] «las obligaciones sobre el diseño y distribución de productos previstas en el artículo 199» -/
  | productGovernance
  /-- [L:2023:6 art. 290] «La realización de publicidad con infracción de los artículos 246.1, 246.2 y 247» -/
  | advertising
  /-- [L:2023:6 art. 290] «La publicación de anuncios, o de resultados destacados de modo remunerado, de servicios de inversión en buscadores de internet, redes sociales y medios de comunicación sin realizar las comprobaciones» -/
  | platformWithoutCheck
  /-- Records and books with essential defects. [L:2023:6 art. 290] «con vicios o irregularidades esenciales que impidan conocer la situación patrimonial y financiera de la entidad» -/
  | booksDefective
  /-- Organisation, corporate governance, staff pay. [L:2023:6 art. 290] «de los requisitos de organización previstos en el artículo 176» «y de las obligaciones en materia de remuneraciones previstas en el artículo 213» -/
  | organisationOrPay
  /-- One breach of the conduct rules within the relation with one client. [L:2023:6 art. 310] «El incumplimiento singular en el marco de una relación de clientela de las normas de conducta previstas en el Capítulo I del Título VIII.» -/
  | singularConductBreach
  /-- Papers and data not sent to the commission in time. An investment firm: [L:2023:6 art. 291] «La falta de remisión por las empresas de servicios de inversión a la CNMV de cuantos datos o documentos deban remitirle» «se entenderá, asimismo, como falta de remisión, la remisión fuera del plazo» Others: [L:2023:6 art. 310] «La falta de remisión a la CNMV, en el plazo establecido en las normas u otorgado por esta, de cuantos documentos» -/
  | lateDocuments (byInvestmentFirm solvencyHardToJudge : Bool)
  deriving DecidableEq, Repr

/-- `occasional`: the breach is merely occasional or isolated. [L:2023:6 art. 293] «Las infracciones recogidas en los apartados 1.a), b) y e) serán muy graves en todos los supuestos.» «se considerarán muy graves cuando el incumplimiento no sea meramente ocasional o aislado, y graves cuando el incumplimiento sea ocasional, aislado o deficiente» [L:2023:6 art. 289] «Las infracciones recogidas en los apartados 1.b), e) y g) serán muy graves en todos los
    supuestos. b) Las infracciones recogidas en los apartados 1.h), i), j) y k) serán graves en todos los supuestos.» [L:2023:6 art. 290] «Las infracciones recogidas en los apartados 1.a), c) y d) serán muy graves en todos los supuestos.» «Las infracciones recogidas en los apartados 1.e) y g) serán graves en todos los supuestos.» «La infracción recogida en la letra n) se considerará muy grave.» «sin perjuicio de lo dispuesto en los
    artículos 286 a 302» [L:2023:6 art. 291] «La infracción recogida en el apartado 1.g) será muy grave cuando con el incumplimiento se dificulte la apreciación de la solvencia de la entidad» «y grave cuando no concurra esta circunstancia» [L:2023:6 art. 310] «que no constituyan infracción grave o muy grave conforme a lo dispuesto en la subsección anterior» -/
def Breach.gravity (b : Breach) (occasional : Bool) : Gravity :=
  match b with
  | .unauthorisedServices | .authorisationByFalsehood | .conductRules | .noCustomerService | .subordinatedToRetail | .platformWithoutCheck | .booksDefective => .veryGrave
  | .reservedNameMisused | .badCustomerService => .grave
  | .outsideOwnAuthorisation | .executionPolicy | .eligibleCounterparties | .adviceIncentivesPortfolio | .productGovernance | .advertising | .organisationOrPay =>
      if occasional then .grave else .veryGrave
  | .lateDocuments true hard => if hard then .veryGrave else .grave
  | .singularConductBreach | .lateDocuments false _ => .light

/-! ## Fines -/

/-- The figures on which the limit depends. -/
structure Offender where
  grossBenefit : NatCents
  /-- Counts for very grave breaches only. -/
  lossAvoided : NatCents
  ownFunds : NatCents
  /-- Own or others' funds used in the breach. -/
  fundsUsed : NatCents
  turnover : NatCents
  deriving DecidableEq, Repr

/-- Highest fine: the greatest of the amounts. [L:2023:6 art. 312] «El quíntuplo del beneficio bruto obtenido o de la pérdida evitada como consecuencia de los actos u omisiones en que consista la infracción, b) el cinco por ciento de los recursos propios de la entidad infractora, c) el cinco por ciento de los fondos totales, propios o ajenos, utilizados en la infracción, d) el diez por ciento del volumen de negocios total anual de la entidad infractora»
    «e) 5 000 000 de euros» [L:2023:6 art. 313] «El triple del beneficio bruto obtenido como consecuencia de los actos u omisiones en que consista la infracción, b) el 2 por ciento de los recursos propios de la entidad infractora, c) el 2 por ciento de los fondos totales, propios o ajenos, utilizados en la infracción, o d) 300 000 euros» [L:2023:6 art. 326] «multa por importe de hasta 30 000 euros» -/
def fineCap (g : Gravity) (o : Offender) : NatCents :=
  match g with
  | .veryGrave => max (5 * max o.grossBenefit o.lossAvoided) (max (applyBpsFloor o.ownFunds 500) (max (applyBpsFloor o.fundsUsed 500) (max (applyBpsFloor o.turnover 1000) (euros 5000000))))
  | .grave => max (3 * o.grossBenefit) (max (applyBpsFloor o.ownFunds 200) (max (applyBpsFloor o.fundsUsed 200) (euros 300000)))
  | .light => euros 30000

/-- Lowest fine for services without authorisation, where all the income counts as benefit. [L:2023:6 art. 312] «entendiendo en este caso por beneficio bruto, los ingresos obtenidos por el infractor en el desarrollo de la actividad reservada, sin que la multa pueda ser inferior a 600 000 euros» -/
def fineFloor (b : Breach) : NatCents := if b = .unauthorisedServices then euros 600000 else 0

/-- Very grave breach of the transparency and takeover chapters. [L:2023:6 art. 314] «10 000 000 de euros o el cinco por ciento de su volumen de negocios anual total» «El doble del importe de los beneficios obtenidos o de las pérdidas evitadas gracias al incumplimiento» «2 000 000 de euros, o el doble del importe de los beneficios obtenidos» -/
def transparencyFineCap (naturalPerson : Bool) (turnover benefit : NatCents) : NatCents :=
  if naturalPerson then max (euros 2000000) (2 * benefit) else max (euros 10000000) (max (applyBpsFloor turnover 500) (2 * benefit))

/-- Fine of a manager beside that of the firm. [L:2023:6 art. 327] «Multa por importe de hasta 400 000 euros en el supuesto de infracciones muy graves y hasta 250 000 euros en el supuesto de infracciones graves.» None for light breaches. -/
def managerFineCap : Gravity → Option NatCents
  | .veryGrave => some (euros 400000)
  | .grave => some (euros 250000)
  | .light => none

/-- When a manager answers for a grave or very grave breach of the firm. -/
structure Manager where
  /-- Imputable to his intent or negligence. -/
  atFault : Bool
  /-- Absent from the meeting with good cause, or voted against or recorded his dissent. -/
  absentWithCauseOrDissented : Bool
  /-- The breach is due only to executive committees, delegated directors, general managers or the like. -/
  onlyExecutivesResponsible : Bool
  deriving DecidableEq, Repr

/-- [L:2023:6 art. 268] «No obstante lo dispuesto en el párrafo anterior, serán considerados responsables de las infracciones muy graves o graves cometidas por las entidades, quienes ostenten en ellas cargos de administración o dirección, salvo en los siguientes casos: a) Cuando quienes formen parte de órganos colegiados de administración no hubieran asistido por causa justificada a las reuniones correspondientes o hubieren votado en contra o salvado su
    voto» -/
def Manager.answers (m : Manager) : Bool := m.atFault || !(m.absentWithCauseOrDissented || m.onlyExecutivesResponsible)

/-! ## Limitation -/

/-- [L:2023:6 art. 311] «Las infracciones muy graves prescribirán a los cinco años, las graves a los cuatro años y las leves a los dos años.» -/
def limitationYears : Gravity → Nat
  | .veryGrave => 5
  | .grave => 4
  | .light => 2

/-- From when: [L:2023:6 art. 311] «desde el día en que la infracción hubiera sido cometida» and for a continued activity «la de finalización de la actividad o la del último acto con el que la infracción se consume». The last day on which proceedings can still be opened with notice to the person. «reiniciándose el plazo de prescripción si el expediente sancionador permaneciera paralizado durante tres meses por causa no imputable» -/
def limitationEnds (g : Gravity) (committedOrLastAct : Date) : Date := civilExpiry committedOrLastAct (.years (limitationYears g))

/-- An order in place of proceedings, for light breaches only. [L:2023:6 art. 331] «requerir al presunto responsable para que en un plazo de 30 días: a) Adopte las medidas oportunas para evitar la continuidad o reiteración de la conducta, b) indemnice, si los hubiera, los perjuicios patrimoniales causados con su conducta a los inversores» -/
def warningPossible (g : Gravity) (publicInterestUntouched : Bool) : Bool := decide (g = .light) && publicInterestUntouched

/-- [L:2023:6 art. 271] «se acordará la suspensión del procedimiento administrativo sancionador hasta que recaiga pronunciamiento judicial firme» «No cabe imponer sanción administrativa cuando haya recaído sanción penal y exista identidad de» person, facts and ground. -/
def administrativePenaltyPossible (criminalPenalty identity : Bool) (criminalPending : Bool) : Bool := !criminalPending && !(criminalPenalty && identity)

/-! ## Crypto-assets -/

/-- Letters of article 307.1, which punish breaches of the EU regulation on markets in crypto-assets. [L:2023:6 art. df-15] «Los artículos 307 y 323 entrarán en vigor cuando lo haga el Reglamento (UE) del Parlamento Europeo y del Consejo, relativo a los mercados de criptoactivos» That day is not in the Spanish text: the caller must know it. -/
inductive CryptoBreach where
  /-- a) Issue and public offer of other crypto-assets. -/
  | offer
  /-- b) Asset-referenced tokens. -/
  | assetReferenced
  /-- c) Electronic money tokens. -/
  | electronicMoney
  /-- d) Providers of services: authorisation, custody, exchange, advice and others. -/
  | services
  /-- e) 1.º No systems against market abuse. -/
  | abuseSystems
  /-- e) 2.º Inside information not disclosed (article 77). -/
  | insideInformationNotDisclosed
  /-- e) 3.º to 5.º Insider dealing, unlawful disclosure, manipulation (articles 78 to 80). -/
  | abuse
  /-- f) No cooperation with an inquiry. -/
  | noCooperation
  deriving DecidableEq, Repr

def CryptoBreach.letterE : CryptoBreach → Bool
  | .abuseSystems | .insideInformationNotDisclosed | .abuse => true
  | _ => false

/-- What makes a crypto breach very grave. -/
structure CryptoAggravation where
  /-- Primary market gravely endangered. -/
  marketEndangered : Bool
  /-- Placed otherwise than advertised, with facts left out or false. -/
  placedAgainstAdvertising : Bool
  /-- Provider without authorisation, or outside its object, and not merely now and then. -/
  unauthorisedNotOccasional : Bool
  deriving DecidableEq, Repr

/-- Never light. [L:2023:6 art. 307] «Se considerarán infracciones graves los incumplimientos» «Las infracciones tipificadas en las letras a), b), c), d) y f) del apartado anterior se considerarán muy graves cuando se den las siguientes circunstancias» «cuando se realice la colocación de emisiones de criptoactivos sin atenerse a las condiciones básicas publicitadas» «el ejercicio, no meramente ocasional o aislado, por los proveedores de servicios de criptoactivos de actividades sin autorización o, en general, ajenas a su objeto social»
    Reading adopted: any one of the circumstances is enough, each of them describing a different breach. -/
def CryptoBreach.gravity (b : CryptoBreach) (a : CryptoAggravation) : Gravity :=
  if !b.letterE && (a.marketEndangered || a.placedAgainstAdvertising || (b == .services && a.unauthorisedNotOccasional)) then .veryGrave else .grave

/-- Highest fine; `none` where article 323 names no sum. `gain`: benefit or loss avoided, `none` if it cannot be reckoned; `turnover`: `none` for a natural person.
    [L:2023:6 art. 323] «el doble de los beneficios obtenidos o de las pérdidas evitadas como resultado de la infracción, en caso de que puedan determinarse» «en el caso de una persona física, 700 000 euros» «5 000 000 de euros» «el tres por ciento de su volumen de negocios total» «el doce y medio por ciento de su volumen de negocios total» «el cinco por ciento de su volumen de negocios total»
    «el triple de los beneficios obtenidos o de las pérdidas evitadas con la infracción» «1 000 000 de euros para las infracciones del artículo 77 y 5 000 000 de euros para las infracciones de los artículos 78 a 80 del Reglamento» «2 500 000 de euros o del dos por ciento de su volumen de negocios total» «15 000 000 de euros o el quince por ciento de su volumen de negocios total» -/
def cryptoFineCap (b : CryptoBreach) (g : Gravity) (gain turnover : Option NatCents) : Option NatCents :=
  let withGain (times : Nat) (sum : NatCents) : NatCents := max sum (times * gain.getD 0)
  match b, g, turnover with
  | _, .light, _ => none
  | .abuseSystems, _, _ => gain.map (3 * ·)
  | .insideInformationNotDisclosed, _, none => some (withGain 3 (euros 1000000))
  | .insideInformationNotDisclosed, _, some t => some (withGain 3 (max (euros 2500000) (applyBpsFloor t 200)))
  | .abuse, _, none => some (withGain 3 (euros 5000000))
  | .abuse, _, some t => some (withGain 3 (max (euros 15000000) (applyBpsFloor t 1500)))
  | _, .grave, none => some (withGain 2 (euros 700000))
  | _, .grave, some _ => gain.map (2 * ·)
  | _, .veryGrave, none => some (euros 700000)
  | b, .veryGrave, some t =>
    let rate := match b with
      | .offer => 300
      | .assetReferenced | .electronicMoney => 1250
      | .services => 500
      | _ => 0
    some (max (euros 5000000) (applyBpsFloor t rate))

/-- FINDING: a company that commits a grave crypto breach whose gain cannot be reckoned faces no fine by article 323: the fixed sum there is for natural persons only. -/
theorem crypto_company_without_sum (t : NatCents) : cryptoFineCap .offer .grave none (some t) = none ∧ cryptoFineCap .offer .grave none none = some (euros 700000) := by
  constructor <;> rfl

/-- FINDING: for a natural person the very grave breach is never dearer than the grave one, and cheaper as soon as twice the gain is above 700 000 euros: the gain counts only for the grave breach. -/
theorem crypto_very_grave_cheaper : cryptoFineCap .services .veryGrave (some (euros 1000000)) none = some (euros 700000) ∧
    cryptoFineCap .services .grave (some (euros 1000000)) none = some (euros 2000000) := by decide

/-- FINDING: insider dealing in crypto-assets is never very grave: article 307.2 leaves letter e) out, although its letter d) names the systems against market abuse, and cites them as letter c) number 5.º, which is about marketing of electronic money tokens. [L:2023:6 art. 307] «para las infracciones contempladas en la letra c) 5.º del párrafo anterior» -/
theorem crypto_abuse_never_very_grave (a : CryptoAggravation) : CryptoBreach.abuse.gravity a = .grave ∧ CryptoBreach.abuseSystems.gravity a = .grave := by
  constructor <;> rfl

/-! ## Reports by employees and clients -/

/-- A clause or measure of the employer against someone who reports to the commission. [L:2023:6 art. 277] «no constituirá violación o incumplimiento de las restricciones sobre divulgación de información impuestas por vía contractual» «ni de ella podrá derivar trato injusto o discriminatorio por parte del empleador» «aun cuando se hubiera pactado la obligación de comunicación previa a dicha empresa o a un tercero» [L:2023:6 art. 275] «podrán ser anónimas o incluir
    la identificación de la persona que las formula» [L:2023:6 art. 274] «Toda persona que tenga conocimiento o sospecha fundada» -/
def reportMayBeSanctionedByEmployer (_clauseToTellTheFirmFirst : Bool) : Bool := false

/-- Penalties that go to the official gazette and the web page. [L:2023:6 art. 335] «Las sanciones por infracciones muy graves y graves serán publicadas en el «Boletín Oficial del Estado» una vez que sean firmes en la vía administrativa» -/
def publishedInGazette (g : Gravity) (finalInAdministrativeWay : Bool) : Bool := decide (g ≠ .light) && finalInAdministrativeWay

/-! ## Theorems -/

/-- FINDING: a breach of the conduct rules is very grave in every case, also when occasional, or light when it is a single one with one client; between them there is no grave one. The step from a limit of 30 000 euros to one of at least 5 000 000 hangs on the word "singular", which the law does not define.
    [L:2023:6 art. 310] «incumplimiento singular en el marco de una relación de clientela» -/
theorem conduct_gap (o : Bool) : Breach.conductRules.gravity o = .veryGrave ∧ Breach.singularConductBreach.gravity o = .light ∧ fineCap .light ⟨0, 0, 0, 0, 0⟩ < fineCap .veryGrave ⟨0, 0, 0, 0, 0⟩ := by
  cases o <;> decide

/-- FINDING: article 313.10 orders that a grave breach of the reservation of activity brings the removal of the agent from the register in every case, but by article 289.2 that breach is very grave in all cases, and article 312 has no such rule: the measure never applies by its letter (read as letter b), the breach that the article calls by these words).
    [L:2023:6 art. 313] «La comisión de la infracción prevista en el artículo 289 por incumplimiento de la reserva de actividad llevará, en todo caso, aparejada la cancelación de la inscripción del agente o apoderado en los registros de la CNMV.» -/
theorem reservation_never_grave (o : Bool) : Breach.unauthorisedServices.gravity o ≠ .grave := by cases o <;> decide

/-- FINDING: to have no customer service is very grave and to have one that works badly only grave, in all cases: so a department in name alone lowers the fine. -/
theorem name_only_department (o : Bool) : (Breach.badCustomerService.gravity o).rank < (Breach.noCustomerService.gravity o).rank := by cases o <;> decide

/-- A repeated breach never weighs less than an occasional one. -/
theorem repetition_no_better (b : Breach) : (b.gravity true).rank ≤ (b.gravity false).rank := by
  cases b with
  | lateDocuments x y => cases x <;> cases y <;> decide
  | _ => decide

/-- The limit of the very grave fine covers five times the benefit: it never pays by its limit. -/
theorem cap_covers_benefit (o : Offender) : 5 * o.grossBenefit ≤ fineCap .veryGrave o :=
  Nat.le_trans (Nat.mul_le_mul_left 5 (Nat.le_max_left ..)) (Nat.le_max_left ..)

/-- The limit is never under five million euros, however small the firm. -/
theorem cap_at_least_five_million (o : Offender) : euros 5000000 ≤ fineCap .veryGrave o := by
  refine Nat.le_trans ?_ (Nat.le_max_right ..)
  refine Nat.le_trans ?_ (Nat.le_max_right ..)
  refine Nat.le_trans ?_ (Nat.le_max_right ..)
  exact Nat.le_max_right ..

/-- A director who voted against and was not at fault does not answer. -/
theorem dissent_frees (m : Manager) (h1 : m.atFault = false) (h2 : m.absentWithCauseOrDissented = true) : m.answers = false := by simp [Manager.answers, h1, h2]

/-! ## Worked cases -/

/-- Unlicensed adviser with an income of 40 000 euros: from 600 000 to 5 000 000 euros. -/
example : fineFloor .unauthorisedServices = euros 600000 ∧ fineCap .veryGrave ⟨euros 40000, 0, 0, 0, 0⟩ = euros 5000000 := by decide

/-- Occasional breach of the execution policy on 10 June 2024: until 10 June 2028. -/
example : limitationEnds (Breach.executionPolicy.gravity true) ⟨2024, 6, 10⟩ = ⟨2028, 6, 10⟩ := by decide

end SpanishLaw.Business.InvestmentSanctions
