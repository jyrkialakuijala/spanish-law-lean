import SpanishLaw.Core.OpenTexture
import SpanishLaw.Criminal.Punishment

/-!
# Agreements that are a crime, consent that does not count, and waivers of the criminal action

For the reading of a contract or a settlement: which promises make a criminal of one party, of both, or of neither; what consent changes; what the victim can give up.
A crime of both parties leaves neither with a claim: see `Civil/Contract`, `unlawfulCause`.

COVERS LO:1995:10 155, 156, 156-bis, 177-bis, 187, 188, 221, 262, 286-bis, 286-ter, 286-quater, 563, 564, 566, 567
COVERS LECRIM 106-108, 110-112, 115-117
LEFT OUT LO:1995:10 156-bis, 177-bis, 187, 188, 564, 566: aggravated forms, companies and other paragraphs beyond the words quoted
LEFT OUT LO:1995:10 565: a degree less for weapons plainly not meant for unlawful use
LEFT OUT LO:1995:10 298, 304-bis, 368, 419, 430: penalties and exceptions, in Criminal/EconomicOffences, Criminal/PublicOffences and Criminal/Drugs
LEFT OUT LECRIM 117: the preliminary questions reserved in its last paragraph
LEFT OUT LECRIM 109, 109-bis, 113, 114: information of the victim, joint representation, stay of civil proceedings
-/

namespace SpanishLaw.Criminal.ForbiddenAgreements

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Who commits the crime -/

/-- Sides of an agreement: who receives the money and does or leaves undone what is paid for, who pays, and who brings them together.
    `true`: the provision names this side or describes what it does, for the intermediary also as the person through whom the others act. `false` is no pardon: the general rules on inducing and helping, in `Criminal/Liability`, remain. -/
structure Guilt where
  performer : Bool
  payer : Bool
  intermediary : Bool
  deriving DecidableEq, Repr

inductive Agreement where
  /-- [LO:1995:10 art. 286-bis] «El directivo, administrador, empleado o colaborador de una empresa mercantil o de una sociedad que, por sí o por persona interpuesta, reciba, solicite o acepte un beneficio o ventaja no justificados de cualquier naturaleza, u ofrecimiento o promesa de obtenerlo, para sí o para un tercero, como contraprestación para favorecer indebidamente a otro en la adquisición o venta de
      mercancías, o en la contratación de servicios o en las relaciones comerciales» «Con las mismas penas será castigado quien, por sí o por persona interpuesta, prometa, ofrezca o conceda» -/
  | commercialBribe
  /-- [LO:1995:10 art. 286-bis] «de una entidad deportiva, cualquiera que sea la forma jurídica de ésta, así como a los deportistas, árbitros o jueces, respecto de aquellas conductas que tengan por finalidad predeterminar o alterar de manera deliberada y fraudulenta el resultado de una prueba, encuentro o competición deportiva de especial relevancia económica o deportiva» -/
  | fixedMatch
  /-- [LO:1995:10 art. 419] «recibiere o solicitare, por sí o por persona interpuesta, dádiva, favor o retribución de cualquier clase o aceptare ofrecimiento o promesa» [LO:1995:10 art. 424] «El particular que ofreciere o entregare dádiva o retribución de cualquier otra clase a una autoridad, funcionario público» -/
  | publicBribe
  /-- [LO:1995:10 art. 430] «Los que, ofreciéndose a realizar las conductas descritas en los dos artículos anteriores, solicitaren de terceros dádivas, presentes o cualquier otra remuneración, o aceptaren ofrecimiento o promesa» -/
  | saleOfInfluence
  /-- [LO:1995:10 art. 262] «Los que solicitaren dádivas o promesas para no tomar parte en un concurso o subasta pública ; los que intentaren alejar de ella a los postores por medio de amenazas, dádivas, promesas o cualquier otro artificio» -/
  | stayingAwayFromTender
  /-- [LO:1995:10 art. 262] «los que se concertaren entre sí con el fin de alterar el precio del remate» -/
  | priceAgreementInTender
  /-- [LO:1995:10 art. 156-bis] «Los que de cualquier modo promovieren, favorecieren, facilitaren, publicitaren o ejecutaren el tráfico de órganos humanos serán castigados con la pena de prisión de seis a doce años tratándose del órgano de una persona viva y de prisión de tres a seis años tratándose del órgano de una persona fallecida.» «que, a cambio de la extracción u obtención, en provecho propio o ajeno, se solicitare o recibiere por el donante o un tercero, por sí o por
      persona interpuesta, dádiva o retribución de cualquier clase o se aceptare ofrecimiento o promesa» «Si el receptor del órgano consintiere la realización del trasplante conociendo su origen ilícito será castigado con las mismas penas previstas en el apartado 1, que podrán ser rebajadas en uno o dos grados» «por proponer o captar a un donante o a un receptor de órganos»
      Reading adopted: a donor who sells favours the traffic. -/
  | saleOfOrgan
  /-- [LO:1995:10 art. 221] «Los que, mediando compensación económica, entreguen a otra persona un hijo, descendiente o cualquier menor aunque no concurra relación de filiación o parentesco, eludiendo los procedimientos legales de la guarda, acogimiento o adopción, con la finalidad de establecer una relación análoga a la de filiación, serán castigados con las penas de prisión de uno a cinco años» «Con la misma pena serán castigados la persona que lo reciba y el intermediario, aunque la
      entrega del menor se hubiese efectuado en país extranjero.» -/
  | childForMoney
  /-- [LO:1995:10 art. 187] «a quien se lucre explotando la prostitución de otra persona, aun con el consentimiento de la misma» -/
  | exploitedProstitution
  /-- [LO:1995:10 art. 188] «El que solicite, acepte u obtenga, a cambio de una remuneración o promesa, una relación sexual con una persona menor de edad o una persona con discapacidad necesitada de especial protección, será castigado con una pena de uno a cuatro años de prisión.» -/
  | sexWithMinorForMoney
  /-- [LO:1995:10 art. 298] «con conocimiento de la comisión de un delito contra el patrimonio o el orden socioeconómico» «ayude a los responsables a aprovecharse de los efectos del mismo, o reciba, adquiera u oculte tales efectos» The seller is the thief or a receiver too. -/
  | saleOfStolenGoods
  /-- [LO:1995:10 art. 368] «actos de cultivo, elaboración o tráfico» The buyer for own use is not among them. -/
  | saleOfDrugsForOwnUse
  /-- [LO:1995:10 art. 567] «El depósito de armas, en su vertiente de comercialización, comprende tanto la adquisición como la enajenación.» -/
  | saleOfWeaponsOfWar
  /-- [LO:1995:10 art. 311] «mediante engaño o abuso de situación de necesidad, impongan a los trabajadores a su servicio condiciones laborales o de Seguridad Social que perjudiquen, supriman o restrinjan los derechos» -/
  | abusiveLabourTerms
  /-- [LO:1995:10 art. 251] «El que otorgare en perjuicio de otro un contrato simulado.» -/
  | shamContractAgainstAnother
  /-- [LO:1995:10 art. 304-bis] «el que reciba donaciones o aportaciones destinadas a un partido político, federación, coalición o agrupación de electores con infracción de lo dispuesto en el artículo 5.Uno» «a quien entregare donaciones o aportaciones destinadas a un partido político» -/
  | unlawfulPartyDonation
  deriving DecidableEq, Repr

def Agreement.guilt : Agreement → Guilt
  | .commercialBribe | .fixedMatch | .publicBribe => ⟨true, true, true⟩
  | .saleOfInfluence => ⟨true, false, false⟩
  | .stayingAwayFromTender | .priceAgreementInTender => ⟨true, true, false⟩
  | .saleOfOrgan | .childForMoney => ⟨true, true, true⟩
  | .exploitedProstitution => ⟨false, false, true⟩
  | .sexWithMinorForMoney => ⟨false, true, true⟩
  | .saleOfStolenGoods => ⟨true, true, true⟩
  | .saleOfDrugsForOwnUse => ⟨true, false, true⟩
  | .saleOfWeaponsOfWar => ⟨true, true, false⟩
  | .abusiveLabourTerms => ⟨false, true, false⟩
  | .shamContractAgainstAnother => ⟨true, true, false⟩
  | .unlawfulPartyDonation => ⟨true, true, false⟩

/-- Both sides committed the offence, so neither has an action against the other. -/
def Agreement.common (a : Agreement) : Bool := a.guilt.performer && a.guilt.payer

/-- Somebody is always punished; the one whom the rule protects (the worker, the prostituted person, the minor) never is. -/
theorem protected_party_is_not_punished :
    (∀ a : Agreement, a.guilt.performer = true ∨ a.guilt.payer = true ∨ a.guilt.intermediary = true)
    ∧ Agreement.abusiveLabourTerms.guilt.performer = false ∧ Agreement.exploitedProstitution.guilt.performer = false ∧ Agreement.sexWithMinorForMoney.guilt.performer = false := by
  refine ⟨?_, by decide, by decide, by decide⟩; intro a; cases a <;> decide

/-- FINDING: whoever sells real or pretended influence over an official commits an offence by the offer alone; who pays for it is not named in art. 430, though he is in every rule on bribes. That article reaches him only as a participant, if at all. -/
theorem buyer_of_influence_is_not_named : Agreement.saleOfInfluence.guilt = ⟨true, false, false⟩ ∧ Agreement.publicBribe.guilt.payer = true := by decide

/-- Agreements of which the Criminal Code says nothing: high interest and gambling debts. They may be void in civil law; `none` is not a permission. -/
inductive Silent where | usuriousLoan | unlicensedGamblingContract
  deriving DecidableEq, Repr
def Silent.guilt : Silent → Option Guilt := fun _ => none

/-! ## Commercial and public corruption: what makes the difference -/

/-- An advantage offered in business. -/
structure Advantage where
  recipientIsManagerOrEmployeeOrCollaborator : Bool
  /-- The advantage goes to the business itself, as a discount or a rebate does. -/
  goesToTheBusiness : Bool
  unjustified : Finding
  inReturnForUndueFavour : Finding
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 286-bis] «un beneficio o ventaja no justificados, de cualquier naturaleza, para ellos o para terceros, como contraprestación para que le favorezca indebidamente a él o a un tercero frente a otros»
    Reading adopted: the business that is party to the deal is not the third person meant. -/
def Advantage.criminal (a : Advantage) : Bool :=
  a.recipientIsManagerOrEmployeeOrCollaborator && !a.goesToTheBusiness && a.unjustified.isEstablished && a.inReturnForUndueFavour.isEstablished

/-- A rebate agreed with the buying company is no bribe; the same percentage paid to its purchasing manager is. -/
theorem rebate_or_bribe : (⟨true, true, .denied, .denied⟩ : Advantage).criminal = false ∧ (⟨true, false, .established, .established⟩ : Advantage).criminal = true := by decide

/-- Frames of prison. [LO:1995:10 art. 286-bis] «con la pena de prisión de seis meses a cuatro años, inhabilitación especial para el ejercicio de industria o comercio por tiempo de uno a seis años y multa del tanto al triplo del valor del beneficio o ventaja»
    [LO:1995:10 art. 286-ter] «para conseguir o conservar un contrato, negocio o cualquier otra ventaja competitiva en la realización de actividades económicas internacionales, serán castigados, salvo que ya lo estuvieran con una pena más grave en otro precepto de este Código, con las penas de prisión de prisión de tres a seis años, multa de doce a veinticuatro meses, salvo que el beneficio obtenido fuese superior a la cantidad resultante, en cuyo caso la multa será del
    tanto al triplo del montante de dicho beneficio»
    [LO:1995:10 art. 286-quater] «Si los hechos a que se refieren los artículos de esta Sección resultaran de especial gravedad, se impondrá la pena en su mitad superior, pudiéndose llegar hasta la superior en grado.» -/
def corruptionPrison (international especiallyGrave : Bool) : Range :=
  let r := if international then Range.ofMonths 36 72 else Range.ofMonths 6 48
  if especiallyGrave then ⟨(upperHalf r).lo, (higher .prison r).hi⟩ else r

/-! ## Tenders: the leniency for those who cooperate -/

/-- [LO:1995:10 art. 262] «cuando pongan fin a su participación en los mismos y cooperen con las autoridades competentes de manera plena, continua y diligente» «a) Cooperen activamente en este sentido con la autoridad de la competencia que lleva el caso, b) estas sociedades o personas físicas hayan presentado una solicitud de exención del pago de la multa de conformidad con lo establecido en la Ley de Defensa de la Competencia, c) dicha solicitud se haya presentado en un momento anterior a
    aquel en que los directores, administradores de hecho o de Derecho, gerentes y otros miembros del personal actuales o anteriores de la sociedad, constituida o en formación, hayan sido informados de que están siendo investigados en relación con estos hechos, d) se trate de una colaboración activa también con la autoridad judicial o el Ministerio Fiscal» -/
structure Cooperation where
  endedParticipation : Bool
  full : Finding
  withCompetitionAuthority : Bool
  exemptionRequested : Option Date
  toldOfInvestigation : Option Date
  withCourtOrProsecutor : Bool
  deriving DecidableEq, Repr

def Cooperation.exempts (c : Cooperation) : Prop :=
  c.endedParticipation = true ∧ c.full.isEstablished = true ∧ c.withCompetitionAuthority = true ∧ c.withCourtOrProsecutor = true ∧
  match c.exemptionRequested, c.toldOfInvestigation with
  | some r, some t => r < t
  | some _, none => True
  | none, _ => False
instance (c : Cooperation) : Decidable c.exempts := by
  unfold Cooperation.exempts; cases c.exemptionRequested <;> cases c.toldOfInvestigation <;> infer_instance

theorem request_on_the_day_is_late :
    let c : Cooperation := ⟨true, .established, true, some ⟨2026, 5, 4⟩, some ⟨2026, 5, 5⟩, true⟩
    c.exempts ∧ ¬ ({ c with exemptionRequested := some ⟨2026, 5, 5⟩ } : Cooperation).exempts ∧ ¬ ({ c with exemptionRequested := none, toldOfInvestigation := none } : Cooperation).exempts := by decide

/-! ## Consent of the person harmed -/

inductive Harm where | injury | transplantSterilisationOrSurgery | trafficking (withMeans : Bool)
  deriving DecidableEq, Repr

structure Consent where
  givenFreelyAndExpressly : Finding
  minor : Bool
  /-- A person with a disability in need of special protection. -/
  protectedAdult : Bool
  /-- Wholly unable to consent. -/
  whollyUnable : Bool
  forPrice : Bool
  byRepresentative : Bool
  deriving DecidableEq, Repr

inductive Effect where | none | oneOrTwoDegreesLess | noLiability
  deriving DecidableEq, Repr

/-- `withMeans`: violence, deceit, abuse or payment to whoever controls the victim; without them there is no trafficking of a consenting adult, though exploiting the person can be another offence.
    [LO:1995:10 art. 155] «si ha mediado el consentimiento válida, libre, espontánea y expresamente emitido del ofendido, se impondrá la pena inferior en uno o dos grados. No será válido el consentimiento otorgado por un menor de edad o una persona con discapacidad necesitada de especial protección.»
    [LO:1995:10 art. 156] «No obstante lo dispuesto en el artículo anterior, el consentimiento válida, libre, consciente y expresamente emitido exime de responsabilidad penal en los supuestos de trasplante de órganos efectuado con arreglo a lo dispuesto en la ley, esterilizaciones y cirugía transexual realizadas por facultativo, salvo que el consentimiento se haya obtenido viciadamente, o mediante precio o recompensa, o el otorgante sea menor de edad o carezca absolutamente de aptitud para
    prestarlo, en cuyo caso no será válido el prestado por éstos ni por sus representantes legales.»
    [LO:1995:10 art. 177-bis] «El consentimiento de una víctima de trata de seres humanos será irrelevante cuando se haya recurrido a alguno de los medios indicados en el apartado primero de este artículo.» -/
def consentEffect (h : Harm) (c : Consent) : Effect :=
  if c.givenFreelyAndExpressly.isEstablished = false ∨ c.minor = true ∨ c.whollyUnable = true then .none
  else match h with
    | .injury => if c.protectedAdult then .none else .oneOrTwoDegreesLess
    | .transplantSterilisationOrSurgery => if c.forPrice || c.byRepresentative then .none else .noLiability
    | .trafficking withMeans => if withMeans then .none else .noLiability

/-- A clause by which somebody consents to be injured never frees the other, and paid consent to give an organ is worth nothing. The consent of a minor counts nowhere. -/
theorem consent_limits (c : Consent) :
    consentEffect .injury c ≠ .noLiability ∧ (c.forPrice = true → consentEffect .transplantSterilisationOrSurgery c = .none)
    ∧ (c.minor = true → ∀ h, consentEffect h c = .none) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [consentEffect]; split <;> (try split) <;> simp
  · intro h; simp [consentEffect, h]
  · intro h k; simp [consentEffect, h]

/-- An adult in need of special protection who is not wholly unable can consent to a lawful transplant or sterilisation, where art. 156 has a bar of its own, and not to an injury, where art. 155 excludes him. -/
theorem protected_adult_consent :
    let c : Consent := ⟨.established, false, true, false, false, false⟩
    consentEffect .injury c = .none ∧ consentEffect .transplantSterilisationOrSurgery c = .noLiability := by decide

/-- Trafficking in persons: action, means and purpose; for a minor no means is needed.
    [LO:1995:10 art. 177-bis] «empleando violencia, intimidación o engaño, o abusando de una situación de superioridad o de necesidad o de vulnerabilidad de la víctima nacional o extranjera, o mediante la entrega o recepción de pagos o beneficios para lograr el consentimiento de la persona que poseyera el control sobre la víctima, la captare, transportare, trasladare, acogiere, o recibiere» «Aun cuando no se recurra a ninguno de los medios enunciados en el apartado anterior, se considerará trata de
    seres humanos cualquiera de las acciones indicadas en el apartado anterior cuando se llevare a cabo respecto de menores de edad con fines de explotación.» -/
def isTrafficking (recruitedMovedOrReceived exploitationPurpose : Bool) (means : Finding) (minor : Bool) : Bool :=
  recruitedMovedOrReceived && exploitationPurpose && (means.isEstablished || minor)

theorem minor_needs_no_means (m : Finding) : isTrafficking true true m true = true := by cases m <;> rfl

/-- What a donor of an organ can lawfully receive. [LO:1995:10 art. 156-bis] «No se entenderá por dádiva o retribución el resarcimiento de los gastos o pérdida de ingresos derivados de la donación.» -/
def organPaymentLawful (paid expenses lostIncome : Nat) : Prop := paid ≤ expenses + lostIncome
instance (a b c : Nat) : Decidable (organPaymentLawful a b c) := inferInstanceAs (Decidable (_ ≤ _))

/-! ## Weapons -/

inductive Weapon where | prohibitedOrModified | licensedHandgun | licensedLongGun | ofWar
  deriving DecidableEq, Repr

/-- Prison for having, in months. [LO:1995:10 art. 563] «La tenencia de armas prohibidas y la de aquellas que sean resultado de la modificación sustancial de las características de fabricación de armas reglamentadas, será castigada con la pena de prisión de uno a tres años.»
    [LO:1995:10 art. 564] «La tenencia de armas de fuego reglamentadas, careciendo de las licencias o permisos necesarios, será castigada: 1.º Con la pena de prisión de uno a dos años, si se trata de armas cortas. 2.º Con la pena de prisión de seis meses a un año, si se trata de armas largas.»
    [LO:1995:10 art. 566] «con la pena de prisión de cinco a diez años los promotores y organizadores» «Si se trata de armas de fuego reglamentadas o municiones para las mismas, con la pena de prisión de dos a cuatro años los promotores y organizadores»
    [LO:1995:10 art. 567] «Se considera depósito de armas de guerra la fabricación, la comercialización o la tenencia de cualquiera de dichas armas» «Se considera depósito de armas de fuego reglamentadas la fabricación, comercialización o reunión de cinco o más de dichas armas» -/
def weaponPrison (w : Weapon) (count : Nat) (licence : Bool) : Option (Nat × Nat) :=
  if count = 0 then none
  else match w with
    | .prohibitedOrModified => some (12, 36)
    | .ofWar => some (60, 120)
    | .licensedHandgun => if licence then none else if 5 ≤ count then some (24, 48) else some (12, 24)
    | .licensedLongGun => if licence then none else if 5 ≤ count then some (24, 48) else some (6, 12)

/-- The fifth hunting rifle without licence turns a year at most into two at least. -/
theorem fifth_rifle : weaponPrison .licensedLongGun 4 false = some (6, 12) ∧ weaponPrison .licensedLongGun 5 false = some (24, 48) := by decide

/-! ## What the victim can give up -/

inductive Prosecution where | public_ | onlyOnComplaintOfVictim | privateComplaintOnly
  deriving DecidableEq, Repr

inductive Action where | criminal | civil
  deriving DecidableEq, Repr

/-- Whether a waiver ends the action, for the one who gives it.
    [LECRIM art. 106] «La acción penal por delito o falta que dé lugar al procedimiento de oficio no se extingue por la renuncia de la persona ofendida. Pero se extinguen por esta causa las que nacen de delito o falta que no puedan ser perseguidos sino a instancia de parte, y las civiles, cualquiera que sea el delito o falta de que procedan.»
    [LECRIM art. 110] «siendo necesario que la renuncia de este derecho se haga en su caso de una manera clara y terminante»
    [LECRIM art. 108] «si el ofendido renunciare expresamente su derecho de restitución, reparación o indemnización, el Ministerio Fiscal se limitará a pedir el castigo de los culpables» -/
def waiverEnds (a : Action) (p : Prosecution) (clear : Bool) : Bool :=
  match a with
  | .civil => clear
  | .criminal => clear && p != .public_

/-- A settlement in which the victim of an ordinary offence promises that there will be no criminal case gives up the damages and nothing else. -/
theorem settlement_does_not_stop_prosecutor (c : Bool) : waiverEnds .criminal .public_ c = false ∧ waiverEnds .civil .public_ true = true := by cases c <;> decide

/-- Silence is no waiver: who does not appear in the case keeps the right to damages. -/
theorem silence_is_no_waiver (a : Action) (p : Prosecution) : waiverEnds a p false = false := by cases a <;> cases p <;> rfl

/-- The waiver binds only its giver. [LECRIM art. 107] «La renuncia de la acción civil o de la penal renunciable no perjudicará más que al renunciante; pudiendo continuar el ejercicio de la penal en el estado en que se halle la causa, o ejercitarla nuevamente los demás a quienes también correspondiere.» -/
def boundByWaiver (giver person : Nat) : Bool := person == giver

/-- A waiver of damages can be undone by the court.
    [LECRIM art. 112] «No obstante, aun cuando se hubiera previamente renunciado a la acción civil, si las consecuencias del delito son más graves de las que se preveían en el momento de la renuncia, o si la renuncia pudo estar condicionada por la relación de la víctima con alguna de las personas responsables del delito, se podrá revocar la renuncia al ejercicio de la acción civil por resolución judicial, a solicitud de la persona dañada o perjudicada y oídas las partes, siempre y cuando se formule antes
    del trámite de calificación del delito.» -/
def waiverRevocable (graverThanForeseen conditionedByRelation : Finding) (requested indictment : Date) : Prop :=
  (graverThanForeseen.isEstablished = true ∨ conditionedByRelation.isEstablished = true) ∧ requested < indictment
instance (a b : Finding) (c d : Date) : Decidable (waiverRevocable a b c d) := inferInstanceAs (Decidable (_ ∧ _))

theorem waiver_between_partners : waiverRevocable .denied .established ⟨2026, 3, 1⟩ ⟨2026, 3, 2⟩ ∧ ¬ waiverRevocable .denied .established ⟨2026, 3, 2⟩ ⟨2026, 3, 2⟩ := by decide

/-- Which actions are alive once one of them is started. [LECRIM art. 112] «Ejercitada sólo la acción penal, se entenderá utilizada también la civil, a no ser que el dañado o perjudicado la renunciase o la reservase expresamente para ejercitarla después de terminado el juicio criminal» «Si se ejercitase sólo la civil que nace de un delito de los que no pueden perseguirse sino en virtud de querella particular, se considerará extinguida desde luego la acción penal.»
    [LECRIM art. 111] «mientras estuviese pendiente la acción penal no se ejercitará la civil con separación hasta que aquélla haya sido resuelta en sentencia firme, salvo siempre lo dispuesto en los arts. 4.º, 5.º y 6.º de este Código» -/
def alsoBrought (started : Action) (reservedOrWaived : Bool) : Option Action := if started = .criminal ∧ reservedOrWaived = false then some .civil else none
def criminalLostByCivilSuit (p : Prosecution) : Bool := p == .privateComplaintOnly
def separateCivilSuitNow (criminalPending preliminaryQuestion : Bool) : Bool := !criminalPending || preliminaryQuestion

/-- Suing for damages for an insult kills the criminal case, and suing for a fraud does not. -/
theorem choosing_civil : criminalLostByCivilSuit .privateComplaintOnly = true ∧ criminalLostByCivilSuit .public_ = false := by decide

/-- How the end of one action touches the other.
    [LECRIM art. 115] «La acción penal se extingue por la muerte del culpable; pero en este caso subsiste la civil contra sus herederos y causahabientes»
    [LECRIM art. 116] «La extinción de la acción penal no lleva consigo la de la civil, a no ser que la extinción proceda de haberse declarado por sentencia firme que no existió el hecho de que la civil hubiese podido nacer.»
    [LECRIM art. 117] «La extinción de la acción civil tampoco lleva consigo la de la penal que nazca del mismo delito o falta.» -/
inductive EndOfCriminal where | death | acquittedNoFact | acquittedOtherwise | limitation | pardon | forgiveness
  deriving DecidableEq, Repr
def civilSurvives (e : EndOfCriminal) : Bool := e != .acquittedNoFact

theorem only_the_fact_that_never_was (e : EndOfCriminal) : civilSurvives e = false ↔ e = .acquittedNoFact := by cases e <;> decide

end SpanishLaw.Criminal.ForbiddenAgreements
