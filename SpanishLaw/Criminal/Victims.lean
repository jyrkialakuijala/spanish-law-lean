import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms

/-!
# Rights of the victim of an offence

COVERS L:2015:4 2, 5, 7, 8, 13, 15
COVERS LECRIM 109-bis, da-9
LEFT OUT L:2015:4 1, 3, 4, 6, 9-12, 14, 16-26: general principles, languages, assistance and protection during the investigation
LEFT OUT L:2015:4 5, 7, 13, 15: the list of information, how it is sent, and the victim's say on conduct in conditional release
LEFT OUT L:2015:4 8: discipline of the lawyer
LEFT OUT L:2015:4 2: the persons of the household below the named relatives
LEFT OUT LECRIM da-9: who may send the parties, reports of the service, what the court does with an agreement
LEFT OUT LECRIM 109-bis: joint representation and associations of victims
-/

namespace SpanishLaw.Criminal.Victims

open SpanishLaw.Core

/-! ## Who is a victim -/

inductive Claimant where
  | harmedPerson
  /-- Spouse or partner, or child who lived with the dead person. -/
  | nearFamily (separated responsible : Bool)
  /-- Others in the direct line, brothers and sisters. -/
  | furtherFamily (nearFamilyExists responsible : Bool)
  | companyHarmed
  | insurerOrOtherThirdParty
  deriving DecidableEq, Repr

/-- [L:2015:4 art. 2] «Como víctima directa, a toda persona física que haya sufrido un daño o perjuicio sobre su propia persona o patrimonio» «Como víctima indirecta, en los casos de muerte o desaparición de una persona que haya sido causada directamente por un delito, salvo que se tratare de los responsables de los hechos» «En caso de no existir los anteriores, a los demás parientes en línea recta y a sus hermanos» «Las disposiciones de esta Ley no serán aplicables a terceros que hubieran sufrido perjuicios derivados del delito.» -/
def Claimant.isVictim (c : Claimant) (deathOrDisappearance : Bool) : Bool :=
  match c with
  | .harmedPerson => true
  | .nearFamily sep resp => deathOrDisappearance && !sep && !resp
  | .furtherFamily near resp => deathOrDisappearance && !near && !resp
  | .companyHarmed | .insurerOrOtherThirdParty => false

/-- A defrauded company is no victim in the sense of this law, though it can claim its damages in the criminal case; nor is the killer the heir of the rights of his victim. -/
theorem company_and_killer (d : Bool) : Claimant.companyHarmed.isVictim d = false ∧ (Claimant.nearFamily false true).isVictim d = false := by cases d <;> decide

/-! ## Lawyers' offers after a disaster -/

/-- `massEvent`: a disaster with many victims that can be an offence and meets the conditions of the regulation.
    [L:2015:4 art. 8] «Los Abogados y Procuradores no podrán dirigirse a las víctimas directas o indirectas de catástrofes, calamidades públicas u otros sucesos que hubieran producido un número elevado de víctimas que cumplan los requisitos que se determinen reglamentariamente y que puedan constituir delito, para ofrecerles sus servicios profesionales hasta transcurridos 45 días desde el hecho. Esta prohibición quedará sin efecto en el caso de que la prestación de estos servicios profesionales haya sido solicitada expresamente por la víctima.» -/
def offerLawful (massEvent : Bool) (event offered : Date) (expresslyAskedByVictim : Bool) : Prop :=
  massEvent = false ∨ expresslyAskedByVictim = true ∨ civilExpiry event (.days 45) < offered
instance (a : Bool) (b c : Date) (d : Bool) : Decidable (offerLawful a b c d) := inferInstanceAs (Decidable (_ ∨ _))

/-- The forty-fifth day is still closed. An engagement signed on an offer before it is a very serious breach of discipline; whether it binds the victim the article does not say. -/
theorem forty_five_days :
    ¬ offerLawful true ⟨2026, 1, 10⟩ ⟨2026, 2, 24⟩ false ∧ offerLawful true ⟨2026, 1, 10⟩ ⟨2026, 2, 25⟩ false ∧ offerLawful true ⟨2026, 1, 10⟩ ⟨2026, 1, 12⟩ true := by decide

/-! ## Restorative justice -/

/-- [L:2015:4 art. 15] «el infractor haya reconocido los hechos esenciales de los que deriva su responsabilidad; b) la víctima haya prestado su consentimiento, después de haber recibido información exhaustiva e imparcial sobre su contenido, sus posibles resultados y los procedimientos existentes para hacer efectivo su cumplimiento; c) el infractor haya prestado su consentimiento; d) el procedimiento de mediación no entrañe un riesgo para la seguridad de la víctima, ni exista el peligro de que su desarrollo pueda causar nuevos perjuicios materiales o
    morales para la víctima; y e) no esté prohibida por la ley para el delito cometido» «La víctima y el infractor podrán revocar su consentimiento para participar en el procedimiento de mediación en cualquier momento.» -/
structure Mediation where
  factsAdmitted : Bool
  victimConsents : Bool
  victimInformed : Finding
  offenderConsents : Bool
  riskForVictim : Finding
  forbiddenForOffence : Bool
  revoked : Bool
  deriving DecidableEq, Repr
def Mediation.lawful (m : Mediation) : Bool :=
  m.factsAdmitted && m.victimConsents && m.victimInformed.isEstablished && m.offenderConsents && !m.riskForVictim.isEstablished && !m.forbiddenForOffence && !m.revoked

/-- [L:2015:4 art. 15] «Los debates desarrollados dentro del procedimiento de mediación serán confidenciales y no podrán ser difundidos sin el consentimiento de ambas partes.»
    [LECRIM art. da-9] «Las informaciones vertidas en el marco del procedimiento restaurativo no podrán utilizarse posteriormente, salvo que expresamente lo acuerden las partes afectadas.»
    The mediator stays bound by professional secrecy. -/
def debateMayBeDisclosed (victim offender : Bool) : Bool := victim && offender

/-- A clause by which one of them gives up the right to leave the mediation has no place: leaving ends it at any time. -/
theorem leaving_always_ends (m : Mediation) (h : m.revoked = true) : m.lawful = false := by simp [Mediation.lawful, h]

/-- In force since 3 April 2025. [LECRIM art. da-9] «Ninguna parte podrá ser obligada a someterse a un procedimiento de justicia restaurativa, pudiendo, en cualquier momento, revocar el consentimiento y apartarse del mismo. La negativa de las partes a someterse a un procedimiento de justicia restaurativa, o el abandono del ya iniciado, no implicará consecuencia alguna en el proceso penal.» «La justicia restaurativa se sujetará a los principios de voluntariedad, gratuidad, oficialidad y confidencialidad.» -/
def restorativeClauseAllowed (obligesToTakePart penaltyForLeaving feeForParties : Bool) : Bool := !obligesToTakePart && !penaltyForLeaving && !feeForParties
theorem no_fee : restorativeClauseAllowed false false true = false := rfl

/-- Months set by the court for it. [LECRIM art. da-9] «fijará un plazo máximo para su desarrollo, que no podrá exceder de tres meses prorrogables por un plazo igual» Reading adopted: one extension, no longer than the first term. -/
def restorativeTermLawful (first extension : Nat) : Prop := first ≤ 3 ∧ extension ≤ first
instance (a b : Nat) : Decidable (restorativeTermLawful a b) := inferInstanceAs (Decidable (_ ∧ _))
theorem at_most_six_months (a b : Nat) (h : restorativeTermLawful a b) : a + b ≤ 6 := by obtain ⟨_, _⟩ := h; omega

/-! ## Say in the execution of the sentence -/

/-- [L:2015:4 art. 13] «Las víctimas que hubieran solicitado, conforme a la letra m) del artículo 5.1, que les sean notificadas las resoluciones siguientes, podrán recurrirlas de acuerdo con lo establecido en la Ley de Enjuiciamiento Criminal, aunque no se hubieran mostrado parte en la causa» -/
inductive Decision where
  /-- Third grade before half of the sentence. -/
  | earlyThirdGrade
  /-- Benefits counted on the limit of service and not on the sum. -/
  | benefitsOnLimit (organisedCrime : Bool)
  /-- [L:2015:4 art. 13] «siempre que se hubiera impuesto una pena de más de cinco años de prisión» -/
  | conditionalRelease (prisonYears : Nat)
  deriving DecidableEq, Repr

/-- `gravePersonalOffence`: homicide, abortion without consent, injuries, offences against freedom, torture, sexual offences, violent robbery, terrorism, trafficking in persons. The other offences of art. 36.2 of the Code, for conditional release, are left to the input too. -/
def Decision.appealable (d : Decision) (askedToBeNotified gravePersonalOffence : Bool) : Bool :=
  askedToBeNotified && match d with
  | .earlyThirdGrade => gravePersonalOffence
  | .benefitsOnLimit org => gravePersonalOffence || org
  | .conditionalRelease y => gravePersonalOffence && decide (5 < y)

/-- Announcement and appeal, both counted from the notice.
    [L:2015:4 art. 13] «dentro del plazo máximo de cinco días contados a partir del momento en que se hubiera notificado» «e interponer el recurso dentro del plazo de quince días desde dicha notificación. Para el anuncio de la presentación del recurso no será necesaria la asistencia de abogado.» -/
def announceBy (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified 5
def appealBy (p : Place) (notified : Date) : Date := courtDaysExpiry p false notified 15

/-- The fifteen days are not added to the five: whoever announces on the last day has ten left. -/
theorem terms_run_together : announceBy .plain ⟨2026, 5, 4⟩ = ⟨2026, 5, 11⟩ ∧ appealBy .plain ⟨2026, 5, 4⟩ = ⟨2026, 5, 25⟩ := by decide

theorem no_request_no_appeal (d : Decision) (g : Bool) : d.appealable false g = false := rfl

/-! ## Joining the prosecution -/

/-- [LECRIM art. 109-bis] «Las víctimas del delito que no hubieran renunciado a su derecho podrán ejercer la acción penal en cualquier momento antes del trámite de calificación del delito, si bien ello no permitirá retrotraer ni reiterar las actuaciones ya practicadas antes de su personación. Si se personasen una vez transcurrido el término para formular escrito de acusación podrán ejercitar la acción penal hasta el inicio del juicio oral adhiriéndose al escrito de acusación formulado por el Ministerio Fiscal o del resto de las acusaciones personadas.»
    Reading adopted: an accusation of one's own is possible until the time for filing it has ended, since the second rule begins only then. -/
inductive Standing where | ownAccusation | onlyJoiningAnother | none
  deriving DecidableEq, Repr
def standing (waived : Bool) (joins accusationDeadline trialStarts : Date) : Standing :=
  if waived then .none else if joins ≤ accusationDeadline then .ownAccusation else if joins < trialStarts then .onlyJoiningAnother else .none

/-- The later the victim comes, the less is left: an accusation of one's own, then only that of another, then nothing. -/
theorem standing_shrinks :
    standing false ⟨2026, 3, 1⟩ ⟨2026, 3, 1⟩ ⟨2026, 6, 1⟩ = .ownAccusation ∧ standing false ⟨2026, 3, 2⟩ ⟨2026, 3, 1⟩ ⟨2026, 6, 1⟩ = .onlyJoiningAnother
    ∧ standing false ⟨2026, 6, 1⟩ ⟨2026, 3, 1⟩ ⟨2026, 6, 1⟩ = .none := by decide

end SpanishLaw.Criminal.Victims
