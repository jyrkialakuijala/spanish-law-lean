import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Terms
import SpanishLaw.Criminal.Procedure

/-!
# The abbreviated procedure step by step: end of the investigation, accusation, opening of the trial, defence, trial, appeal

*Procedimiento abreviado*, for offences that carry up to nine years of prison. Which court, the time of the investigation, trial in absence and
what makes an agreed judgment bind are in `Criminal/Procedure`; the fast trial and the light offences in `Criminal/FastTrials`.

COVERS LECRIM 202, 215, 324, 637, 641, 757, 760, 761, 766-768, 775, 776, 779-785, 787-bis, 787-ter, 788-794
COVERS LO:2025:1 dt-9
LEFT OUT LECRIM 202, 215: suspension and reopening of terms, discipline of those who are late
LEFT OUT LECRIM 201: the days that count during the investigation are in `Procedure.Remedy.lastDay`
LEFT OUT LECRIM 760: change to the procedure before the jury
LEFT OUT LECRIM 761: aid for victims, see `Criminal/Victims`
LEFT OUT LECRIM 766: papers to be copied for the court of appeal; hearing on prison before judgment
LEFT OUT LECRIM 774: registration and secrecy of the preliminary measures
LEFT OUT LECRIM 775, 776: private talk with the lawyer; how victims are told their rights
LEFT OUT LECRIM 779: notice to relatives and to victims abroad; review of a dismissal by the prosecutor of the provincial court
LEFT OUT LECRIM 781, 784: anticipated evidence and other contents of the briefs; the case kept in the office of the investigating court; discipline of the lawyer who is late
LEFT OUT LECRIM 783: security asked of those liable in civil law
LEFT OUT LECRIM 785, 787-ter: hearing of the victim, objections, suspension of the penalty in the agreed judgment
LEFT OUT LECRIM 787: trial without an accused who stays away, see `Procedure.trialInAbsence`; accusers represented by a *procurador*
LEFT OUT LECRIM 787-bis: rights of silence and last word of the representative
LEFT OUT LECRIM 788: change of the judge, calendar of the court, recorded testimony of minors
LEFT OUT LECRIM 789: offences other than those accused, see `Procedure.judgmentWithin`; copies for the court for violence against women
LEFT OUT LECRIM 790: contents of the brief of appeal
LEFT OUT LECRIM 792: judgments that annul for a defect of form; limits of an appeal by the accusers, see `Procedure.Remedy`
LEFT OUT LO:2025:1 dt-9: civil, administrative and social courts
-/

namespace SpanishLaw.Criminal.AbbreviatedProcedure

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Time of the investigation -/

/-- An order that prolongs the investigation, with what art. 324 asks of it.
    [LECRIM art. 324] «el juez, de oficio o a instancia de parte, oídas las partes podrá acordar prórrogas sucesivas por periodos iguales o inferiores a seis meses. Las prórrogas se adoptarán mediante auto donde se expondrán razonadamente las causas que han impedido finalizar la investigación en plazo, así como las concretas diligencias que es necesario practicar y su relevancia para la investigación.» -/
structure ExtensionOrder where
  decided : Date
  mths : Nat
  partiesHeard : Bool
  statesCauses : Bool
  namesMeasures : Bool
  revokedOnAppeal : Bool
  deriving DecidableEq, Repr

/-- The order is as the article wants it. A defect is a ground of appeal; the article attaches the loss of the later measures to an order that is missing, late or set aside, not to a defect as such. -/
def ExtensionOrder.regular (e : ExtensionOrder) : Prop :=
  e.mths ≤ 6 ∧ e.partiesHeard = true ∧ e.statesCauses = true ∧ e.namesMeasures = true
instance (e : ExtensionOrder) : Decidable e.regular := inferInstanceAs (Decidable (_ ∧ _))

/-- What the judge must do when the time is over; the case does not end by itself.
    [LECRIM art. 324] «El juez concluirá la instrucción cuando entienda que ha cumplido su finalidad. Transcurrido el plazo máximo o sus prórrogas, el instructor dictará auto de conclusión del sumario o, en el procedimiento abreviado, la resolución que proceda.» -/
inductive AfterTime where | closeSummary | decisionOfArticle779
  deriving DecidableEq, Repr
def afterTime (abbreviated : Bool) : AfterTime := if abbreviated then .decisionOfArticle779 else .closeSummary

/-! ## From one procedure to the other -/

inductive Track where | ordinary | abbreviated
  deriving DecidableEq, Repr

/-- The procedure follows the penalty of the law for the facts as they now appear; what was done stays, and the investigating judge too.
    [LECRIM art. 760] «en cuanto aparezca que el hecho no se halla comprendido en alguno de los supuestos del artículo 757, se continuará conforme a las disposiciones generales de esta Ley, sin retroceder en el procedimiento más que en el caso de que resulte necesario practicar diligencias o realizar actuaciones con arreglo a dichos preceptos legales.» «En ambos casos el cambio de procedimiento no implicará el de instructor.»
    [LECRIM art. 757] «Sin perjuicio de lo establecido para los procesos especiales, el procedimiento regulado en este Título se aplicará al enjuiciamiento de los delitos castigados con pena privativa de libertad no superior a nueve años»; with a penalty of another nature the amount and the length make no difference: «o bien con cualesquiera otras penas de distinta naturaleza» -/
def track (prison : Nat) : Track := if Procedure.abbreviated prison then .abbreviated else .ordinary
theorem track_cases : track (years 9) = .abbreviated ∧ track (years 9 + 1) = .ordinary := by decide

/-! ## Lawyer and accusers -/

/-- A lawyer from the arrest, or from the moment when the file points at a certain person; a *procurador* only from the opening of the trial.
    [LECRIM art. 767] «Desde la detención o desde que de las actuaciones resultare la imputación de un delito contra persona determinada será necesaria la asistencia letrada.»
    [LECRIM art. 768] «El abogado designado para la defensa tendrá también habilitación legal para la representación de su defendido, no siendo necesaria la intervención de procurador hasta el trámite de apertura del juicio oral.» -/
def lawyerNeeded (arrested pointedAt : Bool) : Bool := arrested || pointedAt
def procuradorNeeded (trialOpened : Bool) : Bool := trialOpened

/-- The offended person can join without a formal complaint (*querella*); others, such as the popular accuser, need one.
    [LECRIM art. 761] «El ejercicio por particulares, sean o no ofendidos por el delito, de la acción penal o de la civil derivada del mismo habrá de efectuarse en la forma y con los requisitos señalados en el Título II del Libro II» «Sin perjuicio de lo que se dispone en el apartado anterior, el Secretario judicial instruirá al ofendido o perjudicado por el delito de los derechos que le asisten» «pudiendo mostrarse parte en la causa sin necesidad de formular querella» -/
def mayJoin (offendedOrHarmed querella : Bool) : Bool := offendedOrHarmed || querella

/-! ## How the investigation ends -/

/-- What the file shows when the measures have been taken. -/
structure FileState where
  /-- The act is an offence. -/
  offence : Bool
  /-- That it was committed is sufficiently shown. -/
  shown : Finding
  authorKnown : Bool
  /-- Only a light offence (the text still says *falta*). -/
  onlyLight : Bool
  military : Bool
  /-- All those investigated are under the age of criminal law. -/
  allMinors : Bool
  /-- Penalty of the law, in penalty days. -/
  prison : Nat
  /-- The person has been heard as investigated before the judge, told of the facts and his rights. -/
  heardAsInvestigated : Bool
  deriving DecidableEq, Repr

inductive Ending where
  /-- Dismissed for good or for now, as `dismissalIsFinal` says. -/
  | dismissed
  /-- The offence is there, its author unknown: dismissed for now and filed. -/
  | authorUnknown
  /-- Unless the same judge is to try it. -/
  | toCourtForLightOffences
  | toMilitaryCourts
  | toProsecutorForMinors
  | abbreviatedTrial
  /-- The person must first be heard. -/
  | firstHear
  | ordinaryProcedure
  deriving DecidableEq, Repr

/-- The decision that closes the preliminary measures; `none` while it is open whether the act is shown. The other way, by admission of the facts, is `toUrgentMeasures`.
    [LECRIM art. 779] «Si estimare que el hecho no es constitutivo de infracción penal o que no aparece suficientemente justificada su perpetración, acordará el sobreseimiento que corresponda. Si, aun estimando que el hecho puede ser constitutivo de delito, no hubiere autor conocido, acordará el sobreseimiento provisional y ordenará el archivo.»
    «Si reputare falta el hecho que hubiere dado lugar a la formación de las diligencias, mandará remitir lo actuado al Juez competente, cuando no le corresponda su enjuiciamiento.» «Si el hecho estuviese atribuido a la jurisdicción militar, se inhibirá a favor del órgano competente. Si todos los investigados fuesen menores de edad penal, se dará traslado de lo actuado al Fiscal de Menores»
    «Si el hecho constituyera delito comprendido en el artículo 757, seguirá el procedimiento ordenado en el capítulo siguiente. Esta decisión, que contendrá la determinación de los hechos punibles y la identificación de la persona a la que se le imputan, no podrá adoptarse sin haber tomado declaración a aquélla en los términos previstos en el artículo 775.» -/
def FileState.ending (f : FileState) : Option Ending :=
  if f.offence = false then some .dismissed
  else match f.shown with
    | .unassessed => none
    | .denied => some .dismissed
    | .established =>
      some (if f.authorKnown = false then .authorUnknown
        else if f.military then .toMilitaryCourts
        else if f.allMinors then .toProsecutorForMinors
        else if f.onlyLight then .toCourtForLightOffences
        else if track f.prison = .ordinary then .ordinaryProcedure
        else if f.heardAsInvestigated then .abbreviatedTrial else .firstHear)

/-- Grounds of dismissal. -/
inductive Ground where
  | noIndications | noOffence | allExempt | notDulyShown | nobodyToAccuse
  deriving DecidableEq, Repr

/-- A dismissal for good (*libre*) or for now (*provisional*).
    [LECRIM art. 637] «Procederá el sobreseimiento libre: 1.º Cuando no existan indicios racionales de haberse perpetrado el hecho que hubiere dado motivo a la formación de la causa. 2.º Cuando el hecho no sea constitutivo de delito. 3.º Cuando aparezcan exentos de responsabilidad criminal los procesados como autores, cómplices o encubridores.»
    [LECRIM art. 641] «Procederá el sobreseimiento provisional: 1.º Cuando no resulte debidamente justificada la perpetración del delito que haya dado motivo a la formación de la causa. 2.º Cuando resulte del sumario haberse cometido un delito y no haya motivos suficientes para acusar a determinada o determinadas personas como autores, cómplices o encubridores.» -/
def Ground.dismissalIsFinal : Ground → Bool
  | .noIndications | .noOffence | .allExempt => true
  | .notDulyShown | .nobodyToAccuse => false

/-- Nobody goes to trial in this procedure without having been heard before as investigated, known by name, and for an offence within nine years. -/
theorem trial_needs_hearing (f : FileState) (h : f.ending = some .abbreviatedTrial) :
    f.heardAsInvestigated = true ∧ f.authorKnown = true ∧ f.prison ≤ years 9 := by
  unfold FileState.ending track Procedure.abbreviated at h
  cases ho : f.offence <;> cases hs : f.shown <;> cases ha : f.authorKnown <;> cases hm : f.military <;> cases hn : f.allMinors <;>
    cases hl : f.onlyLight <;> cases hh : f.heardAsInvestigated <;> by_cases hp : f.prison ≤ years 9 <;> simp_all

/-- What the order that opens the way to the trial must contain. [LECRIM art. 779] «la determinación de los hechos punibles y la identificación de la persona a la que se le imputan» -/
def orderComplete (statesFacts namesPerson : Bool) : Bool := statesFacts && namesPerson

/-- A change of the facts investigated must be told; a short written account to the defence lawyer will do.
    [LECRIM art. 775] «Cuando del resultado de las diligencias se produzca algún cambio relevante en el objeto de la investigación y de los hechos imputados, el Juez informará con prontitud de ello al investigado.» «comunicada por escrito al Abogado defensor del investigado» -/
def newFactsMustBeTold (relevantChange : Bool) : Bool := relevantChange

/-- Admission of the facts before the judge turns the case into a fast one with its discount, if an accuser goes along.
    [LECRIM art. 779] «Si, en cualquier momento anterior, el investigado asistido de su abogado hubiere reconocido los hechos a presencia judicial, y estos fueran constitutivos de delito castigado con pena incluida dentro de los límites previstos en el artículo 801, mandará convocar inmediatamente al Ministerio Fiscal y a las partes personadas a fin de que manifiesten si formulan escrito de acusación con la conformidad del acusado. En caso afirmativo, incoará diligencias urgentes y ordenará la continuación de las actuaciones por los trámites previstos en los artículos 800 y 801.» -/
def toUrgentMeasures (withLawyer beforeJudge accusersAgree beforeDecision : Bool) (statutoryPrison statutoryOther : Nat) : Prop :=
  withLawyer = true ∧ beforeJudge = true ∧ accusersAgree = true ∧ beforeDecision = true ∧ statutoryPrison ≤ years 3 ∧ statutoryOther ≤ years 10
instance (a b c d : Bool) (m n : Nat) : Decidable (toUrgentMeasures a b c d m n) := inferInstanceAs (Decidable (_ ∧ _))

/-- An admission to the police, or for an offence of more than three years, does not open this way. -/
theorem admission_cases :
    toUrgentMeasures true true true true (years 3) 0 ∧ ¬ toUrgentMeasures true false true true (years 3) 0 ∧ ¬ toUrgentMeasures true true true true (years 3 + 1) 0 := by decide

/-- Last day for the victim, party or not, to appeal against the dismissal. The notice counts as made five days after it was sent, unless the victim shows that it could not be read for good cause.
    [LECRIM art. 779] «Transcurridos cinco días desde la comunicación, se entenderá que ha sido efectuada válidamente y desplegará todos sus efectos. Se exceptuarán de este régimen aquellos supuestos en los que la víctima acredite justa causa de la imposibilidad de acceso al contenido de la comunicación. Las víctimas podrán recurrir el auto de sobreseimiento dentro del plazo de veinte días aunque no se hubieran mostrado como parte en la causa.»
    Reading adopted: the twenty days follow the five, and all are calendar days, since the investigation is still open. `couldNotRead`: day from which the obstacle was gone. -/
def victimAppealsBy (sent : Date) (couldNotRead : Option Date) : Date :=
  match couldNotRead with
  | none => (sent.addDays 5).addDays 20
  | some d => d.addDays 20
theorem victim_example : victimAppealsBy ⟨2026, 3, 2⟩ none = ⟨2026, 3, 27⟩ := by decide

/-! ## Orders and appeals during the case -/

/-- No appeal stops the case unless a law says so, and nobody must ask the same judge first.
    [LECRIM art. 766] «Salvo que la Ley disponga otra cosa, los recursos de reforma y apelación no suspenderán el curso del procedimiento.» «En ningún caso será necesario interponer previamente el de reforma para presentar la apelación.» -/
def appealSuspends (lawSaysSo : Bool) : Bool := lawSaysSo
def reformNeededFirst : Bool := false

/-- Days for an appeal by itself against an order, from the notice of the order or of the refusal of reform. One lodged together with the request for reform (*subsidiariamente*) goes in with it, within the days of `Procedure.Remedy.reform`. -/
def orderAppealDays : Nat := 5

/-- Days of the steps once the appeal against an order is lodged: the common term of the others, the sending of the papers, the decision; and before them, when it was joined to a request for reform that failed, the days of the appellant for further reasons.
    [LECRIM art. 766] «El recurso de apelación se presentará dentro de los cinco días siguientes a la notificación del auto recurrido o del resolutorio del recurso de reforma» «dará traslado a las demás partes personadas por un plazo común de cinco días» «En los dos días siguientes a la finalización del plazo, remitirá testimonio de los particulares señalados a la Audiencia respectiva que, sin más trámites, resolverá dentro de los cinco días siguientes.» «el Secretario judicial dará traslado al recurrente por un plazo de cinco días para que formule alegaciones» -/
def orderAppealSteps (subsidiary : Bool) : List Nat := (if subsidiary then [5] else []) ++ [5, 2, 5]
theorem steps_after_failed_reform : orderAppealSteps true = [5, 5, 2, 5] ∧ orderAppealSteps false = [5, 2, 5] := by decide

/-! ## The accusation: ten days -/

/-- Last day for the accusation, one term for prosecutor and private accusers together. `extension`: further days granted on a reasoned request, ten at most.
    [LECRIM art. 780] «se dé traslado de las diligencias previas, originales o mediante fotocopia, al Ministerio Fiscal y a las acusaciones personadas, para que, en el plazo común de diez días, soliciten la apertura del juicio oral formulando escrito de acusación o el sobreseimiento de la causa o, excepcionalmente, la práctica de diligencias complementarias»
    [LECRIM art. 781] «podrán solicitar justificadamente la prórroga del plazo establecido en el artículo anterior. El Juez de Instrucción, atendidas las circunstancias, podrá acordar la prórroga de dicho plazo por un máximo de otros diez días.»
    Reading adopted: the investigation ends with the order of art. 779, so from here on the days of court count (`Terms.Place.courtDay`), without August. The text does not say from which day a common term runs when the accusers got the file on different days: `handedOver` is that day, an input. -/
def accusationBy (p : Place) (handedOver : Date) (extension : Nat) : Date := courtDaysExpiry p false handedOver (10 + min extension 10)

/-- Handed over on Friday 17 July 2026 the ten days end with July; handed over on the Monday after, on 1 September. No extension gives more than twenty. -/
theorem accusation_example :
    accusationBy .plain ⟨2026, 3, 2⟩ 0 = ⟨2026, 3, 16⟩ ∧ accusationBy .plain ⟨2026, 7, 17⟩ 0 = ⟨2026, 7, 31⟩ ∧ accusationBy .plain ⟨2026, 7, 20⟩ 0 = ⟨2026, 9, 1⟩ := by decide
theorem accusation_never_beyond_twenty (p : Place) (d : Date) (n : Nat) (h : 10 ≤ n) : accusationBy p d n = courtDaysExpiry p false d 20 := by
  unfold accusationBy; rw [Nat.min_eq_right h]

/-- What follows when an accuser lets the time pass. -/
inductive LateAccuser where
  /-- The superior of the prosecutor is asked for the brief within ten days, with the reasons of the delay. -/
  | superiorWithinTenDays
  /-- No rule of its own: the case goes on as it stands, by the general rule for every term. -/
  | caseGoesOn
  deriving DecidableEq, Repr

/-- The article says what happens when the prosecutor is late. For the private or popular accuser who is late in the same common term there are only the general rules: [LECRIM art. 202] «Serán improrrogables los términos judiciales cuando la Ley no disponga expresamente lo contrario.» [LECRIM art. 215] «se continuará de oficio el curso de los procedimientos en el estado en que se hallaren»
    The term can be opened again only for good and proven cause ([LECRIM art. 202] «cuando hubiere causa justa y probada»); what becomes of a brief of his that comes late without one they do not say.
    [LECRIM art. 781] «Si el Ministerio Fiscal no presentare su escrito en el plazo establecido en el artículo anterior, el Juez de Instrucción requerirá al superior jerárquico del Fiscal actuante, para que en el plazo de diez días presente el escrito que proceda, dando razón de los motivos de su falta de presentación en plazo.» For the defence there is a rule too: `silentDefence`. -/
def lateAccuser (prosecutor : Bool) : LateAccuser := if prosecutor then .superiorWithinTenDays else .caseGoesOn
/-- FINDING: the prosecutor who is late with the accusation is asked again through his superior, with ten days more; the private or popular accuser who is late in the same term gets nothing, and only the general rule on lost terms speaks of him. -/
theorem late_accusers_differ : lateAccuser false = .caseGoesOn ∧ lateAccuser true = .superiorWithinTenDays := by decide

/-- Whether the judge must order the further measures asked for before the accusation; `none`: he decides.
    [LECRIM art. 780] «Cuando el Ministerio Fiscal manifieste la imposibilidad de formular escrito de acusación por falta de elementos esenciales para la tipificación de los hechos, se podrá instar, con carácter previo, la práctica de aquellas diligencias indispensables para formular acusación, en cuyo caso acordará el Juez lo solicitado. El Juez acordará lo que estime procedente cuando tal solicitud sea formulada por la acusación o acusaciones personadas.» -/
def furtherMeasures (byProsecutor lacksEssentialElements : Bool) : Option Bool :=
  if byProsecutor && lacksEssentialElements then some true else none

/-! ## Dismissal or opening of the trial -/

/-- Grounds of exemption of art. 20 of the Criminal Code by their number. With these the case goes on in spite of the request of both accusers, for security measures and the civil claim. -/
def goesOnForMeasures (exemption : Nat) : Bool := exemption ∈ [1, 2, 3, 5, 6]

/-- What the judge does when nobody asks for the trial. [LECRIM art. 782] «Si el Ministerio Fiscal y el acusador particular solicitaren el sobreseimiento de la causa por cualquiera de los motivos que prevén los artículos 637 y 641, lo acordará el Juez, excepto en los supuestos de los números 1.o, 2.o, 3.o, 5.o y 6.o del artículo 20 del Código Penal, en que devolverá las actuaciones a las acusaciones para calificación, continuando el juicio hasta sentencia»
    «Si el Ministerio Fiscal solicitare el sobreseimiento de la causa y no se hubiere personado en la misma acusador particular dispuesto a sostener la acusación, antes de acordar el sobreseimiento el Juez de Instrucción: a) Podrá acordar que se haga saber la pretensión del Ministerio Fiscal a los directamente ofendidos o perjudicados conocidos, no personados, para que dentro del plazo máximo de quince días comparezcan a defender su acción si lo consideran oportuno. Si no lo hicieren en el plazo fijado, se acordará el sobreseimiento solicitado por el Ministerio Fiscal, sin perjuicio de lo dispuesto en el párrafo siguiente. b) Podrá remitir la causa al superior jerárquico del Fiscal para que resuelva si procede o no sostener la acusación, quien comunicará su decisión al Juez de Instrucción en el plazo de diez días.»
    Reading adopted: the exception for those exempt under numbers 1, 2, 3, 5 and 6 holds also when the prosecutor alone asks for dismissal and there is no private accuser; the text states it for the request of both. -/
inductive NoAccusation where
  | mustDismiss
  | backToAccusers
  /-- He may first tell the offended (fifteen days at most) or ask the superior of the prosecutor (ten days), then he dismisses. -/
  | mayLookForAccuser
  deriving DecidableEq, Repr
def noAccusation (privateAccuserAsksDismissal : Bool) (exemption : Option Nat) : NoAccusation :=
  if (exemption.map goesOnForMeasures).getD false then .backToAccusers
  else if privateAccuserAsksDismissal then .mustDismiss else .mayLookForAccuser

/-- Self-defence (number 4) and duty (number 7) end the case; insanity (number 1) and necessity (number 5) do not. -/
theorem exemption_cases :
    noAccusation true (some 4) = .mustDismiss ∧ noAccusation true (some 7) = .mustDismiss ∧ noAccusation true (some 1) = .backToAccusers ∧ noAccusation true (some 5) = .backToAccusers := by decide

/-- One accuser is enough to open the trial, the prosecutor or a private one. `none` when the popular accuser alone asks: the article does not name him. The judge refuses only when the act is no offence or no rational indications weigh against the accused.
    [LECRIM art. 783] «Solicitada la apertura del juicio oral por el Ministerio Fiscal o la acusación particular, el Juez de Instrucción la acordará, salvo que estimare que concurre el supuesto del número 2 del artículo 637 o que no existen indicios racionales de criminalidad contra el acusado, en cuyo caso acordará el sobreseimiento que corresponda conforme a los artículos 637 y 641.» -/
def trialOpens (askedByProsecutorOrPrivateAccuser askedByPopularAccuser noOffence : Bool) (rationalIndications : Finding) : Option Bool :=
  if noOffence || (!askedByProsecutorOrPrivateAccuser && !askedByPopularAccuser) then some false
  else match rationalIndications.decide true false with
    | some true => if askedByProsecutorOrPrivateAccuser then some true else none
    | r => r

/-- Without an accuser no trial, whatever the judge thinks of the evidence. -/
theorem no_accuser_no_trial (n : Bool) (f : Finding) : trialOpens false false n f = some false := by simp [trialOpens]

theorem popular_accuser_alone : trialOpens false true false .established = none ∧ trialOpens true false false .established = some true ∧ trialOpens false true false .denied = some false := by decide

/-- The accuser who had asked for dismissal gets three days to accuse after all, unless he gave it up. [LECRIM art. 783] «el Secretario judicial dará nuevo traslado a quien hubiere solicitado el sobreseimiento por plazo de tres días para que formule escrito de acusación, salvo que hubiere renunciado a ello» -/
def secondChanceDays (askedDismissal gaveUp : Bool) : Option Nat := if askedDismissal && !gaveUp then some 3 else none

/-- The order that opens the trial cannot be appealed, save on arrest and prison. [LECRIM art. 783] «Contra el auto que acuerde la apertura del juicio oral no se dará recurso alguno, excepto en lo relativo a la situación personal, pudiendo el acusado reproducir ante el órgano de enjuiciamiento las peticiones no atendidas.» -/
def openingAppealable (onlyPersonalSituation : Bool) : Bool := onlyPersonalSituation

/-! ## The defence: three days and ten days -/

/-- Last days to appear with lawyer and *procurador*, and to hand in the defence brief (one term for all accused and third parties).
    [LECRIM art. 784] «para que en el plazo de tres días comparezca en la causa con Abogado que le defienda y Procurador que le represente» «dará traslado de las actuaciones originales, o mediante fotocopia, a los designados como acusados y terceros responsables en los escritos de acusación, para que en plazo común de diez días presenten escrito de defensa frente a las acusaciones formuladas» -/
def appearsBy (p : Place) (summoned : Date) : Date := courtDaysExpiry p false summoned 3
def defenceBy (p : Place) (handedOver : Date) : Date := courtDaysExpiry p false handedOver 10
theorem defence_example : appearsBy .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 5⟩ ∧ defenceBy .plain ⟨2026, 3, 2⟩ = ⟨2026, 3, 16⟩ := by decide

/-- What the defence can still do about evidence. After its time it is taken to oppose, and proposes only what it brings along to the trial; it may ask in good time for letters to be sent.
    [LECRIM art. 784] «Si la defensa no presentare su escrito en el plazo señalado, se entenderá que se opone a las acusaciones y seguirá su curso el procedimiento, sin perjuicio de la responsabilidad en que pueda incurrirse» «Una vez precluido el trámite para presentar su escrito, la defensa sólo podrá proponer la prueba que aporte en el acto del juicio oral para su práctica en el mismo, sin perjuicio de que, además, pueda interesar previamente que se libren las comunicaciones necesarias, siempre que lo haga con antelación suficiente respecto de la fecha señalada para el juicio, y de lo previsto en el párrafo segundo del apartado 1 del artículo 785» «Todo ello se entiende sin perjuicio de que si los afectados consideran que se ha producido indefensión puedan aducirlo» -/
inductive DefenceEvidence where | anyRelevant | onlyBroughtToTrial
  deriving DecidableEq, Repr
def silentDefence (briefInTime : Bool) : DefenceEvidence := if briefInTime then .anyRelevant else .onlyBroughtToTrial
/-- Evidence that comes after the briefs, whoever brings it, also a defence that was silent. -/
inductive LateEvidence where
  /-- Reports, certificates and other documents. -/
  | document
  /-- Other evidence of which the party knew nothing when the briefs were written, or only learned after the preliminary hearing. -/
  | unknownAtBriefs | unknownAtHearing
  | knownBefore
  deriving DecidableEq, Repr
/-- At the preliminary hearing. [LECRIM art. 785] «Podrán igualmente proponer la incorporación de informes, certificaciones y otros documentos. También podrán proponer la práctica de pruebas de las que las partes no hubieran tenido conocimiento en el momento de formular sus escritos de acusación o defensa.» -/
def LateEvidence.atPreliminaryHearing (e : LateEvidence) : Bool := e != .knownBefore
/-- At the start of the trial. [LECRIM art. 787] «Al inicio de las sesiones del juicio, únicamente podrá solicitarse la incorporación de informes, certificaciones y otros documentos. También podrá proponerse la práctica de pruebas de las que las partes no hubieran tenido conocimiento al momento de celebrar la comparecencia prevista en el artículo 785.» -/
def LateEvidence.atTrial (e : LateEvidence) : Bool := e == .document || e == .unknownAtHearing
/-- A witness found between the briefs and the hearing must be named at the hearing: at the trial it is too late. -/
theorem name_him_at_the_hearing : LateEvidence.unknownAtBriefs.atPreliminaryHearing = true ∧ LateEvidence.unknownAtBriefs.atTrial = false := by decide

/-- Silence is not acceptance. -/
def silenceAcceptsAccusation : Bool := false

/-- Rules of the act on the trial, with the article where they are since 3 April 2025 and where another article still looks for them. -/
inductive MovedRule where
  /-- Limits of the penalty for a trial in absence: sought by arts. 775, 784.4 and 793. -/
  | absenceLimits
  /-- Agreed judgment: sought by arts. 784.3 and 801. -/
  | agreement
  /-- Date of the trial: sought by arts. 788 and 800. -/
  | dateOfTrial
  /-- Questions raised before the evidence, such as nullity for want of defence: sought by art. 784. -/
  | preliminaryQuestions
  deriving DecidableEq, Repr
def MovedRule.isIn : MovedRule → List String | .absenceLimits => ["787"] | .agreement => ["785", "787-ter"] | .dateOfTrial => ["786"] | .preliminaryQuestions => ["785"]
def MovedRule.soughtIn : MovedRule → String | .absenceLimits => "786" | .agreement => "787" | .dateOfTrial => "785" | .preliminaryQuestions => "786"

/-- FINDING: the reform of 2025 moved four rules by one article and left the references to them as they were. The warrant for the accused who cannot be found, the agreement in the defence brief, the complaint of a silent defence and the new date of a suspended trial all point to an article that now speaks of something else. Reading adopted in this module: each points to the rule it had in view.
    [LECRIM art. 784] «si la pena solicitada excediera de los límites establecidos en el párrafo segundo del apartado 1 del artículo 786» «la defensa podrá manifestar su conformidad con la acusación en los términos previstos en el artículo 787» «puedan aducirlo de acuerdo con lo previsto en el apartado 2 del artículo 786»
    [LECRIM art. 788] «se hará por el Secretario judicial, para la fecha más inmediata posible, ajustándose a lo previsto en el artículo 785.2 de la presente Ley» -/
theorem references_left_behind (r : MovedRule) : r.soughtIn ∉ r.isIn := by cases r <;> decide

/-- When the accused is sought by a warrant and declared in default (*rebeldía*). The article joins two cases by "and, in any case": whereabouts unknown with no address given, and a penalty asked for above the limits for a trial in absence.
    [LECRIM art. 784] «Si, abierto el juicio oral, los acusados se hallaren en ignorado paradero y no hubieren hecho la designación de domicilio a que se refiere el artículo 775 y, en cualquier caso, si la pena solicitada excediera de los límites establecidos» «el Juez mandará expedir requisitoria para su llamamiento y busca, declarándolos rebeldes, si no comparecieran o no fueren hallados»
    Reading adopted: the second case too supposes that he cannot be found. -/
def warrantIssued (whereaboutsUnknown addressGiven aboveAbsenceLimits : Bool) : Bool := whereaboutsUnknown && (!addressGiven || aboveAbsenceLimits)

/-- Whoever gave an address and faces two years at most can be tried without being found. -/
theorem address_allows_trial : warrantIssued true true false = false ∧ warrantIssued true false false = true := by decide

/-! ## Preliminary hearing -/

/-- Where questions of competence, fundamental rights, nullity and the like are raised before evidence is taken. The hearing exists only in cases opened since the reform of 2025 (`Procedure.underReform`).
    [LO:2025:1 art. dt-9] «Las previsiones recogidas por la presente ley serán aplicables exclusivamente a los procedimientos incoados con posterioridad a su entrada en vigor.»
    Older cases: at the start of the trial, [LECRIM@2025-04-02 art. 786] «Seguidamente, a instancia de parte, el Juez o Tribunal abrirá un turno de intervenciones para que puedan las partes exponer lo que estimen oportuno acerca de la competencia del órgano judicial, vulneración de algún derecho fundamental, existencia de artículos de previo pronunciamiento, causas de la suspensión de juicio oral, nulidad de actuaciones, así como sobre el contenido y finalidad de la pruebas propuestas o que se propongan para practicarse en el acto.»
    There the evidence was admitted before by a written order, and refused evidence can be asked for again until the trial begins ([LECRIM@2025-04-02 art. 785] «la parte a la que fue denegada pueda reproducir su petición al inicio de las sesiones del juicio oral»). -/
inductive PreliminaryStage where | separateHearing | startOfTrial
  deriving DecidableEq, Repr
def preliminaryStage (opened : Date) : PreliminaryStage := if Procedure.underReform opened then .separateHearing else .startOfTrial
theorem stage_by_opening : preliminaryStage ⟨2025, 4, 2⟩ = .startOfTrial ∧ preliminaryStage ⟨2025, 4, 3⟩ = .separateHearing := by decide

/-- One part of the reform reaches older cases that had not been tried on 3 April 2025: the oral judgment on an agreement, with the decision on suspension of the penalty and the time to pay.
    [LO:2025:1 art. dt-9] «Las modificaciones del apartado 9 del artículo 785 y del apartado 6 del artículo 787 ter de la Ley de Enjuiciamiento Criminal, serán de aplicación a los procedimientos en los que no se haya celebrado juicio oral a la entrada en vigor de esta ley.» -/
def newOralAgreedJudgment (opened : Date) (triedBeforeReform : Bool) : Bool := decide (Procedure.underReform opened) || !triedBeforeReform

/-- What can be raised. [LECRIM art. 785] «convocará al fiscal y a las partes a una audiencia preliminar en la que podrán exponer lo que estimen oportuno acerca de la posibilidad de conformidad del acusado o acusados, la competencia del órgano judicial, la vulneración de algún derecho fundamental, la existencia de artículos de previo pronunciamiento, causas de la suspensión de juicio oral, nulidad de actuaciones, así como sobre el contenido, finalidad o nulidad de las pruebas propuestas» -/
inductive PreliminaryIssue where
  | agreement | competence | fundamentalRight | priorPlea | suspension | nullity | evidence
  deriving DecidableEq, Repr

/-- Whether the hearing goes on although someone is missing. The accused and his lawyer must attend, but the unjustified absence of a party duly summoned stops nothing that can be settled without him.
    [LECRIM art. 785] «La celebración de la audiencia preliminar requiere la asistencia del acusado y del abogado defensor. La celebración de la audiencia preliminar no se suspenderá por la inasistencia injustificada de la persona acusada que haya sido debidamente citada ni tampoco por la incomparecencia injustificada de las demás partes citadas en forma, celebrándose a los efectos de sustanciar las cuestiones que puedan resolverse en ausencia.»
    Readings adopted: since only unjustified absence is said not to stop the hearing, justified absence stops it; and it is not held without the defence lawyer, whose presence is required and whose absence the exception does not mention. What needs the accused himself, such as an agreement, cannot be settled without him. -/
def hearingGoesOn (defenceLawyerPresent someoneAbsent dulySummoned absenceJustified : Bool) : Bool :=
  defenceLawyerPresent && (!someoneAbsent || (dulySummoned && !absenceJustified))

/-- Decided by word of mouth, or in writing within ten days when it is complex. No appeal, only a protest and the appeal against the judgment, unless the decision ends the case.
    [LECRIM art. 785] «resolverá sobre el resto de cuestiones planteadas de forma oral, salvo que, por la complejidad de las cuestiones planteadas, hubiera de serlo por escrito, en cuyo caso el auto habrá de ser dictado en el plazo de diez días. Contra la resolución adoptada no cabrá recurso alguno, sin perjuicio de la pertinente protesta y de que la cuestión pueda ser reproducida, en su caso, en el recurso frente a la sentencia, salvo que dicha resolución ponga fin al procedimiento, en cuyo caso será susceptible de recurso de apelación, en el plazo y con las formalidades prevenidas en los artículos 790 y siguientes» -/
def preliminaryAppealDays (endsTheCase : Bool) : Option Nat := if endsTheCase then some 10 else none

/-! ## Judgment by acceptance -/

/-- Moments at which the accused can accept the accusation in this procedure. -/
inductive AcceptanceMoment where
  | admissionBeforeJudge | defenceBrief | jointBrief | preliminaryHearing | trialBeforeEvidence | trialAfterEvidence
  deriving DecidableEq, Repr

/-- [LECRIM art. 784] «En su escrito, firmado también por el acusado, la defensa podrá manifestar su conformidad con la acusación» «Dicha conformidad podrá ser también prestada con el nuevo escrito de calificación que conjuntamente firmen las partes acusadoras y el acusado junto con su Letrado, en cualquier momento anterior a la celebración de las sesiones del juicio oral»
    [LECRIM art. 785] «las partes podrán pedir al juez, jueza o tribunal que proceda a dictar sentencia de conformidad»
    [LECRIM art. 787-ter] «Antes de iniciarse la práctica de la prueba, la defensa, con la conformidad del acusado presente, podrá pedir al juez, jueza o tribunal que proceda a dictar sentencia de conformidad»
    What makes the agreement bind is `Procedure.PleaAgreement.binds`. -/
def AcceptanceMoment.possible (m : AcceptanceMoment) : Bool := m != .trialAfterEvidence

/-- Only the acceptance that turns the case into a fast one carries the third less by law; at every other moment the penalty is what the accusers ask. [LECRIM art. 779] «ordenará la continuación de las actuaciones por los trámites previstos en los artículos 800 y 801» -/
def AcceptanceMoment.thirdLessByLaw (m : AcceptanceMoment) : Bool := m == .admissionBeforeJudge
theorem discount_only_early (m : AcceptanceMoment) (h : m.thirdLessByLaw = true) : m = .admissionBeforeJudge := by cases m <;> simp_all [AcceptanceMoment.thirdLessByLaw]

/-- What the judge does with an agreement. If he finds the classification or the penalty wrong, he asks the gravest accuser to change the brief, and the accused must agree again; doubts on the free will of the accused send the case to trial, and so does the request of his own lawyer, against the accused, if the court finds it well founded (`lawyersObjectionUpheld`).
    [LECRIM art. 787-ter] «En caso de que el juez, la jueza o el tribunal considerare incorrecta la calificación formulada o entendiere que la pena solicitada no procede legalmente, requerirá a la parte que presentó el escrito de acusación más grave para que manifieste si se ratifica o no en él. Sólo cuando la parte requerida modificare su escrito de acusación en términos tales que la calificación sea correcta y la pena solicitada sea procedente, y el acusado preste de nuevo su conformidad, podrá el juez, la jueza o el tribunal dictar sentencia de conformidad. En otro caso, ordenará la continuación del juicio.» «Cuando el juez, la jueza o el tribunal albergue dudas sobre si el acusado ha prestado libremente su conformidad, acordará la continuación del juicio.» «También podrá acordar la continuación del juicio cuando, no obstante la conformidad de la persona acusada, su defensor o defensora lo considere necesario y el juez, la jueza o el tribunal estime fundada su petición.» -/
def agreedJudgment (doubtsOnFreeWill lawyersObjectionUpheld correct accuserCorrects accusedAgreesAgain : Bool) : Bool :=
  !doubtsOnFreeWill && !lawyersObjectionUpheld && (correct || (accuserCorrects && accusedAgreesAgain))

/-- The judge never writes the correction himself: without the accuser there is a trial. -/
theorem judge_cannot_correct (d o a : Bool) : agreedJudgment d o false false a = false := by cases d <;> cases o <;> cases a <;> rfl

/-! ## Trial and judgment -/

/-- A company accused is tried through its appointed person, who cannot also be a witness; if he stays away the trial goes on with its lawyer and *procurador*.
    [LECRIM art. 787-bis] «No se podrá designar a estos efectos a quien haya de declarar en el juicio como testigo.» «la incomparecencia de la persona especialmente designada por la persona jurídica para su representación no impedirá en ningún caso la celebración de la vista, que se llevará a cabo con la presencia del Abogado y el Procurador de ésta» The article opens this second rule with «No obstante lo anterior». -/
def mayRepresentCompany (willBeWitness : Bool) : Bool := !willBeWitness
def companyTrialHeld (_representativeThere lawyerThere procuradorThere : Bool) : Bool := lawyerThere && procuradorThere

/-- Days of a pause of the trial, at most; days of the court, reading adopted from the general rule: [LO:1985:6 art. 185] «En los señalados por días quedarán excluidos los inhábiles.» [LECRIM art. 788] «Excepcionalmente, podrá acordar el Juez o Tribunal la suspensión o aplazamiento de la sesión, hasta el límite máximo de treinta días, en los supuestos del artículo 746, conservando su validez los actos realizados, salvo que se produzca la sustitución del Juez»
    «Cuando, en sus conclusiones definitivas, la acusación cambie la tipificación penal de los hechos o se aprecien un mayor grado de participación o de ejecución o circunstancias de agravación de la pena, el Juez o Tribunal podrá considerar un aplazamiento de la sesión, hasta el límite de diez días, a petición de la defensa» -/
inductive Pause where | groundOfArticle746 | graverFinalAccusation
  deriving DecidableEq, Repr
def Pause.maxDays : Pause → Nat | .groundOfArticle746 => 30 | .graverFinalAccusation => 10

/-- Judgment within five days of the end of the trial, or at once by word of mouth: that is open to the single judge (*Juez de lo Penal*), and to every court for an agreed judgment. If all say that they will not appeal it is final on the spot. [LECRIM art. 789] «La sentencia se dictará dentro de los cinco días siguientes a la finalización del juicio oral.» «Si el Fiscal y las partes, conocido el fallo, expresasen su decisión de no recurrir, el Juez, en el mismo acto, declarará la firmeza de la sentencia» -/
def judgmentDays : Nat := 5
def finalOnTheSpot (oral prosecutorWaives allPartiesWaive : Bool) : Bool := oral && prosecutorWaives && allPartiesWaive

/-- FINDING: art. 789.3 lets the court convict of another offence if an accuser took up what the court put to the parties under the second paragraph of art. 788.3; since the reform of 2021 inserted a new second section, that paragraph is in art. 788.4, and art. 788.3 speaks of expert reports on drugs. Numbers: section named, section where the rule is.
    [LECRIM art. 789] «salvo que alguna de las acusaciones haya asumido el planteamiento previamente expuesto por el Juez o Tribunal dentro del trámite previsto en el párrafo segundo del artículo 788.3»
    [LECRIM art. 788] «El informe pericial podrá ser prestado sólo por un perito.» «El requerimiento podrá extenderse a solicitar del Ministerio Fiscal y de los letrados un mayor esclarecimiento de hechos concretos de la prueba» -/
theorem thesis_of_the_court_misplaced : let sectionNamed := 3; let sectionWithRule := 4; sectionNamed ≠ sectionWithRule := by decide

/-! ## Appeal against the judgment -/

/-- Days of each step. -/
structure AppealSteps where
  appeal : Nat
  /-- To cure a defect of the brief, at most. -/
  cure : Nat
  others : Nat
  /-- To answer an appeal that joins the first one. -/
  answerToJoined : Nat
  /-- Judgment after a hearing, and after the file came when there is none. -/
  judgmentAfterHearing : Nat
  judgmentWithoutHearing : Nat
  deriving DecidableEq, Repr

/-- [LECRIM art. 790] «El recurso podrá ser interpuesto por cualquiera de las partes, dentro de los diez días siguientes a aquel en que se les hubiere notificado la sentencia.» «Las demás partes podrán impugnar la adhesión, en el plazo de dos días» «En caso de apreciar la concurrencia de algún defecto subsanable, concederá al recurrente un plazo no superior a tres días para la subsanación.» «dará traslado del escrito de formalización a las demás partes por un plazo común de diez días»
    [LECRIM art. 792] «La sentencia de apelación se dictará dentro de los cinco días siguientes a la vista oral, o dentro de los diez días siguientes a la recepción de las actuaciones por la Audiencia cuando no hubiere resultado procedente su celebración.» -/
def ordinarySteps : AppealSteps := ⟨10, 3, 10, 2, 5, 10⟩

/-- The fast trial. [LECRIM art. 803] «se sustanciará conforme a lo previsto en los artículos 790 a 792, con las siguientes especialidades: 1.ª El plazo para presentar el escrito de formalización será de cinco días. 2.ª El plazo de las demás partes para presentar escrito de alegaciones será de cinco días. 3.ª La sentencia habrá de dictarse dentro de los tres días siguientes a la celebración de la vista, o bien dentro de los cinco días siguientes a la recepción de las actuaciones, si no se celebrare vista.» -/
def fastSteps : AppealSteps := ⟨5, 3, 5, 2, 3, 5⟩

/-- Light offences. [LECRIM art. 976] «La sentencia es apelable en el plazo de los cinco días siguientes al de su notificación.» «El recurso se formalizará y tramitará conforme a lo dispuesto en los artículos 790 a 792.» -/
def lightSteps : AppealSteps := { ordinarySteps with appeal := 5 }

/-- FINDING: for a light offence the one who appeals has five days and those who answer have ten, twice as many; in the two other procedures both sides have the same. Art. 976 shortens the first term only and sends for the rest to the ordinary rules. -/
theorem light_offence_unequal_terms :
    lightSteps.appeal < lightSteps.others ∧ ordinarySteps.appeal = ordinarySteps.others ∧ fastSteps.appeal = fastSteps.others := by decide

/-- Last day of the others to answer the appeal. -/
def answersBy (p : Place) (s : AppealSteps) (handedOver : Date) : Date := courtDaysExpiry p false handedOver s.others

/-- A party that let its own term pass can still join the appeal of another when answering it; its appeal falls with the first.
    [LECRIM art. 790] «La parte que no hubiera apelado en el plazo señalado podrá adherirse a la apelación en el trámite de alegaciones previsto en el apartado 5, ejercitando las pretensiones y alegando los motivos que a su derecho convengan. En todo caso, este recurso quedará supeditado a que el apelante mantenga el suyo.» -/
def joinedAppealHeard (joinedInAnswer firstAppealMaintained : Bool) : Bool := joinedInAnswer && firstAppealMaintained

/-- New evidence on appeal. [LECRIM art. 790] «la práctica de las diligencias de prueba que no pudo proponer en la primera instancia, de las propuestas que le fueron indebidamente denegadas, siempre que hubiere formulado en su momento la oportuna protesta, y de las admitidas que no fueron practicadas por causas que no le sean imputables» -/
inductive EvidenceOnAppeal where
  | couldNotPropose | wronglyRefused (protested : Bool) | admittedNotTaken (hisFault : Bool) | forgotten
  deriving DecidableEq, Repr
def EvidenceOnAppeal.admissible : EvidenceOnAppeal → Bool
  | .couldNotPropose => true | .wronglyRefused p => p | .admittedNotTaken f => !f | .forgotten => false

/-- Nullity of the trial for a defect that left the appellant without defence: he must have asked for its cure below, unless it was too late for that. [LECRIM art. 790] «deberá acreditarse haberse pedido la subsanación de la falta o infracción en la primera instancia, salvo en el caso de que se hubieren cometido en momento en el que fuere ya imposible la reclamación» -/
def nullityCanBeAsked (askedForCure cureNoLongerPossible : Bool) : Bool := askedForCure || cureNoLongerPossible

/-- Hearing on appeal: decision on evidence in three days, the hearing within fifteen. [LECRIM art. 791] «el Tribunal resolverá en tres días sobre la admisión de la propuesta» «El Secretario judicial señalará la vista dentro de los quince días siguientes» -/
def evidenceDecisionDays : Nat := 3
def hearingWithinDays : Nat := 15

/-- After the appeal: cassation only as art. 847 says, or review of a final judgment, or annulment for one convicted in absence.
    [LECRIM art. 792] «Contra la sentencia dictada en apelación solo cabrá recurso de casación en los supuestos previstos en el artículo 847, sin perjuicio de lo establecido respecto de la revisión de sentencias firmes, o en el artículo siguiente para la impugnación de sentencias firmes dictadas en ausencia del acusado.» -/
inductive AfterAppeal where | cassation | review | annulmentOfAbsent
  deriving DecidableEq, Repr

/-- Last day for the person convicted in absence to ask for annulment: the term of the appeal in that procedure, from the day on which it is shown that he knew the judgment, however long ago it was given, and also if others had appealed.
    [LECRIM art. 793] «La sentencia dictada en ausencia, haya sido o no apelada, es susceptible de ser recurrida en anulación por el condenado en el mismo plazo y con iguales requisitos y efectos que los establecidos en el recurso de apelación. El plazo se contará desde el momento en que se acredite que el condenado tuvo conocimiento de la sentencia.» -/
def absentAnnulmentBy (p : Place) (s : AppealSteps) (knew : Date) : Date := courtDaysExpiry p false knew s.appeal

theorem absent_example :
    absentAnnulmentBy .plain ordinarySteps ⟨2026, 3, 2⟩ = ⟨2026, 3, 16⟩ ∧ absentAnnulmentBy .plain fastSteps ⟨2026, 3, 2⟩ = ⟨2026, 3, 9⟩ := by decide

/-! ## Enforcement -/

/-- Days of the steps when the judgment left the damages open: the others answer, all are heard on the evidence, the judge fixes the sum. Evidence outside the bases of the judgment is refused.
    [LECRIM art. 794] «Si no se hubiere fijado en el fallo la cuantía indemnizatoria, cualquiera de las partes podrá instar, durante la ejecución de la sentencia, la práctica de las pruebas que estime oportunas para su precisa determinación.» «en el plazo común de diez días, pidan por escrito lo que a su derecho convenga. El Juez o Tribunal rechazará la práctica de pruebas que no se refieran a las bases fijadas en la sentencia. Practicada la prueba, y oídas las partes por un plazo común de cinco días, se fijará mediante auto, en los cinco días siguientes, la cuantía de la responsabilidad civil. El auto dictado por el Juez de lo Penal será apelable ante la Audiencia respectiva.» -/
def damagesSteps : List Nat := [10, 5, 5]

/-- The driving licence is taken at once when the judgment is final. [LECRIM art. 794] «En los casos en que se haya impuesto la pena de privación del derecho a conducir vehículos a motor y ciclomotores, el Secretario judicial procederá a la inmediata retirada del permiso y licencia habilitante, si tal medida no estuviera ya acordada» -/
def licenceTaken (judgmentFinal lossOfDriving : Bool) : Bool := judgmentFinal && lossOfDriving

end SpanishLaw.Criminal.AbbreviatedProcedure
