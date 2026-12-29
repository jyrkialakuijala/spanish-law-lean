import SpanishLaw.Public.CivilProcedure
import SpanishLaw.Core.Months

/-!
# The course of a civil trial at first instance

Claim, answer, counterclaim, set-off, documents, absence, judgment and default in the ordinary and the oral procedure, with their time limits.

COVERS L:2000:1 264, 265, 269-271, 399-414, 434-440, 442-444, 447, 496-502
LEFT OUT L:2000:1 135: filing in general, in `CivilProcedure`
LEFT OUT L:2000:1 447-bis, 753: the times to answer are used; the rest of these proceedings
LEFT OUT L:2000:1 264, 399: identification of the parties, electronic addresses, order of the brief
LEFT OUT L:2000:1 265: kinds of documents; expert opinions announced and delivered later
LEFT OUT L:2000:1 270: documents in hearings by video
LEFT OUT L:2000:1 438-bis: pilot judgments on general terms
LEFT OUT L:2000:1 439-bis: prior claim on terms of mortgage loans, in `PreliminaryNegotiation`
LEFT OUT L:2000:1 402, 409, 412, 413: objection to joinder, change of the claim, loss of interest during the trial
LEFT OUT L:2000:1 403, 404, 405: further grounds on which the clerk asks the court; notice to the competition authority; correction of defects
LEFT OUT L:2000:1 406: referral to the commercial courts
LEFT OUT L:2000:1 414: hearing by video; powers of the *procurador*
LEFT OUT L:2000:1 435, 436: evidence after the trial
LEFT OUT L:2000:1 434: stay for a competition procedure
LEFT OUT L:2000:1 437, 438: special forms for evictions and occupied dwellings (`Eviction`); proposal of evidence
LEFT OUT L:2000:1 437: joinder in matrimonial cases
LEFT OUT L:2000:1 439: numbers 2 and 4 and the last one, on documents to join
LEFT OUT L:2000:1 441: inheritance, new work and occupied dwellings (`Eviction`)
LEFT OUT L:2000:1 440, 443: contents of the summons; referral to negotiation during the hearing
LEFT OUT L:2000:1 447: notice of the judgment; day of the eviction
LEFT OUT L:2000:1 497, 498: ways to serve the absent defendant
LEFT OUT L:2000:1 500, 501: publication on the board of the courts
-/

namespace SpanishLaw.Public.CivilTrial

open SpanishLaw.Core
open SpanishLaw.Public.CivilProcedure

/-! ## Admission of the claim -/

/-- Facts on which the admission of a claim depends, as far as the act names them. -/
structure Filing where
  /-- Whether a prior attempt at negotiation is a condition (`PreliminaryNegotiation`). -/
  negotiationRequired : Bool
  /-- Document of the attempt, or a declaration that the address of the defendant or a means to reach him is unknown. -/
  negotiationShown : Bool
  negotiationDescribed : Bool
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 264] «El documento que acredite haberse intentado la actividad negociadora previa a la vía judicial cuando la ley exija dicho
    intento como requisito de procedibilidad, o declaración responsable de la parte de la imposibilidad de llevar a cabo la actividad negociadora
    previa a la vía judicial por desconocer el domicilio de la parte demandada o el medio por el que puede ser requerido.»
    [L:2000:1 art. 399] «se hará constar en la demanda la descripción del proceso de negociación previo llevado a cabo o la imposibilidad del mismo»
    «salvo en los supuestos exceptuados en la Ley de este requisito de procedibilidad»
    [L:2000:1 art. 403] «Las demandas sólo se inadmitirán en los casos y por las causas expresamente previstas en esta Ley.» «No se admitirán las demandas
    cuando no se acompañen a ella los documentos que la ley expresamente exija para la admisión de aquellas»
    [L:2000:1 art. 269] «No se admitirán las demandas a las que no se acompañen los documentos a que se refiere el artículo 266.» -/
def admissible (f : Filing) : Bool := !f.negotiationRequired || (f.negotiationShown && f.negotiationDescribed)

/-- Claims in the oral procedure that the act turns away. In 2025 the Constitutional Court annulled letter c) of paragraph 6 and the whole of paragraph 7
    of art. 439, which asked large holders to show the vulnerability of the occupant and a prior conciliation; they are not modelled.
    [L:2000:1 art. 439] «No se admitirán las demandas que pretendan retener o recobrar la posesión si se interponen transcurrido el plazo de un año a contar
    desde el acto de la perturbación o el despojo.» «si el arrendador no indicare las circunstancias concurrentes que puedan permitir o no, en
    el caso concreto, la enervación del desahucio» «cuando no se acompañe a la demanda documento que justifique haber practicado el consumidor una
    reclamación previa extrajudicial» «no se admitirán las demandas, que pretendan la recuperación de la posesión de una finca, en que no se
    especifique» «Si el inmueble objeto de las mismas constituye vivienda habitual de la persona ocupante.» «Si concurre en la parte demandante la condición de
    gran tenedora de vivienda» «En el caso de indicarse que no se tiene la condición de gran tenedor, a efectos de corroborar tal extremo, se deberá
    adjuntar a la demanda certificación del Registro de la Propiedad» (`registryCertificateNeeded`)
    [L:2000:1 art. 135] «si estuviere sujeta a plazo, procesal o sustantivo, podrá efectuarse hasta las quince horas del día hábil siguiente al del
    vencimiento del plazo» -/
inductive OralClaim where
  /-- `land`: the claimant wants land or a building back, and must say the same two things as a landlord. -/
  | possession (disturbed filed : Date) (land saysIfHome saysIfLargeHolder : Bool)
  /-- What the landlord must say on *enervación* concerns buildings and urban land only. -/
  | rentEviction (urban saysWhetherPaymentCanStopIt saysIfHome saysIfLargeHolder : Bool)
  /-- Land or a building back at the end of a lease, from one who holds it on sufferance, or on the strength of the land registry. -/
  | otherRecovery (saysIfHome saysIfLargeHolder : Bool)
  /-- A consumer claims back what was paid under an unfair term of a loan secured on real estate. -/
  | mortgageTermRefund (priorClaimShown : Bool)
  | other
  deriving DecidableEq, Repr

/-- `hour` is that of the filing; it matters on the working day after the year. -/
def oralAdmissible (p : Place) (hour : Nat) : OralClaim → Bool
  | .possession disturbed filed land home large => filedInTime p false (disturbed.addYears 1) filed hour && (!land || (home && large))
  | .rentEviction urban a b c => (!urban || a) && b && c
  | .otherRecovery home large => home && large
  | .mortgageTermRefund prior => prior
  | .other => true

theorem possession_after_a_year :
    oralAdmissible .plain 19 (.possession ⟨2026, 3, 10⟩ ⟨2027, 3, 10⟩ true true true) = true ∧
    oralAdmissible .plain 14 (.possession ⟨2026, 3, 10⟩ ⟨2027, 3, 11⟩ true true true) = true ∧
    oralAdmissible .plain 15 (.possession ⟨2026, 3, 10⟩ ⟨2027, 3, 11⟩ true true true) = false := by decide

/-- Who asks back a dwelling held on sufferance must say whether it is the home of the occupant, like a landlord. -/
theorem sufferance_needs_statements (p : Place) (h : Nat) : oralAdmissible p h (.otherRecovery false true) = false := rfl

/-- Whether a certificate on his properties must be joined to a claim for land. The act does not say that the claim is refused without it. -/
def registryCertificateNeeded (saysLargeHolder : Bool) : Bool := !saysLargeHolder

/-- All that is known must be said at once.
    [L:2000:1 art. 400] «habrán de aducirse en ella cuantos resulten conocidos o puedan invocarse al tiempo de interponerla, sin que sea admisible reservar
    su alegación para un proceso ulterior» «se entenderá sin perjuicio de las alegaciones complementarias o de hechos nuevos o de nueva noticia
    permitidas en esta Ley en momentos posteriores a la demanda y a la contestación» -/
def groundBarredLater (couldBeInvokedThen : Bool) : Bool := couldBeInvokedThen

/-- The court seised is fixed on the day of filing.
    [L:2000:1 art. 410] «La litispendencia, con todos sus efectos procesales, se produce desde la interposición de la demanda, si después es admitida.»
    [L:2000:1 art. 411] «no modificarán la jurisdicción y la competencia, que se determinarán según lo que se acredite en el momento inicial de la
    litispendencia» -/
def pendingFrom (filed : Date) (admitted : Bool) : Option Date := if admitted then some filed else none

/-! ## Answer, counterclaim, set-off -/

/-- Court days to answer the claim. The five days are those of the summary claims on registered instalment sales and financial leases; for contact with
    relatives the time of the family proceedings holds, for the possession of an inheritance that of the persons called by the public notice.
    [L:2000:1 art. 250] «En estos casos el juicio verbal se sustanciará con las peculiaridades dispuestas en el Capítulo I del Título I del Libro IV»
    [L:2000:1 art. 753] «emplazándoles para que la contesten en el plazo de veinte días»
    [L:2000:1 art. 447-bis] «a los interesados que hubieran comparecido, para que la contesten en el plazo de veinte días»
    [L:2000:1 art. 441] «instando a los interesados a comparecer y reclamar mediante contestación a la demanda, en el plazo de cuarenta días, si consideran
    tener mejor derecho que el demandante»
    [L:2000:1 art. 404] «dará traslado de ella al demandado para que la conteste en el plazo de veinte días»
    [L:2000:1 art. 438] «dará traslado de ella al demandado para que la conteste por escrito en el plazo de diez días conforme a lo dispuesto para el
    juicio ordinario»
    [L:2000:1 art. 441] «emplazará al demandado por cinco días para que se persone en las actuaciones, por medio de procurador, al objeto de contestar a la
    demanda por alguna de las causas previstas en el apartado 3 del artículo 444» -/
def answerDays (m : Matter) (value : Option NatCents) : Nat :=
  match m with
  | .registeredInstalmentContract => 5
  | .contactWithRelatives | .appealFromPatentOffice => 20
  | .possessionOfInheritance => 40
  | _ => match track m value with
    | .ordinary => 20
    | .oral => 10

/-- Not every oral procedure has ten days: grandparents who ask to see a child, against a claim for money. -/
theorem oral_with_twenty_days :
    track .contactWithRelatives none = .oral ∧ answerDays .contactWithRelatives none = 20 ∧ answerDays .other (some (euros 9000)) = 10 := by decide

/-- Day on which the time to answer ends; a claim enlarged before the answer starts it anew.
    [L:2000:1 art. 401] «No se permitirá la acumulación de acciones después de contestada la demanda.» «el plazo para contestar a la demanda se volverá a
    contar desde el traslado de la ampliación de la demanda» -/
def answerExpiry (p : Place) (served : Date) (enlarged : Option Date) (m : Matter) (value : Option NatCents) : Date :=
  courtDaysExpiry p false (enlarged.getD served) (answerDays m value)

/-- A claim of 15 000 euros served on 1 June 2026 must be answered by 15 June, one cent more gives until 29 June. -/
theorem answer_example :
    answerExpiry .plain ⟨2026, 6, 1⟩ none .other (some (euros 15000)) = ⟨2026, 6, 15⟩ ∧
    answerExpiry .plain ⟨2026, 6, 1⟩ none .other (some (euros 15000 + 1)) = ⟨2026, 6, 29⟩ := by decide

/-- Silence or evasion in the answer. [L:2000:1 art. 405] «El tribunal podrá considerar el silencio o las respuestas evasivas del demandado como admisión
    tácita de los hechos que le sean perjudiciales.» Default is treated otherwise.
    [L:2000:1 art. 496] «La declaración de rebeldía no será considerada como allanamiento ni como admisión de los hechos de la demanda, salvo los casos en
    que la ley expresamente disponga lo contrario.» «excepto en los supuestos previstos en esta ley en que la declaración de rebeldía
    corresponda al Tribunal» -/
inductive Reaction where
  | silentOnFact
  | noAppearance (lawSaysAdmitted : Bool)
  deriving DecidableEq, Repr

/-- Whether the court may take the facts as admitted. -/
def mayCountAsAdmitted : Reaction → Bool
  | .silentOnFact => true
  | .noAppearance lawSaysSo => lawSaysSo

/-- Who answers and passes over a fact is worse off than who does not appear at all. -/
theorem silence_worse_than_absence : mayCountAsAdmitted .silentOnFact = true ∧ mayCountAsAdmitted (.noAppearance false) = false := by decide

/-- A counterclaim: its own procedure, what fixed that procedure, its link with the claim. -/
structure Counterclaim where
  matter : Matter
  value : Option NatCents
  connected : Finding
  /-- It asks for a definite relief and not only for dismissal of the claim. -/
  explicit : Bool
  deriving DecidableEq, Repr

/-- Whether the counterclaim can be heard; `none` while the link is not assessed.
    [L:2000:1 art. 406] «Sólo se admitirá la reconvención si existiere conexión entre sus pretensiones y las que sean objeto de la demanda principal.»
    «cuando la acción que se ejercite deba ventilarse en juicio de diferente tipo o naturaleza» «Sin embargo, podrá ejercitarse mediante reconvención la
    acción conexa que, por razón de la cuantía, hubiere de ventilarse en juicio verbal.» «En ningún caso se considerará formulada reconvención en el escrito
    del demandado que finalice solicitando su absolución»
    [L:2000:1 art. 438] «En ningún caso se admitirá reconvención en los juicios verbales que, según la ley, deban finalizar por sentencia sin efectos de cosa
    juzgada.» «se admitirá la reconvención siempre que no determine la improcedencia del juicio verbal y exista conexión» -/
def counterclaimHeard (main : Track) (mainWithoutResJudicata : Bool) (c : Counterclaim) : Option Bool :=
  if !c.explicit then some false
  else
    let trackFits := match main with
      | .ordinary => track c.matter c.value == .ordinary || (trackByMatter c.matter).isNone
      | .oral => !mainWithoutResJudicata && track c.matter c.value == .oral
    if !trackFits then some false else c.connected.decide true false

/-- Against an eviction for unpaid rent, which ends without *res judicata*, no counterclaim is heard, however closely connected. -/
theorem no_counterclaim_in_summary_trial (c : Counterclaim) : counterclaimHeard .oral true c = some false := by
  unfold counterclaimHeard; cases c.explicit <;> simp

/-- Court days to answer the counterclaim.
    [L:2000:1 art. 407] «podrán contestar a la reconvención en el plazo de veinte días a partir de la notificación de la demanda reconvencional»
    [L:2000:1 art. 438] «se regirá por las normas previstas en el juicio ordinario, salvo el plazo para su contestación que será de diez días» -/
def counterclaimAnswerDays : Track → Nat
  | .ordinary => 20
  | .oral => 10

/-- A set-off in the oral procedure is passed over if the credit exceeds the limit of that procedure; the defendant must sue for it elsewhere.
    [L:2000:1 art. 438] «Si la cuantía de dicho crédito fuese superior a la que determine que se siga el juicio verbal, el tribunal tendrá por no hecha tal
    alegación en la vista»
    In the ordinary procedure any credit is heard, and the decision on it is final.
    [L:2000:1 art. 408] «dicha alegación podrá ser controvertida por el actor en la forma prevenida para la contestación a la reconvención, aunque el demandado
    sólo pretendiese su absolución» «los pronunciamientos que la sentencia contenga sobre dichos puntos tendrán fuerza de cosa juzgada» -/
def setOffHeard : Track → NatCents → Bool
  | .ordinary, _ => true
  | .oral, credit => decide (credit ≤ oralLimit)

/-- FINDING: in the oral procedure the greater credit protects less. A defendant sued for 10 000 euros whose own credit is 15 000 is acquitted; with a credit
    of 15 001 he is condemned and has to sue. -/
theorem greater_credit_protects_less :
    setOffHeard .oral (euros 15000) = true ∧ setOffHeard .oral (euros 15001) = false ∧
    ¬ (∀ a b, a ≤ b → setOffHeard .oral a = true → setOffHeard .oral b = true) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  exact absurd (h (euros 15000) (euros 15001) (by decide) (by decide)) (by decide)

/-! ## Documents out of time -/

/-- State of a document that is filed after claim and answer. -/
structure LateDocument where
  /-- Dated after claim and answer, or after the preliminary hearing. -/
  madeLater : Bool
  /-- The later document could have been made or obtained before; then its date does not help. -/
  couldHaveBeenHadBefore : Bool
  /-- Filed by the claimant at the preliminary hearing or the oral hearing, relevant only through what the defendant said in his answer. -/
  relevantThroughAnswer : Bool
  /-- It is older, but the party shows that he did not know of it. -/
  unknownBefore : Bool
  /-- It could not be had, without fault of the party, who had named the place where it was. -/
  unobtainableAndAnnounced : Bool
  /-- Decision of a court or authority, not earlier than the closing speeches, that may decide the case. -/
  decisiveRuling : Bool
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 269] «Cuando con la demanda, la contestación o, en su caso, en la audiencia previa al juicio, no se presentara alguno de los documentos, medios,
    instrumentos, dictámenes e informes» «no podrá ya la parte presentar el documento posteriormente, ni solicitar que se traiga a los autos, excepto en
    los casos previstos en el artículo siguiente»
    [L:2000:1 art. 270] «Ser de fecha posterior a la demanda o a la contestación o, en su caso, a la audiencia previa al juicio, siempre que no se
    hubiesen podido confeccionar ni obtener con anterioridad a dichos momentos procesales.» «cuando la parte que los presente justifique no haber tenido antes
    conocimiento de su existencia» «por causas que no sean imputables a la parte, siempre que haya hecho oportunamente la designación»
    [L:2000:1 art. 265] «Los documentos en que las partes funden su derecho a la tutela judicial que pretenden.» «No obstante lo dispuesto en los apartados
    anteriores, el actor podrá presentar en la audiencia previa al juicio, o en la vista del juicio verbal» «cuyo interés o relevancia sólo se ponga de
    manifiesto a consecuencia de alegaciones efectuadas por el demandado en la contestación a la demanda»
    [L:2000:1 art. 271] «No se admitirá a las partes ningún documento, instrumento, medio, informe o dictamen que se presente después de la vista o juicio, sin
    perjuicio de lo previsto en la regla tercera del artículo 435» «Se exceptúan de lo dispuesto en el apartado anterior, las sentencias o
    resoluciones judiciales o de autoridad administrativa» -/
def lateDocumentHeard (afterTrial : Bool) (d : LateDocument) : Bool :=
  if afterTrial then d.decisiveRuling else (d.madeLater && !d.couldHaveBeenHadBefore) || d.relevantThroughAnswer || d.unknownBefore || d.unobtainableAndAnnounced

theorem ignorance_does_not_help_after_trial : lateDocumentHeard true ⟨false, false, true, true, true, false⟩ = false := by decide

/-- An expert's paper dated after the claim, which the party could have ordered before it, comes too late. -/
theorem later_date_is_not_enough : lateDocumentHeard false ⟨true, true, false, false, false, false⟩ = false := by decide

/-! ## Hearing, absence, judgment -/

inductive Present where
  | both
  | onlyClaimant
  | onlyDefendant
  | none
  deriving DecidableEq, Repr

inductive Course where
  | goesOn
  /-- Dismissed without a decision on the merits. -/
  | closed
  /-- The claimant counts as having withdrawn, pays costs and proven damage. -/
  | withdrawnWithCosts
  deriving DecidableEq, Repr

/-- Absence at the preliminary hearing of the ordinary procedure, for which a lawyer is always needed.
    [L:2000:1 art. 414] «Si no compareciere a la audiencia ninguna de las partes» «dictará auto de sobreseimiento del proceso» «También se sobreseerá el proceso
    si a la audiencia sólo concurriere el demandado y no alegare interés legítimo en que continúe el procedimiento» «Si fuere el demandado quien no
    concurriere, la audiencia se entenderá con el actor» «salvo que el demandado alegare interés legítimo en la continuación del procedimiento» -/
def preliminaryHearing (defendantWantsJudgment : Bool) : Present → Course
  | .none => .closed
  | .onlyDefendant => if defendantWantsJudgment then .goesOn else .closed
  | _ => .goesOn

/-- Absence at the hearing of the oral procedure. The article is silent on the absence of both: `none`.
    [L:2000:1 art. 442] «Si el demandante no asistiese a la vista, y el demandado no alegare interés legítimo en la continuación del proceso para que se dicte
    sentencia sobre el fondo, se tendrá en el acto por desistido a aquél de la demanda, se le impondrán las costas causadas y se le condenará a
    indemnizar al demandado comparecido, si éste lo solicitare y acreditare los daños y perjuicios sufridos.» «Si no compareciere el demandado, se
    procederá a la celebración del juicio.» -/
def oralHearing (defendantWantsJudgment : Bool) : Present → Option Course
  | .none => none
  | .onlyDefendant => some (if defendantWantsJudgment then .goesOn else .withdrawnWithCosts)
  | _ => some .goesOn

/-- The absence of the defendant never stops a trial. -/
theorem absent_defendant_stops_nothing (w : Bool) :
    preliminaryHearing w .onlyClaimant = .goesOn ∧ oralHearing w .onlyClaimant = some .goesOn := ⟨rfl, rfl⟩

/-- Longest times set to the court; the parties have no right from their breach here. The oral hearing is held within a month.
    [L:2000:1 art. 414] «dentro del tercer día, convocará a las partes a una audiencia, que habrá de celebrarse en el plazo de veinte días desde la convocatoria»
    [L:2000:1 art. 434] «La sentencia se dictará dentro de los veinte días siguientes a la terminación del juicio.»
    [L:2000:1 art. 440] «La vista habrá de tener lugar dentro del plazo máximo de un mes.»
    [L:2000:1 art. 447] «dictará sentencia dentro de los diez días siguientes» «Se exceptúan los juicios verbales en que se pida el desahucio de finca urbana, en
    que la sentencia se dictará en los cinco días siguientes» -/
def judgmentDays (t : Track) (urbanEviction : Bool) : Nat :=
  match t with
  | .ordinary => 20
  | .oral => if urbanEviction then 5 else 10

/-! ### Limited defences and force of the judgment -/

/-- Defences against the claims of art. 250.1.10 and 11.
    [L:2000:1 art. 444] «la oposición del demandado sólo podrá fundarse en alguna de las causas siguientes» «Falta de jurisdicción o de competencia del
    tribunal.» «Pago acreditado documentalmente.» «Inexistencia o falta de validez de su consentimiento, incluida la falsedad de la firma.»
    «Falsedad del documento en que aparezca formalizado el contrato.» -/
inductive InstalmentDefence where
  | noJurisdiction
  | paid (documented : Bool)
  | noConsent
  | forgedDocument
  | defectOfGoods
  | other
  deriving DecidableEq, Repr

def instalmentDefenceHeard : InstalmentDefence → Bool
  | .noJurisdiction | .noConsent | .forgedDocument => true
  | .paid documented => documented
  | .defectOfGoods | .other => false

/-- What the claim asked for, for the force of the judgment. -/
inductive Relief where
  | possessionSummary
  | evictionForRentOrTerm
  | rentJoinedToEviction
  | guarantorJoinedToEviction
  | registeredRight
  | full
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 447] «No producirán efectos de cosa juzgada las sentencias que pongan fin a los juicios verbales sobre tutela sumaria de la posesión ni las que
    decidan sobre la pretensión de desahucio o recuperación de finca, rústica o urbana, dada en arrendamiento, por impago de la renta o alquiler o por
    expiración legal o contractual del plazo» «los pronunciamientos de la sentencia en relación con esas acciones acumuladas a la de desahucio
    producirán efectos de cosa juzgada» «Carecerán también de efectos de cosa juzgada las sentencias que se dicten en los juicios verbales en que se pretenda la
    efectividad de derechos reales inscritos» -/
def resJudicata : Relief → Bool
  | .possessionSummary | .evictionForRentOrTerm | .registeredRight => false
  | .rentJoinedToEviction | .guarantorJoinedToEviction | .full => true

/-- One judgment can be final on the rent and not on the eviction for that very rent. -/
theorem same_judgment_two_forces : resJudicata .rentJoinedToEviction = true ∧ resJudicata .evictionForRentOrTerm = false := by decide

/-- Joinder in the oral procedure. [L:2000:1 art. 437] «No se admitirá en los juicios verbales la acumulación objetiva de acciones, salvo las excepciones
    siguientes» «La acumulación de acciones basadas en unos mismos hechos, siempre que proceda, en todo caso, el juicio verbal.» «con independencia de la
    cantidad que se reclame» «también podrán acumularse las acciones ejercitadas contra el fiador o avalista solidario previo requerimiento de pago no
    satisfecho» «No obstante, en los juicios verbales en que no se actúe con abogado y procurador, el demandante podrá formular una demanda sucinta» -/
inductive JoinedClaim where
  | sameFacts (bothOral : Bool)
  | damageDependingOnTheOther
  | rentWithEviction
  | guarantorWithEviction (jointlyLiable demandedInVain : Bool)
  | unrelated
  deriving DecidableEq, Repr

def oralJoinder : JoinedClaim → Bool
  | .sameFacts bothOral => bothOral
  | .damageDependingOnTheOther | .rentWithEviction => true
  | .guarantorWithEviction joint demanded => joint && demanded
  | .unrelated => false

/-! ## The defendant in default (*rebeldía*) -/

/-- He can enter at any time, but nothing is repeated.
    [L:2000:1 art. 499] «se entenderá con él la sustanciación, sin que ésta pueda retroceder en ningún caso»
    [L:2000:1 art. 500] «sólo podrá utilizar contra ella el recurso de apelación, y el de casación, cuando procedan, si los interpone dentro del plazo legal»
    Grounds to set the final judgment aside, for one who never entered.
    [L:2000:1 art. 501] «Los demandados que hayan permanecido constantemente en rebeldía» «De fuerza mayor ininterrumpida» «pero ésta no hubiese llegado a poder
    del demandado rebelde por causa que no le sea imputable» «y haya estado ausente del lugar en que se haya seguido el proceso y de cualquier otro lugar
    del Estado o de la Comunidad Autónoma» -/
inductive DefaultGround where
  | uninterruptedForceMajeure
  /-- Summons by letter (*cédula*) that did not reach him. -/
  | unawareByLetter (hisFault : Bool)
  | unawareByNotice (absentFromAllPlacesOfPublication : Bool)
  deriving DecidableEq, Repr

def groundHolds : DefaultGround → Bool
  | .uninterruptedForceMajeure => true
  | .unawareByLetter fault => !fault
  | .unawareByNotice absent => absent

/-- Last day to ask for it. Reading: the twenty days are counted as time limits of the act; the sixteen months bar the action even if force majeure goes on.
    [L:2000:1 art. 502] «De veinte días, a partir de la notificación de la sentencia firme, si dicha notificación se hubiere practicado personalmente.» «De
    cuatro meses, a partir de la publicación del edicto de notificación de la sentencia firme, si ésta no se notificó personalmente.» «sin que en ningún
    caso quepa ejercitar la acción de rescisión una vez transcurridos dieciséis meses desde la notificación de la sentencia» -/
def rescissionLastDay (p : Place) (notified : Date) (personally : Bool) (forceMajeureEnded : Option Date) : Date :=
  let normal := if personally then courtDaysExpiry p false notified 20 else courtExpiry p false notified (.months 4)
  let prolonged := match forceMajeureEnded with
    | some e => Date.max normal e
    | none => normal
  Date.min prolonged (notified.addMonths 16)

/-- Nothing brings the action beyond sixteen months. -/
theorem rescission_bounded (p : Place) (n : Date) (b : Bool) (f : Option Date) : rescissionLastDay p n b f ≤ n.addMonths 16 :=
  Date.min_le_right _ _

theorem rescission_example :
    rescissionLastDay .plain ⟨2026, 1, 12⟩ false none = ⟨2026, 5, 12⟩ ∧
    rescissionLastDay .plain ⟨2026, 1, 12⟩ false (some ⟨2028, 1, 1⟩) = ⟨2027, 5, 12⟩ := by decide

end SpanishLaw.Public.CivilTrial
