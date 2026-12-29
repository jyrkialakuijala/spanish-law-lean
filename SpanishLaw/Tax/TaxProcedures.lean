import SpanishLaw.Tax.GeneralTax

/-!
# Tax procedures: time limits, silence, inspection, appeals

How long the administration may take, what its silence means, and until when and with what effect its acts can be challenged.

COVERS L:2003:58 104, 131, 133, 136, 139, 140, 149, 150, 156, 157, 222-227, 233, 235, 240, 241, 241-bis
LEFT OUT L:2003:58 131, 136: what each kind of check may look at, except third persons and bank movements
LEFT OUT L:2003:58 150: par. 3, causes of suspension one by one; their days are an input; par. 7, repetition after an annulment
LEFT OUT L:2003:58 104: par. 3, lapse of a request because the taxpayer himself did nothing for three months after a warning
LEFT OUT L:2003:58 224: par. 1, acts on a census for a shared tax, against which an appeal never suspends collection
LEFT OUT L:2003:58 224, 233: suspension of part of a debt, linked debts, requests in the enforcement period, courts
LEFT OUT L:2003:58 225: par. 3, linked obligations
LEFT OUT L:2003:58 235: pars. 2 to 5, content and place of the brief
LEFT OUT L:2003:58 240: the interest that stops is in `GeneralTax.interestStops`
LEFT OUT L:2003:58 241: par. 3, appeals and requests of the administration's own directors
LEFT OUT L:2003:58 133, 140: other ways in which these checks end; facts agreed to, which bind but for an error of fact
LEFT OUT RD:2007:1065 128: only the time limit and the meaning of silence are used
LEFT OUT RD:2005:939 52: only the time limit and the meaning of silence are used
LEFT OUT RD:2007:1065 da-1: list of special procedures with implied refusal; only named
-/

namespace SpanishLaw.Tax.TaxProcedures

open SpanishLaw.Core

/-! ## Silence -/

inductive Procedure where
  /-- Asked for by the taxpayer; the first two have a rule of their own. -/
  | rectifySelfAssessment
  | deferral
  | requestOfTaxpayer
  /-- Petition under art. 29 of the Constitution. -/
  | petition
  | challenge
  /-- Begun by the administration. -/
  | ownInitiativeFavourable
  | dataVerification
  | limitedCheck
  | ownInitiativeUnfavourable
  | inspection
  /-- *procedimiento de apremio* -/
  | enforcement
  deriving DecidableEq, Repr

inductive Silence where
  | granted | refused
  /-- *caducidad*: the procedure ends and is filed. -/
  | lapses
  /-- The procedure goes on. -/
  | continues
  deriving DecidableEq, Repr

/-- What it means that the time limit passes without a decision, unless the rules of a special procedure say otherwise; many such rules
    of refusal are in the first additional provision of the regulation (RD 1065/2007).
    [L:2003:58 art. 104] «En defecto de dicha regulación, los interesados podrán entender estimadas sus solicitudes por silencio administrativo, salvo las
    formuladas en los procedimientos de ejercicio del derecho de petición a que se refiere el artículo 29 de la Constitución y en los de impugnación
    de actos y disposiciones, en los que el silencio tendrá efecto desestimatorio.» «los obligados tributarios podrán entender desestimados por
    silencio administrativo los posibles efectos favorables derivados del procedimiento. b) En los procedimientos susceptibles de producir
    efectos desfavorables o de gravamen se producirá la caducidad del procedimiento.» «Queda excluido de lo dispuesto en este apartado el
    procedimiento de apremio, cuyas actuaciones podrán extenderse hasta el plazo de prescripción del derecho de cobro.»
    [L:2003:58 art. 139] «Por caducidad, una vez transcurrido el plazo regulado en el artículo 104 de esta ley sin que se haya notificado resolución expresa, sin
    que ello impida que la Administración tributaria pueda iniciar de nuevo este procedimiento dentro del plazo de prescripción.»
    [L:2003:58 art. 150] «El incumplimiento del plazo de duración del procedimiento al que se refiere el apartado 1 de este artículo no determinará la caducidad del
    procedimiento, que continuará hasta su terminación»
    [RD:2007:1065 art. 128] «El plazo máximo para notificar la resolución de este procedimiento será de seis meses. Transcurrido dicho plazo sin haberse
    realizado la notificación expresa del acuerdo adoptado, la solicitud podrá entenderse desestimada.»
    [RD:2005:939 art. 52] «La resolución deberá notificarse en el plazo de seis meses. Transcurrido dicho plazo sin que se haya notificado la resolución, se podrá
    entender desestimada la solicitud» -/
def Procedure.silence : Procedure → Silence
  | .requestOfTaxpayer => .granted
  | .rectifySelfAssessment | .deferral | .petition | .challenge | .ownInitiativeFavourable => .refused
  | .dataVerification | .limitedCheck | .ownInitiativeUnfavourable => .lapses
  | .inspection | .enforcement => .continues

/-- The rule is that silence grants, but the requests made most often are among the exceptions. -/
theorem silence_grants_only_by_default (x : Procedure) : x.silence = .granted ↔ x = .requestOfTaxpayer := by
  cases x <;> decide

/-- Last day for notifying the decision. `from'` is the notification that opened the procedure, or the day on which the request came to the
    register of the competent organ; `ownTerm` the months of the rules of the procedure, which without a statute cannot exceed six; `excluded` the
    days of justified interruption, of delay not due to the administration, and of suspension.
    [L:2003:58 art. 104] «El plazo máximo en que debe notificarse la resolución será el fijado por la normativa reguladora del correspondiente procedimiento, sin que
    pueda exceder de seis meses, salvo que esté establecido por una norma con rango de ley o venga previsto en la normativa comunitaria europea. Cuando
    las normas reguladoras de los procedimientos no fijen plazo máximo, éste será de seis meses.» «Los períodos de interrupción justificada que
    se especifiquen reglamentariamente, las dilaciones en el procedimiento por causa no imputable a la Administración Tributaria, y los períodos de
    suspensión del plazo que se produzcan conforme a lo previsto en esta Ley no se incluirán en el cómputo del plazo de resolución.»
    An attempt to notify the full text is enough: «será suficiente acreditar que se ha realizado un intento de notificación que contenga el texto
    íntegro de la resolución». That a last day on a holiday moves to the next working day is taken from art. 30 of the general act (`Core.adminExpiry`), which holds where this one is silent:
    [L:2015:39 art. da-1] «Las siguientes actuaciones y procedimientos se regirán por su normativa específica y supletoriamente por lo dispuesto en esta Ley: a) Las actuaciones y
    procedimientos de aplicación de los tributos en materia tributaria y aduanera, así como su revisión en vía administrativa.» -/
def decisionDue (p : Place) (from' : Date) (ownTerm : Option Nat) (setByStatute : Bool) (excluded : Nat) : Date :=
  let months := match ownTerm with
    | none => 6
    | some m => if setByStatute then m else min m 6
  rollForward p.adminDay searchDays ((from'.addMonths months).addDays excluded)

/-- A check that lapsed leaves no trace in the limitation, though its papers can be used again, and a return filed after it is spontaneous.
    [L:2003:58 art. 104] «Dicha caducidad no producirá, por sí sola, la prescripción de los derechos de la Administración tributaria, pero las actuaciones realizadas en
    los procedimientos caducados no interrumpirán el plazo de prescripción ni se considerarán requerimientos administrativos a los efectos
    previstos en el apartado 1 del artículo 27 de esta ley.» «conservarán su validez y eficacia a efectos probatorios» -/
def interruptionsOf (lapsed : Bool) (acts : List GeneralTax.Interruption) : List GeneralTax.Interruption :=
  if lapsed then [] else acts

/-- A limited check opened a month before the end of limitation and not finished in six months comes to nothing: tax to be filed by
    30 June 2022, check notified on 1 June 2026, lapsed on 1 December 2026. -/
theorem lapsed_check_loses_the_tax :
    GeneralTax.limitationEndsWith .assess ⟨2022, 6, 30⟩ (interruptionsOf true [⟨⟨2026, 6, 1⟩, ⟨2026, 6, 1⟩⟩]) = ⟨2026, 6, 30⟩ ∧
    GeneralTax.limitationEndsWith .assess ⟨2022, 6, 30⟩ (interruptionsOf false [⟨⟨2026, 6, 1⟩, ⟨2026, 6, 1⟩⟩]) = ⟨2030, 6, 1⟩ ∧
    decisionDue .plain ⟨2026, 6, 1⟩ none false 0 = ⟨2026, 12, 1⟩ := by decide

/-! ## Checks -/

/-- Whether the administration can assess the same matter again after a check has ended with a decision.
    [L:2003:58 art. 133] «La verificación de datos no impedirá la posterior comprobación del objeto de la misma.»
    [L:2003:58 art. 140] «Dictada resolución en un procedimiento de comprobación limitada, la Administración tributaria no podrá efectuar una nueva
    regularización en relación con el objeto comprobado al que se refiere el párrafo a) del apartado 2 del artículo anterior salvo que en un
    procedimiento de comprobación limitada o inspección posterior se descubran nuevos hechos o circunstancias que resulten de actuaciones distintas
    de las realizadas y especificadas en dicha resolución.» -/
def canReassess (after : Procedure) (newFactsFromOtherActs : Bool) : Option Bool :=
  match after with
  | .dataVerification => some true
  | .limitedCheck => some newFactsFromOtherActs
  | _ => none

/-- Whether a limited check may ask a third person, such as a bank, for something.
    [L:2003:58 art. 136] «En ningún caso se podrá requerir a terceros información sobre movimientos financieros, pero podrá solicitarse al obligado tributario la
    justificación documental de operaciones financieras que tengan incidencia en la base o en la cuota de una obligación tributaria.» -/
def limitedCheckMayAsk (thirdPerson financialMovements : Bool) : Bool := !(thirdPerson && financialMovements)

/-- Verification of data is not open for questions about business activity.
    [L:2003:58 art. 131] «Cuando se requiera la aclaración o justificación de algún dato relativo a la declaración o autoliquidación presentada, siempre que no se
    refiera al desarrollo de actividades económicas.» -/
def verificationMayClarify (aboutBusinessActivity : Bool) : Bool := !aboutBusinessActivity

/-! ## Inspection -/

structure Inspection where
  begun : Date
  /-- Turnover at or above the limit for an audit of the accounts, in any of the years checked. -/
  auditSize : Bool
  /-- In a tax group or VAT group that is under inspection. -/
  groupUnderInspection : Bool
  /-- About the complementary tax (minimum tax of large groups). -/
  complementaryTax : Bool
  /-- A related person under inspection meets one of the conditions. -/
  relatedPersonMeetsOne : Bool
  /-- Days of suspension under art. 150.3. -/
  suspended : Nat
  /-- Days free of acts that the taxpayer asked for and got. -/
  askedFor : Nat
  /-- Months of extension for papers handed in late: 0, 3 or 6, see `lateDocuments`. -/
  lateMonths : Nat
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 150] «Las actuaciones del procedimiento de inspección deberán concluir en el plazo de: a) 18 meses, con carácter general. b) 27 meses, cuando
    concurra alguna de las siguientes circunstancias en cualquiera de las obligaciones tributarias o periodos objeto de comprobación: 1.º Que la Cifra
    Anual de Negocios del obligado tributario sea igual o superior al requerido para auditar sus cuentas. 2.º Que el obligado tributario esté
    integrado en un grupo sometido al régimen de consolidación fiscal o al régimen especial de grupo de entidades que esté siendo objeto de
    comprobación inspectora. 3.º Que el objeto del procedimiento sea la comprobación o investigación del Impuesto Complementario.» -/
def Inspection.months (i : Inspection) : Nat :=
  if i.auditSize || i.groupUnderInspection || i.complementaryTax || i.relatedPersonMeetsOne then 27 else 18

/-- Extension when papers come late: `third` the taxpayer said he had none or did not hand them in fully after the third request, `monthsSinceStart`
    when they came, `afterRecord` after the record (*acta*) was drawn up and with further acts ordered, `indirect` after the conditions of indirect
    assessment had been noted.
    [L:2003:58 art. 150] «su aportación posterior determinará la extensión del plazo máximo de duración del procedimiento inspector por un período de tres meses, siempre
    que dicha aportación se produzca una vez transcurrido al menos nueve meses desde su inicio. No obstante, la extensión será de 6 meses cuando la
    aportación se efectúe tras la formalización del acta y determine que el órgano competente para liquidar acuerde la práctica de actuaciones
    complementarias. Asimismo, el plazo máximo de duración del procedimiento inspector se extenderá por un periodo de seis meses cuando tras dejar
    constancia de la apreciación de las circunstancias determinantes de la aplicación del método de estimación indirecta, se aporten datos,
    documentos o pruebas relacionados con dichas circunstancias.» -/
def lateDocuments (third : Bool) (monthsSinceStart : Nat) (afterRecord indirect : Bool) : Nat :=
  if indirect then 6 else if third && afterRecord then 6 else if third && decide (9 ≤ monthsSinceStart) then 3 else 0

/-- Last day of the inspection, by which its decision must be notified, or tried to be.
    [L:2003:58 art. 150] «El plazo del procedimiento inspector se contará desde la fecha de notificación al obligado tributario de su inicio hasta que se notifique o se
    entienda notificado el acto administrativo resultante del mismo.» «Dichos periodos no podrán exceder en su conjunto de 60 días naturales para todo
    el procedimiento y supondrán una extensión del plazo máximo de duración del mismo.» Other delays do not count: «no será de aplicación lo
    dispuesto en el apartado 2 del artículo 104 de esta Ley respecto de los periodos de interrupción justificada ni de las dilaciones en el
    procedimiento por causa no imputable a la Administración». -/
def Inspection.ends (p : Place) (i : Inspection) : Date :=
  rollForward p.adminDay searchDays ((i.begun.addMonths (i.months + i.lateMonths)).addDays (i.suspended + min i.askedFor 60 : Nat))

/-- Consequences of an inspection that lasts too long. The procedure itself goes on.
    [L:2003:58 art. 150] «No se considerará interrumpida la prescripción como consecuencia de las actuaciones inspectoras desarrolladas durante el plazo señalado en el
    apartado 1. La prescripción se entenderá interrumpida por la realización de actuaciones con posterioridad a la finalización del plazo al que se
    refiere el apartado 1.» «tendrán el carácter de espontáneos a los efectos del artículo 27 de esta Ley» «No se exigirán intereses de demora desde que
    se produzca dicho incumplimiento hasta la finalización del procedimiento.» -/
structure OverrunEffects where
  procedureLapses : Bool
  earlierActsInterrupt : Bool
  paymentsMeanwhileSpontaneous : Bool
  interestRunsOn : Bool
  deriving DecidableEq, Repr

def overrun : OverrunEffects := ⟨false, false, true, false⟩

/-- Limitation of a tax under inspection: acts in time count, after an overrun only those that come later than its last day. -/
def Inspection.limitation (p : Place) (i : Inspection) (dayBefore : Date) (finished : Date) (acts : List Date) : Date :=
  let last := i.ends p
  let counted := if finished ≤ last then acts else acts.filter fun a => decide (last < a)
  GeneralTax.limitationEndsWith .assess dayBefore (counted.map fun a => ⟨a, a⟩)

private def example' : Inspection := ⟨⟨2024, 9, 10⟩, false, false, false, false, 0, 0, 0⟩

/-- Eighteen months from 10 September 2024 end on 10 March 2026. Tax to be filed by 30 June 2021: an inspection that ends on the last day saves it,
    one that ends a day later finds it lapsed since June 2025. -/
theorem one_day_too_long :
    example'.ends .plain = ⟨2026, 3, 10⟩ ∧
    example'.limitation .plain ⟨2021, 6, 30⟩ ⟨2026, 3, 10⟩ [⟨2024, 9, 10⟩, ⟨2026, 3, 10⟩] = ⟨2030, 3, 10⟩ ∧
    example'.limitation .plain ⟨2021, 6, 30⟩ ⟨2026, 3, 11⟩ [⟨2024, 9, 10⟩, ⟨2026, 3, 11⟩] = ⟨2025, 6, 30⟩ := by decide

/-- A taxpayer under partial inspection can ask for a general one within fifteen days; the administration then has six months.
    [L:2003:58 art. 149] «El obligado tributario deberá formular la solicitud en el plazo de 15 días desde la notificación del inicio de las actuaciones inspectoras de
    carácter parcial.» «La Administración tributaria deberá ampliar el alcance de las actuaciones o iniciar la inspección de carácter general en el
    plazo de seis meses desde la solicitud.» -/
def askGeneralInspectionUntil (p : Place) (partialBegun : Date) : Date := adminDaysExpiry p partialBegun 15

/-- Day on which a record signed in agreement becomes an assessment if the organ notifies nothing within a month.
    [L:2003:58 art. 156] «Se entenderá producida y notificada la liquidación tributaria de acuerdo con la propuesta formulada en el acta si, en el plazo de un mes contado
    desde el día siguiente a la fecha del acta, no se hubiera notificado al interesado acuerdo del órgano competente para liquidar»
    [L:2003:58 art. 157] «En el plazo de 15 días desde la fecha en que se haya extendido el acta o desde la notificación de la misma, el obligado tributario podrá
    formular alegaciones ante el órgano competente para liquidar.» -/
def agreedRecordMonthEnds (p : Place) (record : Date) : Date := adminExpiry p record (.months 1)
def objectionsUntil (p : Place) (record : Date) : Date := adminDaysExpiry p record 15

/-! ## Appeals -/

/-- Which remedies are open before the courts. For acts of municipalities see `LocalTaxes`.
    [L:2003:58 art. 226] «La aplicación de los tributos del Estado o de los recargos establecidos sobre ellos y la imposición de sanciones tributarias que realicen la
    Administración General del Estado y las entidades de derecho público vinculadas o dependientes de la misma y las Administraciones tributarias de las
    Comunidades Autónomas y de las Ciudades con Estatuto de Autonomía.»
    [L:2003:58 art. da-4] «La normativa aplicable a los tributos y restantes ingresos de derecho público de las entidades locales en materia de recurso de reposición y
    reclamaciones económico-administrativas será la prevista en las disposiciones reguladoras de las Haciendas Locales.»
    Disputes between private persons on tax passed on, withheld or invoiced go there too.
    [L:2003:58 art. 227] «Serán reclamables, igualmente, previo cumplimiento de los requisitos y en la forma que se determine reglamentariamente, las siguientes
    actuaciones u omisiones de los particulares en materia tributaria: a) Las relativas a las obligaciones de repercutir y soportar la repercusión
    prevista legalmente. b) Las relativas a las obligaciones de practicar y soportar retenciones o ingresos a cuenta. c) Las relativas a la obligación
    de expedir, entregar y rectificar facturas que incumbe a los empresarios y profesionales. d) Las derivadas de las relaciones entre el sustituto y
    el contribuyente.» -/
inductive Disputed where
  | actOfStateOrRegion
  | actOfMunicipality
  /-- Passing on, withholding, invoices, between private persons. -/
  | conductOfPrivatePerson
  deriving DecidableEq, Repr

/-- *Recurso de reposición*, and claim to the tax tribunals (*reclamación económico-administrativa*).
    [L:2003:58 art. 222] «Los actos dictados por la Administración tributaria susceptibles de reclamación económico-administrativa podrán ser objeto de recurso potestativo
    de reposición» -/
def reconsiderationOpen : Disputed → Option Bool
  | .actOfStateOrRegion => some true
  | .actOfMunicipality => none
  | .conductOfPrivatePerson => some false

def tribunalOpen : Disputed → Option Bool
  | .actOfStateOrRegion | .conductOfPrivatePerson => some true
  | .actOfMunicipality => none

/-- Last day for the *recurso de reposición*, for the claim to a tax tribunal and for the appeal (*alzada*) against its decision: a month each.
    [L:2003:58 art. 223] «El plazo para la interposición de este recurso será de un mes contado a partir del día siguiente al de la notificación del acto recurrible o del
    siguiente a aquel en que se produzcan los efectos del silencio administrativo. Tratándose de deudas de vencimiento periódico y notificación
    colectiva, el plazo para la interposición se computará a partir del día siguiente al de finalización del período voluntario de pago.»
    [L:2003:58 art. 235] «La reclamación económico-administrativa en única o primera instancia se interpondrá en el plazo de un mes a contar desde el día siguiente al de la
    notificación del acto impugnado, o desde el día siguiente a aquél en que quede constancia de la realización u omisión de la retención o ingreso a
    cuenta, de la repercusión motivo de la reclamación o de la sustitución derivada de las relaciones entre el sustituto y el contribuyente.»
    [L:2003:58 art. 241] «podrá interponerse recurso de alzada ordinario ante el Tribunal Económico-Administrativo Central en el plazo de un mes contado desde el día
    siguiente al de la notificación de las resoluciones»
    `since` is the day of notification; for debts of a list the last day of voluntary payment. -/
def appealUntil (p : Place) (since : Date) : Date := adminExpiry p since (.months 1)

/-- A claim for an invoice: a month after the formal request the month for the claim begins.
    [L:2003:58 art. 235] «el plazo al que se refiere el primer párrafo empezará a contarse transcurrido un mes desde que se haya requerido formalmente el cumplimiento de
    dicha obligación» -/
def invoiceClaimUntil (p : Place) (requested : Date) : Date := appealUntil p (requested.addMonths 1)

/-- Against silence a tribunal can be asked from the next day on; the article sets no last day. The *recurso de reposición* against silence has its
    month, see `appealUntil`. [L:2003:58 art. 235] «En los supuestos de silencio administrativo, podrá interponerse la reclamación desde el día siguiente a
    aquél en que produzcan sus efectos.» -/
def tribunalAgainstSilence (termEnded today : Date) : Bool := decide (termEnded < today)

/-- When an appeal without an answer can be taken as dismissed. A tribunal has a year, reconsideration a month.
    [L:2003:58 art. 225] «Transcurrido el plazo de un mes desde la interposición, el interesado podrá considerar desestimado el recurso al objeto de interponer la
    reclamación procedente.» [L:2003:58 art. 240] «La duración del procedimiento en cualquiera de sus instancias será de un año contado desde la interposición de la
    reclamación. Transcurrido ese plazo el interesado podrá entender desestimada la reclamación al objeto de interponer el recurso procedente.» «Los plazos
    para la interposición de los correspondientes recursos comenzarán a contarse desde el día siguiente al de la notificación de la resolución expresa.» -/
inductive Remedy where
  | reconsideration | tribunal | higherTribunal
  deriving DecidableEq, Repr

def Remedy.answerDue (r : Remedy) (p : Place) (filed : Date) : Date :=
  match r with
  | .reconsideration => adminExpiry p filed (.months 1)
  | .tribunal | .higherTribunal => adminExpiry p filed (.years 1)

/-- Whether the claim to a tribunal can be filed after a request for reconsideration, and which of two counts.
    [L:2003:58 art. 222] «Si el interesado interpusiera el recurso de reposición no podrá promover la reclamación económico-administrativa hasta que el recurso se haya
    resuelto de forma expresa o hasta que pueda considerarlo desestimado por silencio administrativo. Cuando en el plazo establecido para recurrir se
    hubieran interpuesto recurso de reposición y reclamación económico-administrativa que tuvieran como objeto el mismo acto, se tramitará el
    presentado en primer lugar y se declarará inadmisible el segundo.» An answer that comes after the claim takes nothing from a claim filed when the month of silence
    had already passed. -/
def tribunalAdmits (p : Place) (reconsiderationFiled reconsiderationAnswered : Option Date) (claimFiled : Date) : Bool :=
  match reconsiderationFiled with
  | none => true
  | some r => claimFiled < r || (match reconsiderationAnswered with
      | some a => decide (a ≤ claimFiled ∨ Remedy.answerDue .reconsideration p r < claimFiled)
      | none => decide (Remedy.answerDue .reconsideration p r < claimFiled))

/-- Reconsideration asked for on 2 March 2026: a claim of 20 March comes too early, one of 7 April stands even if the refusal arrives on 20 April. -/
theorem late_answer_changes_nothing :
    tribunalAdmits .plain (some ⟨2026, 3, 2⟩) (some ⟨2026, 4, 20⟩) ⟨2026, 3, 20⟩ = false ∧
    tribunalAdmits .plain (some ⟨2026, 3, 2⟩) (some ⟨2026, 4, 20⟩) ⟨2026, 4, 7⟩ = true := by decide

/-- [L:2003:58 art. 225] «Contra la resolución de un recurso de reposición no puede interponerse de nuevo este recurso.» No appeal of the taxpayer to
    reconsideration may make things worse: [L:2003:58 art. 223] «sin que en ningún caso se pueda empeorar la situación inicial del recurrente». -/
def afterReconsideration (debt found : NatCents) : NatCents := min debt found

theorem reconsideration_never_worse (d f : NatCents) : afterReconsideration d f ≤ d := Nat.min_le_left _ _

inductive Amount where
  /-- A debt, penalty or the like. -/
  | debt (a : NatCents)
  /-- A taxable base or a valuation. -/
  | baseOrValue (a : NatCents)
  | undetermined
  deriving DecidableEq, Repr

/-- Whether a second instance (*alzada*) to the central tribunal exists; else the regional one decides in the only instance.
    [RD:2005:520 art. 36] «podrá interponerse recurso de alzada ordinario cuando la cuantía de la reclamación, calculada conforme a lo dispuesto en el artículo
    anterior, supere 150.000 euros, o 1.800.000 euros si se trata de reclamaciones contra bases o valoraciones. Si el acto o actuación fuese de cuantía
    indeterminada, podrá interponerse recurso de alzada ordinario en todo caso.» -/
def Amount.secondInstance : Amount → Bool
  | .debt a => decide (euros 150000 < a)
  | .baseOrValue a => decide (euros 1800000 < a)
  | .undetermined => true

theorem second_instance_threshold :
    (Amount.debt (euros 150000)).secondInstance = false ∧ (Amount.debt (euros 150000 + 1)).secondInstance = true ∧
    (Amount.baseOrValue (euros 150001)).secondInstance = false := by decide

/-- Special appeal to the same tribunal for three formal defects, in fifteen days; the month for the *alzada* begins anew after it.
    [L:2003:58 art. 241-bis] «podrán interponer recurso de anulación en el plazo de 15 días ante el tribunal que hubiera dictado la resolución que se impugna,
    exclusivamente en los siguientes casos: a) Cuando se haya declarado incorrectamente la inadmisibilidad de la reclamación. b) Cuando se hayan
    declarado inexistentes las alegaciones o pruebas oportunamente presentadas en la vía económico administrativa. c) Cuando se alegue la existencia de
    incongruencia completa y manifiesta de la resolución.» -/
def annulmentAppealUntil (p : Place) (notified : Date) : Date := adminDaysExpiry p notified 15

/-- An assessment notified on 31 July 2026: the last day to appeal is 31 August, although the last day to pay is 7 September; August counts. -/
theorem appeal_ends_before_payment :
    appealUntil .plain ⟨2026, 7, 31⟩ = ⟨2026, 8, 31⟩ ∧ GeneralTax.voluntaryDeadline .plain ⟨2026, 7, 31⟩ = ⟨2026, 9, 7⟩ := by decide

/-! ## Suspension of the act that is challenged -/

inductive Security where
  | none
  /-- Money, public securities, joint guarantee of a bank or mutual guarantee company, surety insurance; in the cases that the rules name also
      [L:2003:58 art. 224] «Fianza personal y solidaria de otros contribuyentes de reconocida solvencia para los supuestos que se establezcan en la normativa tributaria.» It has to
      cover the act, interest and surcharges. -/
  | listed
  /-- Another one that is found sufficient. -/
  | other
  deriving DecidableEq, Repr

structure SuspensionRequest where
  remedy : Remedy
  penalty : Bool
  security : Security
  /-- Listed security cannot be given. -/
  listedImpossible : Bool
  /-- Finding: the act seems to rest on an error of arithmetic, writing or fact. -/
  manifestError : Bool
  /-- Finding: enforcement could do harm that is hard or impossible to repair. -/
  hardToRepair : Bool
  deriving DecidableEq, Repr

inductive SuspensionAnswer where
  /-- The act is suspended at the mere request. -/
  | automatic
  /-- It is suspended by decision, or can be. -/
  | byDecision
  | no
  deriving DecidableEq, Repr

/-- [L:2003:58 art. 224] «La ejecución del acto impugnado quedará suspendida automáticamente a instancia del interesado si se garantiza el importe de dicho acto, los
    intereses de demora que genere la suspensión y los recargos que procederían en caso de ejecución de la garantía» «Si la impugnación afectase a una
    sanción tributaria, su ejecución quedará suspendida automáticamente sin necesidad de aportar garantías» «Podrá suspenderse la ejecución del acto
    recurrido sin necesidad de aportar garantía cuando se aprecie que al dictarlo se ha podido incurrir en error aritmético, material o de hecho.»
    [L:2003:58 art. 233] «Cuando el interesado no pueda aportar las garantías necesarias para obtener la suspensión a que se refiere el apartado anterior, se acordará la
    suspensión previa prestación de otras garantías que se estimen suficientes» «El tribunal podrá suspender la ejecución del acto con dispensa total o
    parcial de garantías cuando dicha ejecución pudiera causar perjuicios de difícil o imposible reparación.» -/
def SuspensionRequest.answer (r : SuspensionRequest) : SuspensionAnswer :=
  if r.penalty || r.security == .listed then .automatic
  else if r.manifestError then .byDecision
  else if r.remedy != .reconsideration && ((r.security == .other && r.listedImpossible) || r.hardToRepair) then .byDecision
  else .no

/-- An appeal alone suspends the collection of a penalty but not that of a tax. -/
theorem tax_needs_security (r : SuspensionRequest) (hs : r.security = .none) (he : r.manifestError = false) (hh : r.hardToRepair = false) :
    r.answer = .automatic ↔ r.penalty = true := by
  cases r; simp_all [SuspensionRequest.answer]

/-- Hardship is heard only by a tribunal: whoever cannot give security gains by leaving reconsideration out. -/
theorem hardship_only_before_tribunal :
    (SuspensionRequest.mk .reconsideration false .none true false true).answer = .no ∧
    (SuspensionRequest.mk .tribunal false .none true false true).answer = .byDecision := by decide

end SpanishLaw.Tax.TaxProcedures
