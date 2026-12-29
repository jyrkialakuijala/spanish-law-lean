import SpanishLaw.Public.CivilProcedure
import SpanishLaw.Core.Months

/-!
# Appeals, cassation, revision, provisional enforcement

Which judgments can be challenged, by whom and until when, what must be paid first, how far the higher court may go, and what the winner can enforce while the
appeal is pending. Costs of the appeal are in `LitigationCosts`.

COVERS L:2000:1 448-489, 494, 495, 509-516, 524-537
COVERS LO:1985:6 da-15
LEFT OUT L:2000:1 450, 451, 453, 454: withdrawal, course of the *reposición*
LEFT OUT L:2000:1 454-bis: which decisions of the clerk can be reviewed
LEFT OUT L:2000:1 456, 466, 509, 511: effects in general, competent court, who can ask for the revision
LEFT OUT L:2000:1 459, 460, 462, 463, 464: new evidence and file on appeal
LEFT OUT L:2000:1 458, 461: acts of the clerk; notice to the competition authority
LEFT OUT L:2000:1 465: defects of procedure; stay for a competition procedure
LEFT OUT L:2000:1 477, 478: foreign judgments, patent office, courts of the Autonomous Communities
LEFT OUT L:2000:1 479, 481, 482, 483, 486, 487: form of the brief and decision in cassation
LEFT OUT L:2000:1 484: gone
LEFT OUT L:2000:1 514, 515, 516: course of the revision
LEFT OUT L:2000:1 524: provisional entries in registers
LEFT OUT L:2000:1 527, 528, 530: course of provisional enforcement; opposition to single acts
LEFT OUT L:2000:1 532, 534, 535, 536, 537: confirmation, other than money, second instance
LEFT OUT RDL:2023:6 dt-2: other provisions of that decree-law on the transition
LEFT OUT LO:1985:6 82: competence of the provincial courts; only the number of judges is used
LEFT OUT LO:1985:6 da-15: other branches of the courts; defects that can be cured
-/

namespace SpanishLaw.Public.CivilAppeals

open SpanishLaw.Core
open SpanishLaw.Public.CivilProcedure

/-! ## Appeal (*apelación*) -/

/-- [L:2000:1 art. 455] «serán apelables, con excepción de las sentencias dictadas en los juicios verbales por razón de la cuantía cuando ésta no supere los 3.000 euros» -/
def appealFloor : NatCents := euros 3000

/-- Whether the judgment can be appealed. Against decisions of the patent office the provincial court is itself the first court, so that only cassation is left.
    [LO:1985:6 art. 82] «conocerán de los recursos contra aquellas resoluciones que agoten la vía administrativa dictadas en materia de propiedad industrial por la
    Oficina Española de Patentes y Marcas» -/
def appealable (m : Matter) (value : Option NatCents) : Bool :=
  if m = .appealFromPatentOffice then false
  else match trackByMatter m, value with
    | none, some v => decide (appealFloor < v)
    | _, _ => true

/-- Whether the appeal is heard by one judge of the provincial court: judgments of the oral procedure by value.
    [LO:1985:6 art. 82] «que se sigan por los trámites del juicio verbal por razón de la cuantía, la Audiencia se constituirá con un solo magistrado o magistrada» -/
def singleJudge (m : Matter) (value : Option NatCents) : Bool :=
  (trackByMatter m).isNone && decide (track m value = .oral)

/-- Interest for cassation, assessed by the Supreme Court.
    [L:2000:1 art. 477] «Serán recurribles en casación las sentencias que pongan fin a la segunda instancia dictadas por las Audiencias Provinciales cuando, conforme a la ley, deban
    actuar como órgano colegiado» «Serán también recurribles en casación las sentencias dictadas por las Audiencias Provinciales en los
    recursos contra las resoluciones que agotan la vía administrativa dictadas en materia de propiedad industrial por la Oficina Española de Patentes y Marcas.» «El recurso de casación habrá de fundarse en infracción de norma procesal o sustantiva, siempre que concurra interés casacional. No obstante,
    podrá interponerse en todo caso recurso de casación contra sentencias dictadas para la tutela judicial civil de derechos fundamentales susceptibles de recurso de
    amparo, aun cuando no concurra interés casacional.» «cuando la resolución recurrida se oponga a doctrina jurisprudencial del Tribunal Supremo o resuelva puntos y
    cuestiones sobre los que exista jurisprudencia contradictoria de las Audiencias Provinciales o aplique normas sobre las que no existiese doctrina jurisprudencial del
    Tribunal Supremo» «La valoración de la prueba y la fijación de hechos no podrán ser objeto de recurso de casación, salvo error de hecho, patente e inmediatamente
    verificable» -/
def cassationOpen (m : Matter) (value : Option NatCents) (interest : Finding) : Option Bool :=
  if m = .appealFromPatentOffice then interest.decide true false
  else if !appealable m value || singleJudge m value then some false
  else if m = .fundamentalRight then some true
  else interest.decide true false

/-- Of a contract claim: nothing up to 3 000 euros, appeal alone up to 15 000, cassation above. -/
theorem three_steps (v : NatCents) (f : Finding) (h : v ≤ oralLimit) : cassationOpen .other (some v) f = some false := by
  simp [cassationOpen, singleJudge, trackByMatter, track, trackByValue, h]

/-- FINDING: the instances depend on the matter and not on what is at stake. For 300 euros of unpaid rent there is appeal and, with interest for cassation, the Supreme Court; for a
    contract claim of 15 000 euros the Supreme Court is closed whatever the interest, and for one of 3 000 there is no appeal at all. -/
theorem small_rent_goes_further :
    appealable (.lease .rentOwed) (some (euros 300)) = true ∧ cassationOpen (.lease .rentOwed) (some (euros 300)) .established = some true ∧
    cassationOpen .other (some (euros 15000)) .established = some false ∧ appealable .other (some (euros 3000)) = false := by decide

/-! ### Time limits -/

/-- Steps of the parties and their time in court days, from the notice of the decision or of the brief of the other side.
    [L:2000:1 art. 448] «Los plazos para recurrir se contarán desde el día siguiente al de la notificación de la resolución que se recurra, o, en su caso, a la notificación de su
    aclaración o de la denegación de ésta.»
    [L:2000:1 art. 452] «El recurso de reposición deberá interponerse en el plazo de cinco días»
    [L:2000:1 art. 458] «ante el tribunal que sea competente para conocer del mismo, en el plazo de veinte días desde la notificación de la resolución impugnada, debiendo acompañarse
    copia de dicha resolución»
    «con emplazamiento de las partes no recurrentes al efecto de que comparezcan ante el tribunal competente para conocer del recurso en el plazo de diez días»
    [L:2000:1 art. 454-bis] «El recurso de revisión deberá interponerse en el plazo de cinco días»
    [L:2000:1 art. 461] «emplazándolas por diez días para que presenten escrito de oposición al recurso o, en su caso, de impugnación de la resolución apelada en lo que le resulte
    desfavorable»
    [L:2000:1 art. 479] «se interpondrá ante el tribunal que haya dictado la resolución que se impugne dentro del plazo de veinte días contados desde el día siguiente a la
    notificación de aquélla»
    [L:2000:1 art. 482] «con emplazamiento de las partes por término de treinta días. Si el recurrente no compareciere dentro del plazo señalado, el letrado o letrada de la
    Administración de Justicia declarará desierto el recurso»
    [L:2000:1 art. 485] «para que formalicen su oposición por escrito en el plazo de veinte días»
    [L:2000:1 art. 495] «en el plazo de diez días desde la notificación de la resolución que deniega la tramitación del recurso de casación» -/
inductive Step where
  | reposition
  /-- Against a decree of the clerk (*recurso de revisión*); `ofReposition`: the decree decides a *reposición*. -/
  | reviewOfClerk (ofReposition : Bool)
  | appeal
  /-- Of the parties that did not appeal, before the higher court. -/
  | appearanceInAppeal
  | answerToAppealOrCrossAppeal
  | cassation
  | appearanceInCassation
  | answerToCassation
  /-- Against the refusal to let a cassation go on (*queja*). -/
  | complaint
  deriving DecidableEq, Repr

def stepDays : Step → Nat
  | .reposition | .reviewOfClerk _ => 5
  | .appeal | .cassation | .answerToCassation => 20
  | .answerToAppealOrCrossAppeal | .appearanceInAppeal | .complaint => 10
  | .appearanceInCassation => 30

/-- Court at which the brief is filed: since 20 March 2024 the appeal goes straight to the higher court, and so do the answer and the cross-appeal; the cassation still goes to the
    court that gave the judgment, the answer to it to the Supreme Court. For proceedings begun before that day the older rules hold.
    [RDL:2023:6 art. dt-2] «serán aplicables exclusivamente a los procedimientos judiciales incoados con posterioridad a su entrada en vigor» -/
inductive FiledAt where
  | courtThatDecided
  | courtThatWillDecide
  deriving DecidableEq, Repr

def filedAt : Step → FiledAt
  | .reposition | .reviewOfClerk _ | .cassation => .courtThatDecided
  | _ => .courtThatWillDecide

theorem appeal_and_cassation_filed_apart : filedAt .appeal ≠ filedAt .cassation ∧ stepDays .appeal = stepDays .cassation := by decide

/-- A request to clarify the judgment moves the start. -/
def stepExpiry (p : Place) (s : Step) (notified : Date) (clarification : Option Date) : Date :=
  courtDaysExpiry p false (clarification.getD notified) (stepDays s)

/-- Judgment notified on Friday 10 July 2026: appeal until 7 September, and until 15 h of the next day. -/
theorem appeal_over_summer :
    stepExpiry .plain .appeal ⟨2026, 7, 10⟩ none = ⟨2026, 9, 7⟩ ∧ graceDay .plain false ⟨2026, 9, 7⟩ = ⟨2026, 9, 8⟩ := by decide

/-- The complaint is closed in evictions that end without *res judicata*. [L:2000:1 art. 494] «No procederá el recurso de queja en los procesos de desahucios de finca urbana y
    rústica, cuando la sentencia que procediera dictar en su caso no tuviese la consideración de cosa juzgada.» -/
def complaintOpen (evictionWithoutResJudicata : Bool) : Bool := !evictionWithoutResJudicata

/-! ### What must be paid before -/

/-- Judgments after which the loser must first pay or deposit.
    [L:2000:1 art. 449] «no se admitirán al demandado los recursos de apelación o casación si, al interponerlos, no manifiesta, acreditándolo por escrito, tener satisfechas las rentas
    vencidas y las que con arreglo al contrato deba pagar adelantadas» «si durante la sustanciación de los mismos el demandado recurrente dejare de pagar los plazos que venzan»
    «no acredita haber constituido depósito del importe de la condena más los intereses y recargos exigibles» «no se admitirá al condenado el recurso de apelación o casación si, al
    interponerlos, no acredita tener satisfecha o consignada la cantidad líquida a que se contrae la sentencia condenatoria» -/
/- A defect can be mended before the refusal. -/
inductive Condemned where
  | tenantToLeave (rentPaid keepsPaying : Bool)
  | trafficDamage (depositedWithInterest : Bool)
  | condominiumDebt (paidOrDeposited : Bool)
  | other
  deriving DecidableEq, Repr

inductive Fate where
  | heard
  | refused
  /-- Dropped while pending (*desierto*). -/
  | dropped
  deriving DecidableEq, Repr

def fateOfAppeal : Condemned → Fate
  | .tenantToLeave false _ => .refused
  | .tenantToLeave true keeps => if keeps then .heard else .dropped
  | .trafficDamage d | .condominiumDebt d => if d then .heard else .refused
  | .other => .heard

/-- Payment at the start does not save a tenant who stops paying during the appeal. -/
theorem tenant_must_keep_paying (r : Bool) : fateOfAppeal (.tenantToLeave r false) ≠ .heard := by cases r <;> decide

/-- Deposit for an appeal, in cents.
    [LO:1985:6 art. da-15] «30 euros, si se trata de recurso de queja.» «50 euros, si se trata de recurso de apelación o de rescisión de sentencia firme a instancia del rebelde.» «50 euros, si
    el recurso fuera el de casación» «El mismo importe deberá consignar quien interponga recurso de reposición o revisión contra las resoluciones
    dictadas por el letrado o letrada de la Administración de Justicia. No obstante, no será precisa la constitución de depósito para la interposición de recurso de
    revisión contra un decreto que resuelva un recurso de reposición.» «No se admitirá a trámite ningún recurso cuyo depósito no esté constituido.»
    The public prosecutor, the state and other public bodies need none. «El Ministerio Fiscal también quedará exento de constituir el depósito» «El Estado, las Comunidades Autónomas, las entidades locales y los organismos autónomos dependientes de todos ellos quedarán
    exentos de constituir el depósito referido.» -/
def deposit (publicBodyOrProsecutor : Bool) : Step → NatCents
  | s => if publicBodyOrProsecutor then 0 else match s with
      | .reposition => euros 25
      | .reviewOfClerk ofReposition => if ofReposition then 0 else euros 25
      | .complaint => euros 30
      | .appeal | .cassation => euros 50
      | .answerToAppealOrCrossAppeal | .appearanceInAppeal | .appearanceInCassation | .answerToCassation => 0

/-! ### Limits of the higher court -/

/-- The appellant cannot be worse off unless the other side attacked the judgment too. Amounts awarded at first instance, thought right by the court of appeal, and the parties who appealed.
    [L:2000:1 art. 465] «deberá pronunciarse exclusivamente sobre los puntos y cuestiones planteados en el recurso» «La resolución no podrá perjudicar al apelante, salvo que el
    perjuicio provenga de estimar la impugnación de la resolución de que se trate, formulada por el inicialmente apelado.» -/
def awardOnAppeal (first right : NatCents) (creditorAppeals debtorAppeals : Bool) : NatCents :=
  let up := if creditorAppeals then max first right else first
  if debtorAppeals then (if right < first then right else up) else up

/-- A creditor who alone appeals keeps at least his award, a debtor who alone appeals never pays more; only when both do, the court is free. -/
theorem no_worsening (f r : NatCents) :
    f ≤ awardOnAppeal f r true false ∧ awardOnAppeal f r false true ≤ f ∧ awardOnAppeal f r true true = r := by
  simp only [awardOnAppeal, NatCents] at *
  refine ⟨?_, ?_, ?_⟩
  · simp only [ite_true, Bool.false_eq_true, ite_false]; exact Nat.le_max_left f r
  · simp only [Bool.false_eq_true, ite_false, ite_true]; split <;> omega
  · simp only [ite_true]; split <;> omega

/-! ### References to a remedy that is gone -/

/-- Articles of the code that once ruled the extraordinary appeal for breach of procedure and now have no text. -/
def emptyArticles : List Nat := [467, 468, 469, 470, 471, 472, 473, 474, 475, 476]

/-- FINDING: arts. 488 and 489 still rule what happens when one party brings the cassation and another the extraordinary appeal for breach of procedure, and art. 488 sends to art. 467; that
    appeal was abolished and art. 467 is empty. Breaches of procedure are now a ground of the cassation itself. The deposit for the abolished appeal is still in the table.
    [L:2000:1 art. 488] «Si se estimare el recurso extraordinario por infracción procesal, el recurso de casación presentado quedará sin efecto, sin perjuicio de lo previsto en el artículo
    467 de la presente Ley.»
    [L:2000:1 art. 489] «Cuando distintos litigantes de un mismo proceso opten, cada uno de ellos, por diferente recurso extraordinario»
    [LO:1985:6 art. da-15] «50 euros, si se trata de recurso extraordinario por infracción procesal.» -/
theorem reference_to_empty_article : 467 ∈ emptyArticles := by decide

/-! ## Revision of a final judgment -/

/-- [L:2000:1 art. 510] «Si después de pronunciada, se recobraren u obtuvieren documentos decisivos, de los que no se hubiere podido disponer por fuerza mayor o por obra de la parte en cuyo
    favor se hubiere dictado.» «los testigos o los peritos hubieren sido condenados por falso testimonio» «Si se hubiere ganado injustamente en virtud de cohecho, violencia o
    maquinación fraudulenta.» «cuando el Tribunal Europeo de Derechos Humanos haya declarado que dicha resolución ha sido dictada en violación de alguno de los derechos» -/
inductive RevisionGround where
  | documentRecovered
  | forgedDocument
  | falseTestimony
  | briberyViolenceOrFraud
  | europeanCourt
  deriving DecidableEq, Repr

/-- Last day to ask for it. `published` is the day of publication of the judgment, `known` that of the discovery or declaration of falsity, for the European Court the day its judgment became
    final. For false testimony, which number 2 does not name, the declaration of falsity is taken.
    [L:2000:1 art. 512] «En ningún caso podrá solicitarse la revisión después de transcurridos cinco años desde la fecha de la publicación de la sentencia que se pretende impugnar.» «siempre
    que no hayan transcurrido tres meses desde el día en que se descubrieren los documentos decisivos, el cohecho, la violencia o el fraude, o en que se hubiere reconocido o
    declarado la falsedad» «Lo dispuesto en el párrafo anterior no será aplicable cuando la revisión esté motivada en una Sentencia del Tribunal Europeo de Derechos Humanos. En
    este caso la solicitud deberá formularse en el plazo de un año desde que adquiera firmeza la sentencia del referido Tribunal.» -/
def revisionLastDay (g : RevisionGround) (published known : Date) : Date :=
  if g = .europeanCourt then known.addYears 1 else Date.min (published.addYears 5) (known.addMonths 3)

/-- A forgery declared by the criminal court six years after the judgment comes too late. -/
theorem late_forgery (p k : Date) : revisionLastDay .forgedDocument p k ≤ p.addYears 5 := Date.min_le_left _ _

theorem revision_example :
    revisionLastDay .forgedDocument ⟨2021, 3, 1⟩ ⟨2027, 2, 1⟩ < ⟨2027, 2, 1⟩ ∧
    revisionLastDay .europeanCourt ⟨2015, 3, 1⟩ ⟨2026, 2, 1⟩ = ⟨2027, 2, 1⟩ := by decide

/-- [L:2000:1 art. 513] «haberse depositado en el establecimiento destinado al efecto la cantidad de 300 euros» «Esta cantidad será devuelta si el tribunal estimare la demanda de revisión.» -/
def revisionDepositCode : NatCents := euros 300

/-- Deposit for the revision of a final judgment. The table of the organic law has fifty euros for a revision, but takes the civil one out, so that the two sums do not add up.
    [LO:1985:6 art. da-15] «50 euros, si fuera revisión.» «El depósito previsto en la presente disposición no será aplicable para la interposición de los recursos de suplicación o de casación en
    el orden jurisdiccional social, ni de revisión en el orden jurisdiccional civil, que continuarán regulándose por lo previsto, respectivamente, en la Ley de
    Procedimiento Laboral y en la Ley de Enjuiciamiento Civil.» -/
def revisionDeposit (civil : Bool) : NatCents := if civil then revisionDepositCode else euros 50

theorem one_deposit_for_civil_revision : revisionDeposit true = euros 300 := rfl

/-! ## Provisional enforcement -/

/-- What the judgment under appeal orders. -/
inductive Order where
  | payMoney
  | act
  | declareWill
  /-- Status of persons, parentage, matrimony, *derechos honoríficos*; `patrimonial` for the parts on property and payments. -/
  | status (patrimonial : Bool)
  | nullityOfIndustrialProperty
  | damagesForHonourPrivacyOrImage
  | declaresOnly
  deriving DecidableEq, Repr

/-- Whether the winner can enforce before the judgment is final, without giving security.
    [L:2000:1 art. 526] «Salvo en los casos a que se refiere el artículo anterior, quien haya obtenido un pronunciamiento a su favor en sentencia de condena dictada en primera instancia
    podrá, sin simultánea prestación de caución, pedir y obtener su ejecución provisional»
    [L:2000:1 art. 525] «salvo los pronunciamientos que regulen las obligaciones y relaciones patrimoniales relacionadas con lo que sea objeto principal del proceso» «Las sentencias que condenen
    a emitir una declaración de voluntad.» «Las sentencias que declaren la nulidad o caducidad de títulos de propiedad industrial.» «salvo que expresamente se disponga lo
    contrario en los Tratados internacionales vigentes en España» «No procederá la ejecución provisional de los pronunciamientos de carácter indemnizatorio de las sentencias que declaren
    la vulneración de los derechos al honor, a la intimidad personal y familiar y a la propia imagen.» -/
def provisionallyEnforceable : Order → Bool
  | .payMoney | .act => true
  | .status patrimonial => patrimonial
  | _ => false

/-- A debtor condemned to pay money cannot oppose the enforcement as such; only payment, an agreement in the file or a breach of the rules stop it.
    [L:2000:1 art. 528] «Si la sentencia fuese de condena dineraria, el ejecutado no podrá oponerse a la ejecución provisional, sino únicamente a actuaciones ejecutivas concretas del
    procedimiento de apremio» «resultar imposible o de extrema dificultad, atendida la naturaleza de las actuaciones ejecutivas, restaurar la situación anterior» «la oposición podrá
    estar fundada en el pago o cumplimiento de lo ordenado en la sentencia, que habrá de justificarse documentalmente»
    [L:2000:1 art. 531] «cuando el ejecutado pusiere a disposición del Juzgado, para su entrega al ejecutante, sin perjuicio de lo dispuesto en la sección siguiente, la cantidad a la que
    hubiere sido condenado, más los intereses correspondientes y las costas» -/
inductive Opposition where
  | rulesBroken
  | cannotBeUndone
  | paidWithDocument
  | agreementInTheFile
  deriving DecidableEq, Repr

def oppositionHeard (money : Bool) : Opposition → Bool
  | .cannotBeUndone => !money
  | _ => true

theorem irreversibility_no_help_for_money : oppositionHeard true .cannotBeUndone = false ∧ oppositionHeard false .cannotBeUndone = true := by decide

/-- Court days. [L:2000:1 art. 529] «dentro de los cinco días siguientes al de la notificación de la resolución que acuerde el despacho de ejecución»
    [L:2000:1 art. 527] «No serán a cargo del ejecutado las costas del proceso de ejecución provisional siempre y cuando hubiese cumplido con lo dispuesto en el auto que despachó la ejecución
    dentro del plazo de veinte días desde que le fue notificado.» -/
def provisionalOppositionDays : Nat := 5
def complianceWithoutCostsDays : Nat := 20

/-- What the winner gives back when a judgment for money is reversed: `paid` was collected, `final` is what the higher court leaves, `interest` the legal interest on the difference since
    the payment, `costs` and `damage` those of the enforcement.
    [L:2000:1 art. 533] «el ejecutante deberá devolver la cantidad que, en su caso, hubiere percibido, reintegrar al ejecutado las costas de la ejecución provisional que éste hubiere
    satisfecho y resarcirle de los daños y perjuicios que dicha ejecución le hubiere ocasionado» «sólo se devolverá la diferencia entre la cantidad percibida por el ejecutante y la que
    resulte de la confirmación parcial, con el incremento que resulte de aplicar a dicha diferencia, anualmente, desde el momento de la percepción, el tipo del interés legal del dinero» -/
def restitution (paid final interest costs damage : NatCents) : NatCents :=
  if final = 0 then paid + costs + damage else (paid - final) + interest

/-- FINDING: the reversal of all but one cent costs the winner less than total reversal: costs and damage of the enforcement are owed only when nothing is left of the judgment, while the
    interest is named only when something is. Reading: by the word *sólo* the second paragraph shuts out costs and damage; whether the damage of the first can include interest is left to
    the court (`damage`). -/
theorem partial_reversal_spares_damage :
    restitution (euros 10000) 0 (euros 300) (euros 800) (euros 2000) = euros 12800 ∧
    restitution (euros 10000) 1 (euros 300) (euros 800) (euros 2000) = euros 10300 - 1 := by decide

end SpanishLaw.Public.CivilAppeals
