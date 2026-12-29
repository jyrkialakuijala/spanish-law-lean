import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Insurance contract: general part

Which clauses stand, declaration of the risk, premium and cover, notice of the loss, payment and default interest, duration and limitation. Insurance against damage is in
`Civil/DamageInsurance.lean`, insurance of persons in `Civil/LifeInsurance.lean`.

COVERS L:1980:50 1-24
COVERS L:1980:50 da-1, da-3, da-4, da-5
COVERS L:2015:20 11
LEFT OUT L:2015:20 11: groups of companies, for which the consolidated accounts count
LEFT OUT L:1980:50 1: definition of the contract
LEFT OUT L:1980:50 2: insurances with an act of their own, such as sea insurance, follow that act first
LEFT OUT L:1980:50 3: supervision of general terms and clauses declared void by the Supreme Court
LEFT OUT L:1980:50 7: rights of the policyholder in life insurance are in Civil/LifeInsurance.lean
LEFT OUT L:1980:50 8: language and contents of the policy; only the month for complaints is modelled
LEFT OUT L:1980:50 9: transfer of the policy as a security
LEFT OUT L:1980:50 20: end of the interest on the least sum, and how a reversed judgment is treated
LEFT OUT L:1980:50 22: that life insurance keeps its own rules on duration
LEFT OUT L:1980:50 44: war and extraordinary risks are in Civil/DamageInsurance.lean
LEFT OUT L:1980:50 da-3: electronic contracts are valid like others
LEFT OUT L:1980:50 da-4, da-5: treatment of customers; only the ban and its exception are modelled
-/

namespace SpanishLaw.Civil.Insurance

open SpanishLaw.Core

/-! ## Which clauses stand -/

/-- Classes of risk by which large risks (*grandes riesgos*) are told apart. -/
inductive RiskClass where
  /-- Railway, air, sea, lake and river craft and the liability for craft of the air and the water; goods in transport. -/
  | craftOrGoodsInTransport
  | creditOrSurety
  /-- Land vehicles, fire and natural forces, other damage to goods, liability of motor vehicles and in general, various money losses. -/
  | otherDamageOrLiability
  /-- Any other, such as insurance of persons. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the insurance is one of large risks. `businessRisk`: policyholder and insured are in business or a profession and the risk belongs to
    it. The definition that art. 107 of the act on the insurance contract once held is repealed; it is now in the act on supervision. The sums
    are those since 19 October 2022.
    [L:2015:20 art. 11] «A efectos de lo establecido en esta Ley y en las demás disposiciones reguladoras de la supervisión y contratación de los
    seguros privados, se entenderá por contratos de seguro de grandes riesgos los siguientes»
    [L:2015:20 art. 11] «Los de crédito y de caución cuando el tomador y el asegurado ejerzan a título profesional una actividad industrial,
    comercial o liberal y el riesgo se refiera a dicha actividad.»
    [L:2015:20 art. 11] «siempre que el tomador supere los límites de, al menos, dos de los tres criterios siguientes: Activo total del balance:
    6.600.000 euros. Importe neto del volumen de negocios: 13.600.000 euros. Número medio de empleados durante el ejercicio: 250 empleados.» -/
def RiskClass.isLarge (r : RiskClass) (businessRisk : Bool) (assets turnover : NatCents) (employees : Nat) : Bool := match r with
  | .craftOrGoodsInTransport => true
  | .creditOrSurety => businessRisk
  | .otherDamageOrLiability =>
      let a := decide (euros 6600000 < assets); let t := decide (euros 13600000 < turnover); let e := decide (250 < employees)
      (a && t) || (a && e) || (t && e)
  | .other => false

/-- Goods in transport are a large risk however small the sender; a factory only above two of the three limits. -/
theorem large_risk_example :
    RiskClass.craftOrGoodsInTransport.isLarge false 0 0 1 = true ∧
    RiskClass.otherDamageOrLiability.isLarge true (euros 7000000) (euros 14000000) 40 = true ∧
    RiskClass.otherDamageOrLiability.isLarge true (euros 7000000) (euros 13600000) 250 = false := by decide

/-- How a clause stands to the act and to the insured. -/
inductive Clause where
  | betterForInsured
  /-- The article concerned allows another agreement. -/
  | allowedByTheArticle
  /-- It departs from the act to the harm of the insured. -/
  | worseForInsured
  deriving DecidableEq, Repr

/-- Whether a clause that departs from the act stands. `largeRiskOrReinsurance`: the insurance covers large risks (`RiskClass.isLarge`) or is
    reinsurance, for which the act is not mandatory. Everything below holds for them only if nothing else was agreed; an insurance with an act of
    its own, such as sea insurance, follows that act first.
    [L:1980:50 art. 2] «Las distintas modalidades del contrato de seguro, en defecto de Ley que les sea aplicable, se regirán por la presente
    Ley, cuyos preceptos tienen carácter imperativo, a no ser que en ellos se disponga otra cosa. No obstante, se entenderán válidas las
    cláusulas contractuales que sean más beneficiosas para el asegurado.»
    [L:1980:50 art. 44] «No será de aplicación a los contratos de seguros por grandes riesgos, tal como se delimitan en esta Ley, el mandato
    contenido en el artículo 2 de la misma.»
    [L:1980:50 art. 79] «No será de aplicación al contrato de reaseguro el mandato contenido en el artículo segundo de esta Ley.» -/
def Clause.stands (c : Clause) (largeRiskOrReinsurance : Bool) : Bool :=
  match c with
  | .betterForInsured | .allowedByTheArticle => true
  | .worseForInsured => largeRiskOrReinsurance

/-- What the contract did with a clause that limits the rights of the insured. -/
structure Presentation where
  highlighted : Bool
  acceptedInWriting : Bool
  clearAndPrecise : Bool
  harmful : Bool
  deriving DecidableEq, Repr

/-- Whether a general term binds the insured. Whether a clause limits his rights or only describes the risk is an assessment put in as
    `limitsRights`.
    [L:1980:50 art. 3] «Las condiciones generales, que en ningún caso podrán tener carácter lesivo para los asegurados» «Las condiciones
    generales y particulares se redactarán de forma clara y precisa. Se destacarán de modo especial las cláusulas limitativas de los derechos de
    los asegurados, que deberán ser específicamente aceptadas por escrito.» -/
def Presentation.binds (p : Presentation) (limitsRights : Bool) : Bool :=
  !p.harmful && p.clearAndPrecise && (!limitsRights || (p.highlighted && p.acceptedInWriting))

/-- Bold type without a signature is not enough, a signature under plain type is not enough. -/
theorem both_are_needed (p : Presentation) (h : p.binds true = true) : p.highlighted = true ∧ p.acceptedInWriting = true := by
  simp [Presentation.binds] at h; exact h.2

/-- Written form on paper or on a medium that can be kept and reproduced. [L:1980:50 art. 5] «El contrato de seguro y sus modificaciones o
    adiciones deberán ser formalizadas por escrito. El asegurador está obligado a entregar al tomador del seguro la póliza o, al menos, el
    documento de cobertura provisional.»
    [L:1980:50 art. da-1] «en papel u otro soporte duradero que permita guardar, recuperar fácilmente y reproducir sin cambios el contrato o la
    información.» -/
def writtenFormOk (onPaper durableMedium : Bool) : Bool := onPaper || durableMedium

/-- A contract without a risk. `allowedByLaw`: one of the cases in which the act lets the insurance reach back, such as art. 6.
    [L:1980:50 art. 4] «El contrato de seguro será nulo, salvo en los casos previstos por la Ley, si en el momento de su conclusión no existía el
    riesgo o había ocurrido el siniestro.» -/
def voidForLackOfRisk (riskExisted lossHadHappened allowedByLaw : Bool) : Bool := (!riskExisted || lossHadHappened) && !allowedByLaw

/-- Who is bound before the contract, and until when. [L:1980:50 art. 6] «La solicitud de seguro no vinculará al solicitante. La proposición de
    seguro por el asegurador vinculará al proponente durante un plazo de quince días.» -/
def proposalBindsUntil (made : Date) : Date := civilExpiry made (.days 15)

/-- Which text holds when the policy differs from the proposal. `complaint`: day on which the policyholder complained.
    [L:1980:50 art. 8] «el tomador del seguro podrá reclamar a la Entidad aseguradora en el plazo de un mes a contar desde la entrega de la
    póliza para que subsane la divergencia existente. Transcurrido dicho plazo sin efectuar la reclamación, se estará a lo dispuesto en la
    póliza.» -/
def agreedTextHolds (policyDelivered : Date) (complaint : Option Date) : Bool := match complaint with
  | none => false
  | some c => decide (c ≤ civilExpiry policyDelivered (.months 1))

/-- Who has the duties and who the rights when somebody insures another. In doubt he insures himself.
    [L:1980:50 art. 7] «En caso de duda se presumirá que el tomador ha contratado por cuenta propia.» «las obligaciones y los deberes que derivan
    del contrato corresponden al tomador del seguro, salvo aquellos que por su naturaleza deban ser cumplidos por el asegurado.» «Los derechos
    que derivan del contrato corresponderán al asegurado o, en su caso, al beneficiario» -/
inductive Role where
  | policyholder | insured | beneficiary
  deriving DecidableEq, Repr

def whoOwes (byNatureOnlyTheInsured : Bool) : Role := if byNatureOnlyTheInsured then .insured else .policyholder
def whoIsEntitled (beneficiaryNamed : Bool) : Role := if beneficiaryNamed then .beneficiary else .insured

/-- Whether the insurer may treat a customer worse for his health or disability.
    [L:1980:50 art. da-4] «No se podrá discriminar a las personas con discapacidad en la contratación de seguros.» «salvo que concurran causas
    objetivas, justificadas, proporcionadas y documentadas de forma previa.»
    [L:1980:50 art. da-5] «No se podrá discriminar a las personas que tengan VIH/SIDA, ni por otras condiciones de salud.» «salvo que se
    encuentren fundadas en causas justificadas, proporcionadas y razonables, que se hallen documentadas previa y objetivamente.» «En ningún caso
    podrá denegarse el acceso a la contratación, establecer procedimientos de contratación diferentes de los habitualmente utilizados por el
    asegurador, imponer condiciones más onerosas o discriminar de cualquier otro modo a una persona por haber sufrido una patología oncológica,
    una vez transcurridos cinco años desde la finalización del tratamiento radical sin recaída posterior.» -/
def worseTreatmentAllowed (forCancerFiveYearsPast documentedGoodReason : Bool) : Bool := !forCancerFiveYearsPast && documentedGoodReason

/-! ## Declaration of the risk -/

/-- Whether the policyholder had to declare a circumstance. `cancerTreatmentEnded`: for an insurance on a life, the end of the treatment of a
    cancer without relapse.
    [L:1980:50 art. 10] «de declarar al asegurador, de acuerdo con el cuestionario que éste le someta, todas las circunstancias por él conocidas
    que puedan influir en la valoración del riesgo. Quedará exonerado de tal deber si el asegurador no le somete cuestionario o cuando, aun
    sometiéndoselo, se trate de circunstancias que puedan influir en la valoración del riesgo y que no estén comprendidas en él.» «El tomador de
    un seguro sobre la vida no está obligado a declarar si él o el asegurado han padecido cáncer una vez hayan transcurridos cinco años desde la
    finalización del tratamiento radical sin recaída posterior.» -/
def mustDeclare (inQuestionnaire knownToHim relevantToRisk : Bool) (cancerTreatmentEnded : Option Date) (contract : Date) : Bool :=
  inQuestionnaire && knownToHim && relevantToRisk && match cancerTreatmentEnded with
    | none => true
    | some d => decide (contract ≤ civilExpiry d (.years 5))

/-- What was not asked need not be told, however grave. -/
theorem unasked_need_not_be_told (k r : Bool) (c : Option Date) (d : Date) : mustDeclare false k r c d = false := by simp [mustDeclare]

/-- State of mind of the one who declared wrongly. -/
inductive Blame where
  | withoutGrossFault | grossFaultOrIntent
  deriving DecidableEq, Repr

/-- Payment when the loss comes before the insurer has rescinded for a wrong declaration. `paid`: agreed premium; `proper`: premium that the true
    risk would have cost. Down to whole cents.
    [L:1980:50 art. 10] «la prestación de éste se reducirá proporcionalmente a la diferencia entre la prima convenida y la que se hubiese
    aplicado de haberse conocido la verdadera entidad del riesgo. Si medió dolo o culpa grave del tomador del seguro quedará el asegurador
    liberado del pago de la prestación.» -/
def reducedBenefit (benefit paid proper : Nat) : Blame → Nat
  | .grossFaultOrIntent => 0
  | .withoutGrossFault => if proper ≤ paid then benefit else benefit * paid / proper

/-- Premium 300 instead of 400, loss 20,000: 15,000 without gross fault, nothing with it. -/
theorem reduced_benefit_example :
    reducedBenefit (euros 20000) (euros 300) (euros 400) .withoutGrossFault = euros 15000 ∧ reducedBenefit (euros 20000) (euros 300) (euros 400) .grossFaultOrIntent = 0 := by decide

theorem reduction_never_adds (b p q : Nat) (x : Blame) : reducedBenefit b p q x ≤ b := by
  cases x with
  | grossFaultOrIntent => exact Nat.zero_le _
  | withoutGrossFault =>
      simp only [reducedBenefit]
      split
      · exact Nat.le_refl _
      · next h =>
          have hq : 0 < q := by omega
          exact (Nat.div_le_iff_le_mul_add_pred hq).2 (by
            have : b * p ≤ b * q := Nat.mul_le_mul_left b (by omega)
            rw [Nat.mul_comm q b]; omega)

/-- Last day for the insurer to rescind, and what he keeps of the premium of the current period.
    [L:1980:50 art. 10] «El asegurador podrá rescindir el contrato mediante declaración dirigida al tomador del seguro en el plazo de un mes, a
    contar del conocimiento de la reserva o inexactitud del tomador del seguro. Corresponderán al asegurador, salvo que concurra dolo o culpa
    grave por su parte, las primas relativas al período en curso en el momento que haga esta declaración.» -/
def rescindUntil (insurerKnew : Date) : Date := civilExpiry insurerKnew (.months 1)
def insurerKeepsPremium (insurerInGrossFaultOrIntent : Bool) : Bool := !insurerInGrossFaultOrIntent

/-! ### The risk grows or shrinks -/

/-- Whether a change during the contract must be told. `aggravates`: known at the start, it would have kept the insurer from the contract or made
    it dearer.
    [L:1980:50 art. 11] «la alteración de los factores y las circunstancias declaradas en el cuestionario previsto en el artículo anterior que
    agraven el riesgo» «2. En los seguros de personas el tomador o el asegurado no tienen obligación de comunicar la variación de las
    circunstancias relativas al estado de salud del asegurado, que en ningún caso se considerarán agravación del riesgo.» -/
def mustTellChange (declaredInQuestionnaire aggravates insuranceOfPersons aboutHealth : Bool) : Bool :=
  declaredInQuestionnaire && aggravates && !(insuranceOfPersons && aboutHealth)

/-- Way of the insurer after the policyholder told him: his proposal, the answer, the warning, and the days in which he can end the contract.
    [L:1980:50 art. 12] «El asegurador puede, en un plazo de dos meses a contar del día en que la agravación le ha sido declarada, proponer una
    modificación del contrato. En tal caso, el tomador dispone de quince días a contar desde la recepción de esta proposición para aceptarla o
    rechazarla. En caso de rechazo, o de silencio por parte del tomador, el asegurador puede, transcurrido dicho plazo, rescindir el contrato
    previa advertencia al tomador, dándole para que conteste un nuevo plazo de quince días, transcurridos los cuales y dentro de los ocho
    siguientes comunicará al tomador la rescisión definitiva.» -/
structure Aggravation where
  declared : Date
  proposed : Date
  /-- Day of the warning that followed refusal or silence. -/
  warned : Date
  deriving DecidableEq, Repr

def Aggravation.finalNoticeValid (a : Aggravation) (final : Date) : Bool :=
  decide (a.proposed ≤ civilExpiry a.declared (.months 2)) && decide (civilExpiry a.proposed (.days 15) < a.warned) &&
    decide (civilExpiry a.warned (.days 15) < final) && decide (final ≤ (civilExpiry a.warned (.days 15)).addDays 8)

/-- Other way: written rescission within a month. [L:1980:50 art. 12] «El asegurador igualmente podrá rescindir el contrato comunicándolo por
    escrito al asegurado dentro de un mes, a partir del día en que tuvo conocimiento de la agravación del riesgo.» -/
def directRescissionUntil (knew : Date) : Date := civilExpiry knew (.months 1)

/-- Payment when the aggravation was not told: nothing in bad faith, else in proportion to the premium.
    [L:1980:50 art. 12] «el asegurador queda liberado de su prestación si el tomador o el asegurado ha actuado con mala fe. En otro caso, la
    prestación del asegurador se reducirá proporcionalmente a la diferencia entre la prima convenida y la que se hubiera aplicado de haberse
    conocido la verdadera entidad del riesgo.» -/
def benefitAfterUntoldChange (benefit paid proper : Nat) (badFaith : Bool) : Nat :=
  if badFaith then 0 else reducedBenefit benefit paid proper .withoutGrossFault

/-- FINDING: gross fault costs everything at the start of the contract and only a part later. For the first declaration art. 10 frees the insurer
    in intent or gross fault, for an aggravation that was not told art. 12 frees him only in bad faith. -/
theorem gross_fault_treated_twice :
    reducedBenefit (euros 20000) (euros 300) (euros 400) .grossFaultOrIntent = 0 ∧ benefitAfterUntoldChange (euros 20000) (euros 300) (euros 400) false = euros 15000 := by decide

/-- When the risk shrinks the next premium falls; if it does not, the policyholder can end the contract and has the difference back from the day
    on which he told.
    [L:1980:50 art. 13] «al finalizar el período en curso cubierto por la prima, deberá reducirse el importe de la prima futura en la proporción
    correspondiente, teniendo derecho el tomador en caso contrario a la resolución del contrato y a la devolución de la diferencia entre la prima
    satisfecha y la que le hubiera correspondido pagar, desde el momento de la puesta en conocimiento de la disminución del riesgo.» -/
def mayEndForSmallerRisk (told premiumLoweredAtRenewal : Bool) : Bool := told && !premiumLoweredAtRenewal

/-! ## Premium -/

/-- Place of payment if the policy is silent. [L:1980:50 art. 14] «Si en la póliza no se determina ningún lugar para el pago de la prima, se
    entenderá que éste ha de hacerse en el domicilio del tomador del seguro.» The first one is due with the contract: «Si se han pactado primas
    periódicas, la primera de ellas será exigible una vez firmado el contrato.» -/
def paidAtHomeOfPolicyholder (policyNamesPlace : Bool) : Bool := !policyNamesPlace

/-- Whether the insurer is bound by a loss that came before the first or single premium was paid. `hisFault`: the policyholder is to blame that
    it was not paid. `agreedOtherwise`: the policy covers from the start. Reading adopted: the freedom of the insurer supposes the fault that the
    paragraph names first.
    [L:1980:50 art. 15] «Si por culpa del tomador la primera prima no ha sido pagada, o la prima única no lo ha sido a su vencimiento, el
    asegurador tiene derecho a resolver el contrato o a exigir el pago de la prima debida en vía ejecutiva con base en la póliza. Salvo pacto en
    contrario, si la prima no ha sido pagada antes de que se produzca el siniestro, el asegurador quedará liberado de su obligación.» -/
def coveredBeforeFirstPremium (hisFault agreedOtherwise : Bool) : Bool := !hisFault || agreedOtherwise

/-- A later premium. -/
structure Premium where
  due : Date
  paidOn : Option Date
  /-- The insurer claimed it within six months of the day on which it was due. -/
  claimed : Bool
  /-- The insurer ended the contract for the default before it was paid. -/
  ended : Bool
  deriving DecidableEq, Repr

/-- Whether the contract still existed when the premium was paid. [L:1980:50 art. 15] «Si el asegurador no reclama el pago dentro de los seis
    meses siguientes al vencimiento de la prima se entenderá que el contrato queda extinguido.» -/
def Premium.revived (p : Premium) (paid : Date) : Bool := !p.ended && (p.claimed || decide (paid ≤ civilExpiry p.due (.months 6)))

/-- Whether a loss on day `loss` is covered. The act counts hours after the payment; here the cover comes back on the day after it.
    [L:1980:50 art. 15] «En caso de falta de pago de una de las primas siguientes, la cobertura del asegurador queda suspendida un mes después
    del día de su vencimiento.» «Si el contrato no hubiere sido resuelto o extinguido conforme a los párrafos anteriores, la cobertura vuelve a
    tener efecto a las veinticuatro horas del días en que el tomador pagó su prima.» In life insurance this gives way to a reduction, see
    `Civil/LifeInsurance.lean`. -/
def Premium.covers (p : Premium) (loss : Date) : Bool :=
  decide (loss ≤ civilExpiry p.due (.months 1)) || match p.paidOn with
    | none => false
    | some d => decide (d ≤ civilExpiry p.due (.months 1)) || (p.revived d && decide (d < loss))

/-- Due on 1 March: covered to 1 April; paid on 20 May, a loss on the 20th is not covered, one on the 21st is. -/
theorem premium_example :
    let p : Premium := ⟨⟨2026, 3, 1⟩, some ⟨2026, 5, 20⟩, true, false⟩
    p.covers ⟨2026, 4, 1⟩ = true ∧ p.covers ⟨2026, 4, 2⟩ = false ∧ p.covers ⟨2026, 5, 20⟩ = false ∧ p.covers ⟨2026, 5, 21⟩ = true := by decide

/-- What the insurer can still ask while the cover is suspended. [L:1980:50 art. 15] «cuando el contrato esté en suspenso, sólo podrá exigir el
    pago de la prima del período en curso.» -/
def premiumClaimable (premiumOfCurrentPeriod _olderPremiums : NatCents) : NatCents := premiumOfCurrentPeriod

/-- FINDING: the policyholder in default owes the whole premium of the period and has no cover for the months of the suspension; the act gives no
    reduction for them. A loss in those months stays with him, although he pays later for the year in which it fell. [L:1980:50 art. 15] «la
    cobertura vuelve a tener efecto a las veinticuatro horas del días en que el tomador pagó su prima» -/
theorem pays_for_time_without_cover (full old : NatCents) :
    premiumClaimable full old = full ∧ (Premium.mk ⟨2026, 3, 1⟩ (some ⟨2026, 8, 31⟩) true false).covers ⟨2026, 6, 1⟩ = false := ⟨rfl, by decide⟩

/-! ## The loss -/

/-- Last day to tell the insurer. `longer`: longer term of the policy, in days; a shorter one does not count.
    [L:1980:50 art. 16] «dentro del plazo máximo de siete días de haberlo conocido, salvo que se haya fijado en la póliza un plazo más amplio.» -/
def noticeBy (knew : Date) (inPolicy : Option Nat) : Date := civilExpiry knew (.days (max 7 (inPolicy.getD 7)))

/-- What a breach costs.
    [L:1980:50 art. 16] «En caso de incumplimiento, el asegurador podrá reclamar los daños y perjuicios causados por la falta de declaración.
    Este efecto no se producirá si se prueba que el asegurador ha tenido conocimiento del siniestro por otro medio.» «En caso de violación de
    este deber, la pérdida del derecho a la indemnización sólo se producirá en el supuesto de que hubiese concurrido dolo o culpa grave.» -/
inductive Breach where
  /-- The loss was told too late or not at all. -/
  | lateNotice (insurerKnewOtherwise : Bool)
  /-- Information about circumstances and consequences was refused or false. -/
  | information (fault : Fault)
  deriving DecidableEq, Repr

inductive BreachCost where
  | nothing | damages | benefitLost
  deriving DecidableEq, Repr

def Breach.cost : Breach → BreachCost
  | .lateNotice k => if k then .nothing else .damages
  | .information f => if f.atLeastGross then .benefitLost else .nothing

/-- A late notice alone never costs the indemnity. -/
theorem late_notice_keeps_the_claim (k : Bool) : (Breach.lateNotice k).cost ≠ .benefitLost := by cases k <;> decide

/-- Duty to limit the damage: what is left of the benefit. `reduction`: the part that the insurer may take off, by the weight of the damage and
    the degree of fault.
    [L:1980:50 art. 17] «El incumplimiento de este deber dará derecho al asegurador a reducir su prestación en la proporción oportuna, teniendo
    en cuenta la importancia de los daños derivados del mismo y el grado de culpa del asegurado. Si este incumplimiento se produjera con la
    manifiesta intención de perjudicar o engañar al asegurador, éste quedará liberado de toda prestación derivada del siniestro.» -/
def afterFailureToMitigate (benefit reduction : NatCents) (intentToHarmInsurer : Bool) : NatCents := if intentToHarmInsurer then 0 else benefit - reduction

/-- Costs of the rescue that the insurer pays, useful or not. `agreedLimit`: limit in the contract. `partPercent`: share of the damage that the
    insurer covers. `onHisInstructions`: the insured followed his instructions.
    [L:1980:50 art. 17] «siempre que no sean inoportunos o desproporcionados a los bienes salvados serán de cuenta del asegurador hasta el límite
    fijado en el contrato, incluso si tales gastos no han tenido resultados efectivos o positivos. En defecto de pacto se indemnizarán los gastos
    efectivamente originados. Tal indemnización no podrá exceder de la suma asegurada.» «El asegurador que en virtud del contrato sólo deba
    indemnizar una parte del daño causado por el siniestro, deberá reembolsar la parte proporcional de los gastos de salvamento, a menos que el
    asegurado o el tomador del seguro hayan actuado siguiendo las instrucciones del asegurador.» -/
def rescueCosts (costs sumInsured : NatCents) (agreedLimit : Option NatCents) (partPercent : Nat) (proportionate onHisInstructions : Bool) : NatCents :=
  if proportionate then
    min (if onHisInstructions then costs else costs * min partPercent 100 / 100) (min sumInsured (agreedLimit.getD sumInsured))
  else 0

/-- [L:1980:50 art. 19] «El asegurador estará obligado al pago de la prestación, salvo en el supuesto de que el siniestro haya sido causado por
    mala fe del asegurado.» -/
def insurerPays (causedByBadFaithOfInsured : Bool) : Bool := !causedByBadFaithOfInsured

/-- Last day for the least sum that the insurer may owe by what he knows. [L:1980:50 art. 18] «el asegurador deberá efectuar, dentro de los
    cuarenta días, a partir de la recepción de la declaración del siniestro, el pago del importe mínimo de lo que el asegurador pueda deber,
    según las circunstancias por él conocidas.» -/
def leastSumBy (noticeReceived : Date) : Date := civilExpiry noticeReceived (.days 40)

/-- Repair or replacement in place of money. [L:1980:50 art. 18] «Cuando la naturaleza del seguro lo permita y el asegurado lo consienta, el
    asegurador podrá sustituir el pago de la indemnización por la reparación o la reposición del objeto siniestrado.» -/
def mayRepairInstead (natureAllows insuredConsents : Bool) : Bool := natureAllows && insuredConsents

/-! ## Default of the insurer -/

/-- Whether the insurer is in default on day `today`. `unpaidLeastSum`: the least sum was not paid. The public compensation fund as guarantee
    fund has three months from the claim and no term for the least sum.
    [L:1980:50 art. 20] «Se entenderá que el asegurador incurre en mora cuando no hubiere cumplido su prestación en el plazo de tres meses desde
    la producción del siniestro o no hubiere procedido al pago del importe mínimo de lo que pueda deber dentro de los cuarenta días a partir de
    la recepción de la declaración del siniestro.» «8.º No habrá lugar a la indemnización por mora del asegurador cuando la falta de satisfacción
    de la indemnización o de pago del importe mínimo esté fundada en una causa justificada o que no le fuere imputable. 9.º Cuando el Consorcio
    de Compensación de Seguros deba satisfacer la indemnización como fondo de garantía, se entenderá que incurre en mora únicamente en el caso de
    que haya transcurrido el plazo de tres meses desde la fecha en que se le reclame» -/
def inDefault (loss : Date) (noticeReceived : Option Date) (unpaidLeastSum : Bool) (justified : Bool) (today : Date) : Bool :=
  !justified && (decide (civilExpiry loss (.months 3) < today) || match noticeReceived with
    | none => false
    | some n => unpaidLeastSum && decide (leastSumBy n < today))

def fundInDefault (claimed : Date) (justified : Bool) (today : Date) : Bool := !justified && decide (civilExpiry claimed (.months 3) < today)

/-- Yearly rate on a day, cut to whole basis points (the interest below is counted without this cut). Reading adopted: the least rate of twenty
    per cent holds for the days after the two years and does not reach back. [L:1980:50 art. 20] «consistirá en el pago de un interés anual igual al del interés legal del dinero
    vigente en el momento en que se devengue, incrementado en el 50 por 100; estos intereses se considerarán producidos por días, sin necesidad
    de reclamación judicial. No obstante, transcurridos dos años desde la producción del siniestro, el interés anual no podrá ser inferior al 20
    por 100.» -/
def defaultRate (legalRate : BasisPoints) (loss day : Date) : BasisPoints :=
  if day ≤ civilExpiry loss (.years 2) then legalRate * 3 / 2 else max 2000 (legalRate * 3 / 2)

/-- First day of the interest. `victimClaim`: for an injured third person, the day of his claim or lawsuit, if the insurer proves that he did not
    know of the loss before. Reading adopted: a late notice of the policyholder does not move the day for the injured third person, for whom the
    article names only this exception. After a report of experts that nobody attacked another day holds, see `Civil/DamageInsurance.lean`.
    [L:1980:50 art. 20] «Será término inicial del cómputo de dichos intereses la fecha del siniestro. No obstante, si por el tomador del seguro,
    el asegurado o el beneficiario no se ha cumplido el deber de comunicar el siniestro dentro del plazo fijado en la póliza o, subsidiariamente,
    en el de siete días de haberlo conocido, el término inicial del cómputo será el día de la comunicación del siniestro.» «Respecto del tercero
    perjudicado o sus herederos lo dispuesto en el párrafo primero de este número quedará exceptuado cuando el asegurador pruebe que no tuvo
    conocimiento del siniestro con anterioridad a la reclamación o al ejercicio de la acción directa por el perjudicado o sus herederos, en cuyo
    caso será término inicial la fecha de dicha reclamación o la del citado ejercicio de la acción directa.» -/
def interestFrom (loss : Date) (lateNotice victimClaim : Option Date) (byVictim : Bool) : Date :=
  if byVictim then victimClaim.getD loss else lateNotice.getD loss

/-- Interest for the days after `start` up to and with `paid`, at one legal rate, down to whole cents. A year has 365 days here. Reading adopted:
    the least rate of twenty per cent holds for the days after the two years and does not change the days before.
    [L:1980:50 art. 20] «en que efectivamente satisfaga la indemnización, mediante pago, reparación o reposición, al asegurado, beneficiario o
    perjudicado.» -/
def defaultInterest (owed : NatCents) (legalRate : BasisPoints) (loss start paid : Date) : NatCents :=
  let turn := Date.max start (civilExpiry loss (.years 2))
  let low := (min paid.toEpochDays turn.toEpochDays - start.toEpochDays).toNat
  let high := (paid.toEpochDays - turn.toEpochDays).toNat
  owed * (low * (legalRate * 3) + high * max 4000 (legalRate * 3)) / 7300000

/-- 10,000 euros, legal rate 3.25 per cent, loss on 1 January 2024 paid on 1 January 2027: two years at 4.875 per cent and one at 20: 2,976.33
    euros. -/
theorem interest_example : defaultInterest (euros 10000) 325 ⟨2024, 1, 1⟩ ⟨2024, 1, 1⟩ ⟨2027, 1, 1⟩ = 297633 := by decide

/-- FINDING (on the reading that the twenty per cent holds only for the days after the two years; the article says from when the rate *no podrá
    ser inferior*, not for which days): the rate jumps on one day. With a legal rate of 3.25 per cent the interest is more than four times as high
    on the day after two years as on the day before. -/
theorem rate_jump : defaultRate 325 ⟨2024, 1, 1⟩ ⟨2026, 1, 1⟩ = 487 ∧ defaultRate 325 ⟨2024, 1, 1⟩ ⟨2026, 1, 2⟩ = 2000 := by decide

/-- FINDING: default and interest have different days. Where the least sum was paid in time or no default lies in it, nothing is due as default
    before the three months are over, and then the interest is counted from the day of the loss: on the first day of default three months of it
    are owed. [L:1980:50 art. 20] «Será término inicial
    del cómputo de dichos intereses la fecha del siniestro.» -/
theorem interest_reaches_back (loss : Date) (h : Real loss) (v : Option Date) : interestFrom loss none v false < civilExpiry loss (.months 3) := by
  have := addMonths_ge loss h 3
  show loss.toEpochDays < (loss.addMonths 3).toEpochDays
  omega

/-! ## Duration, broker, limitation -/

/-- [L:1980:50 art. 21] «Las comunicaciones efectuadas por un corredor de seguros al asegurador en nombre del tomador del seguro surtirán los
    mismos efectos que si la realizara el propio tomador, salvo indicación en contrario de éste. En todo caso se precisará el consentimiento
    expreso del tomador del seguro para suscribir un nuevo contrato o para modificar o rescindir el contrato de seguro en vigor.» -/
def brokerBinds (changesContract expressConsent policyholderObjected : Bool) : Bool :=
  if changesContract then expressConsent else !policyholderObjected

/-- Longest terms in years: first term, and each extension. Life insurance only as far as its own rules allow. [L:1980:50 art. 22] «la cual no
    podrá fijar un plazo superior a diez años. Sin embargo, podrá establecerse que se prorrogue una o más veces por un período no superior a un
    año cada vez.» -/
def termsOk (firstYears extensionYears : Nat) : Bool := decide (firstYears ≤ 10) && decide (extensionYears ≤ 1)

/-- Whether a written opposition to the extension came in time. In insurance of funeral costs and of dependency only the policyholder can oppose.
    [L:1980:50 art. 22] «mediante una notificación escrita a la otra parte, efectuada con un plazo de, al menos, un mes de anticipación a la
    conclusión del período del seguro en curso cuando quien se oponga a la prórroga sea el tomador, y de dos meses cuando sea el asegurador.»
    [L:1980:50 art. 106-bis] «La oposición a la prórroga del contrato sólo podrá ser ejercida por el tomador.» -/
def oppositionInTime (byInsurer funeralOrDependency : Bool) (notice periodEnd : Date) : Bool :=
  !(byInsurer && funeralOrDependency) && decide (civilExpiry notice (.months (if byInsurer then 2 else 1)) ≤ periodEnd)

/-- For a period that ends on 31 December the policyholder has until 30 November, the insurer until 31 October. -/
theorem opposition_example :
    oppositionInTime false false ⟨2026, 11, 30⟩ ⟨2026, 12, 31⟩ = true ∧ oppositionInTime false false ⟨2026, 12, 1⟩ ⟨2026, 12, 31⟩ = false ∧
    oppositionInTime true false ⟨2026, 10, 31⟩ ⟨2026, 12, 31⟩ = true ∧ oppositionInTime true false ⟨2026, 11, 1⟩ ⟨2026, 12, 31⟩ = false := by decide

/-- Whether the policyholder is bound by a change that the insurer announced. [L:1980:50 art. 22] «El asegurador deberá comunicar al tomador, al
    menos con dos meses de antelación a la conclusión del período en curso, cualquier modificación del contrato de seguro.» -/
def changeAnnouncedInTime (notice periodEnd : Date) : Bool := decide (civilExpiry notice (.months 2) ≤ periodEnd)

/-- FINDING: the insurer may announce the change two months before the end, the policyholder must oppose one month before; on time for both he
    has a month. An announcement that comes late is a breach of the duty, and the act does not say what becomes of the higher premium. Nothing is
    decided here on that. -/
theorem a_month_to_react : changeAnnouncedInTime ⟨2026, 10, 31⟩ ⟨2026, 12, 31⟩ = true ∧ oppositionInTime false false ⟨2026, 11, 30⟩ ⟨2026, 12, 31⟩ = true := by decide

/-- Last day of claims from the contract. `canClaim`: day from which the claim could be raised.
    [L:1980:50 art. 23] «Las acciones que se deriven del contrato de seguro prescribirán en el término de dos años si se trata de seguro de daños
    y de cinco si el seguro es de personas.»
    [CC art. 1969] «El tiempo para la prescripción de toda clase de acciones, cuando no haya disposición especial que otra cosa determine, se
    contará desde el día en que pudieron ejercitarse.» -/
def contractClaimUntil (ofPersons : Bool) (canClaim : Date) : Date := civilExpiry canClaim (.years (if ofPersons then 5 else 2))

/-- [L:1980:50 art. 24] «Será juez competente para el conocimiento de las acciones derivadas del contrato de seguro el del domicilio del
    asegurado, siendo nulo cualquier pacto en contrario.» Reading adopted: in large risks and reinsurance, where the act is not mandatory, another
    court can be agreed. -/
def forumIsInsuredsHome (otherForumAgreed largeRiskOrReinsurance : Bool) : Bool := !(otherForumAgreed && largeRiskOrReinsurance)

end SpanishLaw.Civil.Insurance
