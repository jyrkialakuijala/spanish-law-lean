import SpanishLaw.Core.Terms
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Insurance against damage

What the insurer pays for a loss: value, sum insured, several insurers; sale of the insured thing; experts; mortgage creditors; recourse against the one who did it. Fire,
theft, transport, credit, liability and reinsurance.

COVERS L:1980:50 25-74
COVERS L:1980:50 76-79
LEFT OUT L:1980:50 28: when the agreed value can be fixed
LEFT OUT L:1980:50 31: which premiums the insurer in good faith keeps
LEFT OUT L:1980:50 32: that the duty to tell the insurers of each other can be waived
LEFT OUT L:1980:50 44, 79: that parties are free in large risks and in reinsurance is in Civil/Insurance.lean
LEFT OUT L:1980:50 29: how the policy adapts the sum insured to the value over time
LEFT OUT L:1980:50 33: insurers who act for the others in coinsurance
LEFT OUT L:1980:50 38, 39: appointment of the third expert when the two do not agree; the record of the experts
LEFT OUT L:1980:50 40, 42: deposit of the indemnity while owner and creditors disagree
LEFT OUT L:1980:50 45, 50, 54, 63, 66, 69: definitions of the insurance of fire, theft, transport, lost profit and credit
LEFT OUT L:1980:50 53, 55, 56, 59, 60, 61: found things after a theft without a term, journeys by several means, incidents of the journey
LEFT OUT L:1980:50 58: extension of the cover from store to store by express agreement
LEFT OUT L:1980:50 64, 72: duties of information and help in insurance of lost profit and of credit
LEFT OUT L:1980:50 74: urgent acts of defence in a conflict of interests
LEFT OUT L:1980:50 77, 78: relation between insurer and reinsurer
LEFT OUT L:1980:50 20: default interest is in Civil/Insurance.lean
-/

namespace SpanishLaw.Civil.DamageInsurance

open SpanishLaw.Core

/-! ## How much is paid -/

/-- [L:1980:50 art. 25] «Sin perjuicio de lo establecido en el artículo cuarto, el contrato de seguro contra daños es nulo si en el momento de su
    conclusión no existe un interés del asegurado a la indemnización del daño.» -/
def voidWithoutInterest (interestAtConclusion : Bool) : Bool := !interestAtConclusion

structure Cover where
  sumInsured : Nat
  /-- Value of the insured interest just before the loss. -/
  value : Nat
  /-- The parties agreed that no proportional rule applies. -/
  noProportionalRule : Bool
  deriving DecidableEq, Repr

/-- Indemnity for a damage, down to whole cents.
    [L:1980:50 art. 26] «El seguro no puede ser objeto de enriquecimiento injusto para el asegurado. Para la determinación del daño se atenderá
    al valor del interés asegurado en el momento inmediatamente anterior a la realización del siniestro.»
    [L:1980:50 art. 27] «La suma asegurada representa el límite máximo de la indemnización a pagar por el asegurador en cada siniestro.»
    [L:1980:50 art. 30] «Si en el momento de la producción del siniestro la suma asegurada es inferior al valor del interés, el asegurador
    indemnizará el daño causado en la misma proporción en la que aquélla cubre el interés asegurado. Las partes, de común acuerdo, podrán excluir
    en la póliza o con posterioridad a la celebración del contrato, la aplicación de la regla proporcional» -/
def Cover.indemnity (c : Cover) (damage : Nat) : Nat :=
  if c.sumInsured < c.value ∧ c.noProportionalRule = false then min c.sumInsured (damage * c.sumInsured / c.value)
  else min c.sumInsured damage

/-- House worth 200,000 insured for 150,000: a fire that costs 40,000 brings 30,000. -/
theorem proportional_example :
    (Cover.mk (euros 150000) (euros 200000) false).indemnity (euros 40000) = euros 30000 ∧ (Cover.mk (euros 150000) (euros 200000) true).indemnity (euros 40000) = euros 40000 := by decide

theorem never_above_sum (c : Cover) (d : Nat) : c.indemnity d ≤ c.sumInsured := by
  simp only [Cover.indemnity]; split <;> exact Nat.min_le_left _ _

/-- The insured never gains by a loss. -/
theorem no_enrichment (c : Cover) (d : Nat) : c.indemnity d ≤ d := by
  simp only [Cover.indemnity]
  split
  · next h =>
      refine Nat.le_trans (Nat.min_le_right _ _) ?_
      have hv : 0 < c.value := by omega
      refine (Nat.div_le_iff_le_mul_add_pred hv).2 ?_
      have : d * c.sumInsured ≤ d * c.value := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_comm c.value d]; omega
  · exact Nat.min_le_right _ _

/-- Whether the insurer can attack a value that both had fixed in the policy.
    [L:1980:50 art. 28] «Se entenderá que la póliza es estimada cuando el asegurador y el asegurado hayan aceptado expresamente en ella el valor
    asignado al interés asegurado. El asegurador únicamente podrá impugnar el valor estimado cuando su aceptación haya sido prestada por
    violencia, intimidación o dolo, o cuando por error la estimación sea notablemente superior al valor real» -/
def agreedValueCanBeAttacked (violenceThreatOrFraud byErrorNotablyAboveValue : Bool) : Bool := violenceThreatOrFraud || byErrorNotablyAboveValue

/-- Too high a sum. `badFaith`: of the insured; then the contract has no effect and an insurer in good faith keeps the premiums that fell due.
    [L:1980:50 art. 31] «Si la suma asegurada supera notablemente el valor del interés asegurado, cualquiera de las partes del contrato podrá
    exigir la reducción de la suma y de la prima, debiendo restituir el asegurador el exceso de las primas percibidas. Si se produjere el
    siniestro, el asegurador indemnizará el daño efectivamente causado. Cuando el sobreseguro previsto en el párrafo anterior se debiera a mala
    fe del asegurado, el contrato será ineficaz.» -/
def overinsuredIndemnity (damage : NatCents) (badFaith : Bool) : NatCents := if badFaith then 0 else damage

/-- Several insurances of the same policyholder on the same risk, interest and time. `untoldByIntent`: he kept them from the insurers with
    intent. The share of one insurer in the end, down to whole cents.
    [L:1980:50 art. 32] «Si por dolo se omitiera esta comunicación, y en caso de sobreseguro se produjera el siniestro, los aseguradores no están
    obligados a pagar la indemnización.» «Los aseguradores contribuirán al abono de la indemnización en proporción a la propia suma asegurada,
    sin que pueda superarse la cuantía del daño. Dentro de este límite el asegurado puede pedir a cada asegurador la indemnización debida, según
    el respectivo contrato.» -/
def shareAmongInsurers (damage ownSum allSums : Nat) (untoldByIntent overinsured : Bool) : Nat :=
  if untoldByIntent && overinsured then 0 else min ownSum (damage * ownSum / allSums)

/-- What the insured can ask of one of them: what that contract gives, not only the share. -/
def claimAgainstOne (damage alreadyReceived indemnityOfThatContract : NatCents) : NatCents := min indemnityOfThatContract (damage - alreadyReceived)

/-- Insured for 60,000 and 30,000, damage 30,000: the insured can have it all from the first; the two bear 20,000 and 10,000. -/
theorem double_insurance_example :
    claimAgainstOne (euros 30000) 0 (euros 30000) = euros 30000 ∧
    shareAmongInsurers (euros 30000) (euros 60000) (euros 90000) false false = euros 20000 ∧ shareAmongInsurers (euros 30000) (euros 30000) (euros 90000) false false = euros 10000 := by decide

/-- Coinsurance: each insurer owes his quota only, unless they agreed otherwise. The difference to double insurance: the shares were agreed with
    the policyholder. [L:1980:50 art. 33] «cada asegurador está obligado, salvo pacto en contrario, al pago de la indemnización solamente en
    proporción a la cuota respectiva.» -/
def coinsurerOwes (indemnity : NatCents) (quotaPercent : Nat) (agreedForWhole : Bool) : NatCents := if agreedForWhole then indemnity else indemnity * quotaPercent / 100

/-! ## Sale of the insured thing -/

/-- Whether the buyer steps into the insurance. `bearerOrOrder`: the policy is to bearer or to order.
    [L:1980:50 art. 34] «En caso de transmisión del objeto asegurado, el adquirente se subroga en el momento de la enajenación en los derechos y
    obligaciones que correspondían en el contrato de seguro al anterior titular. Se exceptúa el supuesto de pólizas nominativas para riesgos no
    obligatorios, si en las condiciones generales existe pacto en contrario.» The same holds on death: [L:1980:50 art. 37] «Las normas de los
    artículos 34 a 36 se aplicarán en caso de muerte del tomador del seguro o del asegurado y, declarado el concurso de uno de ellos, en caso de
    apertura de la fase de liquidación.» -/
def buyerIsInsured (bearerOrOrder compulsoryRisk termsExcludeIt : Bool) : Bool := bearerOrOrder || compulsoryRisk || !termsExcludeIt

/-- Last days after the sale: notice to the insurer in fifteen days; insurer and buyer may each rescind in fifteen days from their knowledge; the
    insurer stays bound a month from his notice.
    [L:1980:50 art. 34] «también deberá comunicarla por escrito al asegurador o a sus representantes en el plazo de quince días.»
    [L:1980:50 art. 35] «El asegurador podrá rescindir el contrato dentro de los quince días siguientes a aquel en que tenga conocimiento de la
    transmisión verificada. Ejercitado su derecho y notificado por escrito al adquirente, el asegurador queda obligado durante el plazo de un
    mes, a partir de la notificación.» «El adquirente de cosa asegurada también puede rescindir el contrato si lo comunica por escrito al
    asegurador en el plazo de quince días, contados desde que conoció la existencia del contrato.» -/
def saleRescissionUntil (knew : Date) : Date := civilExpiry knew (.days 15)
def insurerBoundUntil (rescissionNotified : Date) : Date := civilExpiry rescissionNotified (.months 1)

/-- Whether anybody can rescind for the sale at all. [L:1980:50 art. 36] «Las pólizas a la orden o al portador no se pueden rescindir por
    transmisión del objeto asegurado.» -/
def rescindableForSale (bearerOrOrder : Bool) : Bool := !bearerOrOrder

/-- Who owes premiums due before the sale. [L:1980:50 art. 34] «Serán solidariamente responsables del pago de las primas vencidas en el momento
    de la transmisión el adquirente y el anterior titular o, en caso de que éste hubiera fallecido, sus herederos.» -/
def buyerOwesOldPremiums (premium : NatCents) (dueBeforeSale : Bool) : NatCents := if dueBeforeSale then premium else 0

/-! ## Settling the amount -/

/-- List of the things that were there, saved, and the estimate: last day. [L:1980:50 art. 38] «en el plazo de cinco días a partir de la
    notificación prevista en el artículo dieciséis» -/
def listBy (notice : Date) : Date := civilExpiry notice (.days 5)

/-- The contents of the policy speak for the insured when there is no better proof. [L:1980:50 art. 38] «Incumbe al asegurado la prueba de la
    preexistencia de los objetos. No obstante, el contenido de la póliza constituirá una presunción a favor del asegurado cuando razonablemente
    no puedan aportarse pruebas más eficaces.» -/
def existencePresumed (inPolicy betterProofPossible : Bool) : Bool := inPolicy && !betterProofPossible

/-- Whether a party is bound by the other's expert because it did not name one in time. [L:1980:50 art. 38] «estará obligada a realizarla en los
    ocho días siguientes a la fecha en que sea requerida por la que hubiere designado el suyo, y de no hacerlo en este último plazo se entenderá
    que acepta el dictamen que emita el Perito de la otra parte, quedando vinculado por el mismo.» -/
def boundByOtherExpert (summoned : Date) (named : Option Date) (today : Date) : Bool :=
  let last := civilExpiry summoned (.days 8)
  decide (last < today) && match named with
    | none => true
    | some d => decide (last < d)

inductive Party where
  | insurer | insured
  deriving DecidableEq, Repr

/-- Last day to attack the report of the experts in court.
    [L:1980:50 art. 38] «siendo vinculante para éstos, salvo que se impugne judicialmente por alguna de las partes, dentro del plazo de treinta
    días, en el caso del asegurador y ciento ochenta en el del asegurado, computados ambos desde la fecha de su notificación.» -/
def reportFinalAfter (notified : Date) : Party → Date
  | .insurer => civilExpiry notified (.days 30)
  | .insured => civilExpiry notified (.days 180)

theorem insured_has_six_times_as_long : reportFinalAfter ⟨2026, 1, 1⟩ .insurer = ⟨2026, 1, 31⟩ ∧ reportFinalAfter ⟨2026, 1, 1⟩ .insured = ⟨2026, 6, 30⟩ := by decide

/-- What must be paid after the report, and when. [L:1980:50 art. 38] «Si el dictamen de los Peritos fuera impugnado, el asegurador deberá abonar
    el importe mínimo a que se refiere el artículo dieciocho, y si no lo fuera abonará el importe de la indemnización señalado por los Peritos en
    un plazo de cinco días.» -/
def payAfterReport (attacked : Bool) (experts least : NatCents) : NatCents := if attacked then least else experts

/-- First day of the interest of art. 20 when the insured must sue for a sum that a report fixed and the insurer did not attack; the insurer then
    also bears the costs of the lawsuit. `thirtyDaysOver`: the report was final for the insurer from the next day on.
    [L:1980:50 art. 38] «la indemnización correspondiente se verá incrementada con el interés previsto en el artículo veinte, que, en este caso,
    empezará a devengarse desde que la valoración devino inatacable para el asegurador y, en todo caso, con el importe de los gastos originados
    al asegurado por el proceso» -/
def interestAfterFinalReportFrom (notified : Date) : Date := (reportFinalAfter notified .insurer).addDays 1

/-- Shares of the costs of the third expert, in per cent: insurer, insured. `whoOverstated`: the party whose clearly disproportionate valuation
    made the experts necessary.
    [L:1980:50 art. 39] «Cada parte satisfará los honorarios de su Perito. Los del Perito tercero y demás gastos que ocasione la tasación
    pericial serán de cuenta y cargo por mitad del asegurado y del asegurador. No obstante, si cualquiera de las partes hubiera hecho necesaria
    la peritación por haber mantenido una valoración del daño manifiestamente desproporcionada, será ella la única responsable de dichos gastos.» -/
def expertCosts : Option Party → Nat × Nat
  | none => (50, 50)
  | some .insurer => (100, 0)
  | some .insured => (0, 100)

/-! ## Mortgage creditors -/

/-- Whether payment to the owner frees the insurer towards a creditor with a mortgage or pledge on the thing.
    [L:1980:50 art. 40] «El derecho de los acreedores hipotecarios, pignoraticios o privilegiados sobre bienes especialmente afectos se extenderá
    a las indemnizaciones que correspondan al propietario» «El asegurador a quien se haya notificado la existencia de estos derechos no podrá
    pagar la indemnización debida sin el consentimiento del titular del derecho real o del privilegio.» «Si el asegurador pagare la
    indemnización, transcurrido el plazo de tres meses desde la notificación del siniestro a los acreedores sin que éstos se hubiesen presentado,
    quedará liberado de su obligación.» -/
def paymentToOwnerFrees (insurerWasTold creditorConsents creditorCame : Bool) (creditorsToldOfLoss : Option Date) (paidOn : Date) : Bool :=
  !insurerWasTold || creditorConsents || match creditorsToldOfLoss with
    | none => false
    | some d => !creditorCame && decide (civilExpiry d (.months 3) < paidOn)

/-- Day after which the end of the insurance holds against such a creditor. [L:1980:50 art. 41] «La extinción del contrato de seguro no será
    oponible al acreedor hipotecario, pignoraticio o privilegiado hasta que transcurra un mes desde que se le comunicó el hecho que motivó la
    extinción.» -/
def endHoldsAgainstCreditorAfter (told : Date) : Date := civilExpiry told (.months 1)

/-- He may pay the premium against the will of the owner. [L:1980:50 art. 41] «Los acreedores a que se refiere este artículo podrán pagar la
    prima impagada por el tomador del seguro o por el asegurado, aun cuando éstos se opusieren.» -/
def creditorMayPayPremium (_ownerObjects : Bool) : Bool := true

/-! ## Recourse against the one who did it -/

inductive Wrongdoer where
  | stranger
  /-- Somebody for whose acts the insured answers by law. -/
  | insuredAnswersForHim
  /-- Relative in the direct line, or in the collateral line to the third degree, or adoptive parent or child, who lives with the insured. -/
  | relativeInHome
  deriving DecidableEq, Repr

/-- Whether the insurer who paid can go against him. If only the insurance of the wrongdoer opens the recourse, it is limited to that insurance.
    [L:1980:50 art. 43] «El asegurador no tendrá derecho a la subrogación contra ninguna de las personas cuyos actos u omisiones den origen a
    responsabilidad del asegurado, de acuerdo con la Ley, ni contra el causante del siniestro que sea, respecto del asegurado, pariente en línea
    directa o colateral dentro del tercer grado civil de consanguinidad, padre adoptante o hijo adoptivo que convivan con el asegurado. Pero esta
    norma no tendrá efecto si la responsabilidad proviene de dolo o si la responsabilidad está amparada mediante un contrato de seguro. En este
    último supuesto, la subrogación estará limitada en su alcance de acuerdo con los términos de dicho contrato.»
    Reading adopted: living together is asked of all relatives. -/
def Wrongdoer.recourse (w : Wrongdoer) (intent hasLiabilityInsurance : Bool) : Bool := match w with
  | .stranger => true
  | _ => intent || hasLiabilityInsurance

/-- How much of the recovered money is the insurer's, in proportion to what each lost, and never above what he paid.
    [L:1980:50 art. 43] «podrá ejercitar los derechos y las acciones que por razón del siniestro correspondieran al asegurado frente las personas
    responsables, del mismo, hasta el límite de la indemnización.» «En caso de concurrencia de asegurador y asegurado frente a tercero
    responsable, el recobro obtenido se repartirá entre ambos en proporción a su respectivo interés.» -/
def insurersPart (recovered indemnity uncovered : NatCents) : NatCents := min indemnity (recovered * indemnity / (indemnity + uncovered))

/-- FINDING (on the reading that the *interés* of each is what the insurer paid and what stayed uncovered): the insured shares the loss of the
    recourse. Damage 100, paid 60: if only half of the 100 can be had from the wrongdoer, the insurer
    takes 30 and the insured 20 of his 40, although the same article forbids the insurer to use the claim to his harm. [L:1980:50 art. 43] «El
    asegurador no podrá ejercitar en perjuicio del asegurado los derechos en que se haya subrogado.» -/
theorem recovered_money_is_shared : insurersPart (euros 50) (euros 60) (euros 40) = euros 30 := by decide

/-! ## Excluded events; fire and theft -/

/-- War and extraordinary risks are out unless agreed. [L:1980:50 art. 44] «El asegurador no cubre los daños por hechos derivados de conflictos
    armados, haya precedido o no declaración oficial de guerra, ni los derivados de riesgos extraordinarios sobre las personas y los bienes,
    salvo pacto en contrario.» The public fund for extraordinary risks has rules of its own. -/
def coversWarOrCatastrophe (agreed : Bool) : Bool := agreed

/-- Origin of a fire or theft. -/
inductive Origin where
  | chance | malice_of_strangers
  | faultOfInsured (f : Fault)
  /-- Of a person who lives with the insured or depends on him, and for whom he answers under civil law. -/
  | faultOfHousehold (f : Fault)
  deriving DecidableEq, Repr

/-- Fire. [L:1980:50 art. 48] «El asegurador estará obligado a indemnizar los daños producidos por el incendio cuando éste se origine por caso
    fortuito, por malquerencia de extraños, por negligencia propia o de las personas de quienes se responda civilmente. El asegurador no estará
    obligado a indemnizar los daños provocados por el incendio cuando éste se origine por dolo o culpa grave del asegurado.» `none`: fire set with
    intent by one of the household, who is neither a stranger nor merely negligent nor the insured; the article is silent on him. -/
def Origin.fireCovered : Origin → Option Bool
  | .faultOfInsured f => some (!f.atLeastGross)
  | .faultOfHousehold .intent => none
  | _ => some true

/-- Theft, if nothing else was agreed. [L:1980:50 art. 52] «Primera. -Por negligencia grave del asegurado, del tomador del seguro o de las
    personas que de ellos dependan o con ellos convivan. Segunda.-Cuando el objeto asegurado sea sustraído fuera del lugar descrito en la póliza
    o con ocasión de su transporte, a no ser que una u otras circunstancias hubieran sido expresamente consentidas por el asegurador. Tercera.
    -Cuando la sustracción se produzca con ocasión de siniestros derivados de riesgos extraordinarios.» The article begins: «El asegurador, salvo
    pacto en contrario, no vendrá obligado» An agreement cannot cover the intent of the insured himself: [L:1980:50 art. 19] «salvo en el supuesto
    de que el siniestro haya sido causado por mala fe del asegurado» -/
def Origin.theftCovered (o : Origin) (outsideAgreedPlace placeConsented duringCatastrophe agreedOtherwise : Bool) : Bool :=
  decide (o ≠ .faultOfInsured .intent) && (agreedOtherwise || ((match o with
    | .faultOfInsured f | .faultOfHousehold f => !f.atLeastGross
    | _ => true) && (!outsideAgreedPlace || placeConsented) && !duringCatastrophe))

/-- The gross carelessness of one who lives in the house costs the cover for theft and not the cover for fire. -/
theorem household_counts_for_theft_only :
    (Origin.faultOfHousehold .gross).fireCovered = some true ∧ (Origin.faultOfHousehold .gross).theftCovered false false false false = false := by decide

/-- Things in a burnt house that an insurance of furniture covers. [L:1980:50 art. 46] «Salvo pacto expreso en contrario, no quedarán
    comprendidos en la cobertura del seguro los daños que cause el incendio en los valores mobiliarios públicos o privados, efectos de comercio,
    billetes de Banco, piedras y metales preciosos, objetos artísticos o cualesquiera otros objetos de valor que se hallaren en el objeto
    asegurado» -/
def furnitureCovers (valuable expresslyIncluded ordinaryUseInHousehold : Bool) : Bool := if valuable then expresslyIncluded else ordinaryUseInHousehold

/-- A thing taken elsewhere stays insured if the insurer was told in writing and did not object. [L:1980:50 art. 47] «a menos que su traslado o
    cambio le hubiere sido previamente comunicado por escrito y éste no hubiese manifestado en el plazo de quince días su disconformidad.» -/
def coveredAfterMove (toldInWritingBefore : Option Date) (objected : Option Date) : Bool := match toldInWritingBefore with
  | none => false
  | some t => match objected with
    | none => true
    | some o => decide (civilExpiry t (.days 15) < o)

/-- What fire insurance includes besides the burnt things. [L:1980:50 art. 49] «con exclusión de los gastos que ocasione la aplicación de tales
    medidas, salvo pacto en contrario.» «Los gastos que ocasione al asegurado el transporte de los efectos asegurados o cualesquiera otras
    medidas adoptadas con el fin de salvarlos del incendio.» «siempre que el asegurado acredite su preexistencia y salvo que el asegurador pruebe
    que fueron robados o hurtados.» -/
inductive FireItem where
  | directFire | damageByFighting | costOfFighting (agreed : Bool) | costOfSaving
  | missing (existenceProven provenStolen : Bool)
  deriving DecidableEq, Repr

def FireItem.paid : FireItem → Bool
  | .directFire | .damageByFighting | .costOfSaving => true
  | .costOfFighting a => a
  | .missing e s => e && !s

/-- Stolen thing: value when it was not found in the term of the policy. If it is found later, the insured chooses between the money and the
    thing.
    [L:1980:50 art. 51] «El valor del interés asegurado cuando el objeto asegurado, efectivamente sea sustraído y no fuera hallado en el plazo
    señalado en el contrato.»
    [L:1980:50 art. 53] «Si el objeto asegurado es recuperado transcurrido el plazo pactado, y una vez pagada la indemnización, el asegurado
    podrá retener la indemnización percibida abandonando al asegurador la propiedad del objeto asegurado, o readquirirlo, restituyendo, en este
    caso, la indemnización percibida» Before the term he must take it back, «a menos que en ella le hubiera reconocido expresamente la facultad
    de su abandono al asegurador.» -/
def insuredMayKeepMoney (foundAfterTerm abandonmentAgreed : Bool) : Bool := foundAfterTerm || abandonmentAgreed

/-! ## Transport, credit, lost profit, surety insurance -/

/-- Loss during the policy that shows later: last day to show. [L:1980:50 art. 57] «siempre dentro de los seis meses siguientes a la fecha de su
    expiración. El asegurador no responderá por el daño debido a la naturaleza intrínseca o vicios propios de las mercancías transportadas.» -/
def transportLossCovered (happened showed policyEnd : Date) (inherentVice : Bool) : Bool :=
  !inherentVice && decide (happened ≤ policyEnd) && decide (showed ≤ civilExpiry policyEnd (.months 6))

/-- Time of the cover if delivery comes within the term of the policy; a later delivery is not modelled. [L:1980:50 art. 58] «Salvo pacto expreso en contrario, se entenderá que la cobertura del seguro comienza desde que se
    entregan las mercancías al porteador para su transporte en el punto de partida del viaje asegurado, y terminará cuando se entreguen al
    destinatario en el punto de destino, siempre que la entrega se realice dentro del plazo previsto en la póliza.» -/
def inTransitCover (handedToCarrier delivered : Bool) : Bool := handedToCarrier && !delivered

/-- Value of goods lost altogether, if none was agreed: price where they were loaded with costs, or for goods for sale the value at the
    destination.
    [L:1980:50 art. 62] «En defecto de estimación, la indemnización cubrirá en caso de pérdida total, el precio que tuvieran las mercancías en el
    lugar y en el momento en que se cargaran y, además, todos los gastos realizados para entregarlas al transportista y el precio de seguro si
    recayera sobre el asegurado. No obstante lo dispuesto en el párrafo anterior, cuando el seguro cubre los riesgos de mercancías que se
    destinen a la venta, la indemnización se regulará por el valor que las mercancías tuvieran en el lugar de destino.» -/
def lostGoodsValue (forSale : Bool) (priceAtLoading costs premium valueAtDestination : NatCents) : NatCents :=
  if forSale then valueAtDestination else priceAtLoading + costs + premium

/-- Lost profit cannot be fixed beforehand if it is the only object. [L:1980:50 art. 67] «Si el contrato tuviera exclusivamente por objeto la
    pérdida de beneficios las partes no podrán predeterminar el importe de la indemnización.» If nothing is agreed it is made up of:
    [L:1980:50 art. 65] «La pérdida de beneficios que produzca el siniestro durante el período previsto en la póliza.» «Los gastos generales que
    continúan gravando al asegurado después de la producción del siniestro.» «Los gastos que sean consecuencia directa del siniestro asegurado.» -/
def lostProfitIndemnity (profit overheads directCosts : NatCents) : NatCents := profit + overheads + directCosts
def mayFixLostProfit (onlyObject : Bool) : Bool := !onlyObject

/-- Surety insurance: the insurer pays the insured and has everything back from the policyholder. [L:1980:50 art. 68] «Todo pago hecho por el
    asegurador deberá serle reembolsado por el tomador del seguro.» -/
def policyholderReimburses (paid : NatCents) : NatCents := paid

/-- When a debtor counts as finally insolvent for credit insurance.
    [L:1980:50 art. 70] «Primero.–Cuando haya sido declarado en quiebra mediante resolución judicial firme. Segundo.–Cuando haya sido aprobado
    judicialmente un convenio en el que se establezca una quita del importe. Tercero.–Cuando se haya despachado mandamiento de ejecución o
    apremio, sin que del embargo resulten bienes libres bastantes para el pago. Cuarto.–Cuando el asegurado y el asegurador, de común acuerdo,
    consideren que el crédito resulta incobrable.» -/
inductive InsolvencySign where
  | declaredBankrupt (final : Bool) | arrangementWithReduction | seizureWithoutGoods | agreedUncollectable | merelyLate
  deriving DecidableEq, Repr

def InsolvencySign.isFinal : InsolvencySign → Bool
  | .declaredBankrupt f => f
  | .merelyLate => false
  | _ => true

/-- Payment on account from the day after six months. [L:1980:50 art. 70] «No obstante cuanto antecede, transcurridos seis meses desde el aviso del asegurado al asegurador
    del impago del crédito, éste abonará a aquél el cincuenta por ciento de la cobertura pactada, con carácter provisional y a cuenta de ulterior
    liquidación definitiva.» -/
def creditAdvance (told today : Date) (cover : NatCents) : NatCents := if civilExpiry told (.months 6) < today then cover / 2 else 0

/-- Lowest share of the final loss that the contract can give, in per cent. [L:1980:50 art. 71] «Dicho porcentaje no podrá comprender los
    beneficios del asegurado, ni ser inferior al cincuenta por ciento de la pérdida final.» -/
def creditPercentOk (percent : Nat) : Bool := decide (50 ≤ percent)

/-! ## Liability insurance -/

/-- Limits in time that a policy may set.
    [L:1980:50 art. 73] «que circunscriban la cobertura de la aseguradora a los supuestos en que la reclamación del perjudicado haya tenido lugar
    dentro de un período de tiempo, no inferior a un año, desde la terminación de la última de las prórrogas del contrato o, en su defecto, de su
    período de duración.» «que circunscriban la cobertura del asegurador a los supuestos en que la reclamación del perjudicado tenga lugar
    durante el período de vigencia de la póliza siempre que, en este caso, tal cobertura se extienda a los supuestos en los que el nacimiento de
    la obligación de indemnizar a cargo del asegurado haya podido tener lugar con anterioridad, al menos, de un año desde el comienzo de efectos
    del contrato» -/
inductive TimeClause where
  | none
  /-- Claims up to `months` after the end of the contract. -/
  | claimAfterEnd (months : Nat)
  /-- Claims during the policy, for acts up to `months` before its start. -/
  | claimDuringPolicy (monthsBack : Nat)
  deriving DecidableEq, Repr

/-- A clause of either kind stands only if it goes far enough and was highlighted and accepted in writing like every limiting clause. -/
def TimeClause.stands (t : TimeClause) (highlightedAndAccepted : Bool) : Bool := match t with
  | .none => true
  | .claimAfterEnd m => decide (12 ≤ m) && highlightedAndAccepted
  | .claimDuringPolicy m => decide (12 ≤ m) && highlightedAndAccepted

structure LiabilityPolicy where
  start : Date
  finish : Date
  clause : TimeClause
  accepted : Bool
  deriving DecidableEq, Repr

/-- Whether an act of day `act`, claimed on day `claim`, is within the time of the policy. Readings adopted: a clause that does not stand is left
    out of account, and a policy without a clause covers the acts of its own time whenever they are claimed.
    The days back are counted from the act forward. -/
def LiabilityPolicy.inTime (p : LiabilityPolicy) (act claim : Date) : Bool :=
  let during := decide (p.start ≤ act) && decide (act ≤ p.finish)
  if p.clause.stands p.accepted then match p.clause with
    | .none => during
    | .claimAfterEnd m => during && decide (claim ≤ civilExpiry p.finish (.months m))
    | .claimDuringPolicy m => decide (p.start ≤ civilExpiry act (.months m)) && decide (act ≤ p.finish) && decide (p.start ≤ claim) && decide (claim ≤ p.finish)
  else during

/-- FINDING: a gap is possible with two lawful policies. The first covers claims made while it runs, the second, of another insurer that begins
    the next day, covers acts during its own time with claims up to a year after. An act of the first year claimed in the second is covered by
    neither. [L:1980:50 art. 73] «durante el período de vigencia de la póliza» -/
theorem gap_between_policies :
    (LiabilityPolicy.mk ⟨2024, 1, 1⟩ ⟨2024, 12, 31⟩ (.claimDuringPolicy 12) true).inTime ⟨2024, 6, 1⟩ ⟨2025, 3, 1⟩ = false ∧
    (LiabilityPolicy.mk ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ (.claimAfterEnd 12) true).inTime ⟨2024, 6, 1⟩ ⟨2025, 3, 1⟩ = false := by decide

/-- What the insurer can hold against the injured person. -/
inductive Objection where
  /-- That the insurer has against the insured, his intent among them. The article does not say whether a limit of the cover itself, such as the
      sum insured, is one. -/
  | againstInsured
  | exclusiveFaultOfVictim
  | personalAgainstVictim
  deriving DecidableEq, Repr

/-- [L:1980:50 art. 76] «El perjudicado o sus herederos tendrán acción directa contra el asegurador para exigirle el cumplimiento de la
    obligación de indemnizar, sin perjuicio del derecho del asegurador a repetir contra el asegurado, en el caso de que sea debido a conducta
    dolosa de éste, el daño o perjuicio causado a tercero. La acción directa es inmune a las excepciones que puedan corresponder al asegurador
    contra el asegurado. El asegurador puede, no obstante, oponer la culpa exclusiva del perjudicado y las excepciones personales que tenga
    contra éste.» -/
def Objection.works : Objection → Bool
  | .againstInsured => false
  | _ => true

/-- An insured who did harm with intent leaves the victim his claim on the insurer, and the insurer his recourse. The insured himself could claim
    nothing. -/
theorem intent_does_not_hurt_the_victim : Objection.againstInsured.works = false := rfl

/-- Who leads the defence. `conflict`: the claimant is insured with the same insurer, or another conflict of interests. The costs of another
    lawyer are paid up to the limit in the policy.
    [L:1980:50 art. 74] «Salvo pacto en contrario, el asegurador asumirá la dirección jurídica frente a la reclamación del perjudicado, y serán
    de su cuenta los gastos de defensa que se ocasionen.» «El asegurado podrá optar entre el mantenimiento de la dirección jurídica por el
    asegurador o confiar su propia defensa a otra persona. En este último caso, el asegurador quedará obligado a abonar los gastos de tal
    dirección jurídica hasta el límite pactado en la póliza.» -/
def insuredMayChooseLawyer (conflict : Bool) : Bool := conflict

/-- Reinsurance does not touch the insured. [L:1980:50 art. 77] «no afectará al asegurado, que podrá, en todo caso, exigir la totalidad de la
    indemnización a dicho asegurador»
    [L:1980:50 art. 78] «El asegurado no podrá exigir directamente del reasegurador indemnización ni prestación alguna.» -/
def claimAgainstReinsurer (_ : NatCents) : NatCents := 0

end SpanishLaw.Civil.DamageInsurance
