import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Costs of civil proceedings

Who pays the costs (*costas*) at first instance, after admission or withdrawal, on appeal and in cassation, how much of the lawyers' fees, and what the
refusal to negotiate changes. Fees of optional lawyers are in `CivilProcedure`, legal aid in `LegalAid`.

COVERS L:2000:1 394-398
COVERS L:2000:1 245
LEFT OUT L:2000:1 20: waiver of the claim (*renuncia*)
LEFT OUT L:2000:1 245: other challenges to the assessment of costs
LEFT OUT L:2000:1 394: costs when a party has legal aid; other ceiling in complex cases without a value
-/

namespace SpanishLaw.Public.LitigationCosts

open SpanishLaw.Core

inductive Bearer where
  | claimant
  | defendant
  /-- Each party its own and half of the common ones. -/
  | eachItsOwn
  deriving DecidableEq, Repr

/-- Result on the claims as a whole. -/
inductive Success where
  | allGranted
  | partly
  | allRejected
  deriving DecidableEq, Repr

/-- Conduct as to an adequate means of settling the dispute. -/
structure Conduct where
  /-- Without just cause, a means that was compulsory or ordered in the proceedings. -/
  claimantRefused : Bool
  defendantRefused : Bool
  /-- Asked by the other side to negotiate before the claim, with or without a cause. -/
  claimantRefusedRequest : Bool
  defendantRefusedRequest : Bool
  /-- The party that asked abuses the public service of justice; it loses the exemption of number 4. -/
  requesterAbuses : Bool
  deriving DecidableEq, Repr

/-- Ruling when one side has lost all.
    [L:2000:1 art. 394] «las costas de la primera instancia se impondrán a la parte que haya visto rechazadas todas sus pretensiones, salvo que el tribunal aprecie, y
    así lo razone, que el caso presentaba serias dudas de hecho o de derecho»
    «No obstante, cuando la participación en un medio de solución de conflictos sea legalmente preceptiva» «no habrá pronunciamiento de costas a favor de aquella
    parte que hubiere rehusado expresamente o por actos concluyentes, y sin justa causa, participar en un medio adecuado de solución de controversias
    al que hubiese sido efectivamente convocado»
    «Si la parte requerida para iniciar una actividad negociadora previa tendente a evitar el proceso judicial hubiese rehusado intervenir en la misma, la parte
    requirente quedará exenta de la condena en costas, salvo que se aprecie un abuso del servicio público de Justicia.» -/
def totalLoss (claimantLost : Bool) (seriousDoubts : Finding) (c : Conduct) : Option Bearer :=
  if claimantLost then
    if c.defendantRefused || (c.defendantRefusedRequest && !c.requesterAbuses) then some .eachItsOwn
    else seriousDoubts.decide .eachItsOwn .claimant
  else
    if c.claimantRefused || (c.claimantRefusedRequest && !c.requesterAbuses) then some .eachItsOwn else seriousDoubts.decide .eachItsOwn .defendant

/-- Ruling when the claims are granted in part. Possible bearers: the court may charge one side for recklessness (*temeridad*) or for its refusal.
    [L:2000:1 art. 394] «Si fuere parcial la estimación o desestimación de las pretensiones, cada parte abonará las costas causadas a su instancia y las comunes por
    mitad, a no ser que hubiere méritos para imponerlas a una de ellas por haber litigado con temeridad.» «No obstante, si alguna de las partes no hubiere
    acudido, sin causa que lo justifique, a un medio adecuado de solución de controversias» «se le podrá condenar al pago de las costas, en decisión debidamente
    motivada, aun cuando la estimación de la demanda sea parcial»
    Who had asked the other side in vain to negotiate is exempt here too: number 4 of the article does not distinguish. -/
def partialMay (claimantReckless defendantReckless : Bool) (c : Conduct) : Bearer → Bool
  | .eachItsOwn => true
  | .claimant => (claimantReckless || c.claimantRefused) && !(c.defendantRefusedRequest && !c.requesterAbuses)
  | .defendant => (defendantReckless || c.defendantRefused) && !(c.claimantRefusedRequest && !c.requesterAbuses)

/-- The exemption of the claimant who asked for negotiations covers partial success. -/
theorem requester_is_safe_in_part (r s : Bool) (c : Conduct) (h : c.defendantRefusedRequest = true) (a : c.requesterAbuses = false) :
    partialMay r s c .claimant = false := by simp [partialMay, h, a]

/-- Who refuses to negotiate gets no costs even if he wins all, whatever the court finds. -/
theorem refusal_forfeits_costs (d : Finding) (c : Conduct) (h : c.defendantRefused = true) : totalLoss true d c = some .eachItsOwn := by
  simp [totalLoss, h]

/-- A claimant who asked in vain for negotiations before the claim risks no costs, unless he abuses the courts. -/
theorem requester_is_safe (d : Finding) (c : Conduct) (h : c.defendantRefusedRequest = true) (a : c.requesterAbuses = false) :
    totalLoss true d c = some .eachItsOwn := by simp [totalLoss, h, a]

/-! ## Ceiling on lawyers' fees -/

/-- [L:2000:1 art. 394] «las pretensiones inestimables se valorarán en 24.000 euros, salvo que, en razón de la complejidad del asunto, el tribunal disponga otra
    cosa» -/
def valueForCosts : Option NatCents → NatCents
  | some v => v
  | none => euros 24000

/-- For costs imposed on the loser of all. Most that he pays for the lawyers and other professionals without a tariff of all winners; `none` is no ceiling. The *procurador*, who has a tariff,
    stays outside, and so does the value added tax. [L:2000:1 art. 243] «No se computará el importe de dicho impuesto a los efectos del apartado 3 del artículo
    394.»
    [L:2000:1 art. 394] «una cantidad total que no exceda de la tercera parte de la cuantía del proceso, por cada uno de los litigantes que hubieren obtenido tal
    pronunciamiento» «No se aplicará lo dispuesto en el párrafo anterior cuando el tribunal declare la temeridad del litigante condenado en costas.» -/
def feeCeiling (value : Option NatCents) (winners : Nat) (reckless : Bool) : Option NatCents :=
  if reckless then none else some (winners * (valueForCosts value / 3))

def feesDue (value : Option NatCents) (winners : Nat) (reckless : Bool) (bills : NatCents) : NatCents :=
  match feeCeiling value winners reckless with
  | some c => min bills c
  | none => bills

theorem fees_never_above_bills (v : Option NatCents) (n : Nat) (r : Bool) (b : NatCents) : feesDue v n r b ≤ b := by
  unfold feesDue; cases feeCeiling v n r <;> simp [Nat.min_le_left]

/-- Against one winner the fees stay below a third of the value. -/
theorem one_winner_a_third (v b : NatCents) : 3 * feesDue (some v) 1 false b ≤ v := by
  have h : feesDue (some v) 1 false b ≤ v / 3 := by simp [feesDue, feeCeiling, valueForCosts, Nat.min_le_right]
  have := Nat.div_mul_le_self v 3
  have k := Nat.mul_le_mul_left 3 h
  rw [Nat.mul_comm (v / 3)] at this
  exact Nat.le_trans k this

/-- FINDING: the ceiling grows with the number of winners. Against four defendants who win, the fees alone can exceed all that was in dispute: with 30 000 euros in
    dispute, 40 000 euros. -/
theorem four_winners_above_value : feesDue (some (euros 30000)) 4 false (euros 50000) = euros 40000 ∧ euros 30000 < euros 40000 := by decide

/-- A claim without a value: at most 8 000 euros. -/
theorem no_value_example : feesDue none 1 false (euros 12000) = euros 8000 := by decide

/-! ## Admission and withdrawal -/

/-- What the defendant did before the claim was filed, and when he admitted it (*allanamiento*). -/
structure Admission where
  beforeAnswer : Bool
  /-- Demand for performance, provable and with reasons, before the claim. -/
  formallyDemanded : Bool
  refusedOfferOrNegotiation : Bool
  /-- Did not attend compulsory or ordered negotiations, without justification. -/
  absentFromCompulsory : Bool
  otherBadFaithOrAbuse : Finding
  exceptionalCircumstances : Finding
  deriving DecidableEq, Repr

/-- Whether the defendant who admits the claim pays the costs.
    [L:2000:1 art. 395] «Si el demandado se allanare a la demanda antes de contestarla, no procederá la imposición de costas salvo que el tribunal, razonándolo
    debidamente, aprecie mala fe en su conducta o abuso del servicio público de Justicia.» «Se entenderá que existe mala fe a estos efectos cuando, antes de
    presentada la demanda, se hubiese requerido al demandado para el cumplimiento de la obligación de forma fehaciente y justificada, o cuando hubiese
    rechazado el acuerdo ofrecido o la participación en un medio adecuado de solución de controversias.» «Si el allanamiento se produjere tras la
    contestación a la demanda, se aplicará el apartado 1 del artículo anterior.» «se le condenará en costas, salvo que el tribunal, en decisión debidamente
    motivada, aprecie circunstancias excepcionales para no imponérselas» -/
def admissionCosts (seriousDoubts : Finding) (c : Conduct) (a : Admission) : Option Bool :=
  if a.absentFromCompulsory then a.exceptionalCircumstances.decide false true
  else if !a.beforeAnswer then (totalLoss false seriousDoubts c).map (· == .defendant)
  else if a.formallyDemanded || a.refusedOfferOrNegotiation then some true
  else a.otherBadFaithOrAbuse.decide true false

/-- A provable demand before the claim is worth the costs: after it the debtor pays them even if he admits the claim at once. -/
theorem demand_secures_costs (s : Finding) (c : Conduct) (a : Admission) (h : a.formallyDemanded = true) (b : a.beforeAnswer = true)
    (n : a.absentFromCompulsory = false) : admissionCosts s c a = some true := by simp [admissionCosts, h, b, n]

/-- After the answer the whole rule on total loss holds: a claimant who had refused compulsory negotiations gets no costs. -/
theorem late_admission_and_refusal :
    admissionCosts .denied ⟨true, false, false, false, false⟩ ⟨false, true, false, false, .denied, .denied⟩ = some false ∧
    admissionCosts .denied ⟨false, false, false, false, false⟩ ⟨false, true, false, false, .denied, .denied⟩ = some true := by decide

/-- How a withdrawal came about. -/
inductive Withdrawal where
  /-- Before the defendant was summoned, or while he was in default. -/
  | consentNotNeeded
  /-- Reading: silence for ten days counts as consent here, since art. 20 treats both alike. -/
  | consentedOrNotOpposed
  /-- The defendant opposed and the court let the claimant withdraw; the act does not say who pays. -/
  | allowedAgainstOpposition
  deriving DecidableEq, Repr

/-- [L:2000:1 art. 396] «Si el proceso terminara por desistimiento del actor, que no haya de ser consentido por el demandado, aquél será condenado a todas las costas.» «Si
    el desistimiento que pusiere fin al proceso fuere consentido por el demandado o demandados, no se condenará en costas a ninguno de los litigantes.»
    [L:2000:1 art. 20] «El demandante podrá desistir unilateralmente del juicio antes de que el demandado sea emplazado para contestar a la demanda o citado para
    juicio.» «Si el demandado prestare su conformidad al desistimiento o no se opusiere a él dentro del plazo expresado en el párrafo anterior» «Si el
    demandado se opusiera al desistimiento, el Juez resolverá lo que estime oportuno.» -/
def withdrawalCosts : Withdrawal → Option Bearer
  | .consentNotNeeded => some .claimant
  | .consentedOrNotOpposed => some .eachItsOwn
  | .allowedAgainstOpposition => none

/-! ## A proposal that would have saved the proceedings -/

/-- Proposal made in an adequate means of settlement before or during the proceedings. -/
structure Proposal where
  /-- By the party now condemned in costs; `false`: by the neutral third person. -/
  byCondemnedParty : Bool
  notAccepted : Bool
  /-- Asked of the winner only for a proposal of the third person. -/
  refusedWithoutJustification : Bool
  allDocumentsJoined : Bool
  decisionCoincides : Finding
  deriving DecidableEq, Repr

/-- Whether the party condemned may get the costs lifted or reduced, within the ten days to contest their assessment. How much is left to the court.
    [L:2000:1 art. 245] «la parte condenada al pago de las costas podrá solicitar la exoneración de su pago o la moderación de su cuantía cuando hubiera formulado una propuesta a la parte
    contraria en cualquiera de los medios adecuados de solución de controversias al que hubieran acudido, la misma no hubiera sido aceptada por la parte requerida y la
    resolución judicial que ponga término al procedimiento sea sustancialmente coincidente con el contenido de dicha propuesta» «Las mismas consecuencias tendrá el rechazo
    injustificado de la propuesta que hubiese formulado el tercero neutral» «De no acompañarse dicha documentación, el Letrado de la Administración de Justicia, mediante decreto,
    inadmitirá a trámite la solicitud.» «en este momento procesal y a estos efectos, estará dispensada de confidencialidad» -/
def reliefFromCosts (q : Proposal) : Option Bool :=
  if !q.allDocumentsJoined || !q.notAccepted || (!q.byCondemnedParty && !q.refusedWithoutJustification) then some false
  else q.decisionCoincides.decide true false

/-- Who offered 8 000 euros and is condemned to pay just that may ask to be freed of the costs, although he lost. -/
theorem good_offer_saves_costs : reliefFromCosts ⟨true, true, false, true, .established⟩ = some true := by decide

/-! ## Appeal and cassation -/

/-- Costs of the appeal itself follow the rules of first instance, with the appellant in the place of the claimant.
    [L:2000:1 art. 398] «En los casos de un recurso de apelación, en cuanto a las costas del recurso, se aplicará lo dispuesto en el artículo 394.»
    [L:2000:1 art. 397] «Lo dispuesto en el artículo 394 será de aplicación para resolver en segunda instancia el recurso de apelación en que se impugne la condena o la
    falta de condena en las costas de la primera instancia.»
    Cassation has its own rule. [L:2000:1 art. 398] «La desestimación total del recurso de casación llevará aparejada la imposición de costas a la parte recurrente,
    salvo que la Sala aprecie circunstancias especiales que justifiquen otro pronunciamiento.» «Si el recurso de casación fuere estimado total o
    parcialmente, no se impondrán las costas a ninguna de las partes.» -/
def cassationCosts (s : Success) (specialCircumstances : Finding) : Option Bearer :=
  match s with
  | .allRejected => specialCircumstances.decide .eachItsOwn .claimant
  | .partly | .allGranted => some .eachItsOwn

/-- In cassation the respondent never pays. -/
theorem respondent_never_pays_in_cassation (s : Success) (f : Finding) : cassationCosts s f ≠ some .defendant := by
  cases s <;> cases f <;> simp [cassationCosts, Finding.decide]

/-- The public prosecutor never does. [L:2000:1 art. 394] «En ningún caso se impondrán las costas al Ministerio Fiscal en los procesos en que intervenga como parte.» -/
def costsOn (isProsecutor : Bool) (ruling : Bearer) : Bearer := if isProsecutor then .eachItsOwn else ruling

end SpanishLaw.Public.LitigationCosts
