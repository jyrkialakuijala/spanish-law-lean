import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Business.StructuralChanges
import SpanishLaw.Business.Meetings

/-!
# Structural changes, step by step: plan, reports, publication, notice of the meeting, resolution, deed, creditors

The papers and days on the way to a transformation, merger, split or global transfer. Majorities, exit of members, joint liability and the simplified absorptions are in `Business/StructuralChanges`.

COVERS RDL:2023:5 3-10, 13, 15, 20-23, 26-32, 34, 38-40, 42, 45-48, 50, 51, 57, 62, 64, 65, 67, 69, 71, 73-78
LEFT OUT RDL:2023:5 41, 43, 44: expert and balance sheet of a merger (`Business/StructuralChanges`)
LEFT OUT RDL:2023:5 32: debts of members before the change (`Business/StructuralChanges`)
LEFT OUT RDL:2023:5 38: the sector laws themselves
LEFT OUT RDL:2023:5 42: what the reports of directors and experts add after a purchase on credit (`StructuralChanges.mergerExpert` for the need of the expert)
LEFT OUT RDL:2023:5 80-126: further papers of the operations across the border
-/

namespace SpanishLaw.Business.StructuralChangeProcedure

open SpanishLaw.Core SpanishLaw.Business.Companies SpanishLaw.Business.StructuralChanges

/-! ## Who can, and under which law -/

inductive Condition where
  | ordinary
  /-- Being wound up outside insolvency. -/
  | liquidation (distributionBegun : Bool)
  /-- In insolvency proceedings or under a restructuring or continuation plan. -/
  | insolvencyOrPlan
  /-- Being wound up in insolvency proceedings. -/
  | insolvencyLiquidation
  /-- Under the resolution tools for banks. -/
  | bankResolution
  deriving DecidableEq, Repr

/-- Whether the operation is open to the company; `none` where the decree-law does not apply. [RDL:2023:5 art. 3] «Las sociedades en liquidación podrán realizar una modificación estructural siempre que no haya comenzado la distribución de su patrimonio entre los socios.» «Las sociedades que se encuentren en concurso de acreedores o sometidas a un plan de reestructuración o, en su caso, a un plan de continuación, podrán proceder a una transformación, fusión, escisión o cesión global.»
    «No podrán proceder a una transformación transfronteriza sociedades que se encuentren en liquidación concursal.» «Este real decreto-ley no se aplica a las sociedades objeto de los instrumentos, competencias y mecanismos de resolución previstos en el título IV de la Directiva 2014/59 UE.» -/
def openTo (c : Condition) (o : Operation) (crossBorder : Bool) : Option Bool :=
  match c with
  | .ordinary | .insolvencyOrPlan => some true
  | .liquidation begun => some (!begun)
  | .insolvencyLiquidation => some !(decide (o = .transformation) && crossBorder)
  | .bankResolution => none

/-- Whether vote, rights of members and protection of creditors follow the insolvency act instead of the rules below. [RDL:2023:5 art. 3] «La formación de la voluntad social, los derechos de los socios y la protección de los acreedores se ajustarán a lo previsto en el Real Decreto Legislativo 1/2020» -/
def insolvencyActGoverns : Condition → Bool
  | .insolvencyOrPlan | .insolvencyLiquidation => true
  | _ => false

/-! ## The plan -/

/-- Items of the plan. The first seven belong to every operation. -/
inductive PlanItem where
  /-- [RDL:2023:5 art. 4] «1.º La forma jurídica, razón social y domicilio social de la sociedad o sociedades participantes y, en su caso, los mismos datos respecto de la sociedad resultante.» -/
  | companies
  /-- [RDL:2023:5 art. 4] «2.º La modificación y el calendario indicativo propuestos de realización de la operación.» -/
  | changeAndCalendar
  /-- [RDL:2023:5 art. 4] «3.º Los derechos que vayan a conferirse por la sociedad resultante a los socios que gocen de derechos especiales o a los tenedores de valores o títulos que no sean acciones, participaciones o, en su caso, cuotas, o las medidas propuestas que les afecten.» -/
  | specialRights
  /-- [RDL:2023:5 art. 4] «4.º Las implicaciones de la operación para los acreedores y, en su caso, toda garantía personal o real que se les ofrezca.» -/
  | creditors
  /-- [RDL:2023:5 art. 4] «5.º Toda ventaja especial otorgada a los miembros de los órganos de administración, dirección, supervisión o control de la sociedad o sociedades que realicen o participen en la modificación estructural.» -/
  | advantagesOfManagers
  /-- [RDL:2023:5 art. 4] «6.º Los detalles de la oferta de compensación en efectivo a los socios que dispongan del derecho a enajenar sus acciones, participaciones o, en su caso, cuotas.» -/
  | cashOffer
  /-- [RDL:2023:5 art. 4] «7.º Las consecuencias probables de la operación para el empleo.» -/
  | employment
  /-- [RDL:2023:5 art. 20] «1.º Los datos identificadores de la inscripción de la sociedad en el Registro Mercantil.»
      [RDL:2023:5 art. 40] «1.º Los datos identificadores de la inscripción de las sociedades participantes en el Registro Mercantil.» -/
  | registration
  /-- [RDL:2023:5 art. 20] «2.º El proyecto de escritura social o estatutos de la sociedad que resulte de la transformación, así como, otros pactos sociales que vayan a constar en documento público.»
      [RDL:2023:5 art. 40] «2.º Los de la sociedad resultante de la fusión o, en su caso, el proyecto de escritura y estatutos de la sociedad de nueva creación.» -/
  | newStatutes
  /-- [RDL:2023:5 art. 40] «3.º El tipo de canje de las acciones, participaciones o cuotas, la compensación complementaria en dinero si se hubiera previsto y, en su caso, el procedimiento de canje.» -/
  | exchangeRatio
  /-- [RDL:2023:5 art. 40] «4.º La incidencia que la fusión haya de tener sobre las aportaciones de industria o en las prestaciones accesorias en las sociedades que se extinguen y las compensaciones que vayan a otorgarse, en su caso, a los socios afectados en la sociedad resultante.» -/
  | workAndAccessoryDuties
  /-- [RDL:2023:5 art. 40] «5.º La fecha a partir de la cual los titulares de las nuevas acciones, participaciones o cuotas tendrán derecho a participar en las ganancias sociales y cualesquiera peculiaridades relativas a este derecho.» -/
  | profitsFrom
  /-- [RDL:2023:5 art. 40] «6.º La fecha a partir de la cual la fusión tendrá efectos contables.»
      [RDL:2023:5 art. 74] «2.º La fecha a partir de la cual la cesión tendrá efectos contables.» -/
  | accountingDate
  /-- [RDL:2023:5 art. 40] «7.º La información sobre la valoración del activo y pasivo del patrimonio de cada sociedad que se transmita a la sociedad resultante.»
      [RDL:2023:5 art. 74] «3.º La información sobre la valoración del activo y pasivo del patrimonio, la designación y, en su caso, el reparto preciso de los elementos del activo y del pasivo que han de transmitirse a cada cesionario.» -/
  | valuation
  /-- [RDL:2023:5 art. 40] «8.º Las fechas de las cuentas de las sociedades que se fusionan utilizadas para establecer las condiciones en que se realiza la fusión.» -/
  | accountsUsed
  /-- Certificates that taxes and social security are paid. [RDL:2023:5 art. 40] «9.º La acreditación de encontrarse al corriente en el cumplimiento de las obligaciones tributarias y frente a la Seguridad Social, mediante la aportación de los correspondientes certificados, válidos y emitidos por el órgano competente.» In a transformation they go with the plan (art. 20.3). -/
  | taxAndSocialSecurity
  /-- [RDL:2023:5 art. 64] «1.º En su caso, la atribución a los socios de la sociedad escindida de acciones, participaciones o cuotas en las sociedades beneficiarias, en la sociedad escindida, o en ambas, y el criterio en el que se base dicha atribución.» -/
  | allotmentOfShares
  /-- [RDL:2023:5 art. 64] «2.º La descripción precisa del patrimonio activo y pasivo de la sociedad escindida y una declaración sobre el modo en que tal patrimonio se repartirá entre las sociedades beneficiarias o seguirá en poder de la sociedad escindida en caso de escisión parcial o de escisión por segregación, incluidas las disposiciones relativas al tratamiento del patrimonio activo o pasivo no atribuidos expresamente en el proyecto» -/
  | divisionOfAssets
  /-- [RDL:2023:5 art. 74] «1.º Los datos de identificación del cesionario o cesionarios.» -/
  | acquirers
  /-- [RDL:2023:5 art. 74] «4.º La contraprestación que hayan de recibir la sociedad o los socios. Cuando la contraprestación se atribuya a los socios, se especificará el criterio en que se funde el reparto.» -/
  | priceOfTransfer
  /-- Merger after a purchase on credit. [RDL:2023:5 art. 42] «1.º El proyecto de fusión deberá indicar los recursos y los plazos previstos para la satisfacción por la sociedad resultante de las deudas contraídas para la adquisición del control o de los activos.» -/
  | repaymentOfPurchaseDebt
  deriving DecidableEq, Repr

def commonItems : List PlanItem := [.companies, .changeAndCalendar, .specialRights, .creditors, .advantagesOfManagers, .cashOffer, .employment]
def mergerItems : List PlanItem := [.registration, .newStatutes, .exchangeRatio, .workAndAccessoryDuties, .profitsFrom, .accountingDate, .valuation, .accountsUsed, .taxAndSocialSecurity]

/-- [RDL:2023:5 art. 4] «El proyecto contendrá además las menciones que para cada tipo de modificación estructural se establecen en este real decreto-ley.»
    [RDL:2023:5 art. 64] «En el proyecto de escisión, además de las menciones enumeradas para el proyecto de fusión interna, se incluirán» the allotment, the division and the certificates.
    The allotment to members is asked only «En su caso»: in a segregation the shares go to the company itself, [RDL:2023:5 art. 61] «recibiendo a cambio la sociedad segregada acciones, participaciones o cuotas de las sociedades beneficiarias».
    Whether the rule on purchases on credit, written for mergers, reaches a split through art. 63 is not decided here. For the absorption of a wholly owned company see `neededForWhollyOwned`. -/
def requiredItems (o : Operation) (boughtOnCredit : Bool) : List PlanItem :=
  commonItems ++ match o with
    | .transformation => [.registration, .newStatutes, .taxAndSocialSecurity]
    | .merger => mergerItems ++ if boughtOnCredit then [.repaymentOfPurchaseDebt] else []
    | .totalSplit | .partialSplit => mergerItems ++ [.allotmentOfShares, .divisionOfAssets]
    | .segregation => mergerItems ++ [.divisionOfAssets]
    | .globalTransfer => [.acquirers, .accountingDate, .valuation, .priceOfTransfer, .taxAndSocialSecurity]

/-- Items that the plan can leave out when the absorbing company holds all of the absorbed one. [RDL:2023:5 art. 53] «La inclusión en el proyecto de fusión de las menciones relativas al tipo de canje de las acciones o participaciones, a las modalidades de entrega de las acciones o participaciones de la sociedad resultante a los socios de la sociedad o sociedades absorbidas, a la fecha de participación en las ganancias sociales de la sociedad resultante o a cualesquiera peculiaridades relativas a este derecho o a la información sobre la valoración del activo y pasivo del patrimonio de cada sociedad que se transmite a la sociedad resultante o a las fechas de las cuentas de las sociedades que se fusionan.»
    If it holds the company only through others the report of the experts is still needed. -/
def neededForWhollyOwned : List PlanItem :=
  (requiredItems .merger false).filter fun i => !decide (i ∈ [PlanItem.exchangeRatio, .profitsFrom, .valuation, .accountsUsed])

/-- Even there creditors, jobs and certificates stay in the plan. -/
theorem wholly_owned_plan : neededForWhollyOwned.length = 12 ∧ PlanItem.creditors ∈ neededForWhollyOwned ∧ PlanItem.employment ∈ neededForWhollyOwned ∧ PlanItem.taxAndSocialSecurity ∈ neededForWhollyOwned := by decide

/-- Whether the plan must set out securities for the creditors. Nobody is bound to offer any: the plan names those that are offered, [RDL:2023:5 art. 4] «en su caso, toda garantía personal o real que se les ofrezca», and a creditor may object to [RDL:2023:5 art. 13] «las garantías ofrecidas o con la falta de ellas».
    [RDL:2023:5 art. 20] «En las transformaciones internas no será necesario que el proyecto contenga ofrecimiento de garantías a los acreedores.» -/
def securitiesInPlan (o : Operation) (crossBorder offered : Bool) : Bool := offered && (decide (o ≠ .transformation) || crossBorder)

/-- A plan that offers nothing to the creditors is no defective plan, whatever the operation. -/
theorem no_duty_to_offer_securities (o : Operation) (c : Bool) : securitiesInPlan o c false = false := rfl

/-- The effect on jobs and the certificates of taxes and contributions belong to every plan. -/
theorem employment_and_certificates_always (o : Operation) (c : Bool) : PlanItem.employment ∈ requiredItems o c ∧ PlanItem.taxAndSocialSecurity ∈ requiredItems o c := by
  cases o <;> cases c <;> decide

/-- What a merger plan must say, a split plan must say too. -/
theorem split_plan_contains_merger_plan (i : PlanItem) (h : i ∈ requiredItems .merger false) : i ∈ requiredItems .totalSplit false := by
  simp only [requiredItems, List.mem_append, Bool.false_eq_true, ↓reduceIte, List.append_nil] at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Who signs a merger plan, and what they may do after it. [RDL:2023:5 art. 39] «Los administradores de cada una de las sociedades que participen en la fusión habrán de redactar y suscribir un proyecto común de fusión. Si falta la firma de alguno de ellos, se señalará al final del proyecto, con indicación de la causa.» -/
def planSigned (allSigned missingNotedWithCause : Bool) : Bool := allSigned || missingNotedWithCause

/-- [RDL:2023:5 art. 39] «los administradores de las sociedades que se fusionen se abstendrán de realizar cualquier clase de acto o de concluir cualquier contrato que pudiera comprometer la aprobación del proyecto o modificar sustancialmente la relación de canje de las acciones, participaciones o cuotas» -/
def actAllowedAfterSigning (endangersApproval changesRatioSubstantially : Finding) : Option Bool :=
  if endangersApproval = .established ∨ changesRatioSubstantially = .established then some false
  else if endangersApproval = .denied ∧ changesRatioSubstantially = .denied then some true else none

/-- Whether the balance sheet of a transformation is fresh enough. [RDL:2023:5 art. 20] «El balance de la sociedad a transformar, que deberá estar cerrado dentro de los seis meses anteriores a la fecha prevista para la reunión, junto con un informe sobre las modificaciones patrimoniales significativas que hayan podido tener lugar con posterioridad al mismo.» The auditor reports on it «cuando la sociedad que se transforme esté obligada a someter sus cuentas a auditoría». -/
def transformationBalanceFresh (closed meeting : Date) : Bool := decide (closed ≤ meeting) && decide (meeting ≤ civilExpiry closed (.months 6))

/-- The six months of a merger run back from the plan, which itself lives for six months; those of a transformation run back from the meeting. The accounts of 2025 can carry a merger approved in December 2026 but no transformation resolved in July. -/
theorem merger_balance_may_be_older :
    yearlyBalanceServes ⟨2025, 12, 31⟩ ⟨2026, 6, 30⟩ = true ∧ planAlive ⟨2026, 6, 30⟩ ⟨2026, 12, 30⟩ = true ∧ transformationBalanceFresh ⟨2025, 12, 31⟩ ⟨2026, 7, 1⟩ = false := by decide

/-! ## Reports -/

/-- Whether the part of the directors' report for the members is needed. [RDL:2023:5 art. 5] «La sección del informe destinada a los socios no será exigible cuando así lo hayan acordado todos los socios con derecho de voto de la sociedad o sociedades participantes y, además, todas las personas que, en su caso, según la ley o los estatutos sociales, fueran titulares de ese derecho o cuando así se establezca en el régimen particular de cada modificación estructural.»
    `exemptByOwnRules`: such as a proportional split to new companies, a segregation to new or wholly owned companies, the simplified absorptions.
    [RDL:2023:5 art. 71] «no serán necesarios el informe de los administradores sobre el proyecto de escisión ni el informe de expertos independientes, así como tampoco el balance de escisión» In the segregation the expert is spared «salvo en lo referente a si el patrimonio aportado por las sociedades que se extinguen es igual, al menos, al capital de la nueva sociedad o al importe del aumento del capital de la sociedad beneficiaria, cuando esta sea una sociedad anónima o comanditaria por acciones» (`expertParts`). -/
def reportToMembersNeeded (allWithVoteWaive exemptByOwnRules : Bool) : Bool := !allWithVoteWaive && !exemptByOwnRules

/-- What the part for the members explains. [RDL:2023:5 art. 5] «1.º La compensación en efectivo propuesta en el proyecto en caso de ejercicio por los socios que dispongan del derecho a enajenar sus acciones, participaciones o cuotas, y el método empleado para determinar tal compensación. 2.º El tipo de canje de las acciones, participaciones o cuotas, el importe de cualquier compensación en efectivo que proceda y el método o métodos empleados para determinar dicho tipo, así como el procedimiento de canje, en el caso de fusiones y escisiones.
    3.º Las consecuencias de la modificación estructural para los socios. 4.º El eventual impacto de género de la modificación propuesta en los órganos de administración, así como su incidencia en la responsabilidad social de la empresa. 5.º Los derechos y las vías de recurso a disposición de los socios de conformidad con este real decreto-ley.» -/
inductive MemberTopic where
  | cashCompensation
  | exchangeRatio
  | consequences
  | genderAndResponsibility
  | remedies
  deriving DecidableEq, Repr

def memberTopics (o : Operation) : List MemberTopic :=
  [.cashCompensation, .consequences, .genderAndResponsibility, .remedies] ++ match o with
    | .merger | .totalSplit | .partialSplit | .segregation => [.exchangeRatio]
    | .transformation | .globalTransfer => []

/-- What the part for the workers explains. [RDL:2023:5 art. 5] «1.º Las consecuencias de la operación para las relaciones laborales, así como, en su caso, cualquier medida destinada a preservar dichas relaciones. 2.º Cualquier cambio sustancial en las condiciones de empleo aplicables o en la ubicación de los centros de actividad de la sociedad. 3.º El modo en que los factores contemplados en los apartados 1 y 2 afectan a las filiales de la sociedad.» -/
structure WorkerSection where
  effectsAndMeasures : Bool
  changesOfConditionsOrPlaces : Bool
  subsidiaries : Bool

def WorkerSection.complete (s : WorkerSection) : Bool := s.effectsAndMeasures && s.changesOfConditionsOrPlaces && s.subsidiaries

/-- An opinion of the workers in good time is annexed. [RDL:2023:5 art. 5] «Cuando el órgano de administración reciba, en tiempo oportuno, una opinión sobre la información a que se refieren los apartados 1 y 5 de los representantes de los trabajadores o, cuando no existan tales representantes, de los propios trabajadores, se informará a los socios de dicha opinión, que se adjuntará al informe.» They can speak, not stop the operation. -/
def opinionAnnexed (receivedInGoodTime : Bool) : Bool := receivedInGoodTime
def workersCanStop (_opinionAgainst : Bool) : Bool := false

/-- Parts of the expert's report. [RDL:2023:5 art. 6] «Esta segunda parte sólo será necesaria cuando la sociedad resultante o beneficiaria de la modificación estructural sea una sociedad anónima o comanditaria por acciones.» «En la tercera parte, el informe podrá contener, a solicitud de los administradores, una valoración sobre la adecuación de las garantías ofrecidas, en su caso, a los acreedores.»
    «No se exigirá el informe de experto sobre la compensación en efectivo o el tipo de canje cuando así lo hayan acordado todos los socios con derecho de voto de la sociedad o sociedades participantes en la operación o cuando así se establezca en el régimen particular de cada modificación estructural.» So the waiver reaches the first part only. This supposes that a report is due: where the act spares the whole report, as in the absorption of a company wholly or, with an offer to buy, to ninety per cent held directly (`StructuralChanges.expertsWaived`) and in a proportional split to new companies (`StructuralChanges.splitReportsWaived`), no part is owed. In a transformation the first part is out by its own rule (`exemptByOwnRules`): [RDL:2023:5 art. 22] «tendrá como único objeto la valoración de las aportaciones no dinerarias». When the report as such is needed: `mergerExpert`, `transformationExpert`. -/
structure ExpertParts where
  priceOrRatio : Bool
  capital : Bool
  creditorSecurities : Bool
  deriving DecidableEq, Repr

def expertParts (resulting : Kind) (allWaive exemptByOwnRules directorsAsk : Bool) : ExpertParts :=
  ⟨!allWaive && !exemptByOwnRules, resulting.stockRules, directorsAsk⟩

theorem waiver_never_touches_capital (w x d : Bool) : (expertParts .stock w x d).capital = true ∧ (expertParts .limited w x d).capital = false := ⟨rfl, rfl⟩

/-! ## Publication and notice of the meeting -/

/-- What must be on the website before the meeting. [RDL:2023:5 art. 7] «1.º El proyecto de modificación estructural; 2.º Un anuncio por el que se informe a los socios, acreedores y representantes de los trabajadores de la sociedad, o, cuando no existan tales representantes, a los propios trabajadores, de que pueden presentar a la sociedad, a más tardar cinco días laborables antes de la fecha de la junta general, observaciones relativas al proyecto; y 3.º El informe de experto independiente, cuando proceda, excluyendo, en su caso, la información confidencial que contuviera.» -/
structure Published where
  plan : Bool
  noticeOnObservations : Bool
  expertReport : Bool

def Published.complete (p : Published) (expertReportDue : Bool) : Bool := p.plan && p.noticeOnObservations && (!expertReportDue || p.expertReport)

/-- Where. [RDL:2023:5 art. 7] «los administradores de la sociedad o sociedades participantes están obligados a insertar en la página web de dicha sociedad o sociedades» «Si la sociedad o sociedades que participan en la modificación estructural careciera de página web, los administradores están obligados a depositar los documentos previstos en el apartado 1 en el Registro Mercantil de su domicilio social.» A company with a website «también pueden depositar dicha información voluntariamente»: the deposit does not replace the website. -/
inductive Place where
  | website
  | register
  deriving DecidableEq, Repr

def placeOfPublication (hasWebsite : Bool) : Place := if hasWebsite then .website else .register

/-- Days of the preparation. -/
structure Steps where
  /-- The papers of art. 7 are on the website or deposited. -/
  inserted : Date
  /-- The gazette of the register tells of the insertion or deposit. -/
  gazette : Date
  /-- The reports are with members and workers. -/
  reportGiven : Date
  /-- Notice of the meeting published, or sent to the last member. -/
  called : Date
  meeting : Date
  /-- Until when the papers stay on the website. -/
  keptUntil : Date

/-- Time between notice and meeting: the general one, but for merger, split and global transfer always a month. [RDL:2023:5 art. 47] «La publicación de la convocatoria de la junta o la comunicación individual de ese anuncio a los socios habrán de realizarse con un mes de antelación, como mínimo, a la fecha prevista para la celebración de la junta»
    [RDL:2023:5 art. 77] «con los requisitos establecidos para la adopción del acuerdo de fusión» Splits follow the merger by art. 63 (`Business/StructuralChanges`). For a transformation the general term of the form holds (`Meetings.earliestMeeting`). -/
def noticeInTime (o : Operation) (k : Kind) (called meeting : Date) : Bool :=
  match o with
  | .transformation => Meetings.noticeLongEnough k called meeting
  | _ => decide (civilExpiry called (.months 1) ≤ meeting)

/-- Whether the days are kept, for an operation inside Spain that needs publication. [RDL:2023:5 art. 7] «Al menos un mes antes de la fecha de la junta general que vaya a acordar una modificación estructural» «La publicación del anuncio de convocatoria de las juntas de socios que hayan de resolver sobre la operación o la comunicación individual de ese anuncio a los socios no podrá realizarse antes de la publicación de la inserción o del depósito de la documentación en el «Boletín Oficial del Registro Mercantil».»
    «La inserción de dichos documentos en la página web deberá mantenerse hasta que finalice el plazo para el ejercicio por los acreedores de los derechos que les correspondan.» That is a month from the publication (art. 13), or three where the registrar has to name an expert; the first is checked here. For a transformation inside Spain there is no such time: [RDL:2023:5 art. 32] «En las transformaciones internas no serán aplicables las disposiciones comunes sobre protección de acreedores.»
    [RDL:2023:5 art. 5] «Al menos un mes antes de la fecha de celebración de la junta general que apruebe la operación, los administradores de la sociedad o sociedades participantes pondrán el informe o informes a disposición de los socios» -/
def Steps.inOrder (s : Steps) (o : Operation) (k : Kind) : Bool :=
  decide (civilExpiry s.inserted (.months 1) ≤ s.meeting) && decide (civilExpiry s.reportGiven (.months 1) ≤ s.meeting) &&
  decide (s.inserted ≤ s.gazette) && decide (s.gazette ≤ s.called) && noticeInTime o k s.called s.meeting &&
  (decide (o = .transformation) || decide (civilExpiry s.gazette (.months 1) ≤ s.keptUntil))

/-- An S.L. can transform itself with fifteen days' notice, but a merger called on the same day comes too soon. In both the month since the insertion must have passed. -/
theorem notice_example :
    let s : Steps := ⟨⟨2026, 9, 1⟩, ⟨2026, 9, 10⟩, ⟨2026, 9, 1⟩, ⟨2026, 9, 16⟩, ⟨2026, 10, 1⟩, ⟨2026, 12, 31⟩⟩
    s.inOrder .transformation .limited = true ∧ s.inOrder .transformation .stock = false ∧ s.inOrder .merger .limited = false ∧
    ({ s with meeting := ⟨2026, 10, 16⟩ } : Steps).inOrder .merger .limited = true ∧
    ({ s with called := ⟨2026, 9, 9⟩, meeting := ⟨2026, 10, 16⟩ } : Steps).inOrder .merger .limited = false := by decide

/-- A merger can never be decided within a month of the gazette, whatever the other days. -/
theorem merger_a_month_after_gazette (s : Steps) (k : Kind) (hg : Real s.gazette) (hc : Real s.called) (h : s.inOrder .merger k = true) :
    civilExpiry s.gazette (.months 1) ≤ s.meeting := by
  simp only [Steps.inOrder, noticeInTime, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Int.le_trans (addMonths_mono_start s.gazette s.called hg hc h.1.1.2 1) h.1.2

/-- The entry in the gazette. [RDL:2023:5 art. 7] «debiéndose publicar en el «Boletín Oficial del Registro Mercantil» dentro de los cinco días siguientes a la recepción de la última certificación» Reading adopted: calendar days. -/
def gazetteBy (lastCertificateReceived : Date) : Date := civilExpiry lastCertificateReceived (.days 5)

/-- The `n`-th working day before `d`, looking at most `fuel` days back. What a *día laborable* is the text does not say: `ok` is an input. -/
def countBack (ok : Date → Bool) : Nat → Nat → Date → Date
  | 0, _, d => d
  | _ + 1, 0, d => d
  | fuel + 1, n + 1, d =>
      let prev := d.addDays (-1)
      countBack ok fuel (if ok prev then n else n + 1) prev

/-- Last day for remarks on the plan by members, creditors and workers. [RDL:2023:5 art. 7] «pueden presentar a la sociedad, a más tardar cinco días laborables antes de la fecha de la junta general, observaciones relativas al proyecto» -/
def remarksUntil (workingDay : Date → Bool) (meeting : Date) : Date := countBack workingDay 40 5 meeting

/-- For a meeting on Friday 16 October 2026, with Saturdays free or not: 8 October (the 12th is a holiday), or 9 October. -/
theorem remarks_example :
    remarksUntil Place.plain.adminDay ⟨2026, 10, 16⟩ = ⟨2026, 10, 8⟩ ∧
    remarksUntil (fun d => decide (d.dayOfWeek ≠ .sunday) && !d.isNationalHoliday) ⟨2026, 10, 16⟩ = ⟨2026, 10, 9⟩ := by decide

/-- What the notice of the meeting on a merger must hold beside the ordinary items. [RDL:2023:5 art. 47] «deberán incluir las menciones mínimas del proyecto de fusión legalmente exigidas; y harán constar la fecha de inserción de los documentos indicados en el artículo anterior en la página web de la sociedad o, si ésta no tuviera página web, el derecho que corresponde a todos los socios, obligacionistas, titulares de derechos especiales y representantes de los trabajadores a examinar en el domicilio social copia de esos documentos, así como a obtener la entrega o el envío gratuitos de los mismos por medios electrónicos» -/
structure MergerNotice where
  ordinaryContent : Meetings.CallContent
  minimumItemsOfPlan : Bool
  dayOfInsertion : Bool
  rightToExamineAndCopies : Bool

def MergerNotice.complete (n : MergerNotice) (hasWebsite : Bool) : Bool :=
  n.ordinaryContent.complete && n.minimumItemsOfPlan && (if hasWebsite then n.dayOfInsertion else n.rightToExamineAndCopies)

/-- Papers for a merger, beside those of art. 7. [RDL:2023:5 art. 46] «Antes de la publicación del anuncio de convocatoria de las juntas generales que hayan de resolver sobre la fusión o de la comunicación individual de ese anuncio a los socios» «1.º Las cuentas anuales y los informes de gestión de los tres últimos ejercicios, así como los correspondientes informes de los auditores de cuentas de las sociedades en las que fueran legalmente exigibles.»
    «2.º El balance de fusión de cada una de las sociedades, cuando sea distinto del último balance anual aprobado» «3.º Los estatutos sociales vigentes incorporados a escritura pública y, en su caso, los pactos relevantes que vayan a constar en documento público. 4.º El proyecto de escritura de constitución de la nueva sociedad o, si se trata de una absorción, el texto íntegro de los estatutos de la sociedad absorbente o, a falta de estos, de la escritura por la que se rija, incluyendo destacadamente las modificaciones que hayan de introducirse.
    5.º La identidad de los administradores de las sociedades que participan en la fusión, la fecha desde la que desempeñan sus cargos» -/
inductive MergerPaper where
  | accountsOfThreeYears
  | mergerBalance
  | statutesInForce
  | futureStatutes
  | directorsOldAndNew
  deriving DecidableEq, Repr

def requiredPapers (mergerBalanceIsLastYearly : Bool) : List MergerPaper :=
  [.accountsOfThreeYears, .statutesInForce, .futureStatutes, .directorsOldAndNew] ++ if mergerBalanceIsLastYearly then [] else [.mergerBalance]

/-- Who may see and get the papers free of charge where there is no website. [RDL:2023:5 art. 46] «los socios, los obligacionistas, los titulares de derechos especiales y los representantes de los trabajadores que así lo soliciten por cualquier medio admitido en Derecho tendrán derecho al examen en el domicilio social de copia íntegra de los documentos a que se refiere el apartado anterior, así como a la entrega o al envío gratuitos, por medios electrónicos» In a simplified absorption without a meeting of the absorbing company the creditors, too, may see the plan and the accounts (art. 55). -/
inductive Reader where
  | member
  | bondholder
  | specialRights
  | workersRepresentative
  | ordinaryCreditor
  deriving DecidableEq, Repr

def Reader.mayDemandCopies : Reader → Bool
  | .ordinaryCreditor => false
  | _ => true

/-- News after the plan. [RDL:2023:5 art. 46] «Las modificaciones importantes del activo o del pasivo acaecidas en cualquiera de las sociedades que se fusionan, entre la fecha de redacción del proyecto de fusión y la de la reunión de la junta general que haya de aprobarla, habrán de comunicarse a la junta de todas las sociedades que se fusionan.» «Esta información no será exigible cuando, en todas y cada una de las sociedades que participen en la fusión, lo acuerden todos los socios con derecho de voto»
    [RDL:2023:5 art. 21] «Los administradores de la sociedad están obligados a informar a la junta de socios a la que se someta la aprobación de la transformación, sobre cualquier modificación importante del activo o del pasivo»
    [RDL:2023:5 art. 69] «Los administradores de la sociedad escindida están obligados a informar a su junta general sobre cualquier modificación importante del patrimonio» Reading adopted: a split has a rule of its own without the waiver, a global transfer none (`none`). -/
def newsOwed (o : Operation) (importantChange allMembersOfAllWaive : Bool) : Option Bool :=
  match o with
  | .merger => some (importantChange && !allMembersOfAllWaive)
  | .transformation | .totalSplit | .partialSplit | .segregation => some importantChange
  | .globalTransfer => none

/-! ## Resolution -/

/-- Whether a resolution adopts the plan. [RDL:2023:5 art. 8] «Las modificaciones estructurales deben ser acordadas necesariamente por la junta general» «Todo cambio del proyecto de modificación estructural requerirá la misma mayoría.»
    [RDL:2023:5 art. 47] «Cualquier acuerdo de una sociedad que modifique unilateralmente el proyecto de fusión equivaldrá al rechazo de la propuesta.» In the transformation of a single company there is no other party, so a change with the same majority stands.
    [RDL:2023:5 art. 77] «ajustándose estrictamente al proyecto de cesión global» Reading adopted: art. 8 speaks of every operation, so a global transfer, too, can be changed with the same majority if the acquirer agrees. Absorptions that need no meeting (arts. 53, 55) are outside: `StructuralChanges.absorbedMeetingNeeded`. On the side of the acquirer the board suffices, «salvo que la cesión global tenga por objeto la adquisición de los activos esenciales» (`acquirerMeetingNeeded`). -/
def planAdopted (o : Operation) (byMeeting majorityReached planChanged othersAgreeToChange : Bool) : Bool :=
  byMeeting && majorityReached && (!planChanged || match o with
    | .transformation => true
    | .merger | .totalSplit | .partialSplit | .segregation | .globalTransfer => othersAgreeToChange)

theorem unilateral_change_is_refusal (m : Bool) : planAdopted .merger true m true false = false ∧ planAdopted .transformation true true true false = true := by simp [planAdopted]

/-- The meeting may reserve its last word on the part of the workers. [RDL:2023:5 art. 8] «La junta general podrá supeditar la ejecución de la operación a la ratificación expresa por la propia junta de las disposiciones que regulan la implicación y participación de los trabajadores.» -/
def mayBeCarriedOut (madeSubjectToRatification ratified : Bool) : Bool := !madeSubjectToRatification || ratified

/-- What falls away in a universal meeting with the votes of all. [RDL:2023:5 art. 9] «sin necesidad de publicar o depositar los documentos exigidos por la ley, aunque deberán incorporarse a la escritura de modificación estructural, y sin anuncio sobre la posibilidad de formular observaciones ni informe de los administradores sobre el proyecto de modificación» «Los derechos de información de los trabajadores sobre la modificación estructural, incluido el informe de los administradores sobre los efectos que pudiera tener sobre el empleo, no podrán ser restringidos» -/
inductive Step where
  | publicationOfPapers
  | noticeOnRemarks
  | directorsReportToMembers
  | informationOfWorkers
  | papersInDeed
  | plan
  | publicationOfResolution
  deriving DecidableEq, Repr

def Step.waivedByAll : Step → Bool
  | .publicationOfPapers | .noticeOnRemarks | .directorsReportToMembers => true
  | .informationOfWorkers | .papersInDeed | .plan | .publicationOfResolution => false

/-- The resolution itself. [RDL:2023:5 art. 10] «se publicará en el «Boletín Oficial del Registro Mercantil» y en la página web de la sociedad o, a falta de ella, en uno de los diarios de mayor difusión en las provincias en las que cada una de las sociedades tenga su domicilio. En el anuncio se hará constar el derecho que asiste a los socios y acreedores de obtener el texto íntegro del acuerdo adoptado y del balance presentado.»
    «No será necesaria la publicación a que se refiere el apartado anterior cuando el acuerdo se comunique individualmente por escrito o vía electrónica a todos los socios y acreedores, por un procedimiento que asegure la recepción» -/
def resolutionMadeKnown (gazette websiteOrNewspaper mentionsRightToText : Bool) (toldToEachMember toldToEachCreditor receiptAssured : Bool) : Bool :=
  (gazette && websiteOrNewspaper && mentionsRightToText) || (toldToEachMember && toldToEachCreditor && receiptAssured)

/-- One creditor left out, and the letters do not replace the gazette. -/
theorem letters_must_reach_all : resolutionMadeKnown false false false true false true = false ∧ resolutionMadeKnown false false false true true true = true := by decide

/-- What a transformation resolution holds beside the approval of the plan. [RDL:2023:5 art. 23] «El acuerdo deberá incluir la aprobación del balance de la sociedad presentado para la transformación, con las modificaciones que en su caso resulten procedentes, así como de las menciones exigidas para la constitución de la sociedad cuyo tipo se adopte.»
    [RDL:2023:5 art. 47] «Cuando la fusión se realice mediante la creación de una nueva sociedad, el acuerdo de fusión deberá incluir las menciones legalmente exigidas para la constitución de aquélla.»
    The balance of a merger, and by art. 63 of a split, needs the approval of the same meeting: [RDL:2023:5 art. 44] «habrán de ser sometidos a la aprobación de la junta general que resuelva sobre la fusión a cuyos efectos deberá mencionarse expresamente en el orden del día de la junta» `balanceSpared`: a proportional split to new companies has no balance (art. 71). For a global transfer no article asks for one. -/
def resolutionComplete (o : Operation) (newCompany balanceApproved balanceSpared formationItems : Bool) : Bool :=
  match o with
  | .transformation => balanceApproved && formationItems
  | .merger => balanceApproved && (!newCompany || formationItems)
  | .totalSplit | .partialSplit | .segregation => (balanceApproved || balanceSpared) && (!newCompany || formationItems)
  | .globalTransfer => true

/-- A merger voted without its balance is not complete, even into a company that exists already. -/
theorem merger_needs_its_balance (n s f : Bool) : resolutionComplete .merger n false s f = false := rfl

/-! ## Bondholders and holders of special rights -/

/-- [RDL:2023:5 art. 27] «La transformación de una sociedad que tuviera emitidas obligaciones u otros valores en otro tipo social al que no le esté permitido emitirlos y la de una sociedad anónima que tuviera emitidas obligaciones convertibles en acciones en otro tipo social diferente, sólo podrán acordarse si previamente se hubiera procedido a la amortización o a la conversión, en su caso, de las obligaciones emitidas.» -/
def bondsAllowTransformation (bondsOutstanding newFormMayIssueThem convertible settledBefore : Bool) : Bool :=
  !bondsOutstanding || settledBefore || (newFormMayIssueThem && !convertible)

/-- An S.A. with plain bonds can become an S.L., with convertible ones it cannot before they are gone. -/
theorem convertible_bonds_block (m : Bool) : bondsAllowTransformation true true false false = true ∧ bondsAllowTransformation true m true false = false := by cases m <;> decide

/-- Whether an objection stops the transformation. [RDL:2023:5 art. 28] «La transformación no podrá tener lugar si, dentro del mes siguiente a la publicación en el «Boletín Oficial del Registro Mercantil» del acuerdo de la misma o del envío de la comunicación individual por escrito, se opusieran titulares de derechos especiales distintos de las acciones, de las participaciones o de las cuotas que no puedan mantenerse después de la transformación.» «Esa oposición no producirá efecto alguno si es realizada por un socio que hubiere votado a favor de la transformación.» -/
def objectionStopsTransformation (rightCannotSurvive memberVotedInFavour : Bool) (publishedOrSent objected : Date) : Bool :=
  rightCannotSurvive && !memberVotedInFavour && decide (objected ≤ civilExpiry publishedOrSent (.months 1))

/-- In a merger each holder must agree. [RDL:2023:5 art. 48] «También será necesario el consentimiento individual de los titulares de derechos especiales distintos de las acciones o participaciones cuando no disfruten, en la sociedad resultante de la fusión, de derechos equivalentes a los que les correspondían en la sociedad extinguida, a no ser que la modificación de tales derechos hubiera sido aprobada, en su caso, por la asamblea de esos titulares.» -/
def holderMustConsentToMerger (equivalentRights assemblyApproved : Bool) : Bool := !equivalentRights && !assemblyApproved

/-- Silence protects in a merger and harms in a transformation: the one needs consent, the other only fails on an objection within the month. -/
theorem silence_of_special_rights (p : Date) (h : Real p) :
    holderMustConsentToMerger false false = true ∧ objectionStopsTransformation true false p (civilExpiry p (.months 2)) = false := by
  refine ⟨rfl, ?_⟩
  have : ¬ civilExpiry p (.months 2) ≤ civilExpiry p (.months 1) := by
    exact Int.not_le.mpr (addMonths_strict p h (by decide : 1 < 2))
  simp [objectionStopsTransformation, this]

/-- A partner who brings his work, when the new form knows no such partners: his part of the capital. [RDL:2023:5 art. 26] «la participación de éstos en el capital de la nueva sociedad transformada será la que corresponda a la cuota de participación que les hubiera sido asignada en la escritura de constitución de la sociedad o, en su defecto, la que se convenga entre todos los socios, reduciéndose proporcionalmente en ambos casos la participación de los demás socios» -/
def workPartnerShare (inDeed agreedByAll : Option BasisPoints) : Option BasisPoints := match inDeed with | some b => some b | none => agreedByAll
/-- [RDL:2023:5 art. 26] «La subsistencia, en su caso, de la obligación personal del socio industrial en la sociedad una vez transformada exigirá siempre el consentimiento del socio y deberá instrumentarse como prestación accesoria» -/
def workDutySurvives (partnerConsents asAccessoryDutyInStatutes : Bool) : Bool := partnerConsents && asAccessoryDutyInStatutes

/-- New members and other changes may come with a transformation. [RDL:2023:5 art. 29] «La transformación de la sociedad podrá ir acompañada de la incorporación de nuevos socios.» «habrán de observarse los requisitos específicos de esas operaciones conforme a las disposiciones que rijan el nuevo tipo social» -/
def lawOfFurtherChanges (_old new : Kind) : Kind := new

/-! ## Deed, register, effect -/

/-- Who signs the deed. [RDL:2023:5 art. 30] «La escritura pública de transformación habrá de ser otorgada por la sociedad y por todos los socios que pasen a responder personalmente de las deudas sociales.»
    [RDL:2023:5 art. 78] «La cesión global se hará constar en escritura pública otorgada por la sociedad cedente y por el cesionario o cesionarios.»
    [RDL:2023:5 art. 50] «Las sociedades que se fusionan elevarán el acuerdo de fusión adoptado a escritura pública, a la cual se incorporará el balance de fusión de aquéllas» -/
def deedSigned (o : Operation) (companies newlyLiableMembers acquirers : Bool) : Bool :=
  companies && match o with
    | .transformation => newlyLiableMembers
    | .globalTransfer => acquirers
    | _ => true

/-- The deed of a transformation names who left and what each gets. [RDL:2023:5 art. 30] «la escritura pública de transformación habrá de contener la relación de socios que hubieran quedado automáticamente separados y el capital que representen, así como la cuota, las acciones o participaciones que se atribuyan a cada socio en la sociedad transformada» -/
def transformationDeedComplete (formationItems leaversAndCapital allotment : Bool) : Bool := formationItems && leaversAndCapital && allotment

/-- Whether the operation has effect. [RDL:2023:5 art. 31] «La eficacia de la transformación quedará supeditada a la inscripción de la escritura pública en el Registro Mercantil, que solo se podrá llevar a cabo una vez acreditado el cumplimiento de las condiciones anteriormente referidas.»
    [RDL:2023:5 art. 51] «La eficacia de la fusión se producirá con la inscripción de la nueva sociedad o, en su caso, con la inscripción de la absorción en el Registro Mercantil competente»
    [RDL:2023:5 art. 78] «La eficacia de la cesión global se producirá con la inscripción en el Registro Mercantil de la sociedad cedente.» -/
def effective (entered : Option Date) (today : Date) : Bool := match entered with | none => false | some e => decide (e ≤ today)

/-- Court actions that do not hold the operation up. [RDL:2023:5 art. 45] «La impugnación del balance de fusión no podrá suspender por sí sola la ejecución de la fusión.»
    [RDL:2023:5 art. 49] «La impugnación de la relación de canje no paralizará la fusión ni impedirá su inscripción en el Registro Mercantil.» «La sociedad resultante podrá compensar a los socios con acciones o participaciones propias en lugar del pago en efectivo.» -/
inductive Attack where
  | onMergerBalance
  | onExchangeRatio
  | byCreditorForSecurity
  deriving DecidableEq, Repr

def Attack.suspends (_a : Attack) : Bool := false

/-- Which companies end. [RDL:2023:5 art. 34] «La fusión en una nueva sociedad implicará la extinción de cada una de las sociedades que se fusionan» «la absorción de una o más sociedades por otra ya existente, ésta adquirirá por sucesión universal los patrimonios de las sociedades absorbidas, que se extinguirán»
    [RDL:2023:5 art. 57] «También constituye una fusión la operación mediante la cual una sociedad se extingue transmitiendo en bloque su patrimonio a la sociedad que posee la totalidad de las acciones, participaciones o cuotas correspondientes a aquélla.» Numbers of companies that end, of `n` taking part. -/
def companiesExtinct (n : Nat) (intoNew : Bool) : Nat := if intoNew then n else n - 1

/-- Companies left after the operation: always one. -/
theorem one_company_left (n : Nat) (h : 1 ≤ n) (intoNew : Bool) : n - companiesExtinct n intoNew + (if intoNew then 1 else 0) = 1 := by
  cases intoNew <;> simp [companiesExtinct] <;> omega

/-- A company puts all its assets into a new daughter of its own. [RDL:2023:5 art. 62] «Se aplicarán también, en cuanto procedan, las normas de la escisión a la operación mediante la cual una sociedad transmite en bloque su patrimonio a otra sociedad de nueva creación, recibiendo a cambio todas las acciones, participaciones o cuotas de socio de la sociedad beneficiaria.» -/
def splitRulesForNewDaughter (allAssets toNewCompany getsAllShares : Bool) : Bool := allAssets && toNewCompany && getsAllShares

/-- Each part that is split off, or given to one of several acquirers, must be an economic unit; the parts of a total split need not. [RDL:2023:5 art. 73] «Cuando la cesión global se realice a dos o más cesionarios, cada parte del patrimonio que se ceda habrá de constituir una unidad económica.»
    [RDL:2023:5 art. 60] «cada una de las cuales forme una unidad económica»
    [RDL:2023:5 art. 61] «el traspaso en bloque por sucesión universal de una o varias partes del patrimonio de una sociedad, cada una de las cuales forme una unidad económica» -/
def economicUnitNeeded (o : Operation) (acquirers : Nat) : Bool :=
  match o with
  | .partialSplit | .segregation => true
  | .globalTransfer => decide (2 ≤ acquirers)
  | .transformation | .merger | .totalSplit => false

/-- An asset or debt that the split plan forgot, shared by the assets that the plan gave to each; in a partial split or segregation the old company takes part. [RDL:2023:5 art. 65] «cuando un elemento del activo o del pasivo de la sociedad escindida no se haya atribuido a ninguna sociedad beneficiaria en el proyecto de escisión y la interpretación de este no permita decidir sobre el reparto, se distribuirá ese elemento del activo, su contravalor o el elemento pasivo entre todas las sociedades beneficiarias de manera proporcional al activo atribuido a cada una de ellas en el proyecto de escisión»
    «Esta misma regla se aplicará en caso de escisión parcial o de escisión por segregación, distribuyendo el elemento del activo o del pasivo entre todas las sociedades beneficiarias y la sociedad escindida.» Cents rounded down. Reading adopted: the old company counts with the assets that it keeps. -/
def forgottenItem (value : NatCents) (assetsAllotted : List NatCents) : List NatCents := assetsAllotted.map fun a => value * a / assetsAllotted.sum

private theorem shares_le (v t : Nat) (l : List Nat) : (l.map fun a => v * a / t).sum * t ≤ v * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

/-- Never more is shared out than there is. -/
theorem forgotten_item_conserved (v : NatCents) (l : List NatCents) : (forgottenItem v l).sum ≤ v := by
  unfold forgottenItem
  rcases Nat.eq_zero_or_pos l.sum with h | h
  · rw [h]
    have : ∀ m : List Nat, (m.map fun a => v * a / 0).sum = 0 := by
      intro m; induction m with
      | nil => rfl
      | cons a m ih => simp only [Nat.div_zero, List.map_cons, List.sum_cons, Nat.zero_add] at ih ⊢; exact ih
    rw [this]; exact Nat.zero_le _
  · exact Nat.le_of_mul_le_mul_right (shares_le v l.sum l) h

theorem forgotten_item_example : forgottenItem 1000 [300, 100] = [750, 250] := by decide

/-- What the directors' report on a split adds. [RDL:2023:5 art. 67] «se deberá expresar que han sido emitidos los informes sobre las aportaciones no dinerarias previstos en este real decreto-ley para el caso de que las sociedades beneficiarias de la escisión sean anónimas o comanditarias por acciones, así como el Registro Mercantil en que esos informes estén depositados o vayan a depositarse» -/
def splitReportNamesValuation (beneficiaries : List Kind) : Bool := beneficiaries.any Kind.stockRules

/-- A global transfer: report of the directors, with the waivers of the common rules (`reportToMembersNeeded`, art. 9), expert never compulsory. [RDL:2023:5 art. 75] «Los administradores elaborarán un informe explicando y justificando detalladamente el proyecto de cesión global.»
    [RDL:2023:5 art. 76] «El informe de experto independiente en la cesión global tendrá carácter facultativo.»
    [RDL:2023:5 art. 74] «Los administradores deberán presentar para su depósito en el Registro Mercantil un ejemplar del proyecto de cesión global.» Unlike the other operations, this deposit is owed also by a company with a website. -/
def globalTransferDeposit (_hasWebsite : Bool) : Bool := true

/-! ## The road of a creditor -/

/-- What an expert has said of the securities offered to the creditors. -/
inductive Opinion where
  | noReport
  | inadequate
  | adequate
  deriving DecidableEq, Repr

/-- The road is open to bondholders too, unless their assembly has approved the operation. [RDL:2023:5 art. 13] «Los obligacionistas podrán ejercer sus derechos en los mismos términos que los restantes acreedores, salvo que la modificación estructural hubiere sido aprobada por la asamblea de obligacionistas.» -/
def bondholderMayAct (assemblyApprovedOperation : Bool) : Bool := !assemblyApprovedOperation

inductive FirstStep where
  | registrar
  | commercialCourt
  | askForExpert
  deriving DecidableEq, Repr

/-- [RDL:2023:5 art. 13] «1.º Acudir al Registrador Mercantil del domicilio social, si se ha emitido informe de experto independiente sobre las garantías considerándolas inadecuadas.» «2.º Acudir al Juzgado de lo Mercantil, si se ha emitido informe de experto independiente sobre las garantías considerándolas adecuadas.» «3.º Solicitar del Registrador Mercantil que nombre un experto independiente en el plazo de cinco días, dentro del plazo de 3 meses desde la publicación del proyecto, si no se ha emitido informe de experto independiente sobre las garantías los acreedores.» -/
def Opinion.firstStep : Opinion → FirstStep
  | .inadequate => .registrar
  | .adequate => .commercialCourt
  | .noReport => .askForExpert

/-- Days before the registrar: he passes the request on in five, the company answers in fifteen, the creditor who is not content goes to court in ten; a new expert is named in five and reports in twenty. [RDL:2023:5 art. 13] «el Registrador Mercantil dará traslado en el plazo de 5 días a la sociedad para que ésta en el plazo 15 días pueda, en su caso, ampliarlas u ofrecer otras nuevas. Si tras ello el acreedor sigue insatisfecho, podrá en el plazo de 10 días solicitar al Juzgado de lo Mercantil competente las garantías que, en su caso, deba prestar la sociedad.»
    «El experto se pronunciará en el plazo de 20 días en un único informe sobre la adecuación de las garantías de todos los acreedores que lo hayan solicitado.» Reading adopted: calendar days, each from the end of the step before. -/
def companyOffersBy (passedOn : Date) : Date := civilExpiry passedOn (.days 15)
def courtAfterOfferBy (companyAnsweredOrTermEnded : Date) : Date := civilExpiry companyAnsweredOrTermEnded (.days 10)
def expertReportsBy (named : Date) : Date := civilExpiry named (.days 20)

/-- Who bears the new expert. [RDL:2023:5 art. 13] «El coste de dicho informe será a cargo de la sociedad, salvo que esta hubiera hecho la declaración sobre la situación financiera prevista en este real decreto-ley, el informe del experto considere las garantías adecuadas o el juez, en su caso, desestime la reclamación judicial del acreedor.» -/
def companyPaysExpert (declarationMade foundAdequate claimDismissed : Bool) : Bool := !declarationMade && !foundAdequate && !claimDismissed

/-- The declaration on the finances saves the company the cost of the expert even when he finds the securities bad. -/
theorem declaration_saves_cost : companyPaysExpert true false false = false ∧ companyPaysExpert false false false = true := by decide

/-- Whether the declaration is fresh. [RDL:2023:5 art. 15] «podrá adjuntar para su publicación junto con el proyecto una declaración que refleje con exactitud la situación financiera actual en una fecha no anterior a un mes antes de la publicación de dicha declaración» «Tratándose de una escisión, la declaración del órgano de administración se referirá además a la capacidad de la o las sociedades beneficiarias de responder de las obligaciones» -/
def declarationFresh (stateOn published : Date) : Bool := decide (stateOn ≤ published) && decide (published ≤ civilExpiry stateOn (.months 1))

end SpanishLaw.Business.StructuralChangeProcedure
