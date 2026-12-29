import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Structural changes: transformation, merger, split, global transfer of assets and liabilities

First book of the decree-law. For S.L., S.A. and partnerships by shares; in partnerships the rules of their own type decide on the consent. Of the cross-border operations only the longer terms and the certificate of the registrar.

COVERS RDL:2023:5 1-79, 90-92
LEFT OUT RDL:2023:5 3, 4, 6-8, 10, 20, 21, 23, 26-31, 34, 38, 40, 45, 46, 50, 51, 57, 62, 64, 65, 67, 69, 73-75, 78: papers, days, deed and other steps (`Business/StructuralChangeProcedure`)
LEFT OUT RDL:2023:5 19: European companies
LEFT OUT RDL:2023:5 91: inquiry of the registrar when he suspects fraud, beyond the longer term
-/

namespace SpanishLaw.Business.StructuralChanges

open SpanishLaw.Core SpanishLaw.Business.Companies

/-- [RDL:2023:5 art. 1] «las modificaciones estructurales, tanto internas como transfronterizas, de las sociedades mercantiles consistentes en la transformación, fusión, escisión y cesión global de activo y pasivo»
    [RDL:2023:5 art. 58] «1.ª Escisión total. 2.ª Escisión parcial. 3.ª Segregación.» -/
inductive Operation where
  /-- [RDL:2023:5 art. 17] «una sociedad adopta un tipo social distinto, conservando su personalidad jurídica» -/
  | transformation
  /-- [RDL:2023:5 art. 33] «dos o más sociedades mercantiles inscritas se integran en una única sociedad mediante la transmisión en bloque de sus patrimonios» -/
  | merger
  /-- [RDL:2023:5 art. 59] «la extinción de una sociedad, con división de todo su patrimonio en dos o más partes» -/
  | totalSplit
  /-- [RDL:2023:5 art. 60] «el traspaso en bloque por sucesión universal de una o varias partes del patrimonio de una sociedad, cada una de las cuales forme una unidad económica» The members of the company that splits get the shares. -/
  | partialSplit
  /-- [RDL:2023:5 art. 61] «recibiendo a cambio la sociedad segregada acciones, participaciones o cuotas de las sociedades beneficiarias» The company itself gets the shares. -/
  | segregation
  /-- [RDL:2023:5 art. 72] «transmitir en bloque todo su patrimonio por sucesión universal, a uno o a varios socios o terceros, a cambio de una contraprestación que no podrá consistir en acciones, participaciones o cuotas de socio del cesionario» -/
  | globalTransfer
  deriving DecidableEq, Repr

/-- Which law governs. [RDL:2023:5 art. 2] «El presente real decreto-ley es aplicable a todas las sociedades que tengan la consideración de mercantiles» «Las modificaciones estructurales de las sociedades cooperativas se regirán por su específico régimen legal.»
    [RDL:2023:5 art. 3] «Las sociedades en liquidación podrán realizar una modificación estructural siempre que no haya comenzado la distribución de su patrimonio entre los socios.» -/
def governed (commercial cooperative : Bool) : Bool := commercial && !cooperative
/-- Whether the first book governs in time. [RDL:2023:5 art. dt-1] «se aplicarán a las modificaciones estructurales de sociedades mercantiles cuyos proyectos no hubieren sido aún aprobados por las sociedades implicadas con anterioridad a la entrada en vigor de este real decreto-ley» In force since 30 June 2023. -/
def governedInTime (planApproved : Option Date) : Bool := match planApproved with | none => true | some d => decide (⟨2023, 6, 30⟩ ≤ d)
def openInLiquidation (distributionBegun : Bool) : Bool := !distributionBegun

/-- Forms between which a transformation is possible. -/
inductive Form where
  /-- General and limited partnership, partnership by shares, S.L., S.A. -/
  | commercialCompany
  | civilPartnership
  | cooperative
  | economicInterestGrouping
  | association
  deriving DecidableEq, Repr

/-- [RDL:2023:5 art. 18] «Una sociedad mercantil inscrita podrá transformarse en cualquier otro tipo de sociedad mercantil.» «podrán transformarse en agrupación de interés económico. Igualmente, una agrupación de interés económico podrá transformarse en cualquier tipo de sociedad mercantil» «Una sociedad civil podrá transformarse en cualquier tipo de sociedad mercantil.» «Una sociedad cooperativa podrá transformarse en sociedad
    mercantil, y una sociedad mercantil inscrita en sociedad cooperativa.» European forms aside. -/
def Form.canBecome (a b : Form) (registered : Bool) : Bool :=
  match a, b with
  | .commercialCompany, .commercialCompany | .commercialCompany, .cooperative | .commercialCompany, .economicInterestGrouping => registered
  | .economicInterestGrouping, .commercialCompany | .civilPartnership, .commercialCompany | .cooperative, .commercialCompany => true
  | _, _ => false

/-- A civil partnership can become a company, a company no civil partnership; a grouping reaches the cooperative only by way of a company. -/
theorem one_way_streets :
    Form.canBecome .civilPartnership .commercialCompany true = true ∧ Form.canBecome .commercialCompany .civilPartnership true = false ∧
    Form.canBecome .economicInterestGrouping .cooperative true = false ∧ Form.canBecome .commercialCompany .commercialCompany false = false := by decide

/-! ## Preparation and approval -/

/-- First day on which the meeting can be held once plan, notice and reports are published and the reports are with members and workers. [RDL:2023:5 art. 5] «Al menos un mes antes de la fecha de celebración de la junta general que apruebe la operación, los administradores de la sociedad o sociedades participantes pondrán el informe o informes a disposición de los socios y de los representantes de los trabajadores de la sociedad o,
    cuando no existan tales representantes, de los propios trabajadores» «En las operaciones transfronterizas dicho plazo será de seis semanas.» -/
def earliestMeeting (crossBorder : Bool) (reportGiven : Date) : Date := if crossBorder then civilExpiry reportGiven (.days 42) else civilExpiry reportGiven (.months 1)

/-- Whether members can do without publication, notice on observations and report to them. [RDL:2023:5 art. 9] «cuando se adopte por la sociedad o por cada una de las sociedades participantes en junta universal y por unanimidad de todos los socios con derecho de voto» «Los derechos de información de los trabajadores sobre la modificación estructural, incluido el informe de los administradores sobre los efectos que pudiera tener sobre
    el empleo, no podrán ser restringidos por el hecho de que la modificación estructural sea aprobada en junta universal.»
    [RDL:2023:5 art. 5] «No se requerirá la sección del informe destinada a los trabajadores cuando la sociedad y sus filiales, de haberlas, no tengan más trabajadores que los que formen parte del órgano de administración o de dirección o la modificación consista en una transformación interna.» -/
def publicationNeeded (universalAndUnanimous : Bool) : Bool := !universalAndUnanimous
def reportToWorkersNeeded (o : Operation) (crossBorder onlyManagersAsWorkers : Bool) : Bool := !onlyManagersAsWorkers && (crossBorder || decide (o ≠ .transformation))

/-- Unanimity of the members takes the publication away but not the report to the workers. Whether the simplified operations of arts. 53, 54 and 71, which need no report of the directors, also do without the part for the workers is not said. -/
theorem members_cannot_waive_for_workers (o : Operation) (h : o ≠ .transformation) : publicationNeeded true = false ∧ reportToWorkersNeeded o false false = true := by
  cases o <;> simp [publicationNeeded, reportToWorkersNeeded] at *

/-- Vote in an S.A. (a partnership by shares follows it by art. 3 of the companies act): capital with the right to vote in all, present, and in favour. [RDL:2023:5 art. 8] «será necesaria en primera convocatoria, la concurrencia de accionistas presentes o representados que posean, al menos, el cincuenta por ciento del capital suscrito con derecho de voto. En segunda convocatoria será suficiente la concurrencia del veinticinco por ciento de dicho capital. Cuando el capital presente o representado alcance, al
    menos, el cincuenta por ciento, bastará con que el acuerdo se adopte por mayoría absoluta. Se requerirá el voto favorable de los dos tercios del capital presente o representado en la junta cuando en segunda convocatoria concurran accionistas que representen el veinticinco por ciento o más del capital suscrito con derecho de voto sin alcanzar el cincuenta por ciento.» -/
def stockApproves (secondCall : Bool) (voting present inFavour : Nat) : Bool :=
  if voting ≤ 2 * present then decide (present < 2 * inFavour)
  else secondCall && decide (voting ≤ 4 * present) && decide (2 * present ≤ 3 * inFavour)

/-- [RDL:2023:5 art. 8] «En las sociedades de responsabilidad limitada, la aprobación del proyecto por la junta general requerirá el voto favorable de, al menos, dos tercios de los votos correspondientes a las participaciones en que se divida el capital social.» -/
def limitedApproves (all inFavour : Nat) : Bool := decide (2 * all ≤ 3 * inFavour)

/-- With exactly one half of the capital present art. 201 of the companies act has no majority (`Resolutions.exactly_half_has_no_rule`); the decree-law, with the words *al menos*, closes the gap for structural changes. -/
theorem exactly_half_has_a_rule_here (p f : Nat) (c : Bool) : stockApproves c (2 * p) p f = true ↔ p < 2 * f := by simp [stockApproves]

/-- A sixth of the capital can merge an S.A. against no resistance; two thirds of the whole are needed in an S.L. -/
theorem stock_is_easier : stockApproves true 1200 300 200 = true ∧ limitedApproves 1200 799 = false ∧ limitedApproves 1200 800 = true := by decide

theorem stock_floor (c : Bool) (v p f : Nat) (h : stockApproves c v p f = true) : v ≤ 6 * f := by
  unfold stockApproves at h; split at h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h <;> omega

/-- Greatest majority that statutes may ask. [RDL:2023:5 art. 8] «Los estatutos sociales podrán elevar los quorum y mayorías previstas en los dos apartados anteriores siempre que no superen el noventa por ciento de los derechos de voto que corresponden al capital social presente o representado en la junta general.» -/
def statutoryMajorityAllowed (basisPointsOfPresent : BasisPoints) : Bool := decide (basisPointsOfPresent ≤ 9000)

/-- Consent of single members beside the resolution. [RDL:2023:5 art. 48] «El acuerdo de fusión exigirá, además, el consentimiento de todos los socios que, por virtud de la fusión, pasen a responder ilimitadamente de las deudas sociales, así como el de los socios de las sociedades que se extingan que hayan de asumir obligaciones personales en la sociedad resultante de la fusión.»
    [RDL:2023:5 art. 66] «siempre que no se atribuyan a los socios de la sociedad que se escinde acciones, participaciones o cuotas de todas las sociedades beneficiarias, será necesario el consentimiento individual de los afectados»
    In a transformation nobody who becomes liable must consent, but he is out unless he joins (`outUnlessJoins`). -/
def memberMustConsent (o : Operation) (becomesLiable sharesOfAllBeneficiaries : Bool) : Bool :=
  match o with
  | .merger | .segregation => becomesLiable
  | .totalSplit | .partialSplit => becomesLiable || !sharesOfAllBeneficiaries
  | .transformation | .globalTransfer => false

/-- Whether a transformation may change the shares of the members. [RDL:2023:5 art. 26] «El acuerdo de transformación no podrá modificar la participación social de los socios si no es con el consentimiento de todos los que permanezcan en la sociedad.» -/
def sharesMayChangeInTransformation (allRemainingMembersConsent : Bool) : Bool := allRemainingMembersConsent

/-- [RDL:2023:5 art. 24] «Los socios que por efecto de la transformación hubieran de asumir una responsabilidad personal por las deudas sociales y no hubieran votado a favor del acuerdo de transformación quedarán automáticamente separados de la sociedad, si no se adhieren fehacientemente a él dentro del plazo de un mes a contar desde la fecha de su adopción cuando hubieren asistido a la junta de socios, o desde la comunicación de ese acuerdo
    cuando no hubieran asistido.» -/
def outUnlessJoins (votedInFavour attended : Bool) (adopted : Date) (told : Option Date) (joined : Option Date) (today : Date) : Bool :=
  !votedInFavour && match (if attended then some adopted else told) with
    | none => false
    | some s => decide (civilExpiry s (.months 1) < today) && (match joined with | none => true | some j => decide (civilExpiry s (.months 1) < j))

/-! ## Plan, balance sheet, experts -/

/-- A merger needs the meeting of each company. [RDL:2023:5 art. 47] «Cualquier acuerdo de una sociedad que modifique unilateralmente el proyecto de fusión equivaldrá al rechazo de la propuesta.»
    [RDL:2023:5 art. 39] «El proyecto de fusión quedará sin efecto si no hubiera sido aprobado por las juntas de socios de todas las sociedades que participen en la fusión dentro de los seis meses siguientes a su fecha.» -/
def planAlive (planDate lastApproval : Date) : Bool := decide (lastApproval ≤ civilExpiry planDate (.months 6))

/-- Whether the last approved yearly balance can serve. [RDL:2023:5 art. 43] «El último balance de ejercicio aprobado podrá considerarse balance de fusión, siempre que hubiere sido cerrado dentro de los seis meses anteriores a la fecha del proyecto de fusión. Si el balance anual no cumpliera con ese requisito, será preciso elaborar un balance cerrado con posterioridad al primer día del tercer mes precedente a la fecha del proyecto de fusión»
    [RDL:2023:5 art. 44] «Esta regla no será de aplicación cuando conforme a las disposiciones de este real decreto-ley no se requiera aprobación del acuerdo de fusión por la junta general.» «deberán ser verificados por el auditor de cuentas de la sociedad, cuando exista obligación de auditar, y habrán de ser sometidos a la aprobación de la junta general que resuelva sobre la fusión» -/
def yearlyBalanceServes (yearEnd planDate : Date) : Bool := decide (yearEnd ≤ planDate) && decide (planDate ≤ civilExpiry yearEnd (.months 6))

theorem yearly_balance_example : yearlyBalanceServes ⟨2025, 12, 31⟩ ⟨2026, 6, 30⟩ = true ∧ yearlyBalanceServes ⟨2025, 12, 31⟩ ⟨2026, 7, 1⟩ = false := by decide

/-- What an independent expert must report on. -/
inductive ExpertReport where
  | none
  /-- Only whether the capital is covered. -/
  | capitalOnly
  /-- Exchange ratio and, where the new or absorbing company has the form of an S.A., the capital. -/
  | full
  deriving DecidableEq, Repr

/-- Merger of companies. [RDL:2023:5 art. 41] «Cuando alguna de las sociedades que participen en la fusión sea anónima o comanditaria por acciones, los administradores de cada una de las sociedades que se fusionan deberán solicitar del registrador mercantil correspondiente al domicilio social el nombramiento de uno o varios expertos independientes» «estará integrado únicamente por la segunda parte cuando, en todas las sociedades que
    participen en la fusión, así lo hayan acordado todos los socios con derecho de voto» «En los demás casos el informe será facultativo.» One report for all is possible: «No obstante, los administradores de todas las sociedades que se fusionan a que se refiere el apartado anterior podrán pedir al Registrador Mercantil que designe uno o varios expertos para la elaboración de un único informe»
    [RDL:2023:5 art. 42] «si alguna de ellas hubiera contraído deudas en los tres años inmediatamente anteriores para adquirir el control de otra que participe en la operación de fusión o para adquirir activos de la misma esenciales para su normal explotación o que sean de importancia por su valor patrimonial» «En estos supuestos será necesario el informe de expertos incluso cuando se trate de acuerdo unánime de fusión.»
    Inside Spain; across the border an expert is always needed unless all members agree (art. 103). `resultIsStock`: the new or absorbing company is an S.A. or partnership by shares. -/
def mergerExpert (participants : List Kind) (resultIsStock allMembersWaive boughtOnCredit : Bool) : ExpertReport :=
  if boughtOnCredit then .full
  else if participants.any Kind.stockRules then (if allMembersWaive then (if resultIsStock then .capitalOnly else .none) else .full)
  else .none

/-- Three years back for the debts of the purchase. -/
def debtCounts (debt operation : Date) : Bool := decide (debt ≤ operation) && decide (operation ≤ civilExpiry debt (.years 3))

theorem limited_companies_need_no_expert : mergerExpert [.limited, .limited] false false false = .none ∧ mergerExpert [.limited, .limited] false true true = .full ∧ mergerExpert [.limited, .stock] true true false = .capitalOnly := by decide

/-- For a transformation. [RDL:2023:5 art. 22] «El informe de experto independiente solo será necesario en los casos de transformación en sociedad anónima o sociedad comanditaria por acciones y tendrá como único objeto la valoración de las aportaciones no dinerarias.»
    [RDL:2023:5 art. 76] «El informe de experto independiente en la cesión global tendrá carácter facultativo.»
    [RDL:2023:5 art. 68] «Cuando las sociedades que participen en la escisión sean anónimas o comanditarias por acciones» the expert reports on a split, «No obstante lo establecido en el apartado anterior, los administradores de todas las sociedades que participan en la escisión podrán solicitar» one report for all, «sin perjuicio de su necesidad en cuanto a la valoración del patrimonio aportado en relación al capital de las sociedades beneficiarias» when all members do without it. -/
def transformationExpert (into : Kind) : ExpertReport := if into.stockRules then .capitalOnly else .none

/-- [RDL:2023:5 art. 25] «Si el tipo social en que se transforma la sociedad exige el desembolso íntegro del capital social, habrá de procederse al desembolso con carácter previo al acuerdo de transformación o, en su caso, a una reducción de capital con finalidad de condonación de dividendos pasivos.» From S.A. to S.L.
    [RDL:2023:5 art. 58] «Sólo podrá acordarse la escisión si las acciones o las aportaciones de los socios a la sociedad que se escinde se encuentran íntegramente desembolsadas.» -/
def unpaidSharesBlock (o : Operation) (into : Kind) (unpaid : NatCents) : Bool :=
  decide (0 < unpaid) && match o with
    | .transformation => decide (into = .limited)
    | .totalSplit | .partialSplit | .segregation => true
    | _ => false

/-! ## Exchange of shares -/

/-- Cash beside shares. [RDL:2023:5 art. 36] «el tipo de canje de las acciones, participaciones o cuotas de las sociedades que participan en la misma debe establecerse sobre la base del valor razonable de su patrimonio» «una compensación en dinero que no exceda del diez por ciento del valor nominal de las acciones, de las participaciones o del valor contable de las cuotas atribuidas»
    [RDL:2023:5 art. 35] «en proporción a su respectiva participación en aquellas sociedades» -/
def cashAllowed (cash nominalGiven : NatCents) : Bool := decide (10 * cash ≤ nominalGiven)

/-- [RDL:2023:5 art. 37] «no podrán canjearse por acciones, participaciones o cuotas de la sociedad resultante de la fusión y, en su caso, deberán ser amortizadas o extinguidas» -/
def exchanged (heldByMergingCompanies : Bool) : Bool := !heldByMergingCompanies

/-! ## Protection of members -/

/-- How a member voted. -/
inductive Vote where
  | inFavour
  | against
  | abstained
  | absent
  | withoutVote
  deriving DecidableEq, Repr

/-- Whether the operation gives the right to sell one's shares to the company. `ninetyWithoutReports`: absorption of a company held to ninety per cent without the reports. [RDL:2023:5 art. 12] «podrán ejercitarlo siempre que hayan votado en contra de la aprobación del correspondiente proyecto o sean titulares de acciones o participaciones sin voto. En concreto, los socios dispondrán de este derecho en las transformaciones internas, en las fusiones por
    absorción de sociedad participada al 90% cuando no se elaboren los informes de administradores y de expertos sobre el proyecto de fusión y en las operaciones transfronterizas cuando vayan a quedar sometidos a una ley extranjera.» -/
def maySell (o : Operation) (ninetyWithoutReports crossBorder comesUnderForeignLaw : Bool) (v : Vote) : Bool :=
  (decide (o = .transformation) && !crossBorder || decide (o = .merger) && ninetyWithoutReports || crossBorder && comesUnderForeignLaw) &&
    (decide (v = .against) || decide (v = .withoutVote))

/-- Whether he may claim that the exchange ratio is too low. [RDL:2023:5 art. 49] «pueden impugnarla y reclamar un pago en efectivo ante el Juzgado de lo Mercantil del domicilio social, cuya competencia será exclusiva, o el tribunal arbitral estatutariamente previsto, siempre que no hayan votado a favor de la aprobación del acuerdo de fusión o no tengan derecho de voto, dentro del plazo de dos meses desde la fecha de publicación del acuerdo de la
    junta general»
    [RDL:2023:5 art. 63] «La escisión se regirá por las normas establecidas para la fusión en este real decreto-ley, con las salvedades contenidas en este capítulo» -/
def mayClaimRatio (o : Operation) (v : Vote) (published claimed : Date) : Bool :=
  (match o with | .merger | .totalSplit | .partialSplit => true | _ => false) && decide (v ≠ .inFavour) && decide (claimed ≤ civilExpiry published (.months 2))

/-- FINDING: who stayed away or abstained can claim a better exchange ratio but cannot sell his shares, and the companies act gives withdrawal for other changes to all who did not vote in favour (`Withdrawal.mayWithdraw`). In a transformation only a vote against opens the way out: the member who could not come to the meeting stays in. -/
theorem absent_member_is_bound (v : Vote) (p c : Date) (h : c ≤ civilExpiry p (.months 2)) :
    (v = .absent ∨ v = .abstained) → (maySell .transformation false false false v = false ∧ mayClaimRatio .merger v p c = true) := by
  intro hv; rcases hv with rfl | rfl <;> simp [maySell, mayClaimRatio, h]

/-- An ordinary merger inside Spain gives nobody the right to leave. -/
theorem no_exit_from_ordinary_merger (v : Vote) (f : Bool) : maySell .merger false false f v = false := by simp [maySell]

/-- Terms of the sale. [RDL:2023:5 art. 12] «deberán comunicarlo a la sociedad en el plazo de 20 días desde la fecha de la junta general que haya aprobado el acuerdo de modificación estructural» «se abonará dentro del plazo de dos meses a contar desde la fecha en que surta efecto la modificación» «dentro del plazo de dos meses desde la fecha en que hayan recibido o hubieran debido recibir la compensación inicial» for a claim that it is too low. -/
def saleNoticeUntil (meeting : Date) : Date := civilExpiry meeting (.days 20)
def compensationPaidBy (effective : Date) : Date := civilExpiry effective (.months 2)
def compensationClaimUntil (receivedOrDue : Date) : Date := civilExpiry receivedOrDue (.months 2)

/-- Whether a complaint can upset the resolution. [RDL:2023:5 art. 11] «No constituirán por sí solos, individual o conjuntamente, motivos de impugnación del acuerdo de modificación estructural» the price for the shares, the ratio and the information on them.
    [RDL:2023:5 art. 16] «No podrá declararse la nulidad de una modificación estructural una vez inscrita. Quedan a salvo las acciones resarcitorias que correspondan a socios y terceros.» «También queda a salvo la aplicación de las disposiciones de derecho penal, de prevención y lucha contra la financiación del terrorismo y de derecho laboral y tributario» «Asimismo, queda a salvo la legislación especial relativa al acceso, cesión o comunicación de información de naturaleza tributaria». -/
def mayBeAnnulled (registered onlyAboutPriceOrRatio : Bool) : Bool := !registered && !onlyAboutPriceOrRatio

/-! ## Creditors -/

/-- [RDL:2023:5 art. 13] «Los acreedores cuyos créditos hayan nacido con anterioridad a la publicación del correspondiente proyecto, aun no hayan vencido en el momento de dicha publicación, que no estén conformes con las garantías ofrecidas o con la falta de ellas en aquel proyecto y hayan notificado a la sociedad su disconformidad, podrán, dentro del plazo de 1 mes para las operaciones internas y 3 meses para las transfronterizas a partir de dicha
    publicación» Bondholders likewise, «salvo que la modificación estructural hubiere sido aprobada por la asamblea de obligacionistas». An expert whom the creditor asks for is paid by the company, «salvo que esta hubiera hecho la declaración sobre la situación financiera», the security is adequate or the claim fails.
    Where the plan need not be published, `published` is the day on which the resolution was published or told to the creditor. [RDL:2023:5 art. 13] «En los casos en que no sea necesaria la publicación del proyecto de fusión, la fecha de nacimiento del crédito a los efectos de la protección de los acreedores deberá ser anterior a la fecha de publicación del acuerdo de fusión»
    [RDL:2023:5 art. 32] «En las transformaciones internas no serán aplicables las disposiciones comunes sobre protección de acreedores.» -/
def creditorMayAct (o : Operation) (crossBorder toldCompany : Bool) (claimSince due published acts : Date) : Bool :=
  !(decide (o = .transformation) && !crossBorder) && toldCompany && decide (claimSince < published) && decide (published < due) &&
    decide (acts ≤ civilExpiry published (.months (if crossBorder then 3 else 1)))

/-- Last day to ask the registrar for an expert where none has reported on the securities. [RDL:2023:5 art. 13] «Solicitar del Registrador Mercantil que nombre un experto independiente en el plazo de cinco días, dentro del plazo de 3 meses desde la publicación del proyecto, si no se ha emitido informe de experto independiente sobre las garantías» -/
def expertRequestUntil (published : Date) : Date := civilExpiry published (.months 3)

/-- FINDING: inside Spain the first sentence of art. 13 gives the creditor one month for every step, among them the request for an expert, for which number 3 gives three months. A request in the second month is late by the one and in time by the other. -/
theorem one_month_or_three :
    creditorMayAct .merger false true ⟨2026, 1, 1⟩ ⟨2027, 1, 1⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 15⟩ = false ∧ (⟨2026, 10, 15⟩ : Date) ≤ expertRequestUntil ⟨2026, 9, 1⟩ := by decide

/-- What the creditor must prove. [RDL:2023:5 art. 14] «deberán demostrar que la satisfacción de sus derechos está en riesgo debido a la modificación estructural y que no han obtenido garantías adecuadas de la sociedad. Se presumirá, salvo prueba en contrario, que las garantías son adecuadas o necesarias cuando el informe de experto independiente haya constatado esa adecuación o la sociedad haya emitido la declaración sobre la situación financiera»
    [RDL:2023:5 art. 15] «no conoce ningún motivo por el que la sociedad, después de que la operación surta efecto, no pueda responder de sus obligaciones al vencimiento de estas» The declaration shows the state at a date not more than a month before its publication. -/
def securityGranted (atRisk inadequate : Finding) : Option Bool :=
  match atRisk, inadequate with
  | .denied, _ | _, .denied => some false
  | .established, .established => some true
  | _, _ => none

/-- A creditor cannot stop the operation. [RDL:2023:5 art. 13] «El ejercicio de los derechos previstos en este artículo no paralizará la operación de modificación estructural ni impedirá su inscripción en el Registro Mercantil.»
    In a reduction of the capital of an S.A. he can (`CapitalChanges.reductionMayProceed`). -/
def creditorBlocks (_objection : Bool) : Bool := false

/-- Members with personal liability for old debts. [RDL:2023:5 art. 32] «Salvo que los acreedores sociales hayan consentido expresamente la transformación, subsistirá la responsabilidad de los socios que respondían personalmente de las deudas de la sociedad transformada por las deudas sociales contraídas con anterioridad a la transformación de la sociedad. Esta responsabilidad prescribirá a los cinco años a contar desde la publicación de la transformación»
    «responderán en la misma forma de las deudas anteriores a la transformación» those who become liable by it.
    [RDL:2023:5 art. 52] «Salvo que los acreedores sociales hayan consentido de modo expreso la fusión, los socios responsables personalmente de las deudas de las sociedades que se extingan por la fusión contraídas con anterioridad a esa fusión, continuarán respondiendo de esas deudas. Esta responsabilidad prescribirá a los cinco años a contar desde la publicación de la fusión» -/
def oldPartnerLiable (debtBefore creditorConsented : Bool) (published today : Date) : Bool := debtBefore && !creditorConsented && decide (today ≤ civilExpiry published (.years 5))

/-- Joint liability after a split, up to the net assets that each received or kept. [RDL:2023:5 art. 70] «Sin perjuicio de lo dispuesto en las disposiciones comunes sobre protección de acreedores» «responderán solidariamente todas las sociedades beneficiarias hasta el importe de los activos netos atribuidos a cada una de ellas en la escisión y, si subsistiera, la propia sociedad escindida, hasta el importe de los activos netos que permanezcan en ella» For debts born before the publication of the plan and not due then; the same in a global transfer.
    [RDL:2023:5 art. 79] «Sin perjuicio de lo establecido en las disposiciones comunes sobre protección de acreedores» «responderán solidariamente los demás cesionarios, hasta el límite del activo neto atribuido a cada uno de ellos en la cesión» -/
def jointLiability (unpaidDebt netAssets : NatCents) (bornBefore dueAlready : Bool) : NatCents := if bornBefore && !dueAlready then min unpaidDebt netAssets else 0

theorem liability_within_assets (d n : NatCents) (a b : Bool) : jointLiability d n a b ≤ n := by
  unfold jointLiability; split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- Start of the five years after which a liability ends. -/
inductive Start where
  | publicationInGazette
  | notSaid
  deriving DecidableEq, Repr

/-- [RDL:2023:5 art. 70] «La responsabilidad solidaria de las sociedades participantes en la escisión o segregación prescribirá los cinco años.»
    [RDL:2023:5 art. 79] «La responsabilidad solidaria de los cesionarios y los socios prescribirá a los cinco años.» -/
def limitationStart : Operation → Start
  | .transformation | .merger => .publicationInGazette
  | .totalSplit | .partialSplit | .segregation | .globalTransfer => .notSaid

/-- FINDING: for split and global transfer the text gives five years but not from which day, while for transformation and merger it names the publication in the gazette of the register. -/
theorem split_term_without_start (o : Operation) : limitationStart o = .notSaid ↔ o ≠ .transformation ∧ o ≠ .merger := by cases o <;> decide

/-! ## Simplified absorption -/

/-- Share, in basis points, that the absorbing company holds of the absorbed. -/
inductive Holding where
  | direct (bp : BasisPoints)
  /-- All of it, through other companies. -/
  | allIndirect
  deriving DecidableEq, Repr

/-- [RDL:2023:5 art. 53] «Cuando la sociedad absorbente fuera titular de forma directa o indirecta de todas las acciones o participaciones sociales en que se divida el capital de la sociedad o sociedades» «La aprobación de la fusión por las juntas generales de la sociedad o sociedades absorbidas.» is not needed. The same between two daughters of one member.
    [RDL:2023:5 art. 56] «a la fusión, en cualquiera de sus clases, de sociedades íntegramente participadas de forma directa o indirecta por el mismo socio» -/
def absorbedMeetingNeeded : Holding → Bool
  | .direct bp => decide (bp < 10000)
  | .allIndirect => false

/-- [RDL:2023:5 art. 55] «Cuando la sociedad absorbente fuera titular directa del noventa por ciento o más del capital social de la sociedad o de las sociedades anónimas o de responsabilidad limitada que vayan a ser objeto de absorción, no será necesaria la aprobación de la fusión por la junta general de la sociedad absorbente» «siempre que con un mes de antelación como mínimo a la fecha prevista para la celebración de la junta o juntas de las sociedades absorbidas» the plan was published; «cuando, dentro de los quince días siguientes a la publicación del último de los anuncios a los que se refiere el
    apartado anterior, lo soliciten socios que representen, al menos, el uno por ciento del capital social» -/
def absorbingMeetingNeeded (h : Holding) (publishedAMonthBefore onePercentAsked : Bool) : Bool :=
  onePercentAsked || !publishedAMonthBefore || match h with | .direct bp => decide (bp < 9000) | .allIndirect => true

/-- [RDL:2023:5 art. 53] «será siempre necesario el informe de expertos» where all is held through others.
    [RDL:2023:5 art. 54] «no serán necesarios los informes de administradores y de expertos sobre el proyecto de fusión, siempre que en éste se ofrezca por la sociedad absorbente a los socios de las sociedades absorbidas la adquisición de sus acciones o participaciones sociales, estimadas en su valor razonable, dentro del plazo de dos meses a contar desde la fecha de la inscripción de la absorción» -/
def expertsWaived (h : Holding) (offersToBuyMinority : Bool) : Bool :=
  match h with
  | .direct bp => decide (10000 ≤ bp) || (decide (9000 ≤ bp) && offersToBuyMinority)
  | .allIndirect => false

theorem absorption_steps :
    absorbedMeetingNeeded (.direct 10000) = false ∧ absorbingMeetingNeeded (.direct 10000) true false = false ∧
    absorbedMeetingNeeded (.direct 9500) = true ∧ absorbingMeetingNeeded (.direct 9500) true false = false ∧ expertsWaived (.direct 9500) false = false ∧
    absorbingMeetingNeeded .allIndirect true false = true ∧ absorbingMeetingNeeded (.direct 8999) true false = true ∧ absorbingMeetingNeeded (.direct 9500) false false = true := by decide

/-- Time that the notice promises to the minority of one per cent, and the time it really has. -/
def noticeTerm (published : Date) : Date := civilExpiry published (.months 1)
def requestTerm (lastPublished : Date) : Date := civilExpiry lastPublished (.days 15)

/-- FINDING: art. 55 has two terms for the same request. The notice must tell the minority that it has one month, but the directors are bound to call the meeting only if asked within fifteen days. Who trusts the notice and asks on the twentieth day comes too late under the third paragraph. Reading adopted: the month of the notice is a term for the request; the words could also be read as a term for holding the meeting.
    [RDL:2023:5 art. 55] «en el plazo de un mes desde la publicación del proyecto en los términos establecidos en este real decreto-ley» -/
theorem two_terms_for_one_request : requestTerm ⟨2026, 9, 1⟩ = ⟨2026, 9, 16⟩ ∧ noticeTerm ⟨2026, 9, 1⟩ = ⟨2026, 10, 1⟩ := by decide

/-! ## Simplified split; global transfer -/

/-- [RDL:2023:5 art. 71] «si las acciones, participaciones o cuotas de cada una de las nuevas sociedades se atribuyen a los socios de la sociedad que se escinde proporcionalmente a los derechos que tenían en el capital de ésta, no serán necesarios el informe de los administradores sobre el proyecto de escisión ni el informe de expertos independientes, así como tampoco el balance de escisión» In a segregation to new or wholly owned companies neither report is needed, «salvo en lo referente a si el patrimonio aportado por las sociedades que se extinguen es igual, al menos, al capital de la nueva sociedad» if it is an S.A. -/
def splitReportsWaived (newCompanies proportional : Bool) : Bool := newCompanies && proportional

/-- [RDL:2023:5 art. 77] «La cesión global habrá de ser acordada necesariamente por la junta general de la sociedad cedente» «No será necesario el acuerdo de la junta general de la sociedad o sociedades cesionarias, bastando el acuerdo del consejo de administración, salvo que la cesión global tenga por objeto la adquisición de los activos esenciales.»
    [RDL:2023:5 art. 72] «La sociedad cedente quedará extinguida si la contraprestación fuese recibida total y directamente por los socios.» -/
def acquirerMeetingNeeded (essentialAssets : Bool) : Bool := essentialAssets
def transferorExtinct (allPaidDirectlyToMembers : Bool) : Bool := allPaidDirectlyToMembers

/-- Day of effect: the entry in the register, not the resolution or the deed. [RDL:2023:5 art. 16] «la eficacia de la modificación estructural se producirá desde la fecha de su inscripción en el Registro Mercantil» -/
def effectiveSince (entry : Option Date) : Option Date := entry

/-! ## Certificate for operations across the border -/

/-- [RDL:2023:5 art. 90] «se pronunciará sobre el certificado previo en el plazo de tres meses»
    A complex case may take longer: «Cuando, debido a la complejidad de la operación, no sea posible realizar dicho control en los plazos establecidos en el párrafo anterior, el Registrador Mercantil notificará a la sociedad los motivos de cualquier retraso antes del vencimiento de dichos plazos.»
    [RDL:2023:5 art. 91] «se ampliará por un máximo de tres meses más si a resultas de la documentación e información presentadas el Registrador Mercantil tuviera sospechas fundadas de que la operación sometida se realiza con fines abusivos o fraudulentos»
    [RDL:2023:5 art. 92] «El plazo de vigencia del certificado previo será de seis meses, prorrogable por causa justificada a juicio del Registrador Mercantil por seis meses más.» «en el plazo máximo de dos meses desde su notificación» to go to court against a refusal. -/
def certificateDecidedBy (filed : Date) (foundedSuspicion : Bool) : Date := civilExpiry filed (.months (if foundedSuspicion then 6 else 3))
def certificateValidUntil (issued : Date) (extended : Bool) : Date := civilExpiry issued (.months (if extended then 12 else 6))

end SpanishLaw.Business.StructuralChanges
