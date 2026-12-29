import SpanishLaw.Core.Money
import SpanishLaw.Core.Days
import SpanishLaw.Core.Months

/-!
# Capital companies: types, smallest capital, formation, single member, registration, nullity

The *sociedad de responsabilidad limitada* (S.L.), the *sociedad anónima* (S.A.) and the *sociedad comanditaria por acciones*. Contributions
and payment are in `Business/Contributions`, statutory freedom and agreements of members in `Business/ShareholderAgreements`.

COVERS RDLEG:2010:1 1-57
LEFT OUT RDLEG:2010:1 2, 7, 8, 10, 18: commercial character, identity of names, nationality, choice of third parties, groups (defined in the Commercial Code)
LEFT OUT RDLEG:2010:1 20-bis, 40-bis, 40-quater, 40-quinquies: definitions, forms, hours of the registry and personal appearance in the formation online
LEFT OUT RDLEG:2010:1 40-ter: control by notary and registrar
LEFT OUT RDLEG:2010:1 28, 29: see `Business/ShareholderAgreements`
LEFT OUT RDLEG:2010:1 31, 35, 40, 57: powers to file, publication by the registrar, request for dissolution, effects of nullity on third parties
LEFT OUT RDLEG:2010:1 41-55: formation of an S.A. by public subscription, under the supervision of the securities commission
-/

namespace SpanishLaw.Business.Companies

open SpanishLaw.Core

/-! ## Types and smallest capital -/

inductive Kind where
  /-- *Sociedad de responsabilidad limitada*, S.L. -/
  | limited
  /-- *Sociedad anónima*, S.A. -/
  | stock
  /-- *Sociedad comanditaria por acciones*. -/
  | partnershipByShares
  deriving DecidableEq, Repr

/-- Whether the rules of the S.A. govern. [RDLEG:2010:1 art. 3] «Las sociedades comanditarias por acciones se regirán por las normas
    específicamente aplicables a este tipo social y, en lo que no esté en ellas previsto, por lo establecido en esta ley para las sociedades
    anónimas.» Banks, insurers, sports companies and others have laws of their own: «en cuanto no se rijan por disposición legal que les sea
    específicamente aplicable» -/
def Kind.stockRules : Kind → Bool
  | .limited => false
  | .stock | .partnershipByShares => true

/-- [RDLEG:2010:1 art. 4] «El capital de la sociedad de responsabilidad limitada no podrá ser inferior a un euro» «El capital social de la
    sociedad anónima no podrá ser inferior a sesenta mil euros» -/
def Kind.minimumCapital (k : Kind) : NatCents := if k.stockRules then euros 60000 else euros 1

/-- Whether a deed of formation or of a change of capital may be authorised. [RDLEG:2010:1 art. 5] «No se autorizarán escrituras de constitución de
    sociedad de capital que tengan una cifra de capital social inferior al legalmente establecido, ni escrituras de modificación del capital
    social que lo dejen reducido por debajo de dicha cifra, salvo que sea consecuencia del cumplimiento de una ley.» The exception is for
    changes of an existing capital. -/
def deedAllowed (k : Kind) (capital : NatCents) (changeRequiredByLaw : Bool) : Bool :=
  decide (k.minimumCapital ≤ capital) || changeRequiredByLaw

/-- The threshold of the special rules for a limited company with little capital. -/
def smallCapital : NatCents := euros 3000

/-- What must at least go to the legal reserve of an S.L. with less than 3 000 euros. [RDLEG:2010:1 art. 4] «Mientras el capital de las
    sociedades de responsabilidad limitada no alcance la cifra de tres mil euros, se aplicarán las siguientes reglas: Deberá destinarse a la
    reserva legal una cifra al menos igual al 20 por ciento del beneficio hasta que dicha reserva junto con el capital social alcance el importe
    de tres mil euros.» Fractions of a cent are rounded up («al menos»). -/
def smallCapitalReserve (capital reserve profit : NatCents) : NatCents :=
  if capital < smallCapital then min ((profit + 4) / 5) (smallCapital - (capital + reserve)) else 0

/-- What the members owe together, jointly and severally, when such a company is wound up and its assets do not cover its debts.
    [RDLEG:2010:1 art. 4] «En caso de liquidación, voluntaria o forzosa, si el patrimonio de la sociedad fuera insuficiente para atender el pago de
    las obligaciones sociales, los socios responderán solidariamente de la diferencia entre el importe de tres mil euros y la cifra del capital
    suscrito.» Reading adopted: they pay no more than what is missing for the creditors. -/
def membersOwe (capital assets debts : NatCents) : NatCents := min (debts - assets) (smallCapital - capital)

/-- The duty never takes reserve and capital together above 3 000 euros. -/
theorem reserve_stops (c r p : NatCents) (h : c + r ≤ smallCapital) : c + r + smallCapitalReserve c r p ≤ smallCapital := by
  unfold smallCapitalReserve NatCents at *
  split <;> omega

/-- With 3 000 euros of capital neither rule applies any more. -/
theorem no_small_rules_from_3000 (c r p a d : NatCents) (h : smallCapital ≤ c) :
    smallCapitalReserve c r p = 0 ∧ membersOwe c a d = 0 := by
  unfold smallCapitalReserve membersOwe NatCents at *
  exact ⟨by split <;> omega, by omega⟩

/-- FINDING: the reserve that art. 4 makes the company build up does not lower the liability that the same article puts on the members, which
    is measured on the capital alone. With one euro of capital and the reserve complete (2 999 euros) nothing more is owed to the reserve, yet the
    members are liable for 2 999 euros; only an increase of the capital frees them. -/
theorem full_reserve_does_not_free_members :
    smallCapitalReserve (euros 1) (euros 2999) (euros 10000) = 0 ∧ membersOwe (euros 1) 0 (euros 50000) = euros 2999 := by decide

/-- More capital never raises the liability. -/
theorem membersOwe_antitone (c c' a d : NatCents) (h : c ≤ c') : membersOwe c' a d ≤ membersOwe c a d := by
  unfold membersOwe NatCents at *; omega

/-- [RDLEG:2010:1 art. 1] «uno de los cuales, al menos, responderá personalmente de las deudas sociales como socio colectivo» In the other two types
    the members «no responderán personalmente de las deudas sociales». -/
def Kind.needsUnlimitedPartner (k : Kind) : Bool := decide (k = .partnershipByShares)

/-! ## Name, seat, website -/

/-- Words of which one must be in the name. [RDLEG:2010:1 art. 6] «“Sociedad de Responsabilidad Limitada”, “Sociedad Limitada” o sus abreviaturas
    “S.R.L.” o “S.L.”.» «“Sociedad Anónima” o su abreviatura “S.A.”.» «“Sociedad comanditaria por acciones” o su abreviatura “S. Com. por A.”.» -/
def Kind.nameWords : Kind → List String
  | .limited => ["Sociedad de Responsabilidad Limitada", "Sociedad Limitada", "S.R.L.", "S.L."]
  | .stock => ["Sociedad Anónima", "S.A."]
  | .partnershipByShares => ["Sociedad comanditaria por acciones", "S. Com. por A."]

theorem names_tell_types_apart (k l : Kind) (h : k ≠ l) : k.nameWords.all (fun w => !l.nameWords.contains w) = true := by
  cases k <;> cases l <;> first | exact absurd rfl h | decide

/-- Where the company may have its seat. [RDLEG:2010:1 art. 9] «Las sociedades de capital fijarán su domicilio dentro del territorio español en el
    lugar en que se halle el centro de su efectiva administración y dirección, o en el que radique su principal establecimiento o explotación.» -/
def seatAllowed (inSpain centreOfManagement mainEstablishment : Bool) : Bool := inSpain && (centreOfManagement || mainEstablishment)

/-- Who decides on branches. [RDLEG:2010:1 art. 11] «Salvo disposición contraria de los estatutos, el órgano de administración será competente
    para acordar la creación, la supresión o el traslado de las sucursales.» -/
def directorsDecideOnBranches (statutesSayOtherwise : Bool) : Bool := !statutesSayOtherwise

inductive WebsiteStep where
  | create
  | modifyMoveOrClose
  deriving DecidableEq, Repr

/-- Whether the directors may decide on the corporate website alone. [RDLEG:2010:1 art. 11-bis] «La creación de una página web corporativa deberá
    acordarse por la junta general de la sociedad.» «Salvo disposición estatutaria en contrario, la modificación, el traslado o la supresión de la
    página web de la sociedad será competencia del órgano de administración.» -/
def directorsDecideOnWebsite (s : WebsiteStep) (statutesSayOtherwise : Bool) : Bool :=
  decide (s = .modifyMoveOrClose) && !statutesSayOtherwise

/-- Whether what is put on the website has legal effect on day `d`. [RDLEG:2010:1 art. 11-bis] «Hasta que la publicación de la página web en el
    "Boletín Oficial del Registro Mercantil" tenga lugar, las inserciones que realice la sociedad en la página web no tendrán efectos
    jurídicos.» -/
def websiteEffective (publishedInGazette : Option Date) (d : Date) : Bool :=
  match publishedInGazette with
  | none => false
  | some p => decide (p ≤ d)

/-- Whether a meeting may be held after the website failed. [RDLEG:2010:1 art. 11-ter] «Si la interrupción de acceso a la página web fuera superior a
    dos días consecutivos o cuatro alternos, no podrá celebrarse la junta general que hubiera sido convocada para acordar sobre el asunto a que se
    refiera el documento inserto en esa página, salvo que el total de días de publicación efectiva fuera igual o superior al término exigido por la
    ley.» The directors answer for the damage «salvo que la interrupción se deba a caso fortuito o de fuerza mayor». -/
def meetingAfterInterruption (consecutiveDays separateDays effectiveDays requiredDays : Nat) : Bool :=
  (decide (consecutiveDays ≤ 2) && decide (separateDays ≤ 4)) || decide (requiredDays ≤ effectiveDays)

/-- [RDLEG:2010:1 art. 11-quater] «podrán realizarse por medios electrónicos siempre que dichas comunicaciones hubieran sido aceptadas por el socio» -/
def electronicNoticeAllowed (acceptedByMember : Bool) : Bool := acceptedByMember

/-! ## Single member -/

/-- [RDLEG:2010:1 art. 12] «Se consideran propiedad del único socio las participaciones sociales o las acciones que pertenezcan a la sociedad
    unipersonal.» The own shares of the company thus count as his. -/
def hasSingleMember (heldByOne heldByCompany total : Nat) : Bool := decide (0 < heldByOne) && decide (heldByOne + heldByCompany = total)

/-- A company in the hands of a single member since `since`; `registered` is the day on which this was entered in the register, `ended` the day on
    which a second member came. -/
structure SingleMember where
  /-- Owned by the State, a region, a local body or an entity that depends on them. -/
  publicOwner : Bool
  since : Date
  registered : Option Date
  ended : Option Date

/-- Whether the single member answers with everything he has for a debt contracted on `debt`, asked on `today`.
    [RDLEG:2010:1 art. 14] «Transcurridos seis meses desde la adquisición por la sociedad del carácter unipersonal sin que esta circunstancia se
    hubiere inscrito en el Registro Mercantil, el socio único responderá personal, ilimitada y solidariamente de las deudas sociales contraídas
    durante el período de unipersonalidad.» «Inscrita la unipersonalidad, el socio único no responderá de las deudas contraídas con
    posterioridad.» The text does not say whether a single membership that ended within the six months counts; read literally it does, since the six months run
    from the acquisition of that state.
    [RDLEG:2010:1 art. 17] «no serán de aplicación lo establecido en el apartado segundo del artículo 13, el artículo 14 y los apartados 2 y 3 del
    artículo 16» Reading adopted: a debt of the day of registration is no later one. -/
def SingleMember.answersFor (c : SingleMember) (debt today : Date) : Bool :=
  let limit := civilExpiry c.since (.months 6)
  !c.publicOwner && decide (limit < today) && decide (c.since ≤ debt) &&
    (match c.ended with | none => true | some e => decide (debt < e)) &&
    (match c.registered with | none => true | some r => decide (limit < r) && decide (debt ≤ r))

/-- Registration within six months excludes the liability altogether, also for debts older than the registration. -/
theorem registration_in_time_frees (c : SingleMember) (r debt today : Date) (h : c.registered = some r)
    (hr : r ≤ civilExpiry c.since (.months 6)) : c.answersFor debt today = false := by
  have : ¬ civilExpiry c.since (.months 6) < r := by
    intro lt; exact absurd (Date.lt_of_lt_of_le lt hr) (Int.lt_irrefl _)
  simp [SingleMember.answersFor, h, this]

/-- The liability reaches back: a debt of the first month, free during the six months, burdens the member once they are over. A late
    registration helps only for later debts. -/
theorem liability_reaches_back :
    (SingleMember.mk false ⟨2026, 1, 10⟩ none none).answersFor ⟨2026, 2, 1⟩ ⟨2026, 7, 10⟩ = false ∧
    (SingleMember.mk false ⟨2026, 1, 10⟩ none none).answersFor ⟨2026, 2, 1⟩ ⟨2026, 7, 11⟩ = true ∧
    (SingleMember.mk false ⟨2026, 1, 10⟩ (some ⟨2026, 9, 1⟩) none).answersFor ⟨2026, 2, 1⟩ ⟨2026, 10, 1⟩ = true ∧
    (SingleMember.mk false ⟨2026, 1, 10⟩ (some ⟨2026, 9, 1⟩) none).answersFor ⟨2026, 9, 2⟩ ⟨2026, 10, 1⟩ = false ∧
    (SingleMember.mk true ⟨2026, 1, 10⟩ none none).answersFor ⟨2026, 2, 1⟩ ⟨2026, 10, 1⟩ = false := by decide

/-- Whether the papers of the company must say that it has a single member. [RDLEG:2010:1 art. 13] «En tanto subsista la situación de
    unipersonalidad, la sociedad hará constar expresamente su condición de unipersonal en toda su documentación, correspondencia, notas de pedido y
    facturas, así como en todos los anuncios que haya de publicar por disposición legal o estatutaria.» Not for companies of public owners. -/
def mustShowSingleMember (singleMember publicOwner : Bool) : Bool := singleMember && !publicOwner

/-- [RDLEG:2010:1 art. 15] «Las decisiones del socio único se consignarán en acta, bajo su firma o la de su representante» -/
def soleDecisionInForm (inMinutes signedByMemberOrProxy : Bool) : Bool := inMinutes && signedByMemberOrProxy

/-- A contract between the single member and the company. -/
structure OwnContract where
  written : Bool
  /-- Copied into the special book of the company. -/
  inBook : Bool
  /-- Named in the annual report, which was deposited according to law. -/
  inDepositedReport : Bool

/-- [RDLEG:2010:1 art. 16] «Los contratos celebrados entre el socio único y la sociedad deberán constar por escrito o en la forma documental que exija la
    ley de acuerdo con su naturaleza, y se transcribirán a un libro-registro de la sociedad» -/
def OwnContract.inOrder (k : OwnContract) : Bool := k.written && k.inBook && k.inDepositedReport

/-- Whether the contract can be held against the estate if one of the two is insolvent. [RDLEG:2010:1 art. 16] «no serán oponibles a la masa
    aquellos contratos comprendidos en el apartado anterior que no hayan sido transcritos al libro-registro y no se hallen referenciados en la memoria
    anual o lo hayan sido en memoria no depositada con arreglo a la ley» Reading adopted, close to the word *y*: the contract is lost only if both the
    book and a deposited report are missing. -/
def OwnContract.holdsInInsolvency (k : OwnContract) (publicOwner : Bool) : Bool := publicOwner || k.inBook || k.inDepositedReport

/-- FINDING: the article demands both the entry in the book and the mention in the report, but its sanction, joined by *y*, is reached only when
    both are missing. A contract that breaks one of the two duties holds in the insolvency. This rests on reading *y* literally. -/
theorem one_breach_without_sanction (written : Bool) :
    (OwnContract.mk written true false).inOrder = false ∧
    (OwnContract.mk written true false).holdsInInsolvency false = true := by cases written <;> decide

/-- Last day of the liability for advantages. [RDLEG:2010:1 art. 16] «Durante el plazo de dos años a contar desde la fecha de celebración de los
    contratos a que se refiere el apartado primero, el socio único responderá frente a la sociedad de las ventajas que directa o indirectamente haya
    obtenido en perjuicio de ésta» `none` for public owners. -/
def advantageLiabilityUntil (publicOwner : Bool) (signed : Date) : Option Date :=
  if publicOwner then none else some (civilExpiry signed (.years 2))

/-! ## Deed and statutes -/

/-- [RDLEG:2010:1 art. 19] «Las sociedades de capital se constituyen por contrato entre dos o más personas o, en caso de sociedades unipersonales, por
    acto unilateral.»
    [RDLEG:2010:1 art. 20] «La constitución de las sociedades de capital exigirá escritura pública, que deberá inscribirse en el Registro
    Mercantil.»
    [RDLEG:2010:1 art. 21] «deberá ser otorgada por todos los socios fundadores, sean personas físicas o jurídicas, por sí o por medio de
    representante, quienes habrán de asumir la totalidad de las participaciones sociales o suscribir la totalidad de las acciones» -/
structure Formation where
  founders : Nat
  publicDeed : Bool
  signedByAllFounders : Bool
  sharesIssued : Nat
  sharesTaken : Nat

def Formation.valid (f : Formation) : Bool :=
  decide (0 < f.founders) && f.publicDeed && f.signedByAllFounders && decide (f.sharesTaken = f.sharesIssued)

/-- [RDLEG:2010:1 art. 22] «a) La identidad del socio o socios. b) La voluntad de constituir una sociedad de capital, con elección de un tipo social
    determinado. c) Las aportaciones que cada socio realice o, en el caso de las anónimas, se haya obligado a realizar, y la numeración de las
    participaciones o de las acciones atribuidas a cambio. d) Los estatutos de la sociedad. e) La identidad de la persona o personas que se
    encarguen inicialmente de la administración y de la representación de la sociedad.» -/
inductive DeedItem where
  | members | will | contributions | statutes | firstDirectors
  /-- [RDLEG:2010:1 art. 22] «Si la sociedad fuera anónima, la escritura de constitución expresará, además, la cuantía total, al menos aproximada, de los gastos de
      constitución» -/
  | formationCosts
  /-- [RDLEG:2010:1 art. 22] «Si la sociedad fuera de responsabilidad limitada, la escritura de constitución determinará el modo concreto en que inicialmente se
      organice la administración, si los estatutos prevén diferentes alternativas.» -/
  | chosenAdministration
  deriving DecidableEq, Repr

def requiredDeedItems (k : Kind) (statutesLeaveAlternatives : Bool) : List DeedItem :=
  [.members, .will, .contributions, .statutes, .firstDirectors] ++
    if k.stockRules then [.formationCosts] else if statutesLeaveAlternatives then [.chosenAdministration] else []

/-- [RDLEG:2010:1 art. 23] «a) La denominación de la sociedad. b) El objeto social, determinando las actividades que lo integran. c) El domicilio
    social. d) El capital social, las participaciones o las acciones en que se divida, su valor nominal y su numeración correlativa.» «e) El modo o
    modos de organizar la administración de la sociedad, el número de administradores o, al menos, el número máximo y el mínimo, así como el plazo de
    duración del cargo y el sistema de retribución, si la tuvieren.» «f) El modo de deliberar y adoptar sus acuerdos los órganos colegiados de la
    sociedad.» -/
inductive StatuteItem where
  | companyName | purpose | seat | capitalAndShares | administration | deliberation
  /-- [RDLEG:2010:1 art. 23] «la parte del valor nominal pendiente de desembolso, así como la forma y el plazo máximo en que satisfacerlo; y si las acciones están
      representadas por medio de títulos, o por medio de anotaciones en cuenta o mediante sistemas basados en tecnología de registros
      distribuidos» -/
  | unpaidPartAndForm
  /-- [RDLEG:2010:1 art. 23] «En las sociedades comanditarias por acciones se expresará, además, la identidad de los socios colectivos.» -/
  | unlimitedPartners
  deriving DecidableEq, Repr

def requiredStatuteItems (k : Kind) : List StatuteItem :=
  [.companyName, .purpose, .seat, .capitalAndShares, .administration, .deliberation] ++
    (if k.stockRules then [.unpaidPartAndForm] else []) ++ (if k.needsUnlimitedPartner then [.unlimitedPartners] else [])

def missing {α : Type} [DecidableEq α] (needed present : List α) : List α := needed.filter (fun x => !present.contains x)

/-- Statutes of an S.L. that forget how its board deliberates. -/
theorem missing_example :
    missing (requiredStatuteItems .limited) [.companyName, .seat, .purpose, .capitalAndShares, .administration] = [.deliberation] := by decide

/-- Of these items, whatever the statutes of an S.L. must name, those of an S.A. must name too, and those of a partnership by shares on top of it. (Within the item on capital an S.L.
    has a duty of its own: [RDLEG:2010:1 art. 23] «si fueran desiguales, los derechos que cada una atribuya a los socios y la cuantía o la extensión de estos».) -/
theorem statutes_grow (x : StatuteItem) :
    (x ∈ requiredStatuteItems .limited → x ∈ requiredStatuteItems .stock) ∧
    (x ∈ requiredStatuteItems .stock → x ∈ requiredStatuteItems .partnershipByShares) := by cases x <;> decide

/-- Whether the statutes must declare the regime of formation in steps. [RDLEG:2010:1 art. 23] «En el caso de las sociedades de responsabilidad limitada
    en régimen de formación sucesiva, en tanto la cifra de capital sea inferior al mínimo fijado en el artículo 4, los estatutos contendrán una
    expresa declaración de sujeción de la sociedad a dicho régimen.» -/
def mustDeclareSteps (capital : NatCents) : Bool := decide (capital < Kind.minimumCapital .limited)

/-- FINDING: since the minimum of art. 4 is one euro, no S.L. for which a deed can be authorised has to make this declaration; art. 4 bis, which held
    the regime, is repealed. The paragraph of art. 23 is dead, and it does not reach the companies below 3 000 euros, whose statutes need say
    nothing of the special rules. -/
theorem declaration_of_steps_is_dead (capital : NatCents) (h : deedAllowed .limited capital false = true) :
    mustDeclareSteps capital = false := by
  simp [deedAllowed, mustDeclareSteps] at *; omega

/-- [RDLEG:2010:1 art. 22-bis] «No podrá utilizarse el procedimiento íntegramente en línea cuando la aportación de los socios al capital social se realice
    mediante aportaciones que no sean dinerarias.» It is for S.L. only, «sin perjuicio de la posibilidad de utilizar cualquier otro tipo de
    procedimiento legalmente establecido».
    [RDLEG:2010:1 art. 40-ter] «Las aportaciones dinerarias serán efectuadas mediante un instrumento de pago electrónico de amplia disposición en la Unión
    Europea.» «No obstante, de acuerdo con lo establecido en el apartado 2 del artículo 62 no será necesario acreditar la realidad de las
    aportaciones dinerarias» -/
def onlineFormationAllowed (k : Kind) (contributionsInKind : NatCents) : Bool := decide (k = .limited) && decide (contributionsInKind = 0)

/-- [RDLEG:2010:1 art. 24] «Salvo disposición contraria de los estatutos, las operaciones sociales darán comienzo en la fecha de otorgamiento de la
    escritura de constitución.» «Los estatutos no podrán fijar una fecha anterior a la del otorgamiento de la escritura, excepto en el supuesto de
    transformación.» `none`: the clause is not allowed. -/
def operationsStart (deed : Date) (inStatutes : Option Date) (transformation : Bool) : Option Date :=
  match inStatutes with
  | none => some deed
  | some d => if deed ≤ d ∨ transformation = true then some d else none

/-- Last day of the financial year as month and day. [RDLEG:2010:1 art. 26] «A falta de disposición estatutaria se entenderá que el ejercicio social
    termina el treinta y uno de diciembre de cada año.» -/
def financialYearEnd (inStatutes : Option (Nat × Nat)) : Nat × Nat := inStatutes.getD (12, 31)

/-- [RDLEG:2010:1 art. 25] «Salvo disposición contraria de los estatutos, la sociedad tendrá duración indefinida.» -/
def companyEnds (inStatutes : Option Date) : Option Date := inStatutes

/-- Whether special rights of the founders of an S.A. are within the limits. [RDLEG:2010:1 art. 27] «no podrá exceder del diez por ciento de los
    beneficios netos obtenidos según balance, una vez deducida la cuota destinada a la reserva legal y por un período máximo de diez años» -/
def founderAdvantageAllowed (k : Kind) (advantage netProfit toLegalReserve : NatCents) (years : Nat) : Bool :=
  k.stockRules && decide (10 * advantage ≤ netProfit - toLegalReserve) && decide (years ≤ 10)

/-- Founders of an S.A. with a profit of 100 000 euros, of which 10 000 go to the reserve, may have 9 000 a year, not 10 000. -/
theorem founder_advantage_example :
    founderAdvantageAllowed .stock (euros 9000) (euros 100000) (euros 10000) 10 = true ∧
    founderAdvantageAllowed .stock (euros 10000) (euros 100000) (euros 10000) 10 = false ∧
    founderAdvantageAllowed .stock (euros 9000) (euros 100000) (euros 10000) 11 = false ∧
    founderAdvantageAllowed .limited (euros 1) (euros 100000) 0 1 = false := by decide

/-! ## Between deed and registration -/

/-- [RDLEG:2010:1 art. 32] «deberán presentar a inscripción en el Registro Mercantil la escritura de constitución en el plazo de dos meses desde la fecha
    del otorgamiento y responderán solidariamente de los daños y perjuicios que causaren por el incumplimiento de esta obligación» -/
def presentationDeadline (deed : Date) : Date := civilExpiry deed (.months 2)

/-- [RDLEG:2010:1 art. 33] «Con la inscripción la sociedad adquirirá la personalidad jurídica que corresponda al tipo social elegido.»
    [RDLEG:2010:1 art. 34] «Hasta la inscripción de la sociedad o, en su caso, del acuerdo de aumento de capital social en el Registro Mercantil, no
    podrán transmitirse las participaciones sociales, ni entregarse o transmitirse las acciones.» -/
def sharesTransferable (registered : Option Date) (d : Date) : Bool :=
  match registered with
  | none => false
  | some r => decide (r ≤ d)

/-- Whether the company has become irregular. [RDLEG:2010:1 art. 39] «Una vez verificada la voluntad de no inscribir la sociedad y, en cualquier caso,
    transcurrido un año desde el otorgamiento de la escritura sin que se haya solicitado su inscripción, se aplicarán las normas de la sociedad
    colectiva o, en su caso, las de la sociedad civil si la sociedad en formación hubiera iniciado o continuado sus operaciones.» -/
def irregular (deed : Date) (applied : Option Date) (willNotToRegister operating : Bool) (today : Date) : Bool :=
  let limit := civilExpiry deed (.years 1)
  operating && (willNotToRegister || (decide (limit < today) &&
    match applied with | none => true | some a => decide (limit < a)))

/-- An act for the company before it is registered. -/
inductive EarlyAct where
  /-- [RDLEG:2010:1 art. 37] «indispensables para la inscripción de la sociedad» -/
  | indispensable
  /-- [RDLEG:2010:1 art. 37] «realizados por los administradores dentro de las facultades que les confiere la escritura para la fase anterior a la
      inscripción» «Salvo que la escritura o los estatutos sociales dispongan otra cosa, si la fecha de comienzo de las operaciones coincide con el
      otorgamiento de la escritura fundacional, se entenderá que los administradores están facultados para el pleno desarrollo del objeto social» -/
  | byDirectorsWithinPowers
  /-- [RDLEG:2010:1 art. 37] «estipulados en virtud de mandato específico por las personas a tal fin designadas por todos los socios» -/
  | specificMandateOfAll
  /-- Any other act in the name of the company. -/
  | other
  deriving DecidableEq, Repr

def EarlyAct.bindsCompanyInFormation (a : EarlyAct) : Bool := decide (a ≠ .other)

/-- Whether the registered company is bound. [RDLEG:2010:1 art. 38] «Una vez inscrita, la sociedad quedará obligada por aquellos actos y contratos a que se
    refiere el artículo anterior así como por los que acepte dentro del plazo de tres meses desde su inscripción.» -/
def bindsRegisteredCompany (a : EarlyAct) (registered : Date) (accepted : Option Date) : Bool :=
  a.bindsCompanyInFormation ||
    match accepted with | none => false | some d => decide (d ≤ civilExpiry registered (.months 3))

/-- Whether those who acted are jointly and severally liable. [RDLEG:2010:1 art. 36] «responderán solidariamente quienes los hubiesen celebrado, a no ser
    que su eficacia hubiese quedado condicionada a la inscripción y, en su caso, posterior asunción de los mismos por parte de la sociedad»
    [RDLEG:2010:1 art. 38] «En ambos supuestos cesará la responsabilidad solidaria de socios, administradores y representantes a que se refieren los dos
    artículos anteriores.»
    [RDLEG:2010:1 art. 39] «En caso de posterior inscripción de la sociedad no será de aplicación lo establecido en el apartado segundo del artículo
    anterior.»
    Reading adopted: art. 36 does not name the acts of art. 37, for which the company in formation answers, as an exception, and art. 38 ends for both a
    liability that exists; so those who acted are liable for all of them until registration. -/
def actorsLiable (a : EarlyAct) (conditional : Bool) (registered : Option Date) (accepted : Option Date) (wasIrregular : Bool) : Bool :=
  !conditional && match registered with
    | none => true
    | some r => wasIrregular || !bindsRegisteredCompany a r accepted

/-- Whether an act is registered in time or not, somebody answers for it unless it was conditional. -/
theorem somebody_answers (a : EarlyAct) (r : Date) (acc : Option Date) (irr : Bool) :
    bindsRegisteredCompany a r acc = true ∨ actorsLiable a false (some r) acc irr = true := by
  cases h : bindsRegisteredCompany a r acc
  · right; simp [actorsLiable, h]
  · left; rfl

/-- Registration after the company became irregular binds it and does not free those who acted: the creditor has both. -/
theorem irregular_keeps_both (r : Date) (acc : Option Date) :
    bindsRegisteredCompany .indispensable r acc = true ∧ actorsLiable .indispensable false (some r) acc true = true := by
  simp [bindsRegisteredCompany, EarlyAct.bindsCompanyInFormation, actorsLiable]

/-- What the members must add on registration. [RDLEG:2010:1 art. 38] «En el caso de que el valor del patrimonio social, sumado al importe de los gastos
    indispensables para la inscripción de la sociedad, fuese inferior a la cifra del capital, los socios estarán obligados a cubrir la
    diferencia.» -/
def coverOnRegistration (capital assets indispensableCosts : NatCents) : NatCents := capital - (assets + indispensableCosts)

theorem cover_fills_the_capital (c a k : NatCents) (h : a + k ≤ c) : a + k + coverOnRegistration c a k = c := by
  unfold coverOnRegistration NatCents at *; omega

/-- [RDLEG:2010:1 art. 30] «Los fundadores responderán solidariamente frente a la sociedad, los socios y los terceros de la constancia en la escritura de
    constitución de las menciones exigidas por la ley, de la exactitud de cuantas declaraciones hagan en aquella y de la adecuada inversión de los
    fondos destinados al pago de los gastos de constitución.» -/
def foundersLiable (deedComplete declarationsExact costsWellSpent : Bool) : Bool := !(deedComplete && declarationsExact && costsWellSpent)

/-! ## Nullity -/

/-- Grounds on which a registered company can be declared void. [RDLEG:2010:1 art. 56] «Una vez inscrita la sociedad, la acción de nulidad sólo podrá
    ejercitarse por las siguientes causas» «Fuera de los casos enunciados en el apartado anterior no podrá declararse la inexistencia ni la nulidad de la
    sociedad ni tampoco declararse su anulación.» -/
structure RegisteredCompany where
  kind : Kind
  /-- [RDLEG:2010:1 art. 56] «Por no haber concurrido en el acto constitutivo la voluntad efectiva de, al menos, dos socios fundadores, en el caso de pluralidad de éstos o
      del socio fundador cuando se trate de sociedad unipersonal.» -/
  founders : Nat
  effectiveWills : Nat
  allFoundersIncapable : Bool
  contributionsStated : Bool
  nameStated : Bool
  purposeStated : Bool
  purposeLawful : Bool
  capitalStated : Bool
  /-- Whole nominal value and the part of it paid. -/
  capital : NatCents
  paid : NatCents

/-- [RDLEG:2010:1 art. 56] «Por no haberse desembolsado íntegramente el capital social, en las sociedades de responsabilidad limitada; y por no haberse realizado el desembolso
    mínimo exigido por la ley, en las sociedades anónimas.» The minimum of an S.A., a quarter, is that of art. 79; here on the whole capital.
    «Por la incapacidad de todos los socios fundadores.» «Por no expresarse en los estatutos el objeto social o ser éste ilícito
    o contrario al orden público.» -/
def RegisteredCompany.void (c : RegisteredCompany) : Bool :=
  decide (c.effectiveWills < min c.founders 2) || c.allFoundersIncapable || !c.contributionsStated || !c.nameStated ||
    !c.purposeStated || !c.purposeLawful || !c.capitalStated ||
    if c.kind.stockRules then decide (4 * c.paid < c.capital) else decide (c.paid < c.capital)

/-- The seat, which the statutes must name, is no ground: a registered company without it stands. A capital half paid makes the S.L. void and leaves the
    S.A. alone. -/
theorem half_paid :
    (RegisteredCompany.mk .limited 2 2 false true true true true true (euros 3000) (euros 1500)).void = true ∧
    (RegisteredCompany.mk .stock 2 2 false true true true true true (euros 60000) (euros 30000)).void = false := by decide

/-- One will that fails among three founders does no harm; one among two does. -/
theorem failing_wills (n : Nat) (h : 3 ≤ n) (k : Kind) (cap : NatCents) :
    (RegisteredCompany.mk k n (n - 1) false true true true true true cap cap).void = false ∧
    (RegisteredCompany.mk k 2 1 false true true true true true cap cap).void = true := by
  constructor
  · have : ¬ n - 1 < min n 2 := by omega
    cases k <;> simp [RegisteredCompany.void, Kind.stockRules, this] <;> omega
  · simp [RegisteredCompany.void]

/-- Time limits of a formation, worked: deed on 31 December 2026. -/
theorem formation_dates :
    presentationDeadline ⟨2026, 12, 31⟩ = ⟨2027, 2, 28⟩ ∧
    irregular ⟨2026, 12, 31⟩ none false true ⟨2027, 12, 31⟩ = false ∧
    irregular ⟨2026, 12, 31⟩ none false true ⟨2028, 1, 1⟩ = true := by decide

end SpanishLaw.Business.Companies
