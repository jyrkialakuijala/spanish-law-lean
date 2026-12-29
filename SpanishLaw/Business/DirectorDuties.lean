import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Companies

/-!
# Duties of directors: diligence, loyalty, conflicts, waiver, liability and actions

COVERS RDLEG:2010:1 225-232, 236-241
LEFT OUT RDLEG:2010:1 228: duties without an exact test (secrecy, independence, proper use of powers), here only the duty to abstain
LEFT OUT RDLEG:2010:1 231: persons linked to a director that is itself a company
LEFT OUT RDLEG:2010:1 231-bis: delegation of ordinary dealings in the group; subsidiaries with a significant shareholder
LEFT OUT RDLEG:2010:1 239: who bears the costs of the action of the minority
LEFT OUT RDLEG:2010:1 495: all other special rules for listed companies; here only the share of the minority
-/

namespace SpanishLaw.Business.DirectorDuties

open SpanishLaw.Core SpanishLaw.Business.Companies

/-! ## Diligence and the protected business decision -/

/-- A decision of a director. All five are for a court to assess, `strategic` excepted: decisions that touch other directors or persons linked to them are never in the protected field.
    [RDLEG:2010:1 art. 226] «el estándar de diligencia de un ordenado empresario se entenderá cumplido cuando el administrador haya actuado de buena fe, sin interés personal en el asunto objeto de decisión, con información suficiente y con arreglo a un procedimiento de decisión
    adecuado» «No se entenderán incluidas dentro del ámbito de discrecionalidad empresarial aquellas decisiones que afecten personalmente a otros administradores y personas vinculadas» -/
structure Decision where
  strategic : Bool
  concernsOtherDirectors : Bool
  goodFaith : Finding
  noPersonalInterest : Finding
  enoughInformation : Finding
  properProcedure : Finding

/-- Whether the standard of care counts as met without looking at the result. `none` while something is open. When it is `some false`, the general standard is applied. [RDLEG:2010:1 art. 225] «con la diligencia de un ordenado empresario, teniendo en cuenta la naturaleza del cargo y las
    funciones atribuidas a cada uno de ellos; y subordinar, en todo caso, su interés particular al interés de la empresa» -/
def Decision.protected (d : Decision) : Option Bool :=
  let fs := [d.goodFaith, d.noPersonalInterest, d.enoughInformation, d.properProcedure]
  if !d.strategic || d.concernsOtherDirectors || fs.contains .denied then some false
  else if fs.all (· == .established) then some true else none

/-- One element denied is enough to lose the protection, whatever the others. -/
theorem one_denied_loses (d : Decision) (h : d.enoughInformation = .denied) : d.protected = some false := by
  simp [Decision.protected, h]

/-! ## Loyalty -/

/-- Things a director must not do, for himself or for a person linked to him. [RDLEG:2010:1 art. 229] «Las previsiones anteriores serán de aplicación también en el caso de que el beneficiario de los actos o de las actividades prohibidas sea una persona vinculada al administrador.» -/
inductive Conduct where
  /-- [RDLEG:2010:1 art. 229] «Realizar transacciones con la sociedad, excepto que se trate de operaciones ordinarias, hechas en condiciones estándar para los clientes y de escasa relevancia» -/
  | dealingWithCompany (ordinary standardTerms ofLittleWeight : Bool)
  /-- [RDLEG:2010:1 art. 229] «Utilizar el nombre de la sociedad o invocar su condición de administrador para influir indebidamente en la realización de operaciones privadas.» -/
  | useOfName
  /-- [RDLEG:2010:1 art. 229] «Hacer uso de los activos sociales, incluida la información confidencial de la compañía, con fines privados.» -/
  | privateUseOfAssets
  /-- [RDLEG:2010:1 art. 229] «Aprovecharse de las oportunidades de negocio de la sociedad.» -/
  | businessOpportunity
  /-- [RDLEG:2010:1 art. 229] «Obtener ventajas o remuneraciones de terceros distintos de la sociedad y su grupo asociadas al desempeño de su cargo, salvo que se trate de atenciones de mera cortesía.» -/
  | thirdPartyAdvantage (mereCourtesy : Bool)
  /-- [RDLEG:2010:1 art. 229] «Desarrollar actividades por cuenta propia o cuenta ajena que entrañen una competencia efectiva, sea actual o potencial, con la sociedad o que, de cualquier otro modo, le sitúen en un conflicto permanente con los intereses de la sociedad.» -/
  | competition
  deriving DecidableEq, Repr

def Conduct.forbidden : Conduct → Bool
  | .dealingWithCompany a b c => !(a && b && c)
  | .thirdPartyAdvantage courtesy => !courtesy
  | _ => true

/-- Who is linked to a natural person as director. [RDLEG:2010:1 art. 231] «a) El cónyuge del administrador o las personas con análoga relación de afectividad. b) Los ascendientes, descendientes y hermanos del administrador o del cónyuge del administrador. c) Los cónyuges de los
    ascendientes, de los descendientes y de los hermanos del administrador.» «e) Los socios representados por el administrador en el órgano de administración.» -/
inductive Relation where
  | spouseOrPartner
  | parentChildSibling
  | parentChildSiblingOfSpouse
  | spouseOfParentChildSibling
  | memberRepresentedOnBoard
  /-- A company: part of its capital or votes that the director holds, in basis points; office in it or its dominant company. [RDLEG:2010:1 art. 231] «se presume que otorga influencia significativa cualquier participación igual o superior al 10 % del capital social o de los derechos de
      voto o en atención a la cual se ha podido obtener, de hecho o de derecho, una representación en el órgano de administración de la sociedad» -/
  | company (share : BasisPoints) (gaveSeat directorOrTopManager : Bool)
  /-- Uncles, nephews, cousins, friends, business partners. -/
  | other
  deriving DecidableEq, Repr

/-- Below a tenth influence can still be shown; the result is what holds without proof. -/
def Relation.linked : Relation → Bool
  | .company share seat office => decide (1000 ≤ share) || seat || office
  | .other => false
  | _ => true

/-- The wife of a brother is linked, a cousin is not; a tenth of a company links, a little less does not by itself. -/
theorem linked_examples :
    Relation.spouseOfParentChildSibling.linked = true ∧ Relation.other.linked = false ∧ (Relation.company 1000 false false).linked = true ∧
    (Relation.company 999 false false).linked = false ∧ (Relation.company 0 false true).linked = true := by decide

/-- Whether a director must stay out of the vote. [RDLEG:2010:1 art. 228] «Abstenerse de participar en la deliberación y votación de acuerdos o decisiones en las que él o una persona vinculada tenga un conflicto de intereses, directo o indirecto. Se excluirán de la anterior obligación de
    abstención los acuerdos o decisiones que le afecten en su condición de administrador, tales como su designación o revocación para cargos en el órgano de administración» -/
def mustAbstain (conflictOfHimOrLinked concernsHisOffice : Bool) : Bool := conflictOfHimOrLinked && !concernsHisOffice

/-- [RDLEG:2010:1 art. 229] «los administradores deberán comunicar a los demás administradores y, en su caso, al consejo de administración, o, tratándose de un administrador único, a la junta general cualquier situación de conflicto» -/
inductive Tell where
  | otherDirectorsOrBoard
  | generalMeeting
  deriving DecidableEq, Repr

def conflictTold (soleDirector : Bool) : Tell := if soleDirector then .generalMeeting else .otherDirectorsOrBoard

/-! ## Waiver -/

/-- A clause of the statutes on loyalty. [RDLEG:2010:1 art. 230] «El régimen relativo al deber de lealtad y a la responsabilidad por su infracción es imperativo. No serán válidas las disposiciones estatutarias que lo limiten o sean contrarias al mismo.» -/
def loyaltyClauseValid (limitsDutyOrLiability : Bool) : Bool := !limitsDutyOrLiability

/-- What is to be allowed to a director in a single case. -/
inductive Waiver where
  /-- A dealing with the company: price, assets of the company. -/
  | dealing (value assets : NatCents)
  | useOfAssets
  | businessOpportunity
  | thirdPartyAdvantage
  /-- Loan, guarantee or other financial help from the company. -/
  | financialHelp (value assets : NatCents)
  /-- Contract for services or work with the company. -/
  | services (value assets : NatCents)
  | competition
  deriving DecidableEq, Repr

inductive Organ where
  | generalMeeting
  /-- The directors who are independent of the one concerned, or the general meeting. -/
  | independentDirectors
  deriving DecidableEq, Repr

/-- Who must allow it. [RDLEG:2010:1 art. 230] «No obstante lo dispuesto en el apartado precedente, la sociedad podrá dispensar las prohibiciones contenidas en el artículo anterior en casos singulares» «La autorización deberá ser necesariamente acordada por la junta general cuando tenga
    por objeto la dispensa de la prohibición de obtener una ventaja o remuneración de terceros, o afecte a una transacción cuyo valor sea superior al diez por ciento de los activos sociales. En las sociedades de responsabilidad limitada, también deberá otorgarse por la junta general la
    autorización cuando se refiera a la prestación de cualquier clase de asistencia financiera, incluidas garantías de la sociedad a favor del administrador o cuando se dirija al establecimiento con la sociedad de una relación de servicios u obra. En los demás casos, la autorización también
    podrá ser otorgada por el órgano de administración siempre que quede garantizada la independencia de los miembros que la conceden respecto del administrador dispensado.» «La dispensa se concederá mediante acuerdo expreso y separado de la junta general.» -/
def Waiver.by (w : Waiver) (k : Kind) : Organ :=
  let large (v a : NatCents) : Bool := decide (a < 10 * v)
  match w with
  | .competition | .thirdPartyAdvantage => .generalMeeting
  | .dealing v a => if large v a then .generalMeeting else .independentDirectors
  | .financialHelp v a | .services v a => if decide (k = .limited) || large v a then .generalMeeting else .independentDirectors
  | .useOfAssets | .businessOpportunity => .independentDirectors

/-- A waiver as given. -/
structure WaiverGiven where
  waiver : Waiver
  /-- For a single case, not in general. -/
  singleCase : Bool
  byMeeting : Bool
  byIndependentDirectors : Bool
  /-- [RDLEG:2010:1 art. 230] «será preciso asegurar la inocuidad de la operación autorizada para el patrimonio social o, en su caso, su realización en condiciones de mercado y la transparencia del proceso» -/
  harmlessOrMarketTerms : Finding
  transparent : Bool
  /-- For competition. [RDLEG:2010:1 art. 230] «solo podrá ser objeto de dispensa en el supuesto de que no quepa esperar daño para la sociedad o el que quepa esperar se vea compensado por los beneficios que prevén obtenerse de la dispensa» -/
  noNetHarm : Finding
  expressAndSeparate : Bool

/-- Reading adopted: harmlessness is asked by the text where the directors may give the waiver, and, since it says "besides", of every waiver but that for competition, which has a test of its own. -/
def WaiverGiven.valid (g : WaiverGiven) (k : Kind) : Option Bool :=
  let organ := g.byMeeting || (decide (g.waiver.by k = .independentDirectors) && g.byIndependentDirectors)
  if !g.singleCase || !organ then some false
  else if g.waiver = .competition then (if g.expressAndSeparate then g.noNetHarm.decide true false else some false)
  else if g.transparent then g.harmlessOrMarketTerms.decide true false else some false

/-- A clause of the statutes that lets all directors compete is no waiver, however large the majority: it is not for a single case. -/
theorem general_waiver_void (g : WaiverGiven) (k : Kind) (h : g.singleCase = false) : g.valid k = some false := by simp [WaiverGiven.valid, h]

/-- Fellow directors cannot allow competition. -/
theorem board_cannot_allow_competition (g : WaiverGiven) (k : Kind) (h : g.waiver = .competition) (m : g.byMeeting = false) : g.valid k = some false := by
  simp [WaiverGiven.valid, h, m, Waiver.by]

/-- A guarantee of 1 000 euros for the director of a company with a million: in an S.L. the meeting must decide, in an S.A. the independent directors may. -/
theorem small_guarantee :
    (Waiver.financialHelp (euros 1000) (euros 1000000)).by .limited = .generalMeeting ∧ (Waiver.financialHelp (euros 1000) (euros 1000000)).by .stock = .independentDirectors ∧
    (Waiver.dealing (euros 100000) (euros 1000000)).by .limited = .independentDirectors ∧ (Waiver.dealing (euros 100000 + 1) (euros 1000000)).by .limited = .generalMeeting := by decide

/-- Dealings with the dominant company or its other subsidiaries. [RDLEG:2010:1 art. 231-bis] «corresponderá a la junta general cuando el negocio o transacción en que consista, por su propia naturaleza, esté legalmente reservada a la competencia de este órgano y, en todo caso, cuando el importe
    o valor de la operación o el importe total del conjunto de operaciones previstas en un acuerdo o contrato marco sea superior al 10 % del activo total de la sociedad» «No obstante lo previsto en los artículos 228.c) y 230, la aprobación podrá hacerse con la participación de los
    administradores que estén vinculados y representen a la sociedad dominante» -/
def groupDealingNeedsMeeting (reservedToMeeting : Bool) (value totalAssets : NatCents) : Bool := reservedToMeeting || decide (totalAssets < 10 * value)

/-! ## Liability -/

/-- What a director did. -/
structure Behaviour where
  againstLawOrStatutes : Bool
  /-- Against the duties of the office. -/
  againstDuties : Bool
  damage : NatCents
  fault : Finding
  /-- Unjust enrichment of the director himself from disloyalty. -/
  disloyalGain : NatCents

/-- Whether fault counts as shown: presumed where law or statutes are broken. [RDLEG:2010:1 art. 236] «siempre y cuando haya intervenido dolo o culpa. La culpabilidad se presumirá, salvo prueba en contrario, cuando el acto sea contrario a la ley o a los estatutos sociales.» -/
def Behaviour.faultShown (b : Behaviour) : Bool :=
  match b.fault with
  | .established => true
  | .denied => false
  | .unassessed => b.againstLawOrStatutes

/-- What he owes the company. [RDLEG:2010:1 art. 236] «Los administradores responderán frente a la sociedad, frente a los socios y frente a los acreedores sociales, del daño que causen por actos u omisiones contrarios a la ley o a los estatutos o por los realizados incumpliendo los deberes inherentes al
    desempeño del cargo»
    [RDLEG:2010:1 art. 227] «no solo la obligación de indemnizar el daño causado al patrimonio social, sino también la de devolver a la sociedad el enriquecimiento injusto obtenido por el administrador» -/
def Behaviour.owed (b : Behaviour) : NatCents :=
  (if (b.againstLawOrStatutes || b.againstDuties) && b.faultShown then b.damage else 0) + b.disloyalGain

/-- Disloyalty without damage still costs the gain. -/
theorem gain_without_damage (b : Behaviour) (h : b.damage = 0) : b.owed = b.disloyalGain := by
  unfold Behaviour.owed; rw [h]; split <;> simp

/-- Nothing the general meeting resolves takes the liability away. [RDLEG:2010:1 art. 236] «En ningún caso exonerará de responsabilidad la circunstancia de que el acto o acuerdo lesivo haya sido adoptado, autorizado o ratificado por la junta general.»
    [RDLEG:2010:1 art. 238] «La aprobación de las cuentas anuales no impedirá el ejercicio de la acción de responsabilidad ni supondrá la renuncia a la acción acordada o ejercitada.» What does is a settlement or waiver under art. 238.2. -/
def owedAfterResolution (b : Behaviour) (_ratifiedByMeeting _accountsApproved : Bool) : NatCents := b.owed

/-- Persons in the position of a director. [RDLEG:2010:1 art. 236] «La responsabilidad de los administradores se extiende igualmente a los administradores de hecho.» «como, en su caso, aquella bajo cuyas instrucciones actúen los administradores de la sociedad» «Cuando no exista delegación permanente de
    facultades del consejo en uno o varios consejeros delegados, todas las disposiciones sobre deberes y responsabilidad de los administradores serán aplicables a la persona, cualquiera que sea su denominación, que tenga atribuidas facultades de más alta dirección de la sociedad, sin perjuicio de las
    acciones de la sociedad basadas en su relación jurídica con ella.» «responderá solidariamente con la persona jurídica administrador» -/
inductive Actor where
  | appointed
  /-- Acts as director without title, or with one that is void, expired or of another kind. -/
  | deFacto
  /-- Gives the directors their instructions. -/
  | shadow
  | topManager (permanentDelegateExists : Bool)
  /-- Natural person who acts for a director that is a company. -/
  | representativeOfCorporateDirector
  | employee
  deriving DecidableEq, Repr

def Actor.liableAsDirector : Actor → Bool
  | .topManager delegate => !delegate
  | .employee => false
  | _ => true

/-- A member of the body that took the harmful resolution. [RDLEG:2010:1 art. 237] «responderán solidariamente, salvo los que prueben que, no habiendo intervenido en su adopción y ejecución, desconocían su existencia o, conociéndola, hicieron todo lo conveniente para evitar el daño o, al menos, se
    opusieron expresamente a aquél» -/
structure BoardMember where
  tookPart : Bool
  knew : Bool
  didAllToPrevent : Bool
  expresslyOpposed : Bool

/-- Reading adopted: express opposition also frees one who sat in the meeting and voted against, since he did not take part in adopting the resolution. `tookPart` is thus having voted for it or carried it out. -/
def BoardMember.liable (m : BoardMember) : Bool := m.tookPart || (m.knew && !m.didAllToPrevent && !m.expresslyOpposed)

/-- To stay away and to say nothing does not free a member who knew. -/
theorem silence_is_not_enough : (BoardMember.mk false true false false).liable = true ∧ (BoardMember.mk false true false true).liable = false ∧ (BoardMember.mk false false false false).liable = false := by decide

/-! ## Actions -/

/-- Greatest majority the statutes may ask for the resolution to sue. [RDLEG:2010:1 art. 238] «puede ser adoptado a solicitud de cualquier socio aunque no conste en el orden del día. Los estatutos no podrán establecer una mayoría distinta a la ordinaria para la adopción de este
    acuerdo.» -/
def suitMajorityClauseAllowed (differsFromOrdinary : Bool) : Bool := !differsFromOrdinary

/-- Whether the meeting can settle or give up the action. [RDLEG:2010:1 art. 238] «En cualquier momento la junta general podrá transigir o renunciar al ejercicio de la acción, siempre que no se opusieren a ello socios que representen el cinco por ciento del capital social.» In a listed company three per
    cent (art. 495). -/
def mayGiveUpAction (listed : Bool) (opposing capital : NatCents) : Bool := decide (10000 * opposing < (if listed then 300 else 500) * capital)

/-- Whether the directors concerned are removed by the resolution. [RDLEG:2010:1 art. 238] «El acuerdo de promover la acción o de transigir determinará la destitución de los administradores afectados.» A mere waiver does not. -/
inductive MeetingDecides where
  | toSue
  | toSettle
  | toWaive
  | notToSue
  deriving DecidableEq, Repr

def MeetingDecides.removesDirector (m : MeetingDecides) : Bool := decide (m = .toSue ∨ m = .toSettle)

/-- Situation in which a minority wants to sue for the company. [RDLEG:2010:1 art. 239] «cuando los administradores no convocasen la junta general solicitada a tal fin, cuando la sociedad no la entablare dentro del plazo de un mes, contado desde la fecha de adopción del correspondiente acuerdo, o bien cuando
    este hubiere sido contrario a la exigencia de responsabilidad» «podrán ejercitar directamente la acción social de responsabilidad cuando se fundamente en la infracción del deber de lealtad sin necesidad de someter la decisión a la junta general» -/
inductive MinorityCase where
  | meetingRefusedByDirectors
  | resolvedToSue (day : Date) (companySued : Bool)
  | resolvedNotToSue
  | disloyalty
  | nothingYet
  deriving DecidableEq, Repr

/-- The share is that needed to demand a meeting, five per cent (art. 168). [RDLEG:2010:1 art. 495] «será del tres por ciento en las sociedades cotizadas» -/
def minorityMaySue (listed : Bool) (c : MinorityCase) (held capital : NatCents) (today : Date) : Bool :=
  decide ((if listed then 3 else 5) * capital ≤ 100 * held) && match c with
    | .meetingRefusedByDirectors | .resolvedNotToSue | .disloyalty => true
    | .resolvedToSue d sued => !sued && decide (civilExpiry d (.months 1) < today)
    | .nothingYet => false

/-- FINDING: a member with less than five per cent can make the meeting vote on the action (art. 238.1, at the request of any member, also without mention in the agenda), but if the meeting says no he can do nothing for the company; the same refusal opens the action to one with five per cent. -/
theorem small_member_ends_at_the_vote (today : Date) :
    minorityMaySue false .resolvedNotToSue (euros 499) (euros 10000) today = false ∧ minorityMaySue false .resolvedNotToSue (euros 500) (euros 10000) today = true ∧
    minorityMaySue true .resolvedNotToSue (euros 300) (euros 10000) today = true := by
  simp [minorityMaySue, euros]

/-- [RDLEG:2010:1 art. 240] «cuando no haya sido ejercitada por la sociedad o sus socios, siempre que el patrimonio social resulte insuficiente para la satisfacción de sus créditos» -/
def creditorsMaySue (alreadyBrought assetsInsufficient : Bool) : Bool := !alreadyBrought && assetsInsufficient

/-- Whom the individual action is for. [RDLEG:2010:1 art. 241] «Quedan a salvo las acciones de indemnización que puedan corresponder a los socios y a los terceros por actos de administradores que lesionen directamente los intereses de aquellos.» Damage that reaches a member only through the company is no
    ground. -/
def individualAction (damageIsDirect : Bool) : Bool := damageIsDirect

/-- Last day for either action. [RDLEG:2010:1 art. 241-bis] «La acción de responsabilidad contra los administradores, sea social o individual, prescribirá a los cuatro años a contar desde el día en que hubiera podido ejercitarse.» -/
def liabilityUntil (couldBeBrought : Date) : Date := civilExpiry couldBeBrought (.years 4)

/-- Remedies beside damages. [RDLEG:2010:1 art. 232] «no obsta al ejercicio de las acciones de impugnación, cesación, remoción de efectos y, en su caso, anulación de los actos y contratos celebrados por los administradores con violación de su deber de lealtad» -/
inductive LoyaltyRemedy where
  | damages
  | returnOfGain
  | challenge
  | injunction
  | removalOfEffects
  | annulmentOfContract
  deriving DecidableEq, Repr

def cumulative (_a _b : LoyaltyRemedy) : Bool := true

theorem four_years_example : liabilityUntil ⟨2024, 2, 29⟩ = ⟨2028, 2, 29⟩ ∧ liabilityUntil ⟨2026, 5, 7⟩ = ⟨2030, 5, 7⟩ := by decide

end SpanishLaw.Business.DirectorDuties
