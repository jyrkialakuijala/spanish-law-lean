import SpanishLaw.Core.Money
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Business.Insolvency

/-!
# Ranking of claims in insolvency: estate claims, privileges, ordinary, subordinated; payment and its order

How a claim is classed under the Insolvency Act, how much of it each class takes, and who is paid from what. The theorems show that a claim is
never lost or doubled by the split and that no class is paid before the one above it.

COVERS RDLEG:2020:1 213, 242-246, 248, 250, 260-266, 268-272, 275, 280-284, 310, 429-433, 435, 437-438, 440
LEFT OUT RDLEG:2020:1 242: legal costs (numbers 6 to 8), loans that finance a composition, and other numbers that only add kinds of estate claims
LEFT OUT RDLEG:2020:1 246, 264, 266: who recognises estate claims, part payment by a surety, changes of the list
LEFT OUT RDLEG:2020:1 270: covered bonds (number 7)
LEFT OUT RDLEG:2020:1 261: annulment of votes and protective measures for conditional claims
LEFT OUT RDLEG:2020:1 265: disputed taxes and taxes still under inspection
LEFT OUT RDLEG:2020:1 260: challenge of awards and securities by the administrator; missing tax returns
LEFT OUT RDLEG:2020:1 430: payment of a secured claim from the estate without sale of the asset
LEFT OUT RDLEG:2020:1 283: creditors who turned claims into shares under an agreement
-/

namespace SpanishLaw.Business.CreditorsRanking

open SpanishLaw.Core

/-! ## The classes -/

inductive Class where
  /-- *Crédito contra la masa*. -/
  | estate
  /-- *Privilegio general*, with its number in art. 280. -/
  | general (number : Nat)
  | ordinary
  /-- *Subordinado*, with its number in art. 281. -/
  | subordinated (number : Nat)
  deriving DecidableEq, Repr

/-- Place in the queue for the assets that carry no special privilege; the lowest is paid first.
    [RDLEG:2020:1 art. 429] «Antes de proceder al pago de los créditos concursales, la administración concursal deducirá de la masa activa los bienes y derechos
    necesarios para satisfacer los créditos contra esta.»
    [RDLEG:2020:1 art. 432] «se atenderá al pago de aquellos que gozan de privilegio general, por el orden establecido en esta ley y, en su caso, a prorrata dentro de
    cada número.»
    [RDLEG:2020:1 art. 433] «El pago de los créditos ordinarios se efectuará una vez satisfechos los créditos contra la masa y los privilegiados.»
    [RDLEG:2020:1 art. 435] «El pago de los créditos subordinados no se realizará hasta que hayan quedado íntegramente satisfechos los créditos ordinarios.» «El pago
    de estos créditos se realizará por el orden establecido en esta ley y, en su caso, a prorrata dentro de cada número.» The numbers of art. 280 and 281 run
    from 1 to 7. Claims with a special privilege are paid from their asset: `fromAsset`. -/
def Class.place : Class → Nat
  | .estate => 0
  | .general n => min n 7
  | .ordinary => 8
  | .subordinated n => 8 + max n 1

theorem order_of_classes (g s : Nat) (h : 1 ≤ g) :
    Class.estate.place < (Class.general g).place ∧ (Class.general g).place < Class.ordinary.place ∧
    Class.ordinary.place < (Class.subordinated s).place := by
  simp only [Class.place]; omega

/-- How a claim is divided among the classes. -/
structure Split where
  estate : NatCents
  general : NatCents
  ordinary : NatCents
  subordinated : NatCents
  deriving DecidableEq, Repr

def Split.total (s : Split) : NatCents := s.estate + s.general + s.ordinary + s.subordinated

/-! ## Wages -/

/-- Unpaid wages from before the declaration. -/
structure Wages where
  /-- For the last thirty days actually worked before the declaration. -/
  lastThirtyDays : NatCents
  older : NatCents
  /-- Days for which wages are owed, that count for the ceiling of the general privilege. -/
  daysUnpaid : Nat

/-- [RDLEG:2020:1 art. 242] «Los créditos por salarios correspondientes a los últimos treinta días de trabajo efectivo realizado antes de la declaración de concurso en
    cuantía que no supere el doble del salario mínimo interprofesional.»
    [RDLEG:2020:1 art. 280] «Los créditos anteriores a la declaración de concurso por salarios que no tengan la consideración de créditos contra la masa ni reconocido
    privilegio especial, en la cuantía que resulte de multiplicar el triple del salario mínimo interprofesional por el número de días de salario pendientes de
    pago»
    `minimumForThirtyDays` and `minimumPerDay` are the amounts of the *salario mínimo interprofesional*. The rest is ordinary. Reading adopted: what exceeds the
    first ceiling can still have the general privilege. -/
def Wages.split (w : Wages) (minimumForThirtyDays minimumPerDay : NatCents) : Split :=
  let estate := min w.lastThirtyDays (2 * minimumForThirtyDays)
  let rest := w.lastThirtyDays + w.older - estate
  let general := min rest (3 * minimumPerDay * w.daysUnpaid)
  ⟨estate, general, rest - general, 0⟩

theorem wages_conserved (w : Wages) (m d : NatCents) : (w.split m d).total = w.lastThirtyDays + w.older := by
  simp only [Wages.split, Split.total, NatCents] at *
  omega

/-! ## Taxes, applicant, new financing -/

/-- A claim of the tax office or of social security that is not for amounts withheld from others.
    [RDLEG:2020:1 art. 280] «Las cantidades correspondientes a retenciones tributarias y de seguridad social debidas por el concursado en cumplimiento de una obligación
    legal.» «Respecto de los créditos públicos señalados, el privilegio general a que se refiere este número solo alcanzará al cincuenta por ciento del importe de los
    respectivos créditos, deducidos de la base para el cálculo del porcentaje los créditos con privilegio especial, los créditos con privilegio general conforme al
    número 2.º de este mismo artículo y los créditos subordinados.»
    `withheld` is privileged in full (number 2), `other` by half (number 4), `surchargesAndInterest` and fines are subordinated. -/
def publicClaim (withheld other surchargesAndInterest : NatCents) : Split :=
  ⟨0, withheld + other / 2, other - other / 2, surchargesAndInterest⟩

theorem public_conserved (w o s : NatCents) : (publicClaim w o s).total = w + o + s := by
  simp only [publicClaim, Split.total, NatCents] at *; omega

/-- [RDLEG:2020:1 art. 280] «Los créditos de que fuera titular el acreedor a instancia del cual se hubiere declarado el concurso excluidos los que tuvieren el carácter de
    subordinados, hasta el cincuenta por ciento de su importe.» For an otherwise ordinary claim. -/
def applicantClaim (amount : NatCents) : Split := ⟨0, amount / 2, amount - amount / 2, 0⟩

/-- Interim or new financing under a homologated restructuring plan: half against the estate, half with the general privilege, if the plan binds enough claims.
    [RDLEG:2020:1 art. 242] «El cincuenta por ciento del importe de los créditos derivados de la financiación interina o de la nueva financiación concedidos en el marco de
    un plan de reestructuración homologado cuando los créditos afectados por ese plan representen al menos el cincuenta y uno por ciento del pasivo total. En el
    caso de que esa financiación haya sido concedida o comprometida por personas especialmente relacionadas con el deudor, será necesario que los créditos afectados por
    el plan representen más del sesenta por ciento del pasivo total, con deducción de los créditos de aquellas para calcular esa mayoría.»
    [RDLEG:2020:1 art. 280] «El cincuenta por ciento del importe de los créditos derivados de la financiación interina o de la nueva financiación»
    For a related lender `affected` is counted without the claims of related persons. `none`: the threshold is not met, and the claim is classed by its nature. -/
def newFinancing (amount affected total : NatCents) (relatedLender : Bool) : Option Split :=
  let enough := if relatedLender then decide (60 * total < 100 * affected) else decide (51 * total ≤ 100 * affected)
  if enough then some ⟨amount - amount / 2, amount / 2, 0, 0⟩ else none

/-- A related lender never does better than a stranger. -/
theorem related_lender_needs_more (a f t : NatCents) (h : newFinancing a f t true ≠ none) : newFinancing a f t false ≠ none := by
  by_cases k : 60 * t < 100 * f
  · have : 51 * t ≤ 100 * f := by unfold NatCents at *; omega
    simp [newFinancing, this]
  · simp [newFinancing, k] at h

/-! ## Class of the other claims -/

/-- What a claim is for. Security *in rem* is dealt with apart. -/
inductive Origin where
  /-- Damages for death or injury, before the declaration; accidents at work and occupational diseases at any time. -/
  | personalInjury
  /-- Other damage outside a contract, done before the declaration. -/
  | otherTortBefore
  /-- Recourse of the insurer who paid such damages. -/
  | insurerRecourse
  /-- Maintenance to which the debtor was entitled or which he owed. -/
  | maintenance
  /-- Costs of the application of a creditor that led to the declaration. -/
  | costsOfApplication
  | administratorFee
  /-- Obligations of the running business, the administrator or the law after the declaration. -/
  | afterDeclaration
  /-- The debtor's performance under a contract still to be performed by both sides that goes on. -/
  | continuingContract
  | withheldTax
  /-- Independent personal work of a natural person, or an author's licence fees; whether it accrued in the last six months. -/
  | personalWork (lastSixMonths : Bool)
  | taxOffence
  /-- Interest, default interest and surcharges. -/
  | interest
  | fine
  /-- By agreement behind all other claims, participating loans included. -/
  | contractuallySubordinated
  /-- Result of an avoidance in which the creditor was found in bad faith. -/
  | badFaithAvoidance
  /-- Notified late, without a reason that excludes the consequence. -/
  | late
  /-- Of a contracting party that repeatedly hinders the performance, by finding of the judge. -/
  | obstructingParty
  /-- Supply, services, loans and everything else. -/
  | commercial
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 242] «Los créditos anteriores a la declaración de concurso por responsabilidad civil extracontractual por muerte o daños personales, así como los créditos
    anteriores o posteriores a la declaración del concurso por indemnizaciones derivadas de accidente de trabajo y enfermedad profesional» «Si los daños estuvieran
    asegurados, el crédito del asegurador por subrogación, regreso o reembolso tendrá la consideración de crédito concursal ordinario.» «Los créditos por alimentos a los
    que tuviera derecho el deudor y los que este último tuviera deber legal de prestar» «Los créditos por costas en caso de declaración de concurso a solicitud del
    acreedor» «Los créditos por la retribución de la administración concursal» «Los créditos generados por el ejercicio de la actividad profesional o empresarial del
    concursado tras la declaración del concurso» «Los créditos que, conforme a lo dispuesto en esta ley, resulten de prestaciones a cargo del concursado en los contratos con
    obligaciones recíprocas pendientes de cumplimiento que continúen en vigor»
    [RDLEG:2020:1 art. 280] «Los créditos de personas naturales derivados del trabajo personal no dependiente y los que correspondan al propio autor por la cesión de los derechos
    de explotación de la obra objeto de propiedad intelectual, devengados durante los seis meses anteriores a la declaración de concurso.» «Los créditos por
    responsabilidad civil extracontractual por daños causados antes de la declaración de concurso distintos de aquellos»
    [RDLEG:2020:1 art. 281] «Los créditos que se clasifiquen como subordinados por la administración concursal por comunicación extemporánea, salvo que se trate de créditos de
    reconocimiento forzoso» «Los créditos que por pacto contractual tengan el carácter de subordinados respecto de todos los demás créditos contra el concursado,
    incluidos los participativos.» «Los créditos por recargos e intereses de cualquier clase, incluidos los moratorios, salvo los correspondientes a créditos con garantía real
    hasta donde alcance la respectiva garantía.» «Los créditos por multas y demás sanciones pecuniarias.» «Los créditos que como consecuencia de rescisión concursal
    resulten a favor de quien en la sentencia haya sido declarado parte de mala fe en el acto impugnado.» «cuando el juez constate, previo informe de la administración
    concursal, que el acreedor obstaculiza de forma reiterada el cumplimiento del contrato en perjuicio del interés del concurso.»
    [RDLEG:2020:1 art. 269] «Se clasificarán como créditos ordinarios aquellos que en esta ley no tengan la consideración de créditos privilegiados o subordinados.» «En el
    concurso no se admitirá ningún privilegio o preferencia que no esté reconocido en la ley.» -/
def Origin.class_ : Origin → Class
  | .personalInjury | .maintenance | .costsOfApplication | .administratorFee | .afterDeclaration | .continuingContract => .estate
  | .withheldTax => .general 2
  | .personalWork true => .general 3
  | .otherTortBefore | .taxOffence => .general 5
  | .insurerRecourse | .personalWork false | .commercial => .ordinary
  | .late => .subordinated 1
  | .contractuallySubordinated => .subordinated 2
  | .interest => .subordinated 3
  | .fine => .subordinated 4
  | .badFaithAvoidance => .subordinated 6
  | .obstructingParty => .subordinated 7

/-- The victim comes before everybody; the insurer who paid him steps into his claim but not into his rank. -/
theorem insurer_loses_rank :
    Class.place (Origin.class_ .personalInjury) < Class.place (Origin.class_ .insurerRecourse) := by decide

/-! ## Late notice -/

/-- Whether a claim notified late is subordinated. [RDLEG:2020:1 art. 268] «Si los créditos objeto de la comunicación extemporánea fueran reconocidos, se clasificarán como créditos
    subordinados. Cuando el acreedor justifique no haber tenido noticia de la existencia de los mismos antes de la conclusión del plazo de impugnación, estos créditos
    serán clasificados según la naturaleza que les corresponda.»
    [RDLEG:2020:1 art. 260] «aquellos créditos que hayan sido reconocidos por resolución procesal o por laudo, aunque no fueran firmes; los asegurados con garantía real inscrita
    en registro público; los que consten en documento con fuerza ejecutiva; los que consten en certificación administrativa, y los créditos de los trabajadores cuya
    existencia y cuantía resulten de los libros y documentos del deudor» are `forced`. -/
def lateSubordinates (forced didNotKnow : Bool) : Bool := !forced && !didNotKnow

/-! ## Persons with a special relation to the debtor -/

/-- Whether something that ended on `ended` counts within two years before the declaration; `none`: it still lasts. -/
def withinTwoYears (ended : Option Date) (declared : Date) : Bool :=
  match ended with
  | none => true
  | some e => decide (declared ≤ (Span.years 2).lastDay e)

inductive PersonalTie where
  /-- Spouse, registered partner or a person living in a like relation. -/
  | partner (ended : Option Date)
  /-- Ascendant, descendant, brother or sister of the debtor or of such a partner. -/
  | relative
  | spouseOfRelative
  /-- A legal person controlled by the debtor or these persons, its directors, its group, or a legal person that they direct. -/
  | controlledCompany
  | none_
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 282] «El cónyuge del concursado o quién lo hubiera sido dentro de los dos años anteriores a la declaración de concurso, su pareja de hecho inscrita o las
    personas que convivan con análoga relación de afectividad o hubieran convivido habitualmente con él dentro de los dos años anteriores a la declaración de concurso.»
    «Los ascendientes, descendientes y hermanos del concursado o de cualquiera de las personas a que se refiere el número anterior.» «Los cónyuges de los ascendientes, de los
    descendientes y de los hermanos del concursado.» «Las personas jurídicas controladas por el concursado o por las personas mencionadas en los números anteriores así como
    sus administradores de derecho o de hecho.» -/
def relatedToPerson (t : PersonalTie) (declared : Date) : Bool :=
  match t with
  | .partner e => withinTwoYears e declared
  | .relative | .spouseOfRelative | .controlledCompany => true
  | .none_ => false

inductive CompanyTie where
  /-- A member with unlimited liability. -/
  | unlimitedMember
  /-- A member with this share of the capital (basis points), direct or indirect, when the claim arose. -/
  | member (share : BasisPoints)
  /-- A person related to a member who is a natural person with this share. -/
  | relativeOfMember (share : BasisPoints)
  /-- A person related to a member with unlimited liability who is a natural person. -/
  | relativeOfUnlimitedMember
  /-- A member of the insolvent company with this share in another company of its group when the claim arose; `listed` then speaks of that company. -/
  | commonMember (share : BasisPoints)
  /-- Director in law or in fact, liquidator, general manager with full powers. -/
  | director (ended : Option Date)
  | groupCompany
  | none_
  deriving DecidableEq, Repr

/-- [RDLEG:2020:1 art. 283] «Los socios que conforme a la ley sean personal e ilimitadamente responsables de las deudas sociales y aquellos otros que, en el momento del nacimiento
    del derecho de crédito, sean titulares, directa o indirectamente, de, al menos, un cinco por ciento del capital social, si la sociedad declarada en concurso tuviera
    valores admitidos a negociación en el mercado secundario oficial, o un diez por ciento si no los tuviera.» «Cuando los socios sean personas naturales se considerarán también personas especialmente
    relacionadas con la persona jurídica concursada las personas que lo sean con los socios conforme a lo dispuesto en el artículo anterior.» «Los administradores, de derecho o de hecho, los liquidadores del
    concursado persona jurídica y los directores generales de la persona jurídica concursada con poderes generales de la empresa, así como quienes lo hubieran sido dentro
    de los dos años anteriores a la declaración de concurso.» «Las sociedades que formen parte del mismo grupo que la sociedad declarada en concurso.» -/
def relatedToCompany (t : CompanyTie) (listed : Bool) (declared : Date) : Bool :=
  match t with
  | .unlimitedMember | .relativeOfUnlimitedMember | .groupCompany => true
  | .member s | .commonMember s | .relativeOfMember s => decide ((if listed then 500 else 1000) ≤ s)
  | .director e => withinTwoYears e declared
  | .none_ => false

/-- Who bought a claim from a related person is presumed related. [RDLEG:2020:1 art. 284] «Salvo prueba en contrario, se presumen personas especialmente relacionadas con el concursado los
    cesionarios o adjudicatarios de créditos pertenecientes a cualquiera de las personas mencionadas en los dos artículos anteriores, siempre que la adquisición se hubiere
    producido dentro de los dos años anteriores a la declaración de concurso.» -/
def assigneeRelated (sellerRelated : Bool) (acquired declared : Date) (contraryProven : Bool) : Bool :=
  sellerRelated && withinTwoYears (some acquired) declared && !contraryProven

/-- Selling the claim to a stranger within two years does not cleanse it, unless he proves the contrary. -/
theorem assignment_does_not_cleanse :
    assigneeRelated true ⟨2025, 5, 2⟩ ⟨2027, 5, 2⟩ false = true ∧ assigneeRelated true ⟨2025, 5, 2⟩ ⟨2027, 5, 3⟩ false = false := by decide

/-- What a related person claims. -/
inductive RelatedClaim where
  /-- Maintenance due before the declaration. -/
  | maintenanceDue
  /-- Wages and severance of art. 280 number 1. -/
  | wages
  /-- A loan or an act with a like purpose. -/
  | financing
  /-- Supplies, rent, services. -/
  | other
  deriving DecidableEq, Repr

/-- Whether the claim of a person related to a company goes behind the ordinary ones.
    [RDLEG:2020:1 art. 281] «Los créditos de que fuera titular alguna de las personas especialmente relacionadas con el concursado en los términos establecidos en esta ley.» «Los
    créditos por alimentos nacidos y vencidos antes de la declaración de concurso, que tendrán la consideración de créditos contra la masa» «Los créditos a que se refiere el
    número 1.º del artículo 280 cuando el concursado sea persona natural.» «Los créditos a que se refieren los números 1.º y 4.º del artículo 283 cuando los titulares
    respectivos reúnan las condiciones de participación en el capital que allí se indican, salvo que procedan de préstamos o de actos con análoga finalidad.»
    Reading adopted: a member with unlimited liability, for whom the share of capital does not matter, has no such exception, nor has a relative of a member,
    who holds no share himself. -/
def subordinatedOfCompany (t : CompanyTie) (listed : Bool) (declared : Date) (c : RelatedClaim) : Bool :=
  relatedToCompany t listed declared && c != .maintenanceDue &&
    match t with
    | .member _ | .commonMember _ => c == .financing
    | _ => true

/-- The same for a natural person as debtor. -/
def subordinatedOfPerson (t : PersonalTie) (declared : Date) (c : RelatedClaim) : Bool :=
  relatedToPerson t declared && c != .maintenanceDue && c != .wages

/-- FINDING: a member with a tenth of the capital is an ordinary creditor for his supplies, while a sister company without any share is subordinated for the same
    supplies: the exception of art. 281.2 names the members of art. 283 numbers 1 and 4, not the companies of the group (number 3). -/
theorem sister_company_worse_than_member (d : Date) :
    subordinatedOfCompany (.member 9000) false d .other = false ∧ subordinatedOfCompany .groupCompany false d .other = true := by
  simp [subordinatedOfCompany, relatedToCompany]

/-- FINDING: the wages of a relative who works for an insolvent sole trader keep their rank; those of a director's employment with the insolvent company do not,
    because of the condition of the exception: [RDLEG:2020:1 art. 281] «cuando el concursado sea persona natural» What is an estate claim by art. 242 is not touched by
    this. Reading adopted: art. 281 goes before the privilege of art. 280, as its list of exceptions shows. -/
theorem wages_depend_on_debtor (d : Date) :
    subordinatedOfPerson .relative d .wages = false ∧ subordinatedOfCompany (.director none) false d .wages = true := by
  simp [subordinatedOfPerson, subordinatedOfCompany, relatedToPerson, relatedToCompany, withinTwoYears]

/-- Nine per cent of an unlisted company never subordinate a loan; five per cent of a listed one do. -/
theorem member_threshold (d : Date) :
    subordinatedOfCompany (.member 999) false d .financing = false ∧ subordinatedOfCompany (.member 1000) false d .financing = true ∧
    subordinatedOfCompany (.member 500) true d .financing = true := by
  simp [subordinatedOfCompany, relatedToCompany]

/-! ## Special privilege -/

inductive Security where
  /-- Mortgage or pledge without delivery. -/
  | mortgage
  /-- Implied by statute, without entry in a register. -/
  | tacitLegalMortgage
  | antichresis
  /-- Claims for work or credit put into an asset; `ofWorkers`: of the workers on what they made. -/
  | improvement (ofWorkers : Bool)
  /-- Financial lease, or sale with reservation of title, prohibition of disposal or termination for want of payment. -/
  | leaseOrReservedTitle
  | bookEntrySecurities
  | pledgeWithDelivery
  /-- Pledge of a claim that belongs to the debtor. -/
  | pledgeOfClaim
  /-- Pledge of claims that will arise only later. -/
  | pledgeOfFutureClaims
  deriving DecidableEq, Repr

/-- How the security was made. -/
structure SecurityForm where
  /-- Constituted before the declaration, with everything that makes it effective against third parties. -/
  perfectedBefore : Bool
  publicDeed : Bool
  /-- In possession of the creditor or of a third person. -/
  delivered : Bool
  /-- In a document whose date is certain and earlier than the declaration. -/
  certainDateBefore : Bool
  /-- Pledge without delivery entered in the register before the declaration. -/
  registeredBefore : Bool
  /-- The future claims come from contracts or relations that existed before the declaration. -/
  sourceExistedBefore : Bool

/-- Whether the claim has a special privilege. [RDLEG:2020:1 art. 270] «Los créditos garantizados con prenda constituida en documento público, sobre los bienes o derechos pignorados que estén en
    posesión del acreedor o de un tercero.» «Los créditos por contratos de arrendamiento financiero o de compraventa con precio aplazado de bienes muebles o inmuebles, a favor de
    los arrendadores o vendedores y, en su caso, de los financiadores, sobre los bienes arrendados o vendidos con reserva de dominio, con prohibición de disponer o con condición
    resolutoria en caso de falta de pago.»
    [RDLEG:2020:1 art. 271] «deberán tener constituida la respectiva garantía antes de la declaración de concurso con los requisitos y formalidades establecidos por la legislación
    específica para que sea oponible a terceros, salvo que se trate de los créditos con hipoteca legal tácita o de los refaccionarios de los trabajadores.» «Si se tratare
    de prenda de créditos de la masa activa, será suficiente con que la constitución de la garantía conste en documento con fecha fehaciente anterior a la declaración de concurso.»
    «Que los créditos futuros hubieran nacido de contratos perfeccionados o de relaciones jurídicas constituidas antes de esa declaración.» «Que la prenda estuviera constituida en
    documento público o, en el caso de prenda sin desplazamiento, se hubiera inscrito en el registro público correspondiente.» For concessions art. 271 asks for more; financial
    collateral has its own law. For a pledge in the hands of the creditor art. 271 does not repeat that it must be older than the declaration; a pledge that the debtor gives later is an
    act beyond his powers (`Insolvency.UnauthorisedAct`). -/
def specialPrivilege (s : Security) (f : SecurityForm) : Bool :=
  match s with
  | .tacitLegalMortgage | .improvement true => true
  | .mortgage | .antichresis | .improvement false | .leaseOrReservedTitle | .bookEntrySecurities => f.perfectedBefore
  | .pledgeWithDelivery => f.publicDeed && f.delivered
  | .pledgeOfClaim => f.certainDateBefore
  | .pledgeOfFutureClaims => f.sourceExistedBefore && ((f.publicDeed && f.perfectedBefore) || f.registeredBefore)

/-- A pledge in a private paper gives no special privilege, though both parties meant it. -/
theorem private_pledge_fails (f : SecurityForm) (h : f.publicDeed = false) : specialPrivilege .pledgeWithDelivery f = false := by
  simp [specialPrivilege, h]

/-- Ceiling of the special privilege for a composition or a restructuring plan. In a sale of the asset it does not hold: `fromAsset`.
    [RDLEG:2020:1 art. 272] «A los efectos del convenio y de los planes de reestructuración, el privilegio especial estará limitado al valor razonable del bien o derecho sobre el que se hubiera
    constituido la garantía, con las deducciones establecidas en esta ley.» «El importe del crédito que exceda del reconocido como privilegio especial será clasificado según
    corresponda.»
    [RDLEG:2020:1 art. 275] «El diez por ciento del valor razonable del bien o derecho sobre el que esté constituida la garantía.» «El importe de los créditos pendientes que gocen de
    garantía preferente sobre el mismo bien o sobre el mismo derecho.» «En ningún caso el valor de la garantía puede ser inferior a cero ni superior al valor del crédito con privilegio
    especial, así como tampoco al valor de la responsabilidad máxima hipotecaria o pignoraticia que se hubiera pactado.» Fractions of a cent are dropped. -/
def ceiling (fairValue prior claim maxLiability : NatCents) : NatCents := min (min claim maxLiability) (fairValue * 9 / 10 - prior)

/-- The claims secured on one asset never have a privilege of more than nine tenths of its value together. -/
theorem ceilings_fit_into_asset (v p c₁ m₁ c₂ m₂ : NatCents) (h : p ≤ v * 9 / 10) :
    p + ceiling v p c₁ m₁ + ceiling v (p + c₁) c₂ m₂ ≤ v * 9 / 10 := by
  simp only [ceiling, NatCents] at *; omega

/-- A flat worth 200 000 euros with a first mortgage debt of 100 000 euros: the second mortgagee with 120 000 euros has 80 000 privileged. -/
example : ceiling (euros 200000) (euros 100000) (euros 120000) (euros 150000) = euros 80000 := by decide

/-- What the sale of the asset pays to the secured creditor and what goes back to the estate.
    [RDLEG:2020:1 art. 430] «El importe obtenido por la realización de los bienes o derechos afectos se destinará al pago del acreedor privilegiado en cantidad que no exceda de la deuda originaria. El
    resto, si lo hubiere, corresponderá a la masa activa. Si no se consiguiese la completa satisfacción del crédito, la parte no satisfecha será tratada en el concurso con la clasificación
    que le corresponda.»
    [RDLEG:2020:1 art. 213] «cualquiera que fuere el valor atribuido en el inventario»
    [RDLEG:2020:1 art. 431] «los pagos se realizarán conforme a la prioridad temporal que para cada crédito resulte del cumplimiento de los requisitos y formalidades previstos en su
    legislación específica para su oponibilidad a terceros.» -/
def fromAsset (proceeds : NatCents) : List NatCents → List NatCents
  | [] => []
  | debt :: later => min debt proceeds :: fromAsset (proceeds - min debt proceeds) later

/-! ## The waterfall -/

/-- Payment of the classes one after the other, in the order of `Class.place`: each takes what it needs from what the ones before left. -/
def waterfall (money : NatCents) : List NatCents → List NatCents
  | [] => []
  | owed :: later => min owed money :: waterfall (money - min owed money) later

/-- Conservation: the classes together receive the whole estate, or everything they are owed if that is less. -/
theorem waterfall_total (m : NatCents) (l : List NatCents) : (waterfall m l).sum = min l.sum m := by
  induction l generalizing m with
  | nil => simp [waterfall]
  | cons a l ih =>
    simp only [waterfall, List.sum_cons, ih, NatCents] at *
    omega

theorem waterfall_zero (l : List NatCents) : ∀ x ∈ waterfall 0 l, x = 0 := by
  induction l with
  | nil => simp [waterfall]
  | cons a l ih => simp [waterfall]; exact ih

/-- Priority: while a class is not paid in full, no class behind it receives a cent. -/
theorem later_classes_wait (m owed : NatCents) (l : List NatCents) (h : m < owed) :
    ∀ x ∈ waterfall (m - min owed m) l, x = 0 := by
  have : m - min owed m = 0 := by simp only [NatCents] at *; omega
  rw [this]; exact waterfall_zero l

/-- The queue of an asset with several mortgages obeys the same rule. -/
theorem fromAsset_eq_waterfall (m : NatCents) (l : List NatCents) : fromAsset m l = waterfall m l := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => simp [fromAsset, waterfall, ih]

/-- Share of one creditor in a class for which `available` is there. [RDLEG:2020:1 art. 433] «Los créditos ordinarios serán satisfechos a prorrata, conjuntamente con la parte de los créditos con
    privilegio especial en que no hubieran sido satisfechos con cargo a los bienes y derechos afectos, salvo que tuvieran la consideración de subordinados.» Fractions of a cent stay
    in the estate. -/
def proRata (available classTotal claim : NatCents) : NatCents := if classTotal ≤ available then claim else claim * available / classTotal

theorem proRata_le_claim (a t c : NatCents) : proRata a t c ≤ c := by
  unfold proRata
  split
  · exact Nat.le_refl _
  · next h =>
    simp only [NatCents] at *
    rcases Nat.eq_zero_or_pos t with z | pos
    · subst z; omega
    · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm t c]; exact Nat.mul_le_mul_left c (by omega))

/-- Two creditors of the same class are never paid more than there is. -/
theorem proRata_fits (a c d : NatCents) (h : a < c + d) : proRata a (c + d) c + proRata a (c + d) d ≤ a := by
  have n : ¬ c + d ≤ a := Nat.not_le.2 h
  have p : 0 < c + d := Nat.lt_of_le_of_lt (Nat.zero_le a) h
  simp only [proRata, n, ite_false]
  apply Nat.le_of_mul_le_mul_right _ p
  have x := Nat.div_mul_le_self (c * a) (c + d)
  have y := Nat.div_mul_le_self (d * a) (c + d)
  calc (c * a / (c + d) + d * a / (c + d)) * (c + d)
      = c * a / (c + d) * (c + d) + d * a / (c + d) * (c + d) := Nat.add_mul _ _ _
    _ ≤ c * a + d * a := Nat.add_le_add x y
    _ = a * (c + d) := by rw [← Nat.add_mul, Nat.mul_comm]

/-- The larger claim of a class receives no less. -/
theorem proRata_mono (a t c d : NatCents) (h : c ≤ d) : proRata a t c ≤ proRata a t d := by
  unfold proRata
  split
  · exact h
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Interest that stopped is paid only from what is left after all classes, at the agreed or else the legal rate.
    [RDLEG:2020:1 art. 440] «Si resultara remanente después del pago de la totalidad de los créditos concursales, procederá el pago, total o parcial, de los intereses cuyo devengo hubiese quedado
    suspendido por efecto de la declaración de concurso» -/
def stoppedInterestPaid (money claims interest : NatCents) : NatCents := min interest (money - claims)

theorem interest_after_all_claims (m c i : NatCents) (h : 0 < stoppedInterestPaid m c i) : c < m := by
  simp only [stoppedInterestPaid, NatCents] at *; omega

/-- A creditor of several joint debtors, all insolvent, receives no more than his claim. [RDLEG:2020:1 art. 438] «la suma de lo percibido en todos los concursos no podrá exceder del importe del
    crédito.»
    [RDLEG:2020:1 art. 437] «hasta que, sumados a los que perciba por su crédito, cubran el importe total de este.» -/
def nextPayment (claim received dividend : NatCents) : NatCents := min dividend (claim - received)

theorem never_more_than_claim (c r d : NatCents) (h : r ≤ c) : r + nextPayment c r d ≤ c := by
  simp only [nextPayment, NatCents] at *; omega

/-- Class of a claim that a surety took over by paying it. [RDLEG:2020:1 art. 263] «se reconocerán por su importe sin limitación alguna y sin perjuicio de la sustitución del
    titular del crédito en caso de pago por el fiador. Una vez realizado el pago, con subrogación del fiador en la posición jurídica del acreedor afianzado, la administración
    concursal deberá reclasificar el crédito optando por la clasificación de inferior grado de entre las que correspondan al acreedor o al fiador.»
    [RDLEG:2020:1 art. 243] The wage guarantee fund keeps the rank: «no afectará al carácter y a la clasificación de esos créditos.» -/
def afterPaymentBySurety (creditor surety : Class) : Class := if creditor.place ≤ surety.place then surety else creditor

/-- A director who stood surety for a bank loan of his company comes behind the ordinary creditors once he has paid. -/
theorem director_surety_subordinated : afterPaymentBySurety .ordinary (.subordinated 5) = .subordinated 5 := by decide

/-- What the original claim was, as far as a change of creditor matters. -/
inductive Transferred where
  /-- Wages, or severance for the end of employment. -/
  | labour
  /-- Withheld taxes and contributions, or a claim of public law with general privilege. -/
  | publicPrivileged
  | other
  deriving DecidableEq, Repr

/-- The new creditor. -/
inductive Acquirer where
  | wageFund
  | publicBody
  /-- A joint debtor, surety or *avalista* who paid; the class that his own claim would have. -/
  | payer (own : Class)
  /-- A person specially related to the insolvent debtor; the class that his own claim would have. -/
  | related (own : Class)
  | stranger
  deriving DecidableEq, Repr

/-- Class of a recognised claim after it passed to another; `none`: the new holder does not take the place of the worker.
    [RDLEG:2020:1 art. 310] «se mantendrá la clasificación del crédito correspondiente al acreedor inicial.» «Respecto de los créditos salariales o por indemnización derivada de extinción de la
    relación laboral, la subrogación únicamente procederá a favor del Fondo de Garantía Salarial.» «el carácter privilegiado únicamente se mantendrá cuando el acreedor posterior sea un organismo
    público.» «optando por la clasificación de inferior grado de entre las que correspondan al acreedor o a dicha persona especialmente relacionada con el concursado.»
    Reading adopted: a public claim that loses its privilege becomes ordinary. -/
def afterTransfer (was : Class) (t : Transferred) (a : Acquirer) : Option Class :=
  match t, a with
  | .labour, .wageFund => some was
  | .labour, _ => none
  | _, .payer own => some (afterPaymentBySurety (unprivileged t was) own)
  | _, .related own => some (afterPaymentBySurety (unprivileged t was) own)
  | .publicPrivileged, .publicBody => some was
  | _, _ => some (unprivileged t was)
where
  unprivileged (t : Transferred) (c : Class) : Class :=
    match t, c with
    | .publicPrivileged, .general _ => .ordinary
    | _, c => c

/-- A tax claim sold to a fund becomes ordinary, one sold to a director of the debtor subordinated; a supplier's claim keeps its class with any stranger. -/
theorem transfer_examples :
    afterTransfer (.general 4) .publicPrivileged .stranger = some .ordinary ∧
    afterTransfer (.general 4) .publicPrivileged (.related (.subordinated 5)) = some (.subordinated 5) ∧
    afterTransfer .ordinary .other .stranger = some .ordinary ∧ afterTransfer (.general 1) .labour .stranger = none := by decide

/-- Whether an agreement of creditors on who is paid first among them binds the administrator. [RDLEG:2020:1 art. 435] «Siempre que no cause perjuicio a tercero y forme parte de él el deudor, el pacto de
    subordinación relativa entre acreedores se reconocerá en el concurso y será ejecutable dentro del mismo.» -/
def subordinationAgreementWorks (debtorIsParty harmsThird : Bool) : Bool := debtorIsParty && !harmsThird

/-! ## Estate claims: when they are paid, and what if the money is short -/

inductive EstateClaim where
  | wages | maintenance | taxOrSocialSecurity | other
  deriving DecidableEq, Repr

/-- Whether the administrator can postpone the payment. [RDLEG:2020:1 art. 245] «Los créditos por salarios que tengan la consideración de créditos contra la masa se pagarán de forma inmediata.» «se pagarán a
    sus respectivos vencimientos.» «podrá alterar por interés del concurso la regla del pago al vencimiento si la masa activa fuera suficiente para la satisfacción de todos los
    créditos contra la masa. La postergación del pago de los créditos contra la masa no podrá afectar a los créditos por alimentos, a los créditos laborales, a los créditos
    tributarios ni a los de la seguridad social.»
    [RDLEG:2020:1 art. 244] They are paid «con cargo a los bienes y derechos no afectos al pago de créditos con privilegio especial.» -/
def mayPostpone (c : EstateClaim) (estateSufficient interestOfEstate : Bool) : Bool := c == .other && estateSufficient && interestOfEstate

/-- [RDLEG:2020:1 art. 248] «Las ejecuciones judiciales o administrativas para hacer efectivos créditos contra la masa solo podrán iniciarse a partir de la fecha de eficacia del convenio.» «no impedirá el
    devengo de los intereses, recargos y demás obligaciones por razón de la falta de pago a su vencimiento del crédito contra la masa.» -/
def mayEnforceEstateClaim (compositionEffective : Option Date) (today : Date) : Bool :=
  match compositionEffective with
  | none => false
  | some e => decide (e ≤ today)

/-- Place of an estate claim after the administrator reported that the assets do not suffice; the lowest is paid first.
    [RDLEG:2020:1 art. 250] «tendrán preferencia de cobro los créditos vencidos o que venzan después de esa comunicación que sean imprescindibles para la liquidación de la masa activa.» «El pago de
    los créditos contra la masa que no sean imprescindibles para la liquidación de la masa activa se satisfarán por el orden establecido en el artículo 242.1, sin perjuicio de lo
    establecido en el siguiente apartado.» «Tendrán prelación sobre los créditos del artículo 242.1.2.º los créditos por salarios e indemnizaciones por despido o extinción de los
    contratos de trabajo generados tras la declaración del concurso en la cuantía que resulte de multiplicar el triple del salario mínimo interprofesional por el número de días de
    salario pendientes de pago.»
    `number` is the number of art. 242.1; `laterWages` the wages and severance of the last sentence, within their ceiling. -/
inductive ShortEstate where
  | indispensable
  | laterWages
  | numbered (number : Nat)
  deriving DecidableEq, Repr

def ShortEstate.place : ShortEstate → Nat
  | .indispensable => 0
  | .laterWages => 3
  | .numbered n => if n ≤ 1 then 2 else 2 * n

/-- Injured people come before later wages, later wages before those of the last thirty days, and the ordinary running debts (number 11) far behind. -/
theorem short_estate_order :
    ShortEstate.indispensable.place < (ShortEstate.numbered 1).place ∧ (ShortEstate.numbered 1).place < ShortEstate.laterWages.place ∧
    ShortEstate.laterWages.place < (ShortEstate.numbered 2).place ∧ (ShortEstate.numbered 2).place < (ShortEstate.numbered 11).place := by decide

/-- Rights of a claim that depends on a condition or is disputed in court.
    [RDLEG:2020:1 art. 261] «serán reconocidos en el concurso como créditos contingentes sin cuantía propia y con la clasificación que corresponda, admitiéndose a sus titulares como acreedores
    legitimados en el procedimiento sin más limitaciones que la suspensión de los derechos de adhesión, de voto y de cobro.» «Los créditos sometidos a condición resolutoria se
    reconocerán como condicionales y, en tanto no se cumpla la condición, disfrutarán de los derechos concursales que correspondan a su cuantía y clasificación.»
    [RDLEG:2020:1 art. 262] «Los créditos litigiosos seguirán el mismo régimen de los créditos sometidos a condición suspensiva.» «desde que se conteste la demanda relativa al mismo.» -/
def mayVoteAndCollect (suspensiveConditionPending answeredInCourt : Bool) : Bool := !suspensiveConditionPending && !answeredInCourt

/-! ## Worked case -/

/-- An estate of 100 000 euros without mortgages. Fees and running debts 30 000; a public claim of 10 000 withheld, 20 000 other tax and 5 000 surcharges; suppliers 80 000; a loan
    of the majority member 50 000. The tax office has 20 000 privileged and 10 000 ordinary: suppliers and tax office share 50 000 for 90 000; the member receives nothing. -/
theorem worked_case :
    publicClaim (euros 10000) (euros 20000) (euros 5000) = ⟨0, euros 20000, euros 10000, euros 5000⟩ ∧
    waterfall (euros 100000) [euros 30000, euros 20000, euros 90000, euros 5000, euros 50000] = [euros 30000, euros 20000, euros 50000, 0, 0] ∧
    proRata (euros 50000) (euros 90000) (euros 80000) = 4444444 := by decide

end SpanishLaw.Business.CreditorsRanking
