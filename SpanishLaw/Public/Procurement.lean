import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Public contracts I: scope, value, thresholds, who may contract, procedures, tender times, guarantees, criteria

The thresholds of harmonised contracts are those in force from 1 January 2026 (Order HAC/1517/2025); they change every two years.
COVERS L:2017:9 3, 13-18, 20-26, 65, 71-73, 77, 99, 101, 106-108, 118-120, 131, 145-147, 149, 156, 158-159, 168
COVERS L:2017:9 da-2, da-4, da-12, da-48, da-54
LEFT OUT L:2017:9 3: list of the bodies of the public sector; parties, unions and associations with public financing
LEFT OUT L:2017:9 13: parts of a complete work and works by the administration itself
LEFT OUT L:2017:9 16: limits of the supply contract against intangible property and software
LEFT OUT L:2017:9 18: mixed contracts with concessions or with contracts outside the act
LEFT OUT L:2017:9 23: subsidised contracts
LEFT OUT L:2017:9 25, 26: catalogue of private contracts of the administration and the rules for contracting bodies that are no administration
LEFT OUT L:2017:9 72, 73: who declares a prohibition, its territorial reach and its registration
LEFT OUT L:2017:9 99: limits on the number of lots, combined offers
LEFT OUT L:2017:9 101: value of leases, insurance, banking and dynamic systems
LEFT OUT L:2017:9 119: shorter internal terms and the reductions in negotiated and restricted procedures
LEFT OUT L:2017:9 120: accounts to the Council of Ministers and payment of the emergency
LEFT OUT L:2017:9 145, 146, 149: catalogue of social and environmental criteria and steps of the assessment
LEFT OUT L:2017:9 159: conduct of the simplified procedure
LEFT OUT L:2017:9 168: cases of the negotiated procedure for products of research, commodity markets and liquidation sales
LEFT OUT L:2017:9 da-2: contracting boards, composition of the table, joint purchasing
LEFT OUT L:2017:9 da-54: file of the minor contracts of research bodies
LEFT OUT L:2017:9 2, 4-12, 19, 27-64, 66-70, 74-76, 78-98, 100, 102-105: scope exclusions, organisation, solvency; some in `ProcurementPerformance`
-/

namespace SpanishLaw.Public.Procurement

open SpanishLaw.Core

/-! ## Kinds of contract and body -/

/-- Kinds of contract. [L:2017:9 art. 13] «La ejecución de una obra, aislada o conjuntamente con la redacción del proyecto» [L:2017:9 art. 16] «los que tienen por objeto la adquisición, el arrendamiento financiero, o el arrendamiento, con o sin opción de compra, de productos o bienes
    muebles» [L:2017:9 art. 17] «prestaciones de hacer consistentes en el desarrollo de una actividad o dirigidas a la obtención de un resultado distinto de una obra o suministro» -/
inductive Kind where
  | works | supply | service
  /-- Social and other special services of annex IV. -/
  | specialService
  | worksConcession | serviceConcession
  deriving DecidableEq, Repr

def Kind.concession : Kind → Bool
  | .worksConcession | .serviceConcession => true
  | _ => false

/-- Whether the exploitation right makes a concession: the operational risk must pass. [L:2017:9 art. 14] «deberá implicar la transferencia al concesionario de un riesgo operacional en la explotación de dichas obras abarcando el riesgo de demanda o el de suministro, o ambos» «cuando no esté garantizado que, en
    condiciones normales de funcionamiento, el mismo vaya a recuperar las inversiones realizadas ni a cubrir los costes» «no es meramente nominal o desdeñable»
    [L:2017:9 art. 15] «El derecho de explotación de los servicios implicará la transferencia al concesionario del riesgo operacional» -/
def isConcession (paidByRightToExploit recoveryGuaranteed lossMerelyNominal : Bool) : Bool :=
  paidByRightToExploit && !recoveryGuaranteed && !lossMerelyNominal

/-- A service may not carry public authority. [L:2017:9 art. 17] «No podrán ser objeto de estos contratos los servicios que impliquen ejercicio de la autoridad inherente a los poderes públicos.» -/
def mayBeContractedOut (publicAuthority : Bool) : Bool := !publicAuthority

/-- Rules for awarding a contract of supplies and services together. [L:2017:9 art. 18] «el objeto principal se determinará en función de cuál sea el mayor de los valores estimados de los respectivos servicios o suministros» Equal values: the act is silent. -/
def mixedSupplyService (supplyValue serviceValue : NatCents) : Option Kind :=
  if serviceValue < supplyValue then some .supply else if supplyValue < serviceValue then some .service else none

/-- [L:2017:9 art. 3] «Dentro del sector público, y a los efectos de esta Ley, tendrán la consideración de Administraciones Públicas las siguientes entidades» «Se considerarán poderes adjudicadores, a efectos de esta Ley, las siguientes entidades» -/
inductive Body where
  | administration | otherContractingAuthority | otherPublicSector
  deriving DecidableEq, Repr

inductive Law where
  | administrative | privateLaw
  deriving DecidableEq, Repr

/-- Law of the effects of the contract. [L:2017:9 art. 25] «Tendrán carácter administrativo los contratos siguientes, siempre que se celebren por una Administración Pública: a) Los contratos de obra, concesión de obra, concesión de servicios, suministro y servicios.»
    [L:2017:9 art. 24] «podrán estar sometidos a un régimen jurídico de derecho administrativo o de derecho privado» [L:2017:9 art. 26] «Los celebrados por entidades del sector público que siendo poder adjudicador no reúnan la condición de Administraciones Públicas.»
    `financialOrArtistic`: financial services, artistic creation, shows, subscriptions; `specialOfAdministration`: another contract tied to the specific business or a public purpose of the administration.
    The private contracts of an administration named under `financialOrArtistic` keep some rules of the act when they are of harmonised regulation: [L:2017:9 art. 26] «salvo lo establecido en los artículos de esta Ley relativos a las condiciones especiales de ejecución, modificación, cesión, subcontratación y
    resolución de los contratos, que les serán de aplicación cuando el contrato esté sujeto a regulación armonizada». -/
def lawOfEffects (b : Body) (typical financialOrArtistic specialOfAdministration : Bool) : Law :=
  if b == .administration && ((typical && !financialOrArtistic) || specialOfAdministration) then .administrative else .privateLaw

/-! ## Value and thresholds -/

/-- Parts of the estimated value, without value added tax. [L:2017:9 art. 101] «el órgano de contratación tomará el importe total, sin incluir el Impuesto sobre el Valor Añadido, pagadero según sus estimaciones» «Cualquier forma de opción eventual y las eventuales prórrogas del contrato.» «se considerará valor estimado
    del contrato el importe máximo que este pueda alcanzar, teniendo en cuenta la totalidad de las modificaciones al alza previstas» For works also «el valor total estimado de los suministros necesarios para su ejecución que hayan sido puestos a disposición del contratista». For a concession `base` is «el importe neto de la
    cifra de negocios». -/
structure ValueParts where
  base : Nat
  optionsAndExtensions : Nat
  prizesToBidders : Nat
  foreseenIncreases : Nat
  suppliedByAuthority : Nat
  deriving DecidableEq, Repr

def ValueParts.estimated (v : ValueParts) : Nat := v.base + v.optionsAndExtensions + v.prizesToBidders + v.foreseenIncreases + v.suppliedByAuthority

/-- Services without a total price. [L:2017:9 art. 101] «si tienen una duración determinada igual o inferior a cuarenta y ocho meses, el valor total estimado correspondiente a toda su duración. Si la duración es superior a cuarenta y ocho meses o no se encuentra fijada por referencia a un período de tiempo cierto, el
    valor mensual multiplicado por 48» -/
def openPriceService (monthly : NatCents) (months : Option Nat) : NatCents :=
  match months with
  | some m => if m ≤ 48 then monthly * m else monthly * 48
  | none => monthly * 48

/-- State: general administration, its autonomous bodies, the bodies of social security. -/
inductive Buyer where
  | state | other
  deriving DecidableEq, Repr

/-- Estimated value from which a contract is of harmonised regulation. The defence sector's purchases outside annex II follow the higher sum: pass `Buyer.other`.
    [L:2017:9 art. 20] «Están sujetos a regulación armonizada los contratos de obras, de concesión de obras y de concesión de servicios cuyo valor estimado sea igual o superior a 5.404.000 euros.»
    [L:2017:9 art. 21] «140.000 euros, cuando se trate de contratos adjudicados por la Administración General del Estado, sus Organismos Autónomos, o las Entidades Gestoras y Servicios Comunes de la Seguridad Social. No obstante, cuando los contratos se adjudiquen por órganos de contratación que pertenezcan al sector
    de la defensa, este umbral solo se aplicará respecto de los contratos de suministro que tengan por objeto los productos enumerados en el anexo II. b) 216.000 euros»
    [L:2017:9 art. 22] «216.000 euros, cuando los contratos hayan de adjudicarse por entidades del sector público distintas» «750.000 euros, cuando se trate de contratos que tengan por objeto los servicios sociales y otros servicios específicos enumerados en el anexo IV» -/
def harmonisedFrom (k : Kind) (b : Buyer) : NatCents :=
  match k, b with
  | .works, _ | .worksConcession, _ | .serviceConcession, _ => euros 5404000
  | .specialService, _ => euros 750000
  | .supply, .state | .service, .state => euros 140000
  | .supply, .other | .service, .other => euros 216000

/-- `excluded`: one of the contracts that article 19 takes out whatever their value. -/
def harmonised (excluded : Bool) (k : Kind) (b : Buyer) (value : NatCents) : Bool := !excluded && decide (harmonisedFrom k b ≤ value)

/-- The same service contract of 200,000 € is harmonised for the State and not for a municipality. -/
theorem state_and_municipality : harmonised false .service .state (euros 200000) = true ∧ harmonised false .service .other (euros 200000) = false := by decide

/-- Whether one lot may be awarded outside the harmonised rules although all lots together reach the threshold.
    [L:2017:9 art. 20] «No obstante lo dispuesto en el párrafo anterior, los órganos de contratación podrán exceptuar de estas normas a los lotes cuyo valor estimado sea inferior a un millón de euros, siempre que el importe acumulado de los lotes exceptuados no sobrepase el 20 por 100 del valor acumulado de la totalidad»
    [L:2017:9 art. 21] «No obstante, los órganos de contratación podrán exceptuar de estas normas a los lotes cuyo valor estimado sea inferior a 80.000 euros, siempre que el importe acumulado de los lotes exceptuados no sobrepase el 20 por 100»
    [L:2017:9 art. 22] «No obstante, los órganos de contratación podrán exceptuar de estas normas a los lotes cuyo valor estimado sea inferior a 80.000 euros, siempre que el importe acumulado de los lotes exceptuados no sobrepase el 20 por 100» -/
def lotMayBeExcepted (works : Bool) (lot allExcepted allLots : NatCents) : Bool :=
  decide (lot < if works then euros 1000000 else euros 80000) && decide (5 * allExcepted ≤ allLots)

/-- [L:2017:9 art. 118] «Se consideran contratos menores los contratos de valor estimado inferior a 40.000 euros, cuando se trate de contratos de obras, o a 15.000 euros, cuando se trate de contratos de suministro o de servicios, sin perjuicio de lo dispuesto en el artículo 229»
    [L:2017:9 art. da-54] «tendrán en todo caso la consideración de contratos menores los contratos de suministro o de servicios de valor estimado inferior o igual a 50.000 euros que se celebren por los agentes públicos del Sistema Español de Ciencia, Tecnología e Innovación, siempre que no vayan destinados a servicios
    generales y de infraestructura del órgano de contratación» Concessions are never minor. -/
def minor (k : Kind) (researchBodyForResearch : Bool) (value : NatCents) : Bool :=
  match k with
  | .works => decide (value < euros 40000)
  | .supply | .service | .specialService => decide (value < euros 15000) || (researchBodyForResearch && decide (value ≤ euros 50000))
  | .worksConcession | .serviceConcession => false

/-- What the file of a minor contract needs. [L:2017:9 art. 118] «un informe del órgano de contratación justificando de manera motivada la necesidad del contrato y que no se está alterando su objeto con el fin de evitar la aplicación de los umbrales» «la aprobación del gasto y la incorporación al mismo de la factura
    correspondiente» «el presupuesto de las obras, sin perjuicio de que deba existir el correspondiente proyecto cuando sea requerido» The report «no será de aplicación en aquellos contratos cuyo pago se verifique a través del sistema de anticipos de caja fija u otro similar» «siempre y cuando el valor estimado del contrato no exceda de 5.000 euros». -/
def minorFileComplete (works pettyCash : Bool) (value : NatCents) (report approval invoice budget : Bool) : Bool :=
  (report || (pettyCash && decide (value ≤ euros 5000))) && approval && invoice && (!works || budget)

/-- Urgent health care outside the rules on preparation and award. [L:2017:9 art. 131] «En los contratos relativos a la prestación de asistencia sanitaria en supuestos de urgencia y con un valor estimado inferior a 30.000 euros, no serán de aplicación las disposiciones de esta Ley relativas a la preparación y adjudicación del contrato.» -/
def urgentHealthCareFree (urgentHealthCare : Bool) (value : NatCents) : Bool := urgentHealthCare && decide (value < euros 30000)

/-- Direct award to any able and qualified firm: the act asks for no second offer. [L:2017:9 art. 131] «Los contratos menores podrán adjudicarse directamente a cualquier empresario con capacidad de obrar y que cuente con la habilitación profesional necesaria» All other contracts go by the open or restricted procedure, «salvo los contratos de concesión de servicios especiales del Anexo IV, que se adjudicarán mediante este último procedimiento». -/
def offersNeededForMinor : Nat := 1

/-- FINDING: value added tax does not count, so a firm is paid 18,148.79 € under a contract of less than 15,000 €; and only a purpose of evasion makes several contracts one. Two contracts of 14,000 € each with the same firm are both minor by value.
    [L:2017:9 art. 99] «No podrá fraccionarse un contrato con la finalidad de disminuir la cuantía del mismo y eludir así los requisitos de publicidad o los relativos al procedimiento de adjudicación que correspondan.» [L:2017:9 art. 101] «sin incluir el Impuesto sobre el Valor Añadido» -/
theorem each_part_is_minor : minor .service false (euros 14000) = true ∧ minor .service false (euros 28000) = false ∧
    minor .service false 1499900 = true ∧ applyBpsHalfUp 1499900 12100 = 1814879 := by decide

/-- Whether splitting breaks the ban. `purpose`: assessment that it was done to lower the value and so escape publicity or procedure. -/
def splitForbidden (purpose : Finding) : Option Bool := purpose.decide true false

/-- Whether lots are needed. [L:2017:9 art. 99] «deberá preverse la realización independiente de cada una de sus partes mediante su división en lotes» «el órgano de contratación podrá no dividir en lotes el objeto del contrato cuando existan motivos válidos, que deberán justificarse debidamente en el expediente, salvo en los casos de
    contratos de concesión de obras» -/
def singleContractAllowed (k : Kind) (divisible validReasonInFile : Bool) : Bool := !divisible || validReasonInFile || k == .worksConcession

/-! ## Who may contract -/

/-- [L:2017:9 art. 65] «Solo podrán contratar con el sector público las personas naturales o jurídicas, españolas o extranjeras, que tengan plena capacidad de obrar, no estén incursas en alguna prohibición de contratar, y acrediten su solvencia económica y financiera y técnica o profesional o, en los casos en que así lo exija esta
    Ley, se encuentren debidamente clasificadas.» «Los contratistas deberán contar, asimismo, con la habilitación empresarial o profesional que, en su caso, sea exigible» -/
def fit (capacity barred solvencyOrClass licensed : Bool) : Bool := capacity && !barred && solvencyOrClass && licensed

/-- Whether only a classified firm will do. [L:2017:9 art. 77] «Para los contratos de obras cuyo valor estimado sea igual o superior a 500.000 euros será requisito indispensable que el empresario se encuentre debidamente clasificado» «Para los contratos de servicios no será exigible la clasificación del empresario.» «Por Real Decreto podrá exceptuarse la necesidad de clasificación para determinados tipos de contratos de obras» `excepted`: a royal
    decree excepts the type, or the first tender found no classified firm and the same contract is tendered again. -/
def classificationNeeded (k : Kind) (value : NatCents) (excepted : Bool) : Bool := k == .works && decide (euros 500000 ≤ value) && !excepted

/-- Prohibitions, in the order of [L:2017:9 art. 71] «a) Haber sido condenadas mediante sentencia firme por delitos de terrorismo» «b) Haber sido sancionadas con carácter firme por infracción grave en materia profesional» «c) Haber solicitado la declaración de concurso voluntario, haber sido declaradas insolventes en cualquier
    procedimiento, hallarse declaradas en concurso, salvo que en este haya adquirido eficacia un convenio o se haya iniciado un expediente de acuerdo extrajudicial de pagos» «d) No hallarse al corriente en el cumplimiento de las obligaciones tributarias o de Seguridad Social» «e) Haber incurrido en falsedad al efectuar la
    declaración responsable» «f) Estar afectado por una prohibición de contratar impuesta en virtud de sanción administrativa firme» «a) Haber retirado indebidamente su proposición» «b) Haber dejado de formalizar el contrato» «c) Haber incumplido las cláusulas que son esenciales en el contrato» «d) Haber dado lugar, por causa de la que hubiesen sido
    declarados culpables, a la resolución firme de cualquier contrato»
    They pass to others: «Las prohibiciones de contratar afectarán también a aquellas empresas de las que, por razón de las personas que las rigen o de otras circunstancias, pueda presumirse que son continuación o que derivan, por transformación, fusión o sucesión, de otras empresas en las que hubiesen concurrido
    aquellas.» A conflict of interest reaches spouse, partner, ascendants, descendants and relatives to the second degree. -/
inductive Bar where
  | conviction | seriousSanction | insolvency | taxOrSocialSecurityDebt | falseStatement | subsidyOrTaxSanction | conflictOfInterest | hiredFormerOfficial
  | offerWithdrawn | contractNotSigned | essentialClauseBroken | guiltyTermination
  deriving DecidableEq, Repr

/-- Whether the contracting body applies the prohibition by itself. `terms`: the judgment or sanction fixes reach and length. [L:2017:9 art. 72] «Las prohibiciones de contratar relativas a las circunstancias contenidas en las letras c), d), f), g) y h) del apartado 1 del artículo anterior, se apreciarán directamente por los órganos de
    contratación, subsistiendo mientras concurran las circunstancias» «cuando la sentencia o la resolución administrativa se hubiera pronunciado expresamente sobre su alcance y duración» -/
def Bar.worksDirectly (terms : Bool) : Bar → Bool
  | .insolvency | .taxOrSocialSecurityDebt | .subsidyOrTaxSanction | .conflictOfInterest | .hiredFormerOfficial => true
  | .conviction | .seriousSanction => terms
  | _ => false

/-- Longest duration in years when nothing is fixed; `none`: as long as the circumstance lasts. [L:2017:9 art. 72] «En los casos en los que esta no haya establecido plazo, esa duración no podrá exceder de cinco años desde la fecha de la condena por sentencia firme. En el resto de los supuestos, el plazo de duración no podrá exceder de
    tres años» For a hired former high official: [L:2017:9 art. 71] «La prohibición de contratar se mantendrá durante el tiempo que permanezca dentro de la organización de la empresa la persona contratada con el límite máximo de dos años a contar desde el cese como alto cargo.» Those two years run from the end of
    the office, the others from the judgment, the sanction or the registration. -/
def Bar.maxYears : Bar → Option Nat
  | .conviction => some 5
  | .insolvency | .taxOrSocialSecurityDebt | .subsidyOrTaxSanction | .conflictOfInterest => none
  | .hiredFormerOfficial => some 2
  | _ => some 3

/-- Last day to begin the procedure of declaration; `start` as in the article for each case. For a conviction the time is that of the limitation of the penalty (`none`). [L:2017:9 art. 72] «en el caso de la letra b) del apartado 2 del mismo artículo, si hubiesen transcurrido más de tres meses desde que se produjo la adjudicación» «si
    hubiesen transcurrido más de tres años contados a partir de las siguientes fechas» -/
def Bar.lastStart (start : Date) : Bar → Option Date
  | .contractNotSigned => some (start.addMonths 3)
  | .seriousSanction | .falseStatement | .offerWithdrawn | .essentialClauseBroken | .guiltyTermination => some (start.addYears 3)
  | _ => none

/-- A firm that pays and reforms escapes the declaration, unless it was convicted. [L:2017:9 art. 72] «No procederá, sin embargo, declarar la prohibición de contratar cuando, en sede del trámite de audiencia del procedimiento correspondiente, la persona incursa en la causa de prohibición acredite el pago o compromiso de pago de las
    multas e indemnizaciones» «y la adopción de medidas técnicas, organizativas y de personal apropiadas» «Este párrafo no resultará de aplicación cuando resulte aplicable la causa de prohibición de contratar a que se refiere el artículo 71.1, letra a).» -/
def Bar.curable (b : Bar) (paid measures : Bool) : Bool := b != .conviction && !(b.worksDirectly false) && paid && measures

/-- From when it works. [L:2017:9 art. 73] «producirán efectos desde la fecha en que devinieron firmes la sentencia o la resolución administrativa en los casos en que aquella o esta se hubieran pronunciado sobre el alcance y la duración de la prohibición. En el resto de supuestos, los efectos se producirán desde la fecha de inscripción en el
    registro correspondiente.» «Las prohibiciones de contratar cuya causa fuera la prevista en la letra f) del apartado primero del artículo 71, producirán efectos respecto de las Administraciones Públicas que se establezcan en la resolución sancionadora que las impuso, desde la fecha en que esta devino firme.»
    `none`: the bar exists by the circumstance itself and needs neither decision nor registration. -/
def barEffectiveFrom (b : Bar) (terms : Bool) (final registered : Date) : Option Date :=
  match b with
  | .conviction | .seriousSanction => some (if terms then final else registered)
  | .subsidyOrTaxSanction => some final
  | .insolvency | .taxOrSocialSecurityDebt | .conflictOfInterest | .hiredFormerOfficial => none
  | _ => some registered

/-- Firms with many workers. [L:2017:9 art. 71] «en el caso de empresas de 50 o más trabajadores, no cumplir el requisito de que al menos el 2 por ciento de sus empleados sean trabajadores con discapacidad» «en el caso de empresas de 50 o más trabajadores, no cumplir con la obligación de contar con un plan de igualdad» Tax and social debts
    count as settled «cuando las deudas estén aplazadas, fraccionadas o se hubiera acordado su suspensión con ocasión de la impugnación de tales deudas». Proof is a declaration; «No obstante lo dispuesto en el párrafo anterior, el Consejo de Ministros, mediante Real Decreto, podrá establecer una forma alternativa de acreditación». -/
def largeFirmBarred (workers disabled : Nat) (equalityPlan : Bool) : Bool := decide (50 ≤ workers) && (decide (50 * disabled < workers) || !equalityPlan)

/-- One disabled worker is enough for exactly fifty workers and no longer for fifty-one. -/
theorem two_percent : largeFirmBarred 50 1 true = false ∧ largeFirmBarred 51 1 true = true ∧ largeFirmBarred 49 0 false = false := by decide

/-! ## Reserved contracts -/

/-- For whom participation may be reserved. -/
inductive Reserved where
  /-- Special employment centre of social initiative. -/
  | employmentCentre
  | insertionFirm
  /-- The contract is performed within a programme of sheltered employment. -/
  | shelteredProgramme
  | ordinaryFirm
  deriving DecidableEq, Repr

/-- Whether a firm may take part in a reserved tender. `meetsOwnRules`: it fulfils the requirements of its own law; `share`: disabled or socially excluded workers, basis points.
    [L:2017:9 art. da-4] «a centros especiales de empleo de iniciativa social y a empresas de inserción» «que cumplan con los requisitos establecidos en dicha normativa para tener esta consideración, o un porcentaje mínimo de reserva de la ejecución de estos contratos en el marco de programas de empleo protegido, a
    condición de que el porcentaje de personas trabajadoras con discapacidad o en situación de exclusión social de los Centros Especiales de Empleo, de las empresas de inserción o de los programas sea el previsto en su normativa de referencia y, en todo caso, al menos del treinta por ciento»
    `secondRound`: the tender is opened again because nobody made an admissible offer: «en el que no será exigible para participar tener la condición de centro especial de empleo de iniciativa social o empresa de inserción». -/
def Reserved.mayTakePart (r : Reserved) (meetsOwnRules : Bool) (share : BasisPoints) (secondRound : Bool) : Bool :=
  secondRound || (r != .ordinaryFirm && meetsOwnRules && decide (3000 ≤ share))

/-- What the public sector of the State must reserve in a year, in cents. `lastYear`: its supplies and services of annex VI awarded the year before; `decided`: the share fixed by the Council of Ministers.
    [L:2017:9 art. da-4] «Si transcurrido este plazo el acuerdo no se hubiera adoptado, los órganos de contratación del sector público estatal deberán aplicar el porcentaje mínimo de reserva del quince por ciento, sobre el importe global de los procedimientos de adjudicación de suministros y servicios» -/
def stateReserve (decided : Option BasisPoints) (lastYear : NatCents) : NatCents := applyBpsHalfUp lastYear (decided.getD 1500)

theorem reserved_tenders : Reserved.mayTakePart .insertionFirm true 2999 false = false ∧ Reserved.mayTakePart .insertionFirm true 3000 false = true ∧
    Reserved.mayTakePart .ordinaryFirm true 3000 false = false ∧ Reserved.mayTakePart .ordinaryFirm true 0 true = true := by decide

/-- Whether an organisation may take part in a tender of social, cultural or health services reserved for organisations with a mission of public service; such a contract lasts at most three years.
    [L:2017:9 art. da-48] «Sin perjuicio de lo establecido en la Disposición adicional cuarta» «deberán cumplir todas y cada una de las condiciones siguientes» «Que su objetivo sea la realización de una misión de servicio público vinculada a la prestación de los servicios» «Que los beneficios se reinviertan» «se basen en la propiedad de los empleados, o en principios de participación» «Que el poder adjudicador
    de que se trate no haya adjudicado a la organización un contrato para los servicios en cuestión con arreglo al presente artículo en los tres años precedentes.» «no excederá de tres años» -/
def missionOrganisationFits (publicMission profitsReinvestedOrShared participation wonInLastThreeYears : Bool) : Bool :=
  publicMission && profitsReinvestedOrShared && participation && !wonInLastThreeYears

/-! ## Procedures -/

inductive Procedure where
  /-- Open or restricted. -/
  | ordinary
  | simplified
  | verySimplified
  | direct
  deriving DecidableEq, Repr

/-- Share of points that depends on a judgment of value, in basis points; `intellectual`: engineering, architecture and other intellectual services.
    [L:2017:9 art. 159] «Que su valor estimado sea igual o inferior a 2.000.000 de euros en el caso de contratos de obras, y en el caso de contratos de suministro y de servicios, que su valor estimado sea inferior a las cantidades establecidas en los artículos 21.1, letra a), y 22.1, letra a), de esta Ley» «su ponderación no supere el
    veinticinco por ciento del total, salvo en el caso de que el contrato tenga por objeto prestaciones de carácter intelectual, como los servicios de ingeniería y arquitectura, en que su ponderación no podrá superar el cuarenta y cinco por ciento del total» -/
def simplifiedAllowed (k : Kind) (value : NatCents) (judgmentShare : BasisPoints) (intellectual : Bool) : Bool :=
  !k.concession && (if k == .works then decide (value ≤ euros 2000000) else decide (value < euros 140000)) && decide (judgmentShare ≤ if intellectual then 4500 else 2500)

/-- [L:2017:9 art. 159] «En contratos de obras de valor estimado inferior a 80.000 euros, y en contratos de suministros y de servicios de valor estimado inferior a 60.000 euros, excepto los que tengan por objeto prestaciones de carácter intelectual a los que no será de aplicación este apartado» «se evaluará, en todo caso, con arreglo a
    criterios de adjudicación cuantificables mediante la mera aplicación de fórmulas» -/
def verySimplifiedAllowed (k : Kind) (value : NatCents) (judgmentShare : BasisPoints) (intellectual : Bool) : Bool :=
  !k.concession && !intellectual && judgmentShare == 0 && decide (value < if k == .works then euros 80000 else euros 60000)

/-- The very short way is always inside the simplified one. -/
theorem very_simplified_is_simplified (k : Kind) (v s : Nat) (i : Bool) (h : verySimplifiedAllowed k v s i = true) : simplifiedAllowed k v s i = true := by
  unfold verySimplifiedAllowed at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hi⟩, hs⟩, hv⟩ := h
  subst hi; subst hs
  cases k <;> simp [Kind.concession] at hc <;> simp [simplifiedAllowed, Kind.concession]
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hv (by decide))
  all_goals exact Nat.lt_of_lt_of_le hv (by decide)

/-- For all but the State there is a gap: supplies between 140,000 € and 216,000 € are not harmonised and yet cannot go the simplified way. -/
theorem gap_for_municipalities : harmonised false .supply .other (euros 150000) = false ∧ simplifiedAllowed .supply (euros 150000) 0 false = false := by decide

/-- Whether the negotiated way without a notice is open. [L:2017:9 art. 168] «únicamente en los siguientes casos» -/
inductive NegotiatedGround where
  /-- [L:2017:9 art. 168] «No se haya presentado ninguna oferta; ninguna oferta adecuada», after an open or restricted procedure. -/
  | noSuitableOffer (conditionsKept budgetNotRaised : Bool)
  /-- [L:2017:9 art. 168] «que el contrato tenga por objeto la creación o adquisición de una obra de arte única no integrante del Patrimonio Histórico español o actuación artística única; que no exista competencia por razones técnicas; o que proceda la protección de derechos exclusivos» -/
  | onlyOneSupplier
  | secretOrSecurity
  /-- [L:2017:9 art. 168] «Una imperiosa urgencia resultante de acontecimientos imprevisibles para el órgano de contratación y no imputables al mismo, demande una pronta ejecución del contrato que no pueda lograrse mediante la aplicación de la tramitación de urgencia» -/
  | extremeUrgency (unforeseeable notItsFault urgentWayTooSlow : Bool)
  /-- Additional deliveries by the first supplier, for reasons of compatibility; as a rule at most three years. -/
  | additionalDelivery (incompatibleOtherwise : Bool)
  /-- [L:2017:9 art. 168] «que no hayan transcurrido más de tres años a partir de la celebración del contrato inicial» Repetition of similar works or services. -/
  | repetition (announcedAndCounted : Bool) (initialContract now : Date)
  deriving DecidableEq, Repr

def NegotiatedGround.holds (k : Kind) : NegotiatedGround → Bool
  | .noSuitableOffer a b => a && b
  | .onlyOneSupplier | .secretOrSecurity => true
  | .extremeUrgency a b c => !k.concession && a && b && c
  | .additionalDelivery a => k == .supply && a
  | .repetition a s n => (k == .works || k == .service || k == .specialService) && a && decide (n ≤ s.addYears 3)

/-- Emergency: no file, no form. [L:2017:9 art. 120] «Cuando la Administración tenga que actuar de manera inmediata a causa de acontecimientos catastróficos, de situaciones que supongan grave peligro o de necesidades que afecten a la defensa nacional» «El plazo de inicio de la ejecución de las prestaciones no podrá ser superior a un mes,
    contado desde la adopción del acuerdo» «Si se excediese este plazo, la contratación de dichas prestaciones requerirá la tramitación de un procedimiento ordinario.» -/
def emergencyHolds (catastropheDangerOrDefence : Bool) (ordered begun : Date) : Bool := catastropheDangerOrDefence && decide (begun ≤ ordered.addMonths 1)

/-! ## Time to tender -/

/-- A length in days. [L:2017:9 art. da-12] «Los plazos establecidos por días en esta Ley se entenderán referidos a días naturales, salvo que en la misma se indique expresamente que solo deben computarse los días hábiles. No obstante, si el último día del plazo fuera inhábil, este se entenderá prorrogado al primer día hábil siguiente.» -/
inductive Term where
  | calendar (n : Nat) | working (n : Nat)
  deriving DecidableEq, Repr

def Term.lastDay (p : Place) (start : Date) : Term → Date
  | .calendar n => rollForward p.adminDay searchDays (start.addDays n)
  | .working n => adminDaysExpiry p start n

/-- What shortens the time in a harmonised open procedure. The act does not say whether two reasons add up; one is given. -/
inductive Reduction where
  | nothing | priorNotice | urgency | electronicOffers
  deriving DecidableEq, Repr

/-- Shortest time for offers in the open procedure with harmonised regulation, from the sending of the notice. [L:2017:9 art. 156] «no será inferior a treinta y cinco días, para los contratos de obras, suministros y servicios, y a treinta días para las concesiones de obras y servicios» «el plazo general de presentación de proposiciones podrá reducirse
    a quince días» «otro plazo que no será inferior a quince días» «podrá reducirse el plazo general de presentación de proposiciones en cinco días» «En las concesiones de obras y de servicios solo se podrá reducir el plazo general cuando se dé la circunstancia establecida en la letra c) del apartado anterior.»
    [L:2017:9 art. 156] The notice of information must have been sent «con una antelación máxima de doce meses y mínima de treinta y cinco días antes». The profile of the contracting body carries the notice too, «Sin perjuicio de lo establecido en el apartado 3 del artículo 135 respecto de la obligación de publicar previamente» in the Official Journal of the Union. -/
def harmonisedOpenTerm (k : Kind) (r : Reduction) : Term :=
  if k.concession then .calendar (if r == .electronicOffers then 25 else 30)
  else match r with
    | .nothing => .calendar 35
    | .priorNotice | .urgency => .calendar 15
    | .electronicOffers => .calendar 30

/-- Half, rounded up; the act does not say how to halve an odd number. Reading adopted in favour of the bidder. -/
def halfDays (n : Nat) : Nat := (n + 1) / 2

/-- Shortest time for offers without harmonised regulation, from the day after the notice in the profile of the contracting body.
    [L:2017:9 art. 156] «el plazo de presentación de proposiciones no será inferior a quince días, contados desde el día siguiente al de la publicación del anuncio de licitación del contrato en el perfil de contratante. En los contratos de obras y de concesión de obras y concesión de servicios, el plazo será, como mínimo, de veintiséis días.»
    [L:2017:9 art. 119] «los plazos establecidos en esta Ley para la licitación, adjudicación y formalización del contrato se reducirán a la mitad, salvo los siguientes»
    [L:2017:9 art. 159] «no podrá ser inferior a quince días a contar desde el siguiente a la publicación en el perfil de contratante del anuncio de licitación. En los contratos de obras el plazo será como mínimo de veinte días.» «no se producirá la reducción de plazos» «no podrá ser inferior a diez días hábiles, a contar desde el siguiente a la publicación»
    «cuando se trate de compras corrientes de bienes disponibles en el mercado el plazo será de 5 días hábiles» -/
def ordinaryOpenTerm (proc : Procedure) (k : Kind) (urgent currentGoods : Bool) : Option Term :=
  match proc with
  | .ordinary =>
    let n := if k == .works || k.concession then 26 else 15
    some (.calendar (if urgent then halfDays n else n))
  | .simplified => some (.calendar (if k == .works then 20 else 15))
  | .verySimplified => some (.working (if currentGoods then 5 else 10))
  | .direct => none

/-- Urgency turns the order round: the ordinary way for works then gives thirteen days, the simplified one keeps twenty. -/
theorem urgency_makes_simplified_slower :
    ordinaryOpenTerm .ordinary .works true false = some (.calendar 13) ∧ ordinaryOpenTerm .simplified .works true false = some (.calendar 20) := by decide

/-- A notice of 1 July 2026 for works outside the simplified way: 27 July. -/
theorem works_example : (Term.calendar 26).lastDay .plain ⟨2026, 7, 1⟩ = ⟨2026, 7, 27⟩ := by decide

/-- Time to award, from the opening of the offers; afterwards a bidder may take back the offer. [L:2017:9 art. 158] «Cuando el único criterio para seleccionar al adjudicatario del contrato sea el del precio, la adjudicación deberá recaer en el plazo máximo de quince días a contar desde el siguiente al de apertura de las proposiciones.» «el plazo máximo para
    efectuar la adjudicación será de dos meses a contar desde la apertura de las proposiciones, salvo que se hubiese establecido otro en el pliego» «Los plazos indicados en los apartados anteriores se ampliarán en quince días hábiles cuando sea necesario seguir los trámites a que se refiere el apartado 4 del artículo 149» «los licitadores tendrán derecho a
    retirar su proposición, y a la devolución de la garantía provisional» -/
def awardBy (p : Place) (opened : Date) (priceOnly : Bool) (ownTerm : Option Date) (abnormalOfferChecked : Bool) : Date :=
  let d := if priceOnly then (Term.calendar 15).lastDay p opened else ownTerm.getD (adminExpiry p opened (.months 2))
  if abnormalOfferChecked then adminDaysExpiry p d 15 else d

/-! ## Guarantees -/

/-- Most that a provisional guarantee may be, on the tender budget without value added tax. [L:2017:9 art. 106] «no procederá la exigencia de garantía provisional, salvo cuando de forma excepcional el órgano de contratación, por motivos de interés público, lo considere necesario y lo justifique motivadamente en el expediente» «no podrá ser superior a un 3 por 100 del
    presupuesto base de licitación del contrato» [L:2017:9 art. 159] «No procederá la constitución de garantía provisional por parte de los licitadores.» -/
def provisionalMax (justified simplifiedWay : Bool) (budgetNet : NatCents) : NatCents := if justified && !simplifiedWay then applyBpsFloor budgetNet 300 else 0

/-- Final guarantee for contracts with an administration; `none`: fixed in the clauses. `exempted`: reasoned in the clauses. `extra`: complementary guarantee in basis points, for special cases. `reserved`: a tender under da-4;
    `exceptionallyRequired`: the file gives exceptional reasons for a guarantee all the same. [L:2017:9 art. da-4] «no procederá la exigencia de la garantía definitiva a que se refiere el artículo 107, salvo en los casos en los que el órgano de contratación, por motivos excepcionales, lo considere necesario y así lo justifique motivadamente en el expediente»
    [L:2017:9 art. 107] «A salvo de lo dispuesto en los apartados 4 y 5» «una garantía de un 5 por 100 del precio final ofertado por aquellos, excluido el Impuesto sobre el Valor Añadido» «No obstante, atendidas las circunstancias concurrentes en el contrato, el órgano de contratación podrá eximir al adjudicatario de la obligación de constituir garantía definitiva, justificándolo adecuadamente» «Esta exención no será posible en el caso de contratos de obras, ni de concesión de
    obras.» «una complementaria de hasta un 5 por 100 del precio final ofertado» «Cuando el precio del contrato se formule en función de precios unitarios, el importe de la garantía a constituir se fijará atendiendo al presupuesto base de licitación, IVA excluido.» «En la concesión de obras y en la concesión de servicios el importe de la garantía definitiva se fijará
    en cada caso» [L:2017:9 art. 159] «No se requerirá la constitución de garantía definitiva.»
    [L:2017:9 art. 108] «En efectivo o en valores, que en todo caso serán de Deuda Pública» «Mediante aval» «Mediante contrato de seguro de caución» or by retention from the price if the clauses say so; the deposit is «sin perjuicio de lo dispuesto para los contratos que se celebren en el extranjero». -/
def finalGuarantee (k : Kind) (verySimplifiedWay exempted reserved exceptionallyRequired : Bool) (extra : BasisPoints) (netBase : NatCents) : Option NatCents :=
  if reserved && !exceptionallyRequired then some 0
  else if k.concession then none
  else if verySimplifiedWay || (exempted && k != .works) then some 0
  else some (applyBpsFloor netBase (500 + min extra 500))

/-- Works cannot be freed from the guarantee by the clauses: 5 % of a price of 300,000 € is 15,000 €, and never more than 30,000 €. -/
theorem works_guarantee : finalGuarantee .works false true false false 0 (euros 300000) = some (euros 15000) ∧ finalGuarantee .works false true false false 9000 (euros 300000) = some (euros 30000) ∧
    finalGuarantee .service false true false false 0 (euros 300000) = some 0 := by decide

/-- A reserved contract has none, not even one for works, unless the file gives exceptional reasons. -/
theorem reserved_without_guarantee (k : Kind) (v e : Bool) (x n : Nat) : finalGuarantee k v e true false x n = some 0 := rfl

/-! ## Criteria -/

/-- Whether price or cost may be the only criterion for a service. [L:2017:9 art. 145] «Contratos de servicios, salvo que las prestaciones estén perfectamente definidas técnicamente y no sea posible variar los plazos de entrega ni introducir modificaciones de ninguna clase en el contrato» «el precio no podrá ser el único factor determinante de la adjudicación»
    «en el caso de los contratos de servicios de seguridad privada deberá aplicarse más de un criterio de adjudicación» -/
def priceOnlyAllowedForService (perfectlyDefined intellectual socialOrHealthOrEducation labourIntensive privateSecurity : Bool) : Bool :=
  perfectlyDefined && !intellectual && !socialOrHealthOrEducation && !labourIntensive && !privateSecurity

/-- Least share of quality in basis points. [L:2017:9 art. 145] «los criterios relacionados con la calidad deberán representar, al menos, el 51 por ciento de la puntuación asignable en la valoración de las ofertas» -/
def qualityMinimum (k : Kind) (intellectual : Bool) : BasisPoints := if k == .specialService || intellectual then 5100 else 0

/-- Whether a criterion is lawful. [L:2017:9 art. 145] «En todo caso estarán vinculados al objeto del contrato» «Deberán ser formulados de manera objetiva» «deberá figurar en el anuncio» -/
def criterionLawful (linkedToObject : Finding) (objective announced : Bool) : Option Bool := if objective && announced then linkedToObject.decide true false else some false

/-- Whether an outside committee of at least three experts must judge. [L:2017:9 art. 146] «por tener atribuida una ponderación mayor que la correspondiente a los criterios evaluables de forma automática, a un comité formado por expertos con cualificación apropiada, que cuente con un mínimo de tres miembros»
    If so, improvements weigh at most: [L:2017:9 art. 145] «no podrá asignársele una valoración superior al 2,5 por ciento». -/
def expertCommitteeNeeded (judgmentShare : BasisPoints) : Bool := decide (10000 < 2 * judgmentShare)

/-- An offer that looks abnormally low is not out by itself. [L:2017:9 art. 149] «solo podrá excluirla del procedimiento de licitación previa tramitación del procedimiento que establece este artículo» «rechazarán las ofertas si comprueban que son anormalmente bajas porque vulneran la normativa sobre subcontratación o no cumplen las obligaciones aplicables en materia
    medioambiental, social o laboral» `explained`: the reasons given explain the low price. -/
def mayExcludeLowOffer (presumedAbnormal heard breaksLabourOrSocialLaw : Bool) (explained : Finding) : Option Bool :=
  if !presumedAbnormal || !heard then some false else if breaksLabourOrSocialLaw then some true else explained.decide false true

/-- However low the offer, exclusion without a hearing is unlawful. -/
theorem no_exclusion_unheard (l : Bool) (f : Finding) : mayExcludeLowOffer true false l f = some false := rfl

/-- What counts in a tie without criteria in the clauses; shares in basis points. [L:2017:9 art. 147] «Mayor porcentaje de trabajadores con discapacidad o en situación de exclusión social en la plantilla de cada una de las empresas, primando en caso de igualdad, el mayor número de trabajadores fijos con discapacidad en plantilla, o el mayor número de personas trabajadoras en inclusión en la plantilla» «Menor porcentaje de contratos
    temporales» «Mayor porcentaje de mujeres empleadas» «El sorteo, en caso de que la aplicación de los anteriores criterios no hubiera dado lugar a desempate.» -/
structure Staff where
  disabledShare : Nat
  /-- Disabled workers with a permanent contract, or workers in insertion; the article joins the two with *or* and does not say which number counts between a firm of each kind. -/
  permanentDisabled : Nat
  temporaryShare : Nat
  womenShare : Nat
  deriving DecidableEq, Repr

/-- `some true`: the first firm wins; `none`: lots are drawn. -/
def tieBreak (a b : Staff) : Option Bool :=
  if a.disabledShare ≠ b.disabledShare then some (decide (b.disabledShare < a.disabledShare))
  else if a.permanentDisabled ≠ b.permanentDisabled then some (decide (b.permanentDisabled < a.permanentDisabled))
  else if a.temporaryShare ≠ b.temporaryShare then some (decide (a.temporaryShare < b.temporaryShare))
  else if a.womenShare ≠ b.womenShare then some (decide (b.womenShare < a.womenShare))
  else none

/-- Lots are drawn only between firms whose staff is alike in all four respects. -/
theorem lots_only_if_alike (a b : Staff) : tieBreak a b = none ↔ a = b := by
  cases a; cases b; simp only [tieBreak, Staff.mk.injEq]; grind

/-! ## Local bodies -/

/-- The body of a municipality that contracts. [L:2017:9 art. da-2] «cuando su valor estimado no supere el 10 por ciento de los recursos ordinarios del presupuesto ni, en cualquier caso, la cuantía de seis millones de euros, incluidos los de carácter plurianual cuando su duración no sea superior a cuatro años» «Corresponden al Pleno las competencias como órgano de
    contratación respecto de los contratos mencionados en el apartado anterior que celebre la Entidad Local, cuando por su valor o duración no correspondan al Alcalde» «se ejercerán por la Junta de Gobierno Local, cualquiera que sea el importe del contrato o la duración del mismo» -/
inductive LocalBody where
  | mayor | plenary | localGovernment
  deriving DecidableEq, Repr

def localContractingBody (bigCity : Bool) (value ordinaryRevenue : NatCents) (years : Nat) : LocalBody :=
  if bigCity then .localGovernment
  else if decide (10 * value ≤ ordinaryRevenue) && decide (value ≤ euros 6000000) && decide (years ≤ 4) then .mayor else .plenary

/-- In a village with a revenue of 500,000 € the mayor contracts up to 50,000 €. -/
theorem village : localContractingBody false (euros 50000) (euros 500000) 1 = .mayor ∧ localContractingBody false (euros 50000 + 1) (euros 500000) 1 = .plenary ∧
    localContractingBody false (euros 50000) (euros 500000) 5 = .plenary := by decide

end SpanishLaw.Public.Procurement
