import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money

/-!
# Leases of dwellings: scope, duration, extension, succession

Which leases the law of urban leases governs and how, how long a dwelling lease lasts, who can end or extend it and when, and who
follows the tenant or the landlord. Rent, expenses, repairs, pre-emption and deposit are in `Civil/DwellingRent.lean`, other uses in
`Civil/OtherLeases.lean`. The text is that of today; a lease keeps the wording of the day on which it was signed, and `wordingOn` tells which one
that is. Real Decreto-ley 29/2026 rewrote the act from 8 October 2026. Real Decreto-ley 26/2026 had put the same text in force for one day only,
1 October 2026; Real Decreto-ley 27/2026 was in force and repealed on 2 October; Real Decreto-ley 28/2026, which was to give extensions of five
years and a compensation from 15 November 2026, was repealed on 13 November, before it applied. What older wordings said is told in plain words.

COVERS L:1994:29 1-16
COVERS L:1994:29 27, 28, dt-1, dt-2, dt-8
COVERS L:2013:4 dt-1
COVERS RDL:2019:7 dt-1
COVERS RDL:2026:29 dt-1
LEFT OUT L:1994:29 4: arbitration and electronic addresses of paragraphs 5 and 6
LEFT OUT L:1994:29 5: which house counts as a university or military one
LEFT OUT L:1994:29 27: cancellation of a registered lease in the land register, for which charges of others must be cleared
LEFT OUT L:1994:29 dt-1: business premises, which are in `Civil/OtherLeases.lean`
LEFT OUT L:1994:29 dt-2: older pre-emption rights, a longer succession for some children until 2004, and the taxes, repairs and first update of the rent
LEFT OUT L:1994:29 dt-4, dt-5: leases like that of premises and of protected housing keep an older law
LEFT OUT RDL:2026:29 df-11: starting days of its financial products
-/

namespace SpanishLaw.Civil.DwellingLeases

open SpanishLaw.Core

/-! ## Which wording -/

/-- The wordings that a lease can be under, by the year in which each began. -/
inductive Wording where
  /-- Act of 1964, with forced extension. -/
  | before1985
  /-- Act of 1964, extension only by agreement. -/
  | of1985
  /-- The act of urban leases as first published. -/
  | of1994
  | of2013
  | of2018
  | of2019
  | of2023
  | of2026
  deriving DecidableEq, Repr

/-- Entry into force of Real Decreto-ley 29/2026. [RDL:2026:29 art. df-11] «entrará en vigor el día siguiente al de su publicación» -/
def reform2026 : Date := ⟨2026, 10, 8⟩

/-- The wording in force on the day of signing, by the dates of the official gazette. Real Decreto-ley 21/2018 was in force from 19 December 2018 to
    23 January 2019 only, Real Decreto-ley 26/2026 on 1 October 2026 only; after each the wording before it came back. That a lease stays under it:
    [L:2013:4 art. dt-1] «continuarán rigiéndose por lo establecido en el régimen jurídico que les era de aplicación. Sin perjuicio de ello, cuando
    las partes lo acuerden y no resulte contrario a las previsiones legales, los contratos preexistentes podrán adaptarse al régimen jurídico
    establecido en esta Ley.»
    [RDL:2019:7 art. dt-1] «Sin perjuicio de ello, cuando las partes lo acuerden y no resulte contrario a las previsiones legales, los contratos preexistentes podrán
    adaptarse al régimen jurídico establecido en este real decreto-ley»
    [L:2023:12 art. dt-4] «En todo lo demás, el régimen jurídico de estos contratos será el que estuviese vigente en el momento de su celebración.»
    «Sin perjuicio de lo dispuesto en el apartado anterior, cuando las partes lo acuerden y no resulte contrario a las previsiones legales»
    For leases from 26 May 2023 to 7 October 2026 no special provision says it, except for seasonal ones:
    [CC art. 2] «Las leyes no tendrán efecto retroactivo, si no dispusieren lo contrario.» -/
def wordingOn (signed : Date) : Wording :=
  if signed < ⟨1985, 5, 9⟩ then .before1985
  else if signed < ⟨1995, 1, 1⟩ then .of1985
  else if signed < ⟨2013, 6, 6⟩ then .of1994
  else if signed < ⟨2018, 12, 19⟩ then .of2013
  else if signed < ⟨2019, 1, 24⟩ then .of2018
  else if signed < ⟨2019, 3, 6⟩ then .of2013
  else if signed < ⟨2023, 5, 26⟩ then .of2019
  else if signed = ⟨2026, 10, 1⟩ ∨ reform2026 ≤ signed then .of2026
  else .of2023

/-- FINDING: one week, four changes of law. A lease signed on 1 October 2026 is under the new text, on 2 October under that of 2023 again, and on
    8 October under the new text once more. -/
theorem october_2026 :
    wordingOn ⟨2026, 9, 30⟩ = .of2023 ∧ wordingOn ⟨2026, 10, 1⟩ = .of2026 ∧ wordingOn ⟨2026, 10, 2⟩ = .of2023 ∧
    wordingOn ⟨2026, 10, 7⟩ = .of2023 ∧ wordingOn ⟨2026, 10, 8⟩ = .of2026 := by decide

/-- The winter of 2018: five weeks of a decree-law that the Congress did not confirm. -/
theorem winter_of_2018 :
    wordingOn ⟨2018, 12, 18⟩ = .of2013 ∧ wordingOn ⟨2019, 1, 10⟩ = .of2018 ∧ wordingOn ⟨2019, 2, 10⟩ = .of2013 ∧ wordingOn ⟨2019, 3, 6⟩ = .of2019 := by
  decide

/-! ## Which regime -/

/-- What an urban property is let for. [L:1994:29 art. 1] «La presente ley establece el régimen jurídico aplicable a los arrendamientos de fincas
    urbanas que se destinen a vivienda o a usos distintos del de vivienda.» -/
inductive Purpose where
  /-- The need of the tenant for a dwelling; the whole of it or a room. -/
  | habitualDwelling
  /-- A dwelling, or a room, for a tenant who is for a time away from the usual home. -/
  | temporaryDwelling
  /-- An activity: trade, industry, craft, profession, care, culture, teaching, or any other main use that is no dwelling. -/
  | otherUse
  deriving DecidableEq, Repr

/-- Facts that take a lease out of the law.
    [L:1994:29 art. 5] «El uso de las viviendas que los porteros, guardas, asalariados, empleados y funcionarios, tengan asignadas por razón
    del cargo que desempeñen o del servicio que presten.» «El uso de las viviendas militares» «Los contratos en que, arrendándose una finca con
    casa-habitación, sea el aprovechamiento agrícola, pecuario o forestal del predio la finalidad primordial del arrendamiento.» «El uso de las
    viviendas universitarias, cuando éstas hayan sido calificadas expresamente como tales» «La cesión temporal de uso de la totalidad o parte
    […] cuando esté sometida a un régimen específico, derivado de su normativa sectorial turística.» «La cesión de uso de habitaciones o
    estancias de una vivienda que realicen las entidades del tercer sector de acción social, en el marco de programas de acogida […] sin
    finalidad lucrativa y por el tiempo de duración del programa.» -/
inductive Exclusion where
  | staffDwelling
  | military
  | farmWithHouse
  | university
  /-- Furnished, promoted as tourist accommodation, for profit, and under the tourism rules of the region. -/
  | touristLet (days : Nat)
  | socialProgramme
  deriving DecidableEq, Repr

/-- Whether the fact really excludes. [L:1994:29 art. 5] «La duración máxima de este tipo de cesión, que será fijada por las administraciones
    competentes, no podrá en ningún caso superar los treinta y un días.» Regions may set a lower maximum: `regionalMaximum`.
    Reading adopted: a longer let is no longer this kind of let and falls under the law of leases.
    Under the older wordings the tourist let was excluded only from 6 June 2013 on, only for a whole dwelling, and without a maximum of days; rooms given
    by social organisations were not among the exclusions. -/
def Exclusion.excludes (w : Wording) (wholeDwelling : Bool) (regionalMaximum : Option Nat) : Exclusion → Bool
  | .touristLet d => match w with
    | .of2026 => decide (d ≤ min 31 (regionalMaximum.getD 31))
    | .of1994 => false
    | _ => wholeDwelling
  | .socialProgramme => decide (w = .of2026)
  | _ => true

/-- A lease as concluded, as far as the regime depends on it. -/
structure Lease where
  purpose : Purpose
  /-- `false`: only a room or part of the dwelling. -/
  wholeDwelling : Bool
  exclusion : Option Exclusion
  signed : Date
  /-- Agreed length in days; only for a temporary dwelling. -/
  days : Nat
  /-- More than twelve months (`Date.addMonths`), which days do not tell. -/
  overTwelveMonths : Bool
  /-- The contract itself states why the tenant is away from home. -/
  causeStated : Bool
  /-- The landlord proves that the cause is real. -/
  causeProved : Finding
  /-- The cause justifies more than twelve months. -/
  causeJustifiesLonger : Finding
  /-- How many temporary leases of this dwelling between the same parties followed one another, this one included. -/
  consecutive : Nat
  deriving DecidableEq, Repr

inductive Regime where
  /-- Titles I, II and IV, minimum duration. -/
  | habitual
  /-- Titles I, II and IV, with the special rules on temporary dwelling. -/
  | temporary
  /-- Title III: what the parties agree. -/
  | otherUse
  /-- Another law governs. -/
  | outside
  deriving DecidableEq, Repr

/-- Whether a temporary lease keeps that nature.
    [L:1994:29 art. 7] «Los contratos de arrendamiento de vivienda temporal deberán prever de forma expresa la causa que motiva el
    desplazamiento temporal del arrendatario. Dicha causa deberá ser real y acreditable, recayendo sobre el arrendador la carga de la prueba de
    su existencia. La ausencia de una causa de temporalidad debidamente prevista en el contrato lo privará de su naturaleza temporal»
    [L:1994:29 art. 9-bis] «Siempre que la duración del arrendamiento de vivienda temporal exceda de doce meses sin justificación en la causa de
    temporalidad o se noven o sucedan más de dos contratos de arrendamiento de vivienda temporal de forma consecutiva, entre las mismas partes y
    sobre la misma vivienda, el primero se entenderá celebrado como un contrato de arrendamiento de vivienda habitual»
    `none`: a court has not yet assessed what it turns on. -/
def staysTemporary (l : Lease) : Option Bool :=
  if !l.causeStated || decide (2 < l.consecutive) then some false
  else match l.causeProved with
    | .denied => some false
    | .unassessed => none
    | .established =>
      if l.overTwelveMonths then l.causeJustifiesLonger.decide true false else some true

/-- The regime of a lease. `none`: the text does not decide. That is so for a room let as a home under the older wordings, which spoke only of a
    habitable building, and for a temporary lease signed on 1 October 2026, which the text of that day called a lease of a dwelling and the eighth
    transitional provision calls one for another use. Leases of before 1995 are under the act of 1964 (`oldLeaseMaySucceed` and what follows it).
    [L:1994:29 art. 2] «Se considera arrendamiento de vivienda habitual aquel arrendamiento que recae sobre una edificación habitable cuyo
    destino primordial sea satisfacer la necesidad de vivienda del arrendatario, incluido el arrendamiento parcial de una habitación o estancia de
    la vivienda.» «Se entenderá por arrendamiento de vivienda temporal aquel arrendamiento que recae sobre una edificación habitable, incluido
    el arrendamiento parcial de una habitación o estancia, que venga a cubrir la necesidad de vivienda del arrendatario cuando éste se encuentra
    temporalmente desplazado de su domicilio habitual, por causa justificada y acreditable.»
    [L:1994:29 art. 3] «Tendrán esta consideración los celebrados para ejercerse en la finca una actividad industrial, comercial, artesanal,
    profesional, asistencial, cultural o docente, cualesquiera que sean las personas que los celebren, quedando en todo caso excluidos los que
    tengan por objeto el alojamiento u hospedaje de personas.»
    [L:1994:29 art. dt-8] «Los contratos de arrendamiento por temporada, de vivienda temporal, y los de similar naturaleza sometidos a la presente
    ley, celebrados con anterioridad a la entrada en vigor del Real Decreto-ley 29/2026 […] continuarán gozando de la consideración de contratos
    de arrendamiento para uso distinto del de vivienda» -/
def regime (regionalMaximum : Option Nat) (l : Lease) : Option Regime :=
  let w := wordingOn l.signed
  if w = .before1985 ∨ w = .of1985 then some .outside
  else if (l.exclusion.map (·.excludes w l.wholeDwelling regionalMaximum)).getD false then some .outside
  else match l.purpose with
    | .habitualDwelling => if w = .of2026 ∨ l.wholeDwelling = true then some .habitual else none
    | .otherUse => some .otherUse
    | .temporaryDwelling =>
      if w ≠ .of2026 then some .otherUse
      else if l.signed < reform2026 then none
      else (staysTemporary l).map fun t => if t then .temporary else .habitual

/-- A lease of a dwelling called temporary, without the cause in the contract, is an ordinary dwelling lease, whatever else is proved.
    [L:1994:29 art. 7] «comportará su sumisión al presente título en las mismas condiciones que los contratos de arrendamiento de vivienda
    habitual, con efectos retroactivos a la formalización del contrato» -/
theorem no_cause_no_temporary (r : Option Nat) (l : Lease) (h : l.causeStated = false) (p : l.purpose = .temporaryDwelling)
    (e : l.exclusion = none) (w : wordingOn l.signed = .of2026) (s : ¬ l.signed < reform2026) : regime r l = some .habitual := by
  simp [regime, h, p, e, s, w, staysTemporary]

/-- The same student let of nine months is an ordinary dwelling lease if signed on 8 October 2026 without its cause, and a lease for another
    use if signed the day before. -/
theorem cliff_of_the_reform :
    let l : Lease := ⟨.temporaryDwelling, true, none, ⟨2026, 10, 8⟩, 270, false, false, .established, .denied, 1⟩
    regime none l = some .habitual ∧ regime none { l with signed := ⟨2026, 10, 7⟩ } = some .otherUse ∧
    regime none { l with signed := ⟨2026, 10, 1⟩ } = none := by decide

/-- A tourist let of forty days of a whole flat is outside the act if it was agreed before the reform, and inside from then on; of a room always inside
    before it. -/
theorem tourist_let_by_date :
    (Exclusion.touristLet 40).excludes .of2023 true none = true ∧ (Exclusion.touristLet 40).excludes .of2026 true none = false ∧
    (Exclusion.touristLet 20).excludes .of2023 false none = false ∧ (Exclusion.touristLet 20).excludes .of2026 false none = true := by decide

/-- Whether the agreed length of a temporary lease is one the law allows.
    [L:1994:29 art. 9-bis] «la duración del arrendamiento será libremente pactada por las partes, debiendo ser superior a treinta y un días, y no
    exceder como regla general de doce meses, en atención a las causas que lo motiven» -/
def temporaryLengthAllowed (l : Lease) : Bool :=
  decide (31 < l.days) && (!l.overTwelveMonths || l.causeJustifiesLonger.isEstablished)

/-- FINDING: a let of at most thirty-one days to somebody away from home, with cause stated and proved, and not under tourism rules, has no
    regime. Its length is not allowed for a temporary lease, but art. 9 bis turns only leases that are too long or too many into ordinary
    ones, art. 5 excludes the short let only if tourism rules govern it, and art. 3 is not for lodging. The definition of art. 2 still
    fits it, so the function answers `temporary` for a contract that the next article does not allow. -/
theorem short_stay_has_no_place :
    let l : Lease := ⟨.temporaryDwelling, true, none, ⟨2026, 11, 2⟩, 20, false, true, .established, .denied, 1⟩
    regime none l = some .temporary ∧ temporaryLengthAllowed l = false := by decide

/-- Renewal of a temporary lease while its cause lasts, by agreement; `total` counts all months together.
    [L:1994:29 art. 9-bis] «En caso de que el contrato se hubiera concertado por una duración inferior a la máxima establecida y, llegada su
    fecha de finalización, siguiera existiendo el motivo que causó la temporalidad, aquél podrá prorrogarse mediante acuerdo expreso de las partes,
    sin superar nunca como regla general la duración máxima de doce meses en conjunto, salvo que la causa de temporalidad subsista
    posteriormente.» -/
def temporaryExtensionAllowed (causeLasts expressAgreement causeOutlastsTwelve : Bool) (total : Nat) : Bool :=
  causeLasts && expressAgreement && (decide (total ≤ 12) || causeOutlastsTwelve)

/-- A seasonal or temporary lease of before the reform ends on the agreed day, and no silence extends it.
    [L:1994:29 art. dt-8] «hasta la finalización del plazo de duración pactado en el propio contrato, alcanzado el cual quedarán extinguidos sin
    posibilidad de prórroga» «El arrendamiento temporal renovado se regirá por lo dispuesto en la presente ley para los arrendamientos de vivienda
    temporal.» -/
def oldSeasonalLeaseMayBeExtended : Bool := false

/-- Whether the lease stays one of a dwelling though the tenant's usual home is elsewhere.
    [L:1994:29 art. 7] «El arrendamiento de vivienda no perderá esta condición aunque el arrendatario no tenga en la finca arrendada su vivienda
    habitual, siempre que en ella habiten su cónyuge no separado legalmente o de hecho, o sus hijos dependientes, o siempre que la esté ocupando en
    virtud de un contrato de arrendamiento de vivienda temporal.» -/
def remainsDwelling (tenantLivesThere spouseLivesThere dependentChildrenLiveThere temporaryLease : Bool) : Bool :=
  tenantLivesThere || spouseLivesThere || dependentChildrenLiveThere || temporaryLease

/-! ## Mandatory law -/

/-- What stands of a clause that departs from titles I and II of the law.
    [L:1994:29 art. 6] «Son nulas, y se tendrán por no puestas, las estipulaciones que modifiquen en perjuicio del arrendatario o
    subarrendatario las normas del presente Título, salvo los casos en que la propia norma expresamente lo autorice.»
    [L:1994:29 art. 4] «Los arrendamientos regulados en la presente Ley se someterán de forma imperativa a lo dispuesto en los títulos I y IV de la
    misma» «en el marco de lo establecido en el título II de la presente ley y, supletoriamente, por lo dispuesto en el Código Civil»
    «Sin perjuicio de lo dispuesto en el apartado 1, los arrendamientos para uso distinto del de vivienda se rigen por la voluntad de las partes»
    «La exclusión de la aplicación de los preceptos de esta ley, cuando ello sea posible, deberá hacerse de forma expresa respecto de cada uno de
    ellos.» -/
inductive From where
  /-- Titles I and IV: scope, deposit, form. -/
  | titleOneOrFour
  /-- Title II: dwellings. -/
  | dwellingTitle
  /-- Title III: other uses. `onlyExcludes`: the clause sets a rule aside without putting another in its place; `namesTheRule`: it names that rule. -/
  | otherUseTitle (onlyExcludes namesTheRule : Bool)
  deriving DecidableEq, Repr

def clauseStands (rule : From) (againstTenant ruleAllowsIt : Bool) : Bool :=
  match rule with
  | .titleOneOrFour => ruleAllowsIt
  | .dwellingTitle => !againstTenant || ruleAllowsIt
  | .otherUseTitle onlyExcludes namesTheRule => !onlyExcludes || namesTheRule

/-- A clause that harms the tenant of a dwelling stands only where the rule itself says so; for premises a bare waiver of *all rules of the act* does
    nothing. -/
theorem harmful_clause_needs_permission :
    clauseStands .titleOneOrFour true false = false ∧ clauseStands .dwellingTitle true false = false ∧
    clauseStands (.otherUseTitle true false) true false = false ∧ clauseStands (.otherUseTitle true true) true false = true := by decide

/-! ## Minimum duration -/

/-- *Persona física* or *persona jurídica*: the only trait of the landlord on which the minimum duration depends. -/
inductive Landlord where
  | naturalPerson
  | legalPerson
  deriving DecidableEq, Repr

/-- Minimum duration in years by the wording of today, which is that of all contracts from 6 March 2019 on. The rules below with these numbers
    (`securedMonths`, buyer, end of the landlord's right, waiver of the succession) are for those contracts.
    [L:1994:29 art. 9] «hasta que el arrendamiento alcance una duración mínima de cinco años, o de siete años si el arrendador fuese persona
    jurídica» -/
def Landlord.minimumYears : Landlord → Nat
  | .naturalPerson => 5
  | .legalPerson => 7

/-- Minimum duration under each wording: five years from 1995, three from 6 June 2013, five or seven from the decree-laws of 2018 and 2019. Before 1995
    `none`: the forced extension of the act of 1964, or none at all. -/
def Wording.minimumYears (l : Landlord) : Wording → Option Nat
  | .before1985 | .of1985 => none
  | .of1994 => some 5
  | .of2013 => some 3
  | .of2018 | .of2019 | .of2023 | .of2026 => some l.minimumYears

def minimumYears (signed : Date) (l : Landlord) : Option Nat := (wordingOn signed).minimumYears l

/-- The same company, the same flat, within six weeks of 2019: seven years, three years, seven years. -/
theorem minimum_by_date :
    minimumYears ⟨2019, 1, 23⟩ .legalPerson = some 7 ∧ minimumYears ⟨2019, 1, 24⟩ .legalPerson = some 3 ∧
    minimumYears ⟨2019, 3, 6⟩ .legalPerson = some 7 ∧ minimumYears ⟨2010, 5, 1⟩ .legalPerson = some 5 ∧ minimumYears ⟨1990, 5, 1⟩ .legalPerson = none := by
  decide

/-- [L:1994:29 art. 9] «El plazo comenzará a contarse desde la fecha del contrato o desde la puesta del inmueble a disposición del arrendatario
    si esta fuere posterior. Corresponderá al arrendatario la prueba de la fecha de la puesta a disposición.» -/
def startsOn (contract : Date) (handedOver : Option Date) : Date :=
  match handedOver with
  | some d => Date.max contract d
  | none => contract

/-- Agreed length in months. [L:1994:29 art. 9] «Se entenderán celebrados por un año los arrendamientos para los que no se haya estipulado plazo
    de duración o este sea indeterminado, sin perjuicio del derecho de prórroga anual para el arrendatario» -/
def agreedMonths (stated : Option Nat) : Nat := stated.getD 12

/-- Months for which the tenant of a habitual dwelling can stay, whatever the landlord wants, unless the landlord needs the home (`mayRecover`).
    [L:1994:29 art. 9] «La duración del arrendamiento será libremente pactada por las partes. Si esta fuera inferior a cinco años, o inferior a
    siete años si el arrendador fuese persona jurídica, llegado el día del vencimiento del contrato, este se prorrogará obligatoriamente por
    plazos anuales»
    Not for temporary leases: «Lo dispuesto en los apartados anteriores no será de aplicación a los contratos de arrendamiento de vivienda
    temporal» -/
def securedMonths (l : Landlord) (stated : Option Nat) : Nat := max (agreedMonths stated) (12 * l.minimumYears)

/-- A shorter term in the contract never shortens the stay, and a longer one is kept. -/
theorem short_term_is_no_use (l : Landlord) (stated : Option Nat) :
    12 * l.minimumYears ≤ securedMonths l stated ∧ agreedMonths stated ≤ securedMonths l stated := by
  unfold securedMonths; omega

/-- The company is held for longer than the person with the same contract. -/
theorem company_is_held_longer (stated : Option Nat) :
    securedMonths .naturalPerson stated ≤ securedMonths .legalPerson stated := by
  simp only [securedMonths, Landlord.minimumYears]; omega

/-- Months after `k` yearly extensions of a term of `m` months. -/
def afterExtensions (m k : Nat) : Nat := m + 12 * k

/-- FINDING: art. 9 extends by whole years until the lease has lasted five, but a first term that is not made of whole years never reaches just
    five. A lease of eighteen months lasts fifty-four months after three extensions and sixty-six after four. Whether the last extension is cut
    at five years or runs its full year the text does not say; `securedMonths` gives only the minimum that is certain. -/
theorem yearly_extensions_miss_five_years (k : Nat) : afterExtensions 18 k ≠ 60 ∧ afterExtensions 18 3 < 60 ∧ 60 < afterExtensions 18 4 := by
  unfold afterExtensions; omega

/-- Last day on which the tenant can say that the lease will not be renewed, during the first five or seven years; `term`: the end of the
    contract or of the running year. [L:1994:29 art. 9] «salvo que el arrendatario manifieste al arrendador, con treinta días de antelación como
    mínimo a la fecha de terminación del contrato o de cualquiera de las prórrogas, su voluntad de no renovarlo» -/
def tenantRefusalDeadline (term : Date) : Date := term.addDays (-30)

/-! ## The landlord needs the home -/

/-- For whom the home is needed. -/
inductive NeededFor where
  | landlord
  /-- Child or parent, by blood or adoption. -/
  | firstDegree
  /-- Spouse after a final judgment of separation, divorce or annulment. -/
  | spouseAfterFinalJudgment
  /-- Brothers, grandchildren, a spouse without judgment, a partner, a friend. -/
  | anybodyElse
  deriving DecidableEq, Repr

/-- [L:1994:29 art. 9] «para destinarla a vivienda permanente para sí o sus familiares en primer grado de consanguinidad o por adopción o para
    su cónyuge en los supuestos de sentencia firme de separación, divorcio o nulidad matrimonial» -/
def NeededFor.counts : NeededFor → Bool
  | .anybodyElse => false
  | _ => true

/-- The landlord asks for the home back before the minimum duration has passed. -/
structure Need where
  landlord : Landlord
  statedInContract : Bool
  neededFor : NeededFor
  /-- The need is real; a court assesses it. -/
  real : Bool
  start : Date
  noticeGiven : Date
  /-- The notice names the cause. -/
  causeNamed : Bool
  neededOn : Date
  deriving DecidableEq, Repr

/-- Notice in time and with its content.
    [L:1994:29 art. 9] «el arrendador deberá comunicar al arrendatario que tiene necesidad de la vivienda arrendada, especificando la causa o
    causas entre las previstas en el párrafo anterior, al menos con dos meses de antelación a la fecha en la que la vivienda se vaya a necesitar»
    Two months count from the notice to the day of need. -/
def Need.announced (n : Need) : Prop := n.causeNamed = true ∧ n.noticeGiven.addMonths 2 ≤ n.neededOn

instance (n : Need) : Decidable n.announced := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether the tenant must leave. For leases from 6 June 2013 to 5 March 2019, except those of the five weeks of 2018, the need could be claimed after
    the first year without a word in the contract.
    [L:1994:29 art. 9] «Una vez transcurrido el primer año de duración del contrato y siempre que el arrendador sea persona física, no
    procederá la prórroga obligatoria del contrato cuando, al tiempo de su celebración, se hubiese hecho constar en el mismo, de forma
    expresa, la necesidad para el arrendador de ocupar la vivienda arrendada antes del transcurso de cinco años»
    Reading adopted: the first year must have passed on the day of need, not already on the day of notice.
    Whether the home can be taken back in the middle of a longer agreed term: `Need.mayRecoverWithin`. -/
def Need.mayRecover (n : Need) : Prop :=
  n.landlord = .naturalPerson ∧ n.statedInContract = true ∧ n.neededFor.counts = true ∧ n.real = true ∧
    n.start.addYears 1 ≤ n.neededOn ∧ n.announced

instance (n : Need) : Decidable n.mayRecover := inferInstanceAs (Decidable (_ ∧ _))

/-- The same, with the agreed term (`stated`: months, `none` if the contract names none). `none`: the day of need falls within the agreed term, after its first year. Then the
    letter points two ways. The power is one to stop the forced extension, [L:1994:29 art. 9] «no procederá la prórroga obligatoria del contrato», and while the agreed term runs there is none to stop; a term of five years or
    more never has one. But the next paragraph makes the tenant leave without a word on the term: «Para ejercer esta potestad de recuperar la vivienda, el arrendador deberá comunicar al arrendatario» «y el
    arrendatario estará obligado a entregar la finca arrendada en dicho plazo si las partes no llegan a un acuerdo distinto». `some true` once the agreed term has ended, in the time of the forced extensions; reading adopted: also in the middle of a yearly extension that already runs, where the second paragraph decides. From five years
    on `some false`: the clause is for a need «antes del transcurso de cinco años», and then art. 10 governs.
    For habitual homes only, not for temporary leases (art. 9.4), and for leases since 6 March 2019, since some older ones have a shorter minimum. -/
def Need.mayRecoverWithin (n : Need) (stated : Option Nat) : Option Bool :=
  if ¬ n.mayRecover ∨ n.start.addYears 5 ≤ n.neededOn then some false
  else if n.neededOn < n.start.addMonths (agreedMonths stated) then none
  else some true

/-- The answer says more than `mayRecover` and never the opposite of a refusal. -/
theorem recover_within_implies (n : Need) (stated : Option Nat) (h : n.mayRecoverWithin stated = some true) : n.mayRecover := by
  unfold Need.mayRecoverWithin at h
  split at h
  · cases h
  · rename_i a; exact Decidable.byContradiction fun b => a (Or.inl b)

/-- A lease from 1 January 2024 and a son who needs the flat on 1 September 2026, all told in time. Agreed for a year: the tenant leaves. Agreed for five years: the text is open. In 2029 the clause is spent. -/
def exampleNeed : Need := ⟨.naturalPerson, true, .firstDegree, true, ⟨2024, 1, 1⟩, ⟨2026, 6, 15⟩, true, ⟨2026, 9, 1⟩⟩

/-- FINDING (it rests on taking the two paragraphs by their letter): the clause on the landlord's need is written against the forced extension only. In a lease agreed at once for five years there is no such
    extension, so that the longer term agreed at the start may take from the landlord what he keeps with a term of one year. -/
theorem need_in_a_long_term_is_open :
    exampleNeed.mayRecoverWithin (some 12) = some true ∧ exampleNeed.mayRecoverWithin none = some true ∧ exampleNeed.mayRecoverWithin (some 60) = none ∧
    { exampleNeed with noticeGiven := ⟨2029, 1, 1⟩, neededOn := ⟨2029, 4, 1⟩ }.mayRecoverWithin (some 12) = some false := by decide

/-- A company never needs a home. -/
theorem company_never_recovers (n : Need) (h : n.landlord = .legalPerson) : ¬ n.mayRecover := by
  rintro ⟨a, _⟩; rw [h] at a; cases a

/-- Without the clause in the contract the best reason does not help. -/
theorem need_must_be_in_the_contract (n : Need) (h : n.statedInContract = false) : ¬ n.mayRecover := by
  rintro ⟨_, a, _⟩; rw [h] at a; cases a

/-- What the tenant can ask for if nobody of those named moved in.
    [L:1994:29 art. 9] «Si transcurridos tres meses a contar de la extinción del contrato o, en su caso, del efectivo desalojo de la vivienda, no
    hubieran procedido el arrendador o sus familiares […] a ocupar esta por sí, según los casos, el arrendatario podrá optar, en el plazo de treinta
    días, entre ser repuesto en el uso y disfrute de la vivienda arrendada por un nuevo período de hasta cinco años […] o ser indemnizado por una
    cantidad equivalente a una mensualidad por cada año que quedara por cumplir hasta completar cinco años, salvo que la ocupación no hubiera
    tenido lugar por causa de fuerza mayor» -/
structure Unoccupied where
  left : Date
  asked : Date
  forceMajeure : Bool
  monthlyRent : NatCents
  yearsLeftToFive : Nat
  deriving DecidableEq, Repr

def Unoccupied.mayClaim (u : Unoccupied) : Prop :=
  u.forceMajeure = false ∧ u.left.addMonths 3 < u.asked ∧ u.asked ≤ (u.left.addMonths 3).addDays 30

instance (u : Unoccupied) : Decidable u.mayClaim := inferInstanceAs (Decidable (_ ∧ _))

/-- One of the two choices; how a part of a year counts the text does not say, so whole years are an input. -/
def Unoccupied.compensation (u : Unoccupied) : NatCents := if u.mayClaim then u.monthlyRent * u.yearsLeftToFive else 0

/-- The compensation for a false need never exceeds five monthly rents. The other choice, to move back in, has no such limit. -/
theorem false_need_is_cheap (u : Unoccupied) (h : u.yearsLeftToFive ≤ 5) : u.compensation ≤ 5 * u.monthlyRent := by
  unfold Unoccupied.compensation
  split
  · rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h
  · exact Nat.zero_le _

/-! ## After the minimum duration -/

inductive Party where
  | landlord
  | tenant
  deriving DecidableEq, Repr

/-- Months of notice that stop the tacit extension.
    [L:1994:29 art. 10] «al menos con cuatro meses de antelación a aquella fecha en el caso del arrendador y al menos con dos meses de
    antelación en el caso del arrendatario, su voluntad de no renovarlo» -/
def Party.noticeMonths : Party → Nat
  | .landlord => 4
  | .tenant => 2

/-- Whether the notice stops it. Counted forward from the notice to the end of the lease. -/
def stopsRenewal (p : Party) (notice term : Date) : Prop := notice.addMonths p.noticeMonths ≤ term

instance (p : Party) (a b : Date) : Decidable (stopsRenewal p a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- The landlord must speak first: a notice in time for the landlord would be in time for the tenant too. -/
theorem landlord_speaks_first (n t : Date) (hn : Real n) (h : stopsRenewal .landlord n t) : stopsRenewal .tenant n t :=
  Date.le_trans (addMonths_mono n hn (by decide)) h

/-- Longest tacit extension, in years, if nobody gave notice; year by year.
    [L:1994:29 art. 10] «Si llegada la fecha de vencimiento del contrato de arrendamiento de vivienda habitual, o de cualquiera de sus prórrogas,
    una vez transcurridos como mínimo cinco años de duración de aquel, o siete años si el arrendador fuese persona jurídica, ninguna de las partes
    hubiese notificado a la otra» «el contrato se prorrogará obligatoriamente por plazos anuales hasta un máximo de tres años más»
    It holds for contracts from 26 May 2023 on and by special rule for all older ones under this act, also where their own wording gave one year:
    [L:2023:12 art. dt-4] «serán susceptibles de prórroga de conformidad con lo dispuesto en el artículo 10 de dicha ley» -/
def tacitExtensionYears (landlordStopped tenantStopped : Bool) : Nat := if landlordStopped || tenantStopped then 0 else 3

/-- The way out for the tenant during these three years.
    [L:1994:29 art. 10] «salvo que el arrendatario manifieste al arrendador con un mes de antelación a la fecha de terminación de cualquiera de las
    anualidades, su voluntad de no renovar el contrato» -/
def tenantLeavesExtension (notice endOfYear : Date) : Prop := notice.addMonths 1 ≤ endOfYear

/-- [L:1994:29 art. 10] «Al contrato prorrogado, le seguirá siendo de aplicación el régimen legal y convencional al que estuviera sometido.» -/
def rentChangesByExtension : Bool := false

/-- Without notice a lease of one year from a company lasts up to ten years: seven and three. -/
theorem one_year_becomes_ten :
    securedMonths .legalPerson (some 12) + 12 * tacitExtensionYears false false = 120 := by decide

/-! ## Extraordinary extensions at the end -/

/-- What comes to its end. -/
inductive EndingPeriod where
  /-- The mandatory period of art. 9.1, on this day. -/
  | mandatory (ends : Date)
  /-- The tacit extension of art. 10.1. -/
  | tacit
  /-- The tacit new lease (*tácita reconducción*) of art. 1566 of the Civil Code. -/
  | tacitNewLease
  deriving DecidableEq, Repr

/-- FINDING: a dead reference. Art. 10.3 and the final provision on the extension of 2026 look for a tacit extension in paragraph 2, which has none: it
    gives an extraordinary one on request. The tacit extension stands in paragraph 1 alone.
    [L:1994:29 art. 10] «el periodo de prórroga tácita previsto en el artículo 10.1» «el periodo de prórroga tácita previsto en el apartado anterior»
    [RDL:2026:29 art. df-5] «el periodo de prórroga tácita previsto en los artículos 10.1 y 10.2» Reading adopted: that of paragraph 1 is meant. -/
def tacitExtensionInParagraph (paragraph : Nat) : Bool := paragraph == 1

theorem tacit_extension_misreferred : tacitExtensionInParagraph 2 = false ∧ tacitExtensionInParagraph 1 = true := by decide

/-- What matters when the mandatory or the tacit period has ended and the tenant asks to stay. -/
structure Ending where
  /-- Not a temporary dwelling, not another use. -/
  habitual : Bool
  requested : Bool
  /-- Report of the social services of the last year on social and economic vulnerability. -/
  vulnerabilityReport : Bool
  /-- *Gran tenedor*: `Civil/Housing.lean`. -/
  largeHolder : Bool
  /-- The home lies in a declared stressed area and the declaration is in force. -/
  stressedArea : Bool
  /-- The parties agreed other terms. -/
  otherTermsAgreed : Bool
  newContract : Bool
  /-- For the stressed area the new contract must respect the caps on rent (`Civil/DwellingRent.lean`). -/
  newContractWithinCaps : Bool
  /-- The need was announced as `Need.announced` asks, for a person that counts, and is real. -/
  needAnnounced : Bool
  /-- The need stood in the contract from the start. -/
  needInContract : Bool
  /-- In force on 8 October 2026. -/
  inForceAtReform : Bool
  /-- What ends now. -/
  period : EndingPeriod
  /-- No rent owed, and rent paid each month for the last eight months. -/
  paidUp : Bool
  /-- A renewal or new contract at least five per cent below the present rent. -/
  cheaperRenewal : Bool
  deriving DecidableEq, Repr

inductive Extension where
  /-- Up to three years: art. 10.3. -/
  | stressedArea
  /-- Up to two years: fifth final provision of Real Decreto-ley 29/2026. -/
  | crisis2026
  /-- Up to one year: art. 10.2. -/
  | vulnerable
  deriving DecidableEq, Repr

def Extension.years : Extension → Nat
  | .stressedArea => 3
  | .crisis2026 => 2
  | .vulnerable => 1

/-- [L:1994:29 art. 10] «podrá prorrogarse de manera extraordinaria el contrato de arrendamiento por plazos anuales, por un periodo máximo de tres
    años», if «finalice el periodo de prórroga obligatoria previsto en el artículo 9.1 de esta ley o el periodo de prórroga tácita»
    «Esta solicitud de prórroga extraordinaria deberá ser aceptada obligatoriamente por el arrendador, salvo que se hayan fijado otros términos
    o condiciones por acuerdo entre las partes, se haya suscrito un nuevo contrato de arrendamiento con las limitaciones en la renta que en su caso
    procedan por aplicación de lo dispuesto en los apartados 6 y 7 del artículo 17 de esta ley, o en el caso de que el arrendador haya comunicado en
    los plazos y condiciones establecidos en el artículo 9.3 de esta ley, la necesidad de ocupar la vivienda»
    Reading adopted: the conditions of art. 9.3 include that the need stood in the contract, since the provision of 2026 thought it necessary to
    dispense with just that. -/
def Ending.stressedAreaMandatory (e : Ending) : Bool :=
  e.habitual && e.requested && e.stressedArea && decide (e.period ≠ .tacitNewLease) && !e.otherTermsAgreed && !(e.newContract && e.newContractWithinCaps) &&
    !(e.needAnnounced && e.needInContract)

/-- [RDL:2026:29 art. df-5] «En los contratos de arrendamiento de vivienda habitual sujetos a la Ley 29/1994, de 24 de noviembre, de
    Arrendamientos Urbanos, vigentes en la fecha de entrada en vigor de este real decreto-ley, en los que el periodo de prórroga obligatoria
    previsto en el artículo 9.1 finalice antes del 31 de diciembre de 2028, o finalice el periodo de prórroga tácita previsto en los artículos 10.1
    y 10.2, o finalice, en su caso, el periodo de tácita reconducción producido conforme al artículo 1566 del Código Civil, siempre y cuando la
    parte arrendataria se encuentre al corriente de pago del alquiler, y lo haya estado mensualmente durante los ocho meses anteriores, se aplicará,
    previa solicitud del arrendatario, una prórroga extraordinaria por plazos anuales y hasta un máximo de dos años adicionales.» «La solicitud
    deberá ser aceptada obligatoriamente por el arrendador, salvo que se hayan fijado otros términos o condiciones por acuerdo entre las partes, o que
    se haya suscrito un nuevo contrato de arrendamiento, o que el arrendador haya comunicado, en los plazos y condiciones del artículo 9.3 […] la
    necesidad de ocupar la vivienda para sí o para sus familiares, aun cuando la facultad de recuperar anticipadamente la vivienda por necesidad no
    hubiera sido expresamente prevista en el contrato» «Lo dispuesto en el apartado anterior no será de aplicación cuando arrendador y arrendatario
    acuerden la renovación del contrato de arrendamiento, o la celebración de uno nuevo, con una renta inferior en al menos un cinco por ciento» -/
def Ending.crisisMandatory (e : Ending) : Bool :=
  e.habitual && e.requested && e.inForceAtReform && e.paidUp &&
    (match e.period with | .mandatory d => decide (d < ⟨2028, 12, 31⟩) | _ => true) &&
    !e.otherTermsAgreed && !e.newContract && !e.needAnnounced && !e.cheaperRenewal

/-- [L:1994:29 art. 10] «Esta solicitud de prórroga extraordinaria requerirá la acreditación por parte del arrendatario de una situación de
    vulnerabilidad social y económica sobre la base de un informe o certificado emitido en el último año por los servicios sociales de ámbito
    municipal o autonómico y deberá ser aceptada obligatoriamente por el arrendador cuando este sea un gran tenedor de vivienda […] salvo que se
    hubiese suscrito entre las partes un nuevo contrato de arrendamiento.» Any other landlord may refuse. -/
def Ending.vulnerableMandatory (e : Ending) : Bool :=
  e.habitual && e.requested && e.vulnerabilityReport && e.largeHolder && decide (e.period ≠ .tacitNewLease) && !e.newContract

/-- Whether a request made before the reform counts for the extension without a new one: those under Real Decreto-ley 8/2026, in force from 22 March to
    29 April 2026. [RDL:2026:29 art. dt-1] «se tendrán por válidamente formuladas, sin necesidad de nueva comunicación, y sin perjuicio del derecho de
    desistimiento de la parte arrendataria» The extension after that one is under the new decree-law. -/
def earlyRequestStands (asked : Date) : Prop := ⟨2026, 3, 22⟩ ≤ asked ∧ asked ≤ ⟨2026, 4, 29⟩

/-- The extension that the landlord must accept, the longest first.
    [RDL:2026:29 art. df-5] «La prórroga extraordinaria regulada en este artículo es incompatible con la prevista en el artículo 10.3 de la Ley
    29/1994, de 24 de noviembre, de Arrendamientos Urbanos, que, en su caso, se aplicará con carácter preferente.»
    How the one of art. 10.2 stands beside the others the text does not say; here it is the last. The terms of the contract stay as they are. -/
def Ending.extension (e : Ending) : Option Extension :=
  if e.stressedAreaMandatory then some .stressedArea
  else if e.crisisMandatory then some .crisis2026
  else if e.vulnerableMandatory then some .vulnerable
  else none

/-- Nobody but the tenant can set an extraordinary extension going. -/
theorem no_request_no_extension (e : Ending) (h : e.requested = false) : e.extension = none := by
  simp [Ending.extension, Ending.stressedAreaMandatory, Ending.crisisMandatory, Ending.vulnerableMandatory, h]

/-- A temporary lease has none of them. -/
theorem temporary_has_no_extension (e : Ending) (h : e.habitual = false) : e.extension = none := by
  simp [Ending.extension, Ending.stressedAreaMandatory, Ending.crisisMandatory, Ending.vulnerableMandatory, h]

/-- An example outside a stressed area, lease in force in October 2026, mandatory period over in 2027, tenant paid up. -/
def exampleEnding : Ending :=
  ⟨true, true, false, false, false, false, false, false, false, false, true, .mandatory ⟨2027, 5, 31⟩, true, false⟩

theorem crisis_extension_example : exampleEnding.extension = some .crisis2026 ∧
    { exampleEnding with paidUp := false }.extension = none ∧ { exampleEnding with inForceAtReform := false }.extension = none ∧
    { exampleEnding with stressedArea := true, paidUp := false }.extension = some .stressedArea := by decide

/-- After a tacit new lease only the extension of 2026 is left, also in a stressed area. -/
theorem tolerated_stay :
    { exampleEnding with period := .tacitNewLease, stressedArea := true }.extension = some .crisis2026 ∧
    { exampleEnding with period := .tacitNewLease, stressedArea := true, paidUp := false }.extension = none := by decide

/-- FINDING: the need of the landlord weighs differently in the two extensions. Announced in time but not foreseen in the contract, it stops the
    general extension of 2026 but not the one of the stressed area, which is applied first. -/
theorem need_outside_the_contract :
    { exampleEnding with needAnnounced := true }.extension = none ∧
    { exampleEnding with needAnnounced := true, stressedArea := true }.extension = some .stressedArea := by decide

/-- FINDING: only the end of the mandatory period is dated. A lease of October 2026 whose tacit extension ends in 2031 still gets the two years,
    one whose first five years end on 31 December 2028 does not. The reading that the date governs only the words next to it is ours. -/
theorem date_governs_one_case_only :
    { exampleEnding with period := .tacit }.extension = some .crisis2026 ∧
    { exampleEnding with period := .mandatory ⟨2028, 12, 31⟩ }.extension = none := by decide

/-! ## The tenant leaves -/

/-- When the tenant may withdraw. The rule for habitual dwellings holds for contracts from 6 June 2013 on, that for temporary ones from the reform of 2026;
    for older contracts see `mayWithdrawBefore2013`.
    [L:1994:29 art. 11] «El arrendatario podrá desistir del contrato de arrendamiento, una vez que hayan transcurrido al menos seis meses, siempre
    que se lo comunique al arrendador con una antelación mínima de treinta días.» «En los contratos de arrendamiento de vivienda temporal el
    arrendatario podrá desistir del contrato una vez que haya transcurrido al menos un mes desde su formalización, siempre que se lo comunique al
    arrendador con una antelación mínima de diez días.»
    For a temporary lease `start` is the day of the contract. Reading adopted: the months must have passed on the day the tenant leaves, not
    already on the day of notice. -/
def mayWithdraw (temporary : Bool) (start notice leaves : Date) : Prop :=
  if temporary then start.addMonths 1 ≤ leaves ∧ notice.addDays 10 ≤ leaves
  else start.addMonths 6 ≤ leaves ∧ notice.addDays 30 ≤ leaves

instance (t : Bool) (a b c : Date) : Decidable (mayWithdraw t a b c) := by unfold mayWithdraw; infer_instance

/-- Whoever could leave an ordinary lease could leave a temporary one with the same dates. -/
theorem temporary_is_easier_to_leave (s n l : Date) (hs : Real s) (hn : Modern n) (h : mayWithdraw false s n l) : mayWithdraw true s n l :=
  ⟨Date.le_trans (addMonths_mono s hs (by decide)) h.1, Date.le_trans (addDays_le_addDays n 10 30 hn (by decide) (by decide)) h.2⟩

/-- Contracts from 1995 to 5 June 2013: only out of a lease agreed for more than five years, after five of them and with two months' notice. -/
def mayWithdrawBefore2013 (agreedMonths : Nat) (start notice leaves : Date) : Prop :=
  60 < agreedMonths ∧ start.addYears 5 ≤ leaves ∧ notice.addMonths 2 ≤ leaves

/-- Whether a clause that makes the tenant pay for withdrawing holds. `agreedMonths`: first term.
    [L:1994:29 art. 11] «En los dos apartados anteriores el desistimiento del arrendatario así ejercido no generará derecho de indemnización en
    favor del arrendador.» The older wordings let the parties agree on one monthly rent for each year left, with a part for a part of a year; before
    June 2013 only where the tenant could withdraw at all. Contracts of before 26 May 2023 keep that by the transitional rules (`wordingOn`). On those from
    then to the reform no provision says anything, so `none`: the general rule against retroactive laws speaks for the clause. -/
def withdrawalFeeValid (signed : Date) (agreedMonths : Nat) : Option Bool :=
  match wordingOn signed with
  | .before1985 | .of1985 | .of2023 => none
  | .of1994 => some (decide (60 < agreedMonths))
  | .of2013 | .of2018 | .of2019 => some true
  | .of2026 => some false

theorem fee_clause_by_date :
    withdrawalFeeValid ⟨2021, 4, 1⟩ 60 = some true ∧ withdrawalFeeValid ⟨2024, 4, 1⟩ 60 = none ∧ withdrawalFeeValid ⟨2026, 10, 1⟩ 60 = some false ∧
    withdrawalFeeValid ⟨2005, 4, 1⟩ 60 = some false := by decide

/-- A lease of 1 November 2026: the tenant can leave on 1 May with notice of 1 April; not a month earlier, not with a day less of notice. -/
theorem withdrawal_examples :
    mayWithdraw false ⟨2026, 11, 1⟩ ⟨2027, 4, 1⟩ ⟨2027, 5, 1⟩ ∧ ¬ mayWithdraw false ⟨2026, 11, 1⟩ ⟨2027, 3, 1⟩ ⟨2027, 4, 1⟩ ∧
    ¬ mayWithdraw false ⟨2026, 11, 1⟩ ⟨2027, 4, 2⟩ ⟨2027, 5, 1⟩ ∧ mayWithdraw true ⟨2026, 11, 1⟩ ⟨2026, 11, 21⟩ ⟨2026, 12, 1⟩ := by decide

/-! ## Spouse and partner -/

/-- Who, if not married, counts like a spouse in arts. 12 and 16.
    [L:1994:29 art. 12] «la persona que hubiera venido conviviendo con el arrendatario de forma permanente en análoga relación de afectividad a la
    de cónyuge, con independencia de su orientación sexual, durante, al menos, los dos años anteriores al desistimiento o abandono, salvo que
    hubieran tenido descendencia en común, en cuyo caso bastará la mera convivencia» -/
def partnerCounts (livedTogether twoYears commonChildren : Bool) : Bool := livedTogether && (twoYears || commonChildren)

/-- Whether the lease goes on for the spouse or partner after the tenant has given it up without their consent and the landlord has asked.
    [L:1994:29 art. 12] «Si el arrendatario manifestase su voluntad de no renovar el contrato o de desistir de él, sin el consentimiento del
    cónyuge que conviviera con dicho arrendatario, podrá el arrendamiento continuar en beneficio de dicho cónyuge.» «Efectuado el requerimiento, el
    arrendamiento se extinguirá si el cónyuge no contesta en un plazo de quince días a contar de aquél.» -/
def continuesForSpouse (askedOn : Option Date) (answered : Option Date) : Option Bool :=
  match askedOn, answered with
  | none, _ => none
  | some a, some b => some (decide (b ≤ a.addDays 15))
  | some _, none => some false

/-- After the tenant has left without a word.
    [L:1994:29 art. 12] «siempre que en el plazo de un mes de dicho abandono, el arrendador reciba notificación escrita del cónyuge manifestando su
    voluntad de ser arrendatario» Receipt counts, not sending. -/
def continuesAfterAbandonment (abandoned received : Date) : Prop := received ≤ abandoned.addMonths 1

/-- After separation, divorce or annulment the spouse who was given the use of the home stays, and tells the landlord.
    [L:1994:29 art. 15] «La voluntad del cónyuge de continuar en el uso de la vivienda deberá ser comunicada al arrendador en el plazo de dos meses
    desde que fue notificada la resolución judicial correspondiente, acompañando copia de dicha resolución judicial o de la parte de la misma que
    afecte al uso de la vivienda.» -/
def spouseStays (homeAssigned copyAttached : Bool) (judgmentNotified told : Date) : Prop :=
  homeAssigned = true ∧ copyAttached = true ∧ told ≤ judgmentNotified.addMonths 2

/-- Who is then the tenant. [L:1994:29 art. 15] «El cónyuge a quien se haya atribuido el uso de la vivienda arrendada de forma permanente o en un
    plazo superior al plazo que reste por cumplir del contrato de arrendamiento, pasará a ser el titular del contrato.» -/
def spouseBecomesTenant (permanent : Bool) (assignedMonths monthsLeft : Nat) : Bool := permanent || decide (monthsLeft < assignedMonths)

/-! ## Death of the tenant -/

inductive Kin where
  | spouse
  | partner
  | descendant
  | ascendant
  | sibling
  /-- Another relative, up to the third collateral degree. -/
  | otherRelative
  deriving DecidableEq, Repr

/-- One who wants to follow the tenant. -/
structure Survivor where
  kin : Kin
  /-- Lived with the tenant at the time of death. -/
  livedTogether : Bool
  /-- Lived there usually during the two years before the death. -/
  twoYears : Bool
  /-- Descendant under the parental authority or guardianship of the tenant. -/
  underAuthority : Bool
  commonChildren : Bool
  /-- Percentage of recognised disability. -/
  disability : Nat
  age : Nat
  deriving DecidableEq, Repr

/-- [L:1994:29 art. 16] «El cónyuge del arrendatario que al tiempo del fallecimiento conviviera con él.» «Los descendientes del arrendatario que en el
    momento de su fallecimiento estuvieran sujetos a su patria potestad o tutela, o hubiesen convivido habitualmente con él durante los dos años
    precedentes.» «Los ascendientes del arrendatario que hubieran convivido habitualmente con él durante los dos años precedentes a su
    fallecimiento.» «Los hermanos del arrendatario en quienes concurra la circunstancia prevista en la letra anterior.» «Las personas distintas de
    las mencionadas en las letras anteriores que sufran una minusvalía igual o superior al 65 por 100, siempre que tengan una relación de
    parentesco hasta el tercer grado colateral con el arrendatario y hayan convivido con éste durante los dos años anteriores al fallecimiento.»
    «durante, al menos, los dos años anteriores al tiempo del fallecimiento, salvo que hubieran tenido descendencia en común, en cuyo caso bastará la
    mera convivencia» -/
def Survivor.maySucceed (s : Survivor) : Bool :=
  match s.kin with
  | .spouse => s.livedTogether
  | .partner => partnerCounts s.livedTogether s.twoYears s.commonChildren
  | .descendant => s.underAuthority || s.twoYears
  | .ascendant | .sibling => s.twoYears
  | .otherRelative => s.twoYears && decide (65 ≤ s.disability)

/-- Place in the order, if they do not agree unanimously; the lower goes first.
    [L:1994:29 art. 16] «a falta de acuerdo unánime sobre quién de ellos será el beneficiario de la subrogación, regirá el orden de prelación
    establecido en el apartado anterior, salvo en que los padres septuagenarios serán preferidos a los descendientes»
    Reading adopted: *septuagenarios* are parents of seventy or more. `ascendant` stands here for a parent. Ties: «el más próximo en grado, y
    entre los hermanos, el de doble vínculo sobre el medio hermano», then disability, family burdens and age; not modelled. -/
def Survivor.rank (s : Survivor) : Nat :=
  match s.kin with
  | .spouse => 0
  | .partner => 1
  | .ascendant => if 70 ≤ s.age then 2 else 4
  | .descendant => 3
  | .sibling => 5
  | .otherRelative => 6

/-- The lease passes to somebody only with a written notice in three months.
    [L:1994:29 art. 16] «El arrendamiento se extinguirá si en el plazo de tres meses desde la muerte del arrendatario el arrendador no recibe
    notificación por escrito del hecho del fallecimiento, con certificado registral de defunción, y de la identidad del subrogado» -/
def leaseSurvives (death : Date) (claims : List (Survivor × Date)) (certificate : Bool) : Bool :=
  certificate && claims.any fun c => c.1.maySucceed && decide (c.2 ≤ death.addMonths 3)

/-- Without anybody entitled the lease is over, whatever is notified. [L:1994:29 art. 16] «Si al tiempo del fallecimiento del arrendatario no
    existiera ninguna de estas personas, el arrendamiento quedará extinguido.» -/
theorem nobody_entitled (d : Date) (claims : List (Survivor × Date)) (c : Bool) (h : ∀ x ∈ claims, x.1.maySucceed = false) :
    leaseSurvives d claims c = false := by
  simp only [leaseSurvives, Bool.and_eq_false_iff, List.any_eq_false]
  right; intro x hx; simp [h x hx]

/-- Rent owed jointly by those who could have followed the tenant, when nobody gave notice.
    [L:1994:29 art. 16] «todos los que pudieran suceder al arrendatario, salvo los que renuncien a su opción notificándolo por escrito al arrendador
    en el plazo del mes siguiente al fallecimiento, quedarán solidariamente obligados al pago de la renta de dichos tres meses» -/
def owesThreeMonths (s : Survivor) (death : Date) (renounced : Option Date) : Bool :=
  s.maySucceed && !(match renounced with | some r => decide (r ≤ death.addMonths 1) | none => false)

/-- Whether the parties can agree that nobody follows the tenant; `agreedMonths`: first term.
    [L:1994:29 art. 16] «En arrendamientos cuya duración inicial sea superior a cinco años, o siete años si el arrendador fuese persona jurídica, las
    partes podrán pactar que no haya derecho de subrogación en caso de fallecimiento del arrendatario, cuando este tenga lugar transcurridos los
    cinco primeros años de duración del arrendamiento, o los siete primeros años si el arrendador fuese persona jurídica, o que el arrendamiento se
    extinga a los cinco años cuando el fallecimiento se hubiera producido con anterioridad» «En todo caso, no podrá pactarse esta renuncia al derecho
    de subrogación en caso de que las personas que puedan ejercitar tal derecho […] se encuentren en situación de especial vulnerabilidad y afecte a
    menores de edad, personas con discapacidad o personas mayores de 65 años.» -/
def successionCanBeExcluded (l : Landlord) (agreedMonths : Nat) (vulnerableMinorDisabledOrOver65 : Bool) : Bool :=
  decide (12 * l.minimumYears < agreedMonths) && !vulnerableMinorDisabledOrOver65

/-- In the usual contract of one or five years a waiver of the succession is void. -/
theorem usual_waiver_void (l : Landlord) (m : Nat) (v : Bool) (h : m ≤ 60) : successionCanBeExcluded l m v = false := by
  have : ¬ 12 * l.minimumYears < m := by cases l <;> simp only [Landlord.minimumYears] <;> omega
  simp [successionCanBeExcluded, this]

/-! ## Change of the landlord -/

/-- Months from the start of the lease for which a buyer of the home must bear it, for contracts from 6 March 2019 on. For those from 6 June 2013 on the
    buyer protected by the register had to bear only a registered lease.
    [L:1994:29 art. 14] «El adquirente de una vivienda arrendada quedará subrogado en los derechos y obligaciones del arrendador durante los cinco
    primeros años de vigencia del contrato, o siete años si el arrendador anterior fuese persona jurídica, aun cuando concurran en él los
    requisitos del artículo 34 de la Ley Hipotecaria.» «Si la duración pactada fuera superior a cinco años, o superior a siete años si el arrendador
    anterior fuese persona jurídica, el adquirente quedará subrogado por la totalidad de la duración pactada, salvo que concurran en él los
    requisitos del artículo 34 de la Ley Hipotecaria.» «Cuando las partes hayan estipulado que la enajenación de la vivienda extinguirá el
    arrendamiento, el adquirente sólo deberá soportar el arrendamiento durante el tiempo que reste para el transcurso del plazo de cinco años» -/
def buyerBound (seller : Landlord) (agreed : Nat) (protectedBuyer endsOnSale : Bool) : Nat :=
  let floor := 12 * seller.minimumYears
  if agreed ≤ floor ∨ protectedBuyer = true ∨ endsOnSale = true then floor else agreed

/-- No sale and no clause shortens the first five or seven years. -/
theorem sale_never_breaks_the_minimum (s : Landlord) (a : Nat) (p e : Bool) : 12 * s.minimumYears ≤ buyerBound s a p e := by
  simp only [buyerBound]; split <;> omega

/-- What the seller owes the tenant who loses the years beyond the minimum to a protected buyer; whole years are an input.
    [L:1994:29 art. 14] «debiendo el enajenante indemnizar al arrendatario con una cantidad equivalente a una mensualidad de la renta en vigor por
    cada año del contrato que, excediendo del plazo citado de cinco años […] reste por cumplir» With the clause on sale nothing is owed. -/
def sellerOwes (rent : NatCents) (yearsLostBeyondMinimum : Nat) (protectedBuyer endsOnSale : Bool) : NatCents :=
  if protectedBuyer && !endsOnSale then rent * yearsLostBeyondMinimum else 0

/-- How long the lease lasts when the right of the landlord falls away by repurchase, substitution, forced sale or option; contracts from 6 March 2019 on.
    From 6 June 2013 to then an unregistered lease ended with the right of the landlord.
    [L:1994:29 art. 13] «el arrendatario tendrá derecho, en todo caso, a continuar en el arrendamiento hasta que se cumplan cinco años o siete años
    respectivamente, sin perjuicio de la facultad de no renovación prevista en el artículo 9.1» «Se exceptúa el supuesto en que el contrato de
    arrendamiento haya accedido al Registro de la Propiedad con anterioridad a los derechos determinantes de la resolución del derecho del
    arrendador. En este caso, continuará el arrendamiento por la duración pactada.»
    `elapsed`: months since the start when it falls away. -/
def afterLandlordsRightEnds (l : Landlord) (agreed elapsed : Nat) (registeredEarlier : Bool) : Nat :=
  if registeredEarlier then max agreed (12 * l.minimumYears) else max elapsed (12 * l.minimumYears)

/-- [L:1994:29 art. 13] «Los arrendamientos otorgados por usufructuario, superficiario y cuantos tengan un análogo derecho de goce sobre el inmueble,
    se extinguirán al término del derecho del arrendador» No minimum protects this tenant. -/
def leaseByUsufructuaryEnds (rightEnds leaseEnds : Date) : Date := Date.min rightEnds leaseEnds

/-- FINDING: a foreclosure leaves the tenant the five years, the end of a usufruct does not. A tenant in the first year is out on the day the
    usufructuary dies, though the owner by foreclosure would have to wait four years more. -/
theorem usufruct_ends_the_lease :
    leaseByUsufructuaryEnds ⟨2027, 3, 1⟩ ⟨2031, 11, 1⟩ = ⟨2027, 3, 1⟩ ∧ afterLandlordsRightEnds .naturalPerson 60 4 false = 60 := by decide

/-- Years of a lease taken in good faith from somebody who seems to be the owner.
    [L:1994:29 art. 13] «Durarán cinco años los arrendamientos de vivienda ajena que el arrendatario haya concertado de buena fe con la persona que
    aparezca como propietario de la finca en el Registro de la Propiedad, o que parezca serlo en virtud de un estado de cosas cuya creación sea
    imputable al verdadero propietario, sin perjuicio de la facultad de no renovación a que se refiere el artículo 9.1, salvo que el referido
    propietario sea persona jurídica, en cuyo caso durarán siete años.» -/
def leaseFromApparentOwner (goodFaith apparentOwner : Bool) (l : Landlord) : Option Nat :=
  if goodFaith && apparentOwner then some l.minimumYears else none

/-! ## Assignment, sublease, termination -/

/-- [L:1994:29 art. 8] «El contrato no se podrá ceder por el arrendatario sin el consentimiento escrito del arrendador.» «La vivienda arrendada sólo se
    podrá subarrendar de forma parcial y previo consentimiento escrito del arrendador.» «El precio del subarriendo no podrá exceder, en ningún
    caso, del que corresponda al arrendamiento.» -/
def subleaseAllowed (writtenConsentBefore partOnly : Bool) (price rent : NatCents) : Bool :=
  writtenConsentBefore && partOnly && decide (price ≤ rent)

/-- Even with consent the whole home cannot be sublet. -/
theorem whole_home_never_sublet (c : Bool) (p r : NatCents) : subleaseAllowed c false p r = false := by
  simp [subleaseAllowed]

/-- [L:1994:29 art. 8] «El derecho del subarrendatario se extinguirá, en todo caso, cuando lo haga el del arrendatario que subarrendó.» -/
def subleaseEnds (lease sublease : Date) : Date := Date.min lease sublease

/-- Breaches of the tenant for which the landlord can end the lease outright. Others lead to art. 1124 of the Civil Code. -/
inductive TenantBreach where
  | rentOrCharges
  | depositOrItsUpdate
  | subleaseOrAssignmentWithoutConsent
  | intendedDamageOrForbiddenWorks
  | nuisance
  | noLongerADwelling
  | anotherBreach
  deriving DecidableEq, Repr

/-- [L:1994:29 art. 27] «el arrendador podrá resolver de pleno derecho el contrato por las siguientes causas: a) La falta de pago de la renta o, en su
    caso, de cualquiera de las cantidades cuyo pago haya asumido o corresponda al arrendatario. b) La falta de pago del importe de la fianza o de su
    actualización. c) El subarriendo o la cesión inconsentidos. d) La realización de daños causados dolosamente en la finca o de obras no
    consentidas por el arrendador cuando el consentimiento de éste sea necesario. e) Cuando en la vivienda tengan lugar actividades molestas,
    insalubres, nocivas, peligrosas o ilícitas. f) Cuando la vivienda deje de estar destinada de forma primordial a satisfacer la necesidad de
    vivienda del arrendatario» No sum is named below which unpaid rent does not count. -/
def TenantBreach.endsLeaseOutright : TenantBreach → Bool
  | .anotherBreach => false
  | _ => true

/-- For the tenant: [L:1994:29 art. 27] «La no realización por el arrendador de las reparaciones a que se refiere el artículo 21.» «La perturbación de
    hecho o de derecho que realice el arrendador en la utilización de la vivienda.» -/
def tenantMayTerminate (repairsNotDone disturbedByLandlord : Bool) : Bool := repairsNotDone || disturbedByLandlord

/-- Termination of a registered lease without a judgment, if the contract says so: the tenant was asked through a court or notary.
    [L:1994:29 art. 27] «éste no haya contestado al requerimiento en los diez días hábiles siguientes, o conteste aceptando la resolución de pleno
    derecho» Reading adopted: working days as in administrative procedure; the act does not define them. -/
def endedWithoutJudgment (p : Place) (registered clauseInContract acceptsTermination : Bool) (asked today : Date) (answered : Option Date) : Bool :=
  registered && clauseInContract &&
    (acceptsTermination || (answered.isNone && decide (adminDaysExpiry p asked 10 < today)))

/-- [L:1994:29 art. 28] «Por la pérdida de la finca arrendada por causa no imputable al arrendador.» «Por la declaración firme de ruina acordada por la
    autoridad competente.» -/
def endsByLoss (lostWithoutLandlordsFault finalRuinDeclaration : Bool) : Bool := lostWithoutLandlordsFault || finalRuinDeclaration

/-! ## Leases of before 1995 -/

/-- Next period of a dwelling lease signed from 9 May 1985 to 31 December 1994 when it goes on by silence: three years, and from then on this act governs.
    [L:1994:29 art. dt-1] «La tácita reconducción prevista en el artículo 1.566 del Código Civil lo será por un plazo de tres años, sin perjuicio de la
    facultad de no renovación prevista en el artículo 9 de esta ley. El arrendamiento renovado se regirá por lo dispuesto en la presente ley para los
    arrendamientos de vivienda.» -/
def tacitRenewalOf1985 (ended : Date) : Date := ended.addYears 3

/-- Who asks to follow a dead tenant in a lease signed before 9 May 1985. -/
inductive OldSuccessor where
  /-- Spouse not separated, or a partner who counts (`partnerCounts`). -/
  | spouseOrPartner
  /-- Child of the tenant. -/
  | child (livedTogetherTwoYears : Bool)
  | ascendant (dependentAndThreeYearsTogether : Bool)
  | anybodyElse
  deriving DecidableEq, Repr

/-- `successionsBefore1995`: how often somebody had followed the first tenant before this act. Each only for want of the one before. A child can still
    follow the spouse who followed the tenant after 1995.
    [L:1994:29 art. dt-2] «sólo podrá tener lugar a favor del cónyuge del arrendatario no separado legalmente o de hecho, o en su defecto, de los hijos
    que conviviesen con él durante los dos años anteriores a su fallecimiento; en defecto de los anteriores, se podrán subrogar los ascendientes del
    arrendatario que estuviesen a su cargo y conviviesen con él con tres años, como mínimo, de antelación» «sólo se podrá subrogar su cónyuge no separado
    legalmente o de hecho y, en su defecto, los hijos del arrendatario» «ocupase la vivienda por segunda subrogación no se autorizan ulteriores
    subrogaciones» «si el subrogado fuese el cónyuge y al tiempo de su fallecimiento hubiese hijos del arrendatario que conviviesen con aquél, podrá
    haber una ulterior subrogación» -/
def oldLeaseMaySucceed (successionsBefore1995 : Nat) : OldSuccessor → Bool
  | .spouseOrPartner => decide (successionsBefore1995 ≤ 1)
  | .child lived => lived && decide (successionsBefore1995 ≤ 1)
  | .ascendant ok => ok && decide (successionsBefore1995 = 0)
  | .anybodyElse => false

/-- End of the lease in the hands of a child who followed; `none`: it lasts until the child's own death, as it does for a spouse.
    [L:1994:29 art. dt-2] «El contrato se extinguirá al fallecimiento del subrogado, salvo que lo fuera un hijo del arrendatario no afectado por una
    minusvalía igual o superior al 65 por 100, en cuyo caso se extinguirá a los dos años o en la fecha en que el subrogado cumpla veinticinco años, si
    ésta fuese posterior.» Reading adopted: the two years run from the death. -/
def oldLeaseEndsForChild (death birth : Date) (disability : Nat) : Option Date :=
  if 65 ≤ disability then none else some (Date.max (death.addYears 2) (birth.addYears 25))

/-- End of an old lease whose tenant opposed the rise of the rent, whoever follows.
    [L:1994:29 art. dt-2] «quedarán extinguidos en un plazo de ocho años, aun cuando se produzca una subrogación, contándose dicho plazo a partir de la
    fecha del requerimiento fehaciente del arrendador» -/
def oldLeaseEndsAfterOpposition (demanded : Date) : Date := demanded.addYears 8

/-- A child of thirty has two years, one of nineteen six; a son with a disability of 65 per cent stays for life. -/
theorem old_lease_examples :
    oldLeaseEndsForChild ⟨2026, 5, 4⟩ ⟨1996, 1, 1⟩ 0 = some ⟨2028, 5, 4⟩ ∧ oldLeaseEndsForChild ⟨2026, 5, 4⟩ ⟨2007, 5, 1⟩ 0 = some ⟨2032, 5, 1⟩ ∧
    oldLeaseEndsForChild ⟨2026, 5, 4⟩ ⟨1996, 1, 1⟩ 65 = none ∧ oldLeaseMaySucceed 2 .spouseOrPartner = false := by decide

end SpanishLaw.Civil.DwellingLeases
