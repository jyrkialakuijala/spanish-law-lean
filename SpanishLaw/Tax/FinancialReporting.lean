import SpanishLaw.Tax.TaxPenalties

/-!
# Reports to the tax administration about third parties and assets abroad

The yearly return of operations with third parties, assets held abroad, reports of banks and of virtual currency custodians, cross-border tax arrangements,
platforms, and the residence of account holders.

COVERS L:2003:58 93, 95, 206-bis, da-18, da-22, da-23, da-24, da-25
COVERS RD:2007:1065 31-33, 37, 38, 38-bis, 38-ter, 39-bis, 39-ter, 42-bis, 42-ter, 42-quater, 45, 46, 48, 49, 54-bis
COVERS RD:2015:1021 3-5, da-3
LEFT OUT L:2003:58 93: heads of information, bank secrecy, officials
LEFT OUT L:2003:58 95: duties of the administration and of withholders
LEFT OUT L:2003:58 206-bis: the percentages, which are in `TaxPenalties`
LEFT OUT L:2003:58 da-23: the hallmarks and definitions, which stand in the directive
LEFT OUT L:2003:58 da-25: removal of a platform from the register, keeping of records, threefold fine of a platform that is not registered
LEFT OUT RD:2007:1065 30, 34, 35, 39, 39-quater to 42, 43, 44, 47, 49-bis to 54, 54-ter: other reports, content and attribution in time
LEFT OUT RD:2007:1065 31-33: public bodies, social entities, insurers, communities of owners
LEFT OUT RD:2007:1065 32: who owes no yearly return: persons under schemes of flat rates, those without operations to report, those who keep the VAT books online
LEFT OUT RD:2007:1065 33: par. 2, other operations kept out: no invoice due, gratuitous, exempt leases by private persons, imports and exports, trade with the Canaries, Ceuta and Melilla
LEFT OUT RD:2007:1065 38-ter, 39-ter: content
LEFT OUT RD:2007:1065 45, 46: several persons bound at once, which state is told when more than one could be, content
LEFT OUT RD:2007:1065 37: balances, given once a year
LEFT OUT RD:2007:1065 42-ter: trusts, kinds of insurance and how they are valued
LEFT OUT RD:2015:1021 2: definition of the institutions
LEFT OUT RD:2015:1021 4: the list of states
LEFT OUT RD:2015:1021 5: amounts by kind of account; the annex with the rules of due diligence is not in the collected text
-/

namespace SpanishLaw.Tax.FinancialReporting

open SpanishLaw.Core
open SpanishLaw.Tax.TaxPenalties (LateFiling WrongFiling Sum)

/-- Last day of a period in the calendar year after `year`. -/
private def inNextYear (year : Int) (month day : Nat) : Date := ⟨year + 1, month, day⟩

/-! ## Operations with third parties -/

/-- Operations of one business with one other person in a calendar year. `reportedElsewhere`: already in another periodic return, such as withholdings on
    rent or wages. -/
structure Dealings where
  supplies : NatCents
  purchases : NatCents
  outsideTheBusiness : Bool
  reportedElsewhere : Bool
  deriving DecidableEq, Repr

/-- Whether the other person must be named in the yearly return.
    [RD:2007:1065 art. 33] «con quienes hayan efectuado operaciones que en su conjunto para cada una de dichas personas o entidades hayan superado la cifra de 3.005,06 euros durante el
    año natural correspondiente» «se computarán de forma separada las entregas y las adquisiciones de bienes y servicios» «Aquellas operaciones realizadas al margen de la
    actividad empresarial o profesional del obligado tributario.» «En general, todas aquellas operaciones respecto de las que exista una obligación periódica de suministro de
    información a la Administración tributaria estatal y que como consecuencia de ello hayan sido incluidas en declaraciones específicas» Reading adopted: each side is compared
    with the figure on its own. -/
def Dealings.reported (d : Dealings) : Bool :=
  !d.outsideTheBusiness && !d.reportedElsewhere && (decide (300506 < d.supplies) || decide (300506 < d.purchases))

/-- Sales of 2000 and purchases of 2000 euros with the same firm do not add up. -/
theorem two_sides_apart :
    (Dealings.mk (euros 2000) (euros 2000) false false).reported = false ∧ (Dealings.mk 300506 0 false false).reported = false ∧
    (Dealings.mk 300507 0 false false).reported = true := by decide

/-- Cash received from one person above 6000 euros in the year is shown separately. The figure outlives the lower limit for cash payments: see `CashPayments`.
    [RD:2007:1065 art. 34] «Se harán constar los importes superiores a 6.000 euros que se hubieran percibido en metálico de cada una de las personas o entidades relacionadas en la
    declaración.» -/
def cashShown (cash : NatCents) : Bool := decide (euros 6000 < cash)

/-! ## Assets abroad -/

/-- Sums on 31 December of what a person resident in Spain holds abroad, by category. Accounts count also for those who may only dispose of them. -/
structure Abroad where
  accounts : NatCents
  /-- Mean balance of the last quarter. -/
  accountsMean : NatCents
  /-- Shares, bonds, funds, life insurance and annuities together. -/
  securities : NatCents
  /-- Real estate at the price of purchase. -/
  realEstate : NatCents
  /-- Virtual currencies kept by a custodian abroad. -/
  virtualCurrency : NatCents
  deriving DecidableEq, Repr

inductive Category where
  | accounts | securities | realEstate | virtualCurrency
  deriving DecidableEq, Repr

/-- First return: each category has its own threshold; above it everything in the category is reported.
    [RD:2007:1065 art. 42-bis] «No existirá obligación de informar sobre ninguna cuenta cuando los saldos a 31 de diciembre a los que se refiere el apartado 2.d) no superen, conjuntamente,
    los 50.000 euros, y la misma circunstancia concurra en relación con los saldos medios a que se refiere el mismo apartado. En caso de superarse cualquiera de dichos límites
    conjuntos deberá informarse sobre todas las cuentas.» [RD:2007:1065 art. 42-ter] «no superen, conjuntamente, el importe de 50.000 euros. En caso de superarse dicho límite conjunto
    deberá informarse sobre todos los títulos, activos, valores, derechos, seguros o rentas.» [RD:2007:1065 art. 54-bis] «no superasen, conjuntamente, los 50.000 euros»
    [RD:2007:1065 art. 42-quater] «No existirá obligación de informar sobre ninguna moneda virtual cuando los saldos a 31 de diciembre a los que se refiere el apartado 3.c) valorados en
    euros no superen, conjuntamente, los 50.000 euros.» Businesses that show each item in their books are free, and some exempt bodies: not modelled. -/
def Abroad.firstReturn (a : Abroad) (c : Category) : Bool :=
  match c with
  | .accounts => decide (euros 50000 < a.accounts ∨ euros 50000 < a.accountsMean)
  | .securities => decide (euros 50000 < a.securities)
  | .realEstate => decide (euros 50000 < a.realEstate)
  | .virtualCurrency => decide (euros 50000 < a.virtualCurrency)

/-- FINDING: the thresholds do not add up. 200 000 euros abroad, 50 000 in each category, need no return at all, 50 001 in one account do. -/
theorem four_times_fifty_thousand :
    (∀ c, (Abroad.mk (euros 50000) (euros 50000) (euros 50000) (euros 50000) (euros 50000)).firstReturn c = false) ∧
    (Abroad.mk (euros 50001) 0 0 0 0).firstReturn .accounts = true := by
  refine ⟨fun c => by cases c <;> decide, by decide⟩

/-- Emptying the account at Christmas does not help: the mean of the last quarter counts too. -/
theorem mean_counts : (Abroad.mk 0 (euros 80000) 0 0 0).firstReturn .accounts = true := by decide

/-- Later returns: only when the category grew by more than 20 000 euros since the last return, or an item reported was given up. For accounts either of the two
    balances. [RD:2007:1065 art. 42-ter] «La presentación de la declaración en los años sucesivos sólo será obligatoria cuando el valor conjunto para todos los valores previsto en el
    apartado 4.c) hubiese experimentado un incremento superior a 20.000 euros respecto del que determinó la presentación de la última declaración. En todo caso será obligatoria la
    presentación de la declaración en los supuestos previstos en el último párrafo del apartado 1» -/
def laterReturn (lastReported now : NatCents) (gaveUpAnItem : Bool) : Bool :=
  gaveUpAnItem || decide (lastReported + euros 20000 < now)

/-- The comparison is with the last return, not with the last year: growth of 20 000 a year is caught in the second year. -/
theorem slow_growth_is_caught :
    laterReturn (euros 60000) (euros 80000) false = false ∧ laterReturn (euros 60000) (euros 100000) false = true := by decide

/-- [RD:2007:1065 art. 42-bis] «Esta obligación deberá cumplirse entre el 1 de enero y el 31 de marzo del año siguiente a aquel al que se refiera la información a suministrar.» -/
def abroadReturnDue (year : Int) : Date := inNextYear year 3 31

/-- The act on foreign assets no longer has fines of its own (since 11 March 2022); the general ones apply, given by the number of items.
    [L:2003:58 art. da-18] «Los obligados tributarios deberán suministrar a la Administración Tributaria, conforme a lo dispuesto en los artículos 29 y 93 de esta ley y en los términos que
    reglamentariamente se establezcan, la siguiente información:» Being a duty under art. 93, lateness costs 20 euros an item: `TaxPenalties.LateFiling.information`. -/
def lateAbroadFine (items : Nat) (withoutRequest : Bool) : NatCents := (LateFiling.information items).fine withoutRequest

/-- One forgotten account, filed late without being asked: 150 euros. -/
theorem one_forgotten_account : lateAbroadFine 5 true = euros 150 ∧ lateAbroadFine 5 false = euros 300 := by decide

theorem never_above_twenty_thousand (n : Nat) (w : Bool) : lateAbroadFine n w ≤ euros 20000 := (TaxPenalties.late_information_bounds n w).2

/-! ## Reports of banks and other intermediaries -/

inductive Report where
  /-- Accounts of any kind. -/
  | accounts
  /-- A balance of a loan on 31 December. -/
  | loan (balance : NatCents)
  /-- One deposit, withdrawal or collection in coins and notes. -/
  | cashMovement (amount : NatCents)
  /-- Card and mobile phone takings of a business, whatever the sum. -/
  | businessTakings
  /-- One card, with all charges and all credits of the year. -/
  | card (charges credits : NatCents)
  /-- Virtual currencies kept for others, and operations with them. -/
  | virtualCurrency
  deriving DecidableEq, Repr

/-- Whether it is reported, for the years from 2026.
    [RD:2007:1065 art. 37] «vendrán obligadas a presentar una declaración informativa mensual referente a la totalidad de las cuentas abiertas en dichas entidades»
    [RD:2007:1065 art. 38] «Declaración de los saldos por importe superior a 6.000 euros, existentes a 31 de diciembre, de los créditos y préstamos por ellas concedidos» «que se realicen en
    moneda metálica o billetes de banco cuando su importe sea superior a 3.000 euros»
    [RD:2007:1065 art. 38-bis] «Vendrán obligadas a presentar una declaración informativa mensual de las operaciones realizadas por los empresarios o profesionales adheridos al sistema de gestión
    de cobros a través de cualquier tipo de tarjetas, así como asociados a números de teléfono móvil»
    [RD:2007:1065 art. 38-ter] «Quedan excluidas de la presente obligación informativa las tarjetas cuyo importe total de cargos y cuyo importe total de abonos registrados en el ejercicio
    hayan sido inferiores a 25.000 euros.»
    [RD:2007:1065 art. 39-bis] «vendrán obligadas a presentar una declaración informativa anual referente a la totalidad de las monedas virtuales que mantengan custodiadas»
    [RD:2007:1065 art. 39-ter] «vendrán obligadas a presentar una declaración informativa anual referente a las operaciones de adquisición, transmisión, permuta y transferencia de monedas virtuales» -/
def Report.owed : Report → Bool
  | .accounts | .businessTakings | .virtualCurrency => true
  | .loan b => decide (euros 6000 < b)
  | .cashMovement a => decide (euros 3000 < a)
  | .card charges credits => decide (euros 25000 ≤ charges ∨ euros 25000 ≤ credits)

/-- Monthly or yearly. -/
def Report.monthly : Report → Bool
  | .accounts | .businessTakings => true
  | _ => false

/-- FINDING: the limits have different edges: 3000 euros in cash are not reported, one cent more is; 25 000 on a card are. A business has no minimum: every payment
    by phone counts. -/
theorem edges :
    (Report.cashMovement (euros 3000)).owed = false ∧ (Report.cashMovement (euros 3000 + 1)).owed = true ∧
    (Report.card (euros 25000) 0).owed = true ∧ (Report.card (euros 25000 - 1) (euros 25000 - 1)).owed = false := by decide

/-- Resident custodians and exchangers report, foreign ones do not under these articles; then the holder must do it: the currency counts as situated abroad.
    [RD:2007:1065 art. 42-quater] «Las monedas virtuales se entenderán situadas en el extranjero cuando la persona o entidad o establecimiento permanente que las custodie» «no estuviera obligado a presentar
    la obligación de información a que se refiere el apartado 6 de la disposición adicional decimotercera de la Ley 35/2006» What the holder keeps himself, with his own keys, is with
    no custodian and not covered by either rule. -/
inductive Custody where
  | residentCustodian | foreignCustodian | ownKeys
  deriving DecidableEq, Repr

def custodianReports (c : Custody) : Bool := decide (c = .residentCustodian)
def holderReports (c : Custody) (total : NatCents) : Bool := decide (c = .foreignCustodian ∧ euros 50000 < total)

/-- FINDING: currency under one's own keys is reported by nobody, whatever its value. -/
theorem own_keys_unseen (v : NatCents) : custodianReports .ownKeys = false ∧ holderReports .ownKeys v = false := by
  refine ⟨by decide, by simp [holderReports]⟩

/-- Never do both report the same coins. -/
theorem not_both (c : Custody) (v : NatCents) : ¬ (custodianReports c = true ∧ holderReports c v = true) := by
  cases c <;> simp [custodianReports, holderReports]

/-! ## What professionals may keep silent -/

/-- Limits of the duty to inform for private professionals. The data are not covered when they are the professional's own.
    [L:2003:58 art. 93] «no alcanzará a los datos privados no patrimoniales que conozcan por razón del ejercicio de su actividad cuya revelación atente contra el honor o la intimidad personal y
    familiar. Tampoco alcanzará a aquellos datos confidenciales de sus clientes de los que tengan conocimiento como consecuencia de la prestación de servicios profesionales de asesoramiento
    o defensa. Los profesionales no podrán invocar el secreto profesional para impedir la comprobación de su propia situación tributaria.» -/
def professionalMayRefuse (aboutOwnTaxes intimateNotPatrimonial confidentialFromAdviceOrDefence : Bool) : Bool :=
  !aboutOwnTaxes && (intimateNotPatrimonial || confidentialFromAdviceOrDefence)

theorem own_taxes_never_secret (a b : Bool) : professionalMayRefuse true a b = false := rfl

/-- Tax data may leave the administration only for a listed purpose; a private person has none.
    [L:2003:58 art. 95] «tienen carácter reservado y sólo podrán ser utilizados para la efectiva aplicación de los tributos o recursos cuya gestión tenga encomendada y para la imposición de las
    sanciones que procedan, sin que puedan ser cedidos o comunicados a terceros, salvo que la cesión tenga por objeto:» «h) La colaboración con los jueces y tribunales para la ejecución
    de resoluciones judiciales firmes.» «k) La colaboración con las Administraciones públicas para el desarrollo de sus funciones, previa autorización de los obligados tributarios» -/
inductive Asker where
  | privatePerson
  /-- Court enforcing a final decision, other means being exhausted. -/
  | courtEnforcing (otherMeansExhausted : Bool)
  /-- Public body for its own tasks, with or without consent; the fight against fraud, social security and others need none. -/
  | publicBody (consent listedPurpose : Bool)
  deriving DecidableEq, Repr

def disclosed : Asker → Bool
  | .privatePerson => false
  | .courtEnforcing e => e
  | .publicBody c l => c || l

/-! ## Cross-border arrangements -/

inductive ArrangementDuty where
  | intermediary
  /-- *Obligado tributario interesado*. -/
  | taxpayer
  | nobodyHere
  deriving DecidableEq, Repr

/-- Who reports a reportable arrangement. `secrecy`: the intermediary only judged whether the arrangement was lawful and did not help to set it up, and the client has not
    released him. `intermediaryInSpain`: one bound to report here; the taxpayer comes in only if there is none, and himself needs a link with Spain. [L:2003:58 art. da-23] «con el único objeto de evaluar la adecuación de dicho mecanismo a la normativa aplicable y sin procurar ni facilitar la implantación del mismo. El
    intermediario obligado por el deber de secreto profesional podrá quedar liberado del mismo mediante autorización comunicada de forma fehaciente por el obligado tributario interesado.»
    [RD:2007:1065 art. 45] «siempre que no exista intermediario obligado a la presentación de la declaración» «Cuando existiendo varios intermediarios la declaración haya sido presentada
    por uno de ellos.» -/
def whoReports (intermediaryInSpain secrecy reportedByAnother : Bool) : ArrangementDuty :=
  if reportedByAnother then .nobodyHere
  else if intermediaryInSpain && !secrecy then .intermediary
  else .taxpayer

theorem secrecy_shifts_the_duty : whoReports true true false = .taxpayer ∧ whoReports true false false = .intermediary := by decide

/-- How the duty arises. -/
inductive Origin where
  /-- Whoever designs, sells or organises the arrangement, and the taxpayer in general. The events that have happened. -/
  | mechanism (madeAvailable executable firstStep : Option Date)
  /-- Intermediary who only helped or advised. -/
  | help (helped : Date)
  /-- Taxpayer whose adviser is bound by secrecy: the day on which the adviser's warning came. -/
  | warningReceived (received : Date)
  deriving DecidableEq, Repr

/-- Day on which the duty arises, and the terms: thirty calendar days to report. The adviser under secrecy warns his client within five days.
    [RD:2007:1065 art. 46] «1.º El día siguiente a aquel en que un mecanismo transfronterizo sujeto a comunicación de información se ponga a disposición para su ejecución.» «la obligación nacerá
    al día siguiente a aquel en que facilitaron, directamente o por medio de otras personas, ayuda, asistencia o asesoramiento.» «se entenderá que se produce el nacimiento de la
    obligación cuando reciba la comunicación en plazo a que se refiere dicho precepto.»
    [RD:2007:1065 art. 46] «deberá realizarse en el plazo de treinta días naturales siguientes al nacimiento de la obligación» «La obligación de información nacerá cuando concurra alguna de las
    siguientes circunstancias» [RD:2007:1065 art. 45] «en un plazo de cinco días contados a partir del día siguiente al nacimiento de la obligación de información a su cliente» -/
def dutyArises : Origin → Option Date
  | .mechanism a e f => [a.map (·.addDays 1), e.map (·.addDays 1), f].foldl (fun
      | none, y => y
      | some x, none => some x
      | some x, some y => some (Date.min x y)) none
  | .help d => some (d.addDays 1)
  | .warningReceived d => some d
def arrangementDue (p : Place) (arisen : Date) : Date := adminExpiry p arisen (.days 30)
def secrecyWarningDue (p : Place) (arisen : Date) : Date := adminDaysExpiry p arisen 5

/-- Made available on 2 March: the duty arises on the 3rd, unless the first step was taken before. Nothing made available, nothing executable, no step: no duty yet. -/
theorem when_the_duty_arises :
    dutyArises (.mechanism (some ⟨2026, 3, 2⟩) none none) = some ⟨2026, 3, 3⟩ ∧
    dutyArises (.mechanism (some ⟨2026, 3, 2⟩) none (some ⟨2026, 3, 1⟩)) = some ⟨2026, 3, 1⟩ ∧
    dutyArises (.mechanism none none none) = none ∧ dutyArises (.warningReceived ⟨2026, 3, 9⟩) = some ⟨2026, 3, 9⟩ := by decide

/-- Updates of a marketable arrangement: within the month after the quarter; use of an arrangement: in the last quarter of the next year.
    [RD:2007:1065 art. 48] «deberá realizarse en el plazo del mes natural siguiente a la finalización del trimestre natural»
    [RD:2007:1065 art. 49] «deberá realizarse durante el último trimestre del año natural siguiente a aquel en el que se haya producido la utilización en España» -/
def useReport (year : Int) : Date × Date := (inNextYear year 10 1, inNextYear year 12 31)

/-- Fine for a missing, wrong or late report. `items`: sets of data; `ceiling`: fees of the intermediary, or tax effect for the taxpayer, if proved; without a
    tax effect the fees, without fees the market value of the service. Late but unasked: half, limits included.
    [L:2003:58 art. da-23] «multa pecuniaria fija de 2.000 euros por cada dato o conjunto de datos referidos a un mismo mecanismo que hubiera debido incluirse en la declaración con un mínimo de
    4.000 euros y un máximo equivalente al importe de los honorarios percibidos o a percibir por cada mecanismo o al valor del efecto fiscal derivado de cada mecanismo» «El límite
    máximo no se aplicará cuando el mismo fuera inferior a 4.000 euros.» «La sanción y los límites mínimo y máximo previstos en este párrafo se reducirán a la mitad, cuando la
    información haya sido presentada fuera de plazo sin requerimiento previo de la Administración tributaria.» -/
def arrangementFine (items : Nat) (ceiling : Option NatCents) (lateUnasked : Bool) : NatCents :=
  let raw := max (euros 4000) (euros 2000 * items)
  let full := match ceiling with
    | none => raw
    | some c => if c < euros 4000 then raw else min raw c
  if lateUnasked then full / 2 else full

/-- Fine for reporting by another way than the electronic one. [L:2003:58 art. da-23] «multa pecuniaria fija de 250 euros por dato o conjunto de datos referidos a un mismo mecanismo que hubiera
    debido incluirse en la declaración con un mínimo de 750 euros y un máximo de 1.500 euros» -/
def arrangementWrongChannelFine (items : Nat) : NatCents := max (euros 750) (min (euros 1500) (euros 250 * items))

theorem arrangement_minimum (n : Nat) (c : Option NatCents) : euros 4000 ≤ arrangementFine n c false := by
  unfold arrangementFine
  simp only [Bool.false_eq_true, ite_false]
  cases c with
  | none => exact Nat.le_max_left _ _
  | some c =>
    dsimp only
    split
    · exact Nat.le_max_left _ _
    · rename_i h
      exact Nat.le_min.mpr ⟨Nat.le_max_left _ _, Nat.not_lt.mp h⟩

/-- FINDING: the ceiling vanishes when it would help most. Fees of 4000 euros cap the fine at 4000; fees of 3999 cap nothing, and eight missing sets of data cost 16 000. -/
theorem small_fees_no_ceiling :
    arrangementFine 8 (some (euros 4000)) false = euros 4000 ∧ arrangementFine 8 (some (euros 3999)) false = euros 16000 := by decide

/-- Not warning the client of the secrecy: 600 euros, light; if the client then fails to report, the fine of the missing report, grave.
    [L:2003:58 art. da-24] «La infracción será considerada leve y se sancionará con una multa pecuniaria fija de 600 euros.» «la sanción será la que hubiera correspondido a la infracción por
    la falta de presentación de la declaración mencionada» -/
def missingWarningFine (clientFailedToReport : Bool) (reportFine : NatCents) : NatCents := if clientFailedToReport then reportFine else euros 600

/-! ## Residence of account holders and platform sellers -/

/-- Financial institutions identify the tax residence of holders and report those resident in another state of the list; also a nil return.
    [RD:2015:1021 art. 4] «aun cuando tras la aplicación de las normas de diligencia debida contenidas en el anexo de este real decreto concluyan que no existen cuentas sujetas a comunicación de
    información» [RD:2015:1021 art. 3] «Las instituciones financieras deberán identificar la residencia fiscal de las personas que ostenten la titularidad o el control de cuentas financieras» -/
structure BankYear where
  /-- Holders or controlling persons resident in a listed state. -/
  listedResidents : Nat
  deriving DecidableEq, Repr
def BankYear.accountsReported (b : BankYear) : Bool := decide (0 < b.listedResidents)
def BankYear.returnOwed (_ : BankYear) : Bool := true

/-- No foreign holder, and still a return. -/
theorem nil_return : (BankYear.mk 0).accountsReported = false ∧ (BankYear.mk 0).returnOwed = true := by decide

/-- Last day before the block, by the day on which the opening was asked for. Accounts of 2015 without the declaration on 1 January 2016 had sixty days from that day; for older ones no time is written, `none`. The days are counted between private persons, as calendar days (reading).
The sentence on the accounts of 2015 stands in the paragraph on the agreement with the United States (FATCA), but speaks of all declarations of paragraph 5; the code takes it by its words, READING.
    [L:2003:58 art. da-22] «cuentas abiertas durante el año 2015 respecto de las que a 1 de enero de 2016 no se hubiesen aportado las declaraciones» «en el plazo de 60 días desde dicha fecha» The ninety days hold for FATCA too: «Lo dispuesto en los apartados 5 y 6 será igualmente de aplicación» -/
def lastDayToDeclare (requested : Date) : Option Date :=
  if (⟨2016, 1, 1⟩ : Date) ≤ requested then some (civilExpiry requested (.days 90))
  else if (⟨2015, 1, 1⟩ : Date) ≤ requested then some (civilExpiry ⟨2016, 1, 1⟩ (.days 60))
  else none

/-- An account is blocked when the declaration of residence is missing after `lastDayToDeclare`, until it is given; never by this rule if it is older than 2015.
    [L:2003:58 art. da-22] «su falta de aportación a la institución financiera en el plazo de 90 días desde que se hubiese solicitado la apertura de la cuenta determinará que ésta no realice cargos,
    abonos, ni cualesquiera otras operaciones en la misma hasta el momento de su aportación» -/
def accountBlocked (requested today : Date) (declared : Option Date) : Bool :=
  (match lastDayToDeclare requested with
    | none => false
    | some last => decide (last < today)) &&
  match declared with
  | none => true
  | some d => decide (today < d)

theorem ninety_days :
    accountBlocked ⟨2026, 1, 1⟩ ⟨2026, 4, 1⟩ none = false ∧ accountBlocked ⟨2026, 1, 1⟩ ⟨2026, 4, 2⟩ none = true ∧
    accountBlocked ⟨2026, 1, 1⟩ ⟨2026, 5, 4⟩ (some ⟨2026, 5, 4⟩) = false := by decide

/-- Account of November 2015: free until 1 March 2016. Account of 2014: never blocked by this rule. -/
theorem accounts_before_2016 :
    accountBlocked ⟨2015, 11, 2⟩ ⟨2016, 3, 1⟩ none = false ∧ accountBlocked ⟨2015, 11, 2⟩ ⟨2016, 3, 2⟩ none = true ∧ accountBlocked ⟨2014, 11, 3⟩ ⟨2026, 12, 29⟩ none = false := by decide

/-- When an account is opened, the bank asks for the holder's own declaration of tax residence (self-certification). What the bank knows of it. -/
inductive SelfCertification where
  | given
  /-- Refused, or simply not given. -/
  | missing
  /-- False, incomplete or inexact. `residenceWrong`: the residence was thereby wrongly identified. -/
  | wrong (residenceWrong : Bool)
  deriving DecidableEq, Repr

/-- What the holder pays. The duty is his own as well as the bank's. To refuse is no infringement of this provision, READING: it punishes false, incomplete or inexact data that were communicated; what follows from silence is the block of the account.
    [L:2003:58 art. da-22] «las personas que ostenten la titularidad o el control de las cuentas financieras estarán obligadas a identificar su residencia fiscal ante las instituciones financieras» «Constituye infracción tributaria comunicar a la institución financiera datos falsos, incompletos o inexactos» «cuando se derive de ello la incorrecta identificación de la residencia fiscal de las citadas personas.» «multa fija de 300 euros» -/
def SelfCertification.holderFine : SelfCertification → NatCents
  | .wrong true => euros 300
  | _ => 0

/-- Fine of the bank that did not identify the residence of so many persons. The missing return about the same accounts is punished instead, not besides.
    [L:2003:58 art. da-22] «siempre que tal incumplimiento no determine el incumplimiento de la obligación de suministro de información respecto de las citadas cuentas.» «multa fija de 200 euros por cada persona» -/
def bankIdentificationFine (persons : Nat) (returnMissingForThem : Bool) : NatCents := if returnMissingForThem then 0 else euros 200 * persons

/-- What the block stops. [L:2003:58 art. da-22] «no realice cargos, abonos, ni cualesquiera otras operaciones en la misma» Neither the bank nor the holder may go round it: also wages that come in and direct debits are stopped. The text ends the block with the declaration and does not order the bank to end the contract. -/
inductive AccountMovement where
  | credit | debit | anyOther
  deriving DecidableEq, Repr
def AccountMovement.stopped (_ : AccountMovement) (blocked : Bool) : Bool := blocked

/-- Last day on which the bank tells a person that the data on him will be reported and sent abroad. `firstYear`: the first year in which the account is reportable. It is told once, to natural persons.
    [L:2003:58 art. da-22] «deberá comunicar a cada persona física sujeta a comunicación de información, que la información sobre ella objeto de dicha obligación de comunicación será comunicada a la Administración tributaria y transferida al Estado miembro que corresponda» «Dicha comunicación debe realizarse antes del 31 de enero del año natural siguiente al primer año en que la cuenta sea una cuenta sujeta a comunicación de información.» Before the 31st: the 30th at the latest. -/
def tellHolderBy (firstYear : Int) : Date := inNextYear firstYear 1 30

/-- Whether the notice was in order. The information on data protection comes before the data go to the administration, in any case. A company has no right to this notice; and for reports to the United States only the paragraphs on the block and on the papers hold.
    [L:2003:58 art. da-22] «facilitará a la persona física con suficiente antelación toda la información que esta tenga derecho a recibir para que pueda ejercer su derecho a la protección de sus datos personales y, en cualquier caso, antes de que la información por ella recopilada sea suministrada a la Administración tributaria.» -/
def noticeInOrder (naturalPerson onlyUnitedStates : Bool) (firstYear : Int) (told dataProtectionTold reported : Date) : Bool :=
  !naturalPerson || onlyUnitedStates || (decide (told ≤ tellHolderBy firstYear) && decide (dataProtectionTold < reported))

/-- Last day on which the bank must have the declarations and proofs at hand. The data of a year are reported in the next one, and the papers wait until the end of the fifth year after that.
    [L:2003:58 art. da-22] «deberán estar a disposición de la Administración Tributaria hasta la finalización del quinto año siguiente a aquel en el que se deba suministrar la información respecto de las citadas cuentas.» -/
def keepProofUntil (yearOfReport : Int) : Date := ⟨yearOfReport + 5, 12, 31⟩

/-- Data that may be missing in the report on one person. -/
structure MissingData where
  /-- Account that existed when the rules began (*cuenta preexistente*). -/
  preexisting : Bool
  /-- The number or the date is not in the records and no other rule makes the bank collect it. -/
  notInRecords : Bool
  /-- The state of residence gives no such number. -/
  stateIssuesNoNumber : Bool
  deriving DecidableEq, Repr

/-- [RD:2015:1021 art. 5] «No será obligatorio comunicar el NIF ni la fecha de nacimiento en el caso de cuentas preexistentes si el NIF o la fecha de nacimiento no se encuentran en los registros» «No será obligatorio comunicar el NIF si el país o jurisdicción de residencia no lo expide.» -/
def MissingData.numberMayBeMissing (m : MissingData) : Bool := (m.preexisting && m.notInRecords) || m.stateIssuesNoNumber
def MissingData.birthDateMayBeMissing (m : MissingData) : Bool := m.preexisting && m.notInRecords

/-- The place of birth is reported only if both hold: a rule of the Union in force on 5 January 2015 makes or made the bank obtain and report it, and it can be found by electronic search.
[RD:2015:1021 art. 5] «No será obligatorio comunicar el lugar de nacimiento salvo que se cumplan los siguientes requisitos» «en virtud de cualquier instrumento jurídico de la Unión Europea que estuviera en vigor a 5 de enero de 2015.» «Esté disponible en los datos susceptibles de búsqueda electrónica que mantiene dicha institución.» -/
def birthPlaceMayBeMissing (dutyByUnionLaw searchable : Bool) : Bool := !(dutyByUnionLaw && searchable)

/-- The bank tries to get them until this day. [RD:2015:1021 art. 5] «a más tardar al final del segundo año natural siguiente al año en el que se hayan identificado cuentas preexistentes como cuentas sujetas a comunicación de información.» For the United States: [RD:2015:1021 art. da-3] «deberán obtener durante el año 2017 el NIF estadounidense» -/
def tryUntil (yearIdentified : Int) : Date := ⟨yearIdentified + 2, 12, 31⟩

/-- FINDING: for ninety days the account works in full without any declaration; and who never declares pays no fine under this provision, while who declares a wrong residence pays 300 euros. -/
theorem silence_is_only_blocked :
    accountBlocked ⟨2026, 10, 1⟩ ⟨2026, 12, 29⟩ none = false ∧ accountBlocked ⟨2026, 10, 1⟩ ⟨2026, 12, 31⟩ none = true ∧
    SelfCertification.missing.holderFine = 0 ∧ (SelfCertification.wrong true).holderFine = euros 300 := by decide

/-- FINDING: a bank that identified nobody and therefore reported nothing is punished for the return, not for the identification; so the fine of 200 euros a person is for a bank whose return was in spite of it complete. -/
theorem identification_fine_yields (n : Nat) : bankIdentificationFine n true = 0 ∧ bankIdentificationFine n false = euros 200 * n := ⟨rfl, rfl⟩

/-- Account first reportable for 2026: the holder is told by 30 January 2027, not on the 31st; the proof of that year is kept until the end of 2032. -/
theorem first_year_2026 :
    noticeInOrder true false 2026 ⟨2027, 1, 30⟩ ⟨2027, 1, 30⟩ ⟨2027, 5, 3⟩ = true ∧ noticeInOrder true false 2026 ⟨2027, 1, 31⟩ ⟨2027, 1, 30⟩ ⟨2027, 5, 3⟩ = false ∧
    keepProofUntil 2027 = ⟨2032, 12, 31⟩ := by decide

/-- Seller on a platform: after two reminders and sixty calendar days the platform closes the account or keeps back the money.
    [L:2003:58 art. da-25] «habiendo recibido dos recordatorios relativos a la solicitud inicial del operador y transcurrido un plazo de 60 días naturales desde la solicitud inicial, dicho operador
    cerrará la cuenta del “vendedor” e impedirá que vuelva a registrarse en la plataforma o bien le retendrá el pago de la “contraprestación” hasta que facilite la información» -/
def platformMustAct (requested today : Date) (reminders : Nat) (informed : Bool) : Bool :=
  !informed && decide (2 ≤ reminders) && decide (civilExpiry requested (.days 60) < today)

inductive DueDiligence where
  /-- The bank did not identify the residence of so many persons. -/
  | bank (persons : Nat)
  /-- The holder told the bank something false about his residence. -/
  | holder
  /-- The platform did not follow the rules for so many sellers. -/
  | platform (sellers : Nat)
  | seller
  deriving DecidableEq, Repr

/-- [L:2003:58 art. da-22] «multa fija de 200 euros por cada persona respecto de la que se hubiera producido el incumplimiento» «será sancionada con multa fija de 300 euros»
    [L:2003:58 art. da-25] «multa pecuniaria fija de 200 euros por cada “vendedor” respecto del que se incumplieron las obligaciones» «será grave y se sancionará con multa pecuniaria fija de 300 euros» -/
def DueDiligence.fine : DueDiligence → NatCents
  | .bank n | .platform n => euros 200 * n
  | .holder | .seller => euros 300

/-! ## Abuse, *conflicto en la aplicación de la norma* -/

/-- Punishable only if a substantially equal case had been published before the period for the return began; see `TaxPenalties.abusePunishable`.
    [L:2003:58 art. 206-bis] «exclusivamente cuando se acredite la existencia de igualdad sustancial entre el caso objeto de regularización y aquel o aquellos otros supuestos en los que se hubiera establecido
    criterio administrativo y éste hubiese sido hecho público para general conocimiento antes del inicio del plazo para la presentación de la correspondiente declaración o autoliquidación» -/
theorem new_abuse_unpunished (filingBegins : Date) : TaxPenalties.abusePunishable none filingBegins = false := rfl

end SpanishLaw.Tax.FinancialReporting
