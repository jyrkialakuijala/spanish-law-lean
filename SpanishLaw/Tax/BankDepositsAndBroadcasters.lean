import SpanishLaw.Core.Time
import SpanishLaw.Core.Money

/-!
# Tax on bank deposits, and the contribution of television and video platforms to the public broadcaster

*Impuesto sobre los Depósitos en las Entidades de Crédito* (Ley 16/2012, article 19) and the yearly contribution of Ley 8/2009 to RTVE. What RTVE may advertise is in `Business.AudiovisualAdvertising`.

COVERS L:2012:16 19
COVERS L:2009:8 2, 4, 6, da-4, da-6
LEFT OUT L:2012:16 19: regional taxes of before December 2012 and their compensation; tax agreements with the Basque Country and Navarre
LEFT OUT L:2009:8 2: other income of the broadcaster
LEFT OUT L:2009:8 6: register, census, collection
LEFT OUT L:2009:8 da-4: deferral of payment for reasons of competition
-/

namespace SpanishLaw.Tax.BankDepositsAndBroadcasters

open SpanishLaw.Core

/-! ## Deposits -/

inductive Institution where
  | spanishBank
  /-- Branch in Spain of a foreign bank. -/
  | branchOfForeignBank
  /-- Bank of Spain, European Central Bank, European Investment Bank, *Instituto de Crédito Oficial*. -/
  | publicBankNamed
  /-- Not a credit institution. -/
  | other
  deriving DecidableEq, Repr
/-- [L:2012:16 art. 19] «Las sucursales en territorio español de entidades de crédito extranjeras.» «Estarán exentos del impuesto: 1. El Banco de España y las autoridades de regulación monetaria. 2. El Banco Europeo de Inversiones. 3. El Banco Central Europeo. 4. El Instituto de Crédito Oficial.» The deposits taxed are those that must be given back, «a excepción de los fondos mantenidos en sucursales fuera del
    territorio español» -/
def Institution.taxed : Institution → Bool
  | .spanishBank | .branchOfForeignBank => true | _ => false

/-- Base: the sum of the balances at the end of the twelve months, less adjustments of value, over twelve. Months before the bank began are in the list as zero; that is the reading of "with independence of the length of the tax period".
    [L:2012:16 art. 19] «el importe resultante de promediar aritméticamente el saldo final de cada uno de los meses del año natural, con independencia de la duración del periodo impositivo, correspondiente a la partida 4 «Depósitos de la clientela»» «el saldo final se minorará en las cuantías de los «Ajustes por valoración»» -/
def depositBase (monthEnds : List NatCents) : NatCents := monthEnds.sum / 12

/-- 0.03 per cent. [L:2012:16 art. 19] «La cuota íntegra será el resultado de aplicar a la base imponible el tipo de gravamen del 0,03 por ciento.» The yearly budget act may change it. -/
def depositTax (base : NatCents) : NatCents := applyBpsFloor base 3

/-- Payment on account: half of the rate on the base of the year before. [L:2012:16 art. 19] «por importe del 50 por ciento de la cuantía resultante de aplicar el tipo de gravamen a la base imponible del periodo impositivo anterior» -/
def depositOnAccount (baseBefore : NatCents) : NatCents := depositTax baseBefore / 2

/-- Last days, both in July: the payment on account in the year itself, the final return in the next. [L:2012:16 art. 19] «en el mes de julio del año siguiente al del periodo impositivo» «No obstante lo anterior, el pago a cuenta correspondiente al periodo impositivo de 2014 se presentará en el mes de diciembre de 2014» -/
def onAccountBy (year : Int) : Date := if year = 2014 then ⟨2014, 12, 31⟩ else ⟨year, 7, 31⟩
def finalReturnBy (year : Int) : Date := ⟨year + 1, 7, 31⟩

/-- Final amount; below zero the bank has paid too much. [L:2012:16 art. 19] «La cuota diferencial se obtendrá como resultado de deducir de la cuota íntegra, en su caso, el pago a cuenta realizado.» -/
def depositFinal (base baseBefore : NatCents) : Int := (depositTax base : Int) - depositOnAccount baseBefore

/-- Steady deposits of a thousand million euros: 300 000 a year, half in July and half in the July after. -/
theorem steady_bank : depositTax (euros 1000000000) = euros 300000 ∧ depositOnAccount (euros 1000000000) = euros 150000 ∧ depositFinal (euros 1000000000) (euros 1000000000) = 15000000 := by decide

/-- FINDING: a bank that opens in December with 1 200 million pays for a twelfth of them; one that takes them over in December from a bank that ends pays, if the takeover has accounting effect on 1 January, for the whole year. (Rests on the reading of the empty months as zero.)
    [L:2012:16 art. 19] «en el caso de que la transmisión de los depósitos se hubiera acordado con efectos contables a 1 de enero del año de la operación, estos depósitos solo deberán ser tenidos en consideración a efectos de este impuesto por el adquirente» «No obstante, en el período impositivo en que se produzca el inicio de la actividad en territorio español, el mismo comprenderá desde la fecha de comienzo» -/
theorem new_bank_in_december :
    depositTax (depositBase (List.replicate 11 0 ++ [euros 1200000000])) = euros 30000 ∧ depositTax (depositBase (List.replicate 12 (euros 1200000000))) = euros 360000 := by decide

/-! ## Contribution of television and video platforms -/

inductive Service where
  /-- Scheduled television free of charge. -/
  | openTelevision
  /-- Scheduled television for subscribers. -/
  | payTelevision
  | onDemand
  | videoSharingPlatform
  deriving DecidableEq, Repr

structure Provider where
  /-- Television: national, or wider than one region. Platform for sharing videos: entered in the State register. Or established in another member state with services aimed at Spain; then only the income from these counts. -/
  nationalOrAimedAtSpain : Bool
  /-- Meets the conditions for the accounting plan of small and medium-sized firms. -/
  smallFirmAccounts : Bool
  deriving DecidableEq, Repr
/-- [L:2009:8 art. 6] «de ámbito estatal o superior al de una Comunidad Autónoma» «que, estando establecidos en otro Estado miembro de la Unión Europea, ofrezcan servicios específicamente dirigidos al territorio nacional» «Estarán exentos del pago de la aportación prevista en el apartado 1 los obligados cuando reúnan las condiciones para aplicar el Plan General de Contabilidad Pequeñas y Medianas
    Empresas» -/
def Provider.pays (p : Provider) : Bool := p.nationalOrAimedAtSpain && !p.smallFirmAccounts

inductive Income where
  | advertisingOnTheService | subscriptions | decoders
  /-- Yield of works financed in advance under the act on audiovisual communication. -/
  | worksFinanced
  | advertisingInOtherMedia | saleOfRights | financial | extraordinary | saleOfFixedAssets
  /-- Taxed by the tax on certain digital services. -/
  | taxedAsDigitalService
  deriving DecidableEq, Repr
/-- [L:2009:8 art. 6] «Se computarán como ingresos brutos de explotación los obtenidos por: a) Comunicaciones comerciales audiovisuales» «Cuotas de inscripción, suscripción, prepago o pago por visión directa satisfechos por usuarios finales.» «No se computarán a efectos del cálculo de la aportación» «que, a su vez, estén sujetos y gravados por el Impuesto sobre Determinados Servicios Digitales» «Ingresos
    financieros.» «Enajenación del inmovilizado.» -/
def Income.counts : Income → Bool
  | .advertisingOnTheService | .subscriptions | .decoders | .worksFinanced => true
  | _ => false

/-- Rate in basis points. [L:2009:8 art. 6] «se fija en el 1,5 por ciento de los ingresos brutos de explotación facturados en el año correspondiente para los prestadores del servicio de comunicación audiovisual televisivo lineal de acceso condicional, para los prestadores del servicio de comunicación audiovisual a petición y para los prestadores del servicio de intercambio de vídeos a través de plataforma»
    «se fija en el 3 por ciento de los ingresos brutos de explotación facturados en el año correspondiente para los prestadores del servicio de comunicación audiovisual televisivo lineal en abierto» -/
def Service.rate : Service → BasisPoints
  | .openTelevision => 300 | _ => 150

def countedIncome (l : List (Income × NatCents)) : NatCents := ((l.filter fun x => x.1.counts).map (·.2)).sum

/-- Contribution of a year on the counted income of each service, less 15 per cent of what was invested in coproductions with RTVE.
    [L:2009:8 art. 6] «se aplicará el 3 por ciento sobre la parte de los ingresos brutos procedentes de los servicios de comunicación audiovisual televisivos lineales en abierto, y el 1,5 por ciento sobre los ingresos brutos procedentes de los servicios de comunicación audiovisual televisivos lineales de acceso condicional o de los servicios de comunicación audiovisual a petición» «Podrá practicarse una
    deducción del 15 por ciento de los importes invertidos por el prestador obligado al pago de la aportación en coproducciones junto a la Corporación RTVE» Reading adopted: the deduction cannot make the contribution negative. -/
def gross (l : List (Service × NatCents)) : NatCents := (l.map fun x => applyBpsFloor x.2 x.1.rate).sum
def contribution (p : Provider) (l : List (Service × NatCents)) (coproductions : NatCents) : NatCents := if p.pays then gross l - applyBpsFloor coproductions 1500 else 0

/-- A channel with 200 million of advertising on open television and 100 million of subscriptions on demand. -/
theorem mixed_channel : contribution ⟨true, false⟩ [(.openTelevision, euros 200000000), (.onDemand, euros 100000000)] (euros 10000000) = euros 6000000 := by decide

/-- Ceiling, in cents, by the planned income of RTVE: 20 per cent for pay, on-demand and video platforms, 15 for open television.
    [L:2009:8 art. 6] «Esta aportación no podrá superar el 20 por ciento del total de ingresos previstos para cada año en la Corporación RTVE.» «Esta aportación no podrá superar el 15 por ciento del total de ingresos previstos para año en la Corporación RTVE.» -/
def ceiling (s : Service) (plannedIncomeOfRTVE : NatCents) : NatCents := applyBpsFloor plannedIncomeOfRTVE (match s with | .openTelevision => 1500 | _ => 2000)

/-- FINDING: "this contribution" may not exceed a share of the income of RTVE, but the text does not say whether the contribution of one payer or that of the whole group is meant, nor how to cut the parts if the group exceeds it. For three open channels that pay 60 million each and a plan of 1 000 million the readings part: 60 is under 150, 180 is not. -/
theorem ceiling_open : euros 60000000 ≤ ceiling .openTelevision (euros 1000000000) ∧ ¬ (3 * euros 60000000 ≤ ceiling .openTelevision (euros 1000000000)) := by decide

/-- Paid on account in April, July and October: a quarter each of the rate on the income of the year before. It falls due on 31 December, or when the provider loses the right to act.
    [L:2009:8 art. da-6] «En los meses de abril, julio y octubre, los obligados al pago de la aportación deberán efectuar un pago a cuenta» «se fija en el veinticinco por ciento del resultado de aplicar el porcentaje establecido en el artículo 6 de la presente ley a los ingresos brutos de explotación facturados en el año anterior» «la forma de compensación en ejercicios posteriores del remanente»
    [L:2009:8 art. 6] «se devengará el 31 de diciembre de cada año» -/
def onAccountOfMonth (month : Nat) (grossOfYearBefore : NatCents) : NatCents := if month = 4 ∨ month = 7 ∨ month = 10 then grossOfYearBefore / 4 else 0
def remainder (due grossOfYearBefore : NatCents) : Int := (due : Int) - 3 * (grossOfYearBefore / 4)

theorem three_quarters_in_advance (g : NatCents) : ((List.range 13).map fun m => onAccountOfMonth m g).sum = 3 * (g / 4) := by
  simp only [List.range, List.range.loop, List.map, onAccountOfMonth]
  dsimp only [NatCents] at *
  simp; omega

/-- FINDING: the payments on account leave the deduction for coproductions out of account, so who invests much with RTVE pays first and gets the excess back only in later years. -/
theorem coproducer_overpays : remainder (contribution ⟨true, false⟩ [(.openTelevision, euros 100000000)] (euros 10000000)) (gross [(.openTelevision, euros 100000000)]) = -75000000 := by decide

/-- Share of RTVE in the fee for the radio spectrum while no budget act says otherwise. [L:2009:8 art. 4] «Mientras las leyes de Presupuestos Generales del Estado no establezcan un porcentaje o importe diferente» «el importe anual queda fijado en 480 millones de euros»
    The operators of telecommunications, who paid until 2022, are no longer in the list of its income. [L:2009:8 art. 2] «La aportación que deben realizar los prestadores del servicio de comunicación audiovisual televisivo de ámbito geográfico estatal o superior al de una Comunidad Autónoma» -/
def spectrumShare (byBudgetAct : Option NatCents) : NatCents := byBudgetAct.getD (euros 480000000)

end SpanishLaw.Tax.BankDepositsAndBroadcasters
