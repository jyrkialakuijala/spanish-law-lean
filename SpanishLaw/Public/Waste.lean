import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money
import SpanishLaw.Core.OpenTexture

/-!
# Waste and contaminated land

Ley 7/2022. Its taxes, the extended responsibility of producers of goods and the plans of the administrations are outside; so are the municipal rules for household waste.

The act is basic State law, which the communities may tighten: [L:2022:7 art. df-11] «Esta Ley tiene el carácter de legislación básica de protección del medio ambiente, sin perjuicio de las facultades de las comunidades autónomas de establecer normas adicionales de protección». They also run the procedures and declare land contaminated.

COVERS L:2022:7 3, 8, 20-21, 25, 27, 30-31, 33, 35, 55-56, 64, 98-101, 104, 108-109, 113, 116, df-11
LEFT OUT L:2022:7 df-11: other titles of competence, articles that are not basic
LEFT OUT L:2022:7 3: animal remains, mining, radioactive and other waste under rules of its own
LEFT OUT L:2022:7 8: a different order for certain flows
LEFT OUT L:2022:7 20: exemptions by regulation, insurance, waste of ships
LEFT OUT L:2022:7 21: labels
LEFT OUT L:2022:7 25: duties of the municipalities, exceptions by regulation
LEFT OUT L:2022:7 27: burning of plants, permits of the communities
LEFT OUT L:2022:7 30: other rules for particular waste
LEFT OUT L:2022:7 31, 33: procedure
LEFT OUT L:2022:7 35: ships and companies already authorised
LEFT OUT L:2022:7 99: building on contaminated land, end of the declaration
LEFT OUT L:2022:7 100: urgent works, land of the public domain
LEFT OUT L:2022:7 108: most of the list
LEFT OUT L:2022:7 109: closure, disqualification, contracts with the public sector
LEFT OUT L:2022:7 116: environmental damage; see `Environment`
-/

namespace SpanishLaw.Public.Waste

open SpanishLaw.Core

/-- Order of treatment. [L:2022:7 art. 8] «Prevención, b) preparación para la reutilización, c) reciclado, d) otro tipo de valorización, incluida la valorización energética y e) eliminación.» -/
inductive Treatment where
  | prevention | reuse | recycling | otherRecovery | disposal
  deriving DecidableEq, Repr

def Treatment.rank : Treatment → Nat
  | .prevention => 0
  | .reuse => 1
  | .recycling => 2
  | .otherRecovery => 3
  | .disposal => 4

/-- What was collected apart may not be burnt or dumped. The rejects of reuse and recycling go to other recovery first, and are burnt or dumped only where that is best for the environment. `burnt`: the recovery is by burning, with or without energy. [L:2022:7 art. 25] «solo podrán destinarse a incineración o depósito en vertedero, si estos últimos destinos ofrecen el mejor resultado medioambiental» «Se prohíbe la incineración, con o sin valorización energética, y el depósito en vertedero de los residuos recogidos de forma separada para su preparación para la reutilización y para su reciclado» -/
def allowedAfterSeparateCollection (t : Treatment) (burnt rejectOfRecycling bestForEnvironment : Bool) : Bool :=
  decide (t.rank ≤ 2) || (t == .otherRecovery && !burnt) || (rejectOfRecycling && bestForEnvironment)

inductive Kind where
  | household | commercialNotHazardous | industrialNotHazardous | hazardous
  deriving DecidableEq, Repr

/-- To whom a holder may give his waste. [L:2022:7 art. 20] «Realizar el tratamiento de los residuos por sí mismo, siempre que disponga de la correspondiente autorización» «Encargar el tratamiento de sus residuos a un negociante registrado o a un gestor de residuos autorizado» «Entregar los residuos a una entidad pública o privada de recogida de residuos, incluidas las entidades de economía social, para su tratamiento, siempre que
    estén registradas» «Dichas obligaciones deberán acreditarse documentalmente.» -/
inductive Taker where
  | himself (authorised : Bool)
  | dealer (registered : Bool)
  | manager (authorised : Bool)
  | collector (registered : Bool)
  /-- Anyone else, also free of charge. -/
  | other
  deriving DecidableEq, Repr

def Taker.lawful : Taker → Bool
  | .himself a | .dealer a | .manager a | .collector a => a
  | .other => false

/-- When the producer is free of responsibility. For household waste: delivery as the ordinance says. Otherwise only when the complete treatment is documented; a clause or an invoice does not free him.
    [L:2022:7 art. 20] «como norma general no habrá exención de la responsabilidad de llevar a cabo una operación de tratamiento completo. La responsabilidad del productor inicial o poseedor del residuo concluirá cuando quede debidamente documentado el tratamiento completo» «La responsabilidad de los productores iniciales u otros poseedores de residuos domésticos y, en su caso, comerciales no peligrosos, concluirá cuando los hayan
    entregado en los términos previstos en las ordenanzas» -/
def producerFree (k : Kind) (deliveredByOrdinance completeTreatmentDocumented : Bool) : Bool :=
  match k with
  | .household | .commercialNotHazardous => deliveredByOrdinance || completeTreatmentDocumented
  | _ => completeTreatmentDocumented

/-- Paying a haulier to take hazardous waste away is not the end of the matter. -/
theorem delivery_alone_does_not_free (d : Bool) : producerFree .hazardous d false = false := by simp [producerFree]

/-- Recourse against the one who broke the contract. [L:2022:7 art. 104] «Los sujetos responsables podrán ejercer acciones de repetición cuando los costes en que hubieran incurrido deriven de los incumplimientos legales o contractuales de otras personas físicas o jurídicas.» -/
def recourse (extraCost : Nat) (breachByOther : Bool) : Nat := if breachByOther then extraCost else 0

/-- Longest storage on site in months; it must be shorter for waste that is not hazardous. Hazardous: six months more by leave of the authority.
    [L:2022:7 art. 21] «será inferior a dos años cuando se destinen a valorización y a un año cuando se destinen a eliminación. En el caso de los residuos peligrosos, en ambos supuestos, la duración máxima será de seis meses» «ampliándolo como máximo otros seis meses» «empezarán a computar desde que se inicie el depósito de residuos en el lugar de almacenamiento» -/
def storageMonths (hazardous forRecovery extended : Bool) : Nat := if hazardous then (if extended then 12 else 6) else if forRecovery then 24 else 12

/-- Whether storage is still lawful on a day. -/
def storageLawful (hazardous forRecovery extended : Bool) (start today : Date) : Bool :=
  let limit := civilExpiry start (.months (storageMonths hazardous forRecovery extended))
  if hazardous then decide (today ≤ limit) else decide (today < limit)

theorem hazardous_half_a_year : storageLawful true true false ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ = true ∧ storageLawful true true false ⟨2026, 1, 15⟩ ⟨2026, 7, 16⟩ = false ∧ storageLawful false false false ⟨2026, 1, 15⟩ ⟨2027, 1, 15⟩ = false := by decide

/-- No mixing of hazardous waste. [L:2022:7 art. 21] «No mezclar ni diluir los residuos peligrosos con otras categorías de residuos peligrosos ni con otros residuos, sustancias o materiales.» -/
def mixingAllowed (anyHazardous hampersRecovery : Bool) : Bool := !anyHazardous && !hampersRecovery

/-- Documents: every movement has an identification document; prior notice for disposal, for hazardous waste and for mixed household waste.
    [L:2022:7 art. 31] «Todo traslado de residuos deberá ir acompañado de un documento de identificación» «los traslados de residuos, peligrosos y no peligrosos, destinados a eliminación» «los traslados de residuos peligrosos, de residuos domésticos mezclados» -/
def priorNotice (hazardous mixedHousehold forDisposal : Bool) : Bool := forDisposal || hazardous || mixedHousehold

/-- Permits. [L:2022:7 art. 33] «deberán obtener autorización para realizar operaciones de recogida con carácter profesional y tratamiento de residuos» [L:2022:7 art. 35] «las entidades o empresas que transporten residuos con carácter profesional, los negociantes y los agentes» «industrias o actividades que generen residuos peligrosos» «que generen más de 1000 toneladas/año de residuos no peligrosos» -/
inductive Formality where
  | authorisation | notice | nothing
  deriving DecidableEq, Repr

inductive Activity where
  | professionalCollection | treatment | professionalTransport | dealerOrAgent
  | producer (hazardous : Bool) (tonnesNotHazardous : Nat)
  deriving DecidableEq, Repr

def Activity.formality : Activity → Formality
  | .professionalCollection | .treatment => .authorisation
  | .professionalTransport | .dealerOrAgent => .notice
  | .producer h t => if h || decide (1000 < t) then .notice else .nothing

/-- Records are kept at least five years by registered persons and by producers of more than ten tonnes a year. [L:2022:7 art. 64] «que generen más de 10 toneladas de residuos no peligrosos al año» «durante, al menos, cinco años» «No se exigirá el archivo cronológico a los productores cuando gestionen sus residuos a través de las entidades locales» -/
def recordDuty (registered producer : Bool) (tonnes : Nat) (throughMunicipality : Bool) : Bool :=
  (registered || (producer && decide (10 < tonnes))) && !(producer && throughMunicipality)

/-- A registered carrier keeps records also of what it moves for the municipality: the exemption is for producers. -/
theorem carrier_keeps_records : recordDuty true false 0 true = true ∧ recordDuty false true 20 true = false := by decide

/-- Building waste must be sorted from 1 July 2022, and demolition be selective from 1 January 2024.
    [L:2022:7 art. 30] «A partir del 1 de julio de 2022, los residuos de la construcción y demolición no peligrosos deberán ser clasificados en, al menos, las siguientes fracciones: madera, fracciones de minerales (hormigón, ladrillos, azulejos, cerámica y piedra), metales, vidrio, plástico y yeso.» «con carácter obligatorio a partir del 1 de enero de 2024» «deberán retirarse, prohibiendo su mezcla con otros residuos, y manejarse de manera segura las
    sustancias peligrosas, en particular, el amianto» -/
def selectiveDemolitionDuty (day : Date) : Bool := decide (⟨2024, 1, 1⟩ ≤ day)

/-- Single-use plastic cups and food boxes must be paid apart since 2023; certain products cannot be put on the market at all.
    [L:2022:7 art. 55] «a partir del 1 de enero de 2023, se deberá cobrar un precio por cada uno de los productos de plástico incluidos en la parte A del anexo IV que se entregue al consumidor» «En 2026, se ha de conseguir una reducción del 50 % en peso, con respecto a 2022.»
    [L:2022:7 art. 56] «Queda prohibida la introducción en el mercado de los siguientes productos» «Cualquier producto de plástico fabricado con plástico oxodegradable.» «Microesferas de plástico de menos de 5 milímetros añadidas intencionadamente.» -/
inductive Plastic where
  | annexPartA | annexPartB | oxoDegradable | addedMicrobeads | otherPlastic
  deriving DecidableEq, Repr

def Plastic.marketable : Plastic → Bool
  | .annexPartA | .otherPlastic => true
  | _ => false

def Plastic.freeOfChargeAllowed (p : Plastic) : Bool := p.marketable && p != .annexPartA

/-! ## Contaminated land -/

/-- What the seller of land must declare in the deed, whether there was such an activity or not. The same holds for the declaration of a new building.
    [L:2022:7 art. 98] «están obligadas, con motivo de la transmisión de cualquier derecho real sobre los mismos, a declarar en el título en el que se formalice la transmisión si se ha realizado o no en la finca transmitida alguna actividad potencialmente contaminante del suelo» «Dicha declaración será objeto de nota marginal en el Registro de la Propiedad.» -/
inductive Deal where
  | sale | mortgage | gift | usufruct | newBuilding | lease
  deriving DecidableEq, Repr

/-- Mortgage and usufruct create a right in rem, while the text speaks of the transfer of one: `none`. A lease is no such right. The act does not say what follows for the contract when the declaration is missing. -/
def Deal.declarationDue : Deal → Option Bool
  | .lease => some false
  | .mortgage | .usufruct => none
  | .sale | .gift | .newBuilding => some true

/-- The declaration is due also when nothing ever happened on the land: silence is not a "no". -/
def declarationComplete (deal : Deal) (statesActivityYesOrNo : Bool) : Option Bool :=
  if statesActivityYesOrNo then some true else deal.declarationDue.map (!·)

theorem silence_is_no_declaration : declarationComplete .sale false = some false := by decide

inductive Person where
  | polluter | owner | possessor
  deriving DecidableEq, Repr

/-- Order in which the authority calls on them. Several polluters answer jointly.
    [L:2022:7 art. 100] «los causantes de la contaminación, que cuando sean varios responderán de estas obligaciones de forma solidaria y, subsidiariamente, por este orden, los propietarios de los suelos contaminados y los poseedores de los mismos» «Los responsables subsidiarios podrán repercutir el coste de las actuaciones que hubieran llevado a cabo en la recuperación de un suelo declarado contaminado, al causante o causantes de la contaminación.» -/
def cleanedBy (polluterFoundAndAble ownerAble : Bool) : Person := if polluterFoundAndAble then .polluter else if ownerAble then .owner else .possessor

/-- Public domain under a concession: the possessor comes before the owner. [L:2022:7 art. 100] «En los supuestos de bienes de dominio público en régimen de concesión, responderán subsidiariamente en defecto del causante o causantes de la contaminación, por este orden, el poseedor y el propietario.» -/
def cleanedByUnderConcession (polluterFoundAndAble possessorAble : Bool) : Person := if polluterFoundAndAble then .polluter else if possessorAble then .possessor else .owner

/-- The act draws no line between an owner who knew and one who did not: the innocent buyer of polluted land answers if the polluter cannot be found, with recourse against him; against his seller he has the general actions of a buyer. -/
theorem innocent_owner_answers : cleanedBy false true = .owner := by decide

/-- The degree of cleaning: the use at the time of the pollution; more is for the promoter of the new use. [L:2022:7 art. 100] «no se le podrá exigir esta por encima de los niveles asociados al uso del suelo existente en el momento en el que se produjo la contaminación» «será el promotor del nuevo uso quien deba adoptar las medidas adicionales» -/
inductive CleaningCost where
  | toOldUse | extraForNewUse
  deriving DecidableEq, Repr

def CleaningCost.onPolluter : CleaningCost → Bool
  | .toOldUse => true
  | .extraForNewUse => false

/-- The longest time, in years, the authority sets as a rule for the cleaning; it can set less, and more only for technical reasons; agreements between those obliged need the leave of the community. (There are also agreements with the administration itself.)
    [L:2022:7 art. 99] «con carácter general no superará los tres años, salvo que por razones técnicas asociadas al proceso de descontaminación se requiera de un plazo mayor» «La declaración de suelo contaminado será objeto de nota marginal en el Registro de la Propiedad»
    [L:2022:7 art. 101] «mediante acuerdos suscritos entre los obligados a realizar dichas operaciones y autorizados por las comunidades autónomas» «serán sufragados por el obligado» -/
def cleaningYears (technicalNeed : Option Nat) : Nat := max 3 (technicalNeed.getD 3)

def cleaningAgreementEffective (amongObliged authorisedByCommunity : Bool) : Bool := amongObliged && authorisedByCommunity

/-! ## Fines -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Lowest and highest fine in cents, before the benefit is counted.
    [L:2022:7 art. 109] «Multa desde 100.001 euros hasta 3.500.000 euros, excepto si se trata de residuos peligrosos o suelos contaminados, en cuyo caso la multa será desde 600.001 euros hasta 3.500.000 euros.» «Multa desde 2.001 euros hasta 100.000 euros excepto si se trata de residuos peligrosos o suelos contaminados, en cuyo caso la multa será desde 20.001 euros hasta 600.000 euros.» «hasta 2.000 euros. Si se trata de residuos peligrosos o suelos
    contaminados esta será de hasta 20.000 euros» -/
def fineRange (g : Gravity) (hazardousOrLand : Bool) : Nat × Nat :=
  match g, hazardousOrLand with
  | .minor, false => (0, 200000)
  | .minor, true => (0, 2000000)
  | .serious, false => (200100, 10000000)
  | .serious, true => (2000100, 60000000)
  | .verySerious, false => (10000100, 350000000)
  | .verySerious, true => (60000100, 350000000)

/-- The ceiling of the fine once the benefit is counted: a fine below the benefit is raised, at most to twice the benefit. How far within that is for the authority. [L:2022:7 art. 109] «Cuando la cuantía de la multa resultare inferior al beneficio obtenido por la comisión de la infracción, la sanción será aumentada, como máximo, hasta el doble del importe del beneficio obtenido por el infractor, aunque ello suponga superar las sanciones máximas» -/
def ceilingWithBenefit (fine benefit : Nat) : Nat := if fine < benefit then 2 * benefit else fine

/-- The ceiling always reaches the benefit; that the fine itself does, the act does not promise. -/
theorem ceiling_reaches_benefit (f b : Nat) : b ≤ ceilingWithBenefit f b := by unfold ceilingWithBenefit; split <;> omega

/-- Dumping of waste. Danger to health or damage has to be grave to change the class, or the place protected. `trifling`: so small that the class does not fit; then the authority goes to a lower one, which the act does not fix: `none`. Household waste left against the ordinance is a minor matter: [L:2022:7 art. 108] «cuando, por su escasa cuantía o entidad, no merezcan la calificación de muy graves o graves» «cuando se haya producido en espacios protegidos» «La entrega de los residuos domésticos y comerciales no peligrosos contraviniendo lo establecido en las ordenanzas de las entidades locales»
    [L:2022:7 art. 108] «El abandono, incluido el de la basura dispersa (“littering”), el vertido y la gestión incontrolada de cualquier tipo de residuos no peligrosos sin que se haya puesto en peligro grave la salud de las personas» «La entrega, venta o cesión de residuos no peligrosos a personas físicas o jurídicas distintas de las señaladas en esta ley» -/
def dumping (hazardous protectedArea : Bool) (graveDangerOrDamage trifling : Finding) : Option Gravity :=
  if trifling != .denied then none
  else if hazardous || protectedArea then some .verySerious
  else graveDangerOrDamage.decide .verySerious .serious

theorem oil_drum_and_rubble : dumping true false .unassessed .denied = some .verySerious ∧ dumping false false .denied .denied = some .serious := by decide

/-- [L:2022:7 art. 113] «Las infracciones leves prescribirán al año, las graves a los tres años y las muy graves a los cinco años.» «En el caso de que los hechos o actividades constitutivos de infracción fueran desconocidos por carecer de signos externos, dicho plazo se computará desde que estos se manifiesten.» [L:2022:7 art. 116] «quedará obligado a la reposición de la situación alterada por el mismo a su estado originario, así como a la indemnización de los daños y perjuicios causados» -/
def Gravity.limitationYears : Gravity → Nat
  | .minor => 1
  | .serious => 3
  | .verySerious => 5

end SpanishLaw.Public.Waste
