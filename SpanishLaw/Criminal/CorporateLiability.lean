import SpanishLaw.Core.OpenTexture
import SpanishLaw.Core.Money
import SpanishLaw.Criminal.Punishment

/-!
# Criminal liability of legal persons

Who commits an offence for the company, what a compliance model must contain, for which offences a company answers at all, and with which penalties.

COVERS LO:1995:10 31-bis, 31-ter, 31-quater, 31-quinquies, 66-bis, 129
LEFT OUT LO:1995:10 31-ter: the balance between the fines of company and individual is an assessment
LEFT OUT LO:1995:10 33: only the penalties of legal persons in paragraph 7; the rest is in Criminal/Punishment
LEFT OUT LO:1995:10 66-bis: the three criteria of the first rule are weighed by the court
LEFT OUT LO:1995:10 130: only paragraph 2 here; the rest is in Criminal/Extinction
LEFT OUT LO:1995:10 156-bis, 173, 177-bis, 184, 197-quinquies, 264-quater, 288, 319, 348, 386: only their paragraph on legal persons; the offences are in other modules
LEFT OUT LO:1995:12 3: only the fine of legal persons, not the exclusion from public aid of one to three years nor the suspension or closure that go with it
-/

namespace SpanishLaw.Criminal.CorporateLiability

open SpanishLaw.Core SpanishLaw.Criminal.Punishment

/-! ## Which entities -/

/-- [LO:1995:10 art. 31-quinquies] «no serán aplicables al Estado, a las Administraciones públicas territoriales e institucionales, a los Organismos Reguladores, las Agencias y Entidades públicas Empresariales, a las
    organizaciones internacionales de derecho público, ni a aquellas otras que ejerzan potestades públicas de soberanía o administrativas. 2. En el caso de las Sociedades mercantiles públicas que ejecuten políticas públicas o presten
    servicios de interés económico general, solamente les podrán ser impuestas las penas previstas en las letras a) y g)» -/
inductive Entity where
  | legalPerson
  | stateOrPublicBody
  | publicCompany (createdToEvade : Finding)
  /-- Without legal personality: art. 129 instead. -/
  | withoutPersonality
  deriving DecidableEq, Repr

/-- The penalties of a legal person. [LO:1995:10 art. 33] «Multa por cuotas o proporcional. b) Disolución de la persona jurídica.» «Suspensión de sus actividades por un plazo que no podrá exceder de cinco años. d) Clausura de sus locales
    y establecimientos por un plazo que no podrá exceder de cinco años. e) Prohibición de realizar en el futuro las actividades en cuyo ejercicio se haya cometido, favorecido o encubierto el delito.» «Inhabilitación para obtener subvenciones y ayudas
    públicas, para contratar con el sector público y para gozar de beneficios e incentivos fiscales o de la Seguridad Social, por un plazo que no podrá exceder de quince años. g) Intervención judicial» -/
inductive CorporatePenalty where
  | fine | dissolution | suspension | closure | prohibitionOfActivity | exclusionFromPublicFunds | judicialAdministration
  deriving DecidableEq, Repr

/-- [LO:1995:10 art. 31-quinquies] «Esta limitación no será aplicable cuando el juez o tribunal aprecie que se trata de una forma jurídica creada por sus promotores, fundadores, administradores o representantes con el propósito de eludir una eventual
    responsabilidad penal.»
    [LO:1995:10 art. 129] «consecuencias accesorias a la pena que corresponda al autor del delito, con el contenido previsto en las letras c) a g) del apartado 7 del artículo 33» -/
def penaltyOpen (e : Entity) (p : CorporatePenalty) : Bool :=
  match e with
  | .legalPerson => true
  | .stateOrPublicBody => false
  | .publicCompany evade => evade.isEstablished || p == .fine || p == .judicialAdministration
  | .withoutPersonality => p != .fine && p != .dissolution

/-- An association without legal personality is never fined, while the company beside it can be. -/
theorem fine_needs_personality : penaltyOpen .withoutPersonality .fine = false ∧ penaltyOpen .legalPerson .fine = true := by decide

/-! ## Who commits the offence -/

/-- [LO:1995:10 art. 31-bis] «De los delitos cometidos en nombre o por cuenta de las mismas, y en su beneficio directo o indirecto, por sus representantes legales o por aquellos que actuando individualmente o como integrantes de un órgano de la persona
    jurídica, están autorizados para tomar decisiones en nombre de la persona jurídica u ostentan facultades de organización y control dentro de la misma. b) De los delitos cometidos, en el ejercicio de actividades sociales y por cuenta y en
    beneficio directo o indirecto de las mismas, por quienes, estando sometidos a la autoridad de las personas físicas mencionadas en el párrafo anterior, han podido realizar los hechos por haberse incumplido gravemente por aquéllos los
    deberes de supervisión, vigilancia y control de su actividad atendidas las concretas circunstancias del caso.» -/
inductive Perpetrator where
  | director
  | subordinate (inCorporateActivity : Bool) (graveLackOfSupervision : Finding)
  | outsider
  deriving DecidableEq, Repr

structure Event where
  perpetrator : Perpetrator
  onBehalfOfCompany : Bool
  directOrIndirectBenefit : Finding
  deriving DecidableEq, Repr

/-- Whether the act is attributed to the company, before the exemption by a model is considered. -/
def Event.attributed (e : Event) : Prop :=
  e.onBehalfOfCompany = true ∧ e.directOrIndirectBenefit.isEstablished = true ∧
  match e.perpetrator with
  | .director => True
  | .subordinate act grave => act = true ∧ grave.isEstablished = true
  | .outsider => False
instance (e : Event) : Decidable e.attributed := by
  unfold Event.attributed; cases e.perpetrator <;> infer_instance

/-- An offence against the company, without benefit for it, never makes the company liable. -/
theorem no_benefit_no_liability (e : Event) (h : e.directOrIndirectBenefit = .denied) : ¬ e.attributed := by
  intro k; have := k.2.1; simp_all [Finding.isEstablished]

/-- The individual need not be found, and his death or excuse does not help the company.
    [LO:1995:10 art. 31-ter] «aun cuando la concreta persona física responsable no haya sido individualizada o no haya sido posible dirigir el procedimiento contra ella» «no excluirá ni modificará la responsabilidad penal de las personas jurídicas, sin
    perjuicio de lo que se dispone en el artículo siguiente» So these facts are read and change nothing. -/
def liableWithout (e : Event) (_identified _alive _culpable : Bool) : Prop := e.attributed

/-! ## The compliance model -/

/-- The six requirements of a model.
    [LO:1995:10 art. 31-bis] «Identificarán las actividades en cuyo ámbito puedan ser cometidos los delitos que deben ser prevenidos. 2.º Establecerán los protocolos o procedimientos que concreten el proceso de formación de la voluntad de la persona jurídica, de
    adopción de decisiones y de ejecución de las mismas con relación a aquéllos. 3.º Dispondrán de modelos de gestión de los recursos financieros adecuados para impedir la comisión de los delitos que deben ser prevenidos. 4.º Impondrán la obligación de
    informar de posibles riesgos e incumplimientos al organismo encargado de vigilar el funcionamiento y observancia del modelo de prevención. 5.º Establecerán un sistema disciplinario que sancione adecuadamente el incumplimiento de las medidas que
    establezca el modelo. 6.º Realizarán una verificación periódica del modelo y de su eventual modificación cuando se pongan de manifiesto infracciones relevantes de sus disposiciones, o cuando se produzcan cambios en la organización» -/
structure Model where
  riskActivitiesIdentified : Bool
  decisionProtocols : Bool
  financialControls : Bool
  dutyToReport : Bool
  disciplinarySystem : Bool
  periodicReview : Bool
  deriving DecidableEq, Repr

def Model.complete (m : Model) : Prop :=
  m.riskActivitiesIdentified = true ∧ m.decisionProtocols = true ∧ m.financialControls = true ∧ m.dutyToReport = true ∧ m.disciplinarySystem = true ∧ m.periodicReview = true
instance (m : Model) : Decidable m.complete := inferInstanceAs (Decidable (_ ∧ _))

/-- Who watches the model. [LO:1995:10 art. 31-bis] «un órgano de la persona jurídica con poderes autónomos de iniciativa y de control o que tenga encomendada legalmente la función de supervisar la eficacia de los controles internos» «En las personas
    jurídicas de pequeñas dimensiones, las funciones de supervisión a que se refiere la condición 2.ª del apartado 2 podrán ser asumidas directamente por el órgano de administración. A estos efectos, son personas jurídicas de pequeñas dimensiones
    aquéllas que, según la legislación aplicable, estén autorizadas a presentar cuenta de pérdidas y ganancias abreviada.» -/
inductive Supervisor where | autonomousBody | bodyChargedByLaw | administrators | nobody
  deriving DecidableEq, Repr

def supervisorSuffices (s : Supervisor) (abbreviatedProfitAndLoss : Bool) : Bool :=
  match s with
  | .autonomousBody | .bodyChargedByLaw => true
  | .administrators => abbreviatedProfitAndLoss
  | .nobody => false

/-- What the company can show about its model. -/
structure Defence where
  model : Model
  adopted : Date
  suitable : Finding
  effectivelyExecuted : Finding
  supervisor : Supervisor
  abbreviatedProfitAndLoss : Bool
  fraudulentlyEvaded : Finding
  noFailureOfSupervisor : Finding
  deriving DecidableEq, Repr

/-- Full exemption. [LO:1995:10 art. 31-bis] «el órgano de administración ha adoptado y ejecutado con eficacia, antes de la comisión del delito, modelos de organización y gestión que incluyen las medidas de vigilancia y control idóneas» «los autores
    individuales han cometido el delito eludiendo fraudulentamente los modelos de organización y de prevención y 4.ª no se ha producido una omisión o un ejercicio insuficiente de sus funciones de supervisión, vigilancia y control» For subordinates only the
    model counts: «quedará exenta de responsabilidad si, antes de la comisión del delito, ha adoptado y ejecutado eficazmente un modelo de organización y gestión que resulte adecuado» -/
def Defence.exempts (d : Defence) (p : Perpetrator) (offence : Date) : Prop :=
  d.model.complete ∧ d.adopted < offence ∧ d.suitable.isEstablished = true ∧ d.effectivelyExecuted.isEstablished = true ∧
  (p = .director → supervisorSuffices d.supervisor d.abbreviatedProfitAndLoss = true ∧ d.fraudulentlyEvaded.isEstablished = true
    ∧ d.noFailureOfSupervisor.isEstablished = true)
instance (d : Defence) (p : Perpetrator) (o : Date) : Decidable (d.exempts p o) := inferInstanceAs (Decidable (_ ∧ _))

/-- A model that excuses the company for its directors excuses it for everybody; not the other way round. -/
theorem director_defence_is_harder (d : Defence) (o : Date) (p : Perpetrator) (h : d.exempts .director o) : d.exempts p o :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2 rfl⟩

/-- A model adopted on the day of the offence or later never exempts, whatever its quality; it can still mitigate under art. 31 quater. -/
theorem late_model_never_exempts (d : Defence) (p : Perpetrator) (o : Date) (h : o ≤ d.adopted) : ¬ d.exempts p o := by
  intro k
  have a : d.adopted.toEpochDays < o.toEpochDays := k.2.1
  have b : o.toEpochDays ≤ d.adopted.toEpochDays := h
  omega

/-- A small company may let its administrators supervise; the same arrangement in a larger one costs the exemption for the offences of directors. -/
theorem administrators_supervise_only_small (d : Defence) (o : Date) (h : d.supervisor = .administrators) (big : d.abbreviatedProfitAndLoss = false) :
    ¬ d.exempts .director o := by
  intro k; have := (k.2.2.2.2 rfl).1; simp [supervisorSuffices, h, big] at this

/-! ## Mitigation -/

/-- [LO:1995:10 art. 31-quater] «Sólo podrán considerarse circunstancias atenuantes de la responsabilidad penal de las personas jurídicas haber realizado, con posterioridad a la comisión del delito y a través de sus representantes legales, las siguientes
    actividades: a) Haber procedido, antes de conocer que el procedimiento judicial se dirige contra ella, a confesar la infracción a las autoridades. b) Haber colaborado en la investigación del hecho aportando pruebas, en cualquier momento del proceso, que
    fueran nuevas y decisivas» «Haber procedido en cualquier momento del procedimiento y con anterioridad al juicio oral a reparar o disminuir el daño causado por el delito. d) Haber establecido, antes del comienzo del juicio oral, medidas eficaces para
    prevenir y descubrir los delitos que en el futuro pudieran cometerse» -/
inductive CorporateMitigation where
  | confession (on knewOfProceedings : Date)
  | newDecisiveEvidence (f : Finding)
  | repair (on trial : Date)
  | preventiveMeasures (on trial : Date) (effective : Finding)
  /-- [LO:1995:10 art. 31-bis] «En los casos en los que las anteriores circunstancias solamente puedan ser objeto de acreditación parcial, esta circunstancia será valorada a los efectos de atenuación de la pena.» -/
  | partialModel (f : Finding)
  deriving DecidableEq, Repr

def CorporateMitigation.counts : CorporateMitigation → Prop
  | .confession on knew => on < knew
  | .newDecisiveEvidence f | .partialModel f => f.isEstablished = true
  | .repair on trial => on < trial
  | .preventiveMeasures on trial f => on < trial ∧ f.isEstablished = true
instance (m : CorporateMitigation) : Decidable m.counts := by unfold CorporateMitigation.counts; split <;> infer_instance

/-- Whether art. 31 quater names it. -/
def CorporateMitigation.inClosedList : CorporateMitigation → Bool | .partialModel _ => false | _ => true

/-- FINDING: art. 31 quater says that only its four acts after the offence can mitigate, and art. 31 bis.2 gives a fifth, the model proved in part, which lies before the offence. -/
theorem closed_list_is_not_closed : ∃ m : CorporateMitigation, m.counts ∧ m.inClosedList = false := ⟨.partialModel .established, by decide, rfl⟩

/-! ## For which offences -/

/-- Offences for which the Criminal Code makes legal persons liable, by the provision that says so. -/
inductive CorporateOffence where
  | organTrafficking | degradingTreatment | humanTrafficking | sexualHarassment | sexualExploitation | privacyAndComputerIntrusion
  | fraud | frustrationOfEnforcement | punishableInsolvency | computerDamage | intellectualAndIndustrialProperty
  | tradeSecretsMarketAndBusinessBribery | moneyLaundering | partyFunding | publicFinanceAndSocialSecurity | smugglingOfPersons
  | townPlanning | environment | animals | ionisingRadiation | explosives | publicHealthProducts | drugs | counterfeitMoney | paymentInstruments
  | bribery | tradingInInfluence | embezzlement | hatred | terrorism | contraband
  deriving DecidableEq, Repr

/-- Offences common in business for which no provision makes the company itself liable. -/
inductive NotCorporate where
  | misappropriation | unfairManagement | falseAccounts | abusiveResolutions | bidRigging | documentForgery | workersRights | receivingStolenGoods
  | negligentHomicideOrInjury | coercionOrThreats | revealingProfessionalSecrets
  deriving DecidableEq, Repr

/-- What a proportional fine is counted from. -/
inductive Basis where | benefit | amountDefrauded | damage | value
  deriving DecidableEq, Repr

/-- The fine of a legal person: by days, by whole multiples `lo` to `hi` of a sum, or whichever of the two is higher. -/
inductive CorporateFine where
  | days (r : Range)
  | multiple (b : Basis) (lo hi : Nat)
  | higherOf (r : Range) (b : Basis) (lo hi : Nat)
  deriving DecidableEq, Repr

private def three (p : Nat) (a b c : CorporateFine) : CorporateFine := if years 5 < p then a else if years 2 < p then b else c
private def y (a b : Nat) : Range := .ofYears a b
private def m (a b : Nat) : Range := .ofMonths a b

/-- The fine, from the longest prison `p` that the law threatens to the natural person. `none`: the provision names no fine for that case.
    [LO:1995:10 art. 156-bis, 177-bis] «se le impondrá la pena de multa del triple al quíntuple del beneficio obtenido»
    [LO:1995:10 art. 173, 184, 197-quinquies, 430] «se le impondrá la pena de multa de seis meses a dos años»
    [LO:1995:10 art. 189-ter] «Multa del triple al quíntuple del beneficio obtenido, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años. b) Multa del doble al cuádruple del beneficio obtenido, si el delito cometido por
    la persona física tiene prevista una pena de prisión de más de dos años no incluida en el anterior inciso. c) Multa del doble al triple del beneficio obtenido, en el resto de los casos.»
    [LO:1995:10 art. 251-bis] «Multa del triple al quíntuple de la cantidad defraudada, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años. b) Multa del doble al cuádruple de la cantidad defraudada, en el resto de los
    casos.»
    [LO:1995:10 art. 258-ter, 261-bis] «Multa de dos a cinco años, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años. b) Multa de uno a tres años, si el delito cometido por la persona física tiene prevista una pena de
    prisión de más de dos años no incluida en el inciso anterior. c) Multa de seis meses a dos años, en el resto de los casos.»
    [LO:1995:10 art. 264-quater] «Multa de dos a cinco años o del quíntuplo a doce veces el valor del perjuicio causado, si resulta una cantidad superior, cuando se trate de delitos castigados con una pena de prisión de más de tres años. b) Multa de uno a tres años o del
    triple a ocho veces el valor del perjuicio causado, si resulta una cantidad superior, en el resto de los casos.»
    [LO:1995:10 art. 288] «En el caso de los delitos previstos en los artículos 270, 271, 273, 274, 275, 276, 283 y 286: a) Multa del doble al cuádruple del beneficio obtenido, o que se hubiera podido obtener, si el delito cometido por la persona física tiene prevista una pena
    de prisión de más de dos años. b) Multa del doble al triple del beneficio obtenido, favorecido o que se hubiera podido obtener, en el resto de los casos. 2.º En el caso de los delitos previstos en los artículos 277, 278, 279, 280, 281, 282, 282 bis, 284, 285, 285 bis,
    285 quater y 286 bis al 286 quater: a) Multa de dos a cinco años, o del triple al quíntuple del beneficio obtenido o que se hubiere podido obtener si la cantidad resultante fuese más elevada, cuando el delito cometido por la persona física tiene prevista una pena
    de más de dos años de privación de libertad. b) Multa de seis meses a dos años, o del tanto al duplo del beneficio obtenido o que se hubiere podido obtener si la cantidad resultante fuese más elevada, en el resto de los casos.»
    [LO:1995:10 art. 302] «Multa de dos a cinco años, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años. b) Multa de seis meses a dos años, en el resto de los casos.»
    [LO:1995:10 art. 304-bis] «Las mismas penas se impondrán cuando, de acuerdo con lo establecido en el artículo 31 bis de este Código, una persona jurídica sea responsable de los hechos.»
    [LO:1995:10 art. 310-bis] «Multa del tanto al doble de la cantidad defraudada o indebidamente obtenida, si el delito cometido por la persona física tiene prevista una pena de prisión de más de dos años. b) Multa del doble al cuádruple de la cantidad defraudada o
    indebidamente obtenida, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años.»
    [LO:1995:10 art. 318-bis] «se le impondrá la pena de multa de dos a cinco años, o la del triple al quíntuple del beneficio obtenido si la cantidad resultante fuese más elevada»
    [LO:1995:10 art. 319] «se le impondrá la pena de multa de uno a tres años, salvo que el beneficio obtenido por el delito fuese superior a la cantidad resultante en cuyo caso la multa será del doble al cuádruple del montante de dicho beneficio»
    [LO:1995:10 art. 328] «Multa de uno a tres años, o del doble al cuádruple del perjuicio causado cuando la cantidad resultante fuese más elevada, si el delito cometido por la persona física tiene prevista una pena de más de dos años de privación de libertad. b) Multa de seis
    meses a dos años, o del doble al triple del perjuicio causado si la cantidad resultante fuese más elevada, en el resto de los casos.»
    [LO:1995:10 art. 340-quater] «Multa de uno a tres años, si el delito cometido por la persona física tiene prevista en la ley una pena de prisión superior a dos años. b) Multa de seis meses a dos años, en el resto de los casos.»
    [LO:1995:10 art. 343, 399-bis, 510-bis] «se le impondrá la pena de multa de dos a cinco años»
    [LO:1995:10 art. 348] «se le impondrá la pena de multa de uno a tres años, salvo que, acreditado el perjuicio producido, su importe fuera mayor, en cuyo caso la multa será del doble al cuádruple del montante de dicho perjuicio»
    [LO:1995:10 art. 366] «se le impondrá una pena de multa de uno a tres años, o del doble al quíntuplo del valor de las sustancias y productos» «aplicándose la cantidad que resulte más elevada»
    [LO:1995:10 art. 369-bis] «Multa de dos a cinco años, o del triple al quíntuple del valor de la droga cuando la cantidad resultante fuese más elevada, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años. b) Multa de uno a tres
    años, o del doble al cuádruple del valor de la droga cuando la cantidad resultante fuese más elevada, si el delito cometido por la persona física tiene prevista una pena de prisión de más de dos años no incluida en el anterior inciso.»
    [LO:1995:10 art. 386] «se le impondrá la pena de multa del triple al décuplo del valor aparente de la moneda»
    [LO:1995:10 art. 427-bis] «Multa de dos a cinco años, o del triple al quíntuple del beneficio obtenido cuando la cantidad resultante fuese más elevada, si el delito cometido por la persona física tiene prevista una pena de prisión de más de cinco años. b) Multa de uno a tres
    años, o del doble al cuádruple del beneficio obtenido cuando la cantidad resultante fuese más elevada, si el delito cometido por la persona física tiene prevista una pena de más de dos años de privación de libertad no incluida en el anterior inciso. c) Multa de seis meses a
    dos años, o del doble al triple del beneficio obtenido si la cantidad resultante fuese más elevada, en el resto de los casos.»
    [LO:1995:10 art. 435] «Multa de dos a cinco años, o del triple al quíntuple del valor del perjuicio causado o de los bienes o efectos apropiados cuando la cantidad resultante fuese más elevada» «Multa de seis meses a dos años, o del doble al triple del valor del perjuicio
    causado»
    [LO:1995:10 art. 580-bis] «Multa de dos a cinco años, o del doble al cuádruple del perjuicio causado cuando la cantidad resultante fuese más elevada, si el delito cometido por la persona física tiene prevista una pena de más de dos años de privación de libertad.»
    [LO:1995:12 art. 3] «En todos los casos, multa proporcional del duplo al cuádruplo del valor de los bienes, mercancías, géneros o efectos objeto del contrabando»
    False accounting by a taxpayer (art. 310) has a fine of its own: `falseTaxBooksFine`. Party funding repeats the penalty of the individual, so its fine is that of the donation: three to five times. -/
def corporateFine (o : CorporateOffence) (p : Nat) : Option CorporateFine :=
  match o with
  | .organTrafficking | .humanTrafficking => some (.multiple .benefit 3 5)
  | .degradingTreatment | .sexualHarassment | .privacyAndComputerIntrusion | .tradingInInfluence => some (.days (m 6 24))
  | .sexualExploitation => some (three p (.multiple .benefit 3 5) (.multiple .benefit 2 4) (.multiple .benefit 2 3))
  | .fraud => some (if years 5 < p then .multiple .amountDefrauded 3 5 else .multiple .amountDefrauded 2 4)
  | .frustrationOfEnforcement | .punishableInsolvency => some (three p (.days (y 2 5)) (.days (y 1 3)) (.days (m 6 24)))
  | .computerDamage => some (if years 3 < p then .higherOf (y 2 5) .damage 5 12 else .higherOf (y 1 3) .damage 3 8)
  | .intellectualAndIndustrialProperty => some (if years 2 < p then .multiple .benefit 2 4 else .multiple .benefit 2 3)
  | .tradeSecretsMarketAndBusinessBribery => some (if years 2 < p then .higherOf (y 2 5) .benefit 3 5 else .higherOf (m 6 24) .benefit 1 2)
  | .moneyLaundering => some (if years 5 < p then .days (y 2 5) else .days (m 6 24))
  | .partyFunding => some (.multiple .value 3 5)
  | .publicFinanceAndSocialSecurity =>
      if years 5 < p then some (.multiple .amountDefrauded 2 4) else if years 2 < p then some (.multiple .amountDefrauded 1 2) else none
  | .smugglingOfPersons => some (.higherOf (y 2 5) .benefit 3 5)
  | .townPlanning => some (.higherOf (y 1 3) .benefit 2 4)
  | .environment => some (if years 2 < p then .higherOf (y 1 3) .damage 2 4 else .higherOf (m 6 24) .damage 2 3)
  | .animals => some (if years 2 < p then .days (y 1 3) else .days (m 6 24))
  | .ionisingRadiation | .paymentInstruments | .hatred => some (.days (y 2 5))
  | .explosives => some (.higherOf (y 1 3) .damage 2 4)
  | .publicHealthProducts => some (.higherOf (y 1 3) .value 2 5)
  | .drugs => if years 5 < p then some (.higherOf (y 2 5) .value 3 5) else if years 2 < p then some (.higherOf (y 1 3) .value 2 4) else none
  | .counterfeitMoney => some (.multiple .value 3 10)
  | .bribery => some (three p (.higherOf (y 2 5) .benefit 3 5) (.higherOf (y 1 3) .benefit 2 4) (.higherOf (m 6 24) .benefit 2 3))
  | .embezzlement => some (three p (.higherOf (y 2 5) .damage 3 5) (.higherOf (y 1 3) .damage 2 4) (.higherOf (m 6 24) .damage 2 3))
  | .terrorism => some (if years 2 < p then .higherOf (y 2 5) .damage 2 4 else .higherOf (m 6 24) .damage 2 3)
  | .contraband => some (.multiple .value 2 4)

/-- [LO:1995:10 art. 310-bis] «Multa de seis meses a un año, en los supuestos recogidos en el artículo 310.» -/
def falseTaxBooksFine : Range := .ofMonths 6 12

/-- FINDING: for a tax fraud whose longest prison is two years or less (the milder cases of arts. 305.3, 306 and 308.4, prison from three months to one year) art. 310 bis names no fine for the company: only the loss of public aid is left, and the penalties of letters b) to g) if the court adds them, though every other provision
    makes a fine compulsory. The day-fine of art. 52.4 does not fill the hole: it replaces a proportional fine that the Code foresees and that cannot be computed. The small case of the lighter drugs,
    where the reduced penalty ends below a year, has the same hole if the reduced penalty is the one that counts. -/
theorem no_fine_for_small_tax_fraud :
    corporateFine .publicFinanceAndSocialSecurity (years 1) = none ∧ corporateFine .drugs (years 1 - 1) = none ∧ corporateFine .bribery (years 1) ≠ none := by decide

/-- All other offences have a fine for the company whatever the prison. -/
theorem every_other_offence_is_fined (o : CorporateOffence) (p : Nat) (h : o ≠ .publicFinanceAndSocialSecurity) (h' : o ≠ .drugs) : (corporateFine o p).isSome := by
  cases o <;> simp_all [corporateFine]

/-- Whether the company itself can be prosecuted: only where the Code says so. [LO:1995:10 art. 31-bis] «En los supuestos previstos en este Código, las personas jurídicas serán penalmente responsables» -/
def companyProsecutable : CorporateOffence ⊕ NotCorporate → Bool | .inl _ => true | .inr _ => false

/-- What the court can still do to the company in the second group. Measures of art. 129 are open where the Code sends to them.
    [LO:1995:10 art. 129] «sólo podrán aplicarse a las empresas, organizaciones, grupos o entidades o agrupaciones en él mencionados cuando este Código lo prevea expresamente, o cuando se trate de alguno de los delitos por los que el mismo permite exigir
    responsabilidad penal a las personas jurídicas»
    [LO:1995:10 art. 318] «En estos supuestos la autoridad judicial podrá decretar, además, alguna o algunas de las medidas previstas en el artículo 129 de este Código.»
    [LO:1995:10 art. 262] «El juez o tribunal podrá imponer alguna o algunas de las consecuencias previstas en el artículo 129 si el culpable perteneciere a alguna sociedad, organización o asociación, incluso de carácter transitorio, que se dedicare a la
    realización de tales actividades.»
    [LO:1995:10 art. 294] «la autoridad judicial podrá decretar algunas de las medidas previstas en el artículo 129 de este Código»  (obstructing a supervisor only, so not for false accounts) -/
def measuresOf129 : NotCorporate → Bool
  | .workersRights | .bidRigging => true
  | _ => false

/-- Rigging a public tender: the firm is no offender, and all the same the judgment shuts it out, in years.
    [LO:1995:10 art. 262] «se impondrá además al agente y a la persona o empresa por él representada la pena de inhabilitación especial que comprenderá, en todo caso, el derecho a contratar con las Administraciones públicas por un período de tres a cinco años» -/
def tenderBanYears (publicTender : Bool) : Option (Nat × Nat) := if publicTender then some (3, 5) else none

/-- A penalty reaches a firm that cannot itself be prosecuted. -/
theorem penalty_without_liability : companyProsecutable (.inr .bidRigging) = false ∧ tenderBanYears true = some (3, 5) := by decide

/-- FINDING: a company answers for deceiving a client (art. 251 bis, whose section holds the frauds only), but not for keeping what the client entrusted to it, nor for false accounts, nor for
    putting its workers' lives in danger. The offences against workers reach the managers alone.
    [LO:1995:10 art. 251-bis] «una persona jurídica sea responsable de los delitos comprendidos en esta Sección»
    [LO:1995:10 art. 318] «se impondrá la pena señalada a los administradores o encargados del servicio que hayan sido responsables de los mismos y a quienes, conociéndolos y pudiendo remediarlo, no hubieran adoptado medidas para ello» -/
theorem company_answers_for_fraud_not_misappropriation :
    companyProsecutable (.inl .fraud) = true ∧ companyProsecutable (.inr .misappropriation) = false ∧ companyProsecutable (.inr .workersRights) = false
    ∧ measuresOf129 .misappropriation = false := by decide

/-! ## Length of the other penalties -/

/-- Facts that open longer penalties. -/
structure Weight where
  recidivist : Bool
  /-- Used as a tool for offences: [LO:1995:10 art. 66-bis] «siempre que la actividad legal de la persona jurídica sea menos relevante que su actividad ilegal» -/
  instrument : Finding
  /-- Three earlier convictions, the case of rule 5 of art. 66.1. -/
  threeConvictions : Bool
  /-- The offence of a subordinate was made possible by a lack of supervision that was not serious. -/
  minorLackOfSupervision : Bool
  deriving DecidableEq, Repr

/-- The limits that the kind of penalty itself has. [LO:1995:10 art. 33] «Si fuere temporal, el plazo no podrá exceder de quince años.» «por el tiempo que se estime necesario, que no podrá exceder de cinco años» -/
def ownLimit : CorporatePenalty → Nat
  | .prohibitionOfActivity | .exclusionFromPublicFunds => years 15
  | _ => years 5

/-- The longest temporary penalty of letters c) to g).
    [LO:1995:10 art. 66-bis] «ésta no podrá exceder la duración máxima de la pena privativa de libertad prevista para el caso de que el delito fuera cometido por persona física» «por un plazo superior a dos años será necesario que se dé alguna de las dos circunstancias
    siguientes: a) Que la persona jurídica sea reincidente. b) Que la persona jurídica se utilice instrumentalmente para la comisión de ilícitos penales.» «derive de un incumplimiento de los deberes de supervisión, vigilancia y control que no tenga carácter grave, estas
    penas tendrán en todo caso una duración máxima de dos años» «para la imposición por un plazo superior a cinco años de las previstas en las letras e) y f) del apartado 7 del artículo 33, será necesario que se dé alguna de las dos circunstancias siguientes: a) Que se esté
    ante el supuesto de hecho previsto en la regla 5.ª del apartado 1 del artículo 66» -/
def longest (p : CorporatePenalty) (prisonOfIndividual : Nat) (w : Weight) : Nat :=
  let base := min (ownLimit p) prisonOfIndividual
  if w.minorLackOfSupervision then min base (years 2)
  else if w.threeConvictions || w.instrument.isEstablished then base
  else if w.recidivist then min base (years 5)
  else min base (years 2)

/-- [LO:1995:10 art. 66-bis] «Para la imposición con carácter permanente de las sanciones previstas en las letras b) y e)» needs the fifth rule or an instrumental company. -/
def permanentAllowed (p : CorporatePenalty) (w : Weight) : Bool :=
  (p == .dissolution || p == .prohibitionOfActivity) && (w.threeConvictions || w.instrument.isEstablished)

/-- By the general rule a first offence never closes a company for more than two years, nor excludes it from public contracts for longer; the finding on tax offences below shows a special term. -/
theorem first_offence_two_years (p : CorporatePenalty) (prison : Nat) (w : Weight) (h : w.recidivist = false) (h1 : w.threeConvictions = false)
    (h2 : w.instrument.isEstablished = false) : longest p prison w ≤ years 2 ∧ permanentAllowed p w = false := by
  simp only [longest, permanentAllowed, h, h1, h2]
  constructor
  · split <;> simp <;> omega
  · simp

/-- No temporary penalty of the company outlasts the prison threatened to the individual. -/
theorem never_longer_than_prison (p : CorporatePenalty) (prison : Nat) (w : Weight) : longest p prison w ≤ prison := by
  simp only [longest]; repeat' split
  all_goals omega

/-- FINDING: art. 66 bis keeps penalties to two years when the lack of supervision was not serious, but without a serious lack the act of a subordinate is not attributed to the company at all, so the rule has no case to govern.
    [LO:1995:10 art. 66-bis] «en los casos previstos en la letra b) del apartado 1 del artículo 31 bis, derive de un incumplimiento de los deberes de supervisión, vigilancia y control que no tenga carácter grave»
    [LO:1995:10 art. 31-bis] «por haberse incumplido gravemente por aquéllos los deberes de supervisión, vigilancia y control» -/
theorem minor_lack_of_supervision_has_no_case (act behalf : Bool) (b : Finding) (g : Finding) (h : g.isEstablished = false) :
    ¬ (⟨.subordinate act g, behalf, b⟩ : Event).attributed := by
  intro ⟨_, _, k⟩; simp_all

/-- FINDING: tax offences carry a loss of public aid of three to six years for the company, while art. 66 bis keeps the like penalty of a first offender to two. The two meet only by reading the first as a special rule.
    [LO:1995:10 art. 310-bis] «la pérdida de la posibilidad de obtener subvenciones o ayudas públicas y del derecho a gozar de los beneficios o incentivos fiscales o de la Seguridad Social durante el período de tres a seis años» -/
theorem tax_exclusion_beyond_general_limit :
    longest .exclusionFromPublicFunds (years 5) ⟨false, .denied, false, false⟩ < years 3 := by decide

/-! ## Mergers and sham dissolution -/

/-- What becomes of the company after the offence. -/
inductive Change where | transformed | merged | absorbed | split | dissolved (sham : Finding) | none
  deriving DecidableEq, Repr

/-- Whether somebody still answers for the company's offence.
    [LO:1995:10 art. 130] «La transformación, fusión, absorción o escisión de una persona jurídica no extingue su responsabilidad penal, que se trasladará a la entidad o entidades en que se transforme, quede fusionada o absorbida y se extenderá a la entidad o entidades
    que resulten de la escisión.» «No extingue la responsabilidad penal la disolución encubierta o meramente aparente de la persona jurídica.» -/
def liabilitySurvives : Change → Bool
  | .dissolved sham => sham.isEstablished
  | _ => true

/-- A dissolution is always a sham in this case. [LO:1995:10 art. 130] «cuando se continúe su actividad económica y se mantenga la identidad sustancial de clientes, proveedores y empleados, o de la parte más relevante de todos ellos» -/
def shamPresumed (activityContinues sameClientsSuppliersStaff : Bool) : Bool := activityContinues && sameClientsSuppliersStaff

/-- Whoever buys a company by merger or takes it over buys its offence: a clause that leaves criminal liability with the seller has no effect towards the State. -/
theorem merger_carries_liability : ∀ c ∈ [Change.transformed, .merged, .absorbed, .split], liabilitySurvives c = true := by decide

end SpanishLaw.Criminal.CorporateLiability
