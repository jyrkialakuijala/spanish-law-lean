import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.Money

/-!
# Medicines and medical devices: prescription, pharmacy, sale at a distance, inducements, what the patient pays

*Ley de garantías y uso racional de los medicamentos* (Real Decreto Legislativo 1/2015), Real Decreto 1718/2010 on prescriptions, Real Decreto 870/2013 on sale by web, Real Decreto 192/2023 on medical devices.
Planning of pharmacies (distances, licences, opening hours) belongs to the communities. European regulations on devices are outside.

COVERS RDLEG:2015:1 3-4, 19, 79-80, 86-87, 89, 94, 102, 111, 114, 116
COVERS RD:2010:1718 5, 10, 13
COVERS RD:2013:870 1, 3-4, 8, 10-12
COVERS RD:2023:192 24, 26, 33, 36
LEFT OUT RDLEG:2015:1 3: hospital pharmacies, remote delivery ordered by the communities, clinical trials
LEFT OUT RDLEG:2015:1 4: researchers of public centres, committees
LEFT OUT RDLEG:2015:1 19: injections prescribed by exception, single units
LEFT OUT RDLEG:2015:1 87: prescription by brand when the system stays cheapest
LEFT OUT RDLEG:2015:1 94: maximum price in a health emergency, margins
LEFT OUT RDLEG:2015:1 80: advertising of devices
LEFT OUT RDLEG:2015:1 102: time of payment of made-up formulas
LEFT OUT RDLEG:2015:1 86: medicine chests, competences of the communities
LEFT OUT RDLEG:2015:1 111: lists of infringements, except those named here
LEFT OUT RDLEG:2015:1 114: veterinary medicines, closure, forfeiture
LEFT OUT RD:2010:1718 5: number of packets for each prescription and special groups
LEFT OUT RD:2010:1718 10: other terms set by the communities
LEFT OUT RD:2013:870 3: discounts in other rules
LEFT OUT RD:2023:192 24: notices to the register
LEFT OUT RD:2023:192 33: proof against the presumption
LEFT OUT RD:2023:192 36: national registers
-/

namespace SpanishLaw.Public.Medicines

open SpanishLaw.Core

/-! ## Who prescribes, who dispenses -/

inductive Professional where
  | doctor | dentist | podiatrist
  /-- Accredited under government rules for certain medicines. -/
  | nurse | physiotherapist | pharmacist | psychologist
  deriving DecidableEq, Repr

inductive Product where
  | prescriptionMedicine | freeMedicine | deviceOnPrescription | freeDevice
  deriving DecidableEq, Repr

/-- Who may sign for a product. Nurses may handle some prescription medicines under rules of the Government, which are not here. (The Constitutional Court annulled only the naming of the ministry that accredits them.)
    [RDLEG:2015:1 art. 79] «por instrucción de un médico, un odontólogo o un podólogo, en el ámbito de sus competencias respectivas, únicos profesionales con facultad para recetar medicamentos sujetos a prescripción médica» «Sin perjuicio de lo anterior, los enfermeros de forma autónoma, podrán indicar, usar y autorizar la dispensación de todos aquellos medicamentos no sujetos a
    prescripción médica y los productos sanitarios relacionados con su ejercicio profesional» «Los fisioterapeutas también podrán indicar, usar y autorizar, de forma autónoma, la dispensación de medicamentos no sujetos a prescripción médica» -/
def maySign (who : Professional) (p : Product) : Bool :=
  match who with
  | .doctor | .dentist | .podiatrist => true
  | .nurse | .physiotherapist => p != .prescriptionMedicine
  | _ => false

/-- Every prescription medicine needs one of three professions. -/
theorem three_prescribers (w : Professional) (h : maySign w .prescriptionMedicine = true) : w = .doctor ∨ w = .dentist ∨ w = .podiatrist := by cases w <;> simp_all [maySign]

/-- Where medicines for people may be sold. [RDLEG:2015:1 art. 3] «La custodia, conservación y dispensación de medicamentos de uso humano corresponderá exclusivamente» «A las oficinas de farmacia abiertas al público, legalmente autorizadas.» «Se prohíbe, asimismo, la venta a domicilio y cualquier tipo de venta indirecta al público de medicamentos.» «Se prohíbe la dispensación, venta o comercialización de cualquier medicamento que
    sea devuelto o entregado por los pacientes» «Se prohíbe la venta, por correspondencia y por procedimientos telemáticos, de medicamentos y productos sanitarios sujetos a prescripción.»
    [RDLEG:2015:1 art. 86] «La presencia y actuación profesional del farmacéutico como condición y requisito inexcusable para la dispensación al público de medicamentos» -/
inductive Channel where
  | pharmacy (pharmacistPresent : Bool)
  /-- Web site of the pharmacy itself, notified. -/
  | webOfPharmacy (notifiedFifteenDaysBefore : Bool)
  /-- Platform or marketplace in between. -/
  | webOfIntermediary
  | shop | doorToDoor | machine
  deriving DecidableEq, Repr

/-- Sale of medicines for people. [RD:2013:870 art. 3] «Únicamente podrán llevar a cabo la venta a distancia de medicamentos a los que se refiere el apartado 2 del artículo 1, mediante sitios web, aquellas oficinas de farmacia abiertas al público, legalmente autorizadas, que hayan efectuado la notificación» «sin intervención de intermediarios» [RD:2013:870 art. 4] «al menos 15 días antes del inicio de la actividad de venta a distancia»
    [RD:2013:870 art. 10] «La actuación profesional del farmacéutico es requisito inexcusable» -/
def medicineSaleLawful (c : Channel) (needsPrescription prescriptionShown : Bool) : Bool :=
  match c with
  | .pharmacy present => present && (!needsPrescription || prescriptionShown)
  | .webOfPharmacy notified => notified && !needsPrescription
  | _ => false

/-- Which medicines article 3.1 of the decree on web sites lets pharmacies sell there, by the paragraph of article 1 to which it points. -/
inductive ScopeParagraph where
  /-- Article 1.1: made by industry, for people, without prescription. -/
  | forPeopleWithoutPrescription
  /-- Article 1.2: for animals, outside the decree. -/
  | veterinary
  deriving DecidableEq, Repr

def pointedToByArticle3 : ScopeParagraph := .veterinary
def insideTheDecree : ScopeParagraph → Bool
  | .forPeopleWithoutPrescription => true
  | .veterinary => false

/-- FINDING: wrong reference. Art. 3.1 allows the sale by web of the medicines of paragraph 2 of art. 1, but that paragraph names the veterinary ones, which it puts outside the decree. Meant is paragraph 1, and so it is taken in `medicineSaleLawful`.
    [RD:2013:870 art. 3] «la venta a distancia de medicamentos a los que se refiere el apartado 2 del artículo 1»
    [RD:2013:870 art. 1] «medicamentos de uso humano elaborados industrialmente no sujetos a prescripción médica» «Quedan fuera del ámbito de aplicación de este real decreto los medicamentos veterinarios.» -/
theorem web_sale_points_to_the_wrong_paragraph : insideTheDecree pointedToByArticle3 = false := rfl

/-- A prescription does not open the web shop. -/
theorem no_prescription_medicine_on_the_web (n s : Bool) : medicineSaleLawful (.webOfPharmacy n) true s = false := by simp [medicineSaleLawful]

/-- Devices. Contact lenses and the like may be sent again after the first fitting; implants are never sold to the public outside health centres.
    [RD:2023:192 art. 24] «se prohíbe la venta al público por correspondencia y por procedimientos telemáticos de productos sanitarios sujetos a prescripción» «Los productos a medida.» «Los financiados por el Sistema Nacional de Salud.» «Los que requieran adaptación individualizada.» «se permitirá la venta el público por correspondencia o procedimientos telemáticos siempre que se verifique que coincide con el producto inicialmente adaptado»
    «Podrá efectuarse la venta a través de máquinas expendedoras» «Queda prohibida la venta al público de productos sanitarios implantables» «Queda prohibida la venta ambulante de productos sanitarios.»
    [RD:2023:192 art. 26] «disponer de un profesional cuya titulación acredite una cualificación adecuada» -/
inductive Device where
  /-- Plaster, thermometer, condom. -/
  | plain
  /-- Also those paid by the public health system. -/
  | onPrescription
  | madeToMeasureOrFitted
  /-- Same lens as fitted before, checked, with advice on demand. -/
  | repeatOfFitted
  | implantOrProfessionalUse
  deriving DecidableEq, Repr

inductive DeviceChannel where
  | shop | distance | machine | street
  deriving DecidableEq, Repr

def deviceSaleLawful : Device → DeviceChannel → Bool
  | .plain, .street => false
  | .plain, _ => true
  | .onPrescription, .shop | .madeToMeasureOrFitted, .shop => true
  | .repeatOfFitted, .shop | .repeatOfFitted, .distance => true
  | _, _ => false

theorem nothing_in_the_street (d : Device) : deviceSaleLawful d .street = false := by cases d <;> rfl

/-- Goods sent by the pharmacy cannot be given back at will; the buyer has the money back for grave delay. Times in hours.
    Reading adopted: the delivery takes more than one and a half times the time set; to the letter a delivery after more than half of that time, still punctual, would be enough.
    [RD:2013:870 art. 12] «La farmacia no podrá aceptar devoluciones de los medicamentos una vez hayan sido dispensados y entregados al cliente, salvo de aquellos medicamentos que hayan sido suministrados por error, no se correspondan con el pedido o hayan sido dañados durante el transporte.» «en el caso de que el plazo de entrega superase el 50% del tiempo establecido en la compra por causas no imputables al mismo» -/
def moneyBack (wrongOrDamaged : Bool) (promised taken : Nat) : Bool := wrongOrDamaged || decide (3 * promised < 2 * taken)

/-- The pharmacy answers for the transport; it needs a contract with the carrier. [RD:2013:870 art. 11] «será responsabilidad de la oficina de farmacia» «deberá existir un contrato donde estarán establecidas las responsabilidades de cada una de las partes»
    The page must show prices, address, licence and the common logo. [RD:2013:870 art. 8] «El nombre de dominio tiene que haber sido registrado por el titular o los titulares de la oficina de farmacia» «Los datos relativos al régimen de autorización administrativa» -/
theorem late_example : moneyBack false 48 72 = false ∧ moneyBack false 48 73 = true := by decide

/-! ## Prescription -/

/-- Last day on which a first dispensation can be asked for: paper or electronic, public or private.
    [RD:2010:1718 art. 5] «con un plazo máximo de diez días naturales a partir de la fecha de prescripción o, cuando conste, de la fecha prevista por el prescriptor para su dispensación» «el plazo máximo de duración del tratamiento que puede ser prescrito en una receta es de tres meses»
    [RD:2010:1718 art. 10] «será de diez días naturales en el caso de una primera dispensación, contados a partir de la fecha de la prescripción o del visado en su caso» [RD:2010:1718 art. 13] «validez y duración del tratamiento» -/
def prescriptionValidUntil (prescribed : Date) (plannedOrVisa : Option Date) (individualVaccine : Bool) : Date := (plannedOrVisa.getD prescribed).addDays (if individualVaccine then 90 else 10)

theorem ten_calendar_days : prescriptionValidUntil ⟨2026, 12, 24⟩ none false = ⟨2027, 1, 3⟩ := by decide

/-- What the pharmacist may hand over in place of the prescribed medicine. Reading adopted: a medicine that the ministry has declared not replaceable is not replaced by the cheapest of its group either, although the exception stands with the replacement for want of stock. Biosimilars have rules of their own.
    [RDLEG:2015:1 art. 89] «El farmacéutico dispensará el medicamento prescrito por el médico.» «cuando por causa de desabastecimiento no se disponga en la oficina de farmacia del medicamento prescrito o concurran razones de urgente necesidad en su dispensación, el farmacéutico podrá sustituirlo por el de menor precio. En todo caso, deberá tener igual composición, forma farmacéutica, vía de administración y dosificación.» «Quedarán exceptuados»
    «si el medicamento prescrito tiene un precio superior al precio menor de su agrupación homogénea, el farmacéutico sustituirá el medicamento prescrito por el de precio más bajo de su agrupación homogénea» [RDLEG:2015:1 art. 87] «Cuando la prescripción se realice por principio activo, el farmacéutico dispensará el medicamento de precio más bajo de su agrupación homogénea.» -/
inductive Handover where
  | prescribed | cheapestOfGroup | mayReplaceByCheapestEqual | nothing
  deriving DecidableEq, Repr

def handover (byActiveSubstance dearerThanCheapest missingOrUrgent notReplaceable : Bool) : Handover :=
  if notReplaceable then (if missingOrUrgent then .nothing else .prescribed)
  else if byActiveSubstance || dearerThanCheapest then .cheapestOfGroup
  else if missingOrUrgent then .mayReplaceByCheapestEqual
  else .prescribed

/-! ## Inducements and advertising -/

/-- What a maker or seller of medicines may give to those who prescribe or dispense.
    [RDLEG:2015:1 art. 4] «se prohíbe el ofrecimiento directo o indirecto de cualquier tipo de incentivo, bonificaciones, descuentos, primas u obsequios» «a los profesionales sanitarios implicados en el ciclo de prescripción, dispensación y administración de medicamentos o a sus parientes y personas de convivencia» «Se exceptúan de la anterior prohibición los descuentos por pronto pago o por volumen de compras, que realicen los distribuidores a
    las oficinas de farmacia, siempre que no se incentive la compra de un producto frente al de sus competidores y queden reflejados en la correspondiente factura.» -/
inductive Advantage where
  | giftToProfessional | giftToRelative | bonusForPrescriptions
  | discountToPharmacy (promptPaymentOrVolume neutralBetweenProducts onInvoice : Bool)
  deriving DecidableEq, Repr

def Advantage.allowed : Advantage → Bool
  | .discountToPharmacy a b c => a && b && c
  | _ => false

/-- A doctor cannot own a pharmacy or have a direct interest in a maker. [RDLEG:2015:1 art. 4] «serán incompatibles con el desempeño de actividad profesional o con la titularidad de oficina de farmacia» «será incompatible con cualquier clase de intereses económicos directos» -/
def prescriberMayOwnPharmacy : Bool := false

/-- Advertising to the public. [RDLEG:2015:1 art. 80] «Que no se financien con fondos públicos.» «estén destinados y concebidos para su utilización sin la intervención de un médico» «Que no constituyan sustancias psicotrópicas o estupefacientes» «Este requisito podrá exceptuarse cuando se realicen campañas de vacunación aprobadas» «Se prohíben las primas, obsequios, premios, concursos, bonificaciones o similares como métodos vinculados a la promoción o venta al
    público de estos medicamentos.» «No incluir expresiones que proporcionen seguridad de curación, ni testimonios sobre las virtudes del producto ni de profesionales o personas cuya notoriedad pueda inducir al consumo.»
    «Que resulte evidente el carácter publicitario del mensaje y quede claramente especificado que el producto es un medicamento.» «No utilizar como argumento publicitario el hecho de haber obtenido autorización sanitaria» -/
structure Advertisement where
  publiclyFunded : Bool
  needsDoctor : Bool
  vaccinationCampaignApproved : Bool
  narcoticOrPsychotropic : Bool
  promisesCureOrCelebrity : Bool
  giftsOrContests : Bool
  /-- It is plainly an advertisement of a medicine, with its name, what is needed to use it and the advice to read the leaflet and ask the pharmacist. -/
  requiredStatements : Bool
  /-- It argues with the authorisation or the controls of the health authorities. -/
  usesAuthorisationAsArgument : Bool
  deriving DecidableEq, Repr

def Advertisement.lawful (a : Advertisement) : Bool :=
  !a.publiclyFunded && (!a.needsDoctor || a.vaccinationCampaignApproved) && !a.narcoticOrPsychotropic && !a.promisesCureOrCelebrity && !a.giftsOrContests &&
    a.requiredStatements && !a.usesAuthorisationAsArgument

theorem famous_face_forbidden (a : Advertisement) (h : a.promisesCureOrCelebrity = true) : a.lawful = false := by simp [Advertisement.lawful, h]

/-! ## Price and share of the patient -/

/-- Who sets the price. Financed: the State, as a maximum. Not financed: price notified by the holder, to which the ministry can object.
    [RDLEG:2015:1 art. 94] «en régimen de precios notificados, entendiendo por tal la comunicación del precio al Ministerio de Sanidad, Servicios Sociales e Igualdad, de modo que el departamento pueda objetar el mismo por razones de interés público» «mediante la agregación del precio industrial autorizado, que tiene carácter de máximo, y de los márgenes» -/
inductive PriceRegime where
  | fixedByState | notified
  deriving DecidableEq, Repr

def priceRegime (dispensedOnPublicAccount : Bool) : PriceRegime := if dispensedOnPublicAccount then .fixedByState else .notified

inductive Status where
  | active | pensioner
  /-- Civil servants' mutual societies. -/
  | mutualist
  /-- Foreigner without registration or residence. -/
  | unregisteredForeigner
  | exempt
  deriving DecidableEq, Repr

/-- Share of the retail price in per cent, in the wording since May 2026; income in whole euros of taxable base. Medicines of the group of reduced share: `reducedGroupShare`.
    [RDLEG:2015:1 art. 102] «Un 60 % del PVP» «cuya renta sea igual o superior a 100.000 euros» «Un 50 % del PVP» «cuya renta sea igual o superior a 60.000 euros e inferior a 100.000 euros» «Un 45 % del PVP» «cuya renta sea igual o superior a 18.000 euros e inferior a 60.000 euros» «Un 40 % del PVP para las personas que ostenten la condición de asegurado activo y sus beneficiarios y no se encuentren incluidos en los párrafos a), b) o c) anteriores.»
    «Un 10 % del PVP para las personas que ostenten la condición de asegurado como pensionistas de la Seguridad Social y sus beneficiarios, con excepción de las personas incluidas en el párrafo a)» «Un 40 % del PVP para las personas extranjeras no registradas ni autorizadas como residentes en España» «será del 30 % con carácter general» «Estarán exentos de aportación» «Personas beneficiarias del ingreso mínimo vital.» -/
def sharePercent (s : Status) (income : Nat) : Nat :=
  match s with
  | .exempt => 0
  | .mutualist => 30
  | .unregisteredForeigner => 40
  | .pensioner => if 100000 ≤ income then 60 else 10
  | .active => if 100000 ≤ income then 60 else if 60000 ≤ income then 50 else if 18000 ≤ income then 45 else 40

/-- Ceiling for one month, in cents; `none`: no ceiling.
    [RDLEG:2015:1 art. 102] «hasta un límite máximo de aportación mensual de 8,23 euros» «cuya renta sea igual o superior a 9.000 euros e inferior a 18.000 euros» «hasta un límite máximo de aportación mensual de 18,52 euros» «cuya renta sea igual o superior a 18.000 euros e inferior a 35.000 euros» «hasta un límite máximo de aportación mensual de 61,75 euros» «cuya renta sea igual o superior a 18.000 euros e inferior a 60.000 euros»
    «hasta un límite máximo de aportación mensual de 13,37 euros» -/
def monthlyCeiling (s : Status) (income : Nat) : Option Nat :=
  match s with
  | .exempt => some 0
  | .mutualist => none
  | .unregisteredForeigner => some 823
  | .pensioner => if income < 18000 then some 823 else if income < 60000 then some 1337 else if income < 100000 then some 1852 else some 6175
  | .active => if income < 9000 then some 823 else if income < 18000 then some 1852 else if income < 35000 then some 6175 else none

/-- Share in one medicine of the group of reduced share, price in cents; also for the civil servants' mutual societies. [RDLEG:2015:1 art. 102] «Un 10 % del PVP en los medicamentos pertenecientes a los grupos ATC de aportación reducida, con una aportación máxima de 4,98 euros.» -/
def reducedGroupShare (price : Nat) : Nat := min (price / 10) 498

/-- What a month of medicines costs the patient, prices in cents. What was paid above the ceiling is given back within six months. [RDLEG:2015:1 art. 102] «será objeto de reintegro por la comunidad autónoma correspondiente, con una periodicidad máxima semestral» -/
def monthlyShare (s : Status) (income price : Nat) : Nat :=
  let part := price * sharePercent s income / 100
  match monthlyCeiling s income with
  | some c => min part c
  | none => part

/-- FINDING: the ceilings go against the order that the article sets itself: the share is to follow income, and the ceilings are there for the lower incomes, but a pensioner with 200 000 euros a year has a ceiling and a worker with 35 000 has none. With medicines for 1000 euros a month the first pays 61.75, the second 450.
    [RDLEG:2015:1 art. 102] «La aportación del usuario será proporcional al nivel de renta» «asegurar un alto nivel de equidad a los pacientes pensionistas o activos de rentas más bajas» -/
theorem rich_pensioner_pays_less : monthlyShare .pensioner 200000 100000 = 6175 ∧ monthlyShare .active 35000 100000 = 45000 := by decide

/-- One euro of income can cost hundreds: at 34 999 the ceiling holds, at 35 000 it is gone. -/
theorem cliff_at_35000 : monthlyShare .active 34999 100000 = 6175 ∧ monthlyShare .active 35000 100000 = 45000 := by decide

/-- A patient never pays more than the price. -/
theorem share_below_price (s : Status) (i p : Nat) : monthlyShare s i p ≤ p := by
  have k : sharePercent s i ≤ 100 := by
    cases s <;> simp only [sharePercent]
    all_goals (repeat' split)
    all_goals omega
  have m : p * sharePercent s i ≤ p * 100 := Nat.mul_le_mul_left p k
  have d : p * sharePercent s i / 100 ≤ p := by omega
  unfold monthlyShare
  cases monthlyCeiling s i with
  | none => exact d
  | some c => exact Nat.le_trans (Nat.min_le_left _ _) d

/-! ## Fines and trials -/

inductive Gravity where
  | minor | serious | verySerious
  deriving DecidableEq, Repr

/-- Highest fine in cents before the multiple of the value of the goods.
    [RDLEG:2015:1 art. 114] «Desde 18.001 a 30.000 euros.» «Desde 78.001 a 90.000 euros.» «Desde 600.001 a 1.000.000 de euros, pudiendo rebasar dicha cantidad hasta alcanzar el quíntuplo del valor de los productos o servicios objeto de la infracción.» -/
def highestFine (g : Gravity) (valueOfGoods : Nat) : Nat :=
  match g with
  | .minor => 3000000
  | .serious => 9000000
  | .verySerious => max 100000000 (5 * valueOfGoods)

/-- [RDLEG:2015:1 art. 116] «Las infracciones muy graves prescribirán a los cinco años, las graves a los dos años y las leves al año; en los mismos plazos prescribirán las sanciones.» -/
def Gravity.limitationYears : Gravity → Nat
  | .minor => 1
  | .serious => 2
  | .verySerious => 5

/-- Two examples of the list. [RDLEG:2015:1 art. 111] «Dispensar medicamentos sin receta, cuando ésta resulte obligada.» (serious) «Vender medicamentos a domicilio o a través de internet o de otros medios telemáticos o indirectos, en contra de lo previsto en esta ley» (very serious) -/
def saleWithoutPrescription (atDistance : Bool) : Gravity := if atDistance then .verySerious else .serious

/-- Trials of devices: damage within a year from the end of the treatment is taken to come from the trial, and at least 250 000 euros for each person are covered. An implant comes with a card.
    [RD:2023:192 art. 33] «los daños que afecten a la salud del sujeto de la investigación clínica durante su realización y en el año siguiente a la finalización del tratamiento se han producido como consecuencia de la investigación» «El importe mínimo que se garantizará en concepto de responsabilidad será de 250.000 euros por persona»
    [RD:2023:192 art. 36] «Los centros sanitarios entregarán al paciente la información a la que se refiere el apartado 1, junto con la tarjeta de implante cumplimentada.» -/
def coverEnough (perPersonCents : Nat) : Bool := decide (25000000 ≤ perPersonCents)

end SpanishLaw.Public.Medicines
